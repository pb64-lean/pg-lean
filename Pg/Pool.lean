module

public import Std.Async.Timer
public import Std.Sync.Channel
public import Std.Sync.Mutex
public import Pg.Connection

public section

namespace Pg

open Std.Async
open Pg.Protocol

/-- Fixed-size connection-pool policy.  Initial sessions are opened eagerly;
`acquireTimeoutMs = 0` waits indefinitely and `maxWaiters = 0` disables
queueing when every session is leased. -/
structure PoolConfig where
  size : Nat := 8
  acquireTimeoutMs : Nat := 15000
  maxWaiters : Nat := 1024
  /-- Prepared statements each session keeps for `Connection.executeCached`. -/
  statementCacheCapacity : Nat := StatementCache.defaultCapacity
  deriving Repr, BEq, Inhabited

namespace Pool

inductive Error where
  | invalidSize
  | closed
  | cancelled
  | acquireTimeout (timeoutMs : Nat)
  | waitQueueFull (limit : Nat)
  | connect (message : String)
  | invariantViolation (context : String)
  deriving Repr, BEq, Inhabited

instance : ToString Error where
  toString
    | .invalidSize => "connection pool size must be greater than zero"
    | .closed => "connection pool is closed"
    | .cancelled => "connection pool acquisition was cancelled"
    | .acquireTimeout ms => s!"connection pool acquisition timed out after {ms} ms"
    | .waitQueueFull limit => s!"connection pool wait queue is full (limit {limit})"
    | .connect message => s!"connection pool could not open a connection: {message}"
    | .invariantViolation context => s!"connection pool invariant violation: {context}"

structure Stats where
  configuredSize : Nat
  idle : Nat
  active : Nat
  opening : Nat
  retiring : Nat
  queuedWaiters : Nat
  closing : Bool
  deriving Repr, BEq, Inhabited

private inductive Life where
  | open
  | closing
  | closed
  deriving Repr, BEq, Inhabited

private structure Waiter where
  id : Nat
  completion : Std.CloseableChannel (Except Error Connection)

private structure State where
  /-- LIFO free list.  Unlike `Array.pop`/`push`, head removal/insertion does
  not copy a reference-shared backing store after `Mutex` reads the state. -/
  idle : List Connection := []
  idleCount : Nat := 0
  /-- Erased witness that keeps the cached count exact without traversing the
  list in the acquisition invariant. -/
  idleCount_eq : idle.length = idleCount := by simp
  active : Nat := 0
  opening : Nat := 0
  retiring : Nat := 0
  waiters : Std.Queue Waiter := ∅
  waiterCount : Nat := 0
  nextWaiterId : Nat := 0
  life : Life := .open

end Pool

/-- A fixed set of physical PostgreSQL sessions.  Connections are leased only
through `withConnection`, which makes release exception-safe. -/
structure Pool where
  private config : PoolConfig
  private connectConfig : ConnectConfig
  private onNotice : ErrorFields → IO Unit
  private state : Std.Mutex Pool.State
  private closeDone : IO.Promise Unit

namespace Pool

private def State.total (st : State) : Nat :=
  st.idleCount + st.active + st.opening + st.retiring

private def State.invariant (cfg : PoolConfig) (st : State) : Bool :=
  st.total <= cfg.size &&
    (st.idle.isEmpty == (st.idleCount == 0)) &&
    (st.waiters.isEmpty == (st.waiterCount == 0)) &&
    (st.life == .open || (st.waiters.isEmpty && st.idle.isEmpty))

private def openOne (connectConfig : ConnectConfig)
    (onNotice : ErrorFields → IO Unit) (statementCacheCapacity : Nat) :
    Async (Except Error Connection) := do
  try
    pure (.ok (← Pg.connect connectConfig onNotice statementCacheCapacity))
  catch e =>
    pure (.error (.connect (toString e)))

private def closeOne (conn : Connection) : Async Unit := do
  try conn.close catch _ => pure ()

private def closeAll (connections : Array Connection) : Async Unit := do
  let mut tasks : Array (AsyncTask Unit) := #[]
  for conn in connections do
    tasks := tasks.push (← Async.toIO (closeOne conn))
  for task in tasks do
    try discard <| Async.ofAsyncTask task catch _ => pure ()

private def finishCloseIfDrained (pool : Pool) : IO Unit := do
  let finished ← pool.state.atomically do
    let st ← get
    if st.life == .closing && st.total == 0 then
      set { st with life := .closed }
      pure true
    else
      pure false
  if finished then discard <| pool.closeDone.resolve ()

private inductive AcquireDecision where
  | ready (connection : Connection)
  | wait (waiter : Waiter)
  | open
  | error (error : Error)

private def beginAcquire (pool : Pool) : IO AcquireDecision :=
  pool.state.atomically do
    let st ← get
    if !st.invariant pool.config then
      pure (.error (.invariantViolation "before acquire"))
    else
      match st.life with
      | .closing | .closed => pure (.error .closed)
      | .open =>
        -- Existing tickets always have priority over a new caller.  The only
        -- ordinary state with both waiters and spare capacity is a connection
        -- failure being retired; its replacement is already counted in
        -- `opening`.
        if !st.waiters.isEmpty then
          if pool.config.maxWaiters == 0 ||
              st.waiterCount >= pool.config.maxWaiters then
            pure (.error (.waitQueueFull pool.config.maxWaiters))
          else
            let waiter : Waiter := {
              id := st.nextWaiterId
              completion := ← Std.CloseableChannel.new (some 1) }
            set { st with
              waiters := st.waiters.enqueue waiter
              waiterCount := st.waiterCount + 1
              nextWaiterId := waiter.id + 1 }
            pure (.wait waiter)
        else
          match hIdle : st.idle with
          | conn :: idle =>
            set { st with
              idle
              idleCount := st.idleCount - 1
              idleCount_eq := by
                have exactCount := st.idleCount_eq
                rw [hIdle, List.length_cons] at exactCount
                omega
              active := st.active + 1 }
            pure (.ready conn)
          | [] =>
            if st.total < pool.config.size then
              set { st with opening := st.opening + 1 }
              pure .open
            else if pool.config.maxWaiters == 0 then
              pure (.error (.waitQueueFull 0))
            else if st.waiterCount >= pool.config.maxWaiters then
              pure (.error (.waitQueueFull pool.config.maxWaiters))
            else
              let waiter : Waiter := {
                id := st.nextWaiterId
                completion := ← Std.CloseableChannel.new (some 1) }
              set { st with
                waiters := st.waiters.enqueue waiter
                waiterCount := st.waiterCount + 1
                nextWaiterId := waiter.id + 1 }
              pure (.wait waiter)

private def withdrawWaiter (pool : Pool) (id : Nat) : IO Bool :=
  pool.state.atomically do
    let st ← get
    let found :=
      st.waiters.dList.any (fun waiter => waiter.id == id) ||
        st.waiters.eList.any (fun waiter => waiter.id == id)
    if found then
      let keep := fun waiter : Waiter => waiter.id != id
      set { st with
        waiters := {
          dList := st.waiters.dList.filter keep
          eList := st.waiters.eList.filter keep }
        waiterCount := st.waiterCount - 1 }
    pure found

private def completeWaiter (waiter : Waiter)
    (result : Except Error Connection) : IO Unit := do
  discard <| waiter.completion.trySend result

private def awaitWaiter (waiter : Waiter) : Async (Except Error Connection) := do
  match ← await (← waiter.completion.recv) with
  | some result => pure result
  | none => pure (.error .cancelled)

private inductive WaitOutcome where
  | completed (result : Except Error Connection)
  | timeout

private def waitForTicket (pool : Pool) (waiter : Waiter) :
    Async (Except Error Connection) := do
  try
    if pool.config.acquireTimeoutMs == 0 then
      return ← awaitWaiter waiter
    let sleep ← Sleep.mk
      (Std.Time.Millisecond.Offset.ofNat pool.config.acquireTimeoutMs)
    let outcome ← Selectable.one #[
      .case waiter.completion.recvSelector fun
        | some result => pure (.completed result)
        | none => pure (.completed (.error .cancelled)),
      .case sleep.selector fun _ => pure WaitOutcome.timeout]
    match outcome with
    | .completed result => pure result
    | .timeout =>
      if ← withdrawWaiter pool waiter.id then
        let error := Error.acquireTimeout pool.config.acquireTimeoutMs
        pure (.error error)
      else
        -- A releaser removed this exact ticket before the timer acquired the
        -- mutex, so ownership has transferred and its buffered completion
        -- must win.
        awaitWaiter waiter
  catch _ =>
    if ← withdrawWaiter pool waiter.id then
      pure (.error .cancelled)
    else
      awaitWaiter waiter

/-! An opening attempt is itself counted in `State.total`.  Once it fails,
queued callers are stranded only if no other active lease, opening attempt, or
retirement can ever hand back (or replace) a connection.  Deciding and
detaching under the same mutex transaction prevents a healthy returning lease
from racing with an over-broad cohort failure. -/
private def finishOpeningFailure (pool : Pool) (error : Error) : IO Unit := do
  let stranded ← pool.state.atomically do
    let st ← get
    let st := { st with opening := st.opening - 1 }
    let hasProducer := st.active + st.opening + st.retiring > 0
    if st.life == .open && !hasProducer then
      set { st with waiters := ∅, waiterCount := 0 }
      pure st.waiters.toArray
    else
      set st
      pure #[]
  for waiter in stranded do
    completeWaiter waiter (.error error)

private inductive OpeningDisposition where
  | acquired
  | retire
  | failed

private def finishOpeningForCaller (pool : Pool)
    (result : Except Error Connection) : Async (Except Error Connection) := do
  match result with
  | .error error =>
    finishOpeningFailure pool error
    finishCloseIfDrained pool
    pure (.error error)
  | .ok conn =>
    let disposition ← pool.state.atomically do
      let st ← get
      match st.life with
      | .open =>
        set { st with opening := st.opening - 1, active := st.active + 1 }
        pure OpeningDisposition.acquired
      | .closing | .closed =>
        set { st with opening := st.opening - 1, retiring := st.retiring + 1 }
        pure OpeningDisposition.retire
    match disposition with
    | .acquired => pure (.ok conn)
    | .failed => pure (.error (.invariantViolation "opening disposition"))
    | .retire =>
      closeOne conn
      pool.state.atomically do
        modify fun st => { st with retiring := st.retiring - 1 }
      finishCloseIfDrained pool
      pure (.error .closed)

private def acquire (pool : Pool) : Async (Except Error Connection) := do
  match ← beginAcquire pool with
  | .ready conn => pure (.ok conn)
  | .wait waiter => waitForTicket pool waiter
  | .open => finishOpeningForCaller pool (← openOne pool.connectConfig pool.onNotice
        pool.config.statementCacheCapacity)
  | .error error => pure (.error error)

private def reusable (conn : Connection) : Async Bool := do
  match ← conn.quiescentTransactionStatus? with
  | some .idle => pure true
  | some .inTransaction | some .failed =>
    match ← conn.exec "ROLLBACK" with
    | .error _ => pure false
    | .ok _ => pure ((← conn.quiescentTransactionStatus?) == some .idle)
  | none => pure false

private inductive ReleaseDisposition where
  | idle
  | handoff (waiter : Waiter)
  | retire (replace : Bool)

private def beginRelease (pool : Pool) (canReuse : Bool) (conn : Connection) :
    IO ReleaseDisposition :=
  pool.state.atomically do
    let st ← get
    if canReuse && st.life == .open then
      if let some (waiter, waiters) := st.waiters.dequeue? then
        set { st with
          waiters
          waiterCount := st.waiterCount - 1 }
        pure (.handoff waiter)
      else
        set { st with
          idle := conn :: st.idle
          idleCount := st.idleCount + 1
          idleCount_eq := by simp [st.idleCount_eq]
          active := st.active - 1 }
        pure .idle
    else
      let replace := st.life == .open
      set { st with active := st.active - 1, retiring := st.retiring + 1 }
      pure (.retire replace)

private def finishReplacement (pool : Pool)
    (result : Except Error Connection) : Async Unit := do
  match result with
  | .error error =>
    finishOpeningFailure pool error
    finishCloseIfDrained pool
  | .ok conn =>
    let waiterOrRetire ← pool.state.atomically do
      let st ← get
      match st.life with
      | .open =>
        if let some (waiter, waiters) := st.waiters.dequeue? then
          set { st with
            opening := st.opening - 1
            active := st.active + 1
            waiters
            waiterCount := st.waiterCount - 1 }
          pure (some (some waiter))
        else
          set { st with
            opening := st.opening - 1
            idle := conn :: st.idle
            idleCount := st.idleCount + 1
            idleCount_eq := by simp [st.idleCount_eq] }
          pure (some none)
      | .closing | .closed =>
        set { st with opening := st.opening - 1, retiring := st.retiring + 1 }
        pure none
    match waiterOrRetire with
    | some (some waiter) =>
      completeWaiter waiter (.ok conn)
    | some none => pure ()
    | none =>
      closeOne conn
      pool.state.atomically do
        modify fun st => { st with retiring := st.retiring - 1 }
      finishCloseIfDrained pool

private def release (pool : Pool) (conn : Connection) : Async Unit := do
  let canReuse ← reusable conn
  match ← beginRelease pool canReuse conn with
  | .idle => pure ()
  | .handoff waiter =>
    -- Active ownership transfers without an observable free slot.
    completeWaiter waiter (.ok conn)
  | .retire replace =>
    closeOne conn
    let shouldReplace ← pool.state.atomically do
      let st ← get
      -- With no demand, leave the failed slot vacant.  A later acquisition
      -- reserves and opens it itself.  Existing queued acquisitions already
      -- constitute demand and must be given a replacement now.
      let doReplace := replace && st.life == .open && !st.waiters.isEmpty
      set { st with
        retiring := st.retiring - 1
        opening := if doReplace then st.opening + 1 else st.opening }
      pure doReplace
    finishCloseIfDrained pool
    if shouldReplace then
      finishReplacement pool (← openOne pool.connectConfig pool.onNotice
        pool.config.statementCacheCapacity)

/-- An idle socket can be closed by its peer between release and its next
checkout.  Validate immediately before exposing it to user code; a stale
session is retired and replaced through the normal release path. -/
private def acquireReusable (pool : Pool) : Async (Except Error Connection) := do
  -- A failed idle entry is replaced synchronously, so the next attempt should
  -- select that fresh entry.  The finite bound is a final guard against a peer
  -- that repeatedly drops each replacement during acquisition.
  for _ in [:(pool.config.size + 1)] do
    match ← acquire pool with
    | .error error => return .error error
    | .ok conn =>
      if ← reusable conn then
        return .ok conn
      release pool conn
  pure (.error (.invariantViolation
    "connections repeatedly became unusable during acquisition"))

/-- Open all physical sessions concurrently.  Construction is all-or-nothing:
if one attempt fails, every successful peer is closed before returning. -/
def connect (connectConfig : ConnectConfig) (poolConfig : PoolConfig := {})
    (onNotice : ErrorFields → IO Unit := fun _ => pure ()) :
    Async (Except Error Pool) := do
  if poolConfig.size == 0 then return .error .invalidSize
  let mut tasks : Array (AsyncTask (Except Error Connection)) := #[]
  for _ in [:poolConfig.size] do
    tasks := tasks.push (← Async.toIO (openOne connectConfig onNotice
      poolConfig.statementCacheCapacity))
  let mut connections : Array Connection := #[]
  let mut firstError : Option Error := none
  for task in tasks do
    match ← Async.ofAsyncTask task with
    | .ok conn => connections := connections.push conn
    | .error error => if firstError.isNone then firstError := some error
  match firstError with
  | some error =>
    closeAll connections
    pure (.error error)
  | none =>
    let state ← Std.Mutex.new ({
      idle := connections.toList.reverse
      idleCount := connections.size
      idleCount_eq := by simp } : State)
    pure (.ok {
      config := poolConfig
      connectConfig
      onNotice
      state
      closeDone := ← IO.Promise.new })

/-- Parse a PostgreSQL URI and open a fixed-size pool. -/
def connectUri (uri : String) (poolConfig : PoolConfig := {})
    (onNotice : ErrorFields → IO Unit := fun _ => pure ()) :
    Async (Except Error Pool) := do
  match ConnectConfig.parseUri uri with
  | .ok config => connect config poolConfig onNotice
  | .error error => pure (.error (.connect error))

/-- Lease one physical session for the dynamic extent of `action`.  The
session is returned, reset, or retired even when `action` throws. -/
def withConnection (pool : Pool) (action : Connection → Async α) :
    Async (Except Error α) := do
  match ← acquireReusable pool with
  | .error error => pure (.error error)
  | .ok conn =>
    let result : Except IO.Error α ←
      try pure (Except.ok (← action conn))
      catch error => pure (Except.error error)
    release pool conn
    match result with
    | Except.ok value => pure (.ok value)
    | Except.error error => throw error

/-- Atomically snapshot pool occupancy. -/
def stats (pool : Pool) : Async Stats :=
  pool.state.atomically do
    let st ← get
    pure {
      configuredSize := pool.config.size
      idle := st.idleCount
      active := st.active
      opening := st.opening
      retiring := st.retiring
      queuedWaiters := st.waiterCount
      closing := st.life != .open }

/-- Idempotent graceful shutdown.  New and queued acquisitions are rejected;
the call completes after every scoped borrower returns and every physical
session has closed. -/
def close (pool : Pool) : Async Unit := do
  let (leader, idle, idleCount, waiters) ← pool.state.atomically do
    let st ← get
    match st.life with
    | .open =>
      set { st with
        life := .closing
        idle := []
        idleCount := 0
        idleCount_eq := by simp
        waiters := ∅
        waiterCount := 0
        retiring := st.retiring + st.idleCount }
      pure (true, st.idle, st.idleCount, st.waiters.toArray)
    | .closing | .closed => pure (false, [], 0, #[])
  if leader then
    for waiter in waiters do
      completeWaiter waiter (.error .closed)
    closeAll idle.toArray
    pool.state.atomically do
      modify fun st => { st with retiring := st.retiring - idleCount }
    finishCloseIfDrained pool
  discard <| await pool.closeDone

end Pool

end Pg
