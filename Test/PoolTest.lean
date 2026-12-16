import Std.Async.TCP
import Pg.Pool
import Test.Support.Backend

/-!
Hermetic connection-pool tests.  The fake PostgreSQL server uses real
loopback sockets and exposes explicit gates so concurrency, FIFO admission,
transaction cleanup, retirement, and shutdown races do not depend on timing.
-/

open Std.Async
open Pg
open Pg.Protocol
open Pg.TestSupport
open Pg.TestSupport.Be

def expect (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

private def runAsync (action : Async α) : IO α := action.block

partial def readAtLeast (client : TCP.Socket.Client) (n : Nat)
    (acc : ByteArray := ByteArray.empty) : IO ByteArray := do
  if acc.size ≥ n then return acc
  match ← (client.recv? 8192).block with
  | none => throw (IO.userError "pool fake server: unexpected EOF")
  | some chunk => readAtLeast client n (acc ++ chunk)

def readStartup (client : TCP.Socket.Client) : IO Unit := do
  let head ← readAtLeast client 4
  let some len := getUInt32? head 0
    | throw (IO.userError "pool fake server: short startup")
  let startup ← readAtLeast client len.toNat head
  expect (getUInt32? startup 4 == some protocolVersion)
    "pool fake server: startup version"

structure ServerConn where
  client : TCP.Socket.Client
  pending : IO.Ref (Array RawMessage)
  decode : IO.Ref DecodeState

def ServerConn.mk' (client : TCP.Socket.Client) : IO ServerConn := do
  pure { client, pending := ← IO.mkRef #[], decode := ← IO.mkRef {} }

partial def ServerConn.readMsg (conn : ServerConn) : IO RawMessage := do
  let queued ← conn.pending.get
  if !queued.isEmpty then
    conn.pending.set (queued.extract 1 queued.size)
    return queued[0]!
  match ← (conn.client.recv? 8192).block with
  | none => throw (IO.userError "pool fake server: unexpected EOF")
  | some chunk =>
    let state ← conn.decode.get
    match state.feed chunk with
    | .error error => throw (IO.userError s!"pool fake server: {error}")
    | .ok fed =>
      let (messages, rest) := fed.take
      conn.decode.set rest
      conn.pending.set messages
      conn.readMsg

def send (client : TCP.Socket.Client) (bytes : ByteArray) : IO Unit :=
  (client.send bytes).block

def queryText (message : RawMessage) : String :=
  (String.fromUTF8? (message.payload.extract 0 (message.payload.size - 1))).getD ""

def queryResult (value : String) : ByteArray :=
  rowDescription #[col "value" 25] ++ row #[value] ++
    commandComplete "SELECT 1" ++ readyForQuery 'I'

def firstCell? (result : Except Pg.Error (Array Pg.Rows)) : Option ByteArray :=
  result.toOption.bind fun results =>
    results[0]?.bind fun rows =>
      rows.rows[0]?.bind fun cells => cells[0]?.bind id

def mkServer (backlog : UInt32 := 128) : IO (TCP.Socket.Server × UInt16) := do
  let server ← TCP.Socket.Server.mk
  server.bind (.v4 { addr := Std.Net.IPv4Addr.ofParts 127 0 0 1, port := 0 })
  server.listen backlog
  match ← server.getSockName with
  | .v4 address => pure (server, address.port)
  | .v6 _ => throw (IO.userError "pool fake server: unexpected IPv6 loopback")

structure ServerControl where
  blocked : Std.CloseableChannel Nat
  releaseBlocked : IO.Promise Unit
  rollbacks : Std.CloseableChannel Nat
  terminated : Std.CloseableChannel Nat

def ServerControl.new : IO ServerControl := do
  pure {
    blocked := ← Std.CloseableChannel.new
    releaseBlocked := ← IO.Promise.new
    rollbacks := ← Std.CloseableChannel.new
    terminated := ← Std.CloseableChannel.new
  }

partial def serveSession (client : TCP.Socket.Client) (id : Nat)
    (control : ServerControl) : IO Unit := do
  readStartup client
  let conn ← ServerConn.mk' client
  send client (authOk ++ backendKeyData (UInt32.ofNat (1000 + id))
    (putUInt32 ByteArray.empty (UInt32.ofNat id)) ++ readyForQuery 'I')
  let rec loop (tx : Char) : IO Unit := do
    let message ← conn.readMsg
    if message.tag == 88 then
      discard <| control.terminated.trySend id
      (client.shutdown).block
    else if message.tag != 81 then
      throw (IO.userError s!"pool fake server: unexpected frontend tag {message.tag}")
    else
      let sql := queryText message
      if sql == "DIE" then
        (client.shutdown).block
      else if sql == "BLOCK" then
        discard <| control.blocked.trySend id
        match control.releaseBlocked.result?.get with
        | none => throw (IO.userError "pool fake server: BLOCK gate dropped")
        | some () =>
          send client (queryResult s!"backend-{id}")
          loop tx
      else if sql == "BEGIN" then
        send client (commandComplete "BEGIN" ++ readyForQuery 'T')
        loop 'T'
      else if sql == "ROLLBACK" then
        discard <| control.rollbacks.trySend id
        send client (commandComplete "ROLLBACK" ++ readyForQuery 'I')
        loop 'I'
      else if sql == "SERVER ERROR" then
        send client (errorResponse "ERROR" "22000" "ordinary failure" ++ readyForQuery tx)
        loop tx
      else
        send client (queryResult s!"backend-{id}")
        loop tx
  loop 'I'

def serveSessions (server : TCP.Socket.Server) (count : Nat)
    (control : ServerControl) : IO Unit := do
  let mut sessions := #[]
  for id in [0:count] do
    let client ← server.accept.block
    sessions := sessions.push (← IO.asTask (serveSession client id control))
  for session in sessions do
    match session.get with
    | .ok () => pure ()
    | .error error => throw error

def connectConfig (port : UInt16) : ConnectConfig :=
  { host := "127.0.0.1", port, user := "pool-test" }

def receive (channel : Std.CloseableChannel α) (label : String) : IO α := do
  match (← channel.recv).get with
  | some value => pure value
  | none => throw (IO.userError s!"{label}: channel closed")

def awaitPromise (promise : IO.Promise Unit) (label : String) : IO Unit := do
  match promise.result?.get with
  | some () => pure ()
  | none => throw (IO.userError s!"{label}: promise dropped")

def awaitTask (task : AsyncTask α) (label : String) : IO α := do
  try
    runAsync (Async.ofAsyncTask task)
  catch error =>
    throw (IO.userError s!"{label}: {error}")

def openPool (port : UInt16) (cfg : PoolConfig) : IO Pool := do
  match ← runAsync (Pool.connect (connectConfig port) cfg) with
  | .ok pool => pure pool
  | .error _ => throw (IO.userError "pool unexpectedly failed to connect")

def queryThroughPool (pool : Pool) (sql : String) :
    IO (Except Pool.Error (Except Pg.Error (Array Pg.Rows))) :=
  runAsync (Pool.withConnection pool fun connection => connection.query sql)

def who (pool : Pool) : IO String := do
  match ← queryThroughPool pool "WHO" with
  | .error _ => throw (IO.userError "WHO failed to acquire a pool connection")
  | .ok (.error error) => throw (IO.userError s!"WHO query failed: {error}")
  | .ok (.ok rows) =>
    let some bytes := firstCell? (.ok rows)
      | throw (IO.userError "WHO returned no cell")
    let some value := String.fromUTF8? bytes
      | throw (IO.userError "WHO returned invalid UTF-8")
    pure value

def expectQuerySuccess
    (result : Except Pool.Error (Except Pg.Error (Array Pg.Rows)))
    (label : String) : IO Unit := do
  match result with
  | .ok (.ok _) => pure ()
  | .ok (.error error) => throw (IO.userError s!"{label}: query error {error}")
  | .error _ => throw (IO.userError s!"{label}: pool error")

partial def waitForStats (pool : Pool) (predicate : Pool.Stats → Bool)
    (label : String) (fuel : Nat := 2000) : IO Pool.Stats := do
  let current ← runAsync (Pool.stats pool)
  if predicate current then
    pure current
  else if fuel == 0 then
    throw (IO.userError
      s!"{label}: stats never reached requested state (idle={current.idle}, active={current.active}, queued={current.queuedWaiters}, opening={current.opening}, retiring={current.retiring}, closing={current.closing})")
  else
    runAsync (Std.Async.sleep (Std.Time.Millisecond.Offset.ofNat 1))
    waitForStats pool predicate label (fuel - 1)

def finishServer (task : Task (Except IO.Error Unit)) (label : String) : IO Unit := do
  match task.get with
  | .ok () => pure ()
  | .error error => throw (IO.userError s!"{label}: {error}")

def invalidConfigurationTest : IO Unit := do
  match ← runAsync (Pool.connect
      { host := "127.0.0.1", port := 1, user := "pool-test" }
      { size := 0 }) with
  | .error .invalidSize => pure ()
  | _ => throw (IO.userError "zero-sized pool was not rejected before connecting")

def concurrencyBoundTest : IO Unit := do
  let (server, port) ← mkServer
  let control ← ServerControl.new
  let serverTask ← IO.asTask (serveSessions server 2 control)
  let pool ← openPool port { size := 2, acquireTimeoutMs := 2000, maxWaiters := 8 }
  let initial ← runAsync (Pool.stats pool)
  expect (initial.configuredSize == 2 && initial.idle == 2 && initial.active == 0)
    "eager pool did not publish two idle connections"

  let mut callers := #[]
  for _ in [0:4] do
    callers := callers.push (← Async.toIO
      (Pool.withConnection pool fun connection => connection.query "BLOCK"))

  let first ← receive control.blocked "first blocked query"
  let second ← receive control.blocked "second blocked query"
  expect (first != second) "two active leases used the same physical connection"
  let saturated ← waitForStats pool
    (fun stats => stats.active == 2 && stats.queuedWaiters == 2)
    "fixed concurrency bound"
  expect (saturated.idle == 0 && saturated.opening == 0 && saturated.retiring == 0)
    "saturated pool accounting"

  discard <| control.releaseBlocked.resolve ()
  for i in [0:callers.size] do
    expectQuerySuccess (← awaitTask callers[i]! s!"blocked caller {i}")
      s!"blocked caller {i}"
  -- Both queued callers reached the server only after the initial pair
  -- returned their leases.
  discard <| receive control.blocked "third blocked query"
  discard <| receive control.blocked "fourth blocked query"
  let drained ← waitForStats pool
    (fun stats => stats.idle == 2 && stats.active == 0 && stats.queuedWaiters == 0)
    "pool drain"
  expect (drained.configuredSize == 2) "configured size changed while draining"
  runAsync (Pool.close pool)
  finishServer serverTask "concurrency server"

def fifoTest : IO Unit := do
  let (server, port) ← mkServer
  let control ← ServerControl.new
  let serverTask ← IO.asTask (serveSessions server 1 control)
  let pool ← openPool port { size := 1, acquireTimeoutMs := 2000, maxWaiters := 8 }
  let held ← IO.Promise.new
  let release ← IO.Promise.new
  let order ← IO.mkRef (#[] : Array Nat)
  let holder ← Async.toIO <| Pool.withConnection pool fun _ => do
    discard <| held.resolve ()
    await release
  awaitPromise held "FIFO holder acquisition"

  let waiterOne ← Async.toIO <| Pool.withConnection pool fun _ => order.modify (fun xs => xs.push 1)
  discard <| waitForStats pool (fun stats => stats.queuedWaiters == 1) "first FIFO waiter"
  let waiterTwo ← Async.toIO <| Pool.withConnection pool fun _ => order.modify (fun xs => xs.push 2)
  discard <| waitForStats pool (fun stats => stats.queuedWaiters == 2) "second FIFO waiter"
  discard <| release.resolve ()
  match ← awaitTask holder "FIFO holder" with
  | .ok () => pure ()
  | .error _ => throw (IO.userError "FIFO holder returned a pool error")
  for (task, label) in #[(waiterOne, "first"), (waiterTwo, "second")] do
    match ← awaitTask task s!"{label} FIFO waiter" with
    | .ok () => pure ()
    | .error _ => throw (IO.userError s!"{label} FIFO waiter returned a pool error")
  expect ((← order.get) == #[1, 2]) "pool waiters were not admitted in FIFO order"
  runAsync (Pool.close pool)
  finishServer serverTask "FIFO server"

def boundedQueueAndTimeoutTest : IO Unit := do
  let (server, port) ← mkServer
  let control ← ServerControl.new
  let serverTask ← IO.asTask (serveSessions server 1 control)
  let pool ← openPool port { size := 1, acquireTimeoutMs := 150, maxWaiters := 1 }
  let held ← IO.Promise.new
  let release ← IO.Promise.new
  let holder ← Async.toIO <| Pool.withConnection pool fun _ => do
    discard <| held.resolve ()
    await release
  awaitPromise held "bounded-queue holder acquisition"
  let queued ← Async.toIO <| Pool.withConnection pool fun _ => pure ()
  discard <| waitForStats pool (fun stats => stats.queuedWaiters == 1) "bounded queue fill"
  match ← runAsync (Pool.withConnection pool fun _ => pure ()) with
  | .error (.waitQueueFull 1) => pure ()
  | _ => throw (IO.userError "full waiter queue did not reject the next caller")
  match ← awaitTask queued "timed waiter" with
  | .error (.acquireTimeout 150) => pure ()
  | _ => throw (IO.userError "queued caller did not report its configured timeout")
  discard <| waitForStats pool (fun stats => stats.queuedWaiters == 0)
    "timed waiter withdrawal"
  discard <| release.resolve ()
  match ← awaitTask holder "bounded-queue holder" with
  | .ok () => pure ()
  | .error _ => throw (IO.userError "bounded-queue holder returned a pool error")
  runAsync (Pool.close pool)
  finishServer serverTask "bounded-queue server"

/-- Every queued acquisition creates a long-lived timeout.  Fast handoff must
cancel the losing timer immediately; repeating the wave catches leaked
selector registrations and unresolved losing computations without depending
on a short timing threshold. -/
def timeoutLoserCleanupTest : IO Unit := do
  let (server, port) ← mkServer
  let control ← ServerControl.new
  let serverTask ← IO.asTask (serveSessions server 1 control)
  let waveSize := 64
  let waveCount := 4
  let pool ← openPool port {
    size := 1, acquireTimeoutMs := 60000, maxWaiters := waveSize }
  let completed ← IO.mkRef 0
  for wave in [0:waveCount] do
    let held ← IO.Promise.new
    let release ← IO.Promise.new
    let holder ← Async.toIO <| Pool.withConnection pool fun _ => do
      discard <| held.resolve ()
      await release
    awaitPromise held s!"timeout-loser wave {wave} holder"
    let mut callers := #[]
    for _ in [0:waveSize] do
      callers := callers.push (← Async.toIO <| Pool.withConnection pool fun _ =>
        completed.modify (fun count => count + 1))
    discard <| waitForStats pool (fun stats => stats.queuedWaiters == waveSize)
      s!"timeout-loser wave {wave} queued"
    discard <| release.resolve ()
    match ← awaitTask holder s!"timeout-loser wave {wave} holder" with
    | .ok () => pure ()
    | .error _ => throw (IO.userError s!"timeout-loser wave {wave} holder failed")
    for i in [0:callers.size] do
      match ← awaitTask callers[i]! s!"timeout-loser wave {wave} caller {i}" with
      | .ok () => pure ()
      | .error _ =>
        throw (IO.userError s!"timeout-loser wave {wave} caller {i} failed")
    discard <| waitForStats pool
      (fun stats => stats.idle == 1 && stats.active == 0 && stats.queuedWaiters == 0)
      s!"timeout-loser wave {wave} drain"
  expect ((← completed.get) == waveSize * waveCount)
    "fast handoff wave lost or duplicated a callback"
  runAsync (Pool.close pool)
  finishServer serverTask "timeout-loser server"

def cleanupAndReuseTest : IO Unit := do
  let (server, port) ← mkServer
  let control ← ServerControl.new
  let serverTask ← IO.asTask (serveSessions server 1 control)
  let pool ← openPool port { size := 1, acquireTimeoutMs := 1000, maxWaiters := 4 }
  expect ((← who pool) == "backend-0") "initial backend identity"

  match ← runAsync (Pool.withConnection pool fun connection => connection.exec "BEGIN") with
  | .ok (.ok _) => pure ()
  | _ => throw (IO.userError "BEGIN through pool failed")
  expect ((← receive control.rollbacks "automatic rollback") == 0)
    "pool did not roll back the borrowed backend"
  expect ((← who pool) == "backend-0") "rollback unnecessarily replaced the backend"

  match ← queryThroughPool pool "SERVER ERROR" with
  | .ok (.error (.server fields)) =>
    expect (fields.sqlState? == some "22000") "ordinary server error SQLSTATE"
  | _ => throw (IO.userError "ordinary server error had the wrong pool/query shape")
  expect ((← who pool) == "backend-0")
    "ordinary statement error unnecessarily replaced the backend"

  let callbackThrew ← try
      discard <| runAsync (Pool.withConnection pool fun _ =>
        (throw (IO.userError "intentional callback failure") : Async Unit))
      pure false
    catch error =>
      expect ((toString error).contains "intentional callback failure")
        "callback exception changed during cleanup"
      pure true
  expect callbackThrew "callback exception did not propagate"
  expect ((← who pool) == "backend-0")
    "callback exception leaked or replaced a healthy connection"
  runAsync (Pool.close pool)
  finishServer serverTask "cleanup server"

def replacementTest : IO Unit := do
  let (server, port) ← mkServer
  let control ← ServerControl.new
  let serverTask ← IO.asTask (serveSessions server 2 control)
  let pool ← openPool port { size := 1, acquireTimeoutMs := 1000, maxWaiters := 4 }
  expect ((← who pool) == "backend-0") "replacement test initial backend"
  match ← queryThroughPool pool "DIE" with
  | .ok (.error _) => pure ()
  | _ => throw (IO.userError "dead backend did not return the original query error")
  let afterDeath ← runAsync (Pool.stats pool)
  expect (afterDeath.idle == 0 && afterDeath.active == 0 &&
      afterDeath.opening == 0 && afterDeath.retiring == 0)
    "dead backend returned to the idle set"
  expect ((← who pool) == "backend-1")
    "next checkout did not replace the dead backend"
  let restored ← runAsync (Pool.stats pool)
  expect (restored.idle == 1 && restored.opening == 0 && restored.retiring == 0)
    "replacement did not restore fixed pool capacity"
  runAsync (Pool.close pool)
  finishServer serverTask "replacement server"

/-- Close a session only after its first lease has returned to the pool, then
accept the replacement opened by the next checkout.  The client test waits on
the connection's monotonic `closeDone` signal, so no scheduler delay is used to
guess when the background reader has observed EOF. -/
def serveIdlePeerDisconnect (server : TCP.Socket.Server) (control : ServerControl)
    (closeIdle : IO.Promise Unit) : IO Unit := do
  let initial ← server.accept.block
  readStartup initial
  let conn ← ServerConn.mk' initial
  send initial (authOk ++ backendKeyData 2000 (putUInt32 ByteArray.empty 0) ++
    readyForQuery 'I')
  let message ← conn.readMsg
  expect (message.tag == 81 && queryText message == "WHO")
    "idle-disconnect server expected the initial WHO query"
  send initial (queryResult "backend-0")
  awaitPromise closeIdle "idle-disconnect close gate"
  (initial.shutdown).block

  let replacement ← server.accept.block
  serveSession replacement 1 control

/-- A peer failure observed while a physical connection is idle must be
filtered at checkout.  User SQL is not sent to the stale session; the vacant
slot is opened and the same checkout runs on that replacement. -/
def idlePeerDisconnectTest : IO Unit := do
  let (server, port) ← mkServer
  let control ← ServerControl.new
  let closeIdle ← IO.Promise.new
  let serverTask ← IO.asTask (serveIdlePeerDisconnect server control closeIdle)
  let pool ← openPool port { size := 1, acquireTimeoutMs := 1000, maxWaiters := 4 }
  let captured ← IO.mkRef (none : Option Connection)

  let first ← runAsync <| Pool.withConnection pool fun connection => do
    captured.set (some connection)
    connection.query "WHO"
  expectQuerySuccess first "idle-disconnect initial query"
  let returned ← runAsync (Pool.stats pool)
  expect (returned.idle == 1 && returned.active == 0)
    "idle-disconnect connection was not idle before peer close"

  let some stale ← captured.get
    | throw (IO.userError "idle-disconnect test did not capture its connection")
  discard <| closeIdle.resolve ()
  awaitPromise stale.closeDone "idle-disconnect client close signal"

  expect ((← who pool) == "backend-1")
    "idle-disconnect checkout exposed the stale backend"
  let restored ← runAsync (Pool.stats pool)
  expect (restored.idle == 1 && restored.active == 0 &&
      restored.opening == 0 && restored.retiring == 0)
    "idle-disconnect replacement did not restore pool occupancy"
  runAsync (Pool.close pool)
  finishServer serverTask "idle-disconnect server"

def serveFailedReplacementCohort (server : TCP.Socket.Server)
    (control : ServerControl) (replacementStarted failReplacement : IO.Promise Unit) :
    IO Unit := do
  let initial ← server.accept.block
  let initialTask ← IO.asTask (serveSession initial 0 control)
  let failing ← server.accept.block
  let failingTask ← IO.asTask do
    readStartup failing
    discard <| replacementStarted.resolve ()
    awaitPromise failReplacement "replacement failure gate"
    (failing.shutdown).block
  let recovered ← server.accept.block
  let recoveredTask ← IO.asTask (serveSession recovered 2 control)
  finishServer initialTask "initial cohort session"
  finishServer failingTask "failed cohort replacement"
  finishServer recoveredTask "recovered cohort session"

def failedReplacementCohortTest : IO Unit := do
  let (server, port) ← mkServer
  let control ← ServerControl.new
  let replacementStarted ← IO.Promise.new
  let failReplacement ← IO.Promise.new
  let serverTask ← IO.asTask
    (serveFailedReplacementCohort server control replacementStarted failReplacement)
  let pool ← openPool port { size := 1, acquireTimeoutMs := 2000, maxWaiters := 4 }
  match ← queryThroughPool pool "DIE" with
  | .ok (.error _) => pure ()
  | _ => throw (IO.userError "cohort setup did not retire the initial backend")
  let waiterOne ← Async.toIO (Pool.withConnection pool fun _ => pure ())
  awaitPromise replacementStarted "replacement startup"
  let waiterTwo ← Async.toIO (Pool.withConnection pool fun _ => pure ())
  discard <| waitForStats pool (fun stats => stats.opening == 1 && stats.queuedWaiters == 1)
    "waiters behind in-flight replacement"
  discard <| failReplacement.resolve ()
  for (task, label) in #[(waiterOne, "first"), (waiterTwo, "second")] do
    match ← awaitTask task s!"{label} replacement waiter" with
    | .error (.connect _) => pure ()
    | _ => throw (IO.userError s!"{label} replacement waiter was not woken on open failure")
  let vacant ← runAsync (Pool.stats pool)
  expect (vacant.idle == 0 && vacant.active == 0 && vacant.opening == 0 &&
      vacant.retiring == 0 && vacant.queuedWaiters == 0)
    "failed replacement leaked occupancy or waiter tickets"
  expect ((← who pool) == "backend-2")
    "checkout after replacement failure did not retry the vacant slot"
  runAsync (Pool.close pool)
  finishServer serverTask "failed-replacement cohort server"

inductive Recovery where
  | healthyReturns
  | replacementSucceeds
  | replacementFails
  deriving BEq

/-- Gate both the caller's startup failure and the subsequent replacement
so the test controls which producer hands off to the queued waiter. -/
def serveIndependentOpeningFailure (server : TCP.Socket.Server)
    (control : ServerControl) (openingStarted failOpening allowReplacement : IO.Promise Unit)
    (recovery : Recovery) : IO Unit := do
  let first ← server.accept.block
  let firstTask ← IO.asTask (serveSession first 0 control)
  let second ← server.accept.block
  let secondTask ← IO.asTask (serveSession second 1 control)
  let failing ← server.accept.block
  let failingTask ← IO.asTask do
    readStartup failing
    discard <| openingStarted.resolve ()
    awaitPromise failOpening "independent opening failure gate"
    (failing.shutdown).block
  let replacement ← server.accept.block
  awaitPromise allowReplacement "independent replacement gate"
  if recovery == .replacementFails then
    readStartup replacement
    replacement.shutdown.block
    serveSession (← server.accept.block) 4 control
  else
    serveSession replacement 3 control
  finishServer firstTask "independent producer first session"
  finishServer secondTask "independent producer second session"
  finishServer failingTask "independent producer failed opening"

/-- A failed direct opening must leave the FIFO ticket attached to a real
producer even if the healthy lease never returns and timeouts are off. -/
def independentProducerFailureTest (recovery : Recovery) : IO Unit := do
  let (server, port) ← mkServer
  let control ← ServerControl.new
  let openingStarted ← IO.Promise.new
  let failOpening ← IO.Promise.new
  let allowReplacement ← IO.Promise.new
  let serverTask ← IO.asTask
    (serveIndependentOpeningFailure server control openingStarted failOpening allowReplacement
      recovery)
  let pool ← openPool port { size := 2, acquireTimeoutMs := 0, maxWaiters := 4 }

  let healthyHeld ← IO.Promise.new
  let releaseHealthy ← IO.Promise.new
  let healthy ← Async.toIO <| Pool.withConnection pool fun connection => do
    match ← connection.query "WHO" with
    | .error error => throw (IO.userError s!"healthy producer query: {error}")
    | .ok _ => discard <| healthyHeld.resolve ()
    await releaseHealthy
  awaitPromise healthyHeld "independent healthy lease"

  -- With one session held, this must select and retire the other initial
  -- physical connection, leaving one active producer and one vacant slot.
  match ← queryThroughPool pool "DIE" with
  | .ok (.error _) => pure ()
  | _ => throw (IO.userError "independent producer setup did not retire one backend")
  let vacant ← runAsync (Pool.stats pool)
  expect (vacant.active == 1 && vacant.idle == 0 && vacant.opening == 0 &&
      vacant.retiring == 0 && vacant.queuedWaiters == 0)
    "independent producer setup occupancy"

  -- This caller owns the vacant slot's direct opening.  Once it is visibly
  -- in flight, a later caller receives a FIFO ticket because the healthy
  -- lease and opening together account for both configured slots.
  let opener ← Async.toIO (Pool.withConnection pool fun _ => pure ())
  awaitPromise openingStarted "independent opening started"
  let waiter ← Async.toIO
    (Pool.withConnection pool fun connection => connection.query "WHO")
  discard <| waitForStats pool
    (fun stats => stats.active == 1 && stats.opening == 1 && stats.queuedWaiters == 1)
    "independent FIFO waiter queued"
  discard <| failOpening.resolve ()
  match ← awaitTask opener "independent failed opener" with
  | .error (.connect _) => pure ()
  | _ => throw (IO.userError "failed opening did not reach its owning caller")

  let afterFailure ← waitForStats pool
    (fun stats => stats.active == 1 && stats.opening == 1 &&
      stats.queuedWaiters == 1 && stats.idle == 0)
    "independent waiter survived opening failure with a replacement reserved"
  expect (afterFailure.retiring == 0) "failed opener left a retiring slot"
  match recovery with
  | .healthyReturns =>
    -- The healthy producer can still win the handoff while startup is pending.
    discard <| releaseHealthy.resolve ()
    expectQuerySuccess (← awaitTask waiter "independent surviving waiter")
      "independent surviving waiter"
    discard <| allowReplacement.resolve ()
  | .replacementSucceeds | .replacementFails =>
    let later ← Async.toIO
      (Pool.withConnection pool fun connection => connection.query "WHO")
    discard <| waitForStats pool (fun stats => stats.queuedWaiters == 2)
      "subsequent caller queued behind original ticket"
    discard <| allowReplacement.resolve ()
    if recovery == .replacementSucceeds then
      discard <| waitForStats pool (fun stats =>
        stats.active == 1 && stats.queuedWaiters == 0 && stats.idle == 1)
        "spare slot served both callers while healthy lease held"
      for task in #[waiter, later] do
        let result ← awaitTask task "recovered waiter"
        expectQuerySuccess result "recovered waiter"
        expect (result.toOption.bind firstCell? == some "backend-3".toUTF8)
          "queued caller did not use the recovered session"
    else
      discard <| waitForStats pool (fun stats =>
        stats.active == 1 && stats.queuedWaiters == 0 && stats.opening == 0 && stats.idle == 0)
        "failed replacement drained both tickets without retrying in a loop"
      for task in #[waiter, later] do
        match ← awaitTask task "failed replacement waiter" with
        | .error (.connect _) => pure ()
        | _ => throw (IO.userError "failed replacement did not report the connection error")
      expect ((← who pool) == "backend-4") "next caller did not reopen vacant slot"
    discard <| releaseHealthy.resolve ()
  match ← awaitTask healthy "independent healthy producer" with
  | .ok () => pure ()
  | .error _ => throw (IO.userError "healthy producer failed while returning its lease")
  let drained ← waitForStats pool
    (fun stats => stats.idle == 2 && stats.active == 0 &&
      stats.opening == 0 && stats.queuedWaiters == 0)
    "independent producer drain"
  expect (drained.retiring == 0) "independent producer drain left retiring work"
  runAsync (Pool.close pool)
  finishServer serverTask "independent producer server"

def gracefulCloseTest : IO Unit := do
  let (server, port) ← mkServer
  let control ← ServerControl.new
  let serverTask ← IO.asTask (serveSessions server 1 control)
  let pool ← openPool port { size := 1, acquireTimeoutMs := 1000, maxWaiters := 4 }
  let held ← IO.Promise.new
  let release ← IO.Promise.new
  let holder ← Async.toIO <| Pool.withConnection pool fun _ => do
    discard <| held.resolve ()
    await release
  awaitPromise held "close holder acquisition"
  let queued ← Async.toIO (Pool.withConnection pool fun _ => pure ())
  discard <| waitForStats pool (fun stats => stats.queuedWaiters == 1)
    "waiter queued before close"
  let closeOne ← Async.toIO (Pool.close pool)
  let closeTwo ← Async.toIO (Pool.close pool)
  discard <| waitForStats pool (fun stats => stats.closing) "pool entering close"
  match ← awaitTask queued "waiter rejected by close" with
  | .error .closed => pure ()
  | _ => throw (IO.userError "queued waiter was not woken with pool-closed")
  match ← runAsync (Pool.withConnection pool fun _ => pure ()) with
  | .error .closed => pure ()
  | _ => throw (IO.userError "closing pool accepted a new callback")
  discard <| release.resolve ()
  match ← awaitTask holder "close holder" with
  | .ok () => pure ()
  | .error _ => throw (IO.userError "active lease failed solely because pool closed")
  awaitTask closeTwo "second concurrent close"
  awaitTask closeOne "first concurrent close"
  runAsync (Pool.close pool)
  finishServer serverTask "graceful-close server"

def servePartialStartupFailure (server : TCP.Socket.Server) : IO Unit := do
  let healthy ← server.accept.block
  let healthyTask ← IO.asTask do
    readStartup healthy
    let connection ← ServerConn.mk' healthy
    send healthy (authOk ++ readyForQuery 'I')
    let message ← connection.readMsg
    expect (message.tag == 88)
      "successful eager peer was not terminated after another peer failed"
    (healthy.shutdown).block
  let failed ← server.accept.block
  let failedTask ← IO.asTask do
    readStartup failed
    (failed.shutdown).block
  finishServer healthyTask "healthy eager peer"
  finishServer failedTask "failed eager peer"

def eagerFailureCleanupTest : IO Unit := do
  let (server, port) ← mkServer
  let serverTask ← IO.asTask (servePartialStartupFailure server)
  match ← runAsync (Pool.connect (connectConfig port)
      { size := 2, acquireTimeoutMs := 1000, maxWaiters := 4 }) with
  | .error (.connect _) => pure ()
  | .error _ => throw (IO.userError "eager startup returned the wrong pool error")
  | .ok pool =>
    runAsync (Pool.close pool)
    throw (IO.userError "partially successful eager startup returned a pool")
  finishServer serverTask "partial eager startup server"

def main : IO Unit := do
  IO.println "pool: invalid configuration"
  invalidConfigurationTest
  IO.println "pool: concurrency bound"
  concurrencyBoundTest
  IO.println "pool: FIFO"
  fifoTest
  IO.println "pool: queue bound and timeout"
  boundedQueueAndTimeoutTest
  IO.println "pool: timeout loser cleanup"
  timeoutLoserCleanupTest
  IO.println "pool: cleanup and reuse"
  cleanupAndReuseTest
  IO.println "pool: replacement"
  replacementTest
  IO.println "pool: idle peer disconnect"
  idlePeerDisconnectTest
  IO.println "pool: failed replacement cohort"
  failedReplacementCohortTest
  IO.println "pool: independent producer opening failure"
  independentProducerFailureTest .healthyReturns
  independentProducerFailureTest .replacementSucceeds
  independentProducerFailureTest .replacementFails
  IO.println "pool: graceful close"
  gracefulCloseTest
  IO.println "pool: eager failure cleanup"
  eagerFailureCleanupTest
  IO.println "all pool assertions passed"
