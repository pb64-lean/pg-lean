module

public import Std.Async.TCP
public import Std.Async.DNS
public import Std.Async.Timer
public import Std.Async.Select
public import Std.Sync.Mutex
public import Std.Sync.Channel
public import Std.Time
public import Pg.Protocol.Machine
public import Pg.Sasl.Scram
public import Tls.Client
public import Pg.Tls.ClientCredentials
public import Pg.Tls.TrustStore
public import Pg.Config
public import Pg.Error
public import Pg.StatementCache
public import Pg.Types.Codec
import HaclStar.Random

public section

namespace Pg

open Std.Async
open Pg.Protocol

/-!
The cooperative shell over the pure `Machine`.  One reader owns socket reads,
one writer owns socket writes, and a short coordinator mutex sequences bounded
machine/routing transitions, TLS record advancement, and FIFO insertion. Public
operations may therefore pipeline concurrently without holding a worker or a
mutex while waiting for the peer. Caller tags are erased by
`Machine.tagged_feed_fifo`, so routing is a refinement of the machine's verified
FIFO rather than a second protocol implementation.
-/

structure Notification where
  processId : UInt32
  channel : String
  payload : String
  deriving Repr, BEq, Inhabited

/-- One statement's results (simple query protocol). -/
structure Rows where
  columns : Array ColumnDesc := #[]
  rows : Array (Array (Option ByteArray)) := #[]
  /-- CommandComplete tag, e.g. "SELECT 1"; "EMPTY" for an empty query. -/
  tag : String := ""
  deriving Repr, Inhabited

namespace Rows

/-- Typed cell access: `rs.get (α := Int) row col` decodes via the column's
declared OID and wire format. -/
def get (rs : Rows) (row col : Nat) [PgDecode α] : Except String α := do
  let some r := rs.rows[row]? | throw s!"row {row} out of range"
  let some cd := rs.columns[col]? | throw s!"column {col} out of range"
  let some v := r[col]? | throw s!"column {col} missing in row"
  decodeValue cd.typeOid cd.format v

def columnIndex? (rs : Rows) (name : String) : Option Nat :=
  rs.columns.findIdx? (·.name == name)

def getByName (rs : Rows) (row : Nat) (name : String) [PgDecode α] : Except String α := do
  let some col := rs.columnIndex? name | throw s!"no column named {name}"
  rs.get row col

end Rows

/-- One statement's results while each DataRow still owns its backend payload.
This representation is used by checked prepared decoders that can consume
fixed-width cells by span.  The ordinary `Rows` API materializes it before
returning to callers. -/
structure SpanRows where
  columns : Array ColumnDesc := #[]
  rows : Array Protocol.DataRowSpans := #[]
  tag : String := ""
  deriving Repr, Inhabited

namespace SpanRows

def materialize (rs : @& SpanRows) : Rows := {
  columns := rs.columns
  rows := rs.rows.map (fun row => row.materialize)
  tag := rs.tag
}

end SpanRows

/-!
Awaiting a call's plain `IO.Promise` through the generic `MonadAwait` instance
schedules a task solely to wrap its PostgreSQL result in `Except.ok`.
`Promise.result!` would add another synchronous map to unwrap `Option`; the
specialized await below combines both constant-time conversions in one map.
The surrounding `Async` bind remains asynchronous, so no caller-side parser,
ordinary-result fold, or user continuation runs inline.
-/
private abbrev CallResult := Except Error (Array Machine.Event)

/-- Logical pre-optimization payload retained for fold equivalence and
differential tests.  Production span completions now contain `SpanRows`
directly. -/
structure SpanCallPayload where
  events : Array Machine.Event := #[]
  rows : Array Protocol.DataRowSpans := #[]

/-- Completion result for a retained-row call.  Routing folds the result
metadata before resolving the Promise; DataRows remain in their owning span
representation until the caller decodes or materializes them. -/
abbrev SpanCallResult := Except Error SpanRows

/-- Internal state for folding retained-span metadata before resolving the
caller's Promise.  Once a server error is observed it remains the result,
matching the former post-Promise fold's first-error behavior. -/
private inductive SpanResultFoldState where
  | initial
  | value (columns : Array ColumnDesc) (tag : String)
  | serverError (fields : ErrorFields)

namespace SpanResultFoldState

@[inline] private def observe (state : SpanResultFoldState)
    (event : Machine.Event) : SpanResultFoldState :=
  match event with
  | .rowDescription nextColumns =>
    match state with
    | .initial => .value nextColumns ""
    | .value _ tag => .value nextColumns tag
    | .serverError _ => state
  | .commandComplete nextTag =>
    match state with
    | .initial => .value #[] nextTag
    | .value columns _ => .value columns nextTag
    | .serverError _ => state
  | .emptyQuery =>
    match state with
    | .initial => .value #[] "EMPTY"
    | .value columns _ => .value columns "EMPTY"
    | .serverError _ => state
  | .errorResponse fields =>
    match state with
    | .serverError _ => state
    | .initial | .value .. => .serverError fields
  | _ => state

@[inline] private def finish (state : SpanResultFoldState)
    (rows : Array Protocol.DataRowSpans) : SpanCallResult :=
  match state with
  | .initial => .ok { rows }
  | .value columns tag => .ok { columns, rows, tag }
  | .serverError fields => .error (.server fields)

end SpanResultFoldState

@[inline] private def foldSpanCallResult (events : Array Machine.Event)
    (rows : Array Protocol.DataRowSpans) : SpanCallResult :=
  (events.foldl SpanResultFoldState.observe SpanResultFoldState.initial).finish rows

inductive Life where
  | open
  | closing
  | closed
  deriving BEq, Inhabited

inductive PendingCall where
  | ordinary
      (owner : Machine.OwnerId)
      (completion : IO.Promise (Except Error (Array Machine.Event)))
      (copyStarted : Option (IO.Promise (Except Error Machine.CopyInfo)))
      (copyData : Option (Std.CloseableChannel ByteArray))
  | spans
      (owner : Machine.OwnerId)
      (completion : IO.Promise SpanCallResult)
  /-- Payload-free replacement for a consumed physical queue slot. -/
  | cleared

namespace PendingCall

/-- The owner of a live call. A cleared physical prefix has no logical owner. -/
@[inline] def owner? : PendingCall → Option Machine.OwnerId
  | .ordinary owner .. | .spans owner .. => some owner
  | .cleared => none

end PendingCall

structure ConnState where
  machine : Machine.State
  routing : CursorQueue Machine.TaggedOp := {}
  /-- Consumed physical slots are overwritten with `PendingCall.cleared` before
  advancing the cursor. This releases result-bearing payloads without copying
  the live suffix. -/
  pending : CursorQueue PendingCall := {}
  /-- Events accumulated for the caller at the logical head of `pending`.
  Queued callers have no events yet, so keeping the accumulator here avoids
  rewriting the queue's front element for every backend message. -/
  activeEvents : Array Machine.Event := #[]
  /-- Row-owned DataRows accumulated only for an opt-in span call. -/
  activeSpanRows : Array Protocol.DataRowSpans := #[]
  nextOwner : Machine.OwnerId := 0
  /-- Monotone source for internally generated transaction savepoint names. -/
  nextSavepoint : Nat := 0
  life : Life := .open
  /-- A bad frame may follow a completed reply when no other call is
  queued. Report it once to the next caller without writing to the peer. -/
  unclaimedDecodeError : Option String := none
  /-- A disconnect before ReadyForQuery can still leave a confirmed ROLLBACK.
  Only the owner of that command may use it to classify a failed COMMIT. -/
  confirmedRollbackOwner : Option Machine.OwnerId := none
  /-- Closing the channel normally drains sealed records. A peer fatal alert
  instead revokes permission to send records still waiting in the FIFO. -/
  abortWriter : Bool := false
  /-- COPY reverses or streams the wire direction.  No later batch is admitted
  until its ReadyForQuery boundary has retired this owner. -/
  exclusiveOwner : Option Machine.OwnerId := none
  /-- Direction mismatch on the current call. Discard data and drain only
  this owner, with a bounded wait for ReadyForQuery. -/
  copyMismatch : Option String := none

inductive Outbound where
  /-- Plaintext PostgreSQL is unchanged; TLS records are sealed before they
  enter this queue.  The sole writer therefore performs socket I/O only and
  cannot observe TLS state newer than the queued record. -/
  | wire (bytes : ByteArray)

structure Background where
  abort : IO Unit := pure ()
  reader : Option (AsyncTask Unit) := none
  writer : Option (AsyncTask Unit) := none

structure Connection where
  socket : TCP.Socket.Client
  /-- `none` is plaintext.  After startup, every record transition is guarded
  by `tlsLock` and sequenced under `state`; socket I/O itself is never performed
  under either lock. -/
  tls : Option (IO.Ref Tls.Client.State)
  tlsLock : Std.Mutex Unit
  state : Std.Mutex ConnState
  outbound : Std.CloseableChannel Outbound
  notifications : Std.CloseableChannel Notification
  background : IO.Ref Background
  drained : IO.Promise Unit
  closeDone : IO.Promise Unit
  onNotice : ErrorFields → IO Unit
  /-- The connected IP and port, independent of future DNS results. -/
  peer : Std.Net.SocketAddress
  host : String
  port : UInt16
  connectTimeoutMs : Nat
  /-- Retain the original transport, verification policy and resolved client
  paths for fresh cancellation connections. Private keys stay in the handshake. -/
  sslMode : SslMode := .disable
  sslNegotiation : SslNegotiation := .postgres
  sslRootCert : Option System.FilePath := none
  sslCert : Option System.FilePath := none
  sslKey : Option System.FilePath := none
  /-- BackendKeyData is immutable after startup and may be read by a fresh
  cancellation connection without touching the coordinator. -/
  cancelKey : Option Machine.BackendKey
  /-- Named statements this session has prepared for `executeCached`.  It is
  created empty with the connection and dies with it, so a replacement
  connection prepares again. -/
  statements : IO.Ref StatementCache

/-!
`Std.Async.TCP.recv?` allocates a `ByteArray` with the full requested capacity
before any bytes arrive.  The steady-state reader initially requests 8 KiB
for small OLTP responses.  Full reads double the request up to 256 KiB for
large rows and COPY streams.  Four consecutive sparse reads halve it again.

This policy affects allocation and read fragmentation only.  The sole reader
still feeds every received byte, in order, through the same TLS and protocol
state machines.
-/
private def minReceiveBytes : Nat := 8 * 1024
private def maxReceiveBytes : Nat := 256 * 1024
private def sparseReadsBeforeShrink : Nat := 4

private structure ReceiveSizing where
  bytes : Nat := minReceiveBytes
  sparseReads : Nat := 0
  deriving Repr, BEq, Inhabited

private def ReceiveSizing.afterRead (sizing : ReceiveSizing)
    (received : Nat) : ReceiveSizing :=
  if received >= sizing.bytes then
    { bytes := min maxReceiveBytes (sizing.bytes * 2), sparseReads := 0 }
  else if received * 4 <= sizing.bytes then
    let sparseReads := sizing.sparseReads + 1
    if sparseReads >= sparseReadsBeforeShrink then
      { bytes := max minReceiveBytes (sizing.bytes / 2), sparseReads := 0 }
    else
      { sizing with sparseReads }
  else
    { sizing with sparseReads := 0 }

private def ReceiveSizing.afterReads (sizing : ReceiveSizing)
    (reads : Array Nat) : ReceiveSizing :=
  reads.foldl ReceiveSizing.afterRead sizing

-- Focused policy checks: grow immediately, shrink only with hysteresis, and
-- never move beyond the intended bounds.
private example :
    (ReceiveSizing.afterRead {} minReceiveBytes).bytes = 16 * 1024 := by decide

private example :
    (ReceiveSizing.afterReads {}
      #[8 * 1024, 16 * 1024, 32 * 1024, 64 * 1024, 128 * 1024, 256 * 1024]).bytes =
      256 * 1024 := by decide

private example :
    (ReceiveSizing.afterReads { bytes := maxReceiveBytes }
      #[1, 1, 1]).bytes = maxReceiveBytes := by decide

private example :
    (ReceiveSizing.afterReads { bytes := maxReceiveBytes }
      #[1, 1, 1, 1]).bytes = maxReceiveBytes / 2 := by decide

private def deadlineFromNow (ms : Nat) : Async (Option Nat) := do
  if ms == 0 then return none
  return some ((← IO.monoNanosNow) + ms * 1000000)

private def checkDeadline (deadline : Option Nat) (context : String) : IO Unit := do
  if let some endNs := deadline then
    if (← IO.monoNanosNow) >= endNs then throw (IO.userError s!"{context} timed out")

/-- Selection unregisters both the timer and any pending read before returning.
Round up to libuv's millisecond resolution, then enforce the original deadline
even when both sides were ready or scheduling the winner took too long. -/
private def selectUntil (endNs : Nat) (source : Selector α) : Async (Option α) := do
  let now ← IO.monoNanosNow
  if endNs <= now then return none
  let timer ← Selector.sleep (.ofNat ((endNs - now + 999999) / 1000000))
  let result ← Selectable.one #[
    .case source (fun value => pure (some value)),
    .case timer (fun _ => pure none)]
  if (← IO.monoNanosNow) >= endNs then return none
  return result

/-- Only signal completion. The task has no continuation that touches a
socket, interprets DNS results, decodes bytes, or advances TLS state. -/
private def completionSelector (task : Task α) : Selector α := {
  tryFn := do
    if ← IO.hasFinished task then return some (← Async.ofTask task)
    return none
  registerFn := fun waiter => do
    BaseIO.chainTask task fun result =>
      waiter.race (pure ()) (fun promise => promise.resolve (.ok result))
  unregisterFn := pure () }

/-- Std's shutdown waits behind queued writes. Capture a hard shutdown action
on the idle, bound socket so a timeout can also interrupt connect or send. -/
@[extern "pg_lean_tcp_abort_action"]
private opaque tcpAbortAction (socket : Std.Internal.UV.TCP.Socket) : IO (IO Unit)

/-- Own the native request until completion, including on a timer failure.
Aborting interrupts the OS operation. Its callback still owns the buffers
and socket, so join it before reporting the timeout. -/
private def awaitOwned (task : AsyncTask Unit) (endNs : Nat) (abort : IO Unit)
    (context : String) : Async Unit := do
  let result ← try
      selectUntil endNs (completionSelector task)
    catch e =>
      try abort finally discard (Async.ofTask task)
      throw e
  let some result := result | do
    try abort finally discard (Async.ofTask task)
    throw (IO.userError s!"{context} timed out")
  IO.ofExcept result

/-- One owner and one budget from address selection through startup (or
cancellation), including every generated TLS reply and shutdown. -/
private structure Attempt where
  socket : TCP.Socket.Client
  deadline : Option Nat
  abort : IO Unit

private def Attempt.run (a : Attempt) (context : String) (op : Async Unit) : Async Unit := do
  let some endNs := a.deadline | return ← op
  checkDeadline a.deadline context
  awaitOwned (← op.toIO) endNs a.abort context

private def Attempt.send (a : Attempt) (bytes : ByteArray) : Async Unit := do
  unless bytes.isEmpty do a.run "PostgreSQL transport write" (a.socket.send bytes)

private def Attempt.recv (a : Attempt) (context : String) (bytes : Nat := 64 * 1024) :
    Async (Option ByteArray) := do
  let some endNs := a.deadline | return ← a.socket.recv? bytes.toUInt64
  let some chunk ← selectUntil endNs (a.socket.recvSelector bytes.toUInt64)
    | throw (IO.userError s!"{context} timed out")
  return chunk

private def Attempt.shutdown (a : Attempt) : Async Unit := do
  try a.run "PostgreSQL transport shutdown" a.socket.shutdown
  catch _ => discard a.abort.toBaseIO

private inductive TlsFailureReply where
  | abort
  | flush (committed alert : ByteArray)

/-- A peer alert invalidates *all* pending output. Only a local error can
use the write epoch reached by a preceding Finished or KeyUpdate. -/
private def tlsFailureReply (failure : Tls.Client.Failure) : TlsFailureReply :=
  match failure.error with
  | .peerAlert .. | .peerClosedDuringHandshake => .abort
  | error =>
    let alert := Tls.Client.sealFatalAlert failure.state (error.fatalAlertDescription?.getD 80)
    .flush failure.wireBytes ((alert.toOption.map (·.wireBytes)).getD .empty)

private def sendTlsFailure (a : Attempt) (reply : TlsFailureReply) : Async Unit := do
  if let .flush committed alert := reply then
    -- If the prefix send fails, the alert's sequence number is unusable.
    try
      a.send committed
      a.send alert
    catch _ => pure ()

private def tlsFailure (context : String) (e : Tls.Client.Error) : IO.Error :=
  IO.userError s!"TLS {context}: {e}"

/-- RFC 6066 §3 permits only a DNS name without its trailing root dot in SNI.
Verification still uses the original host, including for IP connections. -/
def tlsServerName? (host : String) : Option String :=
  let name := if host.endsWith "." then (host.dropEnd 1).toString else host
  if name.isEmpty || (TLS13.X509.Hostname.parseIPLiteral name).isSome ||
      !TLS13.X509.PeerNames.validDNSHost name then none
  else some name

private def loadTlsTrustStore (cfg : ConnectConfig) : IO Tls.TrustStore.Loaded := do
  let some loaded ←
      Tls.TrustStore.loadForVerification cfg.sslMode cfg.sslRootCert
    | throw (IO.userError
        "TLS certificate verification failed: no trust store was loaded")
  pure loaded

/-- Check the captured chain after Finished for verify-ca. For verify-full,
startTls delegates authentication to the engine during the handshake. -/
private def verifyTlsPeer (cfg : ConnectConfig) (state : Tls.Client.State) :
    Async Unit := do
  unless cfg.sslMode.policy.requireChain do return
  let loaded ← loadTlsTrustStore cfg
  let now := (← Std.Time.Timestamp.now).toSecondsSinceUnixEpoch.toInt
  let some leaf := state.peerCertificates[0]?
    | throw (IO.userError
        "TLS certificate verification failed: server certificate is missing")
  let presented :=
    state.peerCertificates.extract 1 state.peerCertificates.size
  let verified ←
    match TLS13.X509.Chain.validate now leaf presented loaded.trustStore with
    | .ok verified => pure verified
    | .error failure =>
      throw (IO.userError (toString (Error.tlsChainVerification failure)))
  if (cfg.sslMode.policy).requireHostname then
    match TLS13.X509.Hostname.verifyHostname cfg.host verified.leaf with
    | .ok () => pure ()
    | .error failure =>
      throw (IO.userError (toString (Error.tlsHostnameVerification failure)))

/-- Advance the TLS write sequence and return bytes ready for the socket.  This
function performs no socket I/O, so the live writer may call it under
`tlsLock` without holding that lock across an await. -/
private def sealTransportBytes (tls : Option (IO.Ref Tls.Client.State))
    (bytes : ByteArray) : IO ByteArray := do
  if bytes.isEmpty then return ByteArray.empty
  match tls with
  | none => pure bytes
  | some ref =>
    let mut state ← ref.get
    let mut wire := ByteArray.empty
    -- One PostgreSQL write can cross the rekey threshold. Protect the
    -- KeyUpdate with the old keys before sealing the next record.
    let limit := Tls.Record.maxPlaintextLength
    for offset in [0:bytes.size:limit] do
      if state.writeKeys?.any (·.shouldRekey) then
        match Tls.Client.requestKeyUpdate state false with
        | .error e => throw (tlsFailure "key update failed" e)
        | .ok update =>
          wire := wire ++ update.wireBytes
          state := update.state
      let chunk := if bytes.size ≤ limit then bytes else bytes.extract offset (offset + limit)
      match Tls.Client.sealApplication state chunk with
      | .error e => throw (tlsFailure "write failed" e)
      | .ok output =>
        wire := if wire.isEmpty then output.wireBytes else wire ++ output.wireBytes
        state := output.state
    ref.set state
    pure wire

/-- Protect and write application bytes during single-threaded startup or a
fresh cancellation connection. -/
private def sendTransport (a : Attempt) (tls : Option (IO.Ref Tls.Client.State))
    (bytes : ByteArray) : Async Unit := do
  checkDeadline a.deadline "PostgreSQL startup or cancellation"
  a.send (← sealTransportBytes tls bytes)

private inductive OpenTransportResult where
  | ok (plaintext : Option ByteArray) (reply : ByteArray) (peerClosed : Bool := false)
  | error (error : Tls.Client.Error) (reply : TlsFailureReply)

/-- Advance the TLS read sequence.  Generated control bytes are returned to
the caller for the single writer; this function itself never writes. -/
private def openTransportBytes (tls : Option (IO.Ref Tls.Client.State))
    (chunk : ByteArray) : IO OpenTransportResult := do
  match tls with
  | none => pure (.ok (some chunk) ByteArray.empty)
  | some ref =>
    let state ← ref.get
    match Tls.Client.feedWithFailure state chunk with
    | .error failure =>
      ref.set failure.state.terminate
      pure (.error failure.error (tlsFailureReply failure))
    | .ok output =>
      ref.set output.state
      let plaintext :=
        if output.plaintext.isEmpty && output.state.peerClosed then none
        else some output.plaintext
      pure (.ok plaintext output.wireBytes output.state.peerClosed)

/-- Seal application data while its coordinator admission is sequenced, then
enqueue only socket-ready bytes.  Callers hold `conn.state`; the nested lock
order is always coordinator then TLS. -/
private def enqueueApplicationLocked (conn : Connection) (bytes : ByteArray) :
    IO (Except Error Unit) := do
  if bytes.isEmpty then return .ok ()
  try
    -- Plaintext has no transport state to serialize.  Avoid taking the TLS
    -- mutex on every query in the overwhelmingly common plaintext fast path;
    -- the coordinator already orders outbound application messages.
    let wire ← match conn.tls with
      | none => pure bytes
      | some _ => conn.tlsLock.atomically do
        sealTransportBytes conn.tls bytes
    if ← conn.outbound.trySend (.wire wire) then
      pure (.ok ())
    else
      pure (.error .closed)
  catch e =>
    pure (.error (.transport (toString e)))

/-- Best-effort close of the local write direction. The caller owns this
transport exclusively or holds the TLS lock. -/
private def sealCloseNotify (ref : IO.Ref Tls.Client.State) : IO ByteArray := do
  let state ← ref.get
  if state.localClosed then return .empty
  match Tls.Client.closeNotify state with
  | .error _ =>
    ref.set state.terminate
    pure ByteArray.empty
  | .ok output =>
    ref.set output.state
    pure output.wireBytes

/-- Best effort only. In particular, preserve a server rejection if the
connection has already been closed or its write budget is exhausted. -/
private def sendCloseNotify (a : Attempt) (ref : IO.Ref Tls.Client.State) : Async Unit := do
  try
    checkDeadline a.deadline "TLS close_notify"
    a.send (← sealCloseNotify ref)
  catch _ => pure ()

/-- Decode only the winning receive, and finish any generated control
reply under the same deadline before the next receive. -/
private def decodeTransport (a : Attempt) (tls : Option (IO.Ref Tls.Client.State))
    (chunk : ByteArray) : Async (Option ByteArray) := do
  match ← openTransportBytes tls chunk with
  | .error error reply =>
    sendTlsFailure a reply
    throw (tlsFailure "read failed" error)
  | .ok plaintext reply peerClosed =>
    a.send reply
    if peerClosed then
      if let some ref := tls then sendCloseNotify a ref
    pure plaintext

private partial def recvTransport (a : Attempt)
    (tls : Option (IO.Ref Tls.Client.State)) (context := "PostgreSQL startup handshake") :
    Async (Option ByteArray) := do
  match ← a.recv context with
  | none =>
    if let some ref := tls then
      unless (Tls.Client.receiveEOF (← ref.get)).isOk do
        throw (IO.userError "TLS connection closed without close_notify")
    pure none
  | some chunk =>
    match ← decodeTransport a tls chunk with
    | some plaintext =>
      if plaintext.isEmpty then recvTransport a tls context else pure (some plaintext)
    | none => pure none

/-- Mirror the response-bearing cases admitted by `Machine.submit`: control
messages have no routing entry. Keep this exhaustive match and the
all-constructors differential fixture in sync with `Machine.Request`. -/
private def requestOpKind? : Machine.Request → Option Machine.OpKind
  | .simpleQuery _ => some .simpleQuery
  | .parse .. => some .parse
  | .bind .. => some .bind
  | .describeStatement _ => some .describeStatement
  | .describePortal _ => some .describePortal
  | .execute .. => some .execute
  | .closeStatement _ | .closePortal _ => some .close
  | .sync => some .sync
  | .flush | .copyData _ | .copyDone | .copyFail _ | .terminate => none

private def appendRequestRoutingLoop (reqs : @& Array Machine.Request)
    (owner : Machine.OwnerId) (index : Nat)
    (routing : CursorQueue Machine.TaggedOp) : CursorQueue Machine.TaggedOp :=
  if indexBound : index < reqs.size then
    let next := match requestOpKind? reqs[index] with
      | none => routing
      | some kind => routing.push { owner, kind }
    appendRequestRoutingLoop reqs owner (index + 1) next
  else
    routing
termination_by reqs.size - index
decreasing_by omega

/-- Append the validated request batch directly to the owner-routing queue.
Keeping the requests in their source array avoids materializing an
intermediate list of operation kinds and then rewriting that list into tagged
operations immediately before the queue fold. -/
@[inline] private def appendRequestRouting (routing : CursorQueue Machine.TaggedOp)
    (owner : Machine.OwnerId) (reqs : @& Array Machine.Request) :
    CursorQueue Machine.TaggedOp :=
  appendRequestRoutingLoop reqs owner 0 routing

/-- Append the four response-bearing operations of unnamed prepared
execution without constructing or scanning their request array. -/
@[inline] private def appendUnnamedPreparedRouting
    (routing : CursorQueue Machine.TaggedOp) (owner : Machine.OwnerId) :
    CursorQueue Machine.TaggedOp :=
  let routing := routing.push { owner, kind := .bind }
  let routing := routing.push { owner, kind := .describePortal }
  let routing := routing.push { owner, kind := .execute }
  routing.push { owner, kind := .sync }

/-- Direct prepared routing is physically identical to generic routing,
including any retained dead prefix and its cursor. -/
private theorem appendUnnamedPreparedRouting_eq_appendRequestRouting
    (routing : CursorQueue Machine.TaggedOp) (owner : Machine.OwnerId)
    (statement : String) (paramFormats : Array UInt16)
    (params : Array (Option ByteArray)) (resultFormats : Array UInt16) :
    appendUnnamedPreparedRouting routing owner =
      appendRequestRouting routing owner #[
        .bind "" statement paramFormats params resultFormats,
        .describePortal "", .execute "" 0, .sync] := by
  simp [appendUnnamedPreparedRouting, appendRequestRouting,
    appendRequestRoutingLoop, requestOpKind?]

private structure CompletionAction where
  promise : IO.Promise (Except Error (Array Machine.Event))
  result : Except Error (Array Machine.Event)

private structure SpanCompletionAction where
  promise : IO.Promise SpanCallResult
  result : SpanCallResult

private inductive FirstCompletionAction where
  | none
  | ordinary (promise : IO.Promise (Except Error (Array Machine.Event)))
      (result : Except Error (Array Machine.Event))
  | spans (promise : IO.Promise SpanCallResult) (result : SpanCallResult)

private structure CopyStartAction where
  promise : IO.Promise (Except Error Machine.CopyInfo)
  result : Except Error Machine.CopyInfo

private structure CopyDataAction where
  channel : Std.CloseableChannel ByteArray
  data : ByteArray

private structure RouteActions where
  -- Keep the first physical completion direct. Later completions are grouped
  -- by mode so effect application remains ordinary-first and FIFO per mode.
  firstCompletion : FirstCompletionAction := .none
  moreCompletions : Array CompletionAction := #[]
  spanCompletions : Array SpanCompletionAction := #[]
  copyStarts : Array CopyStartAction := #[]
  copyData : Array CopyDataAction := #[]
  closeCopyData : Array (Std.CloseableChannel ByteArray) := #[]
  notices : Array ErrorFields := #[]
  notifications : Array Notification := #[]
  resolveDrained : Bool := false
  pipelinedCopyIn : Bool := false

@[inline] private def RouteActions.pushCompletion (actions : RouteActions)
    (promise : IO.Promise (Except Error (Array Machine.Event)))
    (result : Except Error (Array Machine.Event)) : RouteActions :=
  match actions.firstCompletion with
  | .none => { actions with firstCompletion := .ordinary promise result }
  | .ordinary .. | .spans .. => { actions with
      moreCompletions := actions.moreCompletions.push { promise, result } }

@[inline] private def RouteActions.pushSpanCompletion (actions : RouteActions)
    (promise : IO.Promise SpanCallResult) (result : SpanCallResult) : RouteActions :=
  match actions.firstCompletion with
  | .none => { actions with firstCompletion := .spans promise result }
  | .ordinary .. | .spans .. => { actions with
      spanCompletions := actions.spanCompletions.push { promise, result } }

@[inline] private def appendRouting (routing : CursorQueue Machine.TaggedOp)
    (tagged : List Machine.TaggedOp) : CursorQueue Machine.TaggedOp :=
  routing.pushList tagged

private def routingStep (routing : CursorQueue Machine.TaggedOp)
    (ev : Machine.Event) : CursorQueue Machine.TaggedOp :=
  match routing.front? with
  | none => routing
  | some op =>
    if Machine.isTerminal op.kind ev then
      routing.popFront
    else if Machine.isRecoverableError ev &&
        !(op.kind == Machine.OpKind.sync) &&
        !(op.kind == Machine.OpKind.simpleQuery) then
      CursorQueue.ofArray
        (Machine.taggedDropUntilSync routing.popFront.toList).toArray
    else
      routing

/-- The cursor-backed routing transition is exactly the verified logical
tagged transition. Ordinary terminal replies only advance the cursor; the
rare error-recovery branch may materialize its retained logical suffix. -/
private theorem routingStep_toList (routing : CursorQueue Machine.TaggedOp)
    (ev : Machine.Event) :
    (routingStep routing ev).toList = Machine.taggedStep routing.toList ev := by
  unfold routingStep
  cases hfront : routing.front? with
  | none =>
    have hempty : routing = {} := CursorQueue.front?_eq_none_iff.mp hfront
    subst routing
    rfl
  | some op =>
    obtain ⟨rest, hlist⟩ := CursorQueue.front?_eq_some_iff.mp hfront
    have hpop : routing.popFront.toList = rest := by
      have hcons := CursorQueue.cons_toList_popFront hfront
      rw [hlist] at hcons
      simpa using hcons
    rw [hlist]
    simp only [Machine.taggedStep]
    split <;> rename_i hterminal
    · exact hpop
    · split <;> rename_i hrecovery
      · simp [hpop]
      · exact hlist

private def eventOwner? (routing : CursorQueue Machine.TaggedOp) :
    Option Machine.OwnerId :=
  routing.front?.map (·.owner)

@[inline] private def retirePendingCall (st : ConnState)
    (owner : Machine.OwnerId) : ConnState :=
  { st with
    pending := st.pending.popFrontClearing .cleared
    activeEvents := #[]
    activeSpanRows := #[]
    copyMismatch := none
    exclusiveOwner :=
      if st.exclusiveOwner == some owner then none else st.exclusiveOwner }

private def firstServerError (events : Array Machine.Event) : Option ErrorFields :=
  events.findSome? fun
    | .errorResponse fields => some fields
    | _ => none

private def copyError (events : Array Machine.Event) (reason : String) : Error :=
  match firstServerError events with
  | some fields => .server fields
  | none => .rejected (.rejectedInvalid reason)

private def unexpectedCopy (input : Bool) : String :=
  if input then "unexpected CopyInResponse" else "unexpected CopyOutResponse"

private def unexpectedCopyError? (events : Array Machine.Event) : Machine.Event → Option Error
  | .copyInStarted _ => some (copyError events (unexpectedCopy true))
  | .copyOutStarted _ => some (copyError events (unexpectedCopy false))
  | _ => none

/-- Route one ordinary event without effects. -/
private def routeEvent (initial : ConnState) (initialActions : RouteActions)
    (ev : Machine.Event) : ConnState × RouteActions := Id.run do
  if initialActions.pipelinedCopyIn then return (initial, initialActions)
  let mut st := initial
  let mut actions := initialActions
  let before := eventOwner? st.routing
  -- NoticeResponse and NotificationResponse are connection-global.  They are
  -- valid while the pipeline is idle and never depend on a pending caller.
  match ev with
  | .notice fields =>
    actions := { actions with notices := actions.notices.push fields }
  | .notification pid channel payload =>
    actions := { actions with notifications :=
      actions.notifications.push ⟨pid, channel, payload⟩ }
  | .parameterStatus .. => pure ()
  | _ =>
    if let some call := st.pending.front? then
      match ev with
      | .copyInStarted info | .copyOutStarted info =>
        -- Only a dedicated, single-direction COPY call has a producer or
        -- sink. A second COPY in the same SQL string cannot reuse that pump.
        let input := ev matches .copyInStarted _
        -- PostgreSQL can ignore even a single Sync during COPY IN. Stop at
        -- the start event before a coalesced ReadyForQuery can retire this
        -- caller and leave the next one waiting for a reply that never comes.
        if input && st.pending.size > 1 then
          return (st, { actions with pipelinedCopyIn := true })
        let started := st.activeEvents.any fun e =>
          e matches .copyInStarted _ | .copyOutStarted _
        let expected := match call with
          | .ordinary _ _ promise data =>
            if input == data.isNone && !started then promise else none
          | _ => none
        if let some promise := expected then
          let start : CopyStartAction := { promise, result := .ok info }
          actions := { actions with copyStarts := actions.copyStarts.push start }
        else
          st := { st with copyMismatch := some (unexpectedCopy input), exclusiveOwner := before }
        st := { st with activeEvents := st.activeEvents.push ev }
      | .copyData data =>
        if st.copyMismatch.isNone then
          if let .ordinary _ _ _ (some channel) := call then
            actions := { actions with copyData := actions.copyData.push { channel, data } }
      | _ => st := { st with activeEvents := st.activeEvents.push ev }
  st := { st with routing := routingStep st.routing ev }
  let after := eventOwner? st.routing
  if before != after then
    if let some call := st.pending.front? then
      match call with
      | .ordinary owner completion copyStarted copyData =>
        -- Keep ordinary batches intact through cache settlement. Only the
        -- dedicated COPY calls need their direction checked by the router.
        let result := match copyStarted, st.copyMismatch with
          | some _, some why => .error (copyError st.activeEvents why)
          | _, _ => .ok st.activeEvents
        actions := actions.pushCompletion completion result
        if let some promise := copyStarted then
          let why := st.copyMismatch.getD "statement did not enter the requested COPY mode"
          let start : CopyStartAction := { promise, result := .error (copyError st.activeEvents why) }
          actions := { actions with copyStarts := actions.copyStarts.push start }
        if let some channel := copyData then
          actions := { actions with closeCopyData := actions.closeCopyData.push channel }
        st := retirePendingCall st owner
      | .spans owner completion =>
        let result := match st.copyMismatch with
          | some why => .error (copyError st.activeEvents why)
          | none => foldSpanCallResult st.activeEvents st.activeSpanRows
        actions := actions.pushSpanCompletion completion result
        st := retirePendingCall st owner
      | .cleared =>
        st := { st with
          pending := st.pending.popFrontClearing .cleared
          activeEvents := #[]
          activeSpanRows := #[] }
  return (st, actions)

private def finishRouting (st : ConnState) (actions : RouteActions) :
    ConnState × RouteActions :=
  if st.life == .closing && st.pending.isEmpty then
    (st, { actions with resolveDrained := true })
  else
    (st, actions)

/-- Route one decoded materialized event batch without effects. -/
private def routeEvents (initial : ConnState) (events : Array Machine.Event) :
    ConnState × RouteActions := Id.run do
  let mut st := initial
  let mut actions : RouteActions := {}
  for ev in events do
    let routed := routeEvent st actions ev
    st := routed.1
    actions := routed.2
  return finishRouting st actions

/-- Logical reference for routing the additive span stream.  Ordinary events
use the exact existing transition; a DataRow either remains owned for its
opted-in caller or is materialized immediately for an ordinary caller. -/
private def routeSpanEventsReference (initial : ConnState)
    (events : Array Machine.SpanEvent) :
    ConnState × RouteActions := Id.run do
  let mut st := initial
  let mut actions : RouteActions := {}
  for spanEvent in events do
    match spanEvent with
    | .event ev =>
      let routed := routeEvent st actions ev
      st := routed.1
      actions := routed.2
    | .dataRow row =>
      if let some call := st.pending.front? then
        match call with
        | .spans .. => st := { st with activeSpanRows := st.activeSpanRows.push row }
        | .ordinary .. => st := { st with
            activeEvents := st.activeEvents.push (.dataRow row.materialize) }
        | .cleared => pure ()
  return finishRouting st actions

/-!
The opt-in connection-queue benchmark needs to time these private production
transitions without copying them into a synthetic model.  Keep only this
narrow timing and result-projection seam in the library; fixture construction,
validation, repetition, and reporting live in `Integration`.
-/

namespace ConnectionQueueBenchmark

structure RouteActionsSummary where
  completions : Array (Except Error (Array Machine.Event))
  spanCompletions : Array SpanCallResult
  copyStarts : Nat
  copyData : Nat
  closeCopyData : Nat
  notices : Nat
  notifications : Nat
  resolveDrained : Bool

structure RouteSample where
  elapsedNs : Nat
  next : ConnState
  actions : RouteActionsSummary

structure AdmissionSample where
  elapsedNs : Nat
  routing : List Machine.TaggedOp

structure FailureSnapshot where
  calls : Array PendingCall
  next : ConnState

private def summarizeActions (actions : RouteActions) : RouteActionsSummary := Id.run do
  let mut completions := #[]
  let mut spanCompletions := #[]
  match actions.firstCompletion with
  | .ordinary _ result => completions := completions.push result
  | .spans .. | .none => pure ()
  for action in actions.moreCompletions do
    completions := completions.push action.result
  match actions.firstCompletion with
  | .spans _ result => spanCompletions := spanCompletions.push result
  | .ordinary .. | .none => pure ()
  for action in actions.spanCompletions do
    spanCompletions := spanCompletions.push action.result
  return {
    completions
    spanCompletions
    copyStarts := actions.copyStarts.size
    copyData := actions.copyData.size
    closeCopyData := actions.closeCopyData.size
    notices := actions.notices.size
    notifications := actions.notifications.size
    resolveDrained := actions.resolveDrained }

/-!
The retained-row routing implementation remains visible here so its exact
logical reference and production path can share the differential and counter
harness below.

Only an ordinary event can advance `pending`, so a scalar disposition remains
valid across one consecutive DataRow segment.  The proof-bounded native-index
loop carries state and actions as separate arguments, enters a segment with an
unknown cache, resolves it at the first DataRow, and resets it after every
ordinary event.  Thus the ordinary-event path does not allocate or unpack a
three-field accumulator.  Do not retain the `PendingCall` or either promise
across the consuming state update.
-/

private inductive SpanRowDisposition where
  | noCaller
  | materialize
  | retain

private inductive CachedSpanRowDisposition where
  | unknown
  | noCaller
  | materialize
  | retain

@[inline] private def spanRowDisposition (st : @& ConnState) : SpanRowDisposition :=
  match st.pending.front? with
  | none => .noCaller
  | some (.spans ..) => .retain
  | some (.ordinary ..) => .materialize
  | some .cleared => .noCaller

@[inline] private def routeSpanRowCandidate (st : ConnState)
    (disposition : SpanRowDisposition) (row : Protocol.DataRowSpans) : ConnState :=
  match disposition with
  | .noCaller => st
  | .materialize =>
    { st with activeEvents := st.activeEvents.push (.dataRow row.materialize) }
  | .retain =>
    { st with activeSpanRows := st.activeSpanRows.push row }

private def routeSpanEventsCandidateLoop
    (events : @& Array Machine.SpanEvent) (limit index : USize)
    (limitBound : limit.toNat ≤ events.size) (indexBound : index ≤ limit)
    (st : ConnState) (actions : RouteActions)
    (disposition : CachedSpanRowDisposition) : ConnState × RouteActions :=
  if atEnd : index = limit then
    (st, actions)
  else
    have indexLt : index < limit :=
      USize.lt_iff_le_and_ne.mpr ⟨indexBound, atEnd⟩
    have arrayBound : index.toNat < events.size :=
      Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp indexLt) limitBound
    let next := index + 1
    have nextToNat : next.toNat = index.toNat + 1 := by
      rw [USize.toNat_add, USize.toNat_one, Nat.mod_eq_of_lt]
      exact Nat.lt_of_le_of_lt
        (Nat.succ_le_of_lt (USize.lt_iff_toNat_lt.mp indexLt))
        limit.toNat_lt_size
    have nextBound : next ≤ limit := by
      rw [USize.le_iff_toNat_le, nextToNat]
      exact USize.lt_iff_toNat_lt.mp indexLt
    match events.uget index arrayBound with
    | .event ev =>
      let routed := routeEvent st actions ev
      routeSpanEventsCandidateLoop events limit next limitBound nextBound
        routed.1 routed.2 .unknown
    | .dataRow row =>
      match disposition with
      | .unknown =>
        match spanRowDisposition st with
        | .noCaller =>
          routeSpanEventsCandidateLoop events limit next limitBound nextBound
            st actions .noCaller
        | .materialize =>
          routeSpanEventsCandidateLoop events limit next limitBound nextBound
            (routeSpanRowCandidate st .materialize row) actions .materialize
        | .retain =>
          routeSpanEventsCandidateLoop events limit next limitBound nextBound
            (routeSpanRowCandidate st .retain row) actions .retain
      | .noCaller =>
        routeSpanEventsCandidateLoop events limit next limitBound nextBound
          st actions .noCaller
      | .materialize =>
        routeSpanEventsCandidateLoop events limit next limitBound nextBound
          (routeSpanRowCandidate st .materialize row) actions .materialize
      | .retain =>
        routeSpanEventsCandidateLoop events limit next limitBound nextBound
          (routeSpanRowCandidate st .retain row) actions .retain
termination_by limit.toNat - index.toNat
decreasing_by
  all_goals
    have stepToNat : (index + 1).toNat = index.toNat + 1 := by
      simpa only [next] using nextToNat
    rw [stepToNat]
    have := USize.lt_iff_toNat_lt.mp indexLt
    omega

private def routeSpanEventsCandidate (initial : ConnState)
    (events : Array Machine.SpanEvent) : ConnState × RouteActions :=
  let limit := events.usize
  let limitBound : limit.toNat ≤ events.size := by
    simp only [limit, Array.usize, Nat.toUSize_eq, USize.toNat_ofNat']
    exact Nat.mod_le _ _
  let indexBound : (0 : USize) ≤ limit := by
    rw [USize.le_iff_toNat_le, USize.toNat_zero]
    exact Nat.zero_le _
  let (st, actions) := routeSpanEventsCandidateLoop events limit 0
    limitBound indexBound initial {} .unknown
  finishRouting st actions

end ConnectionQueueBenchmark

/-- Route the additive span stream with one pending-caller lookup per
consecutive DataRow segment.  The proof-bounded native-index loop keeps the
ordinary-event path flat and never retains a caller or promise across a
consuming state update. -/
@[inline] private def routeSpanEvents (initial : ConnState)
    (events : Array Machine.SpanEvent) : ConnState × RouteActions :=
  ConnectionQueueBenchmark.routeSpanEventsCandidate initial events

namespace ConnectionQueueBenchmark

/-- Run the logical pre-optimization span router and project its private
actions for differential tests and the manual benchmark. -/
@[noinline] def routeSpansReference (ownedState : ConnState)
    (routedMachine : Machine.State) (events : Array Machine.SpanEvent) : RouteSample :=
  let input := { ownedState with machine := routedMachine }
  let (next, actions) := routeSpanEventsReference input events
  { elapsedNs := 0, next, actions := summarizeActions actions }

/-- Run the exact production span router. -/
@[noinline] def routeSpansCandidate (ownedState : ConnState)
    (routedMachine : Machine.State) (events : Array Machine.SpanEvent) : RouteSample :=
  let input := { ownedState with machine := routedMachine }
  let (next, actions) := routeSpanEvents input events
  { elapsedNs := 0, next, actions := summarizeActions actions }

/-!
The pending-call lifecycle benchmark needs the exact production router and
promise-resolution effects, but constructing a synthetic `Connection` would
also benchmark channels, close promises, and socket state.  This narrow seam
is intentionally separate from every production call path: it routes one
owned state, resolves only the completion actions that the supplied terminal
events produced, and exposes scalar validation counters.  Fixture
construction, awaiting, repetition, checksums, and reporting stay in
`Integration`.
-/

structure PendingCallLifecycleSample where
  next : ConnState
  ordinaryCompletions : Nat
  spanCompletions : Nat
  eventCount : Nat
  rowCount : Nat
  sideActions : Nat

/-- Route terminal events through the exact production span router and apply
the ordinary/span completion promise effects.  Benchmark fixtures contain no
COPY or connection-global side actions; their counts are returned so the
harness can reject an accidental shape change. -/
@[noinline] def routeResolvePendingCalls (ownedState : ConnState)
    (events : Array Machine.SpanEvent) : IO PendingCallLifecycleSample := do
  let (next, actions) := routeSpanEvents ownedState events
  let mut ordinaryCompletions := 0
  let mut spanCompletions := 0
  let mut eventCount := 0
  let mut rowCount := 0
  match actions.firstCompletion with
  | .ordinary promise result =>
    discard <| promise.resolve result
    ordinaryCompletions := ordinaryCompletions + 1
    if let .ok completedEvents := result then
      eventCount := eventCount + completedEvents.size
    for action in actions.moreCompletions do
      discard <| action.promise.resolve action.result
      ordinaryCompletions := ordinaryCompletions + 1
      if let .ok completedEvents := action.result then
        eventCount := eventCount + completedEvents.size
    for action in actions.spanCompletions do
      discard <| action.promise.resolve action.result
      spanCompletions := spanCompletions + 1
      if let .ok result := action.result then
        rowCount := rowCount + result.rows.size
  | .spans promise result =>
    for action in actions.moreCompletions do
      discard <| action.promise.resolve action.result
      ordinaryCompletions := ordinaryCompletions + 1
      if let .ok completedEvents := action.result then
        eventCount := eventCount + completedEvents.size
    discard <| promise.resolve result
    spanCompletions := spanCompletions + 1
    if let .ok value := result then
      rowCount := rowCount + value.rows.size
    for action in actions.spanCompletions do
      discard <| action.promise.resolve action.result
      spanCompletions := spanCompletions + 1
      if let .ok result := action.result then
        rowCount := rowCount + result.rows.size
  | .none =>
    for action in actions.moreCompletions do
      discard <| action.promise.resolve action.result
      ordinaryCompletions := ordinaryCompletions + 1
      if let .ok completedEvents := action.result then
        eventCount := eventCount + completedEvents.size
    for action in actions.spanCompletions do
      discard <| action.promise.resolve action.result
      spanCompletions := spanCompletions + 1
      if let .ok result := action.result then
        rowCount := rowCount + result.rows.size
  let sideActions := actions.copyStarts.size + actions.copyData.size +
    actions.closeCopyData.size + actions.notices.size +
    actions.notifications.size + (if actions.resolveDrained then 1 else 0)
  pure {
    next
    ordinaryCompletions
    spanCompletions
    eventCount
    rowCount
    sideActions }

private def copyArray (xs : Array α) : Array α :=
  xs.foldl (fun copy x => copy.push x) #[]

/-- Give the benchmark the exclusive queue ownership the library reader obtains
from `Mutex.modifyGet`; retained external snapshots use copy-on-write. -/
@[noinline] def ownRouteState (st : ConnState) : ConnState :=
  { st with
    routing := CursorQueue.ofArray (copyArray st.routing.toArray)
    pending := CursorQueue.ofArray (copyArray st.pending.toArray)
    activeEvents := copyArray st.activeEvents
    activeSpanRows := copyArray st.activeSpanRows }

/-- Time exactly the private reader transition. Result projection and action
summarization occur only after the closing timestamp. -/
@[noinline] def measureRoute (ownedState : ConnState) (routedMachine : Machine.State)
    (events : Array Machine.Event) : IO RouteSample := do
  let input := { ownedState with machine := routedMachine }
  let started ← IO.monoNanosNow
  let (next, actions) := routeEvents input events
  let elapsedNs := (← IO.monoNanosNow) - started
  pure {
    elapsedNs
    next
    actions := summarizeActions actions }

/-- Time exactly the private admission append fold. The resulting logical
routing list is returned and consumed by the integration harness afterward. -/
@[noinline] def measureAdmission (batches : Array (List Machine.TaggedOp)) :
    IO AdmissionSample := do
  let started ← IO.monoNanosNow
  let routing := batches.foldl appendRouting {}
  let elapsedNs := (← IO.monoNanosNow) - started
  pure { elapsedNs, routing := routing.toList }

end ConnectionQueueBenchmark

private def applyRouteActions (conn : Connection) (actions : RouteActions) : IO Unit := do
  match actions.firstCompletion with
  | .ordinary promise result =>
    discard <| promise.resolve result
    for action in actions.moreCompletions do
      discard <| action.promise.resolve action.result
    for action in actions.spanCompletions do
      discard <| action.promise.resolve action.result
  | .spans promise result =>
    for action in actions.moreCompletions do
      discard <| action.promise.resolve action.result
    discard <| promise.resolve result
    for action in actions.spanCompletions do
      discard <| action.promise.resolve action.result
  | .none =>
    for action in actions.moreCompletions do
      discard <| action.promise.resolve action.result
    for action in actions.spanCompletions do
      discard <| action.promise.resolve action.result
  for action in actions.copyStarts do
    discard <| action.promise.resolve action.result
  for action in actions.copyData do
    discard <| action.channel.trySend action.data
  for channel in actions.closeCopyData do
    discard <| channel.close.toBaseIO
  for notification in actions.notifications do
    discard <| conn.notifications.trySend notification
  if actions.resolveDrained then
    discard <| conn.drained.resolve ()

/-- One serialized worker per connection, including during startup and retries.
Each notice schedules its callback after the previous one, with no idle task
or shutdown join. In particular a callback can block on `close` while the
reader continues to process ReadyForQuery. Callback failures are isolated. -/
private def noticeDispatcher (onNotice : ErrorFields → IO Unit) : IO (ErrorFields → IO Unit) := do
  let tail ← Std.Mutex.new (Task.pure ())
  return fun fields => tail.atomically do
    let next ← BaseIO.mapTask (sync := false)
      (fun _ => discard (onNotice fields).toBaseIO) (← get)
    set next

private def dispatchNotices (conn : Connection) (actions : RouteActions) : IO Unit := do
  for fields in actions.notices do
    conn.onNotice fields

private def failedState (st : ConnState) : ConnState :=
  { st with
    life := .closed
    confirmedRollbackOwner :=
      if st.activeEvents.contains (.commandComplete "ROLLBACK") then
        st.pending.front?.bind PendingCall.owner?
      else none
    routing := {}
    pending := {}
    activeEvents := #[]
    activeSpanRows := #[]
    copyMismatch := none
    exclusiveOwner := none }

/-- Atomically detach only the live caller suffix and restore the canonical
closed queue state.  Every fatal path uses this transition so consumed cursor
prefixes can neither be completed twice nor retained after shutdown. -/
@[inline] private def detachFailure (st : ConnState) :
    Array PendingCall × ConnState :=
  (st.pending.toArray, failedState st)

namespace ConnectionQueueBenchmark

/-- Exercise the exact logical detachment used by fatal connection paths.
Consumed cursor prefixes must not escape into the returned caller array. -/
def detachPending (st : ConnState) : FailureSnapshot :=
  let (calls, next) := detachFailure st
  { calls, next }

/-!
The delayed-action regression holds successful prefix actions across the exact
fatal suffix detachment.  Resolving the detached suffix first makes the
ownership obligation observable: the later successful resolution can work
only if `RouteActions` retained the completed prefix promise before its
physical pending slot was cleared.
-/

structure DelayedActionLifecycleSample where
  next : ConnState
  detachedOwners : Array Machine.OwnerId
  detachedOrdinaryResolutions : Nat
  detachedSpanResolutions : Nat
  delayedOrdinaryCompletions : Nat
  delayedSpanCompletions : Nat
  delayedEventCount : Nat
  delayedRowCount : Nat
  sideActions : Nat

private def resolveDelayedActionsAfterFailureWithModesImpl (ownedState : ConnState)
    (successfulPrefix : Array Machine.SpanEvent) (error : Error) :
    IO (DelayedActionLifecycleSample × Array Bool) := do
  let (routed, actions) := routeSpanEvents ownedState successfulPrefix
  let (calls, next) := detachFailure routed
  let mut detachedOwners := #[]
  let mut detachedOrdinaryResolutions := 0
  let mut detachedSpanResolutions := 0
  for call in calls do
    match call with
    | .ordinary owner completion copyStarted copyData =>
      detachedOwners := detachedOwners.push owner
      discard <| completion.resolve (.error error)
      detachedOrdinaryResolutions := detachedOrdinaryResolutions + 1
      if let some promise := copyStarted then
        discard <| promise.resolve (.error error)
      if let some channel := copyData then
        discard <| channel.close.toBaseIO
    | .spans owner completion =>
      detachedOwners := detachedOwners.push owner
      discard <| completion.resolve (.error error)
      detachedSpanResolutions := detachedSpanResolutions + 1
    | .cleared => pure ()
  let mut delayedOrdinaryCompletions := 0
  let mut delayedSpanCompletions := 0
  let mut delayedCompletionModes := #[]
  let mut delayedEventCount := 0
  let mut delayedRowCount := 0
  match actions.firstCompletion with
  | .ordinary promise result =>
    delayedCompletionModes := delayedCompletionModes.push false
    discard <| promise.resolve result
    delayedOrdinaryCompletions := delayedOrdinaryCompletions + 1
    if let .ok completedEvents := result then
      delayedEventCount := delayedEventCount + completedEvents.size
  | .spans .. | .none => pure ()
  for action in actions.moreCompletions do
    delayedCompletionModes := delayedCompletionModes.push false
    discard <| action.promise.resolve action.result
    delayedOrdinaryCompletions := delayedOrdinaryCompletions + 1
    if let .ok completedEvents := action.result then
      delayedEventCount := delayedEventCount + completedEvents.size
  match actions.firstCompletion with
  | .spans promise result =>
    delayedCompletionModes := delayedCompletionModes.push true
    discard <| promise.resolve result
    delayedSpanCompletions := delayedSpanCompletions + 1
    if let .ok value := result then
      delayedRowCount := delayedRowCount + value.rows.size
  | .ordinary .. | .none => pure ()
  for action in actions.spanCompletions do
    delayedCompletionModes := delayedCompletionModes.push true
    discard <| action.promise.resolve action.result
    delayedSpanCompletions := delayedSpanCompletions + 1
    if let .ok result := action.result then
      delayedRowCount := delayedRowCount + result.rows.size
  let sideActions := actions.copyStarts.size + actions.copyData.size +
    actions.closeCopyData.size + actions.notices.size +
    actions.notifications.size + (if actions.resolveDrained then 1 else 0)
  let sample : DelayedActionLifecycleSample := {
    next
    detachedOwners
    detachedOrdinaryResolutions
    detachedSpanResolutions
    delayedOrdinaryCompletions
    delayedSpanCompletions
    delayedEventCount
    delayedRowCount
    sideActions }
  pure (sample, delayedCompletionModes)

/-- Route and hold a successful caller prefix, detach the remaining live
suffix through the exact fatal-state transition, resolve every suffix promise
with `error`, and only then resolve the held successful actions.  Callers keep
their own promise references and can inspect the resulting values after this
function returns. -/
@[noinline] def resolveDelayedActionsAfterFailure (ownedState : ConnState)
    (successfulPrefix : Array Machine.SpanEvent) (error : Error) :
    IO DelayedActionLifecycleSample := do
  pure (← resolveDelayedActionsAfterFailureWithModesImpl
    ownedState successfulPrefix error).1

/-- Test-only variant that also records ordinary (`false`) and span (`true`)
completion-resolution calls in their exact effect order. -/
@[noinline] def resolveDelayedActionsAfterFailureWithModes (ownedState : ConnState)
    (successfulPrefix : Array Machine.SpanEvent) (error : Error) :
    IO (DelayedActionLifecycleSample × Array Bool) :=
  resolveDelayedActionsAfterFailureWithModesImpl ownedState successfulPrefix error

end ConnectionQueueBenchmark

/-- Apply failure effects after the coordinator has atomically detached every
pending caller. -/
private def resolveFailure (conn : Connection) (error : Error)
    (calls : Array PendingCall) : IO Unit := do
  for call in calls do
    match call with
    | .ordinary _ completion copyStarted copyData =>
      discard <| completion.resolve (.error error)
      if let some promise := copyStarted then
        discard <| promise.resolve (.error error)
      if let some channel := copyData then
        discard <| channel.close.toBaseIO
    | .spans _ completion =>
      discard <| completion.resolve (.error error)
    | .cleared => pure ()
  discard <| conn.drained.resolve ()
  discard <| conn.notifications.close.toBaseIO
  discard <| conn.outbound.close.toBaseIO

/-- On an abort there is no final TLS flight. Interrupt both directions,
including a blocked reader after an admission or write failure. -/
private def finishFailure (conn : Connection) (error : Error)
    (calls : Array PendingCall) : IO Unit := do
  discard (← conn.background.get).abort.toBaseIO
  resolveFailure conn error calls
  discard <| conn.closeDone.resolve ()

/-- The coordinator is held. No further records can be sealed after a
transport failure, even if another task already detached the callers. -/
private def terminateTlsLocked (conn : Connection) : IO Unit := do
  if let some ref := conn.tls then
    conn.tlsLock.atomically do ref.set (← ref.get).terminate

private def abortLocked (conn : Connection) : Std.AtomicT ConnState IO (Array PendingCall) := do
  terminateTlsLocked conn
  modifyGet fun st => detachFailure { st with abortWriter := true }

private def failConnection (conn : Connection) (error : Error) : IO Unit := do
  let failure? ← conn.state.atomically do
    let cause ← match error, conn.tls with
      | .disconnected, some ref => conn.tlsLock.atomically do
        if (Tls.Client.receiveEOF (← ref.get)).isOk then pure Error.disconnected
        else pure (.transport "TLS connection closed without close_notify")
      | _, _ => pure error
    -- Only the task detaching the calls may close the notification channel.
    -- A concurrent reader may still be delivering its final actions.
    if (← get).life == .closed then
      unless cause matches .disconnected do terminateTlsLocked conn
      return none
    let calls ← match cause with
      | .disconnected => modifyGet detachFailure
      | _ => abortLocked conn
    return some (cause, calls)
  if let some (cause, calls) := failure? then finishFailure conn cause calls

/-- A single grace period covers all queued output, the half-close and (on
local close) the final peer read. Abort and join a stuck worker on expiry. -/
private def drainWriter (conn : Connection) (endNs : Nat) : Async Unit := do
  let bg ← conn.background.get
  if let some writer := bg.writer then
    try awaitOwned writer endNs bg.abort "PostgreSQL writer" catch _ => pure ()
  let a : Attempt := { socket := conn.socket, deadline := some endNs, abort := bg.abort }
  a.shutdown

private partial def writerLoop (conn : Connection) : Async Unit := do
  match ← await (← conn.outbound.recv) with
  | none => pure ()
  | some (.wire wire) =>
    -- Channel close leaves queued values readable. Order permission for
    -- each TLS send with the reader's abort, then release the lock for I/O.
    if conn.tls.isSome then
      if ← conn.state.atomically (do pure (← get).abortWriter) then
        while (← conn.outbound.tryRecv).isSome do pure ()
        return
    try
      conn.socket.send wire
      writerLoop conn
    catch e =>
      failConnection conn (.transport (toString e))

private def enqueueTlsWire (conn : Connection) (wire : ByteArray) : IO Bool := do
  if wire.isEmpty then return true
  conn.outbound.trySend (.wire wire)

/-- Queue a close_notify after all previously sealed records. The caller
holds the coordinator lock, and the writer owns the eventual socket send. -/
private def enqueueCloseNotifyLocked (conn : Connection) : IO Bool := do
  let some ref := conn.tls | return true
  let wire ← conn.tlsLock.atomically do sealCloseNotify ref
  enqueueTlsWire conn wire

private inductive ReaderOutcome where
  | stop
  | abort (error : Error) (calls : Array PendingCall)
  | failed (error : Error) (calls : Array PendingCall) (finalActions : Option RouteActions := none)
  | continued (actions : Option RouteActions) (recoveringCopy : Bool)

/-- A PostgreSQL failure still leaves a usable TLS write direction. Queue
close_notify before detaching callers, preserving the original error. -/
private def closeReaderLocked (conn : Connection) (error : Error)
    (actions : Option RouteActions := none) : Std.AtomicT ConnState IO ReaderOutcome := do
  let queued ← enqueueCloseNotifyLocked conn
  unless queued && (error matches .disconnected) do terminateTlsLocked conn
  let calls ← modifyGet detachFailure
  if calls.isEmpty then
    if let .fatal (.decode reason) := error then
      modify fun st => { st with unclaimedDecodeError := some reason }
  -- COPY admission is exclusive. If COPY IN is still pending, its start in
  -- this read must be resolved by resolveFailure before any producer runs.
  -- Keep completed calls and COPY OUT's buffered data deliverable.
  let actions := match calls[0]? with
    | some (.ordinary _ _ (some _) none) => actions.map fun a => { a with copyStarts := #[] }
    | _ => actions
  return .failed error calls actions

/-- Abort unexpected COPY IN while the coordinator still excludes new
submissions. Simple Query has its own ReadyForQuery. For extended execution
a pre-sent Sync may have been consumed in COPY mode, so retire that session.
Unexpected COPY OUT needs only a bounded drain. -/
private def abortUnexpectedCopy (conn : Connection) (st : ConnState) :
    Std.AtomicT ConnState IO (Except Error Unit) := do
  let some reason := st.copyMismatch | return .ok ()
  let .running pipe := st.machine.phase | return .error (.fatal (.protocol reason))
  let some op := pipe.current | return .error (.fatal (.protocol reason))
  unless op.progress matches .copyIn _ false do return .ok ()
  unless op.kind == .simpleQuery do return .error (.fatal (.protocol reason))
  match Machine.submit st.machine (.copyFail reason) with
  | .error e => return .error (.fatal e)
  | .ok (machine, bytes) =>
    set { st with machine }
    enqueueApplicationLocked conn bytes

/-- The coordinator orders TLS read transitions, generated replies, application
sealing and writer-queue insertion. No socket I/O runs under either lock. -/
private def processWireChunk (conn : Connection) (wireChunk : ByteArray) : IO ReaderOutcome :=
  conn.state.atomically do
    let st ← get
    if st.life == .closed then return .stop
    let opened ← match conn.tls with
      | none => pure (.ok (some wireChunk) ByteArray.empty)
      | some _ => conn.tlsLock.atomically do openTransportBytes conn.tls wireChunk
    match opened with
    | .error error reply =>
      let cause := Error.transport (toString (tlsFailure "read failed" error))
      match reply with
      | .abort =>
        let calls ← modifyGet fun current => detachFailure { current with abortWriter := true }
        return .abort cause calls
      | .flush committed alert =>
        if ← enqueueTlsWire conn committed then
          discard <| enqueueTlsWire conn alert
        return .failed cause (← modifyGet detachFailure)
    | .ok plaintext tlsReply peerClosed =>
      unless ← enqueueTlsWire conn tlsReply do
        return .abort .closed (← abortLocked conn)
      let mut actions? := none
      if let some chunk := plaintext then
        unless chunk.isEmpty do
          match Machine.feedSpansWithPrefix st.machine chunk with
          | .error (e, events) =>
            -- ReadyForQuery may retire one or more callers before a terminal
            -- ErrorResponse in the same read. Fail only the remaining suffix.
            let actions ← modifyGet fun current =>
              let (next, actions) := routeSpanEvents current events
              (actions, next)
            return ← closeReaderLocked conn (.fatal e) (some actions)
          | .ok (machine, events, out) =>
            if let .error error ← enqueueApplicationLocked conn out then
              return ← closeReaderLocked conn error
            let actions ← modifyGet fun current =>
              let (next, actions) := routeSpanEvents { current with machine } events
              (actions, next)
            actions? := some actions
            if actions.pipelinedCopyIn then
              return ← closeReaderLocked conn
                (.fatal (.protocol "COPY started with operations pipelined behind it")) actions?
            if let some reason := machine.decode.bufferedError? then
              return ← closeReaderLocked conn (.fatal (.decode reason)) actions?
      if peerClosed then
        -- Route the last records before detaching the remaining calls.
        return ← closeReaderLocked conn .disconnected actions?
      let current ← get
      if current.copyMismatch.isSome then
        if let .error e ← abortUnexpectedCopy conn current then
          return ← closeReaderLocked conn e actions?
      return .continued actions? current.copyMismatch.isSome

private partial def readerLoop (conn : Connection)
    (receiveSizing : ReceiveSizing := {}) (copyDeadline : Option Nat := none) : Async Unit := do
  try
    let bytes := receiveSizing.bytes.toUInt64
    let chunk ← match copyDeadline with
      | none => conn.socket.recv? bytes
      | some endNs => do
        let some chunk ← selectUntil endNs (conn.socket.recvSelector bytes)
          | throw (IO.userError "unexpected COPY did not reach ReadyForQuery")
        pure chunk
    match chunk with
    | none =>
      failConnection conn .disconnected
    | some wireChunk =>
      let nextReceiveSizing := receiveSizing.afterRead wireChunk.size
      match ← processWireChunk conn wireChunk with
      | .stop => pure ()
      | .abort error calls =>
        -- Do not wait for the writer or flush pending application records.
        finishFailure conn error calls
      | .failed error calls finalActions =>
        if let some actions := finalActions then applyRouteActions conn actions
        resolveFailure conn error calls
        -- The reader owns the final alert. A concurrent close must wait
        -- for the writer even after the last query promise is resolved.
        drainWriter conn ((← IO.monoNanosNow) + 1000000000)
        discard <| conn.closeDone.resolve ()
        if let some actions := finalActions then dispatchNotices conn actions
      | .continued actions? recoveringCopy =>
        if let some actions := actions? then
          applyRouteActions conn actions
          dispatchNotices conn actions
        let deadline ← if !recoveringCopy then pure none
          else if copyDeadline.isSome then pure copyDeadline
          else deadlineFromNow 1000
        readerLoop conn nextReceiveSizing deadline
  catch e =>
    failConnection conn (.transport (toString e))

private def startBackgroundTasks (conn : Connection) (abort : IO Unit) : IO Unit := do
  let writer ← Async.toIO (writerLoop conn)
  conn.background.set { writer := some writer, abort }
  let reader ← Async.toIO (readerLoop conn)
  conn.background.set { reader := some reader, writer := some writer, abort }

private def toSocketAddress (addr : Std.Net.IPAddr) (port : UInt16) : Std.Net.SocketAddress :=
  match addr with
  | .v4 a => .v4 { addr := a, port }
  | .v6 a => .v6 { addr := a, port }

private def recvSslResponse (a : Attempt) : Async UInt8 := do
  let some response ← a.recv "PostgreSQL SSLRequest" 1
    | throw (IO.userError "server closed the connection during SSL negotiation")
  -- `recv? 1` should enforce this itself. Keep the check at the trust boundary:
  -- accepting bytes beyond S/N enables pre-handshake buffer injection.
  unless response.size == 1 do
    throw (IO.userError "server sent an invalid response to PostgreSQL SSLRequest")
  pure (response.get! 0)

private def missingDirectAlpn : IO.Error :=
  IO.userError "direct TLS negotiation failed: server did not select ALPN protocol postgresql"

/-- Finished can share a receive with the start of another record. That
record predates StartupMessage even if its last byte arrives later. Never
wait for a fresh record here. Control-only records may generate replies. -/
private def checkStartupBoundary (a : Attempt) (ref : IO.Ref Tls.Client.State) : Async Unit := do
  while !(← ref.get).decoder.buffered.isEmpty && !(← ref.get).peerClosed do
    let some chunk ← a.recv "TLS handshake"
      | throw (IO.userError "server closed the connection during TLS handshake")
    if let some data ← decodeTransport a (some ref) chunk then
      unless data.isEmpty do
        throw (IO.userError "TLS server sent application data before PostgreSQL startup")
  if (← ref.get).peerClosed then
    sendCloseNotify a ref
    throw (IO.userError (toString Error.disconnected))

private def startTls (a : Attempt) (cfg : ConnectConfig)
    (requireAlpn : Option String := none) :
    Async (IO.Ref Tls.Client.State) := do
  let now := (← Std.Time.Timestamp.now).toSecondsSinceUnixEpoch.toInt
  -- connect has resolved both paths. An anonymous connection stays anonymous
  -- on cancellation even if a default certificate has since appeared.
  let credentials ← if cfg.sslCert.isSome || cfg.sslKey.isSome then
      Tls.ClientCredentials.loadForConnection cfg.sslMode cfg.sslCert cfg.sslKey now
    else pure none
  let identity := credentials.map (·.identity)
  let clientSigningEntropy ← match identity with
    | none => pure {}
    | some id => Tls.ClientCredentials.signingEntropy id
  -- The engine verifies the server before signing or disclosing the client
  -- identity, and before generating client Finished, even without mTLS.
  let loaded? ← if cfg.sslMode.policy.requireHostname then
      some <$> loadTlsTrustStore cfg
    else pure none
  let clientCfg : Tls.Client.Config := {
    serverName := tlsServerName? cfg.host
    -- Check EncryptedExtensions before the engine can sign a client flight.
    alpnProtocols := requireAlpn.toArray
    requireAlpn := requireAlpn.isSome
    peerAuth := loaded?.map fun loaded => { trustStore := loaded.trustStore, now, hostname := cfg.host }
    identity, clientSigningEntropy
    clientRandom := ← HaclStar.Random.bytes 32
    legacySessionId := ← HaclStar.Random.bytes 32
    x25519Private := ← HaclStar.Random.sampleX25519Private
    p256Private := some (← HaclStar.Random.sampleScalar .p256)
    p384Private := some (← HaclStar.Random.sampleScalar .p384)
    p521Private := some (← HaclStar.Random.sampleScalar .p521)
    mlkemSeed := some (← HaclStar.Random.sampleMLKEMSeed)
    cipherSuites := Tls.CipherSuite.all.toArray
    -- P-384 and P-521 remain available via HelloRetryRequest.
    initialKeyShareGroups := some #[.x25519mlkem768, .x25519, .secp256r1] }
  let initial ← match Tls.Client.start clientCfg with
    | .ok output => pure output
    | .error e => throw (tlsFailure "handshake setup failed" e)
  let mut state := initial.state
  let mut pending := initial.wireBytes
  while !state.connected do
    -- Initial or retry ClientHello. Hold the final flight until the check below.
    a.send pending
    let some chunk ← a.recv s!"TLS handshake with {cfg.host}"
      | throw (IO.userError "server closed the connection during TLS handshake")
    match Tls.Client.feedWithFailure state chunk with
    | .error failure =>
      sendTlsFailure a (tlsFailureReply failure)
      match failure.error with
      | .peerChainVerification f => throw (IO.userError (toString (Error.tlsChainVerification f)))
      | .peerHostnameVerification f => throw (IO.userError (toString (Error.tlsHostnameVerification f)))
      | .noApplicationProtocol => throw missingDirectAlpn
      | e => throw (tlsFailure "handshake failed" e)
    | .ok output =>
      state := output.state
      pending := output.wireBytes
      -- Even after Finished, PostgreSQL cannot have replied before StartupMessage.
      unless output.plaintext.isEmpty do
        throw (IO.userError "TLS server sent application data before PostgreSQL startup")
  if requireAlpn == some "postgresql" && state.alpnSelected != some "postgresql" then
    -- An engine invariant failed. Discard even an already sealed client identity.
    state := state.terminate
    throw missingDirectAlpn
  a.send pending
  if cfg.sslMode == .verifyCa then
    try verifyTlsPeer cfg state catch e =>
      sendTlsFailure a (tlsFailureReply { state, error := .badCertificate (toString e) })
      throw e
  let ref ← IO.mkRef state
  checkStartupBoundary a ref
  pure ref

/-- The transport an individual connection attempt uses. -/
inductive ConnectPolicy where
  | plaintext
  | negotiateTls (required : Bool)
  | directTls
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The transport a mode attempts first — read straight off `SslMode.policy`
(`initialAttempt_of_requireEncryption`). -/
def SslMode.initialAttempt : SslMode → ConnectPolicy
  | .disable => .plaintext
  | .allow => .plaintext
  | .prefer => .negotiateTls false
  | .require => .negotiateTls true
  | .verifyCa => .negotiateTls true
  | .verifyFull => .negotiateTls true

private def directModeError : String :=
  "sslnegotiation=direct requires sslmode=require, verify-ca, or verify-full"

/-- Select the initial transport or reject an incompatible configuration
before DNS lookup or socket creation. -/
def SslMode.initialAttemptWith (mode : SslMode) (neg : SslNegotiation) :
    Except String ConnectPolicy :=
  if neg.validFor mode then
    .ok (match neg with
      | .postgres => mode.initialAttempt
      | .direct => .directTls)
  else .error directModeError

theorem initialAttemptWith_direct (m : SslMode) (attempt : ConnectPolicy) :
    m.initialAttemptWith .direct = .ok attempt → attempt = .directTls := by
  unfold SslMode.initialAttemptWith
  split
  · intro h
    exact (Except.ok.inj h).symm
  · intro h
    contradiction

/-- The alternative transport a mode allows. For `prefer` this only applies
to an SSLRequest refused with N, before TLS or PostgreSQL startup. Modes
that require encryption never fall back (`fallbackAttempt_of_requireEncryption`). -/
def SslMode.fallbackAttempt : SslMode → Option ConnectPolicy
  | .allow => some (.negotiateTls true)
  | .prefer => some .plaintext
  | _ => none

private def negotiateTransport (a : Attempt) (cfg : ConnectConfig)
    (policy : ConnectPolicy) :
    Async (Option (IO.Ref Tls.Client.State)) := do
  unless cfg.sslNegotiation.validFor cfg.sslMode do
    throw (IO.userError directModeError)
  match policy with
  | .plaintext => pure none
  | .directTls => some <$> startTls a cfg (requireAlpn := some "postgresql")
  | .negotiateTls required =>
    a.send encodeSSLRequest
    match ← recvSslResponse a with
    | 83 => some <$> startTls a cfg  -- 'S'
    | 78 =>                            -- 'N'
      if !required && cfg.sslMode.fallbackAttempt == some .plaintext then
        pure none
      else
        throw (IO.userError "server does not support TLS, but sslmode requires it")
    | _ =>
      -- In particular, never surface an ErrorResponse smuggled in place of
      -- the one-byte reply (CVE-2024-10977).
      throw (IO.userError "server sent an invalid response to PostgreSQL SSLRequest")

private def connectAddress (peer : Std.Net.SocketAddress) (deadline : Option Nat)
    (context : String) : Async Attempt := do
  checkDeadline deadline context
  let socket ← TCP.Socket.Client.mk
  -- Acquire the descriptor before connect, while the socket is idle.
  socket.bind (match peer with
    | .v4 _ => .v4 ⟨.ofParts 0 0 0 0, 0⟩
    | .v6 _ => .v6 ⟨.ofParts 0 0 0 0 0 0 0 0, 0⟩)
  let a : Attempt := { socket, deadline, abort := ← tcpAbortAction socket.native }
  a.run context (socket.connect peer)
  socket.noDelay
  return a

private def connectSocket (host : String) (port : UInt16) (deadline : Option Nat) :
    Async Attempt := do
  let context := s!"connecting to {host}:{port.toNat}"
  -- A resolver callback can only produce addresses. Start each individual
  -- connect here, after selection, so late DNS completion cannot open sockets.
  checkDeadline deadline context
  let resolve := DNS.getAddrInfo host (toString port.toNat)
  let addrs ← match deadline with
    | none => resolve
    | some endNs => do
      let some result ← selectUntil endNs (completionSelector (← resolve.toIO))
        | throw (IO.userError s!"{context} timed out")
      IO.ofExcept result
  if addrs.isEmpty then throw (IO.userError s!"could not resolve {host}")
  let mut lastError : Option IO.Error := none
  for addr in addrs do
    try
      return ← connectAddress (toSocketAddress addr port) deadline context
    catch e =>
      lastError := some e
  throw (lastError.getD (IO.userError s!"could not connect to {host}:{port.toNat}"))

/-- A startup reply, even ReadyForQuery, can share a read with close_notify.
Never hand an already closed peer to the background reader. -/
private def ensureStartupOpen (tls : Option (IO.Ref Tls.Client.State)) : IO Unit := do
  if let some ref := tls then
    if (Tls.Client.receiveEOF (← ref.get)).isOk then
      throw (IO.userError (toString Error.disconnected))

private def connectAttempt (cfg : ConnectConfig) (onNotice : ErrorFields → IO Unit)
    (policy : ConnectPolicy) (statementCacheCapacity : Nat) (deadline : Option Nat) :
    Async (Except Machine.PgError Connection) := do
  let a ← connectSocket cfg.host cfg.port deadline
  try
    let peer ← a.socket.getPeerName
    let tls ← negotiateTransport a cfg policy
    if cfg.channelBinding == .require && tls.isNone then
      a.shutdown
      return .error (.channelBinding .tlsRequired)
    let tlsServerEndPoint ← match tls with
      | none => pure none
      | some ref =>
        let state ← ref.get
        let some leaf := state.peerCertificates[0]?
          | throw (IO.userError
              "TLS channel binding failed: server certificate is missing")
        pure (some (TLS13.X509.ChannelBinding.tlsServerEndPoint leaf))
    let nonce ← Sasl.Scram.genNonce
    let (m0, startBytes) := Machine.start {
      user := cfg.user
      database := cfg.database
      password := cfg.password
      parameters := cfg.parameters
      requestedVersion := cfg.requestedVersion
      scramNonce := nonce
      channelBinding := cfg.channelBinding
      tlsServerEndPoint }
    sendTransport a tls startBytes
    let mut m := m0
    let mut notifications : Array Notification := #[]
    let mut ready := false
    while !ready do
      match ← recvTransport a tls with
      | none => throw (IO.userError (toString Error.disconnected))
      | some chunk =>
        match ← Machine.feedWithAuthCheck m chunk (checkDeadline deadline "SCRAM authentication") with
        | .error e =>
          if let some ref := tls then sendCloseNotify a ref
          a.shutdown
          return .error e
        | .ok (m', events, out) =>
          ensureStartupOpen tls
          if let some reason := m'.decode.bufferedError? then
            if let some ref := tls then sendCloseNotify a ref
            a.shutdown
            return .error (.decode reason)
          m := m'
          sendTransport a tls out
          for ev in events do
            match ev with
            | .ready _ => ready := true
            | .notice fields => onNotice fields
            | .notification pid channel payload =>
              notifications := notifications.push ⟨pid, channel, payload⟩
            | _ => pure ()
    let state ← Std.Mutex.new { machine := m }
    let conn : Connection := {
      socket := a.socket, tls, state, onNotice, peer, host := cfg.host, port := cfg.port
      tlsLock := ← Std.Mutex.new ()
      outbound := ← Std.CloseableChannel.new
      notifications := ← Std.CloseableChannel.new
      background := ← IO.mkRef {}
      drained := ← IO.Promise.new
      closeDone := ← IO.Promise.new
      connectTimeoutMs := cfg.connectTimeoutMs
      sslMode := cfg.sslMode
      sslNegotiation := cfg.sslNegotiation
      sslRootCert := cfg.sslRootCert
      sslCert := cfg.sslCert
      sslKey := cfg.sslKey
      cancelKey := m.cancelKey?
      statements := ← IO.mkRef { capacity := statementCacheCapacity } }
    for notification in notifications do
      discard <| conn.notifications.trySend notification
    startBackgroundTasks conn a.abort
    pure (.ok conn)
  catch e =>
    a.shutdown
    throw e

private def indicatesTlsRequired (fields : ErrorFields) : Bool :=
  (fields.severityCode? <|> fields.severity?) == some "FATAL" &&
    fields.sqlState? == some "28000" && fields.message?.any fun message =>
      (message.startsWith "no pg_hba.conf entry for host \"" ||
       message.startsWith "pg_hba.conf rejects connection for host \"") &&
      message.endsWith "\", no encryption"

/-- Only a plaintext pg_hba transport mismatch may trigger a fresh TLS
attempt. A PostgreSQL startup error can never authorize a downgrade. -/
def SslMode.fallbackTriggered : SslMode → ErrorFields → Bool
  | .allow, fields => indicatesTlsRequired fields
  | _, _ => false

/-!
### Transport-policy laws

`connect` makes exactly two decisions — which transport to attempt, and
whether to retry — and both are these pure tables, so the guarantees of
`SslMode.policy` carry into the connect path.
-/

/-- A mode that requires encryption demands TLS on its first attempt. -/
theorem initialAttempt_of_requireEncryption {m : SslMode}
    (h : (m.policy).requireEncryption = true) :
    m.initialAttempt = .negotiateTls true := by
  cases m <;> first | rfl | exact absurd h (by decide)

/-- **No insecure fallback in the connect path**: a mode that requires
encryption has no retry at all, so no failure can downgrade it to plaintext. -/
theorem fallbackAttempt_of_requireEncryption {m : SslMode}
    (h : (m.policy).requireEncryption = true) : m.fallbackAttempt = none := by
  cases m <;> first | rfl | exact absurd h (by decide)

/-- The retry table agrees with the policy table. -/
theorem fallbackAttempt_isSome (m : SslMode) :
    (m.fallbackAttempt).isSome = (m.policy).allowsFallback := by
  cases m <;> rfl

/-- Nothing is ever retried for a mode with no fallback. -/
theorem fallbackTriggered_of_no_fallback {m : SslMode}
    (h : m.fallbackAttempt = none) (fields : ErrorFields) :
    m.fallbackTriggered fields = false := by
  cases m <;> first | rfl | exact absurd h (by simp [SslMode.fallbackAttempt])

/-- A retry never gives up encryption a mode already achieved: the only
plaintext fallback belongs to `prefer`, which does not require encryption. -/
theorem fallback_plaintext_only_unencrypted {m : SslMode}
    (h : m.fallbackAttempt = some .plaintext) :
    (m.policy).requireEncryption = false := by
  cases m <;> first | rfl | exact absurd h (by simp [SslMode.fallbackAttempt])

private def finishConnectAttempt (result : Except Machine.PgError Connection) :
    Async Connection :=
  match result with
  | .ok conn => pure conn
  | .error (.channelBinding failure) =>
    throw (IO.userError (toString (Error.channelBinding failure)))
  | .error e => throw (IO.userError (toString (Error.fatal e)))

/-- Connect and authenticate. `require` encrypts and verifies CertificateVerify
proof of possession but deliberately does not validate certificate identity.
`verify-ca` additionally validates a path to the configured trust store;
`verify-full` also verifies the connection hostname. Fatal problems throw
`IO.Error`. `onNotice` runs asynchronously in wire order, one callback at a
time per connection. Callbacks may reenter `close`, which does not wait for
their completion. Throwing from a callback leaves the connection unaffected.

Both transport decisions come from the pure tables `SslMode.initialAttemptWith`
and `SslMode.fallbackAttempt`, which are proved to follow `SslMode.policy` —
in particular no encryption-requiring mode has any retry
(`fallbackAttempt_of_requireEncryption`). -/
def connect (cfg : ConnectConfig) (onNotice : ErrorFields → IO Unit := fun _ => pure ())
    (statementCacheCapacity : Nat := StatementCache.defaultCapacity) :
    Async Connection := do
  IO.ofExcept cfg.validateStartupParameters
  let deadline ← deadlineFromNow cfg.connectTimeoutMs
  let policy ← IO.ofExcept (cfg.sslMode.initialAttemptWith cfg.sslNegotiation)
  -- Resolve once so plaintext attempts reject explicit credentials too, and
  -- retries and cancellation use the same selection without retaining secrets.
  let credentials ← Tls.ClientCredentials.resolve cfg.sslMode cfg.sslCert cfg.sslKey
  let cfg := { cfg with
    sslCert := credentials.map (·.certPath)
    sslKey := credentials.map (·.keyPath) }
  let onNotice ← noticeDispatcher onNotice
  match ← connectAttempt cfg onNotice policy statementCacheCapacity deadline with
  | .ok conn => pure conn
  | .error e =>
    match cfg.sslMode.fallbackAttempt with
    | none => finishConnectAttempt (.error e)
    | some fallback =>
      match e with
      | .serverFatal fields =>
        if cfg.sslMode.fallbackTriggered fields then
          finishConnectAttempt
            (← connectAttempt cfg onNotice fallback statementCacheCapacity deadline)
        else
          finishConnectAttempt (.error e)
      | _ => finishConnectAttempt (.error e)

/-- Connect from a `postgres://` URL. -/
def connectUri (uri : String) (onNotice : ErrorFields → IO Unit := fun _ => pure ()) :
    Async Connection := do
  match ConnectConfig.parseUri uri with
  | .ok cfg => connect cfg onNotice
  | .error e => throw (IO.userError e)

/-- A prepared statement's wire metadata (from Parse + Describe). -/
structure Statement where
  name : String
  paramTypes : Array UInt32 := #[]
  columns : Array ColumnDesc := #[]
  deriving Repr, Inhabited

namespace Connection

private def rejected (message : String) : Error :=
  .rejected (.rejectedInvalid message)

private def isBoundary : Machine.Request → Bool
  | .sync | .simpleQuery _ => true
  | _ => false

private def isRunControl : Machine.Request → Bool
  | .flush | .copyData _ | .copyDone | .copyFail _ | .terminate => true
  | _ => false

private def validateCounts : Machine.Request → Except Error Unit
  | .parse _ _ oids => (Frontend.validateParseCount oids).mapError rejected
  | .bind _ _ pf ps rf => (Frontend.validateBindCounts pf ps rf).mapError rejected
  | _ => .ok ()

private def validateRunPrefix (reqs : @& Array Machine.Request)
    (limit index : Nat) (limitBound : limit ≤ reqs.size) : Except Error Unit :=
  if indexBound : index < limit then do
    have requestBound : index < reqs.size :=
      Nat.lt_of_lt_of_le indexBound limitBound
    let req := reqs[index]
    if isBoundary req then
      throw (rejected "run does not allow requests after a response boundary")
    if isRunControl req then
      throw (rejected "run does not accept COPY, Flush, or Terminate control requests")
    validateCounts req
    validateRunPrefix reqs limit (index + 1) limitBound
  else
    pure ()
termination_by limit - index
decreasing_by omega

private def validateRun (reqs : Array Machine.Request) : Except Error Unit := do
  if reqs.isEmpty then
    throw (rejected "run needs a non-empty request batch")
  if reqs.size > 1024 then
    throw (rejected "run batch exceeds the 1024-request safety limit")
  let some final := reqs.back?
    | throw (rejected "run needs a non-empty request batch")
  unless isBoundary final do
    throw (rejected "run needs a final sync or simpleQuery boundary")
  validateRunPrefix reqs (reqs.size - 1) 0 (Nat.sub_le _ _)
  if isRunControl final then
    throw (rejected "run does not accept COPY, Flush, or Terminate control requests")
  -- A simple query must be the entire batch.  Extended-protocol error
  -- recovery skips to the batch's own Sync (`Machine.taggedDropUntilSync`
  -- stops only at `OpKind.sync`), so a Query boundary after extended requests
  -- would let recovery drop past this owner's batch into later owners' ops,
  -- misattributing their completions.  Admitting only sync-terminated
  -- extended batches is what makes recovery owner-local
  -- (`Machine.taggedStep_error_stays_in_batch`).
  if (final matches Machine.Request.simpleQuery _) && reqs.size != 1 then
    throw (rejected
      "run does not allow extended requests before a simpleQuery boundary; end extended batches with sync")
  pure ()

/-- The exact unnamed prepared batch passes all structural gates. Its
remaining validation is precisely the encoder's count check. -/
private theorem validateRun_unnamedPrepared
    (statement : String) (paramFormats : Array UInt16)
    (params : Array (Option ByteArray)) (resultFormats : Array UInt16) :
    validateRun #[
      .bind "" statement paramFormats params resultFormats,
      .describePortal "", .execute "" 0, .sync] =
        (Frontend.validateBindCounts paramFormats params resultFormats).mapError rejected := by
  simp [validateRun, validateRunPrefix, isBoundary, isRunControl, validateCounts]
  cases Frontend.validateBindCounts paramFormats params resultFormats <;> rfl

end Connection

namespace PreparedAdmissionBenchmark

/-- Exact observable result of the pure prepared-admission composite. -/
structure Result where
  machine : Machine.State
  wire : ByteArray
  routing : CursorQueue Machine.TaggedOp

/-- Share result/error routing between the String and cached-name benchmark
seams.  Keeping this out of line prevents the benchmark-only comparison from
duplicating the production-shaped routing body in generated native code. -/
@[noinline] private def finishCandidate
    (routing : CursorQueue Machine.TaggedOp) (owner : Machine.OwnerId)
    (submitted : Except Machine.PgError (Machine.State × ByteArray)) :
    Except Error Result :=
  match submitted with
  | .error error => .error (.rejected error)
  | .ok (next, wire) =>
    .ok (Result.mk next wire (appendUnnamedPreparedRouting routing owner))

/-- Former production composite: construct and validate the request array,
submit it through the compiled production array seam (`submitAll`, including
its PG-22 specialization), then scan it again for routing.  The array is
intentionally constructed inside every call. -/
@[noinline] def reference (machine : Machine.State)
    (routing : CursorQueue Machine.TaggedOp) (owner : Machine.OwnerId)
    (statement : String) (paramFormats : Array UInt16)
    (params : Array (Option ByteArray)) (resultFormats : Array UInt16) :
    Except Error Result :=
  let reqs : Array Machine.Request := #[
    .bind "" statement paramFormats params resultFormats,
    .describePortal "", .execute "" 0, .sync]
  match Connection.validateRun reqs with
  | .error error => .error error
  | .ok () =>
    match Machine.submitAll machine reqs with
    | .error error => .error (.rejected error)
    | .ok (next, wire) =>
      .ok (Result.mk next wire (appendRequestRouting routing owner reqs))

/-- Exact production prepared-admission composite. -/
@[noinline] def candidate (machine : Machine.State)
    (routing : CursorQueue Machine.TaggedOp) (owner : Machine.OwnerId)
    (statement : String) (paramFormats : Array UInt16)
    (params : Array (Option ByteArray)) (resultFormats : Array UInt16) :
    Except Error Result :=
  match (Frontend.validateBindCounts paramFormats params resultFormats).mapError Connection.rejected with
  | .error error => .error error
  | .ok () => finishCandidate routing owner <|
    Machine.submitUnnamedPrepared machine statement paramFormats params resultFormats

/-- The same production admission composite with a cached, proof-indexed
statement-name representation. -/
@[noinline] def candidateUtf8 {statement : String} (machine : Machine.State)
    (routing : CursorQueue Machine.TaggedOp) (owner : Machine.OwnerId)
    (encoded : @& Frontend.EncodedUtf8 statement)
    (paramFormats : Array UInt16) (params : Array (Option ByteArray))
    (resultFormats : Array UInt16) : Except Error Result :=
  match (Frontend.validateBindCounts paramFormats params resultFormats).mapError Connection.rejected with
  | .error error => .error error
  | .ok () => finishCandidate routing owner <|
    Machine.submitUnnamedPreparedUtf8 machine encoded paramFormats params resultFormats

/-- Cached UTF-8 admission preserves complete machine state, wire bytes,
physical routing storage and exact errors. -/
theorem candidateUtf8_eq_candidate {statement : String} (machine : Machine.State)
    (routing : CursorQueue Machine.TaggedOp) (owner : Machine.OwnerId)
    (encoded : Frontend.EncodedUtf8 statement)
    (paramFormats : Array UInt16) (params : Array (Option ByteArray))
    (resultFormats : Array UInt16) :
    candidateUtf8 machine routing owner encoded paramFormats params resultFormats =
      candidate machine routing owner statement paramFormats params resultFormats := by
  unfold candidateUtf8 candidate
  rw [Machine.submitUnnamedPreparedUtf8_eq]

/-- The optimized pure composite is exactly the former validate/submit/route
composite over complete machine state, wire bytes, physical routing storage,
and errors. -/
theorem candidate_eq_reference (machine : Machine.State)
    (routing : CursorQueue Machine.TaggedOp) (owner : Machine.OwnerId)
    (statement : String) (paramFormats : Array UInt16)
    (params : Array (Option ByteArray)) (resultFormats : Array UInt16) :
    candidate machine routing owner statement paramFormats params resultFormats =
      reference machine routing owner statement paramFormats params resultFormats := by
  unfold candidate reference
  simp only [Connection.validateRun_unnamedPrepared]
  cases (Frontend.validateBindCounts paramFormats params resultFormats).mapError Connection.rejected with
  | error => rfl
  | ok =>
    rw [Machine.submitUnnamedPrepared_eq_submitAll]
    cases hsubmit : Machine.submitAll machine #[
        .bind "" statement paramFormats params resultFormats,
        .describePortal "", .execute "" 0, .sync] with
    | error error => simp [finishCandidate]
    | ok result =>
      obtain ⟨next, wire⟩ := result
      simp only [finishCandidate]
      rw [appendUnnamedPreparedRouting_eq_appendRequestRouting routing owner statement
        paramFormats params resultFormats]

end PreparedAdmissionBenchmark

namespace ConnectionQueueBenchmark

/-- Logical pre-fusion request tagging retained only for differential tests
and the focused counter harness. -/
@[noinline] def routeRequestsReference (owner : Machine.OwnerId)
    (reqs : Array Machine.Request) : List Machine.TaggedOp :=
  let kinds := reqs.toList.filterMap requestOpKind?
  let tagged := kinds.map fun kind => ({ owner, kind } : Machine.TaggedOp)
  (appendRouting {} tagged).toList

/-- Exact production request-to-routing append, projected to a list after the
measured work so tests can compare logical order. -/
@[noinline] def routeRequestsCandidate (owner : Machine.OwnerId)
    (reqs : Array Machine.Request) : List Machine.TaggedOp :=
  (appendRequestRouting {} owner reqs).toList

end ConnectionQueueBenchmark

namespace Connection

private inductive CoordinatorResult (α : Type) where
  | rejected (error : Error)
  | failed (error : Error) (calls : Array PendingCall)
  | ok (value : α)

private def rejectClosed (st : ConnState) : Std.AtomicT ConnState IO (CoordinatorResult α) := do
  let some reason := st.unclaimedDecodeError | return .rejected .closed
  set { st with unclaimedDecodeError := none }
  return .rejected (.fatal (.decode reason))

set_option compiler.small 11 in
private def submitBatch (conn : Connection) (reqs : Array Machine.Request)
    (exclusive : Bool := false)
    (copyStarted : Option (IO.Promise (Except Error Machine.CopyInfo)) := none)
    (copyData : Option (Std.CloseableChannel ByteArray) := none) :
    IO (Except Error PendingCall) := do
  match validateRun reqs with
    | .ok () => pure ()
    | .error e => return .error e
  let completion : IO.Promise CallResult ← IO.Promise.new
  let submitted : CoordinatorResult PendingCall ← conn.state.atomically do
    let st ← get
    match st.life with
    | .closing | .closed => rejectClosed st
    | .open =>
      if st.exclusiveOwner.isSome then
        pure (.rejected (rejected "a COPY operation owns the connection"))
      else
        match Machine.submitAll st.machine reqs with
        | .error e => pure (.rejected (.rejected e))
        | .ok (machine, bytes) =>
          let owner := st.nextOwner
          let call := PendingCall.ordinary owner completion copyStarted copyData
          -- Admission order, owner order, and writer-queue order are one
          -- transaction.  `trySend` is nonblocking, so no peer wait occurs
          -- while the coordinator is held.
          match ← enqueueApplicationLocked conn bytes with
          | .error error =>
            let calls ← abortLocked conn
            pure (.failed error calls)
          | .ok () =>
            modifyGet fun current =>
              (.ok call, { current with
                machine
                routing := appendRequestRouting current.routing owner reqs
                pending := current.pending.push call
                nextOwner := owner + 1
                exclusiveOwner := if exclusive then some owner else none })
  match submitted with
  | .rejected e => pure (.error e)
  | .failed e calls =>
    finishFailure conn e calls
    pure (.error e)
  | .ok call => pure (.ok call)

set_option compiler.small 11 in
/-- Span-retaining admission is separate from ordinary/COPY admission so each
call allocates exactly its selected completion promise and the queued call is
the completion-mode tag itself, rather than a wrapper around another sum. -/
private def submitSpanBatch (conn : Connection) (reqs : Array Machine.Request) :
    IO (Except Error PendingCall) := do
  match validateRun reqs with
    | .ok () => pure ()
    | .error e => return .error e
  let completion : IO.Promise SpanCallResult ← IO.Promise.new
  let submitted : CoordinatorResult PendingCall ← conn.state.atomically do
    let st ← get
    match st.life with
    | .closing | .closed => rejectClosed st
    | .open =>
      if st.exclusiveOwner.isSome then
        pure (.rejected (rejected "a COPY operation owns the connection"))
      else
        match Machine.submitAll st.machine reqs with
        | .error e => pure (.rejected (.rejected e))
        | .ok (machine, bytes) =>
          let owner := st.nextOwner
          let call := PendingCall.spans owner completion
          match ← enqueueApplicationLocked conn bytes with
          | .error error =>
            let calls ← abortLocked conn
            pure (.failed error calls)
          | .ok () =>
            modifyGet fun current =>
              (.ok call, { current with
                machine
                routing := appendRequestRouting current.routing owner reqs
                pending := current.pending.push call
                nextOwner := owner + 1 })
  match submitted with
  | .rejected e => pure (.error e)
  | .failed e calls =>
    finishFailure conn e calls
    pure (.error e)
  | .ok call => pure (.ok call)

/- The mode is an unboxed branch and the dependent representation erases to
one pointer: a legacy `String` when `cached = false`, or its proof-indexed
cached bytes when `cached = true`.  The branch is evaluated only after the
connection-level admission checks. -/
private abbrev PreparedNameArg (cached : Bool) (statement : String) : Type :=
  match cached with
  | false => String
  | true => Frontend.EncodedUtf8 statement

/-- Select the String or cached-byte machine seam only after connection-level
admission.  The no-inline boundary prevents ownership lowering from projecting
machine state on closed or COPY-owned rejection paths. -/
@[noinline] private def submitPreparedName {statement : String}
    (machine : Machine.State) (cached : Bool)
    (name : @& PreparedNameArg cached statement)
    (paramFormats : Array UInt16) (params : Array (Option ByteArray))
    (resultFormats : Array UInt16) :
    Except Machine.PgError (Machine.State × ByteArray) :=
  match h : cached with
  | false => Machine.submitUnnamedPrepared machine
      (cast (by simp [PreparedNameArg]) name) paramFormats params resultFormats
  | true => Machine.submitUnnamedPreparedUtf8 (statement := statement) machine
      (cast (by simp [PreparedNameArg]) name) paramFormats params resultFormats

set_option compiler.small 11 in
/-- Span admission specialized for the unnamed prepared batch.
`validateRun_unnamedPrepared` proves that omitting the generic scan
does not change admission.  Promise creation and the complete coordinator,
writer, failure, pending, and owner transaction remain identical to
`submitSpanBatch`. -/
@[noinline] private def submitUnnamedPreparedSpanBatchCore {statement : String}
    (conn : Connection) (cached : Bool)
    (name : @& PreparedNameArg cached statement)
    (paramFormats : Array UInt16)
    (params : Array (Option ByteArray)) (resultFormats : Array UInt16) :
    IO (Except Error PendingCall) := do
  if let .error why := Frontend.validateBindCounts paramFormats params resultFormats then
    return .error (rejected why)
  let completion : IO.Promise SpanCallResult ← IO.Promise.new
  let submitted : CoordinatorResult PendingCall ← conn.state.atomically do
    let st ← get
    match st.life with
    | .closing | .closed => rejectClosed st
    | .open =>
      if st.exclusiveOwner.isSome then
        pure (.rejected (rejected "a COPY operation owns the connection"))
      else
        let admitted := submitPreparedName st.machine cached name paramFormats params
          resultFormats
        match admitted with
        | .error e => pure (.rejected (.rejected e))
        | .ok (machine, bytes) =>
          let owner := st.nextOwner
          let call := PendingCall.spans owner completion
          match ← enqueueApplicationLocked conn bytes with
          | .error error =>
            let calls ← abortLocked conn
            pure (.failed error calls)
          | .ok () =>
            modifyGet fun current =>
              (.ok call, { current with
                machine
                routing := appendUnnamedPreparedRouting current.routing owner
                pending := current.pending.push call
                nextOwner := owner + 1 })
  match submitted with
  | .rejected e => pure (.error e)
  | .failed e calls =>
    finishFailure conn e calls
    pure (.error e)
  | .ok call => pure (.ok call)

private def submitCopyControl (conn : Connection) (owner : Machine.OwnerId)
    (request : Machine.Request) : IO (Except Error Unit) := do
  let submitted : CoordinatorResult Unit ← conn.state.atomically do
    let st ← get
    if st.life == .closed then
      pure (.rejected Error.closed)
    else if st.exclusiveOwner != some owner then
      pure (.rejected (rejected "COPY ownership is no longer active"))
    else
      match Machine.submit st.machine request with
      | .error e => pure (.rejected (.rejected e))
      | .ok (machine, bytes) =>
        match ← enqueueApplicationLocked conn bytes with
        | .error error =>
          let calls ← abortLocked conn
          pure (.failed error calls)
        | .ok () =>
          modifyGet fun current => (.ok (), { current with machine })
  match submitted with
  | .rejected e => pure (.error e)
  | .failed e calls =>
    finishFailure conn e calls
    pure (.error e)
  | .ok () => pure (.ok ())

private def awaitCallCompletion
    (completion : IO.Promise CallResult) : Async CallResult :=
  Async.ofAsyncTask <| completion.result?.map (sync := true) fun
    | some result => (Except.ok result : Except IO.Error CallResult)
    | none => Except.error (IO.userError
        "PostgreSQL call completion promise was dropped")

/-- Keep acknowledgements even for unexpected COPY. The caller checks for
COPY when interpreting the batch, after settling any cached statement. -/
private def runEvents (conn : Connection) (reqs : Array Machine.Request) : Async CallResult := do
  match ← submitBatch conn reqs with
  | .error e => pure (.error e)
  | .ok (.ordinary _ completion _ _) => awaitCallCompletion completion
  | .ok (.spans ..) =>
    pure (.error (rejected "ordinary completion mode was not installed"))
  | .ok .cleared =>
    pure (.error (rejected "cleared call escaped ordinary admission"))

/-- Submit one bounded batch.  Batches are admitted concurrently and written
in submission order.  Each batch must have exactly one final ReadyForQuery
boundary; protocol-control traffic is reserved for the dedicated COPY/close
paths. -/
def run (conn : Connection) (reqs : Array Machine.Request) :
    Async (Except Error (Array Machine.Event)) := do
  return (← runEvents conn reqs).bind fun events =>
    match events.findSome? (unexpectedCopyError? events) with
    | some error => .error error
    | none => .ok events

/-- Interpret a simple-query event stream: one `Rows` per statement. -/
private def foldSimple (events : Array Machine.Event) :
    Except Error (Array Rows) := Id.run do
  let mut results : Array Rows := #[]
  let mut current : Rows := {}
  let mut firstError : Option ErrorFields := none
  for ev in events do
    match ev with
    | .rowDescription columns => current := { columns, rows := #[], tag := "" }
    | .dataRow row => current := { current with rows := current.rows.push row }
    | .commandComplete tag =>
      results := results.push { current with tag }
      current := {}
    | .emptyQuery =>
      results := results.push { tag := "EMPTY" }
      current := {}
    | .errorResponse fields =>
      if firstError.isNone then firstError := some fields
    | _ => if let some error := unexpectedCopyError? events ev then return .error error
  match firstError with
  | some fields => return .error (.server fields)
  | none => return .ok results

def query (conn : Connection) (sql : String) : Async (Except Error (Array Rows)) := do
  match ← submitBatch conn #[.simpleQuery sql] with
  | .error e => pure (.error e)
  | .ok (.ordinary _ completion _ _) =>
    Async.ofAsyncTask <| completion.result?.map (sync := false) fun
      | some result =>
        (Except.ok (result.bind foldSimple) :
          Except IO.Error (Except Error (Array Rows)))
      | none => Except.error (IO.userError
          "PostgreSQL call completion promise was dropped")
  | .ok (.spans ..) =>
    pure (.error (rejected "ordinary completion mode was not installed"))
  | .ok .cleared =>
    pure (.error (rejected "cleared call escaped ordinary admission"))

def exec (conn : Connection) (sql : String) : Async (Except Error (Array String)) := do
  pure ((← conn.query sql).map (·.map (·.tag)))

/-- The transaction combinator needs a confirmed ROLLBACK even if the
connection failed before ReadyForQuery. Every other incomplete reply
remains a failure, including a COMMIT tag without the idle boundary. -/
def commitTags (conn : Connection) : Async (Except Error (Array String)) := do
  match ← submitBatch conn #[.simpleQuery "COMMIT"] with
  | .error e => return .error e
  | .ok (.ordinary owner completion ..) =>
    match ← awaitCallCompletion completion with
    | .ok events => return (foldSimple events).map (·.map (·.tag))
    | .error e =>
      if ← conn.state.atomically (do pure ((← get).confirmedRollbackOwner == some owner)) then
        return .ok #["ROLLBACK"]
      return .error e
  | .ok _ => return .error (rejected "ordinary completion mode was not installed")

private def foldPrepare (name : String) (events : Array Machine.Event) :
    Except Error Statement := Id.run do
  let mut stmt : Statement := { name }
  for ev in events do
    match ev with
    | .parameterDescription oids => stmt := { stmt with paramTypes := oids }
    | .rowDescription columns => stmt := { stmt with columns }
    | .errorResponse fields => return .error (.server fields)
    | _ => pure ()
  return .ok stmt

private def foldExecute (events : Array Machine.Event) : Except Error Rows := Id.run do
  let mut result : Rows := {}
  for ev in events do
    match ev with
    | .rowDescription columns => result := { result with columns }
    | .dataRow row => result := { result with rows := result.rows.push row }
    | .commandComplete tag => result := { result with tag }
    | .emptyQuery => result := { result with tag := "EMPTY" }
    | .errorResponse fields => return .error (.server fields)
    | _ => if let some error := unexpectedCopyError? events ev then return .error error
  return .ok result

namespace SpanResultFold

/-- Former post-Promise span-result fold, expressed as a structural list
recursion so the routing-completion fold can be proved equal for every event
array rather than only for protocol-reachable traces. -/
private def referenceList :
    List Machine.Event → SpanRows → Except Error SpanRows
  | [], result => .ok result
  | event :: events, result =>
    match event with
    | .rowDescription columns =>
      referenceList events { result with columns }
    | .commandComplete tag =>
      referenceList events { result with tag }
    | .emptyQuery =>
      referenceList events { result with tag := "EMPTY" }
    | .errorResponse fields => .error (.server fields)
    | _ => referenceList events result

/-- Logical pre-optimization span-result interpretation. -/
def reference (payload : SpanCallPayload) : Except Error SpanRows :=
  referenceList payload.events.toList { rows := payload.rows }

/-- Routing-completion interpretation used by production, projected as a pure
complete-result function for differential tests and assurance. -/
def candidate (payload : SpanCallPayload) : Except Error SpanRows :=
  foldSpanCallResult payload.events payload.rows

private def referenceFrom (state : SpanResultFoldState)
    (events : List Machine.Event) (rows : Array Protocol.DataRowSpans) :
    Except Error SpanRows :=
  match state with
  | .initial => referenceList events { rows }
  | .value columns tag => referenceList events { columns, rows, tag }
  | .serverError fields => .error (.server fields)

private theorem referenceFrom_observe (state : SpanResultFoldState)
    (event : Machine.Event) (events : List Machine.Event)
    (rows : Array Protocol.DataRowSpans) :
    referenceFrom (state.observe event) events rows =
      referenceFrom state (event :: events) rows := by
  cases state <;> cases event <;> rfl

private theorem finish_foldl_eq_referenceFrom (events : List Machine.Event)
    (state : SpanResultFoldState) (rows : Array Protocol.DataRowSpans) :
    (events.foldl SpanResultFoldState.observe state).finish rows =
      referenceFrom state events rows := by
  induction events generalizing state with
  | nil => cases state <;> rfl
  | cons event events ih =>
    simp only [List.foldl_cons]
    rw [ih, referenceFrom_observe]

/-- Folding metadata at routing completion is totally equal to the former
post-Promise fold, including last-successful metadata and first-server-error
precedence, for every ordinary event array and retained-row array. -/
theorem candidate_eq_reference (payload : SpanCallPayload) :
    candidate payload = reference payload := by
  unfold candidate reference
  unfold foldSpanCallResult
  rw [← Array.foldl_toList]
  simpa [referenceFrom] using
    finish_foldl_eq_referenceFrom payload.events.toList
      SpanResultFoldState.initial payload.rows

end SpanResultFold

def prepare (conn : Connection) (name sql : String) (paramTypeOids : Array UInt32 := #[]) :
    Async (Except Error Statement) := do
  pure ((← conn.run #[.parse name sql paramTypeOids, .describeStatement name, .sync]).bind
    (foldPrepare name))

@[noinline] private def executeSpansCore {statement : String} (conn : Connection)
    (cached : Bool) (name : @& PreparedNameArg cached statement)
    (params : Array (Option ByteArray) := #[])
    (paramFormats : Array UInt16 := #[])
    (resultFormats : Array UInt16 := #[]) : Async (Except Error SpanRows) := do
  let call ← match ← submitUnnamedPreparedSpanBatchCore conn cached name paramFormats params
      resultFormats with
    | .error error => return .error error
    | .ok call => pure call
  let completion ← match call with
    | .spans _ completion => pure completion
    | .ordinary .. => return .error (rejected "span completion mode was not installed")
    | .cleared => return .error (rejected "cleared call escaped span admission")
  let result ← Async.ofAsyncTask <| completion.result?.map (sync := true) fun
    | some result => (Except.ok result : Except IO.Error SpanCallResult)
    | none => Except.error (IO.userError
        "PostgreSQL span call completion promise was dropped")
  pure result

/-- Execute a prepared statement with its proof-indexed statement-name bytes
already cached, while retaining one payload owner per DataRow. -/
def executeSpansUtf8 {statement : String} (conn : Connection)
    (encoded : @& Frontend.EncodedUtf8 statement)
    (params : Array (Option ByteArray) := #[])
    (paramFormats : Array UInt16 := #[])
    (resultFormats : Array UInt16 := #[]) : Async (Except Error SpanRows) :=
  executeSpansCore conn true encoded params paramFormats resultFormats

/-- Execute a prepared statement while retaining one payload owner per DataRow.
The ordinary `execute` API remains materialized. -/
def executeSpans (conn : Connection) (statement : String)
    (params : Array (Option ByteArray) := #[])
    (paramFormats : Array UInt16 := #[])
    (resultFormats : Array UInt16 := #[]) : Async (Except Error SpanRows) :=
  executeSpansCore (statement := statement) conn false statement params paramFormats
    resultFormats

def execute (conn : Connection) (statement : String)
    (params : Array (Option ByteArray) := #[])
    (paramFormats : Array UInt16 := #[])
    (resultFormats : Array UInt16 := #[]) : Async (Except Error Rows) := do
  pure ((← runEvents conn #[
    .bind "" statement paramFormats params resultFormats,
    .describePortal "",
    .execute "" 0,
    .sync]).bind foldExecute)

private inductive NotificationWait where
  | received (notification : Option Notification)
  | timeout

/-- Await one notification without competing with the connection reader for
socket ownership. -/
def waitNotification (conn : Connection) (timeoutMs : Nat := 1000) :
    Async (Except Error (Option Notification)) := do
  let sleep ← Sleep.mk (Std.Time.Millisecond.Offset.ofNat timeoutMs)
  let event ← Selectable.one #[
    .case conn.notifications.recvSelector
      (fun item => pure (NotificationWait.received item)),
    .case sleep.selector (fun _ => pure NotificationWait.timeout)]
  match event with
  | .timeout => pure (.ok none)
  | .received (some notification) => pure (.ok (some notification))
  | .received none =>
    let closed ← conn.state.atomically do pure ((← get).life != .open)
    pure (.error (if closed then .closed else .disconnected))

private def commandTag (events : Array Machine.Event) : String :=
  (events.findSome? fun
    | .commandComplete tag => some tag
    | _ => none).getD ""

/-- The request batch for one cached execution: leftover closes, a `Parse`
unless the statement is reused, then the same portal sequence as `execute`. -/
private def cachedRequests (plan : StatementCache.Plan) (sql : String)
    (params : Array (Option ByteArray)) (paramFormats resultFormats : Array UInt16) :
    Array Machine.Request :=
  let closes := plan.close.toArray.map fun id =>
    Machine.Request.closeStatement (StatementCache.statementName id)
  let (name, parse) : String × Array Machine.Request := match plan.use with
    | .reuse id => (StatementCache.statementName id, #[])
    | .prepare id =>
      (StatementCache.statementName id, #[.parse (StatementCache.statementName id) sql])
    | .unnamed => ("", #[.parse "" sql])
  closes ++ parse ++ #[
    .bind "" name paramFormats params resultFormats,
    .describePortal "",
    .execute "" 0,
    .sync]

/-- SQLSTATEs that, raised at `Bind` for a reused name, mean the statement as
originally parsed is unusable rather than that this call's parameters are bad:

* `26000`: the statement is gone, for example after `DEALLOCATE ALL` or
  `DISCARD ALL`.
* `0A000`: a schema change altered its result type.
* class `42`: the server re-analysed the statement after a schema change and
  the analysis failed.  Parameter types stay as inferred by the original
  `Parse`, so a column type change makes the old statement fail with `42804`
  or `42883` although the same text parses again.

Parameter value errors (class `22`) and protocol errors (`08P01`) are not in
this set: a fresh `Parse` would not change them. -/
private def staleSqlState (code : String) : Bool :=
  code == "26000" || code == "0A000" || code.startsWith "42"

/-- A reused name the server refused before binding it, with a SQLSTATE in
`staleSqlState`.  The SQLSTATE is used, not the message text, which the server
localizes.  A failure that a fresh `Parse` does not cure costs one re-`Parse`
and then fails again with the server's own error. -/
private def staleReuse (use : StatementCache.Use) (events : Array Machine.Event) : Bool :=
  match use, firstServerError events with
  | .reuse _, some fields =>
    !events.contains .bindComplete && fields.sqlState?.any staleSqlState
  | _, _ => false

/-- One planned batch.  The plan is settled exactly once on every path,
including a rejected admission and an exception from the completion promise.
The flag reports a stale reuse that failed outside a transaction block, where
the failed batch changed nothing and may be run again. -/
private def cachedAttempt (conn : Connection) (sql : String)
    (params : Array (Option ByteArray)) (paramFormats resultFormats : Array UInt16) :
    Async (Except Error Rows × Bool) := do
  let plan ← conn.statements.modifyGet fun cache =>
    let (cache, plan) := cache.plan sql
    (plan, cache)
  -- A batch that never reached the server created nothing and closed nothing.
  let unsent : BaseIO Unit := conn.statements.modify fun cache =>
    let outcome : StatementCache.Outcome := match plan.use with
      | .reuse _ => .kept
      | _ => .absent
    (cache.settle plan.use outcome).requeue plan.close
  let result ← try
      runEvents conn (cachedRequests plan sql params paramFormats resultFormats)
    catch error =>
      unsent
      throw error
  match result with
  | .error error =>
    unsent
    pure (.error error, false)
  | .ok events =>
    let stale := staleReuse plan.use events
    let outcome : StatementCache.Outcome := match plan.use with
      -- Named statements are not transactional: once `ParseComplete` arrives
      -- the name exists even if the same batch then fails.
      | .prepare _ => if events.contains .parseComplete then .kept else .absent
      | _ => if stale then .stale else .kept
    conn.statements.modify (·.settle plan.use outcome)
    pure (foldExecute events, stale && events.back? == some (.ready .idle))

/-- Execute parameterized SQL through this connection's prepared-statement
cache.  The first call for a SQL text sends `Parse` under a connection-local
name together with the execution, in one round trip; later calls send only
`Bind`/`Describe`/`Execute`.  Results and errors are those of `execute`.

* The cache key is the exact SQL text.  Use it for constant SQL with
  parameters, not for text assembled per call.
* At most `statementCacheCapacity` statements (64 unless `connect` is told
  otherwise) stay prepared.  The least recently used idle statement is closed
  to make room.  When no entry may be displaced, or the same text is being
  prepared by a concurrent caller, the call uses the unnamed statement.
* Parameter types are inferred by the server, as with `prepare` without OIDs.
  After several executions the server may switch a named statement to a
  generic plan (`plan_cache_mode`).
* If the server no longer has a usable statement (`DEALLOCATE`, `DISCARD ALL`,
  a schema change that alters the result type or makes the statement fail
  analysis with the parameter types of its first `Parse`), the entry stops
  accepting new users. Its Close waits for every outstanding user. Outside
  a transaction block the call is run once more with a fresh `Parse` (unnamed
  if the stale name is still in use). Inside one the server has already aborted the transaction, so the
  server error is returned and the next use prepares again.
* Names starting with `pg_lean_s` are reserved for the cache.
* A connection pooler that shares server sessions between clients in
  transaction mode breaks named statements; use `execute` there. -/
def executeCached (conn : Connection) (sql : String)
    (params : Array (Option ByteArray) := #[])
    (paramFormats : Array UInt16 := #[])
    (resultFormats : Array UInt16 := #[]) : Async (Except Error Rows) := do
  if let .error reason := Frontend.validateBindCounts paramFormats params resultFormats then
    return .error (rejected reason)
  let (result, retry) ← cachedAttempt conn sql params paramFormats resultFormats
  if retry then
    pure (← cachedAttempt conn sql params paramFormats resultFormats).1
  else
    pure result

/-- Counters of this connection's prepared-statement cache. -/
def statementCacheStats (conn : Connection) : BaseIO StatementCache.Stats :=
  return (← conn.statements.get).stats

/-- Number of statements this connection currently keeps prepared. -/
def statementCacheSize (conn : Connection) : BaseIO Nat :=
  return (← conn.statements.get).size

/-- A server failure may detach the owner while the producer is suspended.
The completion is authoritative even if the subsequent control was rejected
before the reader got to resolve the promise outside the lock. -/
private def awaitCopyResult (completion : IO.Promise CallResult)
    (controlError : Option Error := none) : Async (Except Error String) := do
  match ← awaitCallCompletion completion with
  | .error e => pure (.error e)
  | .ok events =>
    if let some fields := firstServerError events then return .error (.server fields)
    if let some e := controlError then return .error e
    pure (.ok (commandTag events))

/-- `COPY ... FROM STDIN`.  The producer is cooperative and runs outside the
reader/coordinator; an exception submits best-effort CopyFail before the final
ReadyForQuery is awaited. -/
def copyIn (conn : Connection) (sql : String)
    (next : Async (Option ByteArray)) : Async (Except Error String) := do
  let started ← IO.Promise.new
  match ← submitBatch conn #[.simpleQuery sql] true (some started) with
  | .error e => pure (.error e)
  | .ok (.ordinary owner completion _ _) =>
    match ← await started with
    | .error e => pure (.error e)
    | .ok _ =>
      let mut producerFailure : Option String := none
      let mut done := false
      while !done do
        let chunk? ← try next catch e =>
          producerFailure := some (toString e)
          pure none
        match chunk? with
        | some chunk =>
          match ← submitCopyControl conn owner (.copyData chunk) with
          | .ok () => pure ()
          | .error e => return ← awaitCopyResult completion (some e)
        | none => done := true
      let finish := match producerFailure with
        | some reason => Machine.Request.copyFail reason
        | none => Machine.Request.copyDone
      match ← submitCopyControl conn owner finish with
      | .error e => awaitCopyResult completion (some e)
      | .ok () => awaitCopyResult completion
  | .ok (.spans ..) =>
    pure (.error (rejected "ordinary completion mode was not installed for COPY IN"))
  | .ok .cleared =>
    pure (.error (rejected "cleared call escaped COPY IN admission"))

def copyInChunks (conn : Connection) (sql : String) (chunks : Array ByteArray) :
    Async (Except Error String) := do
  let idx ← IO.mkRef 0
  conn.copyIn sql do
    let i ← idx.get
    if h : i < chunks.size then
      idx.set (i + 1)
      pure (some chunks[i])
    else
      pure none

private partial def pumpCopyOut (channel : Std.CloseableChannel ByteArray)
    (sink : ByteArray → Async Unit) : Async Unit := do
  match ← await (← channel.recv) with
  | none => pure ()
  | some data => sink data; pumpCopyOut channel sink

/-- `COPY ... TO STDOUT`.  The reader only routes chunks; the caller's sink is
run by this independent cooperative pump. -/
def copyOut (conn : Connection) (sql : String) (sink : ByteArray → Async Unit) :
    Async (Except Error String) := do
  let started ← IO.Promise.new
  let data ← Std.CloseableChannel.new
  match ← submitBatch conn #[.simpleQuery sql] true (some started) (some data) with
  | .error e => pure (.error e)
  | .ok (.ordinary _ completion _ _) =>
    match ← await started with
    | .error e => pure (.error e)
    | .ok _ =>
      pumpCopyOut data sink
      awaitCopyResult completion
  | .ok (.spans ..) =>
    pure (.error (rejected "ordinary completion mode was not installed for COPY OUT"))
  | .ok .cleared =>
    pure (.error (rejected "cleared call escaped COPY OUT admission"))

def listen (conn : Connection) (channel : String) : Async (Except Error Unit) := do
  let quoted := "\"" ++ channel.replace "\"" "\"\"" ++ "\""
  pure ((← conn.exec s!"LISTEN {quoted}").map (fun _ => ()))

def notify (conn : Connection) (channel payload : String) : Async (Except Error Unit) := do
  let r ← conn.run #[
    .parse "" "SELECT pg_notify($1, $2)",
    .bind "" "" #[] #[some channel.toUTF8, some payload.toUTF8] #[],
    .execute "" 0,
    .sync]
  pure (r.bind fun events =>
    match firstServerError events with
    | some fields => .error (.server fields)
    | none => .ok ())

/-- Dispatch PostgreSQL CancelRequest to the same peer address on a fresh
connection. Wait for TCP EOF on plaintext. On TLS, close our write direction
after the request and wait for the peer's authenticated close_notify. -/
def cancel (conn : Connection) : Async Unit := do
  match conn.cancelKey with
  | none => pure ()
  | some key =>
    let deadline ← deadlineFromNow conn.connectTimeoutMs
    let a ← connectAddress conn.peer deadline "connecting for PostgreSQL cancellation"
    try
      let cancelCfg : ConnectConfig := {
        host := conn.host
        port := conn.port
        connectTimeoutMs := conn.connectTimeoutMs
        sslMode := conn.sslMode
        sslNegotiation := conn.sslNegotiation
        sslRootCert := conn.sslRootCert
        sslCert := conn.sslCert
        sslKey := conn.sslKey }
      let tls ← if conn.tls.isSome then
          let policy := if conn.sslNegotiation == .direct then ConnectPolicy.directTls
            else .negotiateTls true
          negotiateTransport a cancelCfg policy
        else pure none
      sendTransport a tls (encodeCancelRequest key.processId key.secret)
      if let some ref := tls then
        let alert ← sealCloseNotify ref
        if alert.isEmpty then throw (IO.userError "TLS cancellation close_notify failed")
        a.send alert
      if (← recvTransport a tls "PostgreSQL cancellation").isSome then
        throw (IO.userError "unexpected response to PostgreSQL CancelRequest")
    finally
      a.shutdown

def parameter? (conn : Connection) (name : String) : Async (Option String) :=
  conn.state.atomically do pure ((← get).machine.parameter? name)

def protocolVersion (conn : Connection) : Async Machine.ProtocolVersion :=
  conn.state.atomically do pure (← get).machine.protocolVersion

def negotiatedSaslMechanism? (conn : Connection) : Async (Option String) :=
  conn.state.atomically do pure (← get).machine.negotiatedSaslMechanism?

/-- Read the lifecycle and transaction status together. A completed command
can share its final read with a connection failure. Only an open session
with protocol work in flight reports `.ok none`. -/
def transactionStatusSnapshot (conn : Connection) :
    Async (Except Error (Option Protocol.TxStatus)) :=
  conn.state.atomically do
    let st ← get
    if st.life != .open then return .error .closed
    match st.machine.phase with
    | .closed => return .error .closed
    | .startup _ => return .ok none
    | .running pipe =>
      if !st.pending.isEmpty || !st.routing.isEmpty || !st.activeEvents.isEmpty ||
          !st.activeSpanRows.isEmpty || st.exclusiveOwner.isSome ||
          pipe.current.isSome || !pipe.queued.isEmpty || pipe.aborted then
        return .ok none
      return .ok (some st.machine.txStatus)

/-- A pool may reuse only an open session with no protocol work in flight.
Closed and busy connections both yield `none`. -/
def quiescentTransactionStatus? (conn : Connection) :
    Async (Option Protocol.TxStatus) := do
  return (← conn.transactionStatusSnapshot).toOption.join

/-- Allocate a valid, connection-local, never caller-controlled savepoint
identifier.  Transaction combinators use this instead of interpolating user
input into SQL. -/
def nextSavepointName (conn : Connection) : Async String :=
  conn.state.atomically do
    let st ← get
    set { st with nextSavepoint := st.nextSavepoint + 1 }
    pure s!"pg_lean_sp_{st.nextSavepoint}"

def usesTls (conn : Connection) : Bool := conn.tls.isSome

def alpnProtocol? (conn : Connection) : Async (Option String) := do
  conn.tlsLock.atomically do
    match conn.tls with
    | none => pure none
    | some ref => pure (← ref.get).alpnSelected

/-- Chain authenticated by the TLS engine before client Finished under verify-full. -/
def verifiedPeerChain? (conn : Connection) : Async (Option TLS13.X509.Chain.VerifiedChain) := do
  conn.tlsLock.atomically do
    match conn.tls with
    | none => pure none
    | some ref => pure (← ref.get).verifiedPeerChain?

def peerCertificate? (conn : Connection) : Async (Option ByteArray) := do
  conn.tlsLock.atomically do
    match conn.tls with
    | none => pure none
    | some ref => pure (← ref.get).leafCertificate?

/-- Idempotent graceful shutdown.  The leader rejects new work, waits for all
already-attributed calls, enqueues one Terminate and (for TLS) close_notify,
drains the exact writer task, then half-closes the socket. -/
def close (conn : Connection) : Async Unit := do
  let (leader, drainNow) ← conn.state.atomically do
    let st ← get
    match st.life with
    | .open =>
      set { st with life := .closing }
      pure (true, st.pending.isEmpty)
    | .closing => pure (false, false)
    | .closed => pure (false, false)
  if !leader then
    discard <| await conn.closeDone
    return
  if drainNow then discard <| conn.drained.resolve ()
  discard <| await conn.drained
  let closing : CoordinatorResult Unit ← conn.state.atomically (m := IO) do
    let st ← get
    if st.life == .closed then pure (.rejected .closed)
    else
      let (machine, terminateBytes) :=
        match Machine.submit st.machine .terminate with
        | .error _ => (st.machine, ByteArray.empty)
        | .ok result => result
      match ← enqueueApplicationLocked conn terminateBytes with
      | .error error =>
        let calls ← abortLocked conn
        pure (.failed error calls)
      | .ok () =>
        -- Every earlier application item is already sealed and ahead of
        -- Terminate in the writer FIFO.  Advancing TLS to close_notify here
        -- therefore cannot invalidate a deferred application seal.
        if !(← enqueueCloseNotifyLocked conn) then
          let calls ← abortLocked conn
          pure (.failed .closed calls)
        else
          -- Claim shutdown while holding the coordinator. The reader can
          -- no longer start a second drain of the same writer.
          modifyGet fun current => (.ok (), { current with machine, life := .closed })
  match closing with
  | .rejected _ => return ← await conn.closeDone
  | .failed error calls => return ← finishFailure conn error calls
  | .ok () => pure ()
  discard <| conn.outbound.close.toBaseIO
  let endNs := (← IO.monoNanosNow) + 1000000000
  drainWriter conn endNs
  discard <| conn.notifications.close.toBaseIO
  let bg ← conn.background.get
  if let some reader := bg.reader then
    try awaitOwned reader endNs bg.abort "PostgreSQL reader" catch _ => pure ()
  discard <| conn.closeDone.resolve ()

end Connection

end Pg
