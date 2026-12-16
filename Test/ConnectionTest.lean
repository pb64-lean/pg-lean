module

import Std.Async.TCP
import all Pg.Connection
import Pg.Config
import Test.Support.Hex
import Test.Support.Backend

/-!
The Connection shell against an in-process fake server on a loopback socket:
startup exchange over real TCP, a simple query whose response is deliberately
split mid-message across sends, notification queuing + `waitNotification`
timeout (selector + timer race), URL parsing, and EOF mid-conversation.
-/

open Std.Async
open Pg
open Pg.Protocol
open Pg.TestSupport
open Pg.TestSupport.Be

def expect (cond : Bool) (msg : String) : IO Unit := do
  unless cond do throw (IO.userError msg)

private def runAsync (action : Async α) : IO α := action.block

partial def readAtLeast (client : TCP.Socket.Client) (n : Nat)
    (acc : ByteArray := ByteArray.empty) : IO ByteArray := do
  if acc.size ≥ n then
    return acc
  match ← (client.recv? 8192).block with
  | none => throw (IO.userError "fake server: unexpected EOF")
  | some chunk => readAtLeast client n (acc ++ chunk)

/-- Read one untagged startup message (length includes itself). The client
sends nothing after it until the server answers, so plain reads are safe
here. -/
def readStartup (client : TCP.Socket.Client) : IO ByteArray := do
  let head ← readAtLeast client 4
  let some len := getUInt32? head 0 | throw (IO.userError "fake server: short startup")
  readAtLeast client len.toNat head

/-- Post-startup server side of a connection: tagged frontend messages arrive
batched in single TCP chunks (the client writes whole pipelines at once), so
reads go through a buffering DecodeState. -/
structure ServerConn where
  client : TCP.Socket.Client
  pending : IO.Ref (Array RawMessage)
  decode : IO.Ref DecodeState

def ServerConn.mk' (client : TCP.Socket.Client) : IO ServerConn := do
  pure { client, pending := ← IO.mkRef #[], decode := ← IO.mkRef {} }

partial def readMsg (sc : ServerConn) : IO RawMessage := do
  let q ← sc.pending.get
  if q.size > 0 then
    sc.pending.set (q.extract 1 q.size)
    return q[0]!
  match ← (sc.client.recv? 8192).block with
  | none => throw (IO.userError "fake server: unexpected EOF")
  | some chunk =>
    let st ← sc.decode.get
    match st.feed chunk with
    | .error e => throw (IO.userError s!"fake server: {e}")
    | .ok fed =>
      let (msgs, rest) := fed.take
      sc.decode.set rest
      sc.pending.set msgs
      readMsg sc

def readTagged (sc : ServerConn) : IO UInt8 := do
  pure (← readMsg sc).tag

def send (client : TCP.Socket.Client) (bytes : ByteArray) : IO Unit :=
  (client.send bytes).block

/-- Read and validate the complete, untagged SSLRequest. The client must wait
for the one-byte response before sending anything else. -/
def readSslRequest (client : TCP.Socket.Client) : IO Unit := do
  let request ← readAtLeast client encodeSSLRequest.size
  expect (request == encodeSSLRequest) "SSL server: exact SSLRequest"

/-- `sslmode=prefer`: reject TLS, then complete a normal plaintext startup. -/
def serveSslPreferN (server : TCP.Socket.Server) : IO Unit := do
  let client ← server.accept.block
  readSslRequest client
  send client (ByteArray.empty.push 78)  -- 'N'
  let startup ← readStartup client
  expect (getUInt32? startup 4 == some protocolVersion)
    "SSL prefer server: plaintext startup after N"
  let sc ← ServerConn.mk' client
  send client (authOk ++ readyForQuery 'I')
  let tag ← readTagged sc
  expect (tag == 88) "SSL prefer server: expected Terminate"
  (client.shutdown).block

/-- Reply to SSLRequest and then require the client to close without sending a
StartupMessage. Used for both required-TLS rejection and malformed replies. -/
def serveSslNoStartup (server : TCP.Socket.Server) (response : UInt8) : IO Unit := do
  let client ← server.accept.block
  readSslRequest client
  send client (ByteArray.empty.push response)
  match ← (client.recv? 8192).block with
  | none => pure ()
  | some bytes =>
    throw (IO.userError s!"SSL server: client sent {bytes.size} byte(s) after rejected negotiation")

/-- Close immediately after receiving SSLRequest, without sending S or N. -/
def serveSslNegotiationEof (server : TCP.Socket.Server) : IO Unit := do
  let client ← server.accept.block
  readSslRequest client
  (client.shutdown).block

/-- A `channel_binding=require` plaintext attempt must close before sending
even a StartupMessage. -/
def servePlainNoStartup (server : TCP.Socket.Server) : IO Unit := do
  let client ← server.accept.block
  match ← (client.recv? 8192).block with
  | none => pure ()
  | some bytes =>
    throw (IO.userError
      s!"plaintext server: client sent {bytes.size} byte(s) despite channel_binding=require")

/-- Happy-path server: trust auth, one query answered with the response split
mid-message, a notification snuck in, then EOF after Terminate. -/
def serveHappy (server : TCP.Socket.Server) : IO Unit := do
  let client ← server.accept.block
  let startup ← readStartup client
  expect (getUInt32? startup 4 == some protocolVersion) "server: startup version"
  let sc ← ServerConn.mk' client
  send client (authOk ++ backendKeyData 7 (hex "00 00 00 2a") ++
    parameterStatus "server_version" "17.5" ++ readyForQuery 'I')
  let tag ← readTagged sc
  expect (tag == 81) "server: expected Query"  -- 'Q'
  let response := rowDescription #[col "?column?" 23] ++ row #["1"] ++
    notification 9 "jobs" "hello" ++ commandComplete "SELECT 1" ++ readyForQuery 'I'
  -- split mid-message to exercise reassembly over real TCP
  send client (response.extract 0 17)
  send client (response.extract 17 response.size)
  let tag ← readTagged sc
  expect (tag == 88) "server: expected Terminate"  -- 'X'
  (client.shutdown).block

/-- Extended-protocol server: prepare, execute with a row, a failing execute
(error + recovery), then a simple query to prove the connection survived. -/
def serveExtended (server : TCP.Socket.Server) : IO Unit := do
  let client ← server.accept.block
  let _ ← readStartup client
  let sc ← ServerConn.mk' client
  send client (authOk ++ readyForQuery 'I')
  -- prepare: Parse + Describe(S) + Sync
  for _ in [0:3] do
    let _ ← readTagged sc
  send client (parseComplete ++ parameterDescription #[23] ++
    rowDescription #[col "sum" 23] ++ readyForQuery 'I')
  -- execute: Bind + Describe(P) + Execute + Sync
  for _ in [0:4] do
    let _ ← readTagged sc
  send client (bindComplete ++ rowDescription #[col "sum" 23] ++ row #["8"] ++
    commandComplete "SELECT 1" ++ readyForQuery 'I')
  -- failing execute: Bind + Describe(P) + Execute + Sync → error, recovery
  for _ in [0:4] do
    let _ ← readTagged sc
  send client (errorResponse "ERROR" "22012" "division by zero" ++ readyForQuery 'I')
  -- recovery proof: simple Query
  let tag ← readTagged sc
  expect (tag == 81) "server: expected recovery Query"
  send client (rowDescription #[col "ok" 25] ++ row #["yes"] ++
    commandComplete "SELECT 1" ++ readyForQuery 'I')
  let tag ← readTagged sc
  expect (tag == 88) "server: expected Terminate"
  (client.shutdown).block

/-- A single COPY row larger than the reader's maximum socket request. -/
private def largeCopyRow : ByteArray :=
  ByteArray.mk (Array.replicate (512 * 1024) 121) ++ ascii "\t2\n"

/-- COPY server: one COPY IN (reads data frames until CopyDone), then one
COPY OUT streamed in awkward chunk boundaries. -/
partial def serveCopy (server : TCP.Socket.Server) : IO Unit := do
  let client ← server.accept.block
  let _ ← readStartup client
  let sc ← ServerConn.mk' client
  send client (authOk ++ readyForQuery 'I')
  -- COPY IN
  let tag ← readTagged sc
  expect (tag == 81) "copy server: expected Query"
  send client (copyInResponse 0 #[])
  let mut received := ByteArray.empty
  let mut rows := 0
  let mut copying := true
  while copying do
    let msg ← readMsg sc
    if msg.tag == 100 then  -- 'd'
      received := received ++ msg.payload
      rows := rows + 1
    else if msg.tag == 99 then  -- 'c' CopyDone
      copying := false
    else
      throw (IO.userError s!"copy server: unexpected tag {msg.tag}")
  expect (received == ascii "1\ta\n2\tb\n3\tc\n") "copy server: received data"
  send client (commandComplete s!"COPY {rows}" ++ readyForQuery 'I')
  -- COPY OUT
  let tag ← readTagged sc
  expect (tag == 81) "copy server: expected second Query"
  let out := copyOutResponse 0 #[] ++ copyData (ascii "x\t1\n") ++
    copyData largeCopyRow ++ copyDone ++ commandComplete "COPY 2" ++
    readyForQuery 'I'
  send client (out.extract 0 23)
  send client (out.extract 23 out.size)
  let tag ← readTagged sc
  expect (tag == 88) "copy server: expected Terminate"
  (client.shutdown).block

/-- While no request is pending, send an asynchronous notification, then
accept two request batches before either response is written.  The server
answers both in one TCP chunk, in wire order, with payloads derived from the
received SQL so caller attribution can be checked independently of task
scheduling order. -/
def serveConcurrent (server : TCP.Socket.Server) (sendIdle : IO.Promise Unit)
    (requestCount : Nat) : IO Unit := do
  let client ← server.accept.block
  let _ ← readStartup client
  let sc ← ServerConn.mk' client
  send client (authOk ++ readyForQuery 'I')
  -- The client releases this gate only after `connect` has returned and its
  -- background reader is running, so this exercises truly idle routing.
  match sendIdle.result?.get with
  | none => throw (IO.userError "concurrent server: idle-notification gate dropped")
  | some () => send client (notification 11 "idle_jobs" "ready")
  let mut requests : Array RawMessage := #[]
  for _ in [0:requestCount] do
    let request ← readMsg sc
    expect (request.tag == 81) "concurrent server: expected Query message"
    requests := requests.push request
  let queryText (msg : RawMessage) : String :=
    (String.fromUTF8? (msg.payload.extract 0 (msg.payload.size - 1))).getD ""
  let response (sql : String) : ByteArray :=
    rowDescription #[col "value" 25] ++ row #[sql] ++
      commandComplete "SELECT 1" ++ readyForQuery 'I'
  send client (requests.foldl (fun bytes request =>
    bytes ++ response (queryText request)) ByteArray.empty)
  let tag ← readTagged sc
  expect (tag == 88) "concurrent server: expected Terminate"
  (client.shutdown).block

/-- Read either one simple-query batch or one complete extended execute batch.
Returns true for the span-retaining extended call. -/
def readMixedSpanBatch (sc : ServerConn) : IO Bool := do
  let first ← readTagged sc
  if first == 81 then  -- 'Q'
    pure false
  else if first == 66 then  -- 'B' Bind
    for expected in #[68, 69, 83] do  -- Describe, Execute, Sync
      let tag ← readTagged sc
      expect (tag == expected)
        s!"mixed span server: expected tag {expected}, got {tag}"
    pure true
  else
    throw (IO.userError s!"mixed span server: unexpected first tag {first}")

/-- Prepare one statement, then receive an ordinary query and a span-retaining
execute in either admission order. Both replies are sent in one socket write,
which exercises owner-local mixed routing without giving either call a turn to
drain the reader independently. -/
def serveMixedSpans (server : TCP.Socket.Server) : IO Unit := do
  let client ← server.accept.block
  let _ ← readStartup client
  let sc ← ServerConn.mk' client
  send client (authOk ++ readyForQuery 'I')
  for expected in #[80, 68, 83] do  -- Parse, Describe(S), Sync
    let tag ← readTagged sc
    expect (tag == expected)
      s!"mixed span server prepare: expected tag {expected}, got {tag}"
  send client (parseComplete ++ parameterDescription #[] ++
    rowDescription #[col "value" 25, col "nullable" 25, col "empty" 25] ++
    readyForQuery 'I')
  let firstIsSpan ← readMixedSpanBatch sc
  let secondIsSpan ← readMixedSpanBatch sc
  expect (firstIsSpan != secondIsSpan) "mixed span server: expected one call of each kind"
  let spanResponse := bindComplete ++
    rowDescription #[col "value" 25, col "nullable" 25, col "empty" 25] ++
    dataRow #[some (ascii "span"), none, some ByteArray.empty] ++
    commandComplete "SELECT 1" ++ readyForQuery 'I'
  let ordinaryResponse := rowDescription #[col "value" 25] ++
    dataRow #[some (ascii "ordinary")] ++ commandComplete "SELECT 1" ++
    readyForQuery 'I'
  send client (if firstIsSpan then spanResponse ++ ordinaryResponse
    else ordinaryResponse ++ spanResponse)
  let tag ← readTagged sc
  expect (tag == 88) "mixed span server: expected Terminate"
  (client.shutdown).block

private inductive PendingLifecycleMode where
  | ordinary
  | spans
  deriving BEq, Inhabited

private def pendingLifecycleResponse (mode : PendingLifecycleMode) (index : Nat) :
    ByteArray :=
  let value := ascii s!"pending-lifecycle-{index}"
  match mode with
  | .ordinary =>
    rowDescription #[col "value" 25] ++ dataRow #[some value] ++
      commandComplete "SELECT 1" ++ readyForQuery 'I'
  | .spans =>
    bindComplete ++ rowDescription #[col "value" 25] ++
      dataRow #[some value] ++ commandComplete "SELECT 1" ++ readyForQuery 'I'

/-- Admit a fixed mix without replying, complete a prefix, then inject a
malformed backend frame.  A gate after the prefix lets the client prove its
completion action ran and cleared the physical queue slot before the fatal
path detaches the still-live suffix. -/
def servePendingLifecycleFatal (server : TCP.Socket.Server)
    (admitted : Std.CloseableChannel PendingLifecycleMode)
    (releaseFatal : IO.Promise Unit) (modes : Array PendingLifecycleMode)
    (successfulPrefix : Nat) : IO Unit := do
  let client ← server.accept.block
  let _ ← readStartup client
  let sc ← ServerConn.mk' client
  send client (authOk ++ readyForQuery 'I')
  if modes.any (fun mode => mode == .spans) then
    for expected in #[80, 68, 83] do  -- Parse, Describe(S), Sync
      let tag ← readTagged sc
      expect (tag == expected)
        s!"pending lifecycle prepare: expected tag {expected}, got {tag}"
    send client (parseComplete ++ parameterDescription #[] ++
      rowDescription #[col "value" 25] ++ readyForQuery 'I')
  for expectedMode in modes do
    let isSpans ← readMixedSpanBatch sc
    expect (isSpans == (expectedMode == .spans))
      "pending lifecycle admission mode/order"
    discard <| admitted.trySend expectedMode
  for index in [0:successfulPrefix] do
    let some mode := modes[index]?
      | throw (IO.userError "pending lifecycle successful prefix out of bounds")
    send client (pendingLifecycleResponse mode index)
  match releaseFatal.result?.get with
  | none => throw (IO.userError "pending lifecycle fatal gate dropped")
  | some () =>
    -- Tag 'Z' with a length smaller than PostgreSQL's four-byte length field.
    -- This reaches Machine.feedSpans' fatal decode path, rather than the
    -- separate clean-EOF/disconnected path.
    send client (hex "5a 00 00 00 03")
    (client.shutdown).block

/-- Owner-local error-recovery server: replies strictly in arrival order, so
attribution is decided by the client's FIFO alone.  A Sync is answered with an
error + ReadyForQuery (its extended batch failed at Parse, before any
per-op reply), a `SELECT boom` Query with an error + ReadyForQuery, and every
other Query with one row echoing its SQL text. -/
def serveErrorRecovery (server : TCP.Socket.Server) (messageCount : Nat) : IO Unit := do
  let client ← server.accept.block
  let _ ← readStartup client
  let sc ← ServerConn.mk' client
  send client (authOk ++ readyForQuery 'I')
  for _ in [0:messageCount] do
    let msg ← readMsg sc
    if msg.tag == 80 || msg.tag == 68 then  -- 'P' Parse, 'D' Describe
      pure ()
    else if msg.tag == 83 then  -- 'S' Sync
      send client (errorResponse "ERROR" "42601" "syntax error" ++ readyForQuery 'I')
    else if msg.tag == 81 then  -- 'Q' Query
      let sql := (String.fromUTF8? (msg.payload.extract 0 (msg.payload.size - 1))).getD ""
      if sql == "SELECT boom" then
        send client (errorResponse "ERROR" "22012" "division by zero" ++ readyForQuery 'I')
      else
        send client (rowDescription #[col "value" 25] ++ row #[sql] ++
          commandComplete "SELECT 1" ++ readyForQuery 'I')
    else
      throw (IO.userError s!"error-recovery server: unexpected tag {msg.tag}")
  let tag ← readTagged sc
  expect (tag == 88) "error-recovery server: expected Terminate"
  (client.shutdown).block

/-- EOF server: dies mid-response. -/
def serveEof (server : TCP.Socket.Server) : IO Unit := do
  let client ← server.accept.block
  let _ ← readStartup client
  let sc ← ServerConn.mk' client
  send client (authOk ++ readyForQuery 'I')
  let _ ← readTagged sc
  let partial' := rowDescription #[col "a" 23]
  send client (partial'.extract 0 6)
  (client.shutdown).block

def mkServer : IO (TCP.Socket.Server × UInt16) := do
  let server ← TCP.Socket.Server.mk
  server.bind (.v4 { addr := Std.Net.IPv4Addr.ofParts 127 0 0 1, port := 0 })
  server.listen 4
  match ← server.getSockName with
  | .v4 sa => pure (server, sa.port)
  | .v6 _ => throw (IO.userError "unexpected v6 loopback")

/-- Change both fields that a new DNS lookup would use. Cancellation must
still reach the actual peer of the original socket, on the original port. -/
private def cancelChecks (conn : Connection) (listener : TCP.Socket.Server) : IO Unit := do
  expect (conn.peer == (← conn.socket.getPeerName) && conn.peer == (← listener.getSockName))
    "connection lost its actual peer"
  for stall in [false, true] do
    let changed := { conn with host := "127.0.0.2", port := 0
                               connectTimeoutMs := if stall then 250 else 5000 }
    let task ← changed.cancel.toIO
    let some socket ← (Pg.selectUntil ((← IO.monoNanosNow) + 2000000000)
        listener.acceptSelector).block
      | throw (IO.userError "cancel did not connect to the original peer")
    let packet ← readStartup socket
    expect (packet == encodeCancelRequest 7 (hex "00 00 00 2a")) "wrong CancelRequest"
    let wait : Nat → IO (Option (Except IO.Error Unit)) := fun ms => do
      (Pg.selectUntil ((← IO.monoNanosNow) + ms * 1000000) (Pg.completionSelector task)).block
    if stall then
      let some (.error e) ← wait 3000 | throw (IO.userError "cancel ignored the deadline")
      expect ((toString e).contains "cancellation timed out") (toString e)
      socket.shutdown.block
    else
      expect (← wait 50).isNone "cancel completed before peer EOF"
      socket.shutdown.block
      let some (.ok ()) ← wait 3000 | throw (IO.userError "cancel did not finish on EOF")

/-- A valid SCRAM challenge at the iteration limit must consume only the
remaining connect budget. The client must abort before sending a proof. -/
private def scramDeadlineCheck : IO Unit := do
  let (server, port) ← mkServer
  let peer ← IO.asTask do
    let client ← server.accept.block
    discard (readStartup client)
    send client (authSasl #["SCRAM-SHA-256"])
    let first ← readMsg (← ServerConn.mk' client)
    let some nonce := String.fromUTF8? (first.payload.extract
        (first.payload.size - 24) first.payload.size)
      | throw (IO.userError "invalid SCRAM nonce")
    expect (first.tag == 112 && nonce.length == 24) "missing SCRAM initial response"
    send client (authSaslContinue s!"r={nonce}server,s=AQIDBA==,i=16777216")
    let some none ← (Pg.selectUntil ((← IO.monoNanosNow) + 5000000000)
        (client.recvSelector 1)).block
      | throw (IO.userError "deadline did not abort SCRAM before the client proof")
    client.shutdown.block
  let started ← IO.monoNanosNow
  let .error e ← (connect {
      host := "127.0.0.1", port, user := "u", password := some "pw"
      connectTimeoutMs := 500 }).block.toBaseIO
    | throw (IO.userError "accepted SCRAM challenge past its deadline")
  expect ((toString e).contains "SCRAM authentication timed out") (toString e)
  expect ((← IO.monoNanosNow) - started < 5000000000) "SCRAM deadline overrun"
  if let .error e ← IO.wait peer then throw e

private def runBounded (label : String) (op : Async α) : IO α := do
  let task ← op.toIO
  let some result ← (Pg.selectUntil ((← IO.monoNanosNow) + 5000000000)
      (Pg.completionSelector task)).block
    | throw (IO.userError s!"{label} did not finish")
  IO.ofExcept result

private def readyPeer (server : TCP.Socket.Server) : IO ServerConn := do
  let client ← server.accept.block
  discard <| readStartup client
  send client (authOk ++ readyForQuery 'I')
  ServerConn.mk' client

private def copyRecoveryChecks : IO Unit := do
  let (server, port) ← mkServer
  let peer ← IO.asTask do
    let sc ← readyPeer server
    for _ in [:3] do
      expect ((← readTagged sc) == 81) "expected Query before unexpected COPY IN"
      send sc.client (copyInResponse 0 #[])
      expect ((← readTagged sc) == 102) "expected CopyFail"
      send sc.client (errorResponse "ERROR" "57014" "COPY failed" ++ readyForQuery 'I')
    for _ in [:3] do
      expect ((← readTagged sc) == 81) "expected Query before unexpected COPY OUT"
      send sc.client (copyOutResponse 0 #[] ++ copyData (ascii "ignored") ++ copyDone ++
        commandComplete "COPY 1" ++ readyForQuery 'I')
    for _ in [:2] do
      expect ((← readTagged sc) == 81) "expected failing COPY query"
      send sc.client (errorResponse "ERROR" "42P01" "missing table" ++ readyForQuery 'I')
    expect ((← readTagged sc) == 81) "expected recovery Query"
    send sc.client (commandComplete "SELECT 1" ++ readyForQuery 'I')
    expect ((← readTagged sc) == 88) "expected Terminate after COPY recovery"
    sc.client.shutdown.block
  let conn ← runAsync (connect { host := "127.0.0.1", port, user := "u" })
  let sql := "COPY t FROM STDIN"
  let check := fun (code : String) (result : Except Pg.Error Unit) => do
    let .error (.server fields) := result
      | throw (IO.userError s!"expected COPY server error {code}, got {repr result}")
    expect (fields.sqlState? == some code) s!"lost COPY SQLSTATE {code}"
  let unexpected := IO.userError "COPY invoked the wrong producer or sink"
  check "57014" ((← runBounded "query COPY IN" (conn.query sql)).map fun _ => ())
  check "57014" ((← runBounded "exec COPY IN" (conn.exec sql)).map fun _ => ())
  check "57014" ((← runBounded "copyOut COPY IN"
    (conn.copyOut sql (fun _ => throw unexpected))).map fun _ => ())
  let producerRan ← IO.mkRef false
  let producer : Async (Option ByteArray) := do
    producerRan.set true
    pure none
  let out := "COPY t TO STDOUT"
  let rejectOut := fun (result : Except Pg.Error Unit) =>
    expect (result matches .error (.rejected (.rejectedInvalid "unexpected CopyOutResponse")))
      "accepted unexpected COPY OUT"
  rejectOut ((← runBounded "copyIn COPY OUT" (conn.copyIn out producer)).map fun _ => ())
  rejectOut ((← runBounded "query COPY OUT" (conn.query out)).map fun _ => ())
  rejectOut ((← runBounded "run COPY OUT" (conn.run #[.simpleQuery out])).map fun _ => ())
  check "42P01" ((← runBounded "missing COPY IN"
    (conn.copyIn "COPY missing FROM STDIN" producer)).map fun _ => ())
  expect (!(← producerRan.get)) "producer ran before a valid CopyInResponse"
  check "42P01" ((← runBounded "missing COPY OUT"
    (conn.copyOut "COPY missing TO STDOUT" (fun _ => throw unexpected))).map fun _ => ())
  let .ok tags ← runBounded "query after COPY" (conn.exec "SELECT 1")
    | throw (IO.userError "connection unusable after COPY recovery")
  expect (tags == #["SELECT 1"]) "COPY left a misattributed reply"
  runBounded "close after COPY" conn.close
  IO.ofExcept (← IO.wait peer)

/-- Withhold ReadyForQuery even after receiving CopyFail. A concurrent close
must still finish. COPY BOTH cannot be drained and must fail immediately. -/
private def copyCloseChecks : IO Unit := do
  for both in [false, true] do
    let (server, port) ← mkServer
    let peer ← IO.asTask do
      let sc ← readyPeer server
      expect ((← readTagged sc) == 81) "expected Query before COPY"
      if both then send sc.client (copyBothResponse 0 #[])
      else
        send sc.client (copyInResponse 0 #[])
        expect ((← readTagged sc) == 102) "close lost CopyFail"
      let some none ← (Pg.selectUntil ((← IO.monoNanosNow) + 5000000000)
          (sc.client.recvSelector 1)).block
        | throw (IO.userError "COPY session was not shut down")
    let conn ← runAsync (connect { host := "127.0.0.1", port, user := "u" })
    let query ← (conn.query "COPY t FROM STDIN").toIO
    runBounded "close during unexpected COPY" conn.close
    match both, ← runBounded "unexpected COPY" (Async.ofAsyncTask query) with
    | true, .error (.fatal (.protocol why)) => expect (why.contains "CopyBothResponse") why
    | false, .error (.transport why) => expect (why.contains "ReadyForQuery") why
    | _, _ => throw (IO.userError "wrong result for unrecoverable COPY")
    IO.ofExcept (← IO.wait peer)

/-- PostgreSQL ignores a Sync received during COPY IN. The next caller
would never get a ReadyForQuery, even if CopyFail ended the simple query. -/
private def queuedSyncCopyInCheck (suffix : ByteArray) : IO Unit := do
  let (server, port) ← mkServer
  let peer ← IO.asTask do
    let sc ← readyPeer server
    expect ((← readTagged sc) == 81) "expected Query before COPY IN"
    expect ((← readTagged sc) == 83) "expected another caller's Sync"
    send sc.client (copyInResponse 0 #[] ++ suffix)
    let some none ← (Pg.selectUntil ((← IO.monoNanosNow) + 5000000000)
        (sc.client.recvSelector 1)).block
      | throw (IO.userError "expected shutdown after pipelined COPY IN")
  let conn ← runAsync (connect { host := "127.0.0.1", port, user := "u" })
  let query ← (conn.query "COPY t FROM STDIN").toIO
  let sync ← (conn.run #[.sync]).toIO
  runBounded "close after queued Sync during COPY IN" conn.close
  expect ((← runBounded "COPY IN" (Async.ofAsyncTask query)) matches .error (.fatal (.protocol _)))
    "pipelined COPY IN did not retire the session"
  expect ((← runBounded "queued Sync" (Async.ofAsyncTask sync)) matches .error (.fatal (.protocol _)))
    "queued Sync did not receive the protocol failure"
  IO.ofExcept (← IO.wait peer)

/-- Arrange for the reader to detach the call and resolve its completion
while the producer is suspended, before either CopyData or CopyDone. -/
private def copyLateFatalChecks : IO Unit := do
  for chunk in [some (ascii "late"), none] do
    let (server, port) ← mkServer
    let producing ← IO.Promise.new
    let peer ← IO.asTask do
      let sc ← readyPeer server
      expect ((← readTagged sc) == 81) "expected COPY query"
      send sc.client (copyInResponse 0 #[])
      runAsync (await producing)
      send sc.client (errorResponse "FATAL" "57P01" "terminating COPY")
      sc.client.shutdown.block
    let conn ← runAsync (connect { host := "127.0.0.1", port, user := "u" })
    let result ← runBounded "late COPY FATAL" <| conn.copyIn "COPY t FROM STDIN" do
      producing.resolve ()
      await conn.closeDone
      pure chunk
    let .error (.fatal (.serverFatal fields)) := result
      | throw (IO.userError s!"lost COPY FATAL: {repr result}")
    expect (fields.sqlState? == some "57P01" && fields.message? == some "terminating COPY")
      "wrong COPY FATAL fields"
    runBounded "close after COPY FATAL" conn.close
    IO.ofExcept (← IO.wait peer)

/-- A notification after ReadyForQuery lets the producer resume only after
the reader has retired the COPY owner, while the session remains usable. -/
private def copyLateErrorCheck : IO Unit := do
  let (server, port) ← mkServer
  let producing ← IO.Promise.new
  let peer ← IO.asTask do
    let sc ← readyPeer server
    expect ((← readTagged sc) == 81) "expected COPY query"
    send sc.client (copyInResponse 0 #[])
    runAsync (await producing)
    send sc.client (errorResponse "ERROR" "23514" "check violation" ++
      readyForQuery 'I' ++ notification 7 "copy" "done")
    expect ((← readTagged sc) == 81) "COPY sent a late control after ReadyForQuery"
    send sc.client (commandComplete "SELECT 1" ++ readyForQuery 'I')
    expect ((← readTagged sc) == 88) "expected Terminate"
    sc.client.shutdown.block
  let conn ← runAsync (connect { host := "127.0.0.1", port, user := "u" })
  let resumed ← IO.mkRef false
  let result ← runBounded "late COPY ERROR" <| conn.copyIn "COPY t FROM STDIN" do
    producing.resolve ()
    let .ok (some n) ← conn.waitNotification 3000 | throw (IO.userError "notification missing")
    resumed.set (n.channel == "copy" && n.payload == "done")
    pure (some (ascii "late"))
  expect (← resumed.get) "producer did not resume after COPY completed"
  let .error (.server fields) := result
    | throw (IO.userError s!"lost COPY ERROR: {repr result}")
  expect (fields.sqlState? == some "23514") "wrong COPY ERROR fields"
  let .ok tags ← runBounded "query after late COPY error" (conn.exec "SELECT 1")
    | throw (IO.userError "connection unusable after late COPY error")
  expect (tags == #["SELECT 1"]) "late COPY data disturbed next query"
  runBounded "close after late COPY error" conn.close
  IO.ofExcept (← IO.wait peer)

private def framingFailureCheck : IO Unit := do
  for pipelined in [false, true] do
    let (server, port) ← mkServer
    let peer ← IO.asTask do
      let sc ← readyPeer server
      expect ((← readTagged sc) == 81) "expected Query"
      if pipelined then expect ((← readTagged sc) == 81) "expected pipelined Query"
      send sc.client (rowDescription #[col "one" 23] ++ row #["1"] ++
        commandComplete "SELECT 1" ++ readyForQuery 'I' ++ hex "44 00 00 00 03")
      sc.client.shutdown.block
    let conn ← runAsync (connect { host := "127.0.0.1", port, user := "u" })
    let first ← (conn.query "SELECT 1").toIO
    if !pipelined then runBounded "reader observed bad header" (await conn.closeDone)
    let second ← (conn.query "SELECT 2").toIO
    let .ok rows ← runBounded "completed SELECT" (Async.ofAsyncTask first)
      | throw (IO.userError "lost completed SELECT before framing failure")
    expect (rows.size == 1 && rows[0]!.tag == "SELECT 1" && rows[0]!.rows == #[#[some (ascii "1")]])
      "wrong completed result before framing failure"
    let .error (.fatal (.decode reason)) ← runBounded "failed SELECT" (Async.ofAsyncTask second)
      | throw (IO.userError "framing error did not fail the next operation")
    expect (reason.contains "invalid message length 3") reason
    expect ((← runBounded "retired connection" (conn.query "SELECT 3")) matches .error .closed)
      "framing failure was reported more than once"
    runBounded "close after framing error" conn.close
    IO.ofExcept (← IO.wait peer)

/-- Withhold ReadyForQuery until a notice handler has started closing the
connection. Only the reader can drain the query that close is waiting on. -/
private def noticeCloseChecks : IO Unit := do
  let (server, port) ← mkServer
  let closing : IO.Promise Unit ← IO.Promise.new
  let finished : Std.Channel String ← Std.Channel.new
  let peer ← IO.asTask do
    let client ← server.accept.block
    discard <| readStartup client
    let sc ← ServerConn.mk' client
    send client (authOk ++ readyForQuery 'I')
    expect ((← readTagged sc) == 81) "notice server expected Query"
    send client (noticeResponse "NOTICE" "00000" "first" ++
      noticeResponse "NOTICE" "00000" "second")
    runAsync (await closing)
    send client (commandComplete "SELECT 1" ++ readyForQuery 'I')
    expect ((← readTagged sc) == 88) "notice server expected Terminate"
    client.shutdown.block
  let target ← IO.mkRef (none : Option Connection)
  let onNotice : ErrorFields → IO Unit := fun fields => do
    if fields.message? == some "first" then
      let some conn ← target.swap none | throw (IO.userError "missing notice target")
      let close ← Async.toIO conn.close
      expect (← conn.state.atomically (do pure ((← get).life == .closing)))
        "close should wait for the pending query"
      closing.resolve ()
      runAsync (Async.ofAsyncTask close)
      discard <| finished.trySend "first"
      throw (IO.userError "notice handler failure must not suppress the next notice")
    discard <| finished.trySend (fields.message?.getD "")
  let conn ← runAsync (connect { host := "127.0.0.1", port, user := "u" } onNotice)
  target.set (some conn)
  let query ← Async.toIO (conn.exec "SELECT 1")
  for expected in ["first", "second"] do
    let actual ← runAsync do
      Selectable.one #[
        .case finished.recvSelector (fun message => pure message),
        .case (← Selector.sleep 5000) (fun _ => throw (IO.userError "notice close deadlocked"))]
    expect (actual == expected) "notice callbacks must finish in wire order"
  let .ok tags ← runAsync (Async.ofAsyncTask query) | throw (IO.userError "lost query during close")
  expect (tags == #["SELECT 1"]) "wrong query result during close"
  if let .error e := peer.get then throw e

def expectConnectFailure (cfg : ConnectConfig) (label : String) : IO Unit := do
  let failed ← try
      let conn ← runAsync (connect cfg)
      runAsync conn.close
      pure false
    catch _ =>
      pure true
  expect failed label

def expectConnectFailureContaining (cfg : ConnectConfig) (needle label : String) :
    IO Unit := do
  try
    let conn ← runAsync (connect cfg)
    runAsync conn.close
    throw (IO.userError s!"{label}: connection unexpectedly succeeded")
  catch e =>
    unless (toString e).contains needle do
      throw (IO.userError s!"{label}: expected {needle}, got {e}")

/-- Owner-local error recovery (regression for the FIFO ownership hole):
a batch mixing extended requests with a final simple query is rejected at
submission, and pipelined server errors complete only their own owner. -/
def errorRecoveryChecks : IO Unit := do
  let firstCell (result : Except Pg.Error (Array Pg.Rows)) : Option ByteArray :=
    result.toOption.bind fun results =>
      results[0]?.bind fun rows =>
        rows.rows[0]?.bind fun cells => cells[0]?.bind id
  let (errServer, errPort) ← mkServer
  let errServerTask ← IO.asTask (serveErrorRecovery errServer 9)
  let errConn ← runAsync (connect { host := "127.0.0.1", port := errPort, user := "u" })
  -- The reviewer's 3-owner trace: owner 0 mixes extended requests with a
  -- final simple query.  Skip-until-Sync recovery for such a batch would
  -- drop past the batch into owners 1 and 2, so it is rejected at submission
  -- and nothing reaches the wire; the later owners run unperturbed.
  expect ((← runAsync (errConn.run
      #[.parse "bad" "SELECT ]", .simpleQuery "SELECT 'owner0'"]))
      matches .error (.rejected _))
    "mixed extended/simpleQuery batch rejected at submit"
  match ← runAsync (errConn.query "SELECT 'owner1'") with
  | .error e => throw (IO.userError s!"owner1 after rejected batch: {toString e}")
  | .ok results =>
    expect (results[0]!.rows == #[#[some (ascii "SELECT 'owner1'")]])
      "owner1 completes after rejected batch"
  match ← runAsync (errConn.query "SELECT 'owner2'") with
  | .error e => throw (IO.userError s!"owner2 after rejected batch: {toString e}")
  | .ok results =>
    expect (results[0]!.rows == #[#[some (ascii "SELECT 'owner2'")]])
      "owner2 completes after rejected batch"
  -- Pipeline five owners before any reply arrives: an erroring extended
  -- batch, two healthy queries, an erroring simple query, and a final
  -- healthy query.  Recovery must stay inside each erroring owner's own
  -- batch, so every later owner still receives exactly its own result.
  let errReady : Std.CloseableChannel Unit ← Std.CloseableChannel.new
  let errStart ← IO.Promise.new
  let extendedTask ← Async.toIO do
    discard <| errReady.trySend ()
    await errStart
    errConn.run #[.parse "bad" "SELECT ]", .describeStatement "bad", .sync]
  let recover1Task ← Async.toIO do
    discard <| errReady.trySend ()
    await errStart
    errConn.query "SELECT 'r1'"
  let recover2Task ← Async.toIO do
    discard <| errReady.trySend ()
    await errStart
    errConn.query "SELECT 'r2'"
  let boomTask ← Async.toIO do
    discard <| errReady.trySend ()
    await errStart
    errConn.query "SELECT boom"
  let afterBoomTask ← Async.toIO do
    discard <| errReady.trySend ()
    await errStart
    errConn.query "SELECT 'r4'"
  for _ in [0:5] do
    runAsync do
      match ← await (← errReady.recv) with
      | some () => pure ()
      | none => throw (IO.userError "error-recovery barrier closed early")
  discard <| errStart.resolve ()
  match ← runAsync (Async.ofAsyncTask extendedTask) with
  | .error e => throw (IO.userError s!"erroring extended batch: {toString e}")
  | .ok events =>
    let sqlState := events.findSome? fun
      | .errorResponse fields => fields.sqlState?
      | _ => none
    expect (sqlState == some "42601") "extended-batch error attributed to its owner"
  for (task, payload) in #[(recover1Task, "SELECT 'r1'"), (recover2Task, "SELECT 'r2'")] do
    let result ← runAsync (Async.ofAsyncTask task)
    expect (firstCell result == some (ascii payload))
      s!"owner after erroring extended batch got {payload}"
  match ← runAsync (Async.ofAsyncTask boomTask) with
  | .error (.server fields) =>
    expect (fields.sqlState? == some "22012") "simple-query error attributed to its owner"
  | other =>
    throw (IO.userError
      s!"expected pipelined simple-query error, got ok/other ({other matches .ok _})")
  let afterBoom ← runAsync (Async.ofAsyncTask afterBoomTask)
  expect (firstCell afterBoom == some (ascii "SELECT 'r4'"))
    "owner after erroring simple query got its own result"
  runAsync errConn.close
  match errServerTask.get with
  | .ok () => pure ()
  | .error e => throw e

/-- Span and ordinary calls may share one reader chunk while retaining their
own delivery modes and owners. Neither row representation may leak into the
neighboring call. -/
def mixedSpanChecks : IO Unit := do
  let (mixedServer, mixedPort) ← mkServer
  let mixedServerTask ← IO.asTask (serveMixedSpans mixedServer)
  let mixedConn ← runAsync (connect {
    host := "127.0.0.1", port := mixedPort, user := "u" })
  match ← runAsync (mixedConn.prepare "span_stmt" "SELECT 'span'") with
  | .error e => throw (IO.userError s!"mixed span prepare: {toString e}")
  | .ok stmt =>
    expect (stmt.columns.map (·.name) == #["value", "nullable", "empty"])
      "mixed span prepared columns"
  let spanTask ← Async.toIO (mixedConn.executeSpansUtf8
    (Frontend.EncodedUtf8.ofString "span_stmt"))
  let ordinaryTask ← Async.toIO (mixedConn.query "SELECT 'ordinary'")
  let ordinaryResult ← runAsync (Async.ofAsyncTask ordinaryTask)
  let spanResult ← runAsync (Async.ofAsyncTask spanTask)
  match ordinaryResult with
  | .error e => throw (IO.userError s!"mixed ordinary query: {toString e}")
  | .ok results =>
    expect (results.size == 1) "mixed ordinary result count"
    expect (results[0]!.rows == #[#[some (ascii "ordinary")]])
      "mixed ordinary row attribution"
  match spanResult with
  | .error e => throw (IO.userError s!"mixed span execute: {toString e}")
  | .ok rows =>
    expect (rows.columns.map (·.name) == #["value", "nullable", "empty"])
      "mixed span result columns"
    expect (rows.rows.size == 1) "mixed span row count"
    expect (rows.rows[0]!.materialize ==
      #[some (ascii "span"), none, some ByteArray.empty])
      "mixed span row attribution and materialization"
    expect (rows.materialize.rows ==
      #[#[some (ascii "span"), none, some ByteArray.empty]])
      "mixed span result materialization"
  runAsync mixedConn.close
  match mixedServerTask.get with
  | .ok () => pure ()
  | .error e => throw e

private def pendingLifecycleCall (conn : Connection) (mode : PendingLifecycleMode)
    (index : Nat) : Async (Except Pg.Error Bool) := do
  let expected := some (ascii s!"pending-lifecycle-{index}")
  match mode with
  | .ordinary =>
    match ← conn.query s!"pending-lifecycle-{index}" with
    | .error error => pure (.error error)
    | .ok results =>
      let cell := results[0]?.bind fun rows =>
        rows.rows[0]?.bind fun row => row[0]?.bind id
      pure (.ok (cell == expected))
  | .spans =>
    match ← conn.executeSpans "pending_lifecycle" with
    | .error error => pure (.error error)
    | .ok rows =>
      let cell := rows.rows[0]?.bind fun row =>
        row.materialize[0]?.bind id
      pure (.ok (cell == expected))

private def receivePendingLifecycleMode
    (admitted : Std.CloseableChannel PendingLifecycleMode) : IO PendingLifecycleMode :=
  runAsync do
    match ← await (← admitted.recv) with
    | some mode => pure mode
    | none => throw (IO.userError "pending lifecycle admission channel closed")

private def pendingLifecycleFatalCase (modes : Array PendingLifecycleMode)
    (successfulPrefix : Nat) (label : String) : IO Unit := do
  let (server, port) ← mkServer
  let admitted ← Std.CloseableChannel.new
  let releaseFatal ← IO.Promise.new
  let serverTask ← IO.asTask
    (servePendingLifecycleFatal server admitted releaseFatal modes successfulPrefix)
  let conn ← runAsync (connect {
    host := "127.0.0.1", port, user := "pending-lifecycle" })
  if modes.any (fun mode => mode == .spans) then
    match ← runAsync (conn.prepare "pending_lifecycle" "SELECT 'value'") with
    | .error error =>
      throw (IO.userError s!"{label}: prepare failed: {toString error}")
    | .ok _ => pure ()
  let mut tasks : Array (AsyncTask (Except Pg.Error Bool)) := #[]
  for index in [0:modes.size] do
    let mode := modes[index]!
    tasks := tasks.push (← Async.toIO (pendingLifecycleCall conn mode index))
    expect ((← receivePendingLifecycleMode admitted) == mode)
      s!"{label}: admitted call {index} out of order"
  for index in [0:successfulPrefix] do
    match ← runAsync (Async.ofAsyncTask tasks[index]!) with
    | .ok true => pure ()
    | .ok false => throw (IO.userError s!"{label}: prefix payload {index}")
    | .error error =>
      throw (IO.userError s!"{label}: prefix call {index}: {toString error}")
  if successfulPrefix > 0 && successfulPrefix < modes.size then
    try
      let snapshot ← conn.state.atomically get
      expect (snapshot.pending.head == successfulPrefix &&
          snapshot.pending.size == modes.size - successfulPrefix)
        s!"{label}: completed prefix was not advanced before fatal detach"
      for index in [0:successfulPrefix] do
        let some tombstone := snapshot.pending.data[index]?
          | throw (IO.userError s!"{label}: consumed slot {index} disappeared")
        expect (tombstone matches .cleared)
          s!"{label}: consumed slot {index} retained caller-only resources"
      let detached := ConnectionQueueBenchmark.detachPending snapshot
      expect (detached.calls.size == modes.size - successfulPrefix)
        s!"{label}: fatal detachment did not select the live suffix"
      let ownerBase := if modes.any (fun mode => mode == .spans) then 1 else 0
      for offset in [0:detached.calls.size] do
        let some call := detached.calls[offset]?
          | throw (IO.userError s!"{label}: detached suffix omitted call {offset}")
        let modeMatches := match call, modes[successfulPrefix + offset]! with
          | .ordinary .., .ordinary => true
          | .spans .., .spans => true
          | _, _ => false
        expect (call.owner? == some (ownerBase + successfulPrefix + offset) &&
            modeMatches)
          s!"{label}: detached suffix call {offset} changed owner or mode"
    catch error =>
      discard <| releaseFatal.resolve ()
      throw error
  discard <| releaseFatal.resolve ()
  for index in [successfulPrefix:modes.size] do
    match ← runAsync (Async.ofAsyncTask tasks[index]!) with
    | .error (.fatal (.decode message)) =>
      expect (message.contains "invalid message length")
        s!"{label}: fatal decode diagnostic for call {index}"
    | .error error =>
      throw (IO.userError s!"{label}: call {index} got {toString error}")
    | .ok _ => throw (IO.userError s!"{label}: call {index} unexpectedly succeeded")
  runAsync conn.close
  match serverTask.get with
  | .ok () => pure ()
  | .error error => throw error

/-- Freeze the tagged pending-call fatal lifecycle: a lone span call and a
mixed four-call suffix must all receive the same fatal error, while a
successfully resolved prefix is cleared exactly and excluded from later fatal
detachment. -/
def pendingLifecycleFailureChecks : IO Unit := do
  pendingLifecycleFatalCase #[.spans] 0 "pending lifecycle depth 1 span"
  pendingLifecycleFatalCase #[.spans, .ordinary, .spans, .ordinary] 1
    "pending lifecycle depth 4 span first"
  -- Complete two callers in the reverse order so clearing a multi-slot prefix
  -- is covered in addition to the one-slot span-first case.
  pendingLifecycleFatalCase #[.ordinary, .spans, .ordinary, .spans] 2
    "pending lifecycle depth 4 ordinary first"

private def materializedSpanRows (rows : Array DataRowSpans) :
    Array (Array (Option ByteArray)) :=
  rows.map (fun row => row.materialize)

private structure MaterializedSpanResult where
  columns : Array ColumnDesc
  rows : Array (Array (Option ByteArray))
  tag : String
  deriving BEq

private inductive MaterializedSpanOutcome where
  | ok (value : MaterializedSpanResult)
  | serverError (fields : ErrorFields)
  | otherError (message : String)
  deriving BEq

private def materializedSpanOutcome : SpanCallResult → MaterializedSpanOutcome
  | .ok value => .ok {
      columns := value.columns
      rows := materializedSpanRows value.rows
      tag := value.tag }
  | .error (.server fields) => .serverError fields
  | .error error => .otherError (toString error)

private def completionEvents
    (results : Array (Except Pg.Error (Array Machine.Event))) (label : String) :
    IO (Array (Array Machine.Event)) := do
  let mut events := #[]
  for result in results do
    match result with
    | .ok value => events := events.push value
    | .error error =>
      throw (IO.userError s!"{label}: unexpected completion error {repr error}")
  pure events

private def spanCompletionValues (results : Array SpanCallResult) (label : String) :
    IO (Array MaterializedSpanResult) := do
  let mut values := #[]
  for result in results do
    match result with
    | .ok value =>
      values := values.push {
        columns := value.columns
        rows := materializedSpanRows value.rows
        tag := value.tag }
    | .error error =>
      throw (IO.userError s!"{label}: unexpected span completion error {repr error}")
  pure values

private def pendingOwners (st : @& ConnState) : List Machine.OwnerId :=
  st.pending.toList.filterMap PendingCall.owner?

private def expectSpanRouteSamplesEqual
    (reference candidate : ConnectionQueueBenchmark.RouteSample)
    (label : String) : IO Unit := do
  expect (reference.next.routing.toList == candidate.next.routing.toList)
    s!"{label}: routing differs"
  expect (pendingOwners reference.next == pendingOwners candidate.next)
    s!"{label}: pending callers differ"
  expect (reference.next.activeEvents == candidate.next.activeEvents)
    s!"{label}: active ordinary events differ"
  expect (materializedSpanRows reference.next.activeSpanRows ==
      materializedSpanRows candidate.next.activeSpanRows)
    s!"{label}: active retained rows differ"
  expect ((← completionEvents reference.actions.completions s!"{label}/reference") ==
      (← completionEvents candidate.actions.completions s!"{label}/candidate"))
    s!"{label}: ordinary completions differ"
  expect (reference.actions.spanCompletions.map materializedSpanOutcome ==
      candidate.actions.spanCompletions.map materializedSpanOutcome)
    s!"{label}: span completions differ"
  expect (reference.actions.copyStarts == candidate.actions.copyStarts &&
      reference.actions.copyData == candidate.actions.copyData &&
      reference.actions.closeCopyData == candidate.actions.closeCopyData &&
      reference.actions.notices == candidate.actions.notices &&
      reference.actions.notifications == candidate.actions.notifications &&
      reference.actions.resolveDrained == candidate.actions.resolveDrained)
    s!"{label}: side actions differ"

private def makePendingCall (owner : Machine.OwnerId) (retainSpans : Bool) :
    IO PendingCall := do
  if retainSpans then
    pure (.spans owner (← IO.Promise.new))
  else
    pure (.ordinary owner (← IO.Promise.new) none none)

private def spanRouteRows (labelPrefix : String) (count : Nat) : Array Machine.SpanEvent :=
  Id.run do
    let mut events := #[]
    for index in [0:count] do
      events := events.push (.dataRow <| DataRowSpans.ofCells #[
        some (ascii s!"{labelPrefix}-{index}"),
        if index % 3 == 0 then none else some (ascii s!"value-{index}")])
    return events

private def spanRouteEventHeavyRows (labelPrefix : String) (count : Nat) :
    Array Machine.SpanEvent := Id.run do
  let mut events := Array.emptyWithCapacity (count * 2)
  let mut index := 0
  for row in spanRouteRows labelPrefix count do
    events := events.push (.event (.parameterStatus
      "span_route_model" s!"before-row-{index}"))
    events := events.push row
    index := index + 1
  return events

private def taggedOps (owner : Machine.OwnerId) (retainSpans : Bool) :
    List Machine.TaggedOp :=
  if retainSpans then
    [{ owner, kind := .parse }, { owner, kind := .bind },
      { owner, kind := .execute }, { owner, kind := .sync }]
  else
    [{ owner, kind := .simpleQuery }]

private def ownerSpanEvents (owner : Machine.OwnerId) (retainSpans : Bool)
    (rowCount : Nat) : Array Machine.SpanEvent := Id.run do
  let mut events := #[]
  if retainSpans then
    events := events.push (.event .parseComplete)
    events := events.push (.event .bindComplete)
  events := events.push (.event (.rowDescription #[col "value" 25, col "extra" 25]))
  for row in spanRouteRows s!"owner-{owner}" rowCount do
    events := events.push row
  events := events.push (.event (.commandComplete s!"SELECT {rowCount}"))
  events := events.push (.event (.ready .idle))
  return events

/-- Differential checks between the logical pre-optimization router and the
production native-index scalar row-disposition implementation. -/
private def spanRouteModelChecks : IO Unit := do
  let machine := (Machine.start { user := "span-route-model-test" }).1
  let routedMachine := { machine with txStatus := .idle }
  for spanFirst in #[true, false] do
    let firstOwner := 0
    let secondOwner := 1
    let firstRetains := spanFirst
    let secondRetains := !spanFirst
    let firstCall ← makePendingCall firstOwner firstRetains
    let secondCall ← makePendingCall secondOwner secondRetains
    let routing := ({} : CursorQueue Machine.TaggedOp)
      |>.pushList (taggedOps firstOwner firstRetains)
      |>.pushList (taggedOps secondOwner secondRetains)
    let pending := ({} : CursorQueue PendingCall).push firstCall |>.push secondCall
    let events := (ownerSpanEvents firstOwner firstRetains 4).append
      (ownerSpanEvents secondOwner secondRetains 3)
    let state : ConnState := {
      machine, routing, pending, nextOwner := 2 }
    let reference := ConnectionQueueBenchmark.routeSpansReference
      (ConnectionQueueBenchmark.ownRouteState state) routedMachine events
    let candidate := ConnectionQueueBenchmark.routeSpansCandidate
      (ConnectionQueueBenchmark.ownRouteState state) routedMachine events
    let label := if spanFirst then "span-then-ordinary" else "ordinary-then-span"
    expectSpanRouteSamplesEqual reference candidate label
    expect (reference.next.routing.isEmpty && reference.next.pending.isEmpty &&
        reference.next.activeEvents.isEmpty && reference.next.activeSpanRows.isEmpty)
      s!"{label}: reference did not drain to an empty active state"
    expect (reference.actions.completions.size == 1 &&
        reference.actions.spanCompletions.size == 1)
      s!"{label}: completion modes were not kept owner-local"
    let spanValues ← spanCompletionValues reference.actions.spanCompletions label
    let expectedSpanRows := if spanFirst then 4 else 3
    expect (spanValues[0]?.map (fun value => value.rows.size) == some expectedSpanRows)
      s!"{label}: retained completion row count changed"
    let ordinaryValues ← completionEvents reference.actions.completions label
    let expectedOrdinaryRows := if spanFirst then 3 else 4
    let ordinaryRows := ordinaryValues[0]?.map (fun ownerEvents =>
      ownerEvents.foldl (fun count event =>
        if event matches .dataRow _ then count + 1 else count) 0)
    expect (ordinaryRows == some expectedOrdinaryRows)
      s!"{label}: ordinary completion row count changed"

  -- Result metadata and retained rows may arrive in separate reader chunks.
  -- Completion must fold the whole accumulated response exactly once at the
  -- owner's ReadyForQuery boundary, keeping the last successful metadata.
  let splitCall ← makePendingCall 0 true
  let splitState : ConnState := {
    machine
    routing := ({} : CursorQueue Machine.TaggedOp).pushList (taggedOps 0 true)
    pending := ({} : CursorQueue PendingCall).push splitCall }
  let splitFirstEvents : Array Machine.SpanEvent := #[
    .event .parseComplete,
    .event .bindComplete,
    .event (.rowDescription #[col "old" 23]),
    .dataRow (DataRowSpans.ofCells #[some (ascii "first")])]
  let splitSecondEvents : Array Machine.SpanEvent := #[
    .event (.rowDescription #[col "new" 25]),
    .dataRow (DataRowSpans.ofCells #[some (ascii "second")]),
    .event (.commandComplete "SELECT 2"),
    .event (.ready .idle)]
  let splitEvents := splitFirstEvents.append splitSecondEvents
  let splitReference := ConnectionQueueBenchmark.routeSpansReference
    (ConnectionQueueBenchmark.ownRouteState splitState) routedMachine splitEvents
  let splitCoalesced := ConnectionQueueBenchmark.routeSpansCandidate
    (ConnectionQueueBenchmark.ownRouteState splitState) routedMachine splitEvents
  expectSpanRouteSamplesEqual splitReference splitCoalesced "coalesced span result"
  let splitFirst := ConnectionQueueBenchmark.routeSpansCandidate
    (ConnectionQueueBenchmark.ownRouteState splitState) routedMachine splitFirstEvents
  expect (splitFirst.actions.spanCompletions.isEmpty &&
      splitFirst.next.pending.size == 1 && splitFirst.next.activeEvents.size == 3 &&
      splitFirst.next.activeSpanRows.size == 1)
    "split span route completed or discarded accumulators before ReadyForQuery"
  let splitSecond := ConnectionQueueBenchmark.routeSpansCandidate
    splitFirst.next routedMachine splitSecondEvents
  expect (splitSecond.actions.spanCompletions.map materializedSpanOutcome ==
      splitCoalesced.actions.spanCompletions.map materializedSpanOutcome)
    "split and coalesced span routing produced different results"
  let splitValues ← spanCompletionValues splitSecond.actions.spanCompletions
    "split span route"
  expect (splitValues == #[{
      columns := #[col "new" 25]
      rows := #[#[some (ascii "first")], #[some (ascii "second")]]
      tag := "SELECT 2" }] &&
      splitSecond.next.pending.isEmpty && splitSecond.next.routing.isEmpty &&
      splitSecond.next.activeEvents.isEmpty && splitSecond.next.activeSpanRows.isEmpty)
    "split span route changed the folded result or canonical retirement"

  -- Error recovery also crosses chunks: the first ErrorResponse must dominate
  -- any later metadata or error until the owner's Sync is retired by Ready.
  let firstError : ErrorFields := {
    fields := #[(UInt8.ofNat 67, "22000"), (UInt8.ofNat 77, "first")] }
  let laterError : ErrorFields := {
    fields := #[(UInt8.ofNat 67, "XX000"), (UInt8.ofNat 77, "later")] }
  let errorCall ← makePendingCall 0 true
  let errorState : ConnState := {
    machine
    routing := ({} : CursorQueue Machine.TaggedOp).pushList (taggedOps 0 true)
    pending := ({} : CursorQueue PendingCall).push errorCall }
  let errorFirstEvents : Array Machine.SpanEvent := #[
    .event .parseComplete,
    .event .bindComplete,
    .event (.rowDescription #[col "before-error" 23]),
    .dataRow (DataRowSpans.ofCells #[some (ascii "discarded")]),
    .event (.errorResponse firstError)]
  let errorSecondEvents : Array Machine.SpanEvent := #[
    .event (.rowDescription #[col "after-error" 25]),
    .event (.commandComplete "UPDATE 9"),
    .event (.errorResponse laterError),
    .event (.ready .idle)]
  let errorEvents := errorFirstEvents.append errorSecondEvents
  let errorReference := ConnectionQueueBenchmark.routeSpansReference
    (ConnectionQueueBenchmark.ownRouteState errorState) routedMachine errorEvents
  let errorCoalesced := ConnectionQueueBenchmark.routeSpansCandidate
    (ConnectionQueueBenchmark.ownRouteState errorState) routedMachine errorEvents
  expectSpanRouteSamplesEqual errorReference errorCoalesced "coalesced span error"
  let errorFirst := ConnectionQueueBenchmark.routeSpansCandidate
    (ConnectionQueueBenchmark.ownRouteState errorState) routedMachine errorFirstEvents
  expect (errorFirst.actions.spanCompletions.isEmpty &&
      errorFirst.next.pending.size == 1 && errorFirst.next.routing.size == 1)
    "split span error retired its owner before ReadyForQuery"
  let errorSecond := ConnectionQueueBenchmark.routeSpansCandidate
    errorFirst.next routedMachine errorSecondEvents
  expect (errorSecond.actions.spanCompletions.map materializedSpanOutcome ==
      errorCoalesced.actions.spanCompletions.map materializedSpanOutcome)
    "split and coalesced span error routing produced different results"
  let errorResult? : Option SpanCallResult := errorSecond.actions.spanCompletions[0]?
  match errorResult? with
  | some (.error (.server fields)) =>
    expect (fields == firstError) "split span route did not retain the first server error"
  | some result =>
    throw (IO.userError s!"split span route expected server error, got {repr result}")
  | none => throw (IO.userError "split span route did not complete at ReadyForQuery")
  expect (errorSecond.next.pending.isEmpty && errorSecond.next.routing.isEmpty &&
      errorSecond.next.activeEvents.isEmpty && errorSecond.next.activeSpanRows.isEmpty)
    "split span error did not retire to the canonical empty state"

  -- No caller still drops retained-row events. Keeping the original state live
  -- also exercises the shared/COW path for both implementations.
  let emptyState : ConnState := { machine }
  let noCallerRows := spanRouteRows "no-caller" 3
  let reference := ConnectionQueueBenchmark.routeSpansReference
    emptyState routedMachine noCallerRows
  let candidate := ConnectionQueueBenchmark.routeSpansCandidate
    emptyState routedMachine noCallerRows
  expectSpanRouteSamplesEqual reference candidate "no-caller-shared"
  expect (reference.next.activeEvents.isEmpty && reference.next.activeSpanRows.isEmpty &&
      emptyState.activeEvents.isEmpty && emptyState.activeSpanRows.isEmpty)
    "no-caller span routing changed or mutated the shared input"

  -- Event-only batches must preserve the pending caller and active
  -- accumulators.  The production loop leaves its disposition unresolved, so
  -- these events do not add a pending-queue lookup solely for the cache.
  let rowlessCall ← makePendingCall 0 true
  let rowlessState : ConnState := {
    machine
    routing := ({} : CursorQueue Machine.TaggedOp).push {
      owner := 0, kind := .simpleQuery }
    pending := ({} : CursorQueue PendingCall).push rowlessCall }
  let rowlessEvents : Array Machine.SpanEvent := #[
    .event (.parameterStatus "span_route_model" "rowless"),
    .event (.notice { fields := #[(UInt8.ofNat 77, "rowless notice")] }),
    .event (.notification 7 "span_route_model" "rowless")]
  let rowlessReference := ConnectionQueueBenchmark.routeSpansReference
    rowlessState routedMachine rowlessEvents
  let rowlessCandidate := ConnectionQueueBenchmark.routeSpansCandidate
    rowlessState routedMachine rowlessEvents
  expectSpanRouteSamplesEqual rowlessReference rowlessCandidate "rowless-events"
  expect (rowlessReference.next.pending.size == 1 &&
      rowlessReference.next.routing.size == 1 &&
      rowlessReference.next.activeEvents.isEmpty &&
      rowlessReference.next.activeSpanRows.isEmpty &&
      rowlessReference.actions.notices == 1 &&
      rowlessReference.actions.notifications == 1)
    "rowless events changed caller routing or action counts"

  -- A retained external snapshot must take the ordinary COW path without
  -- mutating its active accumulator. Exercise both destinations because the
  -- production consuming helper has a separate structure-update arm for each.
  -- The event-heavy form invalidates and lazily resolves the cache before every
  -- row.
  for retainSpans in #[true, false] do
    for eventHeavy in #[false, true] do
      let call ← makePendingCall 0 retainSpans
      let sharedState : ConnState := {
        machine
        routing := ({} : CursorQueue Machine.TaggedOp).push {
          owner := 0, kind := .simpleQuery }
        pending := ({} : CursorQueue PendingCall).push call
        activeEvents := if retainSpans then #[] else #[.commandComplete "seed"]
        activeSpanRows := if retainSpans then
          #[DataRowSpans.ofCells #[some (ascii "seed")]] else #[] }
      let rows := if eventHeavy then
        spanRouteEventHeavyRows "shared" 2 else spanRouteRows "shared" 2
      let reference := ConnectionQueueBenchmark.routeSpansReference
        sharedState routedMachine rows
      let candidate := ConnectionQueueBenchmark.routeSpansCandidate
        sharedState routedMachine rows
      let mode := if retainSpans then "retained" else "ordinary"
      let shape := if eventHeavy then "event-heavy" else "consecutive"
      let label := s!"shared-{mode}-{shape}"
      expectSpanRouteSamplesEqual reference candidate label
      expect (sharedState.activeEvents.size == (if retainSpans then 0 else 1) &&
          sharedState.activeSpanRows.size == (if retainSpans then 1 else 0))
        s!"{label}: routing mutated the retained input snapshot"
      expect (reference.next.activeEvents.size == (if retainSpans then 0 else 3) &&
          reference.next.activeSpanRows.size == (if retainSpans then 3 else 0))
        s!"{label}: routed rows did not extend the copied accumulator"

/-- Exact connection-shell queue regressions: ordered coalesced completion,
cursor-prefix exclusion on fatal detachment, and the closing final-drain edge. -/
def connectionQueueChecks : IO Unit := do
  let requestKindsFixture : Array Machine.Request := #[
    .simpleQuery "SELECT 1",
    .parse "statement" "SELECT $1" #[23],
    .bind "portal" "statement" #[0] #[none] #[0],
    .describeStatement "statement",
    .describePortal "portal",
    .execute "portal" 0,
    .closeStatement "statement",
    .closePortal "portal",
    .flush,
    .sync,
    .copyData "copy".toUTF8,
    .copyDone,
    .copyFail "failed",
    .terminate]
  let referenceTags := ConnectionQueueBenchmark.routeRequestsReference
    37 requestKindsFixture
  let candidateTags := ConnectionQueueBenchmark.routeRequestsCandidate
    37 requestKindsFixture
  expect (candidateTags == referenceTags &&
      candidateTags.all (fun tagged => tagged.owner == 37) &&
      Machine.eraseOwners candidateTags == [
        .simpleQuery, .parse, .bind, .describeStatement, .describePortal,
        .execute, .close, .close, .sync])
    "direct request routing changed operation tags or owner order"

  let depth := 6
  let machine := (Machine.start { user := "connection-queue-test" }).1
  let routedMachine := { machine with txStatus := .idle }
  let ownerTag (owner : Machine.OwnerId) : String := s!"queue-owner-{owner}"
  let ownerEvents (owner : Machine.OwnerId) : Array Machine.Event :=
    #[.commandComplete (ownerTag owner), .ready .idle]
  let mut routing : CursorQueue Machine.TaggedOp := {}
  let mut pending : CursorQueue PendingCall := {}
  let mut allEvents : Array Machine.Event := #[]
  for owner in [0:depth] do
    routing := routing.push { owner, kind := .simpleQuery }
    pending := pending.push (.ordinary owner (← IO.Promise.new) none none)
    for event in ownerEvents owner do
      allEvents := allEvents.push event
  let state : ConnState := {
    machine, routing, pending, nextOwner := depth }
  let coalesced ← ConnectionQueueBenchmark.measureRoute
    (ConnectionQueueBenchmark.ownRouteState state) routedMachine allEvents
  expect (coalesced.actions.completions.size == depth)
    "connection queue coalesced completion count"
  for owner in [0:depth] do
    let some completion := coalesced.actions.completions[owner]?
      | throw (IO.userError s!"connection queue missing owner {owner}")
    let tag? := completion.toOption.bind fun events =>
      events.findSome? fun
        | .commandComplete tag => some tag
        | _ => none
    expect (tag? == some (ownerTag owner))
      s!"connection queue completion order for owner {owner}"
  expect (coalesced.next.routing.isEmpty && coalesced.next.pending.isEmpty &&
      coalesced.next.activeEvents.isEmpty && coalesced.next.routing.data.isEmpty &&
      coalesced.next.routing.head == 0 && coalesced.next.pending.data.isEmpty &&
      coalesced.next.pending.head == 0)
    "connection queue coalesced canonical empty"

  -- Keep the original state live deliberately: clearing must remain
  -- semantically correct even when Array.set has to take its COW path.
  let sharedFirst ← ConnectionQueueBenchmark.measureRoute state routedMachine
    (ownerEvents 0)
  expect (sharedFirst.next.pending.head == 1 &&
      (sharedFirst.next.pending.data[0]? matches some PendingCall.cleared) &&
      state.pending.data[0]?.bind PendingCall.owner? == some 0)
    "connection queue shared-state clearing semantics"

  let splitFirst ← ConnectionQueueBenchmark.measureRoute
    (ConnectionQueueBenchmark.ownRouteState state) routedMachine
    #[.commandComplete (ownerTag 0)]
  expect (splitFirst.actions.completions.isEmpty &&
      splitFirst.next.activeEvents.size == 1)
    "connection queue retained events across reader chunks"
  let splitDone ← ConnectionQueueBenchmark.measureRoute splitFirst.next routedMachine
    #[.ready .idle]
  let splitEvents? := splitDone.actions.completions[0]?.bind Except.toOption
  expect (splitEvents?.map (fun events => events.size) == some 2 &&
      splitEvents?.bind (fun events => events.findSome? fun
        | .commandComplete tag => some tag
        | _ => none) == some (ownerTag 0) &&
      splitDone.next.activeEvents.isEmpty && splitDone.next.pending.size == depth - 1)
    "connection queue completed the split reader chunk exactly once"

  let mut partiallyDrained := ConnectionQueueBenchmark.ownRouteState state
  for owner in [0:2] do
    let sample ← ConnectionQueueBenchmark.measureRoute partiallyDrained routedMachine
      (ownerEvents owner)
    partiallyDrained := sample.next
  expect (partiallyDrained.pending.head == 2 && partiallyDrained.pending.size == 4)
    "connection queue established consumed prefix"
  for index in [0:2] do
    expect (partiallyDrained.pending.data[index]? matches some PendingCall.cleared)
      s!"connection queue cleared consumed caller {index}"
  let active ← ConnectionQueueBenchmark.measureRoute partiallyDrained routedMachine
    #[.commandComplete (ownerTag 2)]
  expect (active.actions.completions.isEmpty && active.next.activeEvents.size == 1)
    "connection queue retained partial active events"
  let detached := ConnectionQueueBenchmark.detachPending active.next
  expect (detached.calls.size == 4) "connection queue detached live suffix size"
  for offset in [0:4] do
    let some call := detached.calls[offset]?
      | throw (IO.userError s!"connection queue missing detached caller {offset}")
    expect (call.owner? == some (offset + 2))
      s!"connection queue detached live caller {offset}"
  expect (detached.next.life == .closed && detached.next.routing.isEmpty &&
      detached.next.pending.isEmpty && detached.next.activeEvents.isEmpty &&
      detached.next.exclusiveOwner.isNone && detached.next.routing.data.isEmpty &&
      detached.next.pending.data.isEmpty)
    "connection queue failure canonical reset"

  let closing := ConnectionQueueBenchmark.ownRouteState
    { state with life := Life.closing }
  let drained ← ConnectionQueueBenchmark.measureRoute closing routedMachine allEvents
  expect (drained.actions.resolveDrained && drained.next.pending.isEmpty &&
      drained.next.routing.isEmpty && drained.next.activeEvents.isEmpty)
    "connection queue closing final drain"

private def tlsConfigChecks : IO Unit := do
  let uri := ConnectConfig.renderUri { user := "u", host := "127.0.0.1", database := some "db" }
  let system ← IO.ofExcept (ConnectConfig.parseUri (uri ++ "?sslrootcert=system"))
  expect (system.sslRootCert == some "system" && system.sslMode == .disable &&
    system.parameters.isEmpty) "sslrootcert=system must preserve the default sslmode"
  let cert := "/client files/π&=%.crt"
  let key := "/client files/#key?.pem"
  for (name, expected) in [("postgres", SslNegotiation.postgres), ("direct", .direct)] do
    let query := ConnectConfig.renderQuery [
      ("sslmode", "verify-full"), ("sslnegotiation", name), ("sslrootcert", "system"),
      ("sslcert", cert), ("sslkey", key), ("application_name", "client & test")]
    let cfg ← IO.ofExcept (ConnectConfig.parseUri (uri ++ "?" ++ query))
    expect (cfg.sslNegotiation == expected && cfg.sslMode == .verifyFull &&
      cfg.sslRootCert == some "system" && cfg.sslCert == some (System.FilePath.mk cert) &&
      cfg.sslKey == some (System.FilePath.mk key)) "TLS query options did not roundtrip"
    expect (cfg.parameters == #[("application_name", "client & test")])
      "TLS options leaked into startup parameters"
  -- A client-only option must fail URI parsing even alongside valid mTLS
  -- settings. Its value must never reach the server or a diagnostic.
  let mtls := uri ++ "?sslmode=verify-full&sslcert=client.crt&sslkey=client.key&"
  let rejectOption := fun (name value expected : String) => do
    let .error message := ConnectConfig.parseUri (mtls ++ name ++ "=" ++ value)
      | throw (IO.userError s!"accepted unsupported client option {name}")
    expect (message == expected) s!"unexpected rejection for {name}"
  rejectOption "sslcertmode" "disable"
    "sslcertmode is not supported (client certificates require sslmode=verify-full)"
  for name in ["sslpassword", "ssl%70assword"] do
    let .error message := ConnectConfig.parseUri (mtls ++ name ++ "=TOPSECRET")
      | throw (IO.userError "accepted sslpassword")
    expect (!message.contains "TOPSECRET") "sslpassword leaked into diagnostic"
    expect (message == "sslpassword is not supported") "unexpected sslpassword rejection"
  for name in ["sslcrl", "sslcrldir"] do
    rejectOption name "/tmp/crl"
      s!"{name} is not supported (CRL revocation checking is not implemented)"
  let unsupported := [
      "service", "servicefile", "hostaddr", "target_session_attrs", "load_balance_hosts",
      "fallback_application_name", "keepalives", "keepalives_idle", "keepalives_interval",
      "keepalives_count",
      "sslsni", "sslcompression", "sslminprotocolversion", "sslmaxprotocolversion",
      "ssl_min_protocol_version", "ssl_max_protocol_version", "min_protocol_version",
      "max_protocol_version", "passfile", "krbsrvname", "gsslib", "gssencmode",
      "gssdelegation", "requirepeer", "require_auth", "ssl", "requiressl", "sslkeylogfile",
      "oauth_issuer", "oauth_client_id", "oauth_client_secret", "oauth_scope", "oauth_ca_file",
      "scram_client_key", "scram_server_key"]
  for name in unsupported ++ ["tcp_user_timeout"] do
    expect (ConnectConfig.knownQueryKey name) s!"unrecognized client option {name}"
    rejectOption name "SENTINEL" s!"{name} is not supported"
  rejectOption "%20TCP_USER_TIMEOUT%20" "15000" "tcp_user_timeout is not supported"
  rejectOption "%20HOST%61DDR%20" "SENTINEL" "hostaddr is not supported"
  rejectOption "oauth%5fclient_secret" "SENTINEL" "oauth_client_secret is not supported"
  rejectOption "SCRAM_CLIENT_KEY" "SENTINEL" "scram_client_key is not supported"
  for invalid in ["postgres://alice:SENTINEL/db", "postgres://alice@h:SENTINEL/db",
      "postgres://alice:SENTINEL:5432/db?user=alice",
      "postgres://alice:SENTINEL?malformed@h/db", "postgres://alice@h/db?SENTINEL",
      "postgres://alice@h/db?password%00SENTINEL=value"] ++
      ["port", "sslnegotiation", "sslmode", "channel_binding", "connect_timeout",
       "protocol"].map (fun key => uri ++ "?" ++ key ++ "=SENTINEL") do
    let .error message := ConnectConfig.parseUri invalid
      | throw (IO.userError "accepted malformed URI")
    expect (!message.contains "SENTINEL") "URI diagnostic included a credential"
  let safe := #[("application_name", "test"), ("options", "-c geqo=off"),
      ("search_path", "public"), ("scram_iterations", "4096"), ("tcp_keepalives_idle", "30"),
      ("tcp_keepalives_interval", "10"), ("tcp_keepalives_count", "3"),
      ("replication", "false"), ("client_encoding", "UTF8")]
  let parsed ← IO.ofExcept (ConnectConfig.parseUri (uri ++ "?" ++ ConnectConfig.renderQuery safe.toList))
  expect (parsed.parameters == safe) "URI lost server startup parameters"
  IO.ofExcept parsed.validateStartupParameters
  let expected := encodeStartup (#[("user", "u")] ++ safe)
  let (_, actual) := Machine.start { user := "u", parameters := parsed.parameters }
  expect (actual == expected) "StartupMessage lost server parameters"
  -- The URI option controls the client socket. An explicit parameter sets the server GUC.
  let explicit : ConnectConfig := { user := "u", parameters := #[("tcp_user_timeout", "15000")] }
  IO.ofExcept explicit.validateStartupParameters
  let (_, startup) := Machine.start { user := explicit.user, parameters := explicit.parameters }
  expect (startup == encodeStartup #[("user", "u"), ("tcp_user_timeout", "15000"),
      ("client_encoding", "UTF8")]) "StartupMessage lost explicit tcp_user_timeout"
  -- Hand-built configurations bypass the URI parser. The connection must
  -- reject these before dialing, and the pure encoder must omit them too.
  let clientOnly := unsupported ++ ["host", "port", "dbname", "password", "connect_timeout",
      "protocol", "channel_binding", "SSLMode", "sslnegotiation", "sslkey", "sslcert",
      "sslrootcert", "sslcertmode", "sslpassword", "sslcrl", "sslcrldir"]
  for (key, value) in clientOnly.map (fun k => (k, "SENTINEL")) ++ [
      ("password\x00", "SENTINEL"),
      ("search_path", "x\x00password\x00SENTINEL")] do
    let parameters := safe.push (key, value)
    expectConnectFailureContaining {
      host := "127.0.0.1", port := 0, user := "u", parameters }
      "invalid or client-only startup parameter" "unsafe extra startup parameter"
    let (_, bytes) := Machine.start { user := "u", parameters }
    expect (bytes == expected) s!"unsafe option {key} reached StartupMessage"
  for cfg in [({ user := "u\x00password\x00SENTINEL" } : ConnectConfig),
      { user := "u", database := some "db\x00password\x00SENTINEL" }] do
    expect (cfg.validateStartupParameters matches .error _) "NUL in startup identity"
  let .error message := ConnectConfig.parseUri (uri ++ "?sslnegotiation=bogus")
    | throw (IO.userError "accepted unknown sslnegotiation")
  expect (message == "unknown sslnegotiation (postgres or direct)") message
  for mode in [SslMode.require, .verifyCa, .verifyFull] do
    expect (mode.initialAttemptWith .direct matches .ok .directTls) "expected direct TLS"
  -- A socket attempt at port zero would give a different error.
  for mode in [SslMode.disable, .allow, .prefer] do
    expectConnectFailureContaining {
      host := "127.0.0.1", port := 0, sslMode := mode, sslNegotiation := .direct }
      "sslnegotiation=direct requires sslmode=require, verify-ca, or verify-full"
      s!"direct negotiation with {repr mode}"
  for mode in [SslMode.disable, .allow, .prefer, .require, .verifyCa] do
    expectConnectFailureContaining {
      host := "127.0.0.1", port := 0, sslMode := mode, sslCert := some "client.crt" }
      "TLS client certificate authentication requires sslmode=verify-full"
      s!"explicit credentials with {repr mode}"

private def tlsIdentityChecks : IO Unit := do
  expect (tlsServerName? "db.example.test" == some "db.example.test")
    "DNS host missing from SNI"
  expect (tlsServerName? "DB-1.example.test." == some "DB-1.example.test")
    "SNI must drop a single trailing root dot"
  for host in ["127.0.0.1", "127.0.0.1.", "::1", "2001:db8::1", "::ffff:127.0.0.1",
      "127.1", "0177.0.0.1", "0x7f000001", "2130706433"] do
    expect (tlsServerName? host).isNone s!"SNI included IP address {host}"
  for host in ["", ".", "db..example", "db.example..", "*.example", "bad_name",
      "-db.example", "db-.example", "db.example:5432", "éxample.test"] do
    expect (tlsServerName? host).isNone s!"SNI included invalid DNS host {host}"

  -- Trust this exact CN-only leaf. Widen its parsed time window so the
  -- hostname check remains independent of the test runner's clock.
  let path : System.FilePath := "Test/Fixtures/TlsCertificateVerify/rsa.pem"
  let .ok certs := TLS13.X509.Certificate.decodePEM (← IO.FS.readFile path)
    | throw (IO.userError "failed to parse CN-only fixture")
  let some leaf := certs[0]? | throw (IO.userError "missing CN-only fixture")
  let host := "m4-rsa.example.test"
  expect (leaf.tbsCertificate.subject.commonNames == #[host] &&
      leaf.tbsCertificate.extensions.subjectAltName.isNone)
    "expected matching CN without SAN"
  let leaf := { leaf with
    tbsCertificate.validity.notBefore.unixSeconds := 0
    tbsCertificate.validity.notAfter.unixSeconds := 253402300799 }
  let state : Tls.Client.State := {
    phase := .connected
    x25519Private := .empty
    legacySessionId := .empty
    peerCertificates := #[leaf]
  }
  let cfg : ConnectConfig := { host, sslRootCert := some path, sslMode := .verifyCa }
  runAsync (verifyTlsPeer cfg state)
  let failure ← try
      runAsync (verifyTlsPeer { cfg with sslMode := .verifyFull } state)
      pure none
    catch e => pure (some (toString e))
  expect (failure == some (toString (Pg.Error.tlsHostnameVerification .dnsSubjectAltNameMismatch)))
    s!"verify-full must reject a matching CN without SAN, got {failure}"

public def main : IO Unit := do
  connectionQueueChecks
  spanRouteModelChecks
  tlsConfigChecks
  tlsIdentityChecks
  -- Stable, actionable TLS identity failures for callers and the live matrix.
  expect ((toString (Pg.Error.tlsChainVerification
    (.unknownIssuer 7))).contains "unknown issuer")
    "unknown issuer TLS error reason"
  expect ((toString (Pg.Error.tlsChainVerification
    (.expired 7 10 11))).contains "expired")
    "expired TLS error reason"
  expect ((toString (Pg.Error.tlsChainVerification
    (.leafDigitalSignatureMissing 7))).contains
      "leaf certificate cannot sign TLS handshakes")
    "leaf digitalSignature TLS error reason"
  expect ((toString (Pg.Error.tlsHostnameVerification
    .dnsSubjectAltNameMismatch)).contains "hostname")
    "hostname TLS error reason"
  expect ((toString (Pg.Error.channelBinding .tlsRequired)).contains
    "channel_binding=require requires TLS")
    "channel binding TLS-required reason"
  expect ((toString (Pg.Error.channelBinding .plusNotOffered)).contains
    "SCRAM-SHA-256-PLUS")
    "channel binding PLUS-required reason"

  -- URL parsing
  match ConnectConfig.parseUri
    "postgres://alice:s%40crett@db.example.com:5433/orders?application_name=probe&sslmode=disable&sslrootcert=%2Ftls%2Froot%20ca.pem&channel_binding=require" with
  | .error e => throw (IO.userError s!"parseUri: {e}")
  | .ok cfg =>
    expect (cfg.user == "alice") "uri user"
    expect (cfg.password == some "s@crett") "uri password percent-decode"
    expect (cfg.host == "db.example.com") "uri host"
    expect (cfg.port == 5433) "uri port"
    expect (cfg.database == some "orders") "uri db"
    expect (cfg.sslMode == .disable) "uri sslmode disable"
    expect (cfg.sslRootCert.map (·.toString) == some "/tls/root ca.pem")
      "uri sslrootcert percent-decode"
    expect (cfg.channelBinding == .require) "uri channel_binding require"
    expect (cfg.parameters == #[("application_name", "probe")]) "uri params"
  let sslModes : Array (String × SslMode) := #[
    ("disable", .disable),
    ("allow", .allow),
    ("prefer", .prefer),
    ("require", .require),
    ("verify-ca", .verifyCa),
    ("verify-full", .verifyFull)]
  for (name, want) in sslModes do
    match ConnectConfig.parseUri s!"postgres://u@h?sslmode={name}" with
    | .ok cfg => expect (cfg.sslMode == want) s!"sslmode={name}"
    | .error e => throw (IO.userError s!"sslmode={name}: {e}")
  match ConnectConfig.parseUri "postgres://u@h" with
  | .ok cfg => do
    expect (cfg.sslMode == .disable) "sslmode default disable"
    expect (cfg.sslNegotiation == .postgres) "sslnegotiation default postgres"
    expect (cfg.sslCert.isNone && cfg.sslKey.isNone) "client credentials default absent"
    expect cfg.sslRootCert.isNone "sslrootcert default absent"
    expect (cfg.channelBinding == .prefer) "channel_binding default prefer"
  | .error e => throw (IO.userError s!"sslmode default: {e}")
  expect ((ConnectConfig.parseUri "postgres://u@h?sslmode=bogus") matches .error _)
    "unknown sslmode rejected"
  let channelBindingModes : Array (String × ChannelBindingMode) := #[
    ("prefer", .prefer), ("require", .require), ("disable", .disable)]
  for (name, want) in channelBindingModes do
    match ConnectConfig.parseUri s!"postgres://u@h?channel_binding={name}" with
    | .ok cfg =>
      expect (cfg.channelBinding == want) s!"channel_binding={name}"
    | .error e => throw (IO.userError s!"channel_binding={name}: {e}")
  expect ((ConnectConfig.parseUri
    "postgres://u@h?channel_binding=bogus") matches .error _)
    "unknown channel_binding rejected"
  expect ((ConnectConfig.parseUri "http://u@h") matches .error _) "wrong scheme"
  expect ((ConnectConfig.parseUri "postgres://h") matches .error _) "missing user"
  -- Percent-encoding is a proved inverse of percent-decoding
  -- (`ConnectConfig.percentDecode_percentEncode`), non-ASCII included: the live
  -- matrix connects as `pg-lean-läuft`.
  for probe in #["pg-lean-läuft", "s@cr:et/pa?ss&wd=1%", "", "ok"] do
    expect (ConnectConfig.percentDecode (ConnectConfig.percentEncode probe) == probe)
      s!"percent-encoding roundtrip for {probe}"
  match ConnectConfig.parseUri
      (ConnectConfig.renderUri { user := "pg-lean-läuft", password := some "s@cr:et/1"
                                 host := "db.example.com", port := 5433
                                 database := some "orders/π" }) with
  | .error e => throw (IO.userError s!"render/parse roundtrip: {e}")
  | .ok cfg =>
    expect (cfg.user == "pg-lean-läuft") "rendered URI user"
    expect (cfg.password == some "s@cr:et/1") "rendered URI password"
    expect (cfg.host == "db.example.com") "rendered URI host"
    expect (cfg.port == 5433) "rendered URI port"
    expect (cfg.database == some "orders/π") "rendered URI database"

  -- `require` without TLS fails before PostgreSQL startup, with a stable
  -- channel-binding-specific error.
  let (plainRequireServer, plainRequirePort) ← mkServer
  let plainRequireTask ← IO.asTask (servePlainNoStartup plainRequireServer)
  expectConnectFailureContaining {
      host := "127.0.0.1"
      port := plainRequirePort
      user := "u"
      sslMode := .disable
      channelBinding := .require
    } "channel_binding=require requires TLS"
    "channel_binding=require plaintext"
  match plainRequireTask.get with
  | .ok () => pure ()
  | .error e => throw e

  scramDeadlineCheck

  -- A PostgreSQL startup rejection cannot authorize a plaintext retry.
  let hba := "no pg_hba.conf entry for host \"127.0.0.1\", user \"u\", database \"d\", "
  let rejection := fun severity ending => ({ fields :=
    #[(86, severity), (67, "28000"), (77, hba ++ ending)] } : ErrorFields)
  expect (SslMode.allow.fallbackTriggered (rejection "FATAL" "no encryption"))
    "allow should retry the standard pg_hba mismatch over TLS"
  expect (!SslMode.allow.fallbackTriggered (rejection "ERROR" "no encryption"))
    "allow retried a non-fatal error"
  expect (!SslMode.prefer.fallbackTriggered (rejection "FATAL" "SSL encryption"))
    "prefer downgraded after PostgreSQL startup"

  -- PostgreSQL's unframed SSLRequest negotiation.
  let (sslPreferServer, sslPreferPort) ← mkServer
  let sslPreferTask ← IO.asTask (serveSslPreferN sslPreferServer)
  let sslPreferConn ← runAsync (connect {
    host := "127.0.0.1", port := sslPreferPort, user := "u", sslMode := .prefer })
  runAsync sslPreferConn.close
  match sslPreferTask.get with
  | .ok () => pure ()
  | .error e => throw e

  let (sslRequireServer, sslRequirePort) ← mkServer
  let sslRequireTask ← IO.asTask (serveSslNoStartup sslRequireServer 78)  -- 'N'
  expectConnectFailure {
    host := "127.0.0.1", port := sslRequirePort, user := "u", sslMode := .require }
    "sslmode=require rejects N"
  match sslRequireTask.get with
  | .ok () => pure ()
  | .error e => throw e

  let (sslInvalidServer, sslInvalidPort) ← mkServer
  let sslInvalidTask ← IO.asTask (serveSslNoStartup sslInvalidServer 69)  -- 'E'
  expectConnectFailure {
    host := "127.0.0.1", port := sslInvalidPort, user := "u", sslMode := .require }
    "invalid SSL response rejected"
  match sslInvalidTask.get with
  | .ok () => pure ()
  | .error e => throw e

  let (sslEofServer, sslEofPort) ← mkServer
  let sslEofTask ← IO.asTask (serveSslNegotiationEof sslEofServer)
  expectConnectFailure {
    host := "127.0.0.1", port := sslEofPort, user := "u", sslMode := .require }
    "SSL negotiation EOF rejected"
  match sslEofTask.get with
  | .ok () => pure ()
  | .error e => throw e

  -- happy path over loopback
  let (server, port) ← mkServer
  let serverTask ← IO.asTask (serveHappy server)
  let inactiveRoot : System.FilePath := "/must/not/be/read/root.crt"
  let conn ← runAsync (connect {
    host := "127.0.0.1", port, user := "u", database := some "d"
    sslRootCert := some inactiveRoot
  })
  expect (conn.sslMode == .disable && conn.sslRootCert == some inactiveRoot)
    "connection did not retain TLS policy for cancellation"
  expect ((← runAsync conn.alpnProtocol?).isNone && (← runAsync conn.verifiedPeerChain?).isNone)
    "plaintext connection reported a TLS result"
  expect ((← runAsync conn.negotiatedSaslMechanism?).isNone)
    "trust-auth connection unexpectedly retained a SASL mechanism"

  cancelChecks conn server

  -- A TLS connection must also negotiate TLS on its fresh cancellation
  -- socket. If that server replies N, cancel fails closed after the exact
  -- SSLRequest instead of exposing BackendKeyData in a raw CancelRequest.
  let (cancelServer, cancelPort) ← mkServer
  let cancelTask ← IO.asTask (serveSslNoStartup cancelServer 78)  -- 'N'
  let tlsMarker ← IO.mkRef ({
    phase := .connected
    x25519Private := ByteArray.empty
    legacySessionId := ByteArray.empty
  } : Tls.Client.State)
  let tlsCancelConn := {
    conn with
    tls := some tlsMarker
    peer := ← cancelServer.getSockName
    port := cancelPort
    connectTimeoutMs := 1000
  }
  let cancelRejected ← try
      runAsync tlsCancelConn.cancel
      pure false
    catch _ =>
      pure true
  expect cancelRejected "TLS cancellation rejects an N response"
  match cancelTask.get with
  | .ok () => pure ()
  | .error e => throw e

  expect ((← runAsync (conn.parameter? "server_version")) == some "17.5") "param tracked"
  match ← runAsync (conn.query "SELECT 1") with
  | .error e => throw (IO.userError s!"query: {toString e}")
  | .ok results =>
    expect (results.size == 1) "one statement result"
    expect (results[0]!.columns.map (·.name) == #["?column?"]) "column name"
    expect (results[0]!.rows.size == 1) "one row"
    expect (results[0]!.rows[0]! == #[some (ascii "1")]) "row value"
    expect (results[0]!.tag == "SELECT 1") "tag"
  -- the notification that arrived mid-query is queued
  match ← runAsync (conn.waitNotification 50) with
  | .ok (some n) =>
    expect (n.channel == "jobs" && n.payload == "hello" && n.processId == 9) "notification"
  | other => throw (IO.userError s!"waitNotification: {repr (match other with | .ok n => n | _ => none)}")
  -- nothing further: timeout path (selector vs timer race)
  match ← runAsync (conn.waitNotification 100) with
  | .ok none => pure ()
  | .ok (some n) => throw (IO.userError s!"unexpected notification {repr n}")
  | .error e => throw (IO.userError s!"waitNotification timeout: {toString e}")
  runAsync conn.close
  match serverTask.get with
  | .ok () => pure ()
  | .error e => throw e

  -- extended protocol against the fake server
  let (server3, port3) ← mkServer
  let serverTask3 ← IO.asTask (serveExtended server3)
  let conn3 ← runAsync (connect { host := "127.0.0.1", port := port3, user := "u" })
  match ← runAsync (conn3.prepare "st" "SELECT $1::int4 + $2::int4 AS sum") with
  | .error e => throw (IO.userError s!"prepare: {toString e}")
  | .ok stmt =>
    expect (stmt.paramTypes == #[23]) "statement param types"
    expect (stmt.columns.map (·.name) == #["sum"]) "statement columns"
  match ← runAsync (conn3.execute "st" #[some (ascii "3"), some (ascii "5")]) with
  | .error e => throw (IO.userError s!"execute: {toString e}")
  | .ok rows =>
    expect (rows.columns.map (·.name) == #["sum"]) "execute columns"
    expect (rows.rows == #[#[some (ascii "8")]]) "execute row"
    expect (rows.tag == "SELECT 1") "execute tag"
  match ← runAsync (conn3.execute "st" #[some (ascii "1"), some (ascii "0")]) with
  | .error (.server fields) =>
    expect (fields.sqlState? == some "22012") "execute server error sqlstate"
  | other => throw (IO.userError s!"expected server error, got ok/other ({other matches .ok _})")
  -- the connection survived the error
  match ← runAsync (conn3.query "SELECT 'yes' AS ok") with
  | .error e => throw (IO.userError s!"recovery query: {toString e}")
  | .ok results => expect (results[0]!.rows == #[#[some (ascii "yes")]]) "recovery row"
  runAsync conn3.close
  match serverTask3.get with
  | .ok () => pure ()
  | .error e => throw e

  mixedSpanChecks
  pendingLifecycleFailureChecks
  noticeCloseChecks
  copyRecoveryChecks
  copyCloseChecks
  queuedSyncCopyInCheck ByteArray.empty
  queuedSyncCopyInCheck (errorResponse "ERROR" "57014" "COPY canceled" ++ readyForQuery 'I')
  copyLateFatalChecks
  copyLateErrorCheck
  framingFailureCheck

  -- COPY IN / COPY OUT through the shell
  let (server4, port4) ← mkServer
  let serverTask4 ← IO.asTask (serveCopy server4)
  let conn4 ← runAsync (connect { host := "127.0.0.1", port := port4, user := "u" })
  match ← runAsync (conn4.copyInChunks "COPY t FROM STDIN"
      #[ascii "1\ta\n", ascii "2\tb\n", ascii "3\tc\n"]) with
  | .error e => throw (IO.userError s!"copyIn: {toString e}")
  | .ok tag => expect (tag == "COPY 3") s!"copyIn tag {tag}"
  let collected ← IO.mkRef ByteArray.empty
  match ← runAsync (conn4.copyOut "COPY t TO STDOUT" (fun b => collected.modify (· ++ b))) with
  | .error e => throw (IO.userError s!"copyOut: {toString e}")
  | .ok tag => expect (tag == "COPY 2") s!"copyOut tag {tag}"
  expect ((← collected.get) == ascii "x\t1\n" ++ largeCopyRow) "copyOut data"
  runAsync conn4.close
  match serverTask4.get with
  | .ok () => pure ()
  | .error e => throw e

  -- Concurrent batches share one reader/writer but retain distinct owners.
  let (concurrentServer, concurrentPort) ← mkServer
  let sendIdle ← IO.Promise.new
  let burstSize := 32
  let concurrentServerTask ← IO.asTask
    (serveConcurrent concurrentServer sendIdle burstSize)
  let concurrentConn ← runAsync (connect {
    host := "127.0.0.1", port := concurrentPort, user := "u" })
  discard <| sendIdle.resolve ()
  match ← runAsync (concurrentConn.waitNotification 1000) with
  | .ok (some n) =>
    expect (n.channel == "idle_jobs" && n.payload == "ready" && n.processId == 11)
      "idle notification attribution"
  | other =>
    throw (IO.userError s!"idle waitNotification: {repr (match other with | .ok n => n | _ => none)}")
  -- Invalid generic batches fail before writing anything or perturbing the
  -- coordinator's protocol state.
  let expectRejected (result : Except Pg.Error (Array Machine.Event)) (label : String) :=
    expect (result matches .error (.rejected _)) label
  let tooMany := Array.replicate 65536 none
  expectRejected (← runAsync (concurrentConn.run #[.parse "" "SELECT 1" (Array.replicate 65536 23),
    .sync])) "oversized Parse rejected"
  expectRejected (← runAsync (concurrentConn.run #[.parse "" "SELECT 1", .bind "" "" #[] tooMany,
    .sync])) "oversized Bind rejected after a valid Parse"
  expect ((← runAsync (concurrentConn.executeSpans "s" tooMany)) matches
    .error (.rejected (.rejectedInvalid _))) "oversized span Bind rejected"
  expect ((← runAsync (concurrentConn.executeSpansUtf8
    (Frontend.EncodedUtf8.ofString "s") #[] #[] (Array.replicate 65536 0))) matches
    .error (.rejected (.rejectedInvalid _))) "oversized cached result format count rejected"
  expectRejected (← runAsync (concurrentConn.run #[])) "empty run rejected"
  expectRejected (← runAsync (concurrentConn.run #[.parse "" "SELECT 1"]))
    "unbounded run rejected"
  expectRejected (← runAsync (concurrentConn.run #[.simpleQuery "SELECT 1", .simpleQuery "SELECT 2"]))
    "multiple response boundaries rejected"
  expectRejected (← runAsync (concurrentConn.run #[.flush, .sync]))
    "control request rejected"
  -- Release a synchronized burst of callers.  The server withholds all
  -- replies until every Query is on the wire, which makes any divergence
  -- between coordinator/owner order and writer-queue order swap results.
  let ready : Std.CloseableChannel Unit ← Std.CloseableChannel.new
  let startBurst ← IO.Promise.new
  let mut queryTasks := #[]
  for i in [0:burstSize] do
    let task ← Async.toIO do
      discard <| ready.trySend ()
      await startBurst
      concurrentConn.query s!"burst-{i}"
    queryTasks := queryTasks.push task
  for _ in [0:burstSize] do
    runAsync do
      match ← await (← ready.recv) with
      | some () => pure ()
      | none => throw (IO.userError "concurrent barrier closed early")
  discard <| startBurst.resolve ()
  let value (result : Except Pg.Error (Array Pg.Rows)) : Option ByteArray :=
    result.toOption.bind fun results =>
      results[0]?.bind fun rows =>
        rows.rows[0]?.bind fun cells => cells[0]?.bind id
  -- Await in reverse creation order: no caller may need to drive the shared
  -- socket, and every response must still reach the owner of its SQL text.
  for offset in [0:burstSize] do
    let i := burstSize - 1 - offset
    let result ← runAsync (Async.ofAsyncTask queryTasks[i]!)
    expect (value result == some (ascii s!"burst-{i}"))
      s!"concurrent burst attribution {i}"
  let closeOne ← Async.toIO concurrentConn.close
  let closeTwo ← Async.toIO concurrentConn.close
  runAsync (Async.ofAsyncTask closeTwo)
  runAsync (Async.ofAsyncTask closeOne)
  expect ((← runAsync (concurrentConn.query "SELECT 'after close'")) matches .error .closed)
    "work after close rejected"
  match concurrentServerTask.get with
  | .ok () => pure ()
  | .error e => throw e

  -- Owner-local error recovery (regression for the FIFO ownership hole).
  errorRecoveryChecks

  -- EOF mid-response poisons the query with .disconnected
  let (server2, port2) ← mkServer
  let serverTask2 ← IO.asTask (serveEof server2)
  let conn2 ← runAsync (connect { host := "127.0.0.1", port := port2, user := "u" })
  match ← runAsync (conn2.query "SELECT 1") with
  | .error .disconnected => pure ()
  | .error e => throw (IO.userError s!"expected disconnected, got {toString e}")
  | .ok _ => throw (IO.userError "expected disconnected, got ok")
  runAsync conn2.close
  match serverTask2.get with
  | .ok () => pure ()
  | .error e => throw e

  IO.println "all connection assertions passed"
