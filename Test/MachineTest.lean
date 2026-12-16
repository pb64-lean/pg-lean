import Pg.Protocol.Machine
import Test.Support.Hex
import Test.Support.Backend
import Test.Support.Script

/-!
Unit-level machine assertions: the submit-gating table, the error taxonomy's
fatal/recoverable/rejection split, `dropAborted`, and phase-edge protocol
violations. Flow-level behavior lives in FlowTest.
-/

open Pg.Protocol
open Pg.Protocol.Machine
open Pg.TestSupport
open Pg.TestSupport.Be

def expect (cond : Bool) (msg : String) : IO Unit := do
  unless cond do throw (IO.userError msg)

def expectSubmitError (s : State) (req : Request) (want : ErrorMatch) (label : String) :
    IO Unit := do
  match Machine.submit s req with
  | .ok _ => throw (IO.userError s!"{label}: expected rejection, got ok")
  | .error e =>
    unless want.accepts e do
      throw (IO.userError s!"{label}: expected {repr want}, got {repr e}")

def expectStepError (s : State) (bytes : ByteArray) (want : ErrorMatch) (label : String) :
    IO Unit := do
  match Machine.feed s bytes with
  | .ok (_, evs, _) => throw (IO.userError s!"{label}: expected fatal, got events {repr evs}")
  | .error e =>
    unless want.accepts e do
      throw (IO.userError s!"{label}: expected {repr want}, got {repr e}")

/-- Reference the public list runner, including the same framing state update
as `feedSpans`, when checking private array-runner errors. -/
def referenceSpanFeed (s : State) (bytes : ByteArray) :
    Except PgError (State × Array SpanEvent × ByteArray) :=
  match s.decode.feed bytes with
  | .error error => throw (.decode error)
  | .ok fed =>
    let (msgs, decode) := fed.take
    Machine.runSpanSteps { s with decode } msgs.toList #[] ByteArray.empty

def expectSpanRunnerErrorParity (s : State) (bytes : ByteArray) (want : PgError)
    (label : String) : IO Unit := do
  match referenceSpanFeed s bytes, Machine.feedSpans s bytes with
  | .error reference, .error actual =>
    expect (reference == want) s!"{label}: public runner got {repr reference}"
    expect (actual == reference)
      s!"{label}: array runner got {repr actual}, public runner got {repr reference}"
  | .ok _, _ => throw (IO.userError s!"{label}: public runner unexpectedly succeeded")
  | _, .ok _ => throw (IO.userError s!"{label}: array runner unexpectedly succeeded")

def okFeed (s : State) (bytes : ByteArray) (label : String) : IO State := do
  match Machine.feed s bytes with
  | .ok (s', _, _) => pure s'
  | .error e => throw (IO.userError s!"{label}: {repr e}")

def okSubmit (s : State) (req : Request) (label : String) : IO State := do
  match Machine.submit s req with
  | .ok (s', _) => pure s'
  | .error e => throw (IO.userError s!"{label}: {repr e}")

def expectScramSelection (cfg : Config) (mechanisms : Array String)
    (mechanism first : String) (label : String) : IO State := do
  let (s, _) := Machine.start cfg
  match Machine.feed s (authSasl mechanisms) with
  | .error e => throw (IO.userError s!"{label}: unexpected {repr e}")
  | .ok (s, events, bytes) =>
    expect events.isEmpty s!"{label}: unexpected events"
    expect (bytes == Frontend.saslInitialResponse mechanism first.toUTF8)
      s!"{label}: wrong SASL initial response"
    expect (s.negotiatedSaslMechanism? == some mechanism)
      s!"{label}: selected mechanism not retained"
    pure s

def expectChannelBindingError (cfg : Config) (request : ByteArray)
    (failure : Pg.ChannelBindingFailure) (label : String) : IO Unit := do
  let (s, _) := Machine.start cfg
  match Machine.feed s request with
  | .error (.channelBinding actual) =>
    expect (actual == failure) s!"{label}: expected {repr failure}, got {repr actual}"
  | .error e => throw (IO.userError s!"{label}: expected channel binding error, got {repr e}")
  | .ok _ => throw (IO.userError s!"{label}: expected channel binding error, got ok")

/-- A trust-authenticated ready connection. -/
def connected : IO State := do
  let (s, _) := Machine.start testConfig
  okFeed s (authOk ++ backendKeyData 7 (hex "00 00 00 2a") ++
    parameterStatus "server_version" "17.5" ++ readyForQuery 'I') "connect"

def main : IO Unit := do
  -- startup gating: only terminate is allowed
  let (s0, _) := Machine.start testConfig
  expectSubmitError s0 (.simpleQuery "SELECT 1") .rejectedInvalid "query during startup"
  expectSubmitError s0 .sync .rejectedInvalid "sync during startup"
  let closed ← okSubmit s0 .terminate "terminate during startup"
  expectSubmitError closed (.simpleQuery "x") .rejectedInvalid "query after terminate"
  expectStepError closed authOk .protocol "message after terminate"
  expectSpanRunnerErrorParity closed (dataRow #[some (ascii "closed")])
    (.protocol "message received after Terminate") "closed span DataRow parity"
  expectSpanRunnerErrorParity s0 (dataRow #[some (ascii "startup")])
    (.protocol
      "unexpected message during startup: Pg.Protocol.BackendMsg.dataRow #[some bytes\"73746172747570\"]")
    "startup span DataRow parity"

  -- A whole startup batch covers the retained-span runner's nonempty-output
  -- branch: cleartext authentication emits the password message before later
  -- frames complete authentication and reach ReadyForQuery.
  let startupBatch := authCleartext ++ authOk ++ readyForQuery 'I'
  match Machine.feed s0 startupBatch, Machine.feedSpans s0 startupBatch with
  | .ok (ordinaryStartup, ordinaryStartupEvents, ordinaryStartupOut),
      .ok (spanStartup, spanStartupEvents, spanStartupOut) =>
    expect (!ordinaryStartupOut.isEmpty && spanStartupOut == ordinaryStartupOut)
      "whole startup span feed changed emitted authentication bytes"
    expect (spanStartupEvents.map SpanEvent.materialize == ordinaryStartupEvents)
      "whole startup span feed changed event order"
    expect (ordinaryStartup.isQuiescent && spanStartup.isQuiescent)
      "whole startup span feed did not reach ReadyForQuery"
  | .error error, _ =>
    throw (IO.userError s!"whole ordinary startup span-equivalence feed: {repr error}")
  | _, .error error =>
    throw (IO.userError s!"whole retained startup span-equivalence feed: {repr error}")

  -- connected state accessors
  let s ← connected
  expect s.isQuiescent "quiescent after connect"
  let tooMany := Array.replicate 65536 none
  expectSubmitError s (.parse "" "SELECT 1" (Array.replicate 65536 23))
    .rejectedInvalid "oversized Parse"
  expectSubmitError s (.bind "" "s" #[] tooMany) .rejectedInvalid "oversized Bind"
  for result in #[
      Machine.submitAll s #[.bind "" "s" #[] tooMany, .describePortal "", .execute "", .sync],
      Machine.submitUnnamedPrepared s "s" #[] tooMany #[],
      Machine.submitUnnamedPreparedUtf8 s (Frontend.EncodedUtf8.ofString "s") #[] tooMany #[]] do
    expect (result matches .error (.rejectedInvalid _)) "optimized path accepted oversized Bind"
  expect (s.parameter? "server_version" == some "17.5") "parameter tracking"
  expect (s.cancelKey? == some { processId := 7, secret := hex "00 00 00 2a" }) "cancel key"
  expect (s.txStatus == .idle) "tx status"

  -- The span feed is an additive representation of the ordinary feed, even
  -- when every frame is fragmented byte-by-byte. NULL and empty values must
  -- remain distinct through materialization.
  let queryState ← okSubmit s (.simpleQuery "SELECT span") "submit span equivalence query"
  let response := rowDescription #[col "a" 25, col "b" 25, col "c" 25] ++
    dataRow #[some (ascii "span"), none, some ByteArray.empty] ++
    commandComplete "SELECT 1" ++ readyForQuery 'I'
  let mut ordinaryState := queryState
  let mut spanState := queryState
  let mut ordinaryEvents : Array Event := #[]
  let mut spanEvents : Array SpanEvent := #[]
  for i in [0:response.size] do
    let chunk := response.extract i (i + 1)
    match Machine.feed ordinaryState chunk with
    | .error e => throw (IO.userError s!"ordinary fragmented feed: {repr e}")
    | .ok (next, events, out) =>
      expect out.isEmpty "ordinary fragmented feed emitted bytes"
      ordinaryState := next
      ordinaryEvents := ordinaryEvents ++ events
    match Machine.feedSpans spanState chunk with
    | .error e => throw (IO.userError s!"span fragmented feed: {repr e}")
    | .ok (next, events, out) =>
      expect out.isEmpty "span fragmented feed emitted bytes"
      spanState := next
      spanEvents := spanEvents ++ events
  expect (spanEvents.map SpanEvent.materialize == ordinaryEvents)
    "span fragmented events materialize to ordinary events"
  expect (ordinaryState.isQuiescent && spanState.isQuiescent)
    "span fragmented feed reaches the same boundary"
  -- A whole response exercises the production retained-span array-index
  -- runner with several completed frames in one DecodeState batch.  It must
  -- preserve the same event order and terminal state as the fragmentation
  -- path above.
  match Machine.feed queryState response, Machine.feedSpans queryState response with
  | .ok (ordinaryWhole, ordinaryWholeEvents, ordinaryOut),
      .ok (spanWhole, spanWholeEvents, spanOut) =>
    expect (ordinaryOut.isEmpty && spanOut.isEmpty)
      "whole span-equivalence feed emitted bytes"
    expect (spanWholeEvents.map SpanEvent.materialize == ordinaryWholeEvents)
      "whole span events materialize to ordinary events"
    expect (ordinaryWholeEvents == ordinaryEvents)
      "whole and fragmented ordinary event order differs"
    expect (ordinaryWhole.isQuiescent && spanWhole.isQuiescent)
      "whole span-equivalence feed did not reach the same boundary"
  | .error error, _ =>
    throw (IO.userError s!"whole ordinary span-equivalence feed: {repr error}")
  | _, .error error =>
    throw (IO.userError s!"whole retained span-equivalence feed: {repr error}")

  -- Execute receives DataRows without an in-band RowDescription.  A two-row
  -- whole response exercises both the `.start` first-row transition and the
  -- steady `.rows none` transition in the production array runner.  Keep it
  -- equivalent to the public `runSpanSteps`/`stepSpans` path as well as to the
  -- ordinary materializing feed.
  let executeState ← okSubmit s (.execute "" 2) "submit span Execute parity query"
  let executeResponse :=
    dataRow #[some (ascii "first"), some (ascii "row")] ++
    dataRow #[none, some ByteArray.empty] ++
    commandComplete "SELECT 2"
  let framedExecute ← match executeState.decode.feed executeResponse with
    | .ok framed => pure framed
    | .error error => throw (IO.userError s!"frame span Execute parity response: {error}")
  let (executeMessages, executeDecode) := framedExecute.take
  expect (executeMessages.size == 3 && executeDecode.buffered.isEmpty)
    "span Execute parity response framing shape"
  match Machine.feed executeState executeResponse,
      Machine.feedSpans executeState executeResponse,
      Machine.runSpanSteps { executeState with decode := executeDecode }
        executeMessages.toList #[] ByteArray.empty with
  | .ok (ordinaryExecute, ordinaryExecuteEvents, ordinaryExecuteOut),
      .ok (spanExecute, spanExecuteEvents, spanExecuteOut),
      .ok (publicSpanExecute, publicSpanExecuteEvents, publicSpanExecuteOut) =>
    let expected : Array Event := #[
      .dataRow #[some (ascii "first"), some (ascii "row")],
      .dataRow #[none, some ByteArray.empty],
      .commandComplete "SELECT 2"]
    expect (ordinaryExecuteEvents == expected)
      "ordinary Execute parity event order"
    expect (spanExecuteEvents.map SpanEvent.materialize == expected)
      "array span Execute parity event order"
    expect (publicSpanExecuteEvents.map SpanEvent.materialize == expected)
      "public span Execute parity event order"
    expect (ordinaryExecuteOut.isEmpty && spanExecuteOut.isEmpty &&
      publicSpanExecuteOut.isEmpty) "span Execute parity emitted bytes"
    expect (ordinaryExecute.isQuiescent && spanExecute.isQuiescent &&
      publicSpanExecute.isQuiescent) "span Execute parity did not finish the operation"
  | .error error, _, _ =>
    throw (IO.userError s!"ordinary Execute parity feed: {repr error}")
  | _, .error error, _ =>
    throw (IO.userError s!"array span Execute parity feed: {repr error}")
  | _, _, .error error =>
    throw (IO.userError s!"public span Execute parity runner: {repr error}")

  -- The private DataRow fast path must preserve the public wrapper's exact
  -- decode/context errors, not merely reject the same inputs.
  expectSpanRunnerErrorParity s (dataRow #[some (ascii "unsolicited")])
    (.protocol "unsolicited DataRow") "span runner unsolicited DataRow parity"
  let parseState ← okSubmit s (.parse "span_context" "SELECT 1")
    "submit span wrong-context Parse"
  expectSpanRunnerErrorParity parseState (dataRow #[some (ascii "wrong context")])
    (.protocol "DataRow without a RowDescription/Execute context")
    "span runner wrong-context DataRow parity"
  expectSpanRunnerErrorParity queryState (msg 68 (hex "00"))
    (.decode "truncated column count") "span runner DataRow decode-error parity"
  expectSpanRunnerErrorParity queryState (msg 90 (ascii "X"))
    (.decode "unknown transaction status 88") "span runner known non-DataRow parity"
  expectSpanRunnerErrorParity queryState (msg 33 ByteArray.empty)
    (.decode "unknown backend message tag 33") "span runner unknown-tag parity"

  let arityMismatch := rowDescription #[col "only" 25] ++
    dataRow #[some (ascii "one"), some (ascii "extra")]
  match Machine.feed queryState arityMismatch,
      Machine.feedSpans queryState arityMismatch with
  | .error ordinaryError, .error spanError =>
    expect (ordinaryError == spanError) "span DataRow arity error differs from ordinary feed"
  | .ok _, _ => throw (IO.userError "ordinary feed accepted a mismatched DataRow arity")
  | _, .ok _ => throw (IO.userError "span feed accepted a mismatched DataRow arity")
  let batchedArityMismatch := rowDescription #[col "only" 25] ++
    dataRow #[some (ascii "valid")] ++
    dataRow #[some (ascii "one"), some (ascii "extra")] ++
    readyForQuery 'X'
  match Machine.feed queryState batchedArityMismatch,
      Machine.feedSpans queryState batchedArityMismatch with
  | .error ordinaryError, .error spanError =>
    expect (ordinaryError == spanError)
      "batched span DataRow arity error differs from ordinary feed"
    match spanError with
    | .protocol message =>
      expect (message == "DataRow arity 2, RowDescription said 1")
        "batched span feed did not stop at the first failing frame"
    | _ => throw (IO.userError "batched span arity mismatch had the wrong error kind")
  | .ok _, _ => throw (IO.userError "ordinary batched feed accepted a mismatched DataRow")
  | _, .ok _ => throw (IO.userError "span batched feed accepted a mismatched DataRow")

  -- copy gating: no COPY in progress
  expectSubmitError s (.copyData (ascii "x")) .rejectedInvalid "copyData without COPY"
  expectSubmitError s .copyDone .rejectedInvalid "copyDone without COPY"
  expectSubmitError s (.copyFail "x") .rejectedInvalid "copyFail without COPY"

  -- extended error with NO sync queued (Flush-driven): pipeline aborts,
  -- submits gate on rejectedAborted until the user syncs
  let s1 ← okSubmit s (.parse "st" "SELECT broken") "parse"
  let s1 ← okSubmit s1 .flush "flush"
  let s1 ← okFeed s1 (errorResponse "ERROR" "42601" "syntax error") "parse error"
  expectSubmitError s1 (.parse "st2" "SELECT 1") .rejectedAborted "parse while aborted"
  expectSubmitError s1 (.execute "") .rejectedAborted "execute while aborted"
  expectSubmitError s1 (.simpleQuery "SELECT 1") .rejectedAborted "simple query while aborted"
  expectStepError s1 (errorResponse "PANIC" "XX000" "aborting") .serverFatal
    "PANIC during Flush recovery"
  let s1 ← okSubmit s1 .sync "sync clears abort"
  let s1 ← okFeed s1 (readyForQuery 'I') "ready after sync"
  expect s1.isQuiescent "quiescent after abort recovery"

  -- extended error WITH a sync already queued: drop-to-sync, no abort gate
  let s2 ← okSubmit s (.parse "st" "SELECT broken") "parse2"
  let s2 ← okSubmit s2 (.bind "" "st") "bind2"
  let s2 ← okSubmit s2 (.execute "") "execute2"
  let s2 ← okSubmit s2 .sync "sync2"
  let s2 ← okFeed s2 (errorResponse "ERROR" "42601" "syntax error") "error2"
  -- recovery armed: new submits queue normally behind the draining sync
  let s2 ← okSubmit s2 (.parse "st3" "SELECT 1") "parse behind drain"
  let s2 ← okFeed s2 (readyForQuery 'I') "sync ready"
  let s2 ← okFeed s2 parseComplete "queued parse completes"
  expect s2.isQuiescent "quiescent after drop-to-sync"

  -- dropAborted directly
  let (rest, found) := dropAborted (· == OpKind.sync)
    #[OpKind.bind, OpKind.execute, OpKind.sync, OpKind.parse]
  expect (found && rest == #[OpKind.sync, OpKind.parse]) "dropAborted finds sync"
  let (rest2, found2) := dropAborted (· == OpKind.sync) #[OpKind.bind, OpKind.execute]
  expect (!found2 && rest2 == #[]) "dropAborted without sync"

  -- Cursor-backed pipeline queues preserve the logical suffix across
  -- partial consumption, append compaction, and final canonical reset.
  let original := (Array.range 96).map fun i =>
    if i % 2 == 0 then OpKind.parse else OpKind.bind
  let mut queue := CursorQueue.ofArray original
  for _ in [0:65] do
    queue := queue.popFront
  queue := queue.push .sync
  expect (queue.toArray == (original.extract 65 original.size).push .sync)
    "cursor queue append after partial drain"
  expect (queue.head == 0 && queue.data.size == 32)
    "cursor queue compacts a sufficiently consumed prefix on append"
  for _ in [0:32] do
    queue := queue.popFront
  expect (queue.isEmpty && queue.head == 0 && queue.data.isEmpty)
    "cursor queue canonical empty reset"

  -- Error recovery scans only the live suffix. The consumed Sync remains in
  -- physical storage here and must not terminate the recovery search.
  let recoveryPipe : Pipeline := {
    current := some { kind := .parse }
    queued := CursorQueue.ofArray #[.sync, .bind, .execute, .sync, .parse]
  }
  let recoveryPipe := advance (advance recoveryPipe)
  let recoveryPipe := abortToSync recoveryPipe
  expect (recoveryPipe.pending == [OpKind.sync, OpKind.parse])
    "error recovery ignored a consumed Sync"
  expect (!recoveryPipe.aborted) "live Sync recovery unexpectedly set the abort gate"

  let copyGateQueue := (CursorQueue.ofArray #[OpKind.parse, OpKind.sync]).popFront
  expect (copyGateQueue.all (· == OpKind.sync) && copyGateQueue.size == 1)
    "COPY gate inspected a consumed queue prefix"

  -- fatal taxonomy
  let fatal := errorResponse "FATAL" "57P01" "shutting down"
  expectStepError s fatal .serverFatal "unsolicited error while quiescent"
  expectStepError queryState fatal .serverFatal "FATAL during simple query"
  for severity in #["FATAL", "PANIC"] do
    let localized := errorResponseFields #[('S', "localized"), ('V', severity)]
    expectStepError parseState localized .serverFatal s!"nonlocalized {severity} during Parse"
  let recoverable := errorResponseFields #[('S', "FATAL"), ('V', "ERROR")]
  let recovered ← okFeed queryState (recoverable ++ readyForQuery 'I') "V overrides S"
  expect recovered.isQuiescent "nonlocalized ERROR did not recover"

  -- A single chunk may retire one caller and then poison the next caller.
  let pipelined ← okSubmit queryState (.simpleQuery "SELECT next") "queue second query"
  let success := commandComplete "SELECT 1" ++ readyForQuery 'I'
  let reply := rowDescription #[col "value" 23] ++ row #["1"] ++ success
  let malformed := hex "44 00 00 00 03"
  let .ok framed := pipelined.decode.feed (reply ++ malformed)
    | throw (IO.userError "lost framed prefix")
  expect (framed.buffered == malformed && framed.messages.size == 4)
    "bad header consumed the preceding response or its unread suffix"
  let .ok (_, expected, _) := Machine.feed pipelined reply
    | throw (IO.userError "invalid SELECT fixture")
  let wire := reply ++ malformed
  let .ok (afterReply, completed, _) := Machine.feed pipelined wire
    | throw (IO.userError "framing error destroyed a completed reply")
  expect (completed == expected && afterReply.decode.buffered == malformed)
    "ReadyForQuery did not leave the invalid header for the next step"
  let .error (.decode problem) := Machine.feed afterReply ByteArray.empty
    | throw (IO.userError "bad header was not reported on the next step")
  expect (problem.contains "invalid message length 3") problem
  -- Cover every legal split, including a single read and the exact boundary.
  for i in [:wire.size + 1] do
    let mut seen := #[]
    let mut state := pipelined
    let mut failed := false
    for bytes in #[wire.extract 0 i, wire.extract i wire.size, ByteArray.empty] do
      match Machine.feedSpansWithPrefix state bytes with
      | .ok (next, events, _) =>
        state := next
        seen := seen ++ events.map SpanEvent.materialize
      | .error (.decode message, events) =>
        expect (message.contains "invalid message length 3") message
        seen := seen ++ events.map SpanEvent.materialize
        failed := true
        break
      | .error (e, _) => throw (IO.userError s!"unexpected failure {repr e}")
    expect (failed && seen == expected) s!"lost completed SELECT at split {i}"
  match Machine.feedSpansWithPrefix pipelined (success ++ fatal ++ readyForQuery 'I') with
  | .error (.serverFatal fields, events) =>
    expect (fields.sqlState? == some "57P01" && fields.message? == some "shutting down")
      "lost fatal server fields"
    expect (events.map SpanEvent.materialize == #[.commandComplete "SELECT 1", .ready .idle])
      "completed prefix changed on coalesced FATAL"
  | _ => throw (IO.userError "coalesced FATAL did not end the session")
  let (f0, _) := Machine.start testConfig
  expectStepError f0 (errorResponse "FATAL" "28P01" "password authentication failed")
    .serverFatal "auth rejection"
  expectStepError f0 authKerberos .unsupportedAuth "kerberos"
  expectStepError f0 (authSasl #["SCRAM-SHA-256-PLUS"]) .channelBinding
    "PLUS advertised without TLS"
  let (noPw, _) := Machine.start { testConfig with password := none }
  expectStepError noPw authCleartext .missingPassword "missing password"
  expectStepError f0 (backendKeyData 1 (hex "00 00 00 01")) .protocol "key before authOk"
  expectStepError f0 (readyForQuery 'I') .protocol "ready before authOk"
  expectStepError f0 (hex "5a 00 00 00 05 58") .decode "corrupt ready payload"
  expectStepError s (rowDescription #[col "a" 23]) .protocol "unsolicited RowDescription"
  expectStepError s parseComplete .protocol "unsolicited ParseComplete"

  -- SCRAM channel-binding mechanism selection. TLS state is represented by
  -- this connection's leaf-certificate hash, never by policy alone.
  let binding := hex
    "00 01 02 03 04 05 06 07 08 09 0a 0b 0c 0d 0e 0f \
     10 11 12 13 14 15 16 17 18 19 1a 1b 1c 1d 1e 1f"
  let tlsPrefer := {
    testConfig with
    channelBinding := .prefer
    tlsServerEndPoint := some binding
  }
  let plusFirst :=
    "p=tls-server-end-point,,n=user,r=rOprNGfwEbeRWgbNEkqO"
  let _ ← expectScramSelection tlsPrefer
    #["SCRAM-SHA-256", "SCRAM-SHA-256-PLUS"]
    "SCRAM-SHA-256-PLUS" plusFirst "prefer PLUS base-first"
  let _ ← expectScramSelection tlsPrefer
    #["SCRAM-SHA-256-PLUS", "SCRAM-SHA-256"]
    "SCRAM-SHA-256-PLUS" plusFirst "prefer PLUS plus-first"
  let _ ← expectScramSelection tlsPrefer #["SCRAM-SHA-256"]
    "SCRAM-SHA-256" "y,,n=user,r=rOprNGfwEbeRWgbNEkqO"
    "TLS prefer downgrade signal"
  let _ ← expectScramSelection testConfig #["SCRAM-SHA-256"]
    "SCRAM-SHA-256" "n,,n=user,r=rOprNGfwEbeRWgbNEkqO"
    "plaintext prefer"
  let tlsDisable := { tlsPrefer with channelBinding := .disable }
  let _ ← expectScramSelection tlsDisable
    #["SCRAM-SHA-256-PLUS", "SCRAM-SHA-256"]
    "SCRAM-SHA-256" "n,,n=user,r=rOprNGfwEbeRWgbNEkqO"
    "TLS disabled binding"
  let tlsRequire := { tlsPrefer with channelBinding := .require }
  let _ ← expectScramSelection tlsRequire #["SCRAM-SHA-256-PLUS"]
    "SCRAM-SHA-256-PLUS" plusFirst "TLS required PLUS"
  expectChannelBindingError tlsRequire (authSasl #["SCRAM-SHA-256"])
    .plusNotOffered "require missing PLUS"
  expectChannelBindingError { testConfig with channelBinding := .require }
    (authSasl #["SCRAM-SHA-256", "SCRAM-SHA-256-PLUS"])
    .tlsRequired "require without TLS"

  -- `require` must reject every non-SASL path before releasing a password or
  -- accepting trust authentication without a completed PLUS exchange.
  expectChannelBindingError tlsRequire authOk .plusNotOffered
    "require rejects trust"
  expectChannelBindingError tlsRequire authCleartext .plusNotOffered
    "require rejects cleartext"
  expectChannelBindingError tlsRequire (authMd5 (hex "01 02 03 04"))
    .plusNotOffered "require rejects MD5"

  -- protocol 3.0 requires a 4-byte cancel key
  let (k0, _) := Machine.start testConfig
  expectStepError k0 (authOk ++ backendKeyData 7 (hex "00 01 02 03 04 05 06 07"))
    .protocol "8-byte key under 3.0"

  -- 3.2: negotiate down to 3.0, then a 4-byte key is required and accepted
  let (n0, _) := Machine.start { testConfig with requestedVersion := .v3_2 }
  let n1 ← okFeed n0 (negotiateProtocolVersion 0 #[]) "negotiate down"
  expect (n1.protocolVersion == .v3_0) "negotiated version recorded"
  let n2 ← okFeed n1 (authOk ++ backendKeyData 7 (hex "00 00 00 01") ++ readyForQuery 'I')
    "ready after negotiation"
  expect n2.isQuiescent "quiescent after negotiated connect"
  -- 3.2 kept: variable-length key accepted
  let (v0, _) := Machine.start { testConfig with requestedVersion := .v3_2 }
  let key := hex (String.join (List.replicate 8 "aa bb cc dd "))
  let v1 ← okFeed v0 (authOk ++ backendKeyData 9 key ++ readyForQuery 'I') "3.2 connect"
  expect (v1.cancelKey? == some { processId := 9, secret := key }) "3.2 long key stored"

  IO.println "all machine assertions passed"
