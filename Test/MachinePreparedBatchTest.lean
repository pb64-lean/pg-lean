import Pg.Protocol.Machine

/-!
Runtime differential for the exact unnamed prepared-execution batch selected
by `Machine.submitAll`.  The retained recursive array implementation and the
compiled candidate are compared independently on generated Acme shapes,
nonmatches, admitted non-idle pipelines, and exact first-error states.
-/

open Pg.Protocol
open Pg.Protocol.Machine

private structure StateSnapshot where
  cfgUser : String
  cfgDatabase : Option String
  cfgPassword : Option String
  cfgParameters : Array (String × String)
  cfgRequestedVersion : ProtocolVersion
  cfgScramNonce : String
  cfgChannelBinding : Pg.ChannelBindingMode
  cfgTlsServerEndPoint : Option ByteArray
  current : Option CurrentOp
  queuedData : Array OpKind
  queuedHead : Nat
  aborted : Bool
  decodeBuffered : ByteArray
  decodeMessages : Array (UInt8 × ByteArray)
  txStatus : TxStatus
  params : Array (String × String)
  backendKey : Option BackendKey
  protocolVersion : ProtocolVersion
  negotiatedSaslMechanism : Option String
  deriving BEq

private def snapshot? (state : @& State) : Option StateSnapshot :=
  match state.phase with
  | .running pipe => some {
      cfgUser := state.cfg.user
      cfgDatabase := state.cfg.database
      cfgPassword := state.cfg.password
      cfgParameters := state.cfg.parameters
      cfgRequestedVersion := state.cfg.requestedVersion
      cfgScramNonce := state.cfg.scramNonce
      cfgChannelBinding := state.cfg.channelBinding
      cfgTlsServerEndPoint := state.cfg.tlsServerEndPoint
      current := pipe.current
      queuedData := pipe.queued.data
      queuedHead := pipe.queued.head
      aborted := pipe.aborted
      decodeBuffered := state.decode.buffered
      decodeMessages := state.decode.messages.map fun message =>
        (message.tag, message.payload)
      txStatus := state.txStatus
      params := state.params
      backendKey := state.backendKey
      protocolVersion := state.protocolVersion
      negotiatedSaslMechanism := state.negotiatedSaslMechanism }
  | _ => none

private def pending? (state : @& State) : Option (List OpKind) :=
  match state.phase with
  | .running pipe => some pipe.pending
  | _ => none

private def baseState : State := {
  cfg := {
    user := "machine-prepared-batch-test"
    database := some "test"
    parameters := #[("application_name", "machine-prepared-batch-test")]
    scramNonce := "fixed-test-nonce" }
  phase := .running {} }

private def bytesOfSize (size seed : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity size
  for index in [0:size] do
    out := out.push (UInt8.ofNat (seed + index))
  return out

private def statementName : String :=
  "pgx_" ++ String.ofList (List.replicate 48 's')

private def int8Value (seed : Nat) : ByteArray := bytesOfSize 8 seed

private def textValues : Array ByteArray :=
  #[bytesOfSize 17 41, bytesOfSize 16 79, bytesOfSize 20 113]

private structure Shape where
  label : String
  paramFormats : Array UInt16
  params : Array (Option ByteArray)
  resultFormats : Array UInt16
  bindWireSize : Nat
  deriving Inhabited

private def shapes : Array Shape := #[
  {
    label := "get", paramFormats := #[1]
    params := #[some (int8Value 1)]
    resultFormats := #[1, 1, 0, 0, 1, 0], bindWireSize := 91 },
  {
    label := "list", paramFormats := #[1, 1]
    params := #[some (int8Value 1), some (int8Value 17)]
    resultFormats := #[1, 1, 0, 0, 1, 0], bindWireSize := 105 },
  {
    label := "insert", paramFormats := #[1, 0, 0, 1, 0]
    params := #[some (int8Value 1), some textValues[0]!, some textValues[1]!,
      some (int8Value 17), some textValues[2]!]
    resultFormats := #[1], bindWireSize := 166 },
  {
    label := "update", paramFormats := #[1, 1, 0, 0, 1, 0]
    params := #[some (int8Value 1), some (int8Value 17), some textValues[0]!,
      some textValues[1]!, some (int8Value 33), some textValues[2]!]
    resultFormats := #[], bindWireSize := 178 },
  {
    label := "delete", paramFormats := #[1, 1]
    params := #[some (int8Value 1), some (int8Value 17)]
    resultFormats := #[], bindWireSize := 93 }
]

private def requests (shape : @& Shape) (portal described executed : String := "")
    (maxRows : UInt32 := 0) : Array Request := #[
  .bind portal statementName shape.paramFormats shape.params shape.resultFormats,
  .describePortal described, .execute executed maxRows, .sync]

private def bytes (shape : @& Shape) (portal described executed : String := "")
    (maxRows : UInt32 := 0) : ByteArray :=
  (Frontend.bind portal statementName shape.paramFormats shape.params shape.resultFormats).toOption.get! ++
    Frontend.describePortal described ++ Frontend.execute executed maxRows ++ Frontend.sync

private def expectSuccess (label : String) (state : State) (reqs : Array Request)
    (expected : ByteArray) (expectedPending : List OpKind) : IO Unit := do
  match MachineSubmitBenchmark.submitReference state reqs,
      MachineSubmitBenchmark.submitCandidate state reqs with
  | .ok (referenceState, referenceBytes), .ok (candidateState, candidateBytes) =>
    unless referenceBytes == expected && candidateBytes == expected do
      throw (IO.userError s!"{label}: exact wire differs from expected")
    unless referenceBytes == candidateBytes do
      throw (IO.userError s!"{label}: reference/candidate wire differs")
    unless snapshot? referenceState == snapshot? candidateState do
      throw (IO.userError s!"{label}: complete running-state snapshot differs")
    unless pending? referenceState == some expectedPending &&
        pending? candidateState == some expectedPending do
      throw (IO.userError s!"{label}: pending operations differ")
  | .error reference, .error candidate =>
    throw (IO.userError
      s!"{label}: both rejected: reference={repr reference} candidate={repr candidate}")
  | .error error, .ok _ =>
    throw (IO.userError s!"{label}: reference rejected {repr error}")
  | .ok _, .error error =>
    throw (IO.userError s!"{label}: candidate rejected {repr error}")

private def expectError (label : String) (state : State) (reqs : Array Request)
    (expected : PgError) : IO Unit := do
  match MachineSubmitBenchmark.submitReference state reqs,
      MachineSubmitBenchmark.submitCandidate state reqs with
  | .error reference, .error candidate =>
    unless reference == expected && candidate == expected do
      throw (IO.userError (s!"{label}: wrong first error: " ++
        s!"reference={repr reference} candidate={repr candidate}"))
  | .ok _, .ok _ => throw (IO.userError s!"{label}: both unexpectedly accepted")
  | .error error, .ok _ =>
    throw (IO.userError s!"{label}: candidate accepted after {repr error}")
  | .ok _, .error error =>
    throw (IO.userError s!"{label}: candidate alone rejected {repr error}")

private def expectUtf8Success (label : String) (state : State)
    (shape : @& Shape) (expectedPending : List OpKind) : IO Unit := do
  let encoded := Frontend.EncodedUtf8.ofString statementName
  match submitUnnamedPrepared state statementName shape.paramFormats shape.params
      shape.resultFormats,
      submitUnnamedPreparedUtf8 state encoded shape.paramFormats shape.params
        shape.resultFormats with
  | .ok (referenceState, referenceBytes), .ok (candidateState, candidateBytes) =>
    unless referenceBytes == candidateBytes && candidateBytes == bytes shape do
      throw (IO.userError s!"{label}: cached-name wire differs")
    unless snapshot? referenceState == snapshot? candidateState do
      throw (IO.userError s!"{label}: cached-name machine state differs")
    unless pending? referenceState == some expectedPending &&
        pending? candidateState == some expectedPending do
      throw (IO.userError s!"{label}: cached-name pending operations differ")
  | .error reference, .error candidate =>
    throw (IO.userError (s!"{label}: both cached-name submissions rejected: " ++
      s!"{repr reference}; {repr candidate}"))
  | .error error, .ok _ =>
    throw (IO.userError s!"{label}: cached-name path alone accepted after {repr error}")
  | .ok _, .error error =>
    throw (IO.userError s!"{label}: cached-name path rejected {repr error}")

private def expectUtf8Error (label : String) (state : State) (shape : @& Shape)
    (expected : PgError) : IO Unit := do
  let encoded := Frontend.EncodedUtf8.ofString statementName
  match submitUnnamedPrepared state statementName shape.paramFormats shape.params
      shape.resultFormats,
      submitUnnamedPreparedUtf8 state encoded shape.paramFormats shape.params
        shape.resultFormats with
  | .error reference, .error candidate =>
    unless reference == expected && candidate == expected do
      throw (IO.userError (s!"{label}: cached-name rejection differs: " ++
        s!"{repr reference}; {repr candidate}"))
  | .ok _, .ok _ => throw (IO.userError s!"{label}: both paths unexpectedly accepted")
  | .error error, .ok _ =>
    throw (IO.userError s!"{label}: cached-name path alone accepted after {repr error}")
  | .ok _, .error error =>
    throw (IO.userError s!"{label}: cached-name path alone rejected {repr error}")

def main : IO Unit := do
  for shape in shapes do
    let expected := bytes shape
    unless expected.size == shape.bindWireSize + 22 do
      throw (IO.userError s!"{shape.label}: generated Acme wire size changed")
    expectSuccess shape.label baseState (requests shape) expected
      [.bind, .describePortal, .execute, .sync]
    expectUtf8Success s!"cached-{shape.label}" baseState shape
      [.bind, .describePortal, .execute, .sync]

  let shape := shapes[0]!
  expectSuccess "named-portals" baseState
    (requests shape "portal" "portal" "portal")
    (bytes shape "portal" "portal" "portal")
    [.bind, .describePortal, .execute, .sync]
  expectSuccess "named-describe-only" baseState
    (requests shape "" "portal" "") (bytes shape "" "portal" "")
    [.bind, .describePortal, .execute, .sync]
  expectSuccess "named-execute-only" baseState
    (requests shape "" "" "portal") (bytes shape "" "" "portal")
    [.bind, .describePortal, .execute, .sync]
  expectSuccess "nonzero-max-rows" baseState
    (requests shape "" "" "" 17) (bytes shape "" "" "" 17)
    [.bind, .describePortal, .execute, .sync]
  let canonical := requests shape
  let canonicalBytes := bytes shape
  expectSuccess "missing-sync" baseState (canonical.extract 0 3)
    (canonicalBytes.extract 0 (canonicalBytes.size - 5))
    [.bind, .describePortal, .execute]
  expectSuccess "extra-flush" baseState (canonical.push .flush)
    (canonicalBytes ++ Frontend.flush) [.bind, .describePortal, .execute, .sync]
  expectSuccess "reordered" baseState #[
      .describePortal "",
      .bind "" statementName shape.paramFormats shape.params shape.resultFormats,
      .execute "" 0, .sync]
    (Frontend.describePortal "" ++
      (Frontend.bind "" statementName shape.paramFormats shape.params shape.resultFormats).toOption.get! ++
      Frontend.execute "" 0 ++ Frontend.sync)
    [.describePortal, .bind, .execute, .sync]
  expectSuccess "simple-query" baseState #[.simpleQuery "SELECT 1"]
    (encodeQuery "SELECT 1") [.simpleQuery]

  let busy : State := {
    baseState with phase := .running {
      current := some { kind := .simpleQuery, progress := .rows (some 1) } } }
  expectSuccess "canonical-behind-current" busy canonical canonicalBytes
    [.simpleQuery, .bind, .describePortal, .execute, .sync]
  expectUtf8Success "cached-behind-current" busy shape
    [.simpleQuery, .bind, .describePortal, .execute, .sync]
  let copyDone : State := {
    baseState with phase := .running {
      current := some {
        kind := .execute
        progress := .copyIn { binary := false, columnFormats := #[1] } true } } }
  expectSuccess "canonical-after-copy-done" copyDone canonical canonicalBytes
    [.execute, .bind, .describePortal, .execute, .sync]
  expectUtf8Success "cached-after-copy-done" copyDone shape
    [.execute, .bind, .describePortal, .execute, .sync]

  let deadPrefix : State := {
    baseState with phase := .running {
      current := some { kind := .simpleQuery }
      queued := (CursorQueue.ofArray #[.parse, .bind]).popFront } }
  expectSuccess "canonical-with-dead-prefix" deadPrefix canonical canonicalBytes
    [.simpleQuery, .bind, .bind, .describePortal, .execute, .sync]
  expectUtf8Success "cached-with-dead-prefix" deadPrefix shape
    [.simpleQuery, .bind, .bind, .describePortal, .execute, .sync]

  expectError "first-error" baseState
    #[.copyDone, .describePortal "", .execute "" 0, .sync]
    (.rejectedInvalid "no COPY IN in progress")
  expectError "late-error" baseState #[
      .bind "" statementName, .describePortal "", .execute "" 0,
      .copyDone]
    (.rejectedInvalid "no COPY IN in progress")
  expectError "closed" { baseState with phase := .closed } canonical
    (.rejectedInvalid "connection closed")
  expectUtf8Error "cached-closed" { baseState with phase := .closed } shape
    (.rejectedInvalid "connection closed")
  expectError "startup" { baseState with phase := .startup .awaitingRequest } canonical
    (.rejectedInvalid "connection still starting up")
  expectUtf8Error "cached-startup"
    { baseState with phase := .startup .awaitingRequest } shape
    (.rejectedInvalid "connection still starting up")
  expectError "aborted" { baseState with phase := .running { aborted := true } }
    canonical .rejectedAborted
  expectUtf8Error "cached-aborted"
    { baseState with phase := .running { aborted := true } } shape .rejectedAborted
  let copyReceiving : State := {
    baseState with phase := .running {
      current := some {
        kind := .execute
        progress := .copyIn { binary := true, columnFormats := #[1] } false } } }
  expectError "copy-in-receiving" copyReceiving canonical
    (.rejectedInvalid "COPY IN in progress")
  expectUtf8Error "cached-copy-in-receiving" copyReceiving shape
    (.rejectedInvalid "COPY IN in progress")

  IO.println <|
    "machine prepared-batch differential tests pass: acme=5 param_shapes=1/2/5/6 " ++
      "nonmatching=8 admitted_states=3 errors=6 wire=exact state=exact first_error=exact"
