import Pg.Connection

/-!
Focused differential for direct unnamed-prepared admission.  The reference
constructs and validates the four-request array inside each call, uses the
production PG-22 array-submission seam, and routes generically; the candidate
is the production scalar machine/routing composite.  Successes are
compared over complete running-machine snapshots, exact wire bytes, and the
physical routing queue (backing array plus dead-prefix cursor).  Rejections
are compared at the exact `PgError` constructor and payload.
-/

open Pg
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

private structure RoutingSnapshot where
  data : Array TaggedOp
  head : Nat
  deriving BEq

private def routingSnapshot (routing : @& CursorQueue TaggedOp) : RoutingSnapshot :=
  { data := routing.data, head := routing.head }

private def pending? (state : @& State) : Option (List OpKind) :=
  match state.phase with
  | .running pipe => some pipe.pending
  | _ => none

private def baseState : State := {
  cfg := {
    user := "prepared-admission-test"
    database := some "test"
    parameters := #[("application_name", "prepared-admission-test")]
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

private def expectedWire (shape : @& Shape) : ByteArray :=
  (Frontend.bind "" statementName shape.paramFormats shape.params shape.resultFormats).toOption.get! ++
    Frontend.describePortal "" ++ Frontend.execute "" 0 ++ Frontend.sync

private def appendExpectedRouting (routing : CursorQueue TaggedOp) (owner : OwnerId) :
    CursorQueue TaggedOp :=
  let routing := routing.push { owner, kind := .bind }
  let routing := routing.push { owner, kind := .describePortal }
  let routing := routing.push { owner, kind := .execute }
  routing.push { owner, kind := .sync }

private def expectSuccess (label : String) (state : State)
    (routing : CursorQueue TaggedOp) (owner : OwnerId) (shape : @& Shape)
    (expectedPending : List OpKind) : IO Unit := do
  let reference := PreparedAdmissionBenchmark.reference state routing owner statementName
    shape.paramFormats shape.params shape.resultFormats
  let candidate := PreparedAdmissionBenchmark.candidate state routing owner statementName
    shape.paramFormats shape.params shape.resultFormats
  let cached := PreparedAdmissionBenchmark.candidateUtf8 state routing owner
    (Frontend.EncodedUtf8.ofString statementName) shape.paramFormats shape.params
    shape.resultFormats
  match reference, candidate, cached with
  | .ok reference, .ok candidate, .ok cached =>
    let expected := expectedWire shape
    unless reference.wire == expected && candidate.wire == expected &&
        cached.wire == expected do
      throw (IO.userError s!"{label}: exact wire differs from expected")
    unless reference.wire == candidate.wire && candidate.wire == cached.wire do
      throw (IO.userError s!"{label}: reference/candidate wire differs")
    unless snapshot? reference.machine == snapshot? candidate.machine &&
        snapshot? candidate.machine == snapshot? cached.machine do
      throw (IO.userError s!"{label}: complete running-state snapshot differs")
    unless pending? reference.machine == some expectedPending &&
        pending? candidate.machine == some expectedPending &&
        pending? cached.machine == some expectedPending do
      throw (IO.userError s!"{label}: pending operations differ")
    let expectedRouting := routingSnapshot (appendExpectedRouting routing owner)
    unless routingSnapshot reference.routing == expectedRouting &&
        routingSnapshot candidate.routing == expectedRouting &&
        routingSnapshot cached.routing == expectedRouting do
      throw (IO.userError s!"{label}: physical routing queue differs")
  | .error reference, .error candidate, .error cached =>
    throw (IO.userError
      s!"{label}: all rejected: {reference}; {candidate}; {cached}")
  | _, _, _ =>
    throw (IO.userError s!"{label}: String/cached-name success shapes differ")

private def expectError (label : String) (state : State)
    (routing : CursorQueue TaggedOp) (owner : OwnerId) (shape : @& Shape)
    (expected : PgError) : IO Unit := do
  let reference := PreparedAdmissionBenchmark.reference state routing owner statementName
    shape.paramFormats shape.params shape.resultFormats
  let candidate := PreparedAdmissionBenchmark.candidate state routing owner statementName
    shape.paramFormats shape.params shape.resultFormats
  let cached := PreparedAdmissionBenchmark.candidateUtf8 state routing owner
    (Frontend.EncodedUtf8.ofString statementName) shape.paramFormats shape.params
    shape.resultFormats
  match reference, candidate, cached with
  | .error (.rejected reference), .error (.rejected candidate),
      .error (.rejected cached) =>
    unless reference == expected && candidate == expected && cached == expected do
      throw (IO.userError (s!"{label}: wrong exact rejection: " ++
        s!"reference={repr reference} candidate={repr candidate} " ++
        s!"cached={repr cached}"))
  | _, _, _ =>
    throw (IO.userError s!"{label}: String/cached-name rejection shapes differ")

def main : IO Unit := do
  let owner : OwnerId := 41
  for shape in shapes do
    let expected := expectedWire shape
    unless expected.size == shape.bindWireSize + 22 do
      throw (IO.userError s!"{shape.label}: generated Acme wire size changed")
    expectSuccess shape.label baseState {} owner shape
      [.bind, .describePortal, .execute, .sync]

  let shape := shapes[0]!
  let busy : State := {
    baseState with phase := .running {
      current := some { kind := .simpleQuery, progress := .rows (some 1) } } }
  expectSuccess "behind-current" busy {} owner shape
    [.simpleQuery, .bind, .describePortal, .execute, .sync]

  let copyDone : State := {
    baseState with phase := .running {
      current := some {
        kind := .execute
        progress := .copyIn { binary := false, columnFormats := #[1] } true } } }
  expectSuccess "after-copy-done" copyDone {} owner shape
    [.execute, .bind, .describePortal, .execute, .sync]

  let machineDeadPrefix : State := {
    baseState with phase := .running {
      current := some { kind := .simpleQuery }
      queued := (CursorQueue.ofArray #[.parse, .bind]).popFront } }
  let routingDeadPrefix := (CursorQueue.ofArray #[
    ({ owner := 7, kind := .parse } : TaggedOp),
    ({ owner := 8, kind := .bind } : TaggedOp)]).popFront
  unless routingDeadPrefix.head == 1 do
    throw (IO.userError "routing dead-prefix fixture was compacted unexpectedly")
  expectSuccess "machine-and-routing-dead-prefix" machineDeadPrefix routingDeadPrefix
    owner shape [.simpleQuery, .bind, .bind, .describePortal, .execute, .sync]

  expectError "closed" { baseState with phase := .closed } {} owner shape
    (.rejectedInvalid "connection closed")
  expectError "startup" { baseState with phase := .startup .awaitingRequest } {} owner shape
    (.rejectedInvalid "connection still starting up")
  expectError "aborted" { baseState with phase := .running { aborted := true } }
    {} owner shape .rejectedAborted
  let copyReceiving : State := {
    baseState with phase := .running {
      current := some {
        kind := .execute
        progress := .copyIn { binary := true, columnFormats := #[1] } false } } }
  expectError "copy-in-receiving" copyReceiving {} owner shape
    (.rejectedInvalid "COPY IN in progress")

  IO.println <|
    "prepared-admission differential tests pass: acme=5 admitted_states=3 " ++
      "errors=4 machine=exact wire=exact routing_physical=exact"
