import Pg.Connection

/-!
# PostgreSQL direct prepared-admission benchmark

Pure composite benchmark extending PG-23.  The reference constructs and validates
the exact four-request array inside every call, submits it through the
production PG-22 array seam, and scans it for routing.  The String candidate
calls the scalar production machine/routing path, while the cached candidate
uses the same path with plan-time statement-name bytes.  All three timed
wrappers are noinline and have the same arguments, loop, and result digest.

Before timing, all five generated Acme shapes plus admitted dead-prefix/busy
controls and exact rejection cases are compared over complete machine state,
wire bytes, physical routing storage, and errors.

Example:

```
bazel run -c opt //Integration:prepared_admission_bench -- \
  cached get 1000000 1000
```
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
  cfgChannelBinding : ChannelBindingMode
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

private structure Fixture where
  label : String
  paramFormats : Array UInt16
  params : Array (Option ByteArray)
  resultFormats : Array UInt16
  bindWireSize : Nat
  deriving Inhabited

private def initialState : State := {
  cfg := {
    user := "prepared-admission-benchmark"
    database := some "benchmark"
    parameters := #[("application_name", "prepared-admission-benchmark")]
    scramNonce := "fixed-benchmark-nonce" }
  phase := .running {} }

private def statementName : String :=
  "pgx_" ++ String.ofList (List.replicate 48 's')

private def statementNameUtf8 : Frontend.EncodedUtf8 statementName :=
  Frontend.EncodedUtf8.ofString statementName

private def benchmarkOwner : OwnerId := 41

private def bytesOfSize (size seed : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity size
  for index in [0:size] do
    out := out.push (UInt8.ofNat (seed + index))
  return out

private def int8Value (seed : Nat) : ByteArray := bytesOfSize 8 seed

private def textValues : Array ByteArray :=
  #[bytesOfSize 17 41, bytesOfSize 16 79, bytesOfSize 20 113]

private def fixture? (name : String) : Option Fixture :=
  match name with
  | "get" => some {
      label := name, paramFormats := #[1]
      params := #[some (int8Value 1)]
      resultFormats := #[1, 1, 0, 0, 1, 0], bindWireSize := 91 }
  | "list" => some {
      label := name, paramFormats := #[1, 1]
      params := #[some (int8Value 1), some (int8Value 17)]
      resultFormats := #[1, 1, 0, 0, 1, 0], bindWireSize := 105 }
  | "insert" => some {
      label := name, paramFormats := #[1, 0, 0, 1, 0]
      params := #[some (int8Value 1), some textValues[0]!, some textValues[1]!,
        some (int8Value 17), some textValues[2]!]
      resultFormats := #[1], bindWireSize := 166 }
  | "update" => some {
      label := name, paramFormats := #[1, 1, 0, 0, 1, 0]
      params := #[some (int8Value 1), some (int8Value 17), some textValues[0]!,
        some textValues[1]!, some (int8Value 33), some textValues[2]!]
      resultFormats := #[], bindWireSize := 178 }
  | "delete" => some {
      label := name, paramFormats := #[1, 1]
      params := #[some (int8Value 1), some (int8Value 17)]
      resultFormats := #[], bindWireSize := 93 }
  | _ => none

private def acmeFixtureNames : Array String :=
  #["get", "list", "insert", "update", "delete"]

private def expectedWire (fixture : @& Fixture) : ByteArray :=
  (Frontend.bind "" statementName fixture.paramFormats fixture.params
      fixture.resultFormats).toOption.get! ++
    Frontend.describePortal "" ++ Frontend.execute "" 0 ++ Frontend.sync

private def appendExpectedRouting (routing : CursorQueue TaggedOp) (owner : OwnerId) :
    CursorQueue TaggedOp :=
  let routing := routing.push { owner, kind := .bind }
  let routing := routing.push { owner, kind := .describePortal }
  let routing := routing.push { owner, kind := .execute }
  routing.push { owner, kind := .sync }

@[noinline] private def preparedReference (state : State)
    (routing : CursorQueue TaggedOp) (owner : OwnerId) (fixture : @& Fixture) :
    Except Error PreparedAdmissionBenchmark.Result :=
  PreparedAdmissionBenchmark.reference state routing owner statementName
    fixture.paramFormats fixture.params fixture.resultFormats

@[noinline] private def preparedCandidate (state : State)
    (routing : CursorQueue TaggedOp) (owner : OwnerId) (fixture : @& Fixture) :
    Except Error PreparedAdmissionBenchmark.Result :=
  PreparedAdmissionBenchmark.candidate state routing owner statementName
    fixture.paramFormats fixture.params fixture.resultFormats

@[noinline] private def preparedCached (state : State)
    (routing : CursorQueue TaggedOp) (owner : OwnerId) (fixture : @& Fixture) :
    Except Error PreparedAdmissionBenchmark.Result :=
  PreparedAdmissionBenchmark.candidateUtf8 state routing owner statementNameUtf8
    fixture.paramFormats fixture.params fixture.resultFormats

private def validateSuccess (label : String) (state : State)
    (routing : CursorQueue TaggedOp) (fixture : @& Fixture) : IO Unit := do
  match preparedReference state routing benchmarkOwner fixture,
      preparedCandidate state routing benchmarkOwner fixture,
      preparedCached state routing benchmarkOwner fixture with
  | .ok reference, .ok candidate, .ok cached =>
    let expected := expectedWire fixture
    unless reference.wire == expected && candidate.wire == expected &&
        cached.wire == expected && reference.wire == candidate.wire &&
        candidate.wire == cached.wire do
      throw (IO.userError s!"{label}: exact wire differs")
    unless snapshot? reference.machine == snapshot? candidate.machine &&
        snapshot? candidate.machine == snapshot? cached.machine do
      throw (IO.userError s!"{label}: complete machine state differs")
    let expectedRouting := routingSnapshot
      (appendExpectedRouting routing benchmarkOwner)
    unless routingSnapshot reference.routing == expectedRouting &&
        routingSnapshot candidate.routing == expectedRouting &&
        routingSnapshot cached.routing == expectedRouting do
      throw (IO.userError s!"{label}: physical routing queue differs")
    unless expected.size == fixture.bindWireSize + 22 do
      throw (IO.userError s!"{label}: generated Acme wire size changed")
  | .error reference, .error candidate, .error cached =>
    throw (IO.userError
      s!"{label}: all rejected: {reference}; {candidate}; {cached}")
  | _, _, _ =>
    throw (IO.userError s!"{label}: reference/String/cached success shapes differ")

private def validateError (label : String) (state : State) (fixture : @& Fixture)
    (expected : PgError) : IO Unit := do
  match preparedReference state {} benchmarkOwner fixture,
      preparedCandidate state {} benchmarkOwner fixture,
      preparedCached state {} benchmarkOwner fixture with
  | .error (.rejected reference), .error (.rejected candidate),
      .error (.rejected cached) =>
    unless reference == expected && candidate == expected && cached == expected do
      throw (IO.userError (s!"{label}: exact errors differ: " ++
        s!"reference={repr reference} candidate={repr candidate} " ++
        s!"cached={repr cached}"))
  | _, _, _ =>
    throw (IO.userError s!"{label}: reference/String/cached error shapes differ")

private def kindCode : OpKind → UInt64
  | .parse => 1
  | .bind => 2
  | .describeStatement => 3
  | .describePortal => 4
  | .close => 5
  | .execute => 6
  | .sync => 7
  | .simpleQuery => 8

@[inline] private def wireDigest (bytes : @& ByteArray) : UInt64 := Id.run do
  let mut digest := UInt64.ofNat bytes.size + 1469598103934665603
  for byte in bytes do
    digest := digest * 1099511628211 + UInt64.ofNat byte.toNat + 1
  return digest

@[inline] private def resultDigest :
    Except Error PreparedAdmissionBenchmark.Result → UInt64
  | .error (.rejected .rejectedAborted) => 17
  | .error (.rejected _) => 19
  | .error _ => 23
  | .ok result => Id.run do
    let mut digest := wireDigest result.wire
    match result.machine.phase with
    | .running pipe =>
      digest := digest * 257 + UInt64.ofNat pipe.queued.head
      digest := digest * 257 + if pipe.aborted then 1 else 0
      match pipe.current with
      | some current => digest := digest * 257 + kindCode current.kind
      | none => digest := digest * 257
      for kind in pipe.queued.data do
        digest := digest * 257 + kindCode kind
    | .startup _ => digest := digest * 257 + 251
    | .closed => digest := digest * 257 + 252
    digest := digest * 257 + UInt64.ofNat result.routing.head
    for tagged in result.routing.data do
      digest := digest * 257 + UInt64.ofNat tagged.owner * 17 + kindCode tagged.kind
    return digest

@[noinline] private def runReference (fixture : @& Fixture)
    (iterations : Nat) : UInt64 := Id.run do
  let mut checksum : UInt64 := 0
  for _ in [0:iterations] do
    checksum := checksum + resultDigest
      (preparedReference initialState {} benchmarkOwner fixture)
  return checksum

@[noinline] private def runCandidate (fixture : @& Fixture)
    (iterations : Nat) : UInt64 := Id.run do
  let mut checksum : UInt64 := 0
  for _ in [0:iterations] do
    checksum := checksum + resultDigest
      (preparedCandidate initialState {} benchmarkOwner fixture)
  return checksum

@[noinline] private def runCached (fixture : @& Fixture)
    (iterations : Nat) : UInt64 := Id.run do
  let mut checksum : UInt64 := 0
  for _ in [0:iterations] do
    checksum := checksum + resultDigest
      (preparedCached initialState {} benchmarkOwner fixture)
  return checksum

private def parseNatural (label value : String) : IO Nat := do
  let some parsed := value.toNat?
    | throw (IO.userError s!"{label} must be a nonnegative decimal integer")
  pure parsed

def main (args : List String) : IO Unit := do
  let (mode, fixtureName, iterations, warmup) ← match args with
    | [mode, fixtureName, iterations, warmup] =>
      pure (mode, fixtureName,
        ← parseNatural "iterations" iterations,
        ← parseNatural "warmup" warmup)
    | _ => throw (IO.userError <|
        "usage: prepared_admission_bench (reference|candidate|cached) " ++
          "(get|list|insert|update|delete) iterations warmup")
  unless mode == "reference" || mode == "candidate" || mode == "cached" do
    throw (IO.userError "mode must be reference, candidate, or cached")

  for name in acmeFixtureNames do
    let some fixture := fixture? name
      | throw (IO.userError s!"internal fixture {name} is missing")
    validateSuccess name initialState {} fixture
  let some control := fixture? "get"
    | throw (IO.userError "internal get fixture is missing")
  let busy : State := {
    initialState with phase := .running {
      current := some { kind := .simpleQuery, progress := .rows (some 1) } } }
  validateSuccess "behind-current" busy {} control
  let deadState : State := {
    initialState with phase := .running {
      current := some { kind := .simpleQuery }
      queued := (CursorQueue.ofArray #[.parse, .bind]).popFront } }
  let deadRouting := (CursorQueue.ofArray #[
    ({ owner := 7, kind := .parse } : TaggedOp),
    ({ owner := 8, kind := .bind } : TaggedOp)]).popFront
  validateSuccess "physical-dead-prefix" deadState deadRouting control
  validateError "closed" { initialState with phase := .closed } control
    (.rejectedInvalid "connection closed")
  validateError "startup" { initialState with phase := .startup .awaitingRequest } control
    (.rejectedInvalid "connection still starting up")
  validateError "aborted" { initialState with phase := .running { aborted := true } }
    control .rejectedAborted
  let copyReceiving : State := {
    initialState with phase := .running {
      current := some {
        kind := .execute
        progress := .copyIn { binary := true, columnFormats := #[1] } false } } }
  validateError "copy-in-receiving" copyReceiving control
    (.rejectedInvalid "COPY IN in progress")

  let some fixture := fixture? fixtureName
    | throw (IO.userError "fixture must be get, list, insert, update, or delete")
  let digest := resultDigest
    (preparedCandidate initialState {} benchmarkOwner fixture)
  let warmupChecksum := match mode with
    | "reference" => runReference fixture warmup
    | "candidate" => runCandidate fixture warmup
    | _ => runCached fixture warmup
  unless warmupChecksum == digest * UInt64.ofNat warmup do
    throw (IO.userError s!"{fixture.label}: warmup checksum mismatch")
  let checksum := match mode with
    | "reference" => runReference fixture iterations
    | "candidate" => runCandidate fixture iterations
    | _ => runCached fixture iterations
  unless checksum == digest * UInt64.ofNat iterations do
    throw (IO.userError s!"{fixture.label}: timed checksum mismatch")
  IO.println <| s!"benchmark=postgres_prepared_admission_v2 mode={mode} " ++
    s!"fixture={fixture.label} params_per_bind={fixture.params.size} " ++
    s!"wire_bytes_per_iteration={fixture.bindWireSize + 22} " ++
    s!"iterations={iterations} warmup={warmup} checksum={checksum}"
  IO.println <|
    "prepared_admission_validation=pass acme_shapes=5 admitted_controls=2 " ++
      "error_shapes=4 machine=exact wire=exact routing_physical=exact errors=exact " ++
      "string_cached=exact"
