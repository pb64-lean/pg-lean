import Pg.Protocol.Machine

/-!
# PostgreSQL machine batch-submission benchmark

Focused differential and counter harness for the `Machine.submitAll` bridge.
The reference is the PG18 production implementation: submit directly from
the request array and append every encoded message to the accumulator.  The
candidate reuses the first nonempty encoded output as that accumulator.

Every invocation first checks exact wire bytes and a complete computational
snapshot of the resulting running state for empty, one-, two-, three-, and
four-request batches.  It also checks the exact rejection for a failure at
the first request and after three accepted requests.  Only `simple` and
`extended` are benchmark fixtures.  Their request arrays and parameter bytes
are built before warmup; the repeated loop is pure and performs no IO task
work.

Example:

```
bazel run -c opt //Integration:machine_submit_bench -- \
  candidate extended 1000000 1000
```
-/

open Pg
open Pg.Protocol
open Pg.Protocol.Machine

private def submitArrayReference (s : State) (reqs : @& Array Request)
    (index : Nat) (out : ByteArray) : Except PgError (State × ByteArray) :=
  if h : index < reqs.size then
    match Machine.submit s reqs[index] with
    | .error error => .error error
    | .ok (next, bytes) =>
        submitArrayReference next reqs (index + 1) (out ++ bytes)
  else
    pure (s, out)
termination_by reqs.size - index
decreasing_by omega

/-- The exact PG18 implementation of `submitAll`, immediately before the
first-output reuse optimization. -/
@[noinline] private def submitReference (s : State) (reqs : @& Array Request) :
    Except PgError (State × ByteArray) :=
  submitArrayReference s reqs 0 ByteArray.empty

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

/-- All computational fields of a running `State`, including the physical
cursor queue representation.  Proof fields in `CursorQueue` are irrelevant
by proof irrelevance. -/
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

private structure Fixture where
  label : String
  state : State
  requests : Array Request
  expectedBytes : ByteArray
  expectedPending : List OpKind

private def initialState : State := {
  cfg := {
    user := "machine-submit-benchmark"
    database := some "benchmark"
    parameters := #[("application_name", "machine-submit-benchmark")]
    scramNonce := "fixed-benchmark-nonce" }
  phase := .running {} }

private def fixture? (name : String) : Option Fixture :=
  match name with
  | "empty" => some {
      label := name
      state := initialState
      requests := #[]
      expectedBytes := ByteArray.empty
      expectedPending := [] }
  | "simple" =>
    let sql := "SELECT 1"
    some {
      label := name
      state := initialState
      requests := #[.simpleQuery sql]
      expectedBytes := encodeQuery sql
      expectedPending := [.simpleQuery] }
  | "close" =>
    let statement := "machine_submit_statement"
    some {
      label := name
      state := initialState
      requests := #[.closeStatement statement, .sync]
      expectedBytes := Frontend.closeStatement statement ++ Frontend.sync
      expectedPending := [.close, .sync] }
  | "prepare" =>
    let statement := "machine_submit_statement"
    let sql := "SELECT $1::int8"
    let oids : Array UInt32 := #[20]
    some {
      label := name
      state := initialState
      requests := #[
        .parse statement sql oids,
        .describeStatement statement,
        .sync]
      expectedBytes :=
        Frontend.parse statement sql oids ++
          Frontend.describeStatement statement ++ Frontend.sync
      expectedPending := [.parse, .describeStatement, .sync] }
  | "extended" =>
    let portal := "machine_submit_portal"
    let statement := "machine_submit_statement"
    let formats : Array UInt16 := #[1]
    let values : Array (Option ByteArray) := #[some "42".toUTF8]
    let resultFormats : Array UInt16 := #[1]
    some {
      label := name
      state := initialState
      requests := #[
        .bind portal statement formats values resultFormats,
        .describePortal portal,
        .execute portal 0,
        .sync]
      expectedBytes :=
        Frontend.bind portal statement formats values resultFormats ++
          Frontend.describePortal portal ++ Frontend.execute portal 0 ++ Frontend.sync
      expectedPending := [.bind, .describePortal, .execute, .sync] }
  | _ => none

private structure ErrorFixture where
  label : String
  requests : Array Request
  expected : PgError

private def errorFixtures : Array ErrorFixture := #[
  {
    label := "first-error"
    requests := #[.copyDone, .simpleQuery "must not be submitted"]
    expected := .rejectedInvalid "no COPY IN in progress" },
  {
    label := "late-error"
    requests := #[
      .bind "machine_submit_portal" "machine_submit_statement",
      .describePortal "machine_submit_portal",
      .execute "machine_submit_portal" 0,
      .copyDone,
      .simpleQuery "must not be submitted"]
    expected := .rejectedInvalid "no COPY IN in progress" }
]

private def validateSuccess (fixture : @& Fixture) : IO UInt64 := do
  match submitReference fixture.state fixture.requests,
      MachineSubmitBenchmark.submitCandidate fixture.state fixture.requests with
  | .ok (referenceState, referenceBytes), .ok (candidateState, candidateBytes) =>
    unless referenceBytes == fixture.expectedBytes do
      throw (IO.userError s!"{fixture.label}: reference wire bytes differ from expected")
    unless candidateBytes == fixture.expectedBytes do
      throw (IO.userError s!"{fixture.label}: candidate wire bytes differ from expected")
    unless referenceBytes == candidateBytes do
      throw (IO.userError s!"{fixture.label}: reference/candidate wire bytes differ")
    unless snapshot? referenceState == snapshot? candidateState do
      throw (IO.userError s!"{fixture.label}: reference/candidate states differ")
    unless pending? referenceState == some fixture.expectedPending do
      throw (IO.userError s!"{fixture.label}: reference pending operations differ from expected")
    unless pending? candidateState == some fixture.expectedPending do
      throw (IO.userError s!"{fixture.label}: candidate pending operations differ from expected")
    pure (UInt64.ofNat referenceBytes.size)
  | .error reference, .error candidate =>
    throw (IO.userError (s!"{fixture.label}: both implementations rejected: " ++
      s!"reference={repr reference} candidate={repr candidate}"))
  | .error error, .ok _ =>
    throw (IO.userError s!"{fixture.label}: reference rejected {repr error}, candidate accepted")
  | .ok _, .error error =>
    throw (IO.userError s!"{fixture.label}: candidate rejected {repr error}, reference accepted")

private def validateError (fixture : @& ErrorFixture) : IO Unit := do
  match submitReference initialState fixture.requests,
      MachineSubmitBenchmark.submitCandidate initialState fixture.requests with
  | .error reference, .error candidate =>
    unless reference == fixture.expected do
      throw (IO.userError (s!"{fixture.label}: reference returned {repr reference}; " ++
        s!"expected {repr fixture.expected}"))
    unless candidate == fixture.expected do
      throw (IO.userError (s!"{fixture.label}: candidate returned {repr candidate}; " ++
        s!"expected {repr fixture.expected}"))
    unless reference == candidate do
      throw (IO.userError s!"{fixture.label}: reference/candidate errors differ")
  | .ok _, .ok _ =>
    throw (IO.userError s!"{fixture.label}: both implementations unexpectedly accepted")
  | .error error, .ok _ =>
    throw (IO.userError s!"{fixture.label}: reference rejected {repr error}, candidate accepted")
  | .ok _, .error error =>
    throw (IO.userError s!"{fixture.label}: candidate rejected {repr error}, reference accepted")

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

/-- Constant-space digest of the complete wire output and physical pipeline
queue.  Exact byte/state equality is checked before timing; retaining this
projection in every iteration prevents the pure submission result from being
dead while adding no list bridge of its own. -/
@[inline] private def resultDigest : Except PgError (State × ByteArray) → UInt64
  | .error _ => 0
  | .ok (state, bytes) => Id.run do
    let mut digest := wireDigest bytes
    match state.phase with
    | .running pipe =>
      digest := digest * 257 + UInt64.ofNat pipe.queued.head
      digest := digest * 257 + if pipe.aborted then 1 else 0
      match pipe.current with
      | some current => digest := digest * 257 + kindCode current.kind
      | none => digest := digest * 257
      for kind in pipe.queued.data do
        digest := digest * 257 + kindCode kind
      return digest
    | .startup _ => return digest * 257 + 251
    | .closed => return digest * 257 + 252

private inductive Mode where
  | reference
  | candidate

@[noinline] private def runIterations (mode : Mode) (fixture : @& Fixture)
    (iterations : Nat) : UInt64 := Id.run do
  let mut checksum : UInt64 := 0
  for _ in [0:iterations] do
    let result := match mode with
      | .reference => submitReference fixture.state fixture.requests
      | .candidate =>
        MachineSubmitBenchmark.submitCandidate fixture.state fixture.requests
    checksum := checksum + resultDigest result
  return checksum

private def parsePositive (label value : String) : IO Nat := do
  let some parsed := value.toNat?
    | throw (IO.userError s!"{label} must be a positive decimal integer")
  unless parsed > 0 do
    throw (IO.userError s!"{label} must be positive")
  pure parsed

private def parseNatural (label value : String) : IO Nat := do
  let some parsed := value.toNat?
    | throw (IO.userError s!"{label} must be a nonnegative decimal integer")
  pure parsed

def main (args : List String) : IO Unit := do
  let (modeName, fixtureName, iterations, warmup) ← match args with
    | [mode, fixture, iterations, warmup] =>
      pure (mode, fixture,
        ← parsePositive "iterations" iterations,
        ← parseNatural "warmup" warmup)
    | _ => throw (IO.userError <|
        "usage: machine_submit_bench (reference|candidate) " ++
          "(simple|extended) iterations warmup")
  let mode ← match modeName with
    | "reference" => pure Mode.reference
    | "candidate" => pure Mode.candidate
    | _ => throw (IO.userError "mode must be reference or candidate")
  unless fixtureName == "simple" || fixtureName == "extended" do
    throw (IO.userError "fixture must be simple or extended")

  for name in ["empty", "simple", "close", "prepare", "extended"] do
    let some fixture := fixture? name
      | throw (IO.userError s!"internal fixture {name} is missing")
    discard <| validateSuccess fixture
  for fixture in errorFixtures do
    validateError fixture

  let some fixture := fixture? fixtureName
    | throw (IO.userError "selected fixture is missing")
  let digest := resultDigest
    (MachineSubmitBenchmark.submitCandidate fixture.state fixture.requests)
  unless digest != 0 do
    throw (IO.userError s!"{fixture.label}: selected fixture digest is zero")
  let warmupChecksum := runIterations mode fixture warmup
  unless warmupChecksum == digest * UInt64.ofNat warmup do
    throw (IO.userError s!"{fixture.label}: warmup checksum mismatch")
  let checksum := runIterations mode fixture iterations
  let expected := digest * UInt64.ofNat iterations
  unless checksum == expected do
    throw (IO.userError s!"checksum {checksum} != expected {expected}")
  IO.println <| s!"benchmark=postgres_machine_submit_first_reuse_v2 mode={modeName} " ++
    s!"fixture={fixture.label} requests_per_iteration={fixture.requests.size} " ++
    s!"wire_bytes_per_iteration={fixture.expectedBytes.size} " ++
    s!"iterations={iterations} warmup={warmup} checksum={checksum}"
  IO.println <|
    "machine_submit_validation=pass accepted_shapes=5 error_shapes=2 " ++
      "wire=exact state=exact reference=candidate expected=pass"
