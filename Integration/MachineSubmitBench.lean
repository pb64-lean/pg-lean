import Pg.Protocol.Machine

/-!
# PostgreSQL prepared-batch machine benchmark

Focused differential and counter harness for the exact four-request unnamed
prepared-execution specialization in `Machine.submitAll`.  The independent
reference is the retained recursive array implementation; the candidate is
the implementation selected for compiled production.

Every invocation first checks exact wire bytes, wire size, pending operations,
and all computational fields of every successful state.  The corpus includes
the five generated Acme Bind shapes (1/2/5/6 parameters), nonmatching batches,
and exact first errors for closed/startup/aborted/COPY-IN states and early/late
invalid requests.  Only the five canonical Acme shapes are benchmark fixtures;
their request arrays and parameter bytes are built before warmup.

Example:

```
bazel run -c opt //Integration:machine_submit_bench -- \
  candidate get 1000000 1000
```
-/

open Pg
open Pg.Protocol
open Pg.Protocol.Machine

@[noinline] private def submitReference (s : State) (reqs : @& Array Request) :
    Except PgError (State × ByteArray) :=
  MachineSubmitBenchmark.submitReference s reqs

@[noinline] private def submitCandidate (s : State) (reqs : @& Array Request) :
    Except PgError (State × ByteArray) :=
  MachineSubmitBenchmark.submitCandidate s reqs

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
  expectedBindWireSize : Option Nat := none
  deriving Inhabited

private def initialState : State := {
  cfg := {
    user := "machine-submit-benchmark"
    database := some "benchmark"
    parameters := #[("application_name", "machine-submit-benchmark")]
    scramNonce := "fixed-benchmark-nonce" }
  phase := .running {} }

private def bytesOfSize (size seed : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity size
  for index in [0:size] do
    out := out.push (UInt8.ofNat (seed + index))
  return out

private def statementName : String :=
  "pgx_" ++ String.ofList (List.replicate 48 's')

private def int8Value (seed : Nat) : ByteArray :=
  bytesOfSize 8 seed

private def acmeTextValues : Array ByteArray :=
  #[bytesOfSize 17 41, bytesOfSize 16 79, bytesOfSize 20 113]

private def preparedRequests (portal statement : String)
    (paramFormats : Array UInt16) (params : Array (Option ByteArray))
    (resultFormats : Array UInt16) (describedPortal executedPortal : String)
    (maxRows : UInt32) : Array Request := #[
  .bind portal statement paramFormats params resultFormats,
  .describePortal describedPortal,
  .execute executedPortal maxRows,
  .sync]

private def preparedBytes (portal statement : String)
    (paramFormats : Array UInt16) (params : Array (Option ByteArray))
    (resultFormats : Array UInt16) (describedPortal executedPortal : String)
    (maxRows : UInt32) : ByteArray :=
  (Frontend.bind portal statement paramFormats params resultFormats).toOption.get! ++
    Frontend.describePortal describedPortal ++
    Frontend.execute executedPortal maxRows ++ Frontend.sync

private def preparedFixture (label : String) (state : State)
    (portal : String) (paramFormats : Array UInt16)
    (params : Array (Option ByteArray)) (resultFormats : Array UInt16)
    (describedPortal executedPortal : String) (maxRows : UInt32)
    (expectedPending : List OpKind)
    (expectedBindWireSize : Option Nat := none) : Fixture := {
  label, state
  requests := preparedRequests portal statementName paramFormats params resultFormats
    describedPortal executedPortal maxRows
  expectedBytes := preparedBytes portal statementName paramFormats params resultFormats
    describedPortal executedPortal maxRows
  expectedPending
  expectedBindWireSize }

private def fixture? (name : String) : Option Fixture :=
  match name with
  | "get" => some <| preparedFixture name initialState "" #[1]
      #[some (int8Value 1)] #[1, 1, 0, 0, 1, 0] "" "" 0
      [.bind, .describePortal, .execute, .sync] (some 91)
  | "list" => some <| preparedFixture name initialState "" #[1, 1]
      #[some (int8Value 1), some (int8Value 17)] #[1, 1, 0, 0, 1, 0] "" "" 0
      [.bind, .describePortal, .execute, .sync] (some 105)
  | "insert" => some <| preparedFixture name initialState "" #[1, 0, 0, 1, 0]
      #[some (int8Value 1), some acmeTextValues[0]!, some acmeTextValues[1]!,
        some (int8Value 17), some acmeTextValues[2]!] #[1] "" "" 0
      [.bind, .describePortal, .execute, .sync] (some 166)
  | "update" => some <| preparedFixture name initialState "" #[1, 1, 0, 0, 1, 0]
      #[some (int8Value 1), some (int8Value 17), some acmeTextValues[0]!,
        some acmeTextValues[1]!, some (int8Value 33), some acmeTextValues[2]!]
      #[] "" "" 0 [.bind, .describePortal, .execute, .sync] (some 178)
  | "delete" => some <| preparedFixture name initialState "" #[1, 1]
      #[some (int8Value 1), some (int8Value 17)] #[] "" "" 0
      [.bind, .describePortal, .execute, .sync] (some 93)
  | _ => none

private def canonicalFixture : Fixture :=
  (fixture? "get").get!

private def busyState : State := {
  initialState with
  phase := .running {
    current := some { kind := .simpleQuery, progress := .rows (some 1) } } }

private def copyInDoneState : State := {
  initialState with
  phase := .running {
    current := some {
      kind := .execute
      progress := .copyIn { binary := false, columnFormats := #[1] } true } } }

private def deadPrefixState : State := {
  initialState with
  phase := .running {
    current := some { kind := .simpleQuery }
    queued := (CursorQueue.ofArray #[.parse, .bind]).popFront } }

private def successControls : Array Fixture :=
  let canonical := canonicalFixture
  let bind := (Frontend.bind "" statementName #[1] #[some (int8Value 1)] #[1, 1, 0, 0, 1, 0]).toOption.get!
  #[
    preparedFixture "named-portals" initialState "portal" #[1]
      #[some (int8Value 1)] #[1] "portal" "portal" 0
      [.bind, .describePortal, .execute, .sync],
    preparedFixture "named-describe-only" initialState "" #[1]
      #[some (int8Value 1)] #[1] "portal" "" 0
      [.bind, .describePortal, .execute, .sync],
    preparedFixture "named-execute-only" initialState "" #[1]
      #[some (int8Value 1)] #[1] "" "portal" 0
      [.bind, .describePortal, .execute, .sync],
    preparedFixture "nonzero-max-rows" initialState "" #[1]
      #[some (int8Value 1)] #[1] "" "" 17
      [.bind, .describePortal, .execute, .sync],
    {
      label := "missing-sync", state := initialState
      requests := canonical.requests.extract 0 3
      expectedBytes := canonical.expectedBytes.extract 0 (canonical.expectedBytes.size - 5)
      expectedPending := [.bind, .describePortal, .execute] },
    {
      label := "extra-flush", state := initialState
      requests := canonical.requests.push .flush
      expectedBytes := canonical.expectedBytes ++ Frontend.flush
      expectedPending := [.bind, .describePortal, .execute, .sync] },
    {
      label := "reordered", state := initialState
      requests := #[
        .describePortal "", .bind "" statementName #[1] #[some (int8Value 1)]
          #[1, 1, 0, 0, 1, 0],
        .execute "" 0, .sync]
      expectedBytes := Frontend.describePortal "" ++ bind ++
        Frontend.execute "" 0 ++ Frontend.sync
      expectedPending := [.describePortal, .bind, .execute, .sync] },
    {
      label := "simple-query", state := initialState
      requests := #[.simpleQuery "SELECT 1"]
      expectedBytes := encodeQuery "SELECT 1"
      expectedPending := [.simpleQuery] },
    {
      label := "canonical-behind-current", state := busyState
      requests := canonical.requests
      expectedBytes := canonical.expectedBytes
      expectedPending := [.simpleQuery, .bind, .describePortal, .execute, .sync]
      expectedBindWireSize := some 91 },
    {
      label := "canonical-after-copy-done", state := copyInDoneState
      requests := canonical.requests
      expectedBytes := canonical.expectedBytes
      expectedPending := [.execute, .bind, .describePortal, .execute, .sync]
      expectedBindWireSize := some 91 },
    {
      label := "canonical-with-dead-prefix", state := deadPrefixState
      requests := canonical.requests
      expectedBytes := canonical.expectedBytes
      expectedPending := [
        .simpleQuery, .bind, .bind, .describePortal, .execute, .sync]
      expectedBindWireSize := some 91 }
  ]

private structure ErrorFixture where
  label : String
  state : State
  requests : Array Request
  expected : PgError

private def closedState : State := { initialState with phase := .closed }

private def startupState : State := {
  initialState with phase := .startup .awaitingRequest }

private def abortedState : State := {
  initialState with phase := .running { aborted := true } }

private def copyInReceivingState : State := {
  initialState with
  phase := .running {
    current := some {
      kind := .execute
      progress := .copyIn { binary := true, columnFormats := #[1] } false } } }

private def errorFixtures : Array ErrorFixture := #[
  {
    label := "first-error", state := initialState
    requests := #[.copyDone, .describePortal "", .execute "" 0, .sync]
    expected := .rejectedInvalid "no COPY IN in progress" },
  {
    label := "late-error", state := initialState
    requests := #[
      .bind "" statementName,
      .describePortal "",
      .execute "" 0,
      .copyDone]
    expected := .rejectedInvalid "no COPY IN in progress" },
  {
    label := "closed", state := closedState
    requests := canonicalFixture.requests
    expected := .rejectedInvalid "connection closed" },
  {
    label := "startup", state := startupState
    requests := canonicalFixture.requests
    expected := .rejectedInvalid "connection still starting up" },
  {
    label := "aborted", state := abortedState
    requests := canonicalFixture.requests
    expected := .rejectedAborted },
  {
    label := "copy-in-receiving", state := copyInReceivingState
    requests := canonicalFixture.requests
    expected := .rejectedInvalid "COPY IN in progress" }
]

private def validateSuccess (fixture : @& Fixture) : IO UInt64 := do
  match submitReference fixture.state fixture.requests,
      submitCandidate fixture.state fixture.requests with
  | .ok (referenceState, referenceBytes), .ok (candidateState, candidateBytes) =>
    unless referenceBytes == fixture.expectedBytes do
      throw (IO.userError s!"{fixture.label}: reference wire bytes differ from expected")
    unless candidateBytes == fixture.expectedBytes do
      throw (IO.userError s!"{fixture.label}: candidate wire bytes differ from expected")
    unless referenceBytes == candidateBytes do
      throw (IO.userError s!"{fixture.label}: reference/candidate wire bytes differ")
    match fixture.expectedBindWireSize with
    | some bindSize =>
      unless candidateBytes.size == bindSize + 22 do
        throw (IO.userError
          s!"{fixture.label}: batch wire size {candidateBytes.size} != {bindSize + 22}")
    | none => pure ()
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
  match submitReference fixture.state fixture.requests,
      submitCandidate fixture.state fixture.requests with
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
      | .candidate => submitCandidate fixture.state fixture.requests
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

private def acmeFixtureNames : Array String :=
  #["get", "list", "insert", "update", "delete"]

private def paramCount (fixture : @& Fixture) : Nat :=
  match (fixture.requests[0]? : Option Request) with
  | some (Request.bind _ _ _ params _) => params.size
  | _ => 0

def main (args : List String) : IO Unit := do
  let (modeName, fixtureName, iterations, warmup) ← match args with
    | [mode, fixture, iterations, warmup] =>
      pure (mode, fixture,
        ← parsePositive "iterations" iterations,
        ← parseNatural "warmup" warmup)
    | _ => throw (IO.userError <|
        "usage: machine_submit_bench (reference|candidate) " ++
          "(get|list|insert|update|delete) iterations warmup")
  let mode ← match modeName with
    | "reference" => pure Mode.reference
    | "candidate" => pure Mode.candidate
    | _ => throw (IO.userError "mode must be reference or candidate")
  for name in acmeFixtureNames do
    let some fixture := fixture? name
      | throw (IO.userError s!"internal fixture {name} is missing")
    discard <| validateSuccess fixture
  for fixture in successControls do
    discard <| validateSuccess fixture
  for fixture in errorFixtures do
    validateError fixture

  let some fixture := fixture? fixtureName
    | throw (IO.userError "selected fixture is missing")
  let digest := resultDigest
    (submitCandidate fixture.state fixture.requests)
  unless digest != 0 do
    throw (IO.userError s!"{fixture.label}: selected fixture digest is zero")
  let warmupChecksum := runIterations mode fixture warmup
  unless warmupChecksum == digest * UInt64.ofNat warmup do
    throw (IO.userError s!"{fixture.label}: warmup checksum mismatch")
  let checksum := runIterations mode fixture iterations
  let expected := digest * UInt64.ofNat iterations
  unless checksum == expected do
    throw (IO.userError s!"checksum {checksum} != expected {expected}")
  IO.println <| s!"benchmark=postgres_machine_prepared_batch_v3 mode={modeName} " ++
    s!"fixture={fixture.label} requests_per_iteration={fixture.requests.size} " ++
    s!"params_per_bind={paramCount fixture} " ++
    s!"wire_bytes_per_iteration={fixture.expectedBytes.size} " ++
    s!"iterations={iterations} warmup={warmup} checksum={checksum}"
  IO.println <|
    "machine_submit_validation=pass acme_shapes=5 param_shapes=1/2/5/6 " ++
      "nonmatching_success=8 admitted_state_success=3 error_shapes=6 " ++
      "wire=exact state=exact first_error=exact reference=candidate expected=pass"
