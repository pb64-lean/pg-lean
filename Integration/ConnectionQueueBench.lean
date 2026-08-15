import Pg.Connection

/-!
# PostgreSQL connection queue benchmark

Focused, opt-in measurements for the exact owner-tag admission and event
routing functions used by `Pg.Connection`. Production exports only a narrow
timing seam; this binary owns fixture construction, repetition, validation,
checksums, and reporting.

```
PG_CONNECTION_QUEUE_BENCH_ROUNDS=5 \
PG_CONNECTION_QUEUE_BENCH_TARGET_OWNERS=100000 \
  bazel run -c opt //Integration:connection_queue_bench
```
-/

open Pg
open Pg.Protocol

private structure Fixture where
  state : ConnState
  routedMachine : Machine.State
  ownerEvents : Array (Array Machine.Event)
  coalescedEvents : Array Machine.Event

private structure Aggregate where
  elapsedNs : Nat := 0
  checksum : Nat := 0

private def envNat (name : String) (fallback : Nat) : IO Nat := do
  match ← IO.getEnv name with
  | none => pure fallback
  | some raw =>
      match raw.toNat? with
      | some value => pure value
      | none => throw (IO.userError s!"{name} must be a natural number")

private def ownerTag (owner : Machine.OwnerId) : String := s!"owner-{owner}"

private def taggedBatch (owner : Machine.OwnerId) (width : Nat) :
    List Machine.TaggedOp :=
  if width == 1 then
    [{ owner, kind := .simpleQuery }]
  else
    [{ owner, kind := .parse }, { owner, kind := .bind },
      { owner, kind := .execute }, { owner, kind := .sync }]

private def eventsForOwner (owner : Machine.OwnerId) (width : Nat) :
    Array Machine.Event :=
  if width == 1 then
    #[.commandComplete (ownerTag owner), .ready .idle]
  else
    #[.parseComplete, .bindComplete, .commandComplete (ownerTag owner), .ready .idle]

private def admissionBatches (depth width : Nat) : Array (List Machine.TaggedOp) :=
  Id.run do
    let mut batches := #[]
    for owner in [0:depth] do
      batches := batches.push (taggedBatch owner width)
    return batches

private def makeFixture (depth width : Nat) : IO Fixture := do
  let machine := (Machine.start { user := "connection-queue-benchmark" }).1
  let routedMachine := { machine with txStatus := .idle }
  let mut routing : List Machine.TaggedOp := []
  let mut pending : Array PendingCall := #[]
  let mut ownerEvents : Array (Array Machine.Event) := #[]
  let mut coalescedEvents : Array Machine.Event := #[]
  for owner in [0:depth] do
    routing := routing ++ taggedBatch owner width
    pending := pending.push { owner, completion := ← IO.Promise.new }
    let events := eventsForOwner owner width
    ownerEvents := ownerEvents.push events
    for event in events do
      coalescedEvents := coalescedEvents.push event
  pure {
    state := { machine, routing, pending, nextOwner := depth }
    routedMachine
    ownerEvents
    coalescedEvents }

private def commandTag? (result : Except Error (Array Machine.Event)) : Option String := do
  let events ← result.toOption
  events.findSome? fun
    | .commandComplete tag => some tag
    | _ => none

private def validateActionCounters
    (summary : ConnectionQueueBenchmark.RouteActionsSummary) : IO Unit := do
  unless summary.copyStarts == 0 && summary.copyData == 0 &&
      summary.closeCopyData == 0 && summary.notices == 0 &&
      summary.notifications == 0 && !summary.resolveDrained do
    throw (IO.userError "ordinary routing emitted unexpected side actions")

private def validateAdmission (fixture : Fixture)
    (batches : Array (List Machine.TaggedOp)) : IO Unit := do
  let sample ← ConnectionQueueBenchmark.measureAdmission batches
  unless sample.routing == fixture.state.routing do
    throw (IO.userError "timed admission changed logical routing order")

private def validateCoalesced (fixture : Fixture) (depth : Nat) : IO Unit := do
  let sample ← ConnectionQueueBenchmark.measureRoute fixture.state
    fixture.routedMachine fixture.coalescedEvents
  unless sample.readerPending.size == depth && fixture.state.pending.size == depth do
    throw (IO.userError "coalesced route did not retain the reader pending alias")
  unless sample.next.routing.isEmpty && sample.next.pending.isEmpty do
    throw (IO.userError "coalesced routing did not drain to canonical empty")
  unless sample.actions.completions.size == depth do
    throw (IO.userError "coalesced routing completion count changed")
  validateActionCounters sample.actions
  for owner in [0:depth] do
    let some result := sample.actions.completions[owner]?
      | throw (IO.userError s!"missing completion result for owner {owner}")
    unless commandTag? result == some (ownerTag owner) do
      throw (IO.userError s!"completion attribution changed for owner {owner}")

private def validatePerOwner (fixture : Fixture) (depth : Nat) : IO Unit := do
  let mut state := fixture.state
  for owner in [0:depth] do
    let sample ← ConnectionQueueBenchmark.measureRoute state
      fixture.routedMachine fixture.ownerEvents[owner]!
    unless sample.readerPending.size == depth - owner do
      throw (IO.userError "per-owner route lost the reader pending alias")
    unless sample.actions.completions.size == 1 do
      throw (IO.userError s!"owner {owner} did not complete exactly once")
    validateActionCounters sample.actions
    let some result := sample.actions.completions[0]?
      | throw (IO.userError s!"owner {owner} completion result missing")
    unless commandTag? result == some (ownerTag owner) do
      throw (IO.userError s!"per-owner attribution changed for owner {owner}")
    state := sample.next
  unless state.routing.isEmpty && state.pending.isEmpty do
    throw (IO.userError "per-owner routing did not drain to canonical empty")

/-- Constant-time consumption of a timed route result. Full owner-tag
attribution is validated separately, outside measured repetitions. -/
private def routeChecksum (sample : ConnectionQueueBenchmark.RouteSample) : Nat :=
  let firstEvents := (sample.actions.completions[0]?.bind Except.toOption).map
    (fun events => events.size) |>.getD 0
  let lastEvents := (sample.actions.completions.back?.bind Except.toOption).map
    (fun events => events.size) |>.getD 0
  let routingHead := (sample.next.routing.head?.map (·.owner + 1)).getD 0
  let pendingHead := (sample.next.pending[0]?.map (·.owner + 1)).getD 0
  sample.readerPending.size * 23 + sample.actions.completions.size * 29 +
    firstEvents * 31 + lastEvents * 37 + sample.actions.copyStarts * 41 +
    sample.actions.copyData * 43 + sample.actions.closeCopyData * 47 +
    sample.actions.notices * 53 + sample.actions.notifications * 59 +
    routingHead * 61 + pendingHead * 67 + sample.next.pending.size * 71 +
    (if sample.next.routing.isEmpty then 73 else 0) +
    (if sample.actions.resolveDrained then 79 else 0)

private def admissionChecksum (sample : ConnectionQueueBenchmark.AdmissionSample)
    (batchCount : Nat) : Nat :=
  (if sample.routing.isEmpty then 0 else 83) +
    (sample.routing.head?.map (·.owner + 1)).getD 0 + batchCount * 89

private def repeatAdmissions (batches : Array (List Machine.TaggedOp))
    (iterations : Nat) : IO Aggregate := do
  let mut result : Aggregate := {}
  for _ in [0:iterations] do
    let sample ← ConnectionQueueBenchmark.measureAdmission batches
    result := {
      elapsedNs := result.elapsedNs + sample.elapsedNs
      checksum := result.checksum + admissionChecksum sample batches.size }
  pure result

private def repeatCoalesced (fixture : Fixture) (iterations : Nat) : IO Aggregate := do
  let mut result : Aggregate := {}
  for _ in [0:iterations] do
    let sample ← ConnectionQueueBenchmark.measureRoute fixture.state
      fixture.routedMachine fixture.coalescedEvents
    result := {
      elapsedNs := result.elapsedNs + sample.elapsedNs
      checksum := result.checksum + routeChecksum sample }
  pure result

private def repeatPerOwner (fixture : Fixture) (iterations : Nat) : IO Aggregate := do
  let mut result : Aggregate := {}
  for _ in [0:iterations] do
    let mut state := fixture.state
    for owner in [0:fixture.ownerEvents.size] do
      let sample ← ConnectionQueueBenchmark.measureRoute state
        fixture.routedMachine fixture.ownerEvents[owner]!
      result := {
        elapsedNs := result.elapsedNs + sample.elapsedNs
        checksum := result.checksum + routeChecksum sample }
      state := sample.next
  pure result

private def printMeasurement (label : String) (width depth round owners : Nat)
    (result : Aggregate) : IO Unit := do
  let milli := result.elapsedNs * 1000 / owners
  IO.println (s!"{label} width={width} depth={depth} round={round} " ++
    s!"owners={owners} elapsed_ns={result.elapsedNs} " ++
    s!"ns_per_owner_milli={milli} checksum={result.checksum}")

private def runBenchmark (rounds targetOwners : Nat) : IO Unit := do
  if rounds == 0 || targetOwners == 0 then
    throw (IO.userError "connection queue benchmark requires positive arguments")
  for width in #[1, 4] do
    for depth in #[4, 48, 192, 1024] do
      let fixture ← makeFixture depth width
      let batches := admissionBatches depth width
      validateAdmission fixture batches
      validateCoalesced fixture depth
      validatePerOwner fixture depth
      let iterations := Nat.max 1 ((targetOwners + depth - 1) / depth)
      let owners := iterations * depth
      let warmupIterations := Nat.min iterations 2
      discard <| repeatAdmissions batches warmupIterations
      discard <| repeatCoalesced fixture warmupIterations
      discard <| repeatPerOwner fixture warmupIterations
      for round in [1:rounds + 1] do
        printMeasurement "connection_queue_admission" width depth round owners
          (← repeatAdmissions batches iterations)
        printMeasurement "connection_queue_route_coalesced" width depth round owners
          (← repeatCoalesced fixture iterations)
        printMeasurement "connection_queue_route_per_owner" width depth round owners
          (← repeatPerOwner fixture iterations)
  IO.println ("connection_queue_validation=pass widths=1,4 depths=4,48,192,1024 " ++
    "attribution=pass canonical_empty=pass reader_alias=pass action_counts=pass")

def main : IO Unit := do
  let rounds ← envNat "PG_CONNECTION_QUEUE_BENCH_ROUNDS" 3
  let targetOwners ← envNat "PG_CONNECTION_QUEUE_BENCH_TARGET_OWNERS" 20000
  runBenchmark rounds targetOwners
