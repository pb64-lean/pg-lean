import Pg.Connection

/-!
# PostgreSQL retained-row connection routing benchmark

Compares the unchanged `routeSpanEvents` production path with the test-only
scalar row-disposition model.  Each measured iteration routes a consecutive
row batch to one already-pending caller, consumes the resulting row/event
count in a checksum, and resets only the active accumulator.  Queue and promise
construction, one-shot differential validation, and warmup happen before the
selected repeated loop.

The retained cases isolate the production `executeSpans` destination.  The
ordinary cases guard materialization behavior and one-row overhead.  Exact
mixed-owner cache invalidation is covered by `pg_connection_test` rather than
folded into this focused counter loop.
-/

open Pg
open Pg.Protocol

private structure Fixture where
  label : String
  state : ConnState
  routedMachine : Machine.State
  events : Array Machine.SpanEvent
  expectedRows : Nat
  retainSpans : Bool

private def makeRow (index : Nat) : DataRowSpans :=
  DataRowSpans.ofCells #[
    some s!"span-route-{index}".toUTF8,
    if index % 5 == 0 then none else some s!"value-{index}".toUTF8]

private def makeEvents (rowCount : Nat) : Array Machine.SpanEvent := Id.run do
  let mut events := Array.emptyWithCapacity rowCount
  for index in [0:rowCount] do
    events := events.push (.dataRow (makeRow index))
  return events

private def makeFixture (label : String) (rowCount : Nat) (retainSpans : Bool) :
    IO Fixture := do
  let machine := (Machine.start { user := "span-route-benchmark" }).1
  let routedMachine := { machine with txStatus := .idle }
  let completion ← IO.Promise.new
  let spanCompletion ←
    if retainSpans then
      some <$> (IO.Promise.new : IO (IO.Promise SpanCallResult))
    else
      pure none
  let pendingCall : PendingCall := { owner := 0, completion, spanCompletion }
  let clearedCall : PendingCall := { owner := 1, completion := ← IO.Promise.new }
  let state : ConnState := {
    machine
    routing := ({} : CursorQueue Machine.TaggedOp).push ({
      owner := 0, kind := .simpleQuery } : Machine.TaggedOp)
    pending := ({} : CursorQueue PendingCall).push pendingCall
    clearedCall
    nextOwner := 1 }
  pure {
    label := label
    state := state
    routedMachine := routedMachine
    events := makeEvents rowCount
    expectedRows := rowCount
    retainSpans := retainSpans }

private def fixture (name : String) : IO (Option Fixture) :=
  match name with
  | "retained_1" => some <$> makeFixture name 1 true
  | "retained_55" => some <$> makeFixture name 55 true
  | "ordinary_1" => some <$> makeFixture name 1 false
  | "ordinary_55" => some <$> makeFixture name 55 false
  | _ => pure none

@[inline] private def sampleDigest (sample : @& ConnectionQueueBenchmark.RouteSample) : Nat :=
  sample.next.activeSpanRows.size * 1000003 +
    sample.next.activeEvents.size * 10007 +
    sample.next.pending.size * 101 +
    sample.next.routing.size * 17 +
    sample.actions.completions.size * 5 +
    sample.actions.spanCompletions.size * 3 + 1

private def resetActive (st : ConnState) : ConnState :=
  { st with activeEvents := #[], activeSpanRows := #[] }

private def validateSample (fixture : @& Fixture)
    (sample : @& ConnectionQueueBenchmark.RouteSample) (label : String) : IO Unit := do
  unless sample.next.pending.size == 1 && sample.next.routing.size == 1 &&
      sample.actions.completions.isEmpty && sample.actions.spanCompletions.isEmpty &&
      sample.actions.copyStarts == 0 && sample.actions.copyData == 0 &&
      sample.actions.closeCopyData == 0 && sample.actions.notices == 0 &&
      sample.actions.notifications == 0 && !sample.actions.resolveDrained do
    throw (IO.userError s!"{label}: row-only routing changed queues or emitted actions")
  if fixture.retainSpans then
    unless sample.next.activeSpanRows.size == fixture.expectedRows &&
        sample.next.activeEvents.isEmpty do
      throw (IO.userError s!"{label}: retained row destination changed")
  else
    unless sample.next.activeEvents.size == fixture.expectedRows &&
        sample.next.activeSpanRows.isEmpty do
      throw (IO.userError s!"{label}: ordinary row destination changed")

private def validateFixture (fixture : @& Fixture) : IO Nat := do
  let reference := ConnectionQueueBenchmark.routeSpansReference
    (ConnectionQueueBenchmark.ownRouteState fixture.state)
    fixture.routedMachine fixture.events
  let candidate := ConnectionQueueBenchmark.routeSpansCandidate
    (ConnectionQueueBenchmark.ownRouteState fixture.state)
    fixture.routedMachine fixture.events
  validateSample fixture reference s!"{fixture.label}/reference"
  validateSample fixture candidate s!"{fixture.label}/candidate"
  unless reference.next.activeEvents == candidate.next.activeEvents &&
      reference.next.activeSpanRows.size == candidate.next.activeSpanRows.size &&
      reference.next.activeSpanRows.map (fun row => row.materialize) ==
        candidate.next.activeSpanRows.map (fun row => row.materialize) &&
      sampleDigest reference == sampleDigest candidate do
    throw (IO.userError s!"{fixture.label}: reference/candidate result mismatch")
  pure (sampleDigest reference)

@[noinline] private def runReference (fixture : @& Fixture) (iterations : Nat) : Nat :=
  Id.run do
    let mut state := ConnectionQueueBenchmark.ownRouteState fixture.state
    let mut checksum := 0
    for _ in [0:iterations] do
      let sample := ConnectionQueueBenchmark.routeSpansReference
        state fixture.routedMachine fixture.events
      checksum := checksum + sampleDigest sample
      state := resetActive sample.next
    return checksum

@[noinline] private def runCandidate (fixture : @& Fixture) (iterations : Nat) : Nat :=
  Id.run do
    let mut state := ConnectionQueueBenchmark.ownRouteState fixture.state
    let mut checksum := 0
    for _ in [0:iterations] do
      let sample := ConnectionQueueBenchmark.routeSpansCandidate
        state fixture.routedMachine fixture.events
      checksum := checksum + sampleDigest sample
      state := resetActive sample.next
    return checksum

private def parsePositive (label value : String) : IO Nat := do
  let some parsed := value.toNat?
    | throw (IO.userError s!"{label} must be a positive decimal integer")
  unless parsed > 0 do
    throw (IO.userError s!"{label} must be positive")
  pure parsed

def main (args : List String) : IO Unit := do
  let (mode, fixtureName, iterations) ← match args with
    | [mode, fixtureName, iterations] =>
      pure (mode, fixtureName, ← parsePositive "iterations" iterations)
    | _ => throw (IO.userError <|
        "usage: span_route_bench (reference|candidate) " ++
          "(retained_1|retained_55|ordinary_1|ordinary_55) iterations")
  let some fixture ← fixture fixtureName
    | throw (IO.userError s!"unknown fixture: {fixtureName}")
  let digest ← validateFixture fixture
  let warmupIterations := Nat.min iterations 100
  let warmupExpected := digest * warmupIterations
  unless runReference fixture warmupIterations == warmupExpected &&
      runCandidate fixture warmupIterations == warmupExpected do
    throw (IO.userError s!"{fixtureName}: warmup checksum mismatch")
  let checksum := match mode with
    | "reference" => runReference fixture iterations
    | "candidate" => runCandidate fixture iterations
    | _ => 0
  unless mode == "reference" || mode == "candidate" do
    throw (IO.userError "mode must be reference or candidate")
  let expected := digest * iterations
  unless checksum == expected do
    throw (IO.userError s!"checksum {checksum} != expected {expected}")
  IO.println <| s!"benchmark=postgres_span_route_v1 mode={mode} " ++
    s!"fixture={fixtureName} rows_per_iteration={fixture.expectedRows} " ++
    s!"iterations={iterations} checksum={checksum}"
