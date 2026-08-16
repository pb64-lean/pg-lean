import Pg.Protocol.Machine
import Test.Support.Backend
import Test.Support.Script

/-!
# PostgreSQL machine feed benchmark

Focused benchmark for the production bridge from `DecodeState.take` to
`Machine.step`/`stepSpans`.  Each timed iteration feeds one already-built TCP
chunk containing a complete RowDescription, a page of DataRows,
CommandComplete, and ReadyForQuery into an already-connected/submitted pure
    state.  Fixture construction, authentication, submission, exact
    ordinary/retained event comparison, event-shape validation, and warmup are
    excluded from reported samples.  A constant-size result-envelope and
    edge-row checksum remains inside each timed iteration.
-/

open Pg.Protocol
open Pg.Protocol.Machine
open Pg.TestSupport
open Pg.TestSupport.Be

private structure Fixture where
  label : String
  state : State
  response : ByteArray
  expectedRows : Nat
  spanDigest : UInt64
  ordinaryDigest : UInt64

private def makeColumns : Array ColumnDesc :=
  #[col "id" 20, col "owner_id" 20, col "name" 25,
    col "sku" 25, col "quantity" 20, col "description" 25]

private def makeValues (index : Nat) : Array (Option ByteArray) :=
  #[some (toString (1001 + index)).toUTF8,
    some "7".toUTF8,
    some s!"Widget {index + 1}".toUTF8,
    some s!"WGT-{1001 + index}".toUTF8,
    some (toString (11 + index % 41)).toUTF8,
    some s!"machine feed benchmark widget {index + 1}".toUTF8]

private def makeResponse (rowCount : Nat) : ByteArray := Id.run do
  let mut response := rowDescription makeColumns
  for index in [0:rowCount] do
    response := response ++ dataRow (makeValues index)
  return response ++ commandComplete s!"SELECT {rowCount}" ++ readyForQuery 'I'

private def submittedState : IO State := do
  let (initial, _) := Machine.start testConfig
  let connected ← match Machine.feed initial (authOk ++ readyForQuery 'I') with
    | .ok (state, events, out) =>
      unless events.size == 2 && out.isEmpty && state.isQuiescent do
        throw (IO.userError "machine feed benchmark startup shape mismatch")
      pure state
    | .error error =>
      throw (IO.userError s!"machine feed benchmark startup failed: {repr error}")
  match Machine.submit connected (.simpleQuery "SELECT benchmark page") with
  | .ok (state, bytes) =>
    unless !bytes.isEmpty do
      throw (IO.userError "machine feed benchmark submission emitted no query bytes")
    pure state
  | .error error =>
    throw (IO.userError s!"machine feed benchmark submission failed: {repr error}")

@[inline] private def mixDigest (eventCount rowCount firstSize lastSize payloadBytes : Nat) :
    UInt64 :=
  UInt64.ofNat eventCount * 1000000007 + UInt64.ofNat rowCount * 1000003 +
    UInt64.ofNat firstSize * 10007 + UInt64.ofNat lastSize * 101 +
    UInt64.ofNat payloadBytes

private def validateSpanResult (expectedRows : Nat)
    (state : @& State) (events : @& Array SpanEvent) (out : @& ByteArray) :
    Except String UInt64 := do
  unless state.isQuiescent do throw "span feed did not reach ReadyForQuery"
  unless out.isEmpty do throw "span feed unexpectedly emitted bytes"
  unless events.size == expectedRows + 3 do
    throw s!"span feed emitted {events.size} events; expected {expectedRows + 3}"
  let mut rowCount := 0
  let mut firstSize := 0
  let mut lastSize := 0
  let mut descriptions := 0
  let mut commands := 0
  let mut ready := 0
  for event in events do
    match event with
    | .dataRow row =>
      unless row.size == makeColumns.size do
        throw s!"span row has {row.size} columns; expected {makeColumns.size}"
      if rowCount == 0 then firstSize := row.payload.size
      lastSize := row.payload.size
      rowCount := rowCount + 1
    | .event (.rowDescription columns) =>
      unless columns.size == makeColumns.size do
        throw "span RowDescription width mismatch"
      descriptions := descriptions + 1
    | .event (.commandComplete tag) =>
      unless tag == s!"SELECT {expectedRows}" do throw "span command tag mismatch"
      commands := commands + 1
    | .event (.ready .idle) => ready := ready + 1
    | _ => throw "span feed emitted an unexpected event"
  unless rowCount == expectedRows && descriptions == 1 && commands == 1 && ready == 1 do
    throw "span feed event cardinality mismatch"
  pure (mixDigest events.size rowCount firstSize lastSize (firstSize + lastSize))

private def validateOrdinaryResult (expectedRows : Nat)
    (state : @& State) (events : @& Array Event) (out : @& ByteArray) :
    Except String UInt64 := do
  unless state.isQuiescent do throw "ordinary feed did not reach ReadyForQuery"
  unless out.isEmpty do throw "ordinary feed unexpectedly emitted bytes"
  unless events.size == expectedRows + 3 do
    throw s!"ordinary feed emitted {events.size} events; expected {expectedRows + 3}"
  let mut rowCount := 0
  let mut firstSize := 0
  let mut lastSize := 0
  let mut descriptions := 0
  let mut commands := 0
  let mut ready := 0
  for event in events do
    match event with
    | .dataRow values =>
      unless values.size == makeColumns.size do
        throw s!"ordinary row has {values.size} columns; expected {makeColumns.size}"
      let bytes := values.foldl (fun total value => total + (value.map (·.size)).getD 0) 0
      if rowCount == 0 then firstSize := bytes
      lastSize := bytes
      rowCount := rowCount + 1
    | .rowDescription columns =>
      unless columns.size == makeColumns.size do
        throw "ordinary RowDescription width mismatch"
      descriptions := descriptions + 1
    | .commandComplete tag =>
      unless tag == s!"SELECT {expectedRows}" do throw "ordinary command tag mismatch"
      commands := commands + 1
    | .ready .idle => ready := ready + 1
    | _ => throw "ordinary feed emitted an unexpected event"
  unless rowCount == expectedRows && descriptions == 1 && commands == 1 && ready == 1 do
    throw "ordinary feed event cardinality mismatch"
  pure (mixDigest events.size rowCount firstSize lastSize (firstSize + lastSize))

/-! The timed digest touches only the result envelope and edge rows.  Exact
ordinary/retained event comparison and event-shape/cardinality validation run
once during fixture setup; the pure feed still must eagerly decode and step
every frame before returning this strict result. -/
private def timedSpanDigest (expectedRows : Nat)
    (state : @& State) (events : @& Array SpanEvent) (out : @& ByteArray) :
    Except String UInt64 := do
  unless state.isQuiescent && out.isEmpty && events.size == expectedRows + 3 do
    throw "timed span feed result envelope mismatch"
  match events[1]? with
  | some (SpanEvent.dataRow first) =>
    match events[expectedRows]? with
    | some (SpanEvent.dataRow last) =>
      unless first.size == makeColumns.size && last.size == makeColumns.size do
        throw "timed span edge-row width mismatch"
      pure (mixDigest events.size expectedRows first.payload.size last.payload.size
        (first.payload.size + last.payload.size))
    | _ => throw "timed span feed last-row shape mismatch"
  | _ => throw "timed span feed first-row shape mismatch"

private def timedOrdinaryDigest (expectedRows : Nat)
    (state : @& State) (events : @& Array Event) (out : @& ByteArray) :
    Except String UInt64 := do
  unless state.isQuiescent && out.isEmpty && events.size == expectedRows + 3 do
    throw "timed ordinary feed result envelope mismatch"
  match events[1]? with
  | some (Event.dataRow first) =>
    match events[expectedRows]? with
    | some (Event.dataRow last) =>
      unless first.size == makeColumns.size && last.size == makeColumns.size do
        throw "timed ordinary edge-row width mismatch"
      let firstSize :=
        first.foldl (fun total value => total + (value.map (·.size)).getD 0) 0
      let lastSize :=
        last.foldl (fun total value => total + (value.map (·.size)).getD 0) 0
      pure (mixDigest events.size expectedRows firstSize lastSize (firstSize + lastSize))
    | _ => throw "timed ordinary feed last-row shape mismatch"
  | _ => throw "timed ordinary feed first-row shape mismatch"

private def spanOnce (fixture : @& Fixture) : Except String UInt64 :=
  match Machine.feedSpans fixture.state fixture.response with
  | .error error => throw s!"span feed failed: {repr error}"
  | .ok (state, events, out) =>
    timedSpanDigest fixture.expectedRows state events out

private def ordinaryOnce (fixture : @& Fixture) : Except String UInt64 :=
  match Machine.feed fixture.state fixture.response with
  | .error error => throw s!"ordinary feed failed: {repr error}"
  | .ok (state, events, out) =>
    timedOrdinaryDigest fixture.expectedRows state events out

private def makeFixture (state : State) (label : String) (rowCount : Nat) : IO Fixture := do
  let response := makeResponse rowCount
  let fixture0 : Fixture := {
    label, state, response, expectedRows := rowCount,
    spanDigest := 0, ordinaryDigest := 0
  }
  let (spanNext, spanEvents, spanOut) ←
    match Machine.feedSpans fixture0.state fixture0.response with
    | .error error => throw (IO.userError s!"fixture span feed failed: {repr error}")
    | .ok result => pure result
  let spanDigest ←
    IO.ofExcept (validateSpanResult fixture0.expectedRows spanNext spanEvents spanOut)
  let (ordinaryNext, ordinaryEvents, ordinaryOut) ←
    match Machine.feed fixture0.state fixture0.response with
    | .error error => throw (IO.userError s!"fixture ordinary feed failed: {repr error}")
    | .ok result => pure result
  let ordinaryDigest ← IO.ofExcept
    (validateOrdinaryResult fixture0.expectedRows ordinaryNext ordinaryEvents ordinaryOut)
  unless spanEvents.map SpanEvent.materialize == ordinaryEvents do
    throw (IO.userError "fixture retained events differ from ordinary events")
  let timedSpanDigest ← IO.ofExcept (spanOnce fixture0)
  let timedOrdinaryDigest ← IO.ofExcept (ordinaryOnce fixture0)
  unless timedSpanDigest == spanDigest && timedOrdinaryDigest == ordinaryDigest do
    throw (IO.userError "timed and full-validation digests differ")
  pure { fixture0 with spanDigest, ordinaryDigest }

@[noinline] private def runSpanIterations (fixture : @& Fixture)
    (iterations : Nat) : IO UInt64 := do
  let mut total : UInt64 := 0
  for _ in [0:iterations] do
    let digest ← IO.ofExcept (spanOnce fixture)
    unless digest == fixture.spanDigest do
      throw (IO.userError s!"{fixture.label}: span digest changed")
    total := total + digest
  pure total

@[noinline] private def runOrdinaryIterations (fixture : @& Fixture)
    (iterations : Nat) : IO UInt64 := do
  let mut total : UInt64 := 0
  for _ in [0:iterations] do
    let digest ← IO.ofExcept (ordinaryOnce fixture)
    unless digest == fixture.ordinaryDigest do
      throw (IO.userError s!"{fixture.label}: ordinary digest changed")
    total := total + digest
  pure total

private def insertSorted (value : Nat) : List Nat → List Nat
  | [] => [value]
  | head :: tail =>
    if value <= head then value :: head :: tail else head :: insertSorted value tail

private def median (samples : Array Nat) : Nat :=
  let sorted := samples.toList.foldl (fun values sample => insertSorted sample values) []
  sorted[sorted.length / 2]?.getD 0

private def formatSamples (samples : Array Nat) : String :=
  String.intercalate "," (samples.toList.map toString)

private def measureCase (fixture : @& Fixture) (kind : String)
    (run : @& Fixture → Nat → IO UInt64) (expectedDigest : UInt64)
    (iterations rounds : Nat) : IO Unit := do
  let warmupIterations := min iterations 100
  let warmup ← run fixture warmupIterations
  unless warmup == expectedDigest * UInt64.ofNat warmupIterations do
    throw (IO.userError s!"{fixture.label}/{kind}: warmup checksum mismatch")
  let expected := expectedDigest * UInt64.ofNat iterations
  let mut samples := #[]
  let mut checksum : UInt64 := 0
  for _ in [0:rounds] do
    let started ← IO.monoNanosNow
    checksum := ← run fixture iterations
    let elapsed := (← IO.monoNanosNow) - started
    unless checksum == expected do
      throw (IO.userError s!"{fixture.label}/{kind}: measured checksum mismatch")
    samples := samples.push elapsed
  IO.println <| s!"case={kind}_{fixture.label} rows_per_feed={fixture.expectedRows} " ++
    s!"response_bytes={fixture.response.size} iterations={iterations} rounds={rounds} " ++
    s!"digest={expectedDigest} measured_checksum={checksum}"
  IO.println <| s!"case={kind}_{fixture.label} samples_ns={formatSamples samples} " ++
    s!"median_ns={median samples}"

private def parsePositive (name value : String) : IO Nat := do
  let some parsed := value.toNat?
    | throw (IO.userError s!"{name} must be a positive decimal integer")
  unless parsed > 0 do throw (IO.userError s!"{name} must be positive")
  pure parsed

private def parseArgs (args : List String) : IO (Nat × Nat × Option String) := do
  let (iterations, rounds, selection?) ← match args with
    | [] => pure (2000, 7, none)
    | [iterations] => pure (← parsePositive "iterations" iterations, 7, none)
    | [iterations, rounds] =>
      pure (← parsePositive "iterations" iterations, ← parsePositive "rounds" rounds, none)
    | [iterations, rounds, selection] =>
      pure (← parsePositive "iterations" iterations,
        ← parsePositive "rounds" rounds, some selection)
    | _ => throw (IO.userError
      "usage: machine_feed_bench [iterations] [rounds] [span_55|ordinary_55|span_1|ordinary_1]")
  unless rounds >= 3 && rounds % 2 == 1 do
    throw (IO.userError "rounds must be an odd integer of at least 3")
  if let some selection := selection? then
    unless #["span_55", "ordinary_55", "span_1", "ordinary_1"].contains selection do
      throw (IO.userError s!"unknown benchmark selection: {selection}")
  pure (iterations, rounds, selection?)

def main (args : List String) : IO Unit := do
  let (iterations, rounds, selection?) ← parseArgs args
  let state ← submittedState
  let page55 ← makeFixture state "55" 55
  let page1 ← makeFixture state "1" 1
  let selection := selection?.getD "all"
  IO.println <| "benchmark=postgres_machine_feed_v1 input=complete_framed_response " ++
    s!"selection={selection}"
  if selection == "all" || selection == "span_55" then
    measureCase page55 "span" runSpanIterations page55.spanDigest iterations rounds
  if selection == "all" || selection == "ordinary_55" then
    measureCase page55 "ordinary" runOrdinaryIterations page55.ordinaryDigest iterations rounds
  if selection == "all" || selection == "span_1" then
    measureCase page1 "span" runSpanIterations page1.spanDigest iterations rounds
  if selection == "all" || selection == "ordinary_1" then
    measureCase page1 "ordinary" runOrdinaryIterations page1.ordinaryDigest iterations rounds
  IO.println "postgres machine feed benchmark completed"
