import Pg.Protocol.Machine

/-!
# PostgreSQL pipeline queue benchmark

Measures the exact `Machine.advance` transition that promotes the next
outstanding PostgreSQL operation. The live connection may have many request
batches in flight, so the benchmark covers one extended batch and queues of
48 and 192 operations. A cursor-only model reports the bounded opportunity;
it is informative rather than a production candidate.
-/

open Pg.Protocol.Machine

private def kindAt (index : Nat) : OpKind :=
  match index % 4 with
  | 0 => .parse
  | 1 => .bind
  | 2 => .execute
  | _ => .sync

private def kindCode : OpKind → Nat
  | .simpleQuery => 1
  | .parse => 2
  | .bind => 3
  | .describeStatement => 4
  | .describePortal => 5
  | .execute => 6
  | .close => 7
  | .sync => 8

private def pipeline (pendingDepth : Nat) : Pipeline :=
  let depth := Nat.max 1 pendingDepth
  {
    current := some { kind := kindAt 0 }
    queued := (Array.range (depth - 1)).map fun index => kindAt (index + 1)
  }

private def validateDrain (pendingDepth : Nat) : IO Unit := do
  let initial := pipeline pendingDepth
  let expected := initial.pending.toArray
  let mut pipe := initial
  for index in [0:expected.size] do
    match pipe.current with
    | none =>
        throw (IO.userError s!"pipeline became empty before operation {index}")
    | some current =>
        unless current.kind == expected[index]! do
          throw (IO.userError s!"pipeline reordered operation {index}")
        pipe := advance pipe
  unless pipe.current.isNone && pipe.queued.isEmpty && pipe.pending.isEmpty do
    throw (IO.userError "pipeline retained operations after a complete drain")

private def drainProduction (initial : Pipeline) : Nat := Id.run do
  let mut pipe := initial
  let mut checksum := 0
  while pipe.current.isSome do
    match pipe.current with
    | none => pure ()
    | some current => checksum := checksum + kindCode current.kind
    pipe := advance pipe
  return checksum

private def drainCursorModel (initial : Pipeline) : Nat := Id.run do
  let mut checksum := 0
  if let some current := initial.current then
    checksum := checksum + kindCode current.kind
  for kind in initial.queued do
    checksum := checksum + kindCode kind
  return checksum

private def repeated (run : Pipeline → Nat) (initial : Pipeline)
    (iterations : Nat) : Nat := Id.run do
  let mut checksum := 0
  for _ in [0:iterations] do
    checksum := checksum + run initial
  return checksum

private def measureDrain (sink : IO.Ref Nat) (run : Pipeline → Nat)
    (initial : Pipeline) (expected iterations : Nat) : IO Nat := do
  let warmupIterations := Nat.min iterations 500
  unless repeated run initial warmupIterations == expected * warmupIterations do
    throw (IO.userError "pipeline queue warmup checksum mismatch")
  let started ← IO.monoNanosNow
  sink.set (repeated run initial iterations)
  let elapsed := (← IO.monoNanosNow) - started
  unless (← sink.get) == expected * iterations do
    throw (IO.userError "pipeline queue checksum mismatch")
  pure elapsed

private def insertSorted (value : Nat) : List Nat → List Nat
  | [] => [value]
  | head :: tail =>
      if value ≤ head then value :: head :: tail
      else head :: insertSorted value tail

private def median (samples : Array Nat) : Nat :=
  let sorted := samples.toList.foldl (fun values sample => insertSorted sample values) []
  sorted[sorted.length / 2]?.getD 0

private def formatSamples (samples : Array Nat) : String :=
  String.intercalate "," (samples.toList.map toString)

private def formatHundredths (value : Nat) : String :=
  let fraction := value % 100
  let fractionText := if fraction < 10 then s!"0{fraction}" else toString fraction
  s!"{value / 100}.{fractionText}"

private def printSamples (label : String) (samples : Array Nat)
    (operations : Nat) : IO Unit := do
  let elapsed := median samples
  let perOperation := if operations == 0 then 0 else elapsed * 100 / operations
  IO.println s!"{label}_samples_ns={formatSamples samples}"
  IO.println s!"{label}_median_ns_per_pop={formatHundredths perOperation}"

private def parseNatArg (args : List String) (index fallback : Nat) : Nat :=
  match args[index]? >>= String.toNat? with
  | some value => Nat.max 1 value
  | none => fallback

unsafe def main (args : List String) : IO Unit := do
  let targetPops := parseNatArg args 0 1000000
  let rounds := parseNatArg args 1 9
  let depth4 := pipeline 4
  let depth48 := pipeline 48
  let depth192 := pipeline 192
  validateDrain 4
  validateDrain 48
  validateDrain 192
  let checksum4 := drainProduction depth4
  let checksum48 := drainProduction depth48
  let checksum192 := drainProduction depth192
  unless checksum4 == drainCursorModel depth4 &&
      checksum48 == drainCursorModel depth48 &&
      checksum192 == drainCursorModel depth192 do
    throw (IO.userError "cursor model changed pipeline operation order")
  IO.println "pipeline_queue_validation=pass depths=4,48,192"

  let iterations4 := Nat.max 1 (targetPops / 4)
  let iterations48 := Nat.max 1 (targetPops / 48)
  let iterations192 := Nat.max 1 (targetPops / 192)
  let sink ← IO.mkRef 0
  let mut production4 := #[]
  let mut cursor4 := #[]
  let mut production48 := #[]
  let mut cursor48 := #[]
  let mut production192 := #[]
  let mut cursor192 := #[]
  for _ in [0:rounds] do
    production4 := production4.push
      (← measureDrain sink drainProduction depth4 checksum4 iterations4)
    cursor4 := cursor4.push
      (← measureDrain sink drainCursorModel depth4 checksum4 iterations4)
    production48 := production48.push
      (← measureDrain sink drainProduction depth48 checksum48 iterations48)
    cursor48 := cursor48.push
      (← measureDrain sink drainCursorModel depth48 checksum48 iterations48)
    production192 := production192.push
      (← measureDrain sink drainProduction depth192 checksum192 iterations192)
    cursor192 := cursor192.push
      (← measureDrain sink drainCursorModel depth192 checksum192 iterations192)
  IO.println s!"pipeline queue: {rounds} rounds, target {targetPops} pops per path"
  printSamples "pipeline_production_depth4" production4 (iterations4 * 4)
  printSamples "pipeline_cursor_depth4" cursor4 (iterations4 * 4)
  printSamples "pipeline_production_depth48" production48 (iterations48 * 48)
  printSamples "pipeline_cursor_depth48" cursor48 (iterations48 * 48)
  printSamples "pipeline_production_depth192" production192 (iterations192 * 192)
  printSamples "pipeline_cursor_depth192" cursor192 (iterations192 * 192)
  IO.println "pipeline_queue_checks=pass benchmark_kind=informative thresholds=none"
