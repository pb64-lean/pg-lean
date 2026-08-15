import Pg.Protocol.Machine

/-!
# PostgreSQL pipeline queue benchmark

Measures the exact `Machine.advance` transition that promotes the next
outstanding PostgreSQL operation. The live connection may have many request
batches in flight, so the benchmark covers one extended batch and queues of
48, 192, and 1024 operations. It measures the production cursor queue beside
a two-list FIFO, an uncompacted cursor, and alternate compaction thresholds;
the comparison models are informative rather than production candidates.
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
    queued := Pg.Protocol.CursorQueue.ofArray <|
      (Array.range (depth - 1)).map fun index => kindAt (index + 1)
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

private structure QueuePipeline where
  current : Option CurrentOp := none
  queued : Std.Queue OpKind := ∅

private def queuePipeline (initial : Pipeline) : QueuePipeline :=
  {
    current := initial.current
    queued := initial.queued.toArray.foldl (fun queue kind => queue.enqueue kind) ∅
  }

private def advanceQueue (pipe : QueuePipeline) : QueuePipeline :=
  match pipe.queued.dequeue? with
  | some (kind, queued) =>
      { current := some { kind := kind }, queued := queued }
  | none =>
      { current := none, queued := ∅ }

private def drainQueueModel (initial : QueuePipeline) : Nat := Id.run do
  let mut pipe := initial
  let mut checksum := 0
  while pipe.current.isSome do
    match pipe.current with
    | none => pure ()
    | some current => checksum := checksum + kindCode current.kind
    pipe := advanceQueue pipe
  return checksum

private structure CursorPipeline where
  current : Option CurrentOp := none
  queued : Array OpKind := #[]
  head : Nat := 0

private def cursorPipeline (initial : Pipeline) : CursorPipeline :=
  { current := initial.current, queued := initial.queued.toArray }

private def advanceCursor (pipe : CursorPipeline) : CursorPipeline :=
  match pipe.queued[pipe.head]? with
  | some kind =>
      let nextHead := pipe.head + 1
      if nextHead == pipe.queued.size then
        { current := some { kind := kind }, queued := #[], head := 0 }
      else
        { pipe with current := some { kind := kind }, head := nextHead }
  | none =>
      { current := none, queued := #[], head := 0 }

private def advanceCursorCompacting (threshold : Nat)
    (pipe : CursorPipeline) : CursorPipeline :=
  match pipe.queued[pipe.head]? with
  | some kind =>
      let nextHead := pipe.head + 1
      let live := pipe.queued.size - nextHead
      if live == 0 then
        { current := some { kind := kind }, queued := #[], head := 0 }
      else if threshold ≤ nextHead && live ≤ nextHead then
        {
          current := some { kind := kind }
          queued := pipe.queued.extract nextHead pipe.queued.size
          head := 0
        }
      else
        { pipe with current := some { kind := kind }, head := nextHead }
  | none =>
      { current := none, queued := #[], head := 0 }

private def drainCursorModel (initial : CursorPipeline) : Nat := Id.run do
  let mut pipe := initial
  let mut checksum := 0
  while pipe.current.isSome do
    match pipe.current with
    | none => pure ()
    | some current => checksum := checksum + kindCode current.kind
    pipe := advanceCursor pipe
  return checksum

private def drainCursorCompact32 (initial : CursorPipeline) : Nat := Id.run do
  let mut pipe := initial
  let mut checksum := 0
  while pipe.current.isSome do
    match pipe.current with
    | none => pure ()
    | some current => checksum := checksum + kindCode current.kind
    pipe := advanceCursorCompacting 32 pipe
  return checksum

private def drainCursorCompact64 (initial : CursorPipeline) : Nat := Id.run do
  let mut pipe := initial
  let mut checksum := 0
  while pipe.current.isSome do
    match pipe.current with
    | none => pure ()
    | some current => checksum := checksum + kindCode current.kind
    pipe := advanceCursorCompacting 64 pipe
  return checksum

private def validateModels (pendingDepth : Nat) : IO Unit := do
  let initial := pipeline pendingDepth
  let expected := initial.pending.toArray
  let mut queue := queuePipeline initial
  let mut cursor := cursorPipeline initial
  let mut compact32 := cursorPipeline initial
  let mut compact64 := cursorPipeline initial
  for index in [0:expected.size] do
    match queue.current, cursor.current, compact32.current, compact64.current with
    | some queueCurrent, some cursorCurrent, some compact32Current,
        some compact64Current =>
        unless queueCurrent.kind == expected[index]! do
          throw (IO.userError s!"two-list queue reordered operation {index}")
        unless cursorCurrent.kind == expected[index]! do
          throw (IO.userError s!"cursor queue reordered operation {index}")
        unless compact32Current.kind == expected[index]! do
          throw (IO.userError s!"compact32 queue reordered operation {index}")
        unless compact64Current.kind == expected[index]! do
          throw (IO.userError s!"compact64 queue reordered operation {index}")
        queue := advanceQueue queue
        cursor := advanceCursor cursor
        compact32 := advanceCursorCompacting 32 compact32
        compact64 := advanceCursorCompacting 64 compact64
    | _, _, _, _ =>
        throw (IO.userError s!"candidate queue became empty before operation {index}")
  unless queue.current.isNone && queue.queued.isEmpty do
    throw (IO.userError "two-list queue retained operations after a complete drain")
  unless cursor.current.isNone && cursor.queued.isEmpty && cursor.head == 0 do
    throw (IO.userError "cursor queue did not return to its canonical empty state")
  unless compact32.current.isNone && compact32.queued.isEmpty &&
      compact32.head == 0 do
    throw (IO.userError "compact32 queue did not return to its canonical empty state")
  unless compact64.current.isNone && compact64.queued.isEmpty &&
      compact64.head == 0 do
    throw (IO.userError "compact64 queue did not return to its canonical empty state")

private def steadyQueue (depth : Nat) : Pg.Protocol.CursorQueue OpKind :=
  Pg.Protocol.CursorQueue.ofArray <|
    (Array.range depth).map fun index => kindAt index

private structure SteadyCursor where
  data : Array OpKind := #[]
  head : Nat := 0

private def steadyCursor (depth : Nat) : SteadyCursor :=
  { data := (Array.range depth).map fun index => kindAt index }

@[inline] private def SteadyCursor.size (q : SteadyCursor) : Nat :=
  q.data.size - q.head

@[inline] private def SteadyCursor.front? (q : SteadyCursor) : Option OpKind :=
  q.data[q.head]?

@[inline] private def SteadyCursor.popFront (q : SteadyCursor) : SteadyCursor :=
  if q.head + 1 < q.data.size then
    { q with head := q.head + 1 }
  else
    {}

@[inline] private def SteadyCursor.push (threshold : Nat) (q : SteadyCursor)
    (kind : OpKind) : SteadyCursor :=
  if threshold ≤ q.head && q.size ≤ q.head then
    { data := (q.data.extract q.head q.data.size).push kind }
  else
    { q with data := q.data.push kind }

@[inline] private def SteadyCursor.popPush (threshold : Nat) (q : SteadyCursor)
    (kind : OpKind) : SteadyCursor :=
  (q.popFront).push threshold kind

private def runSteadyProduction (initial : Pg.Protocol.CursorQueue OpKind)
    (depth operations : Nat) : Nat := Id.run do
  let mut queue := initial
  let mut checksum := 0
  for index in [0:operations] do
    if let some kind := queue.front? then
      checksum := checksum + kindCode kind
    queue := queue.popFront.push (kindAt (index + depth))
  return checksum

private def runSteadyCompact32 (initial : SteadyCursor)
    (depth operations : Nat) : Nat := Id.run do
  let mut queue := initial
  let mut checksum := 0
  for index in [0:operations] do
    if let some kind := queue.front? then
      checksum := checksum + kindCode kind
    queue := queue.popPush 32 (kindAt (index + depth))
  return checksum

private def runSteadyCompact64 (initial : SteadyCursor)
    (depth operations : Nat) : Nat := Id.run do
  let mut queue := initial
  let mut checksum := 0
  for index in [0:operations] do
    if let some kind := queue.front? then
      checksum := checksum + kindCode kind
    queue := queue.popPush 64 (kindAt (index + depth))
  return checksum

private def steadyChecksum (operations : Nat) : Nat := Id.run do
  let mut checksum := 0
  for index in [0:operations] do
    checksum := checksum + kindCode (kindAt index)
  return checksum

private def validateSteadyBound (label : String) (threshold depth dataSize head : Nat) :
    IO Unit := do
  unless dataSize == head + depth do
    throw (IO.userError s!"{label} physical size disagrees with logical depth")
  unless head < Nat.max threshold depth do
    throw (IO.userError s!"{label} retained an unbounded consumed prefix")

private def validateSteady (depth operations : Nat) : IO Unit := do
  let mut production := steadyQueue depth
  let mut compact32 := steadyCursor depth
  let mut compact64 := steadyCursor depth
  let mut productionChecksum := 0
  let mut compact32Checksum := 0
  let mut compact64Checksum := 0
  for index in [0:operations] do
    let expected := kindAt index
    match production.front?, compact32.front?, compact64.front? with
    | some productionKind, some compact32Kind, some compact64Kind =>
        unless productionKind == expected && compact32Kind == expected &&
            compact64Kind == expected do
          throw (IO.userError s!"steady queue reordered operation {index}")
        productionChecksum := productionChecksum + kindCode productionKind
        compact32Checksum := compact32Checksum + kindCode compact32Kind
        compact64Checksum := compact64Checksum + kindCode compact64Kind
    | _, _, _ =>
        throw (IO.userError s!"steady queue became empty at operation {index}")
    let appended := kindAt (index + depth)
    production := production.popFront.push appended
    compact32 := compact32.popPush 32 appended
    compact64 := compact64.popPush 64 appended
    unless production.size == depth && compact32.size == depth &&
        compact64.size == depth do
      throw (IO.userError s!"steady queue changed logical depth at operation {index}")
    validateSteadyBound "production" 64 depth production.data.size production.head
    validateSteadyBound "compact32" 32 depth compact32.data.size compact32.head
    validateSteadyBound "compact64" 64 depth compact64.data.size compact64.head
    unless production.data == compact64.data && production.head == compact64.head do
      throw (IO.userError s!"compact64 diverged from production at operation {index}")
  let expectedChecksum := steadyChecksum operations
  unless productionChecksum == expectedChecksum &&
      compact32Checksum == expectedChecksum && compact64Checksum == expectedChecksum do
    throw (IO.userError "steady queue checksum mismatch")
  for _ in [0:depth] do
    production := production.popFront
    compact32 := compact32.popFront
    compact64 := compact64.popFront
  unless production.isEmpty && production.data.isEmpty && production.head == 0 do
    throw (IO.userError "production queue did not drain to canonical empty")
  unless compact32.size == 0 && compact32.data.isEmpty && compact32.head == 0 do
    throw (IO.userError "compact32 queue did not drain to canonical empty")
  unless compact64.size == 0 && compact64.data.isEmpty && compact64.head == 0 do
    throw (IO.userError "compact64 queue did not drain to canonical empty")

private def repeated {State : Type} (run : State → Nat) (initial : State)
    (iterations : Nat) : Nat := Id.run do
  let mut checksum := 0
  for _ in [0:iterations] do
    checksum := checksum + run initial
  return checksum

private def measureDrain {State : Type} (sink : IO.Ref Nat) (run : State → Nat)
    (initial : State) (expected iterations : Nat) : IO Nat := do
  let warmupIterations := Nat.min iterations 500
  unless repeated run initial warmupIterations == expected * warmupIterations do
    throw (IO.userError "pipeline queue warmup checksum mismatch")
  let started ← IO.monoNanosNow
  sink.set (repeated run initial iterations)
  let elapsed := (← IO.monoNanosNow) - started
  unless (← sink.get) == expected * iterations do
    throw (IO.userError "pipeline queue checksum mismatch")
  pure elapsed

private def measureSteady {State : Type} (sink : IO.Ref Nat)
    (run : State → Nat → Nat → Nat) (initial : State) (depth operations : Nat)
    (expected : Nat) : IO Nat := do
  let warmupOperations := Nat.min operations 4096
  unless run initial depth warmupOperations == steadyChecksum warmupOperations do
    throw (IO.userError "steady queue warmup checksum mismatch")
  let started ← IO.monoNanosNow
  sink.set (run initial depth operations)
  let elapsed := (← IO.monoNanosNow) - started
  unless (← sink.get) == expected do
    throw (IO.userError "steady queue timed checksum mismatch")
  pure elapsed

private def measureSteadyTriplet (sink : IO.Ref Nat) (round depth operations : Nat)
    (expected : Nat) : IO (Nat × Nat × Nat) := do
  let production := steadyQueue depth
  let model := steadyCursor depth
  match round % 3 with
  | 0 =>
      let productionElapsed ← measureSteady sink runSteadyProduction production
        depth operations expected
      let compact32Elapsed ← measureSteady sink runSteadyCompact32 model
        depth operations expected
      let compact64Elapsed ← measureSteady sink runSteadyCompact64 model
        depth operations expected
      pure (productionElapsed, compact32Elapsed, compact64Elapsed)
  | 1 =>
      let compact32Elapsed ← measureSteady sink runSteadyCompact32 model
        depth operations expected
      let compact64Elapsed ← measureSteady sink runSteadyCompact64 model
        depth operations expected
      let productionElapsed ← measureSteady sink runSteadyProduction production
        depth operations expected
      pure (productionElapsed, compact32Elapsed, compact64Elapsed)
  | _ =>
      let compact64Elapsed ← measureSteady sink runSteadyCompact64 model
        depth operations expected
      let productionElapsed ← measureSteady sink runSteadyProduction production
        depth operations expected
      let compact32Elapsed ← measureSteady sink runSteadyCompact32 model
        depth operations expected
      pure (productionElapsed, compact32Elapsed, compact64Elapsed)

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

private def printSteadySamples (label : String) (samples : Array Nat)
    (operations : Nat) : IO Unit := do
  let elapsed := median samples
  let perOperation := if operations == 0 then 0 else elapsed * 100 / operations
  IO.println s!"{label}_samples_ns={formatSamples samples}"
  IO.println s!"{label}_median_ns_per_pop_push={formatHundredths perOperation}"

private def parseNatArg (args : List String) (index fallback : Nat) : Nat :=
  match args[index]? >>= String.toNat? with
  | some value => Nat.max 1 value
  | none => fallback

unsafe def main (args : List String) : IO Unit := do
  let targetPops := parseNatArg args 0 1000000
  let rounds := parseNatArg args 1 9
  let steadyOperations := Nat.max targetPops 4096
  let depth1 := pipeline 1
  let depth4 := pipeline 4
  let depth48 := pipeline 48
  let depth192 := pipeline 192
  let depth1024 := pipeline 1024
  validateDrain 1
  validateDrain 4
  validateDrain 48
  validateDrain 192
  validateDrain 1024
  validateModels 4
  validateModels 48
  validateModels 192
  validateModels 1024
  validateSteady 4 1024
  validateSteady 48 1024
  validateSteady 192 1024
  let checksum1 := drainProduction depth1
  let checksum4 := drainProduction depth4
  let checksum48 := drainProduction depth48
  let checksum192 := drainProduction depth192
  let checksum1024 := drainProduction depth1024
  let queue4 := queuePipeline depth4
  let queue48 := queuePipeline depth48
  let queue192 := queuePipeline depth192
  let queue1024 := queuePipeline depth1024
  let cursor4State := cursorPipeline depth4
  let cursor48State := cursorPipeline depth48
  let cursor192State := cursorPipeline depth192
  let cursor1024State := cursorPipeline depth1024
  unless checksum4 == drainQueueModel queue4 &&
      checksum48 == drainQueueModel queue48 &&
      checksum192 == drainQueueModel queue192 &&
      checksum1024 == drainQueueModel queue1024 &&
      checksum4 == drainCursorModel cursor4State &&
      checksum48 == drainCursorModel cursor48State &&
      checksum192 == drainCursorModel cursor192State &&
      checksum1024 == drainCursorModel cursor1024State &&
      checksum4 == drainCursorCompact32 cursor4State &&
      checksum48 == drainCursorCompact32 cursor48State &&
      checksum192 == drainCursorCompact32 cursor192State &&
      checksum1024 == drainCursorCompact32 cursor1024State &&
      checksum4 == drainCursorCompact64 cursor4State &&
      checksum48 == drainCursorCompact64 cursor48State &&
      checksum192 == drainCursorCompact64 cursor192State &&
      checksum1024 == drainCursorCompact64 cursor1024State do
    throw (IO.userError "candidate model changed pipeline operation order")
  IO.println "pipeline_queue_validation=pass depths=4,48,192,1024 models=production,two_list,cursor,compact32,compact64 canonical_empty=pass"

  let iterations1 := targetPops
  let iterations4 := Nat.max 1 (targetPops / 4)
  let iterations48 := Nat.max 1 (targetPops / 48)
  let iterations192 := Nat.max 1 (targetPops / 192)
  let iterations1024 := Nat.max 1 (targetPops / 1024)
  let sink ← IO.mkRef 0
  let mut production1 := #[]
  let mut production4 := #[]
  let mut queue4Samples := #[]
  let mut cursor4 := #[]
  let mut compact324 := #[]
  let mut compact644 := #[]
  let mut production48 := #[]
  let mut queue48Samples := #[]
  let mut cursor48 := #[]
  let mut compact3248 := #[]
  let mut compact6448 := #[]
  let mut production192 := #[]
  let mut queue192Samples := #[]
  let mut cursor192 := #[]
  let mut compact32192 := #[]
  let mut compact64192 := #[]
  let mut production1024 := #[]
  let mut queue1024Samples := #[]
  let mut cursor1024 := #[]
  let mut compact321024 := #[]
  let mut compact641024 := #[]
  for _ in [0:rounds] do
    production1 := production1.push
      (← measureDrain sink drainProduction depth1 checksum1 iterations1)
    production4 := production4.push
      (← measureDrain sink drainProduction depth4 checksum4 iterations4)
    queue4Samples := queue4Samples.push
      (← measureDrain sink drainQueueModel queue4 checksum4 iterations4)
    cursor4 := cursor4.push
      (← measureDrain sink drainCursorModel cursor4State checksum4 iterations4)
    compact324 := compact324.push
      (← measureDrain sink drainCursorCompact32 cursor4State checksum4 iterations4)
    compact644 := compact644.push
      (← measureDrain sink drainCursorCompact64 cursor4State checksum4 iterations4)
    production48 := production48.push
      (← measureDrain sink drainProduction depth48 checksum48 iterations48)
    queue48Samples := queue48Samples.push
      (← measureDrain sink drainQueueModel queue48 checksum48 iterations48)
    cursor48 := cursor48.push
      (← measureDrain sink drainCursorModel cursor48State checksum48 iterations48)
    compact3248 := compact3248.push
      (← measureDrain sink drainCursorCompact32 cursor48State checksum48 iterations48)
    compact6448 := compact6448.push
      (← measureDrain sink drainCursorCompact64 cursor48State checksum48 iterations48)
    production192 := production192.push
      (← measureDrain sink drainProduction depth192 checksum192 iterations192)
    queue192Samples := queue192Samples.push
      (← measureDrain sink drainQueueModel queue192 checksum192 iterations192)
    cursor192 := cursor192.push
      (← measureDrain sink drainCursorModel cursor192State checksum192 iterations192)
    compact32192 := compact32192.push
      (← measureDrain sink drainCursorCompact32 cursor192State checksum192 iterations192)
    compact64192 := compact64192.push
      (← measureDrain sink drainCursorCompact64 cursor192State checksum192 iterations192)
    production1024 := production1024.push
      (← measureDrain sink drainProduction depth1024 checksum1024 iterations1024)
    queue1024Samples := queue1024Samples.push
      (← measureDrain sink drainQueueModel queue1024 checksum1024 iterations1024)
    cursor1024 := cursor1024.push
      (← measureDrain sink drainCursorModel cursor1024State checksum1024 iterations1024)
    compact321024 := compact321024.push
      (← measureDrain sink drainCursorCompact32 cursor1024State checksum1024 iterations1024)
    compact641024 := compact641024.push
      (← measureDrain sink drainCursorCompact64 cursor1024State checksum1024 iterations1024)
  IO.println s!"pipeline queue: {rounds} rounds, target {targetPops} pops per path"
  printSamples "pipeline_production_depth1" production1 iterations1
  printSamples "pipeline_production_depth4" production4 (iterations4 * 4)
  printSamples "pipeline_two_list_depth4" queue4Samples (iterations4 * 4)
  printSamples "pipeline_cursor_depth4" cursor4 (iterations4 * 4)
  printSamples "pipeline_compact32_depth4" compact324 (iterations4 * 4)
  printSamples "pipeline_compact64_depth4" compact644 (iterations4 * 4)
  printSamples "pipeline_production_depth48" production48 (iterations48 * 48)
  printSamples "pipeline_two_list_depth48" queue48Samples (iterations48 * 48)
  printSamples "pipeline_cursor_depth48" cursor48 (iterations48 * 48)
  printSamples "pipeline_compact32_depth48" compact3248 (iterations48 * 48)
  printSamples "pipeline_compact64_depth48" compact6448 (iterations48 * 48)
  printSamples "pipeline_production_depth192" production192 (iterations192 * 192)
  printSamples "pipeline_two_list_depth192" queue192Samples (iterations192 * 192)
  printSamples "pipeline_cursor_depth192" cursor192 (iterations192 * 192)
  printSamples "pipeline_compact32_depth192" compact32192 (iterations192 * 192)
  printSamples "pipeline_compact64_depth192" compact64192 (iterations192 * 192)
  printSamples "pipeline_production_depth1024" production1024 (iterations1024 * 1024)
  printSamples "pipeline_two_list_depth1024" queue1024Samples (iterations1024 * 1024)
  printSamples "pipeline_cursor_depth1024" cursor1024 (iterations1024 * 1024)
  printSamples "pipeline_compact32_depth1024" compact321024 (iterations1024 * 1024)
  printSamples "pipeline_compact64_depth1024" compact641024 (iterations1024 * 1024)
  IO.println "pipeline_steady_validation=pass depths=4,48,192 models=production,compact32,compact64 fifo=pass logical_size=pass bounded=pass canonical_empty=pass"
  let steadyExpected := steadyChecksum steadyOperations
  let mut steadyProduction4 := #[]
  let mut steadyCompact324 := #[]
  let mut steadyCompact644 := #[]
  let mut steadyProduction48 := #[]
  let mut steadyCompact3248 := #[]
  let mut steadyCompact6448 := #[]
  let mut steadyProduction192 := #[]
  let mut steadyCompact32192 := #[]
  let mut steadyCompact64192 := #[]
  for round in [0:rounds] do
    let (production4Elapsed, compact324Elapsed, compact644Elapsed) ←
      measureSteadyTriplet sink round 4 steadyOperations steadyExpected
    steadyProduction4 := steadyProduction4.push production4Elapsed
    steadyCompact324 := steadyCompact324.push compact324Elapsed
    steadyCompact644 := steadyCompact644.push compact644Elapsed
    let (production48Elapsed, compact3248Elapsed, compact6448Elapsed) ←
      measureSteadyTriplet sink round 48 steadyOperations steadyExpected
    steadyProduction48 := steadyProduction48.push production48Elapsed
    steadyCompact3248 := steadyCompact3248.push compact3248Elapsed
    steadyCompact6448 := steadyCompact6448.push compact6448Elapsed
    let (production192Elapsed, compact32192Elapsed, compact64192Elapsed) ←
      measureSteadyTriplet sink round 192 steadyOperations steadyExpected
    steadyProduction192 := steadyProduction192.push production192Elapsed
    steadyCompact32192 := steadyCompact32192.push compact32192Elapsed
    steadyCompact64192 := steadyCompact64192.push compact64192Elapsed
  IO.println s!"pipeline steady queue: {rounds} rounds, {steadyOperations} pop+push operations per path"
  printSteadySamples "pipeline_steady_production_depth4" steadyProduction4
    steadyOperations
  printSteadySamples "pipeline_steady_compact32_depth4" steadyCompact324
    steadyOperations
  printSteadySamples "pipeline_steady_compact64_depth4" steadyCompact644
    steadyOperations
  printSteadySamples "pipeline_steady_production_depth48" steadyProduction48
    steadyOperations
  printSteadySamples "pipeline_steady_compact32_depth48" steadyCompact3248
    steadyOperations
  printSteadySamples "pipeline_steady_compact64_depth48" steadyCompact6448
    steadyOperations
  printSteadySamples "pipeline_steady_production_depth192" steadyProduction192
    steadyOperations
  printSteadySamples "pipeline_steady_compact32_depth192" steadyCompact32192
    steadyOperations
  printSteadySamples "pipeline_steady_compact64_depth192" steadyCompact64192
    steadyOperations
  IO.println "pipeline_queue_checks=pass benchmark_kind=informative thresholds=none"
