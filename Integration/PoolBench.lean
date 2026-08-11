import Pg.Pool
import Pg.Types.Codec

/-!
Opt-in PostgreSQL connection-pool throughput benchmark.  It deliberately is
not a `bazel test`: the default matrix runs for several minutes and needs a
real server.

Run `scripts/pg-pool-bench.sh [17|18]`, or point it at an existing server:

```
PG_URL=postgres://... bazel run -c opt //Integration:pg_pool_bench
```

The benchmark compares 64 callers sharing one pipelined physical connection
with fixed pools of 1/2/4/8/16/32/64 connections.  Every configuration gets a
one-second warmup and three independent eight-second measured trials for both
`SELECT 1` and `pg_sleep(1ms)`.
-/

open Pg
open Std.Async

structure BenchConfig where
  url : String
  warmupMs : Nat := 1000
  durationMs : Nat := 8000
  workers : Nat := 64
  trials : Nat := 3
  acquireTimeoutMs : Nat := 0
  sizes : Array Nat := #[1, 2, 4, 8, 16, 32, 64]

structure WorkerResult where
  latenciesNs : Array Nat := #[]
  errors : Nat := 0

def WorkerResult.merge (a b : WorkerResult) : WorkerResult :=
  { latenciesNs := a.latenciesNs ++ b.latenciesNs
    errors := a.errors + b.errors }

structure TrialResult where
  successes : Nat
  errors : Nat
  elapsedNs : Nat
  latenciesNs : Array Nat
  backendPids : Array Int

def TrialResult.iopsMilli (r : TrialResult) : Nat :=
  if r.elapsedNs == 0 then 0 else r.successes * 1000000000000 / r.elapsedNs

inductive Workload where
  | selectOne
  | sleepOneMs
  deriving BEq

def Workload.label : Workload → String
  | .selectOne => "select1"
  | .sleepOneMs => "sleep1ms"

def Workload.sql : Workload → String
  | .selectOne => "SELECT 1"
  | .sleepOneMs => "SELECT pg_sleep(0.001)"

inductive Mode where
  | shared
  | pool (size : Nat)
  deriving BEq

def Mode.label : Mode → String
  | .shared => "shared-direct"
  | .pool size => s!"pool-{size}"

private def zeros (n : Nat) : String :=
  String.ofList (List.replicate n '0')

/-- Render `num / den` with a stable number of decimal places, without using
floating point in the measurement path. -/
private def fixedRatio (num den : Nat) (digits : Nat) : String :=
  if den == 0 then
    "0"
  else
    let scale := 10 ^ digits
    let scaled := num * scale / den
    let whole := scaled / scale
    if digits == 0 then
      toString whole
    else
      let fraction := toString (scaled % scale)
      s!"{whole}.{zeros (digits - fraction.length)}{fraction}"

private def formatIops (r : TrialResult) : String :=
  fixedRatio (r.successes * 1000000000) r.elapsedNs 1

private def formatMicros (ns : Nat) : String :=
  fixedRatio ns 1000 3

private def unique [BEq α] (xs : Array α) : Array α :=
  xs.foldl (fun out x => if out.contains x then out else out.push x) #[]

private def percentile (sorted : Array Nat) (percent : Nat) : Nat :=
  if sorted.isEmpty then
    0
  else
    -- Nearest-rank percentile, with a zero-based final index.
    let rank := (sorted.size * percent + 99) / 100
    sorted[(max 1 rank) - 1]!

private def describe (r : TrialResult) : String :=
  let sorted := r.latenciesNs.qsort (· < ·)
  let totalNs := r.latenciesNs.foldl (· + ·) 0
  let meanNs := if r.successes == 0 then 0 else totalNs / r.successes
  let pids := String.intercalate "," ((unique r.backendPids).toList.map toString)
  s!"successes={r.successes} errors={r.errors} iops={formatIops r} " ++
    s!"mean_us={formatMicros meanNs} p50_us={formatMicros (percentile sorted 50)} " ++
    s!"p95_us={formatMicros (percentile sorted 95)} backends={unique r.backendPids |>.size} " ++
    s!"pids=[{pids}]"

private partial def worker (request : Unit → Async Bool) (deadlineNs : Nat) :
    Async WorkerResult := do
  let mut latencies := #[]
  let mut errors := 0
  while (← IO.monoNanosNow) < deadlineNs do
    let started ← IO.monoNanosNow
    let succeeded ← try request () catch _ => pure false
    let finished ← IO.monoNanosNow
    if succeeded then
      latencies := latencies.push (finished - started)
    else
      errors := errors + 1
  pure { latenciesNs := latencies, errors }

private def runWindow (workers durationMs : Nat) (request : Unit → Async Bool) :
    Async TrialResult := do
  let started ← IO.monoNanosNow
  let deadline := started + durationMs * 1000000
  let mut tasks := #[]
  for _ in [0:workers] do
    tasks := tasks.push (← Async.toIO (worker request deadline))
  let mut result : WorkerResult := {}
  for task in tasks do
    result := result.merge (← Async.ofAsyncTask task)
  let finished ← IO.monoNanosNow
  pure {
    successes := result.latenciesNs.size
    errors := result.errors
    elapsedNs := finished - started
    latenciesNs := result.latenciesNs
    backendPids := #[] }

private def querySucceeded (conn : Connection) (sql : String) : Async Bool := do
  match ← conn.query sql with
  | .ok _ => pure true
  | .error _ => pure false

private def queryPid (conn : Connection) (holdMs : Nat := 0) : Async (Option Int) := do
  let sql := if holdMs == 0 then
      "SELECT pg_backend_pid()"
    else
      s!"SELECT pg_backend_pid(), pg_sleep({holdMs}::float8 / 1000.0)"
  match ← conn.query sql with
  | .error _ => pure none
  | .ok results =>
    pure ((results[0]!.get (α := Int) 0 0).toOption)

private def poolPids (pool : Pool) (size : Nat) : Async (Array Int) := do
  -- Holding every lease briefly makes this report the physical concurrency
  -- actually available, without changing either measured workload.
  let mut tasks := #[]
  for _ in [0:size] do
    tasks := tasks.push (← Async.toIO do
      match ← pool.withConnection (queryPid · 50) with
      | .ok pid => pure pid
      | .error _ => pure none)
  let mut pids := #[]
  for task in tasks do
    if let some pid ← Async.ofAsyncTask task then
      pids := pids.push pid
  pure (unique pids)

private def runSharedTrial (cfg : BenchConfig) (workload : Workload) : Async TrialResult := do
  let conn ← connectUri cfg.url
  let pid ← queryPid conn
  let request := fun () => querySucceeded conn workload.sql
  let _ ← runWindow cfg.workers cfg.warmupMs request
  let measured ← runWindow cfg.workers cfg.durationMs request
  conn.close
  pure { measured with backendPids := pid.toArray }

private def openPool (cfg : BenchConfig) (size : Nat) : Async Pool := do
  match ← Pool.connectUri cfg.url { size, acquireTimeoutMs := cfg.acquireTimeoutMs } with
  | .ok pool => pure pool
  | .error e => throw (IO.userError s!"pool-{size} startup failed: {e}")

private def runPoolTrial (cfg : BenchConfig) (workload : Workload) (size : Nat) :
    Async TrialResult := do
  let pool ← openPool cfg size
  let pids ← poolPids pool size
  let request := fun () => do
    match ← pool.withConnection (querySucceeded · workload.sql) with
    | .ok succeeded => pure succeeded
    | .error _ => pure false
  let _ ← runWindow cfg.workers cfg.warmupMs request
  let measured ← runWindow cfg.workers cfg.durationMs request
  pool.close
  pure { measured with backendPids := pids }

private def runTrial (cfg : BenchConfig) (workload : Workload) (mode : Mode) :
    Async TrialResult :=
  match mode with
  | .shared => runSharedTrial cfg workload
  | .pool size => runPoolTrial cfg workload size

private def median (values : Array Nat) : Nat :=
  if values.isEmpty then 0 else
    let sorted := values.qsort (· < ·)
    sorted[sorted.size / 2]!

structure CaseSummary where
  workload : Workload
  mode : Mode
  medianIopsMilli : Nat
  errors : Nat

private def formatIopsMilli (iopsMilli : Nat) : String :=
  fixedRatio iopsMilli 1000 1

private def runCase (cfg : BenchConfig) (workload : Workload) (mode : Mode) :
    Async CaseSummary := do
  let mut iops := #[]
  let mut errors := 0
  for trial in [1:cfg.trials + 1] do
    let result ← runTrial cfg workload mode
    IO.println s!"trial workload={workload.label} mode={mode.label} n={trial} {describe result}"
    iops := iops.push result.iopsMilli
    errors := errors + result.errors
  -- Retain only aggregates once each trial has printed.  Keeping every
  -- latency sample from earlier trials introduces GC pauses into later
  -- measurements and makes the width comparison depend on run order.
  let summary : CaseSummary := {
    workload, mode, errors, medianIopsMilli := median iops }
  IO.println (s!"median workload={workload.label} mode={mode.label} " ++
    s!"iops={formatIopsMilli summary.medianIopsMilli}")
  pure summary

private def envNat (name : String) (fallback : Nat) : IO Nat := do
  match ← IO.getEnv name with
  | none => pure fallback
  | some value =>
    match value.toNat? with
    | some n => pure n
    | none => throw (IO.userError s!"{name} must be a natural number, got {value}")

private def envSizes : IO (Array Nat) := do
  let raw := (← IO.getEnv "PG_POOL_BENCH_SIZES").getD "1,2,4,8,16,32,64"
  let mut sizes := #[]
  for value in raw.splitOn "," do
    match value.trimAscii.toString.toNat? with
    | some n => sizes := sizes.push n
    | none => throw (IO.userError s!"invalid pool size in PG_POOL_BENCH_SIZES: {value}")
  pure sizes

private def loadConfig : IO BenchConfig := do
  let some url ← IO.getEnv "PG_URL"
    | throw (IO.userError "PG_URL is not set")
  let cfg : BenchConfig := {
    url
    warmupMs := ← envNat "PG_POOL_BENCH_WARMUP_MS" 1000
    durationMs := ← envNat "PG_POOL_BENCH_DURATION_MS" 8000
    workers := ← envNat "PG_POOL_BENCH_WORKERS" 64
    trials := ← envNat "PG_POOL_BENCH_TRIALS" 3
    acquireTimeoutMs := ← envNat "PG_POOL_BENCH_ACQUIRE_TIMEOUT_MS" 0
    sizes := ← envSizes }
  if cfg.workers == 0 || cfg.trials == 0 || cfg.durationMs == 0 ||
      cfg.sizes.isEmpty || cfg.sizes.any (· == 0) then
    throw (IO.userError "workers, trials, duration, and every pool size must be positive")
  pure cfg

private def benchmark : Async UInt32 := do
  let cfg ← loadConfig
  IO.println (s!"config warmup_ms={cfg.warmupMs} duration_ms={cfg.durationMs} " ++
    s!"workers={cfg.workers} trials={cfg.trials} " ++
    s!"acquire_timeout_ms={cfg.acquireTimeoutMs} sizes={repr cfg.sizes}")
  let mut summaries := #[]
  for workload in #[Workload.selectOne, Workload.sleepOneMs] do
    summaries := summaries.push (← runCase cfg workload .shared)
    for size in cfg.sizes do
      summaries := summaries.push (← runCase cfg workload (.pool size))

  let candidates := summaries.filter (fun x => x.mode matches .pool _)
  let best := candidates.foldl (fun best next =>
    match best with
    | none => some next
    | some old => if old.medianIopsMilli < next.medianIopsMilli then some next else some old) none
  if let some best := best then
    let heading := if cfg.durationMs == 8000 then "MAX_8S_MEDIAN" else "MAX_WINDOW_MEDIAN"
    IO.println (s!"{heading} duration_ms={cfg.durationMs} " ++
      s!"workload={best.workload.label} mode={best.mode.label} " ++
      s!"iops={formatIopsMilli best.medianIopsMilli}")

  let bestSelect := (summaries.filter fun summary =>
      summary.workload == .selectOne && summary.mode matches .pool _).foldl
    (fun best next => match best with
      | none => some next
      | some old => if old.medianIopsMilli < next.medianIopsMilli then some next else some old) none
  if let some best := bestSelect then
    IO.println (s!"BEST_SELECT1 mode={best.mode.label} " ++
      s!"median_iops={formatIopsMilli best.medianIopsMilli}")

  let sharedSleep := summaries.find? fun summary =>
    summary.workload == .sleepOneMs && summary.mode == .shared
  let poolFourSleep := summaries.find? fun summary =>
    summary.workload == .sleepOneMs && summary.mode == .pool 4
  match sharedSleep, poolFourSleep with
  | some shared, some pooled =>
    let ratio := fixedRatio pooled.medianIopsMilli shared.medianIopsMilli 2
    let verdict := if pooled.medianIopsMilli * 10 >= shared.medianIopsMilli * 30 then
        "PASS"
      else
        "OBSERVED"
    IO.println (s!"POOL4_SLEEP_SCALING {verdict} ratio={ratio}x " ++
      s!"shared_iops={formatIopsMilli shared.medianIopsMilli} " ++
      s!"pool4_iops={formatIopsMilli pooled.medianIopsMilli} target=3.00x")
  | _, _ =>
    IO.println "POOL4_SLEEP_SCALING SKIPPED (pool size 4 not selected)"

  let errors := summaries.foldl (fun total summary => total + summary.errors) 0
  if errors == 0 then
    pure 0
  else
    IO.eprintln s!"benchmark observed {errors} request error(s)"
    pure 1

def main : IO UInt32 :=
  Async.block benchmark
