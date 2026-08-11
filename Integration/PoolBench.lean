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
`SELECT 1` and `pg_sleep(1ms)`.  On Linux, trial and median lines also report
process-wide client CPU time per successful request using `/proc/self/stat`.

Set `PG_POOL_BENCH_DIRECT_SIZE=64` to add an opt-in diagnostic with one worker
per dedicated connection.  Comparing it with `pool-64` isolates pool checkout
and return overhead without changing the standard benchmark matrix.

Set `LEAN_NUM_THREADS` to pin the Lean runtime scheduler width for reproducible
runs.  Leaving it unset retains Lean's hardware-derived default.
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
  directSize : Nat := 0
  cpuTicksPerSecond : Option Nat := none
  leanNumThreads : Option Nat := none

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
  /-- Process-wide user plus system CPU consumed during the measured window. -/
  clientCpuNs : Option Nat := none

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
  | direct (size : Nat)
  deriving BEq

def Mode.label : Mode → String
  | .shared => "shared-direct"
  | .pool size => s!"pool-{size}"
  | .direct size => s!"dedicated-{size}"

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

private def cpuNsPerRequest? (r : TrialResult) : Option Nat := do
  guard (r.successes != 0)
  let cpuNs ← r.clientCpuNs
  pure (cpuNs / r.successes)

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
  let cpu := match cpuNsPerRequest? r, r.clientCpuNs with
    | some perRequest, some total =>
      s!" client_cpu_us_per_request={formatMicros perRequest}" ++
        s!" client_cpu_cores={fixedRatio total r.elapsedNs 2}"
    | _, _ => ""
  s!"successes={r.successes} errors={r.errors} iops={formatIops r} " ++
    s!"mean_us={formatMicros meanNs} p50_us={formatMicros (percentile sorted 50)} " ++
    s!"p95_us={formatMicros (percentile sorted 95)} backends={unique r.backendPids |>.size} " ++
    s!"pids=[{pids}]{cpu}"

/-- Parse process-wide user and system CPU ticks from Linux `/proc/[pid]/stat`.
The command name is parenthesized and is permitted to contain spaces or `)`,
so fields are taken after the final `) ` rather than by splitting the full
record on whitespace.  In that suffix, `utime` and `stime` are fields 11 and
12 respectively (fields 14 and 15 in the complete record). -/
private def parseProcessCpuTicks (stat : String) : Option Nat := do
  let suffix ← (stat.splitOn ") ").getLast?
  let fields := suffix.trimAscii.toString.split Char.isWhitespace |>.toList
  let user ← fields[11]?.bind (fun field => field.toString.toNat?)
  let system ← fields[12]?.bind (fun field => field.toString.toNat?)
  pure (user + system)

private def readProcessCpuTicks : IO (Option Nat) := do
  try
    pure (parseProcessCpuTicks (← IO.FS.readFile "/proc/self/stat"))
  catch _ =>
    pure none

/-- Discover Linux's userspace clock frequency once, outside all measured
windows.  This deliberately uses only Lean's standard process and filesystem
APIs; the benchmark does not add a native FFI dependency. -/
private def detectCpuTicksPerSecond : IO (Option Nat) := do
  if (← readProcessCpuTicks).isNone then
    return none
  try
    let output ← IO.Process.output { cmd := "getconf", args := #["CLK_TCK"] }
    if output.exitCode != 0 then
      pure none
    else
      pure output.stdout.trimAscii.toString.toNat?
  catch _ =>
    pure none

private def elapsedCpuNs (ticksPerSecond before after : Option Nat) : Option Nat := do
  let frequency ← ticksPerSecond
  let started ← before
  let finished ← after
  guard (frequency != 0 && started <= finished)
  pure ((finished - started) * 1000000000 / frequency)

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

private def runRequestsWindow (cpuTicksPerSecond : Option Nat) (durationMs : Nat)
    (requests : Array (Unit → Async Bool)) :
    Async TrialResult := do
  let cpuStarted ← readProcessCpuTicks
  let started ← IO.monoNanosNow
  let deadline := started + durationMs * 1000000
  let mut tasks := #[]
  for request in requests do
    tasks := tasks.push (← Async.toIO (worker request deadline))
  -- Resolve workers with O(1)-amortized pushes, then stop both clocks before
  -- combining their latency arrays.  `WorkerResult.merge` necessarily copies
  -- retained samples; putting that reporting work inside the window would
  -- charge benchmark aggregation to the PostgreSQL client.
  let mut workerResults := #[]
  for task in tasks do
    workerResults := workerResults.push (← Async.ofAsyncTask task)
  let finished ← IO.monoNanosNow
  let cpuFinished ← readProcessCpuTicks
  let result := workerResults.foldl WorkerResult.merge {}
  pure {
    successes := result.latenciesNs.size
    errors := result.errors
    elapsedNs := finished - started
    latenciesNs := result.latenciesNs
    backendPids := #[]
    clientCpuNs := elapsedCpuNs cpuTicksPerSecond cpuStarted cpuFinished }

private def runWindow (cfg : BenchConfig) (request : Unit → Async Bool) :
    Async TrialResult :=
  runRequestsWindow cfg.cpuTicksPerSecond cfg.durationMs (Array.replicate cfg.workers request)

private def runWarmup (cfg : BenchConfig) (requests : Array (Unit → Async Bool)) : Async Unit := do
  let _ ← runRequestsWindow cfg.cpuTicksPerSecond cfg.warmupMs requests
  pure ()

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

private def closeConnection (conn : Connection) : Async Unit := do
  try conn.close catch _ => pure ()

private def closeConnections (connections : Array Connection) : Async Unit := do
  -- A failed close must not prevent the remaining sessions from being closed.
  for conn in connections do
    closeConnection conn

private def closePool (pool : Pool) : Async Unit := do
  try pool.close catch _ => pure ()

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
  try
    let pid ← queryPid conn
    let request := fun () => querySucceeded conn workload.sql
    runWarmup cfg (Array.replicate cfg.workers request)
    let measured ← runWindow cfg request
    pure { measured with backendPids := pid.toArray }
  finally
    closeConnection conn

private def openPool (cfg : BenchConfig) (size : Nat) : Async Pool := do
  match ← Pool.connectUri cfg.url { size, acquireTimeoutMs := cfg.acquireTimeoutMs } with
  | .ok pool => pure pool
  | .error e => throw (IO.userError s!"pool-{size} startup failed: {e}")

private def runPoolTrial (cfg : BenchConfig) (workload : Workload) (size : Nat) :
    Async TrialResult := do
  let pool ← openPool cfg size
  try
    let pids ← poolPids pool size
    let request := fun () => do
      match ← pool.withConnection (querySucceeded · workload.sql) with
      | .ok succeeded => pure succeeded
      | .error _ => pure false
    runWarmup cfg (Array.replicate cfg.workers request)
    let measured ← runWindow cfg request
    pure { measured with backendPids := pids }
  finally
    closePool pool

private def openDedicated (cfg : BenchConfig) (size : Nat) : Async (Array Connection) := do
  -- Resolve every opening task even after a failure, then close all successful
  -- peers.  This keeps an opt-in diagnostic failure from leaking sessions.
  let mut tasks : Array (AsyncTask (Except IO.Error Connection)) := #[]
  for _ in [0:size] do
    let opening : Async (Except IO.Error Connection) := do
      try
        pure (Except.ok (← connectUri cfg.url))
      catch e =>
        pure (Except.error e)
    tasks := tasks.push (← Async.toIO opening)
  let mut connections := #[]
  let mut failure : Option IO.Error := none
  for task in tasks do
    match ← Async.ofAsyncTask task with
    | .ok conn => connections := connections.push conn
    | .error e => if failure.isNone then failure := some e
  if let some e := failure then
    closeConnections connections
    throw e
  pure connections

private def runDirectTrial (cfg : BenchConfig) (workload : Workload) (size : Nat) :
    Async TrialResult := do
  let connections ← openDedicated cfg size
  try
    let mut pids := #[]
    for conn in connections do
      if let some pid ← queryPid conn then
        pids := pids.push pid
    let requests := connections.map fun conn => fun () => querySucceeded conn workload.sql
    runWarmup cfg requests
    let measured ← runRequestsWindow cfg.cpuTicksPerSecond cfg.durationMs requests
    pure { measured with backendPids := unique pids }
  finally
    closeConnections connections

private def runTrial (cfg : BenchConfig) (workload : Workload) (mode : Mode) :
    Async TrialResult :=
  match mode with
  | .shared => runSharedTrial cfg workload
  | .pool size => runPoolTrial cfg workload size
  | .direct size => runDirectTrial cfg workload size

private def median (values : Array Nat) : Nat :=
  if values.isEmpty then 0 else
    let sorted := values.qsort (· < ·)
    sorted[sorted.size / 2]!

structure CaseSummary where
  workload : Workload
  mode : Mode
  medianIopsMilli : Nat
  errors : Nat
  medianClientCpuNsPerRequest : Option Nat := none

private def formatIopsMilli (iopsMilli : Nat) : String :=
  fixedRatio iopsMilli 1000 1

private def runCase (cfg : BenchConfig) (workload : Workload) (mode : Mode) :
    Async CaseSummary := do
  let mut iops := #[]
  let mut clientCpu := #[]
  let mut errors := 0
  for trial in [1:cfg.trials + 1] do
    let result ← runTrial cfg workload mode
    IO.println s!"trial workload={workload.label} mode={mode.label} n={trial} {describe result}"
    iops := iops.push result.iopsMilli
    if let some ns := cpuNsPerRequest? result then
      clientCpu := clientCpu.push ns
    errors := errors + result.errors
  -- Retain only aggregates once each trial has printed.  Keeping every
  -- latency sample from earlier trials introduces GC pauses into later
  -- measurements and makes the width comparison depend on run order.
  let summary : CaseSummary := {
    workload, mode, errors, medianIopsMilli := median iops
    medianClientCpuNsPerRequest := if clientCpu.isEmpty then none else some (median clientCpu) }
  let cpu := summary.medianClientCpuNsPerRequest.map
    (fun ns => s!" client_cpu_us_per_request={formatMicros ns}") |>.getD ""
  IO.println (s!"median workload={workload.label} mode={mode.label} " ++
    s!"iops={formatIopsMilli summary.medianIopsMilli}{cpu}")
  pure summary

private def envNat (name : String) (fallback : Nat) : IO Nat := do
  match ← IO.getEnv name with
  | none => pure fallback
  | some value =>
    match value.toNat? with
    | some n => pure n
    | none => throw (IO.userError s!"{name} must be a natural number, got {value}")

private def envNat? (name : String) : IO (Option Nat) := do
  match ← IO.getEnv name with
  | none => pure none
  | some value =>
    match value.toNat? with
    | some n => pure (some n)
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
    sizes := ← envSizes
    directSize := ← envNat "PG_POOL_BENCH_DIRECT_SIZE" 0
    cpuTicksPerSecond := ← detectCpuTicksPerSecond
    leanNumThreads := ← envNat? "LEAN_NUM_THREADS" }
  if cfg.workers == 0 || cfg.trials == 0 || cfg.durationMs == 0 ||
      cfg.sizes.isEmpty || cfg.sizes.any (· == 0) then
    throw (IO.userError "workers, trials, duration, and every pool size must be positive")
  if cfg.directSize != 0 && cfg.directSize != cfg.workers then
    throw (IO.userError (
      "PG_POOL_BENCH_DIRECT_SIZE must be zero or equal PG_POOL_BENCH_WORKERS " ++
      "(the diagnostic assigns exactly one worker to each connection)"))
  pure cfg

private def benchmark : Async UInt32 := do
  let cfg ← loadConfig
  IO.println (s!"config warmup_ms={cfg.warmupMs} duration_ms={cfg.durationMs} " ++
    s!"workers={cfg.workers} trials={cfg.trials} " ++
    s!"acquire_timeout_ms={cfg.acquireTimeoutMs} sizes={repr cfg.sizes} " ++
    s!"lean_num_threads={cfg.leanNumThreads.map toString |>.getD "hardware-default"} " ++
    s!"client_cpu={if cfg.cpuTicksPerSecond.isSome then "proc-self-stat" else "unavailable"}" ++
    (if cfg.directSize == 0 then "" else s!" direct_size={cfg.directSize}"))
  let mut summaries := #[]
  for workload in #[Workload.selectOne, Workload.sleepOneMs] do
    summaries := summaries.push (← runCase cfg workload .shared)
    if cfg.directSize != 0 then
      summaries := summaries.push (← runCase cfg workload (.direct cfg.directSize))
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
