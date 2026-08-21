import Pg.Connection

/-!
# PostgreSQL pending-call lifecycle benchmark

Focused counter harness for the production-shaped lifecycle

```
Promise.new → PendingCall → CursorQueue → terminal route → resolve → await
```

Ordinary and retained-span modes use the same extended-query routing shape so
the completion representation is the deliberate difference.  The selected
mode alone is warmed and repeated.  Promise construction occurs inside the
repeated loop; consumed queue slots use the immediate `.cleared` constructor.

Example:

```
PG_PENDING_CALL_BENCH_MODE=span_4 \
PG_PENDING_CALL_BENCH_CALLS=1000000 \
  bazel run -c opt //Integration:pending_call_bench
```
-/

open Pg
open Pg.Protocol

private inductive CompletionMode where
  | ordinary
  | spans
  deriving BEq

private structure Selection where
  label : String
  mode : CompletionMode
  depth : Nat

private structure GroupSample where
  next : ConnState
  awaitChecksum : Nat
  ordinaryCompletions : Nat
  spanCompletions : Nat
  eventCount : Nat
  rowCount : Nat
  sideActions : Nat

private structure RunSample where
  next : ConnState
  checksum : Nat

private def selection? (name : String) : Option Selection :=
  match name with
  | "ordinary_1" => some { label := name, mode := .ordinary, depth := 1 }
  | "ordinary_4" => some { label := name, mode := .ordinary, depth := 4 }
  | "span_1" => some { label := name, mode := .spans, depth := 1 }
  | "span_4" => some { label := name, mode := .spans, depth := 4 }
  | _ => none

private def envString (name fallback : String) : IO String := do
  let value ← IO.getEnv name
  pure (value.getD fallback)

private def envPositiveNat (name : String) (fallback : Nat) : IO Nat := do
  let raw ← envString name (toString fallback)
  let some value := raw.toNat?
    | throw (IO.userError s!"{name} must be a positive decimal integer")
  unless value > 0 do
    throw (IO.userError s!"{name} must be positive")
  pure value

private def taggedOps (owner : Machine.OwnerId) : List Machine.TaggedOp :=
  [{ owner, kind := .bind }, { owner, kind := .describePortal },
    { owner, kind := .execute }, { owner, kind := .sync }]

private def terminalEvents (depth : Nat) : Array Machine.SpanEvent := Id.run do
  let mut events := Array.emptyWithCapacity (depth * 4)
  for _ in [0:depth] do
    events := events.push (.event .bindComplete)
    events := events.push (.event (.rowDescription #[]))
    events := events.push (.event (.commandComplete "SELECT 0"))
    events := events.push (.event (.ready .idle))
  return events

private def makeInitialState : ConnState :=
  let machine := (Machine.start { user := "pending-call-benchmark" }).1
  { machine }

private def enqueueOrdinary (initial : ConnState) (depth : Nat) :
    IO (ConnState × Array (IO.Promise (Except Error (Array Machine.Event)))) := do
  let mut routing := initial.routing
  let mut pending := initial.pending
  let mut completions := #[]
  for offset in [0:depth] do
    let owner := initial.nextOwner + offset
    let completion ← IO.Promise.new
    let call : PendingCall := .ordinary owner completion none none
    routing := routing.pushList (taggedOps owner)
    pending := pending.push call
    completions := completions.push completion
  pure ({ initial with
    routing
    pending
    nextOwner := initial.nextOwner + depth }, completions)

private def enqueueSpans (initial : ConnState) (depth : Nat) :
    IO (ConnState × Array (IO.Promise SpanCallResult)) := do
  let mut routing := initial.routing
  let mut pending := initial.pending
  let mut completions := #[]
  for offset in [0:depth] do
    let owner := initial.nextOwner + offset
    let spanCompletion ← IO.Promise.new
    let call : PendingCall := .spans owner spanCompletion
    routing := routing.pushList (taggedOps owner)
    pending := pending.push call
    completions := completions.push spanCompletion
  pure ({ initial with
    routing
    pending
    nextOwner := initial.nextOwner + depth }, completions)

private def awaitOrdinary
    (promise : IO.Promise (Except Error (Array Machine.Event))) :
    IO (Except Error (Array Machine.Event)) := do
  let task := promise.result?.map (sync := true) fun
    | some result =>
      (Except.ok result : Except IO.Error (Except Error (Array Machine.Event)))
    | none => Except.error (IO.userError
        "pending-call ordinary completion promise was dropped")
  match task.get with
  | .ok result => pure result
  | .error error => throw error

private def awaitSpan (promise : IO.Promise SpanCallResult) : IO SpanCallResult := do
  let task := promise.result?.map (sync := true) fun
    | some result => (Except.ok result : Except IO.Error SpanCallResult)
    | none => Except.error (IO.userError
        "pending-call span completion promise was dropped")
  match task.get with
  | .ok result => pure result
  | .error error => throw error

private def eventDigest (events : Array Machine.Event) : Nat :=
  events.foldl (init := events.size * 101) fun digest event =>
    match event with
    | .bindComplete => digest + 1009
    | .rowDescription columns => digest + 1013 + columns.size
    | .commandComplete tag => digest + 1019 + tag.length
    | .ready .idle => digest + 1021
    | _ => digest + 1000003

private def ordinaryResultDigest
    (result : Except Error (Array Machine.Event)) : IO Nat :=
  match result with
  | .ok events => pure (3001 + eventDigest events)
  | .error error => throw (IO.userError s!"unexpected ordinary result: {repr error}")

private def spanResultDigest (result : SpanCallResult) : IO Nat :=
  match result with
  | .ok value =>
    -- The direct result represents the same prepared success sequence without
    -- carrying its BindComplete/metadata/Ready array through the Promise or
    -- rescanning that array after await.
    let logicalEventDigest := 4 * 101 + 1009 +
      (1013 + value.columns.size) + (1019 + value.tag.length) + 1021
    pure (4001 + logicalEventDigest + value.rows.size * 1031)
  | .error error => throw (IO.userError s!"unexpected span result: {repr error}")

@[noinline] private def runOrdinaryGroup (initial : ConnState)
    (events : @& Array Machine.SpanEvent) (depth : Nat) : IO GroupSample := do
  let (queued, completions) ← enqueueOrdinary initial depth
  let routed ← ConnectionQueueBenchmark.routeResolvePendingCalls queued events
  let mut awaitChecksum := 0
  for completion in completions do
    awaitChecksum := awaitChecksum +
      (← ordinaryResultDigest (← awaitOrdinary completion))
  pure {
    next := routed.next
    awaitChecksum
    ordinaryCompletions := routed.ordinaryCompletions
    spanCompletions := routed.spanCompletions
    eventCount := routed.eventCount
    rowCount := routed.rowCount
    sideActions := routed.sideActions }

@[noinline] private def runSpanGroup (initial : ConnState)
    (events : @& Array Machine.SpanEvent) (depth : Nat) : IO GroupSample := do
  let (queued, completions) ← enqueueSpans initial depth
  let routed ← ConnectionQueueBenchmark.routeResolvePendingCalls queued events
  let mut awaitChecksum := 0
  for completion in completions do
    awaitChecksum := awaitChecksum + (← spanResultDigest (← awaitSpan completion))
  pure {
    next := routed.next
    awaitChecksum
    ordinaryCompletions := routed.ordinaryCompletions
    spanCompletions := routed.spanCompletions
    eventCount := routed.eventCount
    rowCount := routed.rowCount
    sideActions := routed.sideActions }

private def groupDigest (sample : @& GroupSample) : Nat :=
  -- Keep the historical checksum stable while direct span completions no
  -- longer retain those four logical prepared-response events.
  let logicalEventCount := sample.eventCount + sample.spanCompletions * 4
  sample.awaitChecksum + sample.ordinaryCompletions * 37 +
    sample.spanCompletions * 41 + logicalEventCount * 43 +
    sample.rowCount * 47 + sample.sideActions * 53

@[noinline] private def runOrdinary (initial : ConnState)
    (events : @& Array Machine.SpanEvent) (depth groups : Nat) : IO RunSample := do
  let mut next := initial
  let mut checksum := 0
  for _ in [0:groups] do
    let sample ← runOrdinaryGroup next events depth
    checksum := checksum + groupDigest sample
    next := sample.next
  pure { next, checksum }

@[noinline] private def runSpans (initial : ConnState)
    (events : @& Array Machine.SpanEvent) (depth groups : Nat) : IO RunSample := do
  let mut next := initial
  let mut checksum := 0
  for _ in [0:groups] do
    let sample ← runSpanGroup next events depth
    checksum := checksum + groupDigest sample
    next := sample.next
  pure { next, checksum }

private def runSelected (selection : @& Selection)
    (events : @& Array Machine.SpanEvent) (calls : Nat) : IO RunSample := do
  let initial := makeInitialState
  let groups := calls / selection.depth
  match selection.mode with
  | .ordinary => runOrdinary initial events selection.depth groups
  | .spans => runSpans initial events selection.depth groups

private def expectedEvents : Array Machine.Event := #[
  .bindComplete,
  .rowDescription #[],
  .commandComplete "SELECT 0",
  .ready .idle]

private def expectedCallDigest (mode : CompletionMode) : Nat :=
  match mode with
  | .ordinary => 3001 + eventDigest expectedEvents
  | .spans => 4001 + eventDigest expectedEvents

private def expectedGroupDigest (selection : @& Selection) : Nat :=
  let route := match selection.mode with
    | .ordinary => selection.depth * 37 + selection.depth * 4 * 43
    | .spans => selection.depth * 41 + selection.depth * 4 * 43
  selection.depth * expectedCallDigest selection.mode + route

private def canonicalEmpty (st : @& ConnState) : Bool :=
  st.routing.isEmpty && st.pending.isEmpty && st.activeEvents.isEmpty &&
    st.activeSpanRows.isEmpty && st.routing.data.isEmpty &&
    st.routing.head == 0 && st.pending.data.isEmpty && st.pending.head == 0

private def validateRun (selection : @& Selection) (calls : Nat)
    (sample : @& RunSample) : IO Unit := do
  let groups := calls / selection.depth
  let expected := expectedGroupDigest selection * groups
  unless sample.checksum == expected do
    throw (IO.userError s!"{selection.label}: checksum {sample.checksum} != {expected}")
  unless sample.next.nextOwner == calls && canonicalEmpty sample.next &&
      sample.next.life == .open && sample.next.exclusiveOwner.isNone do
    throw (IO.userError s!"{selection.label}: lifecycle did not end canonically")

private def preflight (selection : @& Selection)
    (events : @& Array Machine.SpanEvent) : IO Unit := do
  let initial := makeInitialState
  let sample ← match selection.mode with
    | .ordinary => runOrdinaryGroup initial events selection.depth
    | .spans => runSpanGroup initial events selection.depth
  let expectedOrdinary := if selection.mode == .ordinary then selection.depth else 0
  let expectedSpans := if selection.mode == .spans then selection.depth else 0
  let expectedEventCount :=
    if selection.mode == .ordinary then selection.depth * 4 else 0
  unless sample.ordinaryCompletions == expectedOrdinary &&
      sample.spanCompletions == expectedSpans &&
      sample.eventCount == expectedEventCount && sample.rowCount == 0 &&
      sample.sideActions == 0 && sample.awaitChecksum ==
        selection.depth * expectedCallDigest selection.mode &&
      sample.next.nextOwner == selection.depth && canonicalEmpty sample.next do
    throw (IO.userError s!"{selection.label}: preflight lifecycle mismatch")

def main : IO Unit := do
  let modeName ← envString "PG_PENDING_CALL_BENCH_MODE" "span_1"
  let some selection := selection? modeName
    | throw (IO.userError
        "PG_PENDING_CALL_BENCH_MODE must be ordinary_1, ordinary_4, span_1, or span_4")
  let calls ← envPositiveNat "PG_PENDING_CALL_BENCH_CALLS" 1000000
  let warmupCalls ← envPositiveNat "PG_PENDING_CALL_BENCH_WARMUP_CALLS" 100
  unless calls % selection.depth == 0 do
    throw (IO.userError "PG_PENDING_CALL_BENCH_CALLS must be divisible by mode depth")
  unless warmupCalls % selection.depth == 0 do
    throw (IO.userError
      "PG_PENDING_CALL_BENCH_WARMUP_CALLS must be divisible by mode depth")
  let events := terminalEvents selection.depth
  preflight selection events
  let warmup ← runSelected selection events warmupCalls
  validateRun selection warmupCalls warmup
  let measured ← runSelected selection events calls
  validateRun selection calls measured
  IO.println <| s!"benchmark=postgres_pending_call_v1 mode={selection.label} " ++
    s!"depth={selection.depth} calls={calls} groups={calls / selection.depth} " ++
    s!"warmup_calls={warmupCalls} checksum={measured.checksum}"
  IO.println <| "pending_call_validation=pass wire_terminal_events_per_call=4 " ++
    "retained_span_completion_events=0 rows_per_call=0 " ++
    "canonical_empty=pass side_actions=0"
