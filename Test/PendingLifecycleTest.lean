import Pg.Connection

/-!
# Pending-call completion ownership regression

Holds successful span and ordinary completion actions across exact fatal
detachment of a mixed pending suffix. This freezes the ownership window
between the reader's atomic queue update and its later effect application
while checking that each tagged pending-call mode owns exactly one terminal
completion and ordinary COPY resources fail and close with their call.
-/

open Pg
open Pg.Protocol

private def expect (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

private def taggedOps (owner : Machine.OwnerId) : List Machine.TaggedOp :=
  [{ owner, kind := .parse }, { owner, kind := .bind },
    { owner, kind := .execute }, { owner, kind := .sync }]

private def successfulExtendedPrefix : Array Machine.SpanEvent := #[
  .event .parseComplete,
  .event .bindComplete,
  .event (.rowDescription #[]),
  .dataRow (DataRowSpans.ofCells #[some "delayed-prefix".toUTF8]),
  .event (.commandComplete "SELECT 1"),
  .event (.ready .idle)]

private def expectFatal (label : String) (result : Option (Except Error α)) : IO Unit :=
  match result with
  | some (.error (.fatal (.decode message))) =>
    expect (message == "delayed pending suffix") s!"{label}: fatal diagnostic"
  | _ => throw (IO.userError s!"{label}: fatal result changed")

/-- Hold an ordinary success action while failing a COPY-shaped live suffix.
The helper resolves the suffix first, so the prefix can succeed afterward only
if routing transferred its promise into a completion action before replacing
the consumed physical slot with `.cleared`. -/
private def ordinaryCopyLifecycleCheck : IO Unit := do
  let machine := (Machine.start { user := "delayed-ordinary-copy-test" }).1
  let prefixCompletion : IO.Promise (Except Error (Array Machine.Event)) ←
    IO.Promise.new
  let copyCompletion : IO.Promise (Except Error (Array Machine.Event)) ←
    IO.Promise.new
  let copyStarted : IO.Promise (Except Error Machine.CopyInfo) ← IO.Promise.new
  let copyData : Std.CloseableChannel ByteArray ← Std.CloseableChannel.new
  let prefixCall : PendingCall := .ordinary 0 prefixCompletion none none
  let copySuffix : PendingCall :=
    .ordinary 1 copyCompletion (some copyStarted) (some copyData)
  let routing := ({} : CursorQueue Machine.TaggedOp)
    |>.pushList (taggedOps 0)
    |>.pushList (taggedOps 1)
  let pending := ({} : CursorQueue PendingCall).push prefixCall |>.push copySuffix
  let state : ConnState := { machine, routing, pending, nextOwner := 2 }
  let fatal : Error := .fatal (.decode "delayed pending suffix")
  let sample ← ConnectionQueueBenchmark.resolveDelayedActionsAfterFailure
    state successfulExtendedPrefix fatal
  expect (sample.detachedOwners == #[1] &&
      sample.detachedOrdinaryResolutions == 1 &&
      sample.detachedSpanResolutions == 0 &&
      sample.delayedOrdinaryCompletions == 1 &&
      sample.delayedSpanCompletions == 0 &&
      sample.delayedEventCount == 6 && sample.delayedRowCount == 0 &&
      sample.sideActions == 0 && sample.next.life == .closed &&
      sample.next.routing.isEmpty && sample.next.pending.isEmpty &&
      sample.next.activeEvents.isEmpty && sample.next.activeSpanRows.isEmpty)
    "delayed ordinary/COPY action summary"
  let expectedEvents : Array Machine.Event := #[
    .parseComplete,
    .bindComplete,
    .rowDescription #[],
    .dataRow #[some "delayed-prefix".toUTF8],
    .commandComplete "SELECT 1",
    .ready .idle]
  match prefixCompletion.result?.get with
  | some (.ok events) =>
    expect (events == expectedEvents) "delayed ordinary prefix success payload"
  | some (.error error) =>
    throw (IO.userError s!"delayed ordinary prefix failed: {toString error}")
  | none => throw (IO.userError "delayed ordinary prefix promise dropped")
  expectFatal "COPY terminal completion" copyCompletion.result?.get
  expectFatal "COPY start completion" copyStarted.result?.get
  expect (← copyData.isClosed) "COPY data channel remained open after fatal detach"
  expect ((← copyData.tryRecv).isNone)
    "COPY data channel retained unexpected bytes after fatal detach"
  expect (!(← copyData.trySend "late-copy-data".toUTF8))
    "COPY data channel accepted bytes after fatal detach"

/-- Resolve a fully successful mixed pair in either admission order. The
recorded modes observe resolution calls directly, independent of promise
scheduler timing. -/
private def mixedSuccessLifecycleCheck (spanFirst : Bool) : IO Unit := do
  let label := if spanFirst then "span then ordinary" else "ordinary then span"
  let machine := (Machine.start { user := "mixed-success-action-test" }).1
  let spanCompletion : IO.Promise SpanCallResult ← IO.Promise.new
  let ordinaryCompletion : IO.Promise (Except Error (Array Machine.Event)) ←
    IO.Promise.new
  let first : PendingCall :=
    if spanFirst then .spans 0 spanCompletion
    else .ordinary 0 ordinaryCompletion none none
  let second : PendingCall :=
    if spanFirst then .ordinary 1 ordinaryCompletion none none
    else .spans 1 spanCompletion
  let routing := ({} : CursorQueue Machine.TaggedOp)
    |>.pushList (taggedOps 0)
    |>.pushList (taggedOps 1)
  let pending := ({} : CursorQueue PendingCall).push first |>.push second
  let state : ConnState := { machine, routing, pending, nextOwner := 2 }
  let fatal : Error := .fatal (.decode "delayed pending suffix")
  let (sample, completionModes) ←
    ConnectionQueueBenchmark.resolveDelayedActionsAfterFailureWithModes state
      (successfulExtendedPrefix.append successfulExtendedPrefix) fatal
  expect (sample.detachedOwners.isEmpty &&
      sample.detachedOrdinaryResolutions == 0 &&
      sample.detachedSpanResolutions == 0 &&
      sample.delayedOrdinaryCompletions == 1 &&
      sample.delayedSpanCompletions == 1 && completionModes == #[false, true] &&
      sample.delayedEventCount == 11 && sample.delayedRowCount == 1 &&
      sample.sideActions == 0 && sample.next.life == .closed &&
      sample.next.nextOwner == 2 && sample.next.exclusiveOwner.isNone &&
      sample.next.routing.isEmpty && sample.next.pending.isEmpty &&
      sample.next.activeEvents.isEmpty && sample.next.activeSpanRows.isEmpty)
    s!"{label}: mixed successful action summary"
  let expectedOrdinaryEvents : Array Machine.Event := #[
    .parseComplete,
    .bindComplete,
    .rowDescription #[],
    .dataRow #[some "delayed-prefix".toUTF8],
    .commandComplete "SELECT 1",
    .ready .idle]
  match ordinaryCompletion.result?.get with
  | some (.ok events) =>
    expect (events == expectedOrdinaryEvents) s!"{label}: ordinary payload"
  | some (.error error) =>
    throw (IO.userError s!"{label}: ordinary completion failed: {toString error}")
  | none => throw (IO.userError s!"{label}: ordinary promise dropped")
  let expectedSpanEvents : Array Machine.Event := #[
    .parseComplete,
    .bindComplete,
    .rowDescription #[],
    .commandComplete "SELECT 1",
    .ready .idle]
  match spanCompletion.result?.get with
  | some (.ok payload) =>
    expect (payload.events == expectedSpanEvents && payload.rows.size == 1)
      s!"{label}: span payload summary"
    expect (payload.rows[0]!.materialize == #[some "delayed-prefix".toUTF8])
      s!"{label}: retained span row"
  | some (.error error) =>
    throw (IO.userError s!"{label}: span completion failed: {toString error}")
  | none => throw (IO.userError s!"{label}: span promise dropped")

def main : IO Unit := do
  let machine := (Machine.start { user := "delayed-pending-action-test" }).1
  let firstSpan : IO.Promise SpanCallResult ← IO.Promise.new
  let secondCompletion ← IO.Promise.new
  let thirdSpan : IO.Promise SpanCallResult ← IO.Promise.new
  let fourthCompletion ← IO.Promise.new
  let first : PendingCall := .spans 0 firstSpan
  let second : PendingCall := .ordinary 1 secondCompletion none none
  let third : PendingCall := .spans 2 thirdSpan
  let fourth : PendingCall := .ordinary 3 fourthCompletion none none
  let routing := ({} : CursorQueue Machine.TaggedOp)
    |>.pushList (taggedOps 0)
    |>.pushList (taggedOps 1)
    |>.pushList (taggedOps 2)
    |>.pushList (taggedOps 3)
  let pending := ({} : CursorQueue PendingCall)
    |>.push first |>.push second |>.push third |>.push fourth
  let state : ConnState := {
    machine, routing, pending, nextOwner := 4 }
  let fatal : Error := .fatal (.decode "delayed pending suffix")
  let sample ← ConnectionQueueBenchmark.resolveDelayedActionsAfterFailure
    state successfulExtendedPrefix fatal
  expect (sample.detachedOwners == #[1, 2, 3] &&
      sample.detachedOrdinaryResolutions == 2 &&
      sample.detachedSpanResolutions == 1 &&
      sample.delayedOrdinaryCompletions == 0 &&
      sample.delayedSpanCompletions == 1 &&
      sample.delayedEventCount == 5 && sample.delayedRowCount == 1 &&
      sample.sideActions == 0 && sample.next.life == .closed &&
      sample.next.routing.isEmpty && sample.next.pending.isEmpty &&
      sample.next.activeEvents.isEmpty && sample.next.activeSpanRows.isEmpty)
    "delayed pending action summary"
  match firstSpan.result?.get with
  | some (.ok payload) =>
    expect (payload.events.size == 5 && payload.rows.size == 1)
      "delayed pending prefix payload"
  | some (.error error) =>
    throw (IO.userError s!"delayed pending prefix failed: {toString error}")
  | none => throw (IO.userError "delayed pending prefix promise dropped")
  expectFatal "ordinary owner 1" secondCompletion.result?.get
  expectFatal "span owner 2" thirdSpan.result?.get
  expectFatal "ordinary owner 3" fourthCompletion.result?.get
  mixedSuccessLifecycleCheck true
  mixedSuccessLifecycleCheck false
  ordinaryCopyLifecycleCheck
  IO.println "pending-call delayed-action assertions passed"
