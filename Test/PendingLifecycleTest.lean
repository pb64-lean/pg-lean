import Pg.Connection

/-!
# Pending-call completion ownership regression

Holds a successful span completion action across exact fatal detachment of a
mixed pending suffix. This freezes the ownership window between the reader's
atomic queue update and its later effect application before the pending-call
completion representation changes.
-/

open Pg
open Pg.Protocol

private def expect (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

private def makePendingCall (owner : Machine.OwnerId) (retainSpans : Bool) :
    IO PendingCall := do
  let completion ← IO.Promise.new
  let spanCompletion ←
    if retainSpans then
      some <$> (IO.Promise.new : IO (IO.Promise SpanCallResult))
    else
      pure none
  pure { owner, completion, spanCompletion }

private def taggedOps (owner : Machine.OwnerId) : List Machine.TaggedOp :=
  [{ owner, kind := .parse }, { owner, kind := .bind },
    { owner, kind := .execute }, { owner, kind := .sync }]

private def successfulSpanPrefix : Array Machine.SpanEvent := #[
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

def main : IO Unit := do
  let machine := (Machine.start { user := "delayed-pending-action-test" }).1
  let clearedCall : PendingCall := {
    owner := 99
    completion := ← IO.Promise.new }
  let first ← makePendingCall 0 true
  let second ← makePendingCall 1 false
  let third ← makePendingCall 2 true
  let fourth ← makePendingCall 3 false
  let some firstSpan := first.spanCompletion
    | throw (IO.userError "delayed pending action: first span promise missing")
  let some thirdSpan := third.spanCompletion
    | throw (IO.userError "delayed pending action: suffix span promise missing")
  let routing := ({} : CursorQueue Machine.TaggedOp)
    |>.pushList (taggedOps 0)
    |>.pushList (taggedOps 1)
    |>.pushList (taggedOps 2)
    |>.pushList (taggedOps 3)
  let pending := ({} : CursorQueue PendingCall)
    |>.push first |>.push second |>.push third |>.push fourth
  let state : ConnState := {
    machine, routing, pending, clearedCall, nextOwner := 4 }
  let fatal : Error := .fatal (.decode "delayed pending suffix")
  let sample ← ConnectionQueueBenchmark.resolveDelayedActionsAfterFailure
    state successfulSpanPrefix fatal
  expect (sample.detachedOwners == #[1, 2, 3] &&
      sample.detachedOrdinaryResolutions == 3 &&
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
  expectFatal "ordinary owner 1" second.completion.result?.get
  expectFatal "span owner 2" thirdSpan.result?.get
  expectFatal "ordinary owner 3" fourth.completion.result?.get
  expect (!(← first.completion.isResolved))
    "successful span unexpectedly resolved its unused ordinary promise"
  IO.println "pending-call delayed-action assertions passed"
