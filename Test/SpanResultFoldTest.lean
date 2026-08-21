import Pg.Connection
import Test.Support.Backend

/-!
# Routing-time retained-span result fold

Directed executable controls for the total fold theorem.  The fixtures are
deliberately broader than protocol-reachable prepared replies so ignored
events, last successful metadata, retained rows, and first-server-error
precedence remain frozen independently of the wire machine.
-/

open Pg
open Pg.Protocol
open Pg.TestSupport.Be

private def expect (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

private structure MaterializedSpanResult where
  columns : Array ColumnDesc
  rows : Array (Array (Option ByteArray))
  tag : String
  deriving BEq

private inductive MaterializedSpanOutcome where
  | ok (value : MaterializedSpanResult)
  | serverError (fields : ErrorFields)
  | otherError (message : String)
  deriving BEq

private def materializedSpanOutcome : Except Error SpanRows → MaterializedSpanOutcome
  | .ok value => .ok {
      columns := value.columns
      rows := value.rows.map (fun row => row.materialize)
      tag := value.tag }
  | .error (.server fields) => .serverError fields
  | .error error => .otherError (toString error)

def main : IO Unit := do
  let row := DataRowSpans.ofCells #[some "retained".toUTF8, none]
  let firstError : ErrorFields := {
    fields := #[(UInt8.ofNat 67, "22000"), (UInt8.ofNat 77, "first")] }
  let laterError : ErrorFields := {
    fields := #[(UInt8.ofNat 67, "XX000"), (UInt8.ofNat 77, "later")] }
  let emptyPayload : SpanCallPayload := { rows := #[row] }
  let metadataPayload : SpanCallPayload := {
    events := #[
      .parameterStatus "fold" "ignored",
      .rowDescription #[col "old" 23],
      .commandComplete "SELECT 0",
      .dataRow #[some "ignored-materialized-row".toUTF8],
      .emptyQuery,
      .rowDescription #[col "new" 25],
      .commandComplete "SELECT 1",
      .ready .idle]
    rows := #[row] }
  let errorPayload : SpanCallPayload := {
    events := #[
      .rowDescription #[col "before-error" 23],
      .errorResponse firstError,
      .rowDescription #[col "after-error" 25],
      .commandComplete "UPDATE 9",
      .errorResponse laterError,
      .ready .idle]
    rows := #[row] }
  let fixtures := #[emptyPayload, metadataPayload, errorPayload]
  let mut index := 0
  for payload in fixtures do
    expect (materializedSpanOutcome
          (Connection.SpanResultFold.candidate payload) ==
        materializedSpanOutcome
          (Connection.SpanResultFold.reference payload))
      s!"span result fold fixture {index}: candidate/reference mismatch"
    index := index + 1
  expect (materializedSpanOutcome
        (Connection.SpanResultFold.candidate emptyPayload) ==
      .ok {
        columns := #[]
        rows := #[#[some "retained".toUTF8, none]]
        tag := "" })
    "span result fold empty metadata"
  expect (materializedSpanOutcome
        (Connection.SpanResultFold.candidate metadataPayload) ==
      .ok {
        columns := #[col "new" 25]
        rows := #[#[some "retained".toUTF8, none]]
        tag := "SELECT 1" })
    "span result fold last successful metadata"
  expect (materializedSpanOutcome
        (Connection.SpanResultFold.candidate errorPayload) ==
      .serverError firstError)
    "span result fold first server error"
  IO.println "span result fold assertions passed"
