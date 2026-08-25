import Pg.Transaction

open Pg
open Pg.Protocol
open Pg.Transaction

def expect (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

def serverError (state : String) : Pg.Error :=
  .server { fields := #[(UInt8.ofNat 'C'.toNat, state)] }

theorem serializationActionFailureRetries :
    defaultRetryClassifier (.actionFailed (serverError "40001")) = true := by
  simp [defaultRetryClassifier, Failure.error?, serverError,
    Error.sqlState?, ErrorFields.sqlState?, ErrorFields.find?,
    defaultRetryableSqlState]

theorem uniqueViolationActionFailureDoesNotRetry :
    defaultRetryClassifier (.actionFailed (serverError "23505")) = false := by
  simp [defaultRetryClassifier, Failure.error?, serverError,
    Error.sqlState?, ErrorFields.sqlState?, ErrorFields.find?,
    defaultRetryableSqlState]

theorem ambiguousCommitConnectionLossDoesNotRetry :
    defaultRetryClassifier (.connectionLost .commit .disconnected) = false := by
  rfl

theorem preCommitConnectionLossRetries :
    defaultRetryClassifier (.connectionLost .action .disconnected) = true := by
  rfl

theorem configuredBackoffIsCapped :
    backoffMs { initialBackoffMs := 10, maxBackoffMs := 25 } 3 = 25 := by
  rfl

def main : IO Unit := do
  expect (beginSql {} ==
    "BEGIN ISOLATION LEVEL READ COMMITTED READ WRITE NOT DEFERRABLE")
    "default BEGIN rendering"
  expect (beginSql {
      isolation := .serializable, readOnly := true, deferrable := true } ==
    "BEGIN ISOLATION LEVEL SERIALIZABLE READ ONLY DEFERRABLE")
    "serializable BEGIN rendering"
  for state in #["40001", "40P01", "08006", "57P01", "57P02", "57P03",
      "55P03", "53000"] do
    expect (defaultRetryableSqlState state) s!"{state} should retry"
  for state in #["23505", "22000", "42601"] do
    expect (!defaultRetryableSqlState state) s!"{state} must not retry"
  expect (!defaultRetryClassifier (.connectionLost .commit .disconnected))
    "ambiguous connection loss during COMMIT must not retry by default"
  expect (defaultRetryClassifier (.connectionLost .action .disconnected))
    "connection loss before COMMIT should retry"
  expect (defaultRetryClassifier (.actionFailed (serverError "40001")))
    "serialization action failure should retry"
  expect (!defaultRetryClassifier (.actionFailed (serverError "23505")))
    "unique violation must not retry"
  expect (({ maxAttempts := 0 } : RetryPolicy).attemptLimit == 1)
    "zero configured attempts still makes one attempt"
  expect (({} : RetryPolicy).attemptLimit == 3)
    "default attempt limit"
  expect (backoffMs { initialBackoffMs := 10, maxBackoffMs := 25 } 1 == 10)
    "first backoff"
  expect (backoffMs { initialBackoffMs := 10, maxBackoffMs := 25 } 3 == 25)
    "backoff cap"
  IO.println "transaction tests passed"
