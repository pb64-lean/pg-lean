module

public import Std.Async.Timer
public import Pg.Pool

public section

namespace Pg

open Std.Async
open Pg.Protocol

namespace Transaction

inductive IsolationLevel where
  | readCommitted
  | repeatableRead
  | serializable
  deriving Repr, BEq, Inhabited

/-- Typed options for `BEGIN`.  PostgreSQL itself checks combinations such as
`DEFERRABLE`, which is useful only for serializable read-only transactions. -/
structure Options where
  isolation : IsolationLevel := .readCommitted
  readOnly : Bool := false
  deferrable : Bool := false
  deriving Repr, BEq, Inhabited

inductive Stage where
  | begin | action | commit | rollback
  | savepoint | rollbackToSavepoint | releaseSavepoint | status
  deriving Repr, BEq, Inhabited

/-- A transaction failure retains both the failed phase and PostgreSQL error.
`commitFailed` is deliberately separate: after a failed COMMIT the client does
not know whether the transaction landed. -/
inductive Failure where
  | commandFailed (stage : Stage) (error : Error)
  | actionFailed (error : Error)
  | commitFailed (error : Error)
  /-- The backend completed COMMIT without confirming it. PostgreSQL
  reports ROLLBACK when the callback consumed a statement error. -/
  | transactionAborted (tags : Array String)
  | connectionLost (stage : Stage) (error : Error)
  | cleanupFailed (stage : Stage) (primary cleanup : Error)
  | invalidState (actual : Option TxStatus)
  deriving Repr, Inhabited

namespace Failure

def error? : Failure → Option Error
  | .commandFailed _ e | .actionFailed e | .commitFailed e
  | .connectionLost _ e => some e
  | .cleanupFailed _ primary _ => some primary
  | .invalidState _ | .transactionAborted _ => none

end Failure

private def isConnectionLost : Error → Bool
  | .server _ | .rejected _ => false
  | _ => true

private def isolationSql : IsolationLevel → String
  | .readCommitted => "READ COMMITTED"
  | .repeatableRead => "REPEATABLE READ"
  | .serializable => "SERIALIZABLE"

def beginSql (options : Options) : String :=
  s!"BEGIN ISOLATION LEVEL {isolationSql options.isolation} {if options.readOnly then "READ ONLY" else "READ WRITE"} {if options.deferrable then "DEFERRABLE" else "NOT DEFERRABLE"}"

@[simp] theorem beginSql_default :
    beginSql {} =
      "BEGIN ISOLATION LEVEL READ COMMITTED READ WRITE NOT DEFERRABLE" := by
  rfl

@[simp] theorem beginSql_serializable_readOnly_deferrable :
    beginSql { isolation := .serializable, readOnly := true, deferrable := true } =
      "BEGIN ISOLATION LEVEL SERIALIZABLE READ ONLY DEFERRABLE" := by
  rfl

private def stageFailure (stage : Stage) (error : Error) : Failure :=
  if isConnectionLost error then .connectionLost stage error
  else .commandFailed stage error

private def execStage (conn : Connection) (stage : Stage) (sql : String) :
    Async (Except Failure Unit) := do
  match ← conn.exec sql with
  | .ok _ => pure (.ok ())
  | .error error => pure (.error (stageFailure stage error))

private def checkStatus (conn : Connection) (stage : Stage) (expected : TxStatus) :
    Async (Except Failure Unit) := do
  match ← conn.transactionStatusSnapshot with
  | .error error => return .error (.connectionLost stage error)
  | .ok status =>
    if status == some expected then return .ok ()
    conn.close
    return .error (.invalidState status)

private def rollbackAfter (conn : Connection) (primary : Error) :
    Async (Except Failure Unit) := do
  match ← conn.exec "ROLLBACK" with
  | .error cleanup =>
    if isConnectionLost cleanup then pure (.error (.connectionLost .rollback cleanup))
    else
      conn.close
      pure (.error (.cleanupFailed .rollback primary cleanup))
  | .ok _ => checkStatus conn .rollback .idle

/-- Establish a savepoint, execute `action`, and restore a usable transaction
before returning an action error.  It is an error to call this while idle. -/
def withSavepoint (conn : Connection)
    (action : Connection → Async (Except Error α)) :
    Async (Except Failure α) := do
  match ← conn.transactionStatusSnapshot with
  | .error error => return .error (.connectionLost .status error)
  | .ok (some .inTransaction) => pure ()
  | .ok (some .idle) => return .error (.invalidState (some .idle))
  | .ok initial =>
    conn.close
    return .error (.invalidState initial)
  let name ← conn.nextSavepointName
  match ← execStage conn .savepoint s!"SAVEPOINT {name}" with
  | .error failure =>
    unless (← conn.quiescentTransactionStatus?) == some .inTransaction do conn.close
    return .error failure
  | .ok () =>
    if let .error failure ← checkStatus conn .savepoint .inTransaction then
      return .error failure
  let result : Except IO.Error (Except Error α) ←
    try pure (Except.ok (← action conn)) catch e => pure (Except.error e)
  match result with
  | .error exception =>
    match ← conn.exec s!"ROLLBACK TO SAVEPOINT {name}" with
    | .ok _ =>
      match ← conn.exec s!"RELEASE SAVEPOINT {name}" with
      | .ok _ =>
        unless (← conn.quiescentTransactionStatus?) == some .inTransaction do conn.close
      | .error _ => conn.close
    | .error _ => conn.close
    throw exception
  | .ok (.ok value) =>
    match ← execStage conn .releaseSavepoint s!"RELEASE SAVEPOINT {name}" with
    | .ok () =>
      return (← checkStatus conn .releaseSavepoint .inTransaction).map (fun _ => value)
    | .error failure =>
      conn.close
      pure (.error failure)
  | .ok (.error primary) =>
    match ← conn.exec s!"ROLLBACK TO SAVEPOINT {name}" with
    | .error cleanup =>
      if isConnectionLost cleanup then return .error (.connectionLost .rollbackToSavepoint cleanup)
      conn.close
      return .error (.cleanupFailed .rollbackToSavepoint primary cleanup)
    | .ok _ => pure ()
    if let .error failure ← checkStatus conn .rollbackToSavepoint .inTransaction then
      return .error failure
    match ← conn.exec s!"RELEASE SAVEPOINT {name}" with
    | .error cleanup =>
      if isConnectionLost cleanup then pure (.error (.connectionLost .releaseSavepoint cleanup))
      else
        conn.close
        pure (.error (.cleanupFailed .releaseSavepoint primary cleanup))
    | .ok _ =>
      if let .error failure ← checkStatus conn .releaseSavepoint .inTransaction then
        return .error failure
      return .error (.actionFailed primary)

/-- Run a transaction on an already leased physical connection.  Calling it
inside a transaction nests through `withSavepoint`. -/
def withTransaction (conn : Connection) (options : Options := {})
    (action : Connection → Async (Except Error α)) :
    Async (Except Failure α) := do
  match ← conn.transactionStatusSnapshot with
  | .error error => return .error (.connectionLost .status error)
  | .ok (some .inTransaction) => return ← withSavepoint conn action
  | .ok (some .idle) => pure ()
  | .ok initial =>
    conn.close
    return .error (.invalidState initial)
  match ← execStage conn .begin (beginSql options) with
  | .error failure =>
    unless (← conn.quiescentTransactionStatus?) == some .idle do conn.close
    return .error failure
  | .ok () =>
    if let .error failure ← checkStatus conn .begin .inTransaction then
      return .error failure
  let result : Except IO.Error (Except Error α) ←
    try pure (Except.ok (← action conn)) catch e => pure (Except.error e)
  match result with
  | .error exception =>
    match ← conn.exec "ROLLBACK" with
    | .ok _ =>
      unless (← conn.quiescentTransactionStatus?) == some .idle do conn.close
    | .error _ => conn.close
    throw exception
  | .ok (.error primary) =>
    if isConnectionLost primary then
      pure (.error (.connectionLost .action primary))
    else
      match ← rollbackAfter conn primary with
      | .ok () => pure (.error (.actionFailed primary))
      | .error failure => pure (.error failure)
  | .ok (.ok value) =>
    match ← conn.commitTags with
    | .error error =>
      if isConnectionLost error then pure (.error (.connectionLost .commit error))
      else
        -- COMMIT errors have an unknown outcome.  A best-effort rollback is
        -- cleanup only and never changes this classification.
        match ← conn.exec "ROLLBACK" with
        | .ok _ =>
          unless (← conn.quiescentTransactionStatus?) == some .idle do conn.close
        | .error _ => conn.close
        pure (.error (.commitFailed error))
    | .ok tags =>
      -- A later disconnect cannot undo a confirmed ROLLBACK.
      unless tags == #["COMMIT"] do
        unless (← conn.quiescentTransactionStatus?) == some .idle do conn.close
        return .error (.transactionAborted tags)
      return (← checkStatus conn .commit .idle).map (fun _ => value)

/-- Pool entry point.  `withConnection` holds one physical session for the
whole transaction and releases or retires it after explicit cleanup. -/
def withPoolTransaction (pool : Pool) (options : Options := {})
    (action : Connection → Async (Except Error α)) :
    Async (Except Pool.Error (Except Failure α)) :=
  pool.withConnection fun conn => withTransaction conn options action

def defaultRetryableSqlState (state : String) : Bool :=
  state == "40001" || state == "40P01" || state == "57P01" ||
  state == "57P02" || state == "57P03" || state == "55P03" ||
  state.startsWith "08" || state.startsWith "53"

theorem requiredRetryableSqlStates :
    defaultRetryableSqlState "40001" = true ∧
    defaultRetryableSqlState "40P01" = true ∧
    defaultRetryableSqlState "08006" = true ∧
    defaultRetryableSqlState "57P01" = true ∧
    defaultRetryableSqlState "57P02" = true ∧
    defaultRetryableSqlState "57P03" = true ∧
    defaultRetryableSqlState "55P03" = true ∧
    defaultRetryableSqlState "53000" = true := by
  simp [defaultRetryableSqlState]

theorem representativeNonRetryableSqlStates :
    defaultRetryableSqlState "23505" = false ∧
    defaultRetryableSqlState "22000" = false ∧
    defaultRetryableSqlState "42601" = false := by
  simp [defaultRetryableSqlState]

theorem connectionExceptionClassRetryable (suffix : String) :
    defaultRetryableSqlState ("08" ++ suffix) = true := by
  simp [defaultRetryableSqlState]

theorem resourceClassRetryable (suffix : String) :
    defaultRetryableSqlState ("53" ++ suffix) = true := by
  simp [defaultRetryableSqlState]

abbrev RetryClassifier := Failure → Bool

def defaultRetryClassifier : RetryClassifier := fun failure =>
  match failure with
  -- Losing the connection while COMMIT is in flight has an ambiguous outcome:
  -- the server may have committed before the response was lost.  Retrying such
  -- a transaction is opt-in through a caller-supplied classifier.
  | .connectionLost .commit _ => false
  | .connectionLost _ _ => true
  | _ => failure.error?.bind Error.sqlState? |>.any defaultRetryableSqlState

@[simp] theorem defaultRetryClassifier_connectionLost_commit (error : Error) :
    defaultRetryClassifier (.connectionLost .commit error) = false := by
  rfl

theorem defaultRetryClassifier_connectionLost_of_ne_commit
    (stage : Stage) (error : Error) (h : stage ≠ .commit) :
    defaultRetryClassifier (.connectionLost stage error) = true := by
  cases stage <;> simp_all [defaultRetryClassifier]

structure RetryPolicy where
  maxAttempts : Nat := 3
  initialBackoffMs : Nat := 10
  maxBackoffMs : Nat := 1000
  jitter : Bool := false
  retryable : RetryClassifier := defaultRetryClassifier

/-- The effective attempt limit.  A policy always makes at least one attempt,
even when `maxAttempts` is configured as zero. -/
def RetryPolicy.attemptLimit (policy : RetryPolicy) : Nat :=
  max 1 policy.maxAttempts

@[simp] theorem RetryPolicy.one_le_attemptLimit (policy : RetryPolicy) :
    1 ≤ policy.attemptLimit := by
  exact Nat.le_max_left _ _

@[simp] theorem RetryPolicy.maxAttempts_le_attemptLimit (policy : RetryPolicy) :
    policy.maxAttempts ≤ policy.attemptLimit := by
  exact Nat.le_max_right _ _

@[simp] theorem RetryPolicy.attemptLimit_zero (policy : RetryPolicy)
    (h : policy.maxAttempts = 0) : policy.attemptLimit = 1 := by
  simp [RetryPolicy.attemptLimit, h]

@[simp] theorem RetryPolicy.default_attemptLimit :
    ({} : RetryPolicy).attemptLimit = 3 := by
  rfl

@[simp] theorem RetryPolicy.default_jitter_disabled :
    ({} : RetryPolicy).jitter = false := by
  rfl

inductive RetryFailure where
  | pool (error : Pool.Error)
  | transaction (failure : Failure)
  deriving Repr, Inhabited

structure RetryResult (α : Type) where
  attempts : Nat
  result : Except RetryFailure α

/-- Deterministic capped exponential delay after `attempt`. -/
def backoffMs (policy : RetryPolicy) (attempt : Nat) : Nat :=
  min policy.maxBackoffMs (policy.initialBackoffMs * 2 ^ (attempt - 1))

theorem backoffMs_le_maxBackoffMs (policy : RetryPolicy) (attempt : Nat) :
    backoffMs policy attempt ≤ policy.maxBackoffMs := by
  exact Nat.min_le_left _ _

@[simp] theorem backoffMs_firstAttempt (policy : RetryPolicy) :
    backoffMs policy 1 = min policy.maxBackoffMs policy.initialBackoffMs := by
  simp [backoffMs]

@[simp] theorem backoffMs_zeroCap (policy : RetryPolicy) (attempt : Nat)
    (h : policy.maxBackoffMs = 0) : backoffMs policy attempt = 0 := by
  simp [backoffMs, h]

private def sleepBeforeRetry (policy : RetryPolicy) (attempt : Nat) : Async Unit := do
  let delay := backoffMs policy attempt
  let delay ← if policy.jitter && delay > 0 then do
      let bytes ← IO.getRandomBytes 8
      let sample := bytes.foldl (fun n b => n * 256 + b.toNat) 0
      pure (sample % (delay + 1))
    else pure delay
  if delay > 0 then
    Std.Async.sleep (Std.Time.Millisecond.Offset.ofNat delay)

/-- Retry whole transactions, outside the lease.  The callback may run more
than once and therefore must not perform observable non-database side effects. -/
def withRetry (pool : Pool) (options : Options := {}) (policy : RetryPolicy := {})
    (action : Connection → Async (Except Error α)) : Async (RetryResult α) := do
  let limit := policy.attemptLimit
  for attempt in [1:limit + 1] do
    match ← withPoolTransaction pool options action with
    | .error error =>
      match error with
      | .connect _ =>
        if attempt < limit then sleepBeforeRetry policy attempt
        else return { attempts := attempt, result := .error (.pool error) }
      | _ => return { attempts := attempt, result := .error (.pool error) }
    | .ok (.ok value) => return { attempts := attempt, result := .ok value }
    | .ok (.error failure) =>
      if attempt < limit && policy.retryable failure then
        sleepBeforeRetry policy attempt
      else
        return { attempts := attempt, result := .error (.transaction failure) }
  pure { attempts := limit, result := .error (.pool (.invariantViolation "retry loop")) }

end Transaction

namespace Connection

/-- Method-style connection transaction entry point. -/
def withTransaction (conn : Connection) (options : Transaction.Options := {})
    (action : Connection → Async (Except Error α)) :=
  Transaction.withTransaction conn options action

/-- Method-style scoped savepoint entry point. -/
def withSavepoint (conn : Connection)
    (action : Connection → Async (Except Error α)) :=
  Transaction.withSavepoint conn action

end Connection

namespace Pool

/-- Pool transaction entry point; one lease is held for the full callback. -/
def withTransaction (pool : Pool) (options : Transaction.Options := {})
    (action : Connection → Async (Except Pg.Error α)) :=
  Transaction.withPoolTransaction pool options action

/-- Pool-only retry entry point.  Every attempt obtains a fresh lease. -/
def withTransactionRetry (pool : Pool) (options : Transaction.Options := {})
    (policy : Transaction.RetryPolicy := {})
    (action : Connection → Async (Except Pg.Error α)) :=
  Transaction.withRetry pool options policy action

end Pool
end Pg
