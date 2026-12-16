import Std.Async.TCP
import Pg.Transaction
import Test.Support.Backend

/-!
Hermetic transaction-combinator tests over a strict PostgreSQL loopback peer.
The scripted peer validates every simple-query string and chooses each
`ReadyForQuery` status, so these tests cover command pairing as well as the
result value returned by the async shell.
-/

open Std.Async
open Pg
open Pg.Protocol
open Pg.Transaction
open Pg.TestSupport
open Pg.TestSupport.Be

def expect (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

private def runAsync (action : Async α) : IO α := action.block

partial def readAtLeast (client : TCP.Socket.Client) (n : Nat)
    (acc : ByteArray := ByteArray.empty) : IO ByteArray := do
  if acc.size ≥ n then return acc
  match ← (client.recv? 8192).block with
  | none => throw (IO.userError "transaction fake server: unexpected EOF")
  | some chunk => readAtLeast client n (acc ++ chunk)

def readStartup (client : TCP.Socket.Client) : IO Unit := do
  let head ← readAtLeast client 4
  let some len := getUInt32? head 0
    | throw (IO.userError "transaction fake server: short startup")
  let startup ← readAtLeast client len.toNat head
  expect (getUInt32? startup 4 == some protocolVersion)
    "transaction fake server: startup version"

structure ServerConn where
  client : TCP.Socket.Client
  pending : IO.Ref (Array RawMessage)
  decode : IO.Ref DecodeState

def ServerConn.mk' (client : TCP.Socket.Client) : IO ServerConn := do
  pure { client, pending := ← IO.mkRef #[], decode := ← IO.mkRef {} }

partial def ServerConn.readMsg (conn : ServerConn) : IO RawMessage := do
  let queued ← conn.pending.get
  if !queued.isEmpty then
    conn.pending.set (queued.extract 1 queued.size)
    return queued[0]!
  match ← (conn.client.recv? 8192).block with
  | none => throw (IO.userError "transaction fake server: unexpected EOF")
  | some chunk =>
    let state ← conn.decode.get
    match state.feed chunk with
    | .error error =>
      throw (IO.userError s!"transaction fake server: decode failed: {error}")
    | .ok fed =>
      let (messages, rest) := fed.take
      conn.decode.set rest
      conn.pending.set messages
      conn.readMsg

def send (client : TCP.Socket.Client) (bytes : ByteArray) : IO Unit :=
  (client.send bytes).block

def queryText (message : RawMessage) : String :=
  (String.fromUTF8?
    (message.payload.extract 0 (message.payload.size - 1))).getD ""

def mkServer : IO (TCP.Socket.Server × UInt16) := do
  let server ← TCP.Socket.Server.mk
  server.bind (.v4 {
    addr := Std.Net.IPv4Addr.ofParts 127 0 0 1
    port := 0 })
  server.listen 16
  match ← server.getSockName with
  | .v4 address => pure (server, address.port)
  | .v6 _ =>
    throw (IO.userError "transaction fake server: unexpected IPv6 loopback")

def connectConfig (port : UInt16) : ConnectConfig :=
  { host := "127.0.0.1", port, user := "transaction-test"
    connectTimeoutMs := 1000 }

def openPool (port : UInt16) : IO Pool := do
  match ← runAsync (Pool.connect (connectConfig port) {
      size := 1, acquireTimeoutMs := 1000, maxWaiters := 4 }) with
  | .ok pool => pure pool
  | .error error =>
    throw (IO.userError s!"transaction test pool failed to connect: {error}")

inductive ScriptReply where
  | success (tag : String) (status : Char)
  | successThenBadFrame (tag : String) (status : Char)
  | tagThenDisconnect (tag : String)
  | serverError (sqlState message : String) (status : Char)
  | disconnect

structure ScriptStep where
  sql : String
  reply : ScriptReply

def command (sql : String) (tag : String) (status : Char) : ScriptStep :=
  { sql, reply := .success tag status }

def serverFailure (sql sqlState message : String) (status : Char) : ScriptStep :=
  { sql, reply := .serverError sqlState message status }

def drop (sql : String) : ScriptStep :=
  { sql, reply := .disconnect }

def shutdownIgnoringErrors (client : TCP.Socket.Client) : IO Unit := do
  try (client.shutdown).block catch _ => pure ()

def serveScriptedClient (client : TCP.Socket.Client) (steps : Array ScriptStep)
    (backendId : Nat := 0) : IO Unit := do
  try
    readStartup client
    let conn ← ServerConn.mk' client
    send client (authOk ++ backendKeyData (UInt32.ofNat (1000 + backendId))
      (putUInt32 ByteArray.empty (UInt32.ofNat backendId)) ++ readyForQuery 'I')
    for step in steps do
      let message ← conn.readMsg
      expect (message.tag == 81)
        s!"transaction fake server: expected Query for {step.sql}"
      let actual := queryText message
      expect (actual == step.sql)
        s!"transaction fake server: got SQL {repr actual}, expected {repr step.sql}"
      match step.reply with
      | .success tag status =>
        send client (commandComplete tag ++ readyForQuery status)
      | .successThenBadFrame tag status =>
        -- One write puts an invalid frame length immediately after ReadyForQuery.
        send client (commandComplete tag ++ readyForQuery status ++
          putUInt32 (ByteArray.empty.push 90) 3)
        shutdownIgnoringErrors client
        return
      | .tagThenDisconnect tag =>
        send client (commandComplete tag)
        shutdownIgnoringErrors client
        return
      | .serverError sqlState message status =>
        send client (errorResponse "ERROR" sqlState message ++ readyForQuery status)
      | .disconnect =>
        shutdownIgnoringErrors client
        return
    let terminate ← conn.readMsg
    expect (terminate.tag == 88)
      "transaction fake server: expected Terminate after script"
    shutdownIgnoringErrors client
  catch error =>
    shutdownIgnoringErrors client
    throw error

def serveScript (server : TCP.Socket.Server) (steps : Array ScriptStep) : IO Unit := do
  let client ← server.accept.block
  serveScriptedClient client steps

def expectSettledPool (pool : Pool) (expectedIdle : Nat)
    (label : String) : IO Unit := do
  let stats ← runAsync (Pool.stats pool)
  expect (stats.configuredSize == 1) s!"{label}: configured size changed"
  expect (stats.idle == expectedIdle) s!"{label}: wrong idle count {stats.idle}"
  expect (stats.active == 0) s!"{label}: leaked active lease"
  expect (stats.opening == 0) s!"{label}: connection still opening"
  expect (stats.retiring == 0) s!"{label}: connection still retiring"
  expect (stats.queuedWaiters == 0) s!"{label}: leaked queued waiter"
  expect (!stats.closing) s!"{label}: pool closed early"

def finishServer (task : Task (Except IO.Error Unit)) (label : String) : IO Unit := do
  match task.get with
  | .ok () => pure ()
  | .error error => throw (IO.userError s!"{label}: fake server failed: {error}")

def runPoolCase (label : String) (expectedIdle : Nat)
    (serverAction : TCP.Socket.Server → IO Unit) (body : Pool → IO Unit) : IO Unit := do
  let (server, port) ← mkServer
  let serverTask ← IO.asTask (serverAction server)
  let pool ← openPool port
  let bodyResult : Except IO.Error Unit ←
    try
      body pool
      expectSettledPool pool expectedIdle label
      pure (Except.ok ())
    catch error => pure (Except.error error)
  let closeResult : Except IO.Error Unit ←
    try
      runAsync (Pool.close pool)
      pure (Except.ok ())
    catch error => pure (Except.error error)
  let serverResult := serverTask.get
  match serverResult with
  | .error error =>
    throw (IO.userError s!"{label}: fake server failed: {error}")
  | .ok () => pure ()
  match closeResult with
  | .error error => throw (IO.userError s!"{label}: pool close failed: {error}")
  | .ok () => pure ()
  match bodyResult with
  | .error error => throw (IO.userError s!"{label}: {error}")
  | .ok () => pure ()

def runScriptCase (label : String) (steps : Array ScriptStep)
    (expectedIdle : Nat := 1) (body : Pool → IO Unit) : IO Unit :=
  runPoolCase label expectedIdle (fun server => serveScript server steps) body

def defaultBegin : String := beginSql {}

def commitSuccessTest : IO Unit :=
  runScriptCase "commit success" #[
      command defaultBegin "BEGIN" 'T',
      command "DO WORK" "UPDATE 1" 'T',
      command "COMMIT" "COMMIT" 'I'] 1 fun pool => do
    match ← runAsync <| withPoolTransaction pool {} fun conn => conn.exec "DO WORK" with
    | .ok (.ok tags) => expect (tags == #["UPDATE 1"]) "commit success: action value"
    | .ok (.error failure) =>
      throw (IO.userError s!"commit success: transaction failed: {repr failure}")
    | .error error => throw (IO.userError s!"commit success: pool error: {error}")

def actionFailureRollbackTest : IO Unit :=
  runScriptCase "action failure rollback" #[
      command defaultBegin "BEGIN" 'T',
      serverFailure "ACTION FAILS" "23505" "duplicate key" 'E',
      command "ROLLBACK" "ROLLBACK" 'I'] 1 fun pool => do
    match ← runAsync <| withPoolTransaction pool {} fun conn => conn.exec "ACTION FAILS" with
    | .ok (.error (.actionFailed error)) =>
      expect (error.sqlState? == some "23505")
        "action failure rollback: primary SQLSTATE was not retained"
    | .ok (.error other) =>
      throw (IO.userError s!"action failure rollback: wrong failure {repr other}")
    | .ok (.ok _) => throw (IO.userError "action failure rollback: succeeded")
    | .error error =>
      throw (IO.userError s!"action failure rollback: pool error: {error}")

def commitFailureClassificationTest : IO Unit :=
  runScriptCase "commit failure classification" #[
      command defaultBegin "BEGIN" 'T',
      serverFailure "COMMIT" "40001" "serialization at commit" 'I',
      command "ROLLBACK" "ROLLBACK" 'I'] 1 fun pool => do
    match ← runAsync <| withPoolTransaction pool {} fun _ =>
        pure (.ok (41 + 1) : Except Pg.Error Nat) with
    | .ok (.error (.commitFailed error)) =>
      expect (error.sqlState? == some "40001")
        "commit failure classification: SQLSTATE"
    | .ok (.error other) =>
      throw (IO.userError s!"commit failure classification: wrong failure {repr other}")
    | .ok (.ok _) => throw (IO.userError "commit failure classification: succeeded")
    | .error error =>
      throw (IO.userError s!"commit failure classification: pool error: {error}")

def consumedErrorAbortsCommitTest : IO Unit := do
  for tag in #["ROLLBACK", "UNEXPECTED"] do
    runScriptCase s!"COMMIT returned {tag}" #[
        command defaultBegin "BEGIN" 'T',
        command "UPDATE t SET v = 2" "UPDATE 1" 'T',
        serverFailure "SELECT 1/0" "22012" "division by zero" 'E',
        command "COMMIT" tag 'I'] 1 fun pool => do
      let result ← runAsync <| withPoolTransaction pool {} fun conn => do
        let .ok _ ← conn.exec "UPDATE t SET v = 2"
          | throw (IO.userError "UPDATE failed")
        let .error e ← conn.query "SELECT 1/0"
          | throw (IO.userError "expected division by zero")
        expect (e.sqlState? == some "22012") "wrong consumed SQLSTATE"
        pure (.ok 42)
      match result with
      | .ok (.error (.transactionAborted tags)) =>
        expect (tags == #[tag]) "lost COMMIT response tag"
        expect (!defaultRetryClassifier (.transactionAborted tags)) "retried aborted callback"
      | other => throw (IO.userError s!"consumed error gave {repr other}")

def commitDisconnectBeforeReadyTest : IO Unit := do
  for tag in #["ROLLBACK", "COMMIT"] do
    runScriptCase s!"disconnect after {tag} before ReadyForQuery" #[
        command defaultBegin "BEGIN" 'T',
        { sql := "COMMIT", reply := .tagThenDisconnect tag }] 0 fun pool => do
      let result ← runAsync <| withPoolTransaction pool {} fun _ => pure (.ok ())
      match tag, result with
      | "ROLLBACK", .ok (.error (.transactionAborted #["ROLLBACK"])) => pure ()
      | "COMMIT", .ok (.error (.connectionLost .commit .disconnected)) => pure ()
      | _, _ => throw (IO.userError s!"disconnect after {tag} gave {repr result}")

def transactionTrailingFrameTest : IO Unit := do
  runScriptCase "bad frame after BEGIN" #[
      { sql := defaultBegin, reply := .successThenBadFrame "BEGIN" 'T' }] 0 fun pool => do
    let result ← runAsync <| withPoolTransaction pool {} fun _ =>
      (throw (IO.userError "callback ran after BEGIN lost its connection") :
        Async (Except Pg.Error Unit))
    match result with
    | .ok (.error (.connectionLost .begin .closed)) => pure ()
    | other => throw (IO.userError s!"bad frame after BEGIN gave {repr other}")
  for tag in #["COMMIT", "ROLLBACK"] do
    runScriptCase s!"bad frame after COMMIT returned {tag}" #[
        command defaultBegin "BEGIN" 'T',
        { sql := "COMMIT", reply := .successThenBadFrame tag 'I' }] 0 fun pool => do
      let result ← runAsync <| withPoolTransaction pool {} fun _ => pure (.ok ())
      match tag, result with
      | "COMMIT", .ok (.error (.connectionLost .commit .closed)) => pure ()
      | "ROLLBACK", .ok (.error (.transactionAborted #["ROLLBACK"])) => pure ()
      | _, _ => throw (IO.userError s!"bad frame after {tag} gave {repr result}")

def nestedTransactionsPairSavepointsTest : IO Unit :=
  runScriptCase "nested transaction savepoints" #[
      command defaultBegin "BEGIN" 'T',
      command "SAVEPOINT pg_lean_sp_0" "SAVEPOINT" 'T',
      command "SAVEPOINT pg_lean_sp_1" "SAVEPOINT" 'T',
      command "INNER WORK" "UPDATE 1" 'T',
      command "RELEASE SAVEPOINT pg_lean_sp_1" "RELEASE" 'T',
      command "RELEASE SAVEPOINT pg_lean_sp_0" "RELEASE" 'T',
      command "COMMIT" "COMMIT" 'I'] 1 fun pool => do
    let result ← runAsync <| withPoolTransaction pool {} fun conn => do
      let levelOne ← withTransaction conn {} fun conn => do
        let levelTwo ← withTransaction conn {} fun conn => conn.exec "INNER WORK"
        match levelTwo with
        | .ok tags => pure (.ok tags)
        | .error failure =>
          throw (IO.userError s!"deep nested transaction failed: {repr failure}")
      match levelOne with
      | .ok tags => pure (.ok tags)
      | .error failure =>
        throw (IO.userError s!"nested transaction failed: {repr failure}")
    match result with
    | .ok (.ok tags) =>
      expect (tags == #["UPDATE 1"]) "nested transaction: action value"
    | .ok (.error failure) =>
      throw (IO.userError s!"nested transaction: outer failure {repr failure}")
    | .error error =>
      throw (IO.userError s!"nested transaction: pool error: {error}")

def savepointRecoveryTest : IO Unit :=
  runScriptCase "savepoint recovery" #[
      command defaultBegin "BEGIN" 'T',
      command "SAVEPOINT pg_lean_sp_0" "SAVEPOINT" 'T',
      serverFailure "INSERT DUPLICATE" "23505" "duplicate key" 'E',
      command "ROLLBACK TO SAVEPOINT pg_lean_sp_0" "ROLLBACK" 'T',
      command "RELEASE SAVEPOINT pg_lean_sp_0" "RELEASE" 'T',
      command "AFTER RECOVERY" "INSERT 0 1" 'T',
      command "COMMIT" "COMMIT" 'I'] 1 fun pool => do
    let result ← runAsync <| withPoolTransaction pool {} fun conn => do
      match ← withSavepoint conn fun conn => conn.exec "INSERT DUPLICATE" with
      | .error (.actionFailed error) =>
        unless error.sqlState? == some "23505" do
          throw (IO.userError "savepoint recovery: wrong action SQLSTATE")
        conn.exec "AFTER RECOVERY"
      | .error failure =>
        throw (IO.userError s!"savepoint recovery: wrong failure {repr failure}")
      | .ok _ => throw (IO.userError "savepoint recovery: duplicate insert succeeded")
    match result with
    | .ok (.ok tags) =>
      expect (tags == #["INSERT 0 1"]) "savepoint recovery: subsequent action"
    | .ok (.error failure) =>
      throw (IO.userError s!"savepoint recovery: outer failure {repr failure}")
    | .error error =>
      throw (IO.userError s!"savepoint recovery: pool error: {error}")

def savepointStatusVerificationTest : IO Unit :=
  runScriptCase "savepoint status verification" #[
      command "BEGIN" "BEGIN" 'T',
      command "SAVEPOINT pg_lean_sp_0" "SAVEPOINT" 'T',
      serverFailure "EXPECTED FAILURE" "23505" "duplicate key" 'E',
      -- Deliberately impossible for a successful PostgreSQL ROLLBACK TO: the
      -- negative test proves the combinator observes, rather than assumes, T.
      command "ROLLBACK TO SAVEPOINT pg_lean_sp_0" "ROLLBACK" 'I'] 0 fun pool => do
    let result ← runAsync <| Pool.withConnection pool fun conn => do
      match ← conn.exec "BEGIN" with
      | .error error => throw (IO.userError s!"status verification BEGIN: {error}")
      | .ok _ => withSavepoint conn fun conn => conn.exec "EXPECTED FAILURE"
    match result with
    | .ok (.error (.invalidState (some .idle))) => pure ()
    | .ok (.error failure) =>
      throw (IO.userError s!"savepoint status verification: wrong failure {repr failure}")
    | .ok (.ok _) => throw (IO.userError "savepoint status verification: succeeded")
    | .error error =>
      throw (IO.userError s!"savepoint status verification: pool error: {error}")

def savepointEstablishmentStatusVerificationTest : IO Unit :=
  runScriptCase "savepoint establishment status verification" #[
      command "BEGIN" "BEGIN" 'T',
      command "SAVEPOINT pg_lean_sp_0" "SAVEPOINT" 'I'] 0 fun pool => do
    let calls ← IO.mkRef 0
    let result ← runAsync <| Pool.withConnection pool fun conn => do
      discard <| conn.exec "BEGIN"
      withSavepoint conn fun _ => do
        calls.modify (fun n => n + 1)
        pure (.ok () : Except Pg.Error Unit)
    match result with
    | .ok (.error (.invalidState (some .idle))) => pure ()
    | other =>
      throw (IO.userError
        s!"savepoint establishment status verification: wrong result {repr other}")
    expect ((← calls.get) == 0)
      "savepoint establishment status verification: callback was executed"

def savepointReleaseStatusVerificationTest : IO Unit :=
  runScriptCase "savepoint release status verification" #[
      command "BEGIN" "BEGIN" 'T',
      command "SAVEPOINT pg_lean_sp_0" "SAVEPOINT" 'T',
      command "INNER WORK" "UPDATE 1" 'T',
      -- RELEASE preserves an outer transaction; reporting idle must therefore
      -- be observed as a broken invariant and retire this connection.
      command "RELEASE SAVEPOINT pg_lean_sp_0" "RELEASE" 'I'] 0 fun pool => do
    let result ← runAsync <| Pool.withConnection pool fun conn => do
      discard <| conn.exec "BEGIN"
      withSavepoint conn fun conn => conn.exec "INNER WORK"
    match result with
    | .ok (.error (.invalidState (some .idle))) => pure ()
    | other =>
      throw (IO.userError
        s!"savepoint release status verification: wrong result {repr other}")

def savepointOutsideTransactionTest : IO Unit :=
  runScriptCase "savepoint outside transaction" #[] 1 fun pool => do
    let calls ← IO.mkRef 0
    let result ← runAsync <| Pool.withConnection pool fun conn =>
      withSavepoint conn fun _ => do
        calls.modify (fun n => n + 1)
        pure (.ok () : Except Pg.Error Unit)
    match result with
    | .ok (.error (.invalidState (some .idle))) => pure ()
    | .ok (.error failure) =>
      throw (IO.userError s!"savepoint outside transaction: wrong failure {repr failure}")
    | .ok (.ok ()) => throw (IO.userError "savepoint outside transaction: succeeded")
    | .error error =>
      throw (IO.userError s!"savepoint outside transaction: pool error: {error}")
    expect ((← calls.get) == 0)
      "savepoint outside transaction: callback was executed"

def savepointFailedInitialStateClosesTest : IO Unit :=
  runScriptCase "savepoint failed initial state" #[
      command "BEGIN" "BEGIN" 'T',
      serverFailure "POISON TRANSACTION" "23505" "duplicate key" 'E'] 0 fun pool => do
    let calls ← IO.mkRef 0
    let result ← runAsync <| Pool.withConnection pool fun conn => do
      discard <| conn.exec "BEGIN"
      discard <| conn.exec "POISON TRANSACTION"
      withSavepoint conn fun _ => do
        calls.modify (fun n => n + 1)
        pure (.ok () : Except Pg.Error Unit)
    match result with
    | .ok (.error (.invalidState (some .failed))) => pure ()
    | other =>
      throw (IO.userError s!"savepoint failed initial state: wrong result {repr other}")
    expect ((← calls.get) == 0)
      "savepoint failed initial state: callback was executed"

def transactionFailedInitialStateClosesTest : IO Unit :=
  runScriptCase "transaction failed initial state" #[
      command "BEGIN" "BEGIN" 'T',
      serverFailure "POISON TRANSACTION" "23505" "duplicate key" 'E'] 0 fun pool => do
    let calls ← IO.mkRef 0
    let result ← runAsync <| Pool.withConnection pool fun conn => do
      discard <| conn.exec "BEGIN"
      discard <| conn.exec "POISON TRANSACTION"
      withTransaction conn {} fun _ => do
        calls.modify (fun n => n + 1)
        pure (.ok () : Except Pg.Error Unit)
    match result with
    | .ok (.error (.invalidState (some .failed))) => pure ()
    | other =>
      throw (IO.userError s!"transaction failed initial state: wrong result {repr other}")
    expect ((← calls.get) == 0)
      "transaction failed initial state: callback was executed"

def exceptionRollbackTest : IO Unit :=
  runScriptCase "exception rollback" #[
      command defaultBegin "BEGIN" 'T',
      command "ROLLBACK" "ROLLBACK" 'I'] 1 fun pool => do
    let threw ← try
      discard <| runAsync <| withPoolTransaction pool {} fun _ =>
        (throw (IO.userError "intentional transaction exception") :
          Async (Except Pg.Error Unit))
      pure false
    catch error =>
      expect ((toString error).contains "intentional transaction exception")
        "exception rollback: callback exception changed"
      pure true
    expect threw "exception rollback: callback exception did not propagate"

def beginStatusVerificationTest : IO Unit :=
  runScriptCase "begin status verification" #[
      command defaultBegin "BEGIN" 'I'] 0 fun pool => do
    let calls ← IO.mkRef 0
    let result ← runAsync <| withPoolTransaction pool {} fun _ => do
      calls.modify (fun n => n + 1)
      pure (.ok () : Except Pg.Error Unit)
    match result with
    | .ok (.error (.invalidState (some .idle))) => pure ()
    | other =>
      throw (IO.userError s!"begin status verification: wrong result {repr other}")
    expect ((← calls.get) == 0)
      "begin status verification: callback was executed"

def rollbackCleanupFailureClosesTest : IO Unit :=
  runScriptCase "rollback cleanup failure" #[
      command defaultBegin "BEGIN" 'T',
      serverFailure "PRIMARY FAILURE" "23505" "duplicate key" 'E',
      serverFailure "ROLLBACK" "XX000" "rollback failed" 'E'] 0 fun pool => do
    match ← runAsync <| withPoolTransaction pool {} fun conn =>
        conn.exec "PRIMARY FAILURE" with
    | .ok (.error (.cleanupFailed .rollback primary cleanup)) =>
      expect (primary.sqlState? == some "23505")
        "rollback cleanup failure: primary SQLSTATE"
      expect (cleanup.sqlState? == some "XX000")
        "rollback cleanup failure: cleanup SQLSTATE"
    | .ok (.error failure) =>
      throw (IO.userError s!"rollback cleanup failure: wrong failure {repr failure}")
    | .ok (.ok _) => throw (IO.userError "rollback cleanup failure: succeeded")
    | .error error =>
      throw (IO.userError s!"rollback cleanup failure: pool error: {error}")

def savepointReleaseFailureClosesTest : IO Unit :=
  runScriptCase "savepoint release failure" #[
      command "BEGIN" "BEGIN" 'T',
      command "SAVEPOINT pg_lean_sp_0" "SAVEPOINT" 'T',
      serverFailure "RELEASE SAVEPOINT pg_lean_sp_0" "XX000"
        "release failed" 'E'] 0 fun pool => do
    let result ← runAsync <| Pool.withConnection pool fun conn => do
      match ← conn.exec "BEGIN" with
      | .error error => throw (IO.userError s!"release failure BEGIN: {error}")
      | .ok _ => withSavepoint conn fun _ => do
        pure (.ok 42 : Except Pg.Error Nat)
    match result with
    | .ok (.error (.commandFailed .releaseSavepoint error)) =>
      expect (error.sqlState? == some "XX000")
        "savepoint release failure: SQLSTATE"
    | .ok (.error txFailure) =>
      throw (IO.userError s!"savepoint release failure: wrong failure {repr txFailure}")
    | .ok (.ok value) =>
      throw (IO.userError s!"savepoint release failure preserved value {value}")
    | .error error =>
      throw (IO.userError s!"savepoint release failure: pool error: {error}")

def nonretryableAttemptsTest : IO Unit :=
  runScriptCase "nonretryable exact attempts" #[
      command defaultBegin "BEGIN" 'T',
      serverFailure "PERMANENT FAILURE" "23505" "duplicate key" 'E',
      command "ROLLBACK" "ROLLBACK" 'I'] 1 fun pool => do
    let callbackCalls ← IO.mkRef 0
    let result ← runAsync <| withRetry pool {} {
      maxAttempts := 4, initialBackoffMs := 0, maxBackoffMs := 0 } fun conn => do
        callbackCalls.modify (fun n => n + 1)
        conn.exec "PERMANENT FAILURE"
    expect (result.attempts == 1) "nonretryable failure: wrong attempt count"
    expect ((← callbackCalls.get) == 1) "nonretryable failure: callback reran"
    match result.result with
    | .error (.transaction (.actionFailed error)) =>
      expect (error.sqlState? == some "23505")
        "nonretryable failure: final SQLSTATE"
    | other => throw (IO.userError s!"nonretryable failure: wrong result {repr other}")

def serializationRetryTest : IO Unit :=
  runScriptCase "serialization retry" #[
      command defaultBegin "BEGIN" 'T',
      serverFailure "SERIALIZABLE WORK" "40001" "could not serialize" 'E',
      command "ROLLBACK" "ROLLBACK" 'I',
      command defaultBegin "BEGIN" 'T',
      command "SERIALIZABLE WORK" "UPDATE 1" 'T',
      command "COMMIT" "COMMIT" 'I'] 1 fun pool => do
    let callbackCalls ← IO.mkRef 0
    let result ← runAsync <| withRetry pool {} {
      maxAttempts := 4, initialBackoffMs := 0, maxBackoffMs := 0 } fun conn => do
        callbackCalls.modify (fun n => n + 1)
        conn.exec "SERIALIZABLE WORK"
    expect (result.attempts == 2) "serialization retry: wrong attempt count"
    expect ((← callbackCalls.get) == 2) "serialization retry: callback count"
    match result.result with
    | .ok tags => expect (tags == #["UPDATE 1"]) "serialization retry: final value"
    | .error failure =>
      throw (IO.userError s!"serialization retry: final failure {repr failure}")

/-- Losing the response after COMMIT has been sent is an ambiguous outcome.
The default policy must surface it without opening another lease. -/
def commitConnectionLossDoesNotRetryTest : IO Unit :=
  runScriptCase "commit connection loss is not retried" #[
      command defaultBegin "BEGIN" 'T',
      drop "COMMIT"] 0 fun pool => do
    let callbackCalls ← IO.mkRef 0
    let result ← runAsync <| withRetry pool {} {
      maxAttempts := 4, initialBackoffMs := 0, maxBackoffMs := 0 } fun _ => do
        callbackCalls.modify (fun n => n + 1)
        pure (.ok 42 : Except Pg.Error Nat)
    expect (result.attempts == 1)
      "commit connection loss: ambiguous outcome was retried"
    expect ((← callbackCalls.get) == 1)
      "commit connection loss: callback was rerun"
    match result.result with
    | .error (.transaction (.connectionLost .commit _)) => pure ()
    | other =>
      throw (IO.userError s!"commit connection loss: wrong result {repr other}")

/-- The first backend dies during the body.  The second `accept` cannot happen
unless retry is outside the lease and the pool opens a replacement session. -/
def serveConnectionFatalRetry (server : TCP.Socket.Server) : IO Unit := do
  let first ← server.accept.block
  serveScriptedClient first #[
    command defaultBegin "BEGIN" 'T',
    drop "CONNECTION-SENSITIVE WORK"] 0
  let second ← server.accept.block
  serveScriptedClient second #[
    command defaultBegin "BEGIN" 'T',
    command "CONNECTION-SENSITIVE WORK" "UPDATE 1" 'T',
    command "COMMIT" "COMMIT" 'I'] 1

def connectionFatalRetryGetsReplacementTest : IO Unit :=
  runPoolCase "connection-fatal retry replacement" 1 serveConnectionFatalRetry fun pool => do
    let callbackCalls ← IO.mkRef 0
    let result ← runAsync <| withRetry pool {} {
      maxAttempts := 3, initialBackoffMs := 0, maxBackoffMs := 0 } fun conn => do
        callbackCalls.modify (fun n => n + 1)
        conn.exec "CONNECTION-SENSITIVE WORK"
    expect (result.attempts == 2)
      "connection-fatal retry: wrong attempt count"
    expect ((← callbackCalls.get) == 2)
      "connection-fatal retry: callback count"
    match result.result with
    | .ok tags =>
      expect (tags == #["UPDATE 1"]) "connection-fatal retry: final value"
    | .error failure =>
      throw (IO.userError s!"connection-fatal retry: final failure {repr failure}")

def main : IO Unit := do
  commitSuccessTest
  actionFailureRollbackTest
  commitFailureClassificationTest
  consumedErrorAbortsCommitTest
  commitDisconnectBeforeReadyTest
  transactionTrailingFrameTest
  nestedTransactionsPairSavepointsTest
  savepointRecoveryTest
  savepointStatusVerificationTest
  savepointEstablishmentStatusVerificationTest
  savepointReleaseStatusVerificationTest
  savepointOutsideTransactionTest
  savepointFailedInitialStateClosesTest
  transactionFailedInitialStateClosesTest
  exceptionRollbackTest
  beginStatusVerificationTest
  rollbackCleanupFailureClosesTest
  savepointReleaseFailureClosesTest
  nonretryableAttemptsTest
  serializationRetryTest
  commitConnectionLossDoesNotRetryTest
  connectionFatalRetryGetsReplacementTest
  IO.println "transaction combinator tests passed"
