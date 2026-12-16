import Std.Async.TCP
import Pg.Connection
import Pg.Config
import Pg.StatementCache
import Test.Support.Hex
import Test.Support.Backend

/-!
The prepared-statement cache, first as pure bookkeeping and then through
`Connection.executeCached` against an in-process fake server that checks the
exact frontend messages of every batch: which batches carry `Parse`, which
name each `Bind` uses, and where `Close` is sent.
-/

open Std.Async
open Pg
open Pg.Protocol
open Pg.TestSupport
open Pg.TestSupport.Be

def expect (cond : Bool) (msg : String) : IO Unit := do
  unless cond do throw (IO.userError msg)

private def runAsync (action : Async α) : IO α := action.block

/-! ### Pure bookkeeping -/

open StatementCache in
def pureChecks : IO Unit := do
  -- first use prepares, a settled statement is reused
  let (cache, first) := ({} : StatementCache).plan "A"
  expect (first == { close := [], use := .prepare 0 }) "first plan prepares id 0"
  -- while the Parse is unacknowledged a second caller must not bind the name
  let (pipelined, second) := cache.plan "A"
  expect (second.use == .unnamed) "unacknowledged statement is not shared"
  expect (pipelined.size == 1) "unnamed plan adds no entry"
  let cache := cache.settle first.use .kept
  let (cache, reuse) := cache.plan "A"
  expect (reuse == { close := [], use := .reuse 0 }) "settled statement is reused"
  let cache := cache.settle reuse.use .kept
  expect (cache.stats.prepared == 1 && cache.stats.reused == 1) "prepare and reuse counted"
  expect (cache.entries.all (·.users == 0)) "settled plans leave no users"

  -- a Parse that did not complete is forgotten and never closed
  let (failed, plan) := ({} : StatementCache).plan "bad"
  let failed := failed.settle plan.use .absent
  expect (failed.size == 0 && failed.garbage.isEmpty) "failed parse leaves nothing"
  let (_, again) := failed.plan "bad"
  expect (again.use == .prepare 1) "failed parse is prepared again under a new name"

  -- a stale statement is forgotten and closed by the next batch
  let (usingA, planA) := cache.plan "A"
  let stale := usingA.settle planA.use .stale
  expect (stale.size == 0 && stale.garbage == [0]) "stale statement queued for close"
  let (stale, replan) := stale.plan "A"
  expect (replan == { close := [0], use := .prepare 1 }) "stale statement closed and re-prepared"
  expect stale.garbage.isEmpty "planned closes leave the queue"
  -- a batch that was never sent returns its closes
  let unsent := (stale.settle replan.use .absent).requeue replan.close
  expect (unsent.garbage == [0] && unsent.size == 0) "unsent batch requeues its closes"

  -- Two users hold the same name. A stale settlement invalidates reuse
  -- immediately, but neither that settlement nor requeue may close it.
  let (shared, left) := cache.plan "A"
  let (shared, right) := shared.plan "A"
  expect (left.use == .reuse 0 && right.use == .reuse 0 && users shared.entries 0 == 2)
    "overlapping reuses hold distinct references"
  let retiring := shared.settle left.use .stale
  expect (retiring.garbage.isEmpty && users retiring.entries 0 == 1)
    "stale settlement preserved the other reference"
  expect ((retiring.requeue [0, 1]).garbage.isEmpty)
    "requeue must reject live and not-yet-issued names"
  let (retiring, retry) := retiring.plan "A"
  expect (retry == { close := [], use := .unnamed })
    "a stale retry cannot reuse or close a pinned name"
  let retiring := retiring.settle retry.use .kept
  for outcome in [Outcome.kept, .stale] do
    let done := retiring.settle right.use outcome
    expect (done.size == 0 && done.garbage == [0] && done.stats.invalidated == 1)
      "last user schedules exactly one close, regardless of outcome"
    expect ((done.plan "A").2 == { close := [0], use := .prepare 1 })
      "a fresh name replaces the retired statement"

  -- capacity two: the least recently used idle statement is displaced
  let settleKept (cache : StatementCache) (sql : String) : StatementCache × Plan :=
    let (cache, plan) := cache.plan sql
    (cache.settle plan.use .kept, plan)
  let small : StatementCache := { capacity := 2 }
  let (small, _) := settleKept small "A"
  let (small, _) := settleKept small "B"
  let (small, _) := settleKept small "A"
  let (busy, third) := small.plan "C"
  expect (third == { close := [1], use := .prepare 2 }) "least recently used statement evicted"
  expect (busy.size == 2 && busy.stats.evicted == 1) "eviction keeps the bound"
  -- "A" is idle, "C" is still in flight: only "A" may go
  let (busy, fourth) := busy.plan "D"
  expect (fourth == { close := [0], use := .prepare 3 }) "in-flight statement is not evicted"
  -- now both entries are in flight: nothing may be displaced
  let (busy, fifth) := busy.plan "E"
  expect (fifth == { close := [], use := .unnamed }) "all busy falls back to unnamed"
  expect (busy.size == 2) "bound holds while every entry is busy"

  -- capacity zero disables caching
  let (off, plan) := ({ capacity := 0 } : StatementCache).plan "A"
  expect (plan.use == .unnamed && off.size == 0) "capacity zero never caches"

  -- one batch closes a bounded number of leftover names
  let many : StatementCache := { nextId := 40, garbage := List.range 40 }
  let (many, plan) := many.plan "A"
  expect (plan.close.length == maxClosesPerPlan && many.garbage.length == 40 - maxClosesPerPlan)
    "closes per batch are bounded"

/-! ### Through the connection shell -/

partial def readAtLeast (client : TCP.Socket.Client) (n : Nat)
    (acc : ByteArray := ByteArray.empty) : IO ByteArray := do
  if acc.size ≥ n then return acc
  match ← (client.recv? 8192).block with
  | none => throw (IO.userError "fake server: unexpected EOF")
  | some chunk => readAtLeast client n (acc ++ chunk)

def readStartup (client : TCP.Socket.Client) : IO Unit := do
  let head ← readAtLeast client 4
  let some len := getUInt32? head 0 | throw (IO.userError "fake server: short startup")
  discard <| readAtLeast client len.toNat head

structure ServerConn where
  client : TCP.Socket.Client
  pending : IO.Ref (Array RawMessage)
  decode : IO.Ref DecodeState

partial def ServerConn.readMsg (sc : ServerConn) : IO RawMessage := do
  let queued ← sc.pending.get
  if queued.size > 0 then
    sc.pending.set (queued.extract 1 queued.size)
    return queued[0]!
  match ← (sc.client.recv? 8192).block with
  | none => throw (IO.userError "fake server: unexpected EOF")
  | some chunk =>
    match (← sc.decode.get).feed chunk with
    | .error e => throw (IO.userError s!"fake server: {e}")
    | .ok fed =>
      let (messages, rest) := fed.take
      sc.decode.set rest
      sc.pending.set messages
      sc.readMsg

/-- The NUL-terminated string starting at `start`, and the offset after it. -/
def cstring (payload : ByteArray) (start : Nat) : String × Nat := Id.run do
  let mut stop := start
  while stop < payload.size && payload[stop]! != 0 do
    stop := stop + 1
  (String.fromUTF8! (payload.extract start stop), stop + 1)

/-- What a batch test cares about: the message kind and the statement name. -/
def summarize (message : RawMessage) : String :=
  match message.tag with
  | 80 => s!"Parse {(cstring message.payload 0).1}"
  | 66 =>
    let (_, afterPortal) := cstring message.payload 0
    s!"Bind {(cstring message.payload afterPortal).1}"
  | 67 => s!"Close {(cstring message.payload 1).1}"
  | 68 => "Describe"
  | 69 => "Execute"
  | 83 => "Sync"
  | 81 => s!"Query {(cstring message.payload 0).1}"
  | tag => s!"tag {tag}"

partial def readBatch (sc : ServerConn) (acc : Array String := #[]) : IO (Array String) := do
  let message ← sc.readMsg
  let acc := acc.push (summarize message)
  if message.tag == 83 || message.tag == 81 then pure acc else readBatch sc acc

structure Step where
  label : String
  expected : Array String
  reply : ByteArray

def serve (server : TCP.Socket.Server) (steps : Array Step) : IO Unit := do
  let client ← server.accept.block
  readStartup client
  let sc : ServerConn := { client, pending := ← IO.mkRef #[], decode := ← IO.mkRef {} }
  (client.send (authOk ++ readyForQuery 'I')).block
  for step in steps do
    let batch ← readBatch sc
    expect (batch == step.expected)
      s!"{step.label}: expected {step.expected}, received {batch}"
    unless step.reply.isEmpty do (client.send step.reply).block
  let final ← sc.readMsg
  expect (final.tag == 88) "fake server: expected Terminate"
  (client.shutdown).block

def mkServer : IO (TCP.Socket.Server × UInt16) := do
  let server ← TCP.Socket.Server.mk
  server.bind (.v4 { addr := Std.Net.IPv4Addr.ofParts 127 0 0 1, port := 0 })
  server.listen 4
  match ← server.getSockName with
  | .v4 sa => pure (server, sa.port)
  | .v6 _ => throw (IO.userError "unexpected v6 loopback")

def portal (name : String) : Array String := #[s!"Bind {name}", "Describe", "Execute", "Sync"]

def rowsReply (value : String) (status : Char := 'I') : ByteArray :=
  bindComplete ++ rowDescription #[col "v" 25] ++ row #[value] ++
    commandComplete "SELECT 1" ++ readyForQuery status

def expectValue (result : Except Error Rows) (value label : String) : IO Unit :=
  match result with
  | .ok rows => expect (rows.rows == #[#[some (ascii value)]] && rows.tag == "SELECT 1")
      s!"{label}: unexpected rows"
  | .error error => throw (IO.userError s!"{label}: {error}")

def expectSqlState (result : Except Error Rows) (code label : String) : IO Unit :=
  match result with
  | .error (.server fields) =>
    expect (fields.sqlState? == some code) s!"{label}: SQLSTATE {fields.sqlState?}"
  | .error error => throw (IO.userError s!"{label}: {error}")
  | .ok _ => throw (IO.userError s!"{label}: expected SQLSTATE {code}, received rows")

def withServer (steps : Array Step) (capacity : Nat)
    (client : Connection → IO Unit) : IO Unit := do
  let (server, port) ← mkServer
  let serverTask ← IO.asTask (serve server steps)
  let conn ← runAsync (connect { host := "127.0.0.1", port, user := "u" }
    (statementCacheCapacity := capacity))
  client conn
  runAsync conn.close
  match serverTask.get with
  | .ok () => pure ()
  | .error error => throw error

/-- Parse once, then bind; a later error or a failed Parse is accounted for. -/
def reuseChecks : IO Unit := do
  let steps : Array Step := #[
    { label := "first use parses and executes in one batch"
      expected := #["Parse pg_lean_s0"] ++ portal "pg_lean_s0"
      reply := parseComplete ++ rowsReply "one" },
    { label := "second use binds without Parse"
      expected := portal "pg_lean_s0"
      reply := rowsReply "two" },
    { label := "new text parses under its own name"
      expected := #["Parse pg_lean_s1"] ++ portal "pg_lean_s1"
      reply := parseComplete ++ errorResponse "ERROR" "22012" "division by zero" ++
        readyForQuery 'I' },
    { label := "statement parsed before a failed execution is kept"
      expected := portal "pg_lean_s1"
      reply := rowsReply "three" },
    { label := "text that does not parse"
      expected := #["Parse pg_lean_s2"] ++ portal "pg_lean_s2"
      reply := errorResponse "ERROR" "42601" "syntax error" ++ readyForQuery 'I' },
    { label := "failed Parse is not remembered"
      expected := #["Parse pg_lean_s3"] ++ portal "pg_lean_s3"
      reply := errorResponse "ERROR" "42601" "syntax error" ++ readyForQuery 'I' },
    { label := "ordinary error on a reused statement keeps it"
      expected := portal "pg_lean_s0"
      reply := bindComplete ++ rowDescription #[col "v" 25] ++
        errorResponse "ERROR" "22012" "division by zero" ++ readyForQuery 'I' },
    { label := "statement survives an execution error"
      expected := portal "pg_lean_s0"
      reply := rowsReply "four" }]
  withServer steps StatementCache.defaultCapacity fun conn => do
    expectValue (← runAsync (conn.executeCached "SELECT $1" #[some (ascii "one")])) "one" "first"
    expectValue (← runAsync (conn.executeCached "SELECT $1" #[some (ascii "two")])) "two" "second"
    expectSqlState (← runAsync (conn.executeCached "SELECT 1/$1::int")) "22012" "failed execution"
    expectValue (← runAsync (conn.executeCached "SELECT 1/$1::int")) "three" "after failed execution"
    expectSqlState (← runAsync (conn.executeCached "SELEC")) "42601" "failed parse"
    expectSqlState (← runAsync (conn.executeCached "SELEC")) "42601" "failed parse again"
    expectSqlState (← runAsync (conn.executeCached "SELECT $1")) "22012" "reused execution error"
    expectValue (← runAsync (conn.executeCached "SELECT $1")) "four" "after reused error"
    let stats ← conn.statementCacheStats
    expect (stats.prepared == 4 && stats.reused == 4 && stats.unnamed == 0)
      s!"reuse counters: {repr stats}"
    expect (stats.invalidated == 2 && stats.evicted == 0) s!"invalidation counters: {repr stats}"
    expect ((← conn.statementCacheSize) == 2) "two statements stay prepared"

/-- The server lost or invalidated a statement the cache still names. -/
def staleChecks : IO Unit := do
  let prepared := parseComplete ++ rowsReply "v"
  let steps : Array Step := #[
    { label := "prepare", expected := #["Parse pg_lean_s0"] ++ portal "pg_lean_s0"
      reply := prepared },
    { label := "missing statement outside a transaction"
      expected := portal "pg_lean_s0"
      reply := errorResponse "ERROR" "26000" "prepared statement does not exist" ++
        readyForQuery 'I' },
    { label := "transparent retry closes the old name and parses a new one"
      expected := #["Close pg_lean_s0", "Parse pg_lean_s1"] ++ portal "pg_lean_s1"
      reply := closeComplete ++ parseComplete ++ rowsReply "retried" },
    { label := "retried statement is reused"
      expected := portal "pg_lean_s1"
      reply := rowsReply "reused" },
    { label := "begin", expected := #["Query BEGIN"]
      reply := commandComplete "BEGIN" ++ readyForQuery 'T' },
    { label := "result type changed inside a transaction"
      expected := portal "pg_lean_s1"
      reply := errorResponse "ERROR" "0A000" "cached plan must not change result type" ++
        readyForQuery 'E' },
    { label := "rollback", expected := #["Query ROLLBACK"]
      reply := commandComplete "ROLLBACK" ++ readyForQuery 'I' },
    { label := "next use closes the stale name and parses again"
      expected := #["Close pg_lean_s1", "Parse pg_lean_s2"] ++ portal "pg_lean_s2"
      reply := closeComplete ++ parseComplete ++ rowsReply "fresh" }]
  withServer steps StatementCache.defaultCapacity fun conn => do
    expectValue (← runAsync (conn.executeCached "SELECT v")) "v" "prepare"
    expectValue (← runAsync (conn.executeCached "SELECT v")) "retried" "transparent retry"
    expectValue (← runAsync (conn.executeCached "SELECT v")) "reused" "reuse after retry"
    discard <| runAsync (conn.exec "BEGIN")
    -- the server already aborted the transaction: no silent retry
    expectSqlState (← runAsync (conn.executeCached "SELECT v")) "0A000" "stale in transaction"
    discard <| runAsync (conn.exec "ROLLBACK")
    expectValue (← runAsync (conn.executeCached "SELECT v")) "fresh" "prepared again"
    let stats ← conn.statementCacheStats
    expect (stats.prepared == 3 && stats.reused == 3 && stats.invalidated == 2)
      s!"stale counters: {repr stats}"

/-- Withhold both replies until both reuses are on the wire. Reply to the
first only, then inspect its transparent retry while the second is pending. -/
def sharedStaleChecks : IO Unit := do
  let steps : Array Step := #[
    { label := "prepare", expected := #["Parse pg_lean_s0"] ++ portal "pg_lean_s0"
      reply := parseComplete ++ rowsReply "v" },
    { label := "first reuse", expected := portal "pg_lean_s0", reply := ByteArray.empty },
    { label := "second reuse", expected := portal "pg_lean_s0"
      reply := errorResponse "ERROR" "0A000" "cached plan must not change result type" ++
        readyForQuery 'I' },
    { label := "retry while second reuse is still pending"
      expected := #["Parse "] ++ portal ""
      reply := rowsReply "second" ++ parseComplete ++ rowsReply "retried" },
    { label := "both reuses settled"
      expected := #["Close pg_lean_s0", "Parse pg_lean_s1"] ++ portal "pg_lean_s1"
      reply := closeComplete ++ parseComplete ++ rowsReply "fresh" }]
  withServer steps 1 fun conn => do
    expectValue (← runAsync (conn.executeCached "SELECT v")) "v" "prepare"
    let first ← Async.toIO (conn.executeCached "SELECT v")
    let second ← Async.toIO (conn.executeCached "SELECT v")
    expectValue (← runAsync (Async.ofAsyncTask first)) "retried" "stale retry"
    expectValue (← runAsync (Async.ofAsyncTask second)) "second" "outstanding reuse"
    expectValue (← runAsync (conn.executeCached "SELECT v")) "fresh" "after retirement"
    let stats ← conn.statementCacheStats
    expect (stats.prepared == 2 && stats.reused == 2 && stats.invalidated == 1 &&
      stats.unnamed == 1) s!"shared stale counters: {repr stats}"

/-- A schema change after the first `Parse` makes the old statement fail
analysis at `Bind` (class 42) while the same text parses again.  The entry
must not be kept, or every later use on this session fails the same way. -/
def reanalysisChecks : IO Unit := do
  let steps : Array Step := #[
    { label := "prepare", expected := #["Parse pg_lean_s0"] ++ portal "pg_lean_s0"
      reply := parseComplete ++ rowsReply "v" },
    { label := "column type changed: the old parameter type no longer fits"
      expected := portal "pg_lean_s0"
      reply := errorResponse "ERROR" "42804" "column \"a\" is of type integer" ++
        readyForQuery 'I' },
    { label := "transparent retry infers the parameter type again"
      expected := #["Close pg_lean_s0", "Parse pg_lean_s1"] ++ portal "pg_lean_s1"
      reply := closeComplete ++ parseComplete ++ rowsReply "retried" },
    { label := "operator no longer resolves", expected := portal "pg_lean_s1"
      reply := errorResponse "ERROR" "42883" "operator does not exist: integer = text" ++
        readyForQuery 'I' },
    { label := "a failure the fresh Parse repeats is returned and not remembered"
      expected := #["Close pg_lean_s1", "Parse pg_lean_s2"] ++ portal "pg_lean_s2"
      reply := closeComplete ++
        errorResponse "ERROR" "42P01" "relation \"t\" does not exist" ++ readyForQuery 'I' },
    { label := "next use parses again", expected := #["Parse pg_lean_s3"] ++ portal "pg_lean_s3"
      reply := parseComplete ++ rowsReply "fresh" },
    { label := "a rejected parameter value keeps the statement"
      expected := portal "pg_lean_s3"
      reply := errorResponse "ERROR" "22P02" "invalid input syntax for type integer" ++
        readyForQuery 'I' },
    { label := "statement is reused after the rejected value", expected := portal "pg_lean_s3"
      reply := rowsReply "kept" }]
  withServer steps StatementCache.defaultCapacity fun conn => do
    expectValue (← runAsync (conn.executeCached "SELECT v")) "v" "prepare"
    expectValue (← runAsync (conn.executeCached "SELECT v")) "retried" "retry after 42804"
    expectSqlState (← runAsync (conn.executeCached "SELECT v")) "42P01" "repeated failure"
    expectValue (← runAsync (conn.executeCached "SELECT v")) "fresh" "prepared again"
    expectSqlState (← runAsync (conn.executeCached "SELECT v")) "22P02" "parameter value"
    expectValue (← runAsync (conn.executeCached "SELECT v")) "kept" "reuse after value error"
    let stats ← conn.statementCacheStats
    expect (stats.prepared == 4 && stats.reused == 4 && stats.invalidated == 3)
      s!"re-analysis counters: {repr stats}"
    expect ((← conn.statementCacheSize) == 1) "one statement stays prepared"

/-- A drained COPY OUT is still a successful Parse. Reuse the one name
and close it before preparing a different statement at capacity one. -/
def copyOutChecks : IO Unit := do
  let reply := bindComplete ++ noData ++ copyOutResponse 0 #[0] ++ copyData (ascii "1\n") ++
    copyDone ++ commandComplete "COPY 1" ++ readyForQuery 'I'
  let steps : Array Step := #[
    { label := "parse COPY", expected := #["Parse pg_lean_s0"] ++ portal "pg_lean_s0"
      reply := parseComplete ++ reply },
    { label := "reuse COPY", expected := portal "pg_lean_s0", reply },
    { label := "evict COPY", expected := #["Close pg_lean_s0", "Parse pg_lean_s1"] ++ portal "pg_lean_s1"
      reply := closeComplete ++ parseComplete ++ rowsReply "ok" }]
  withServer steps 1 fun conn => do
    for _ in [:2] do
      let result ← runAsync (conn.executeCached "COPY (SELECT 1) TO STDOUT")
      expect (result matches .error (.rejected (.rejectedInvalid "unexpected CopyOutResponse")))
        "executeCached accepted COPY OUT"
      expect ((← conn.statementCacheSize) == 1) "lost the acknowledged COPY statement"
    expectValue (← runAsync (conn.executeCached "SELECT 'ok'")) "ok" "after COPY OUT"

/-- Reject all three oversized Bind fields before planning changes the LRU. -/
def oversizedBindChecks : IO Unit := do
  let steps : Array Step := #[
    { label := "prepare", expected := #["Parse pg_lean_s0"] ++ portal "pg_lean_s0"
      reply := parseComplete ++ rowsReply "a" },
    { label := "reuse after rejected Bind", expected := portal "pg_lean_s0", reply := rowsReply "a" }]
  withServer steps 1 fun conn => do
    expectValue (← runAsync (conn.executeCached "SELECT 'a'")) "a" "prepare"
    let before ← conn.statements.get
    let formats := Array.replicate 65536 (0 : UInt16)
    let params := Array.replicate 65536 (none : Option ByteArray)
    for (ps, pf, rf) in [(params, #[], #[]), (#[], formats, #[]), (#[], #[], formats)] do
      let result ← runAsync (conn.executeCached "SELECT 'b'" ps pf rf)
      expect (result matches .error (.rejected (.rejectedInvalid _))) "accepted oversized cached Bind"
      let after ← conn.statements.get
      expect (after.entries == before.entries && after.garbage == before.garbage &&
          after.stats == before.stats && after.nextId == before.nextId && after.clock == before.clock)
        "oversized Bind changed the cache"
    expectValue (← runAsync (conn.executeCached "SELECT 'a'")) "a" "reuse"

/-- The bound is enforced on the wire: a displaced statement is closed. -/
def evictionChecks : IO Unit := do
  let steps : Array Step := #[
    { label := "first text", expected := #["Parse pg_lean_s0"] ++ portal "pg_lean_s0"
      reply := parseComplete ++ rowsReply "a" },
    { label := "second text displaces the first"
      expected := #["Close pg_lean_s0", "Parse pg_lean_s1"] ++ portal "pg_lean_s1"
      reply := closeComplete ++ parseComplete ++ rowsReply "b" },
    { label := "displaced text is prepared again"
      expected := #["Close pg_lean_s1", "Parse pg_lean_s2"] ++ portal "pg_lean_s2"
      reply := closeComplete ++ parseComplete ++ rowsReply "a" }]
  withServer steps 1 fun conn => do
    expectValue (← runAsync (conn.executeCached "SELECT 'a'")) "a" "first text"
    expectValue (← runAsync (conn.executeCached "SELECT 'b'")) "b" "second text"
    expectValue (← runAsync (conn.executeCached "SELECT 'a'")) "a" "first text again"
    let stats ← conn.statementCacheStats
    expect (stats.evicted == 2 && (← conn.statementCacheSize) == 1) s!"eviction: {repr stats}"
  -- capacity zero: every call uses the unnamed statement
  let unnamed : Step := { label := "unnamed", expected := #["Parse "] ++ portal ""
                          reply := parseComplete ++ rowsReply "u" }
  withServer #[unnamed, unnamed] 0 fun conn => do
    expectValue (← runAsync (conn.executeCached "SELECT 'u'")) "u" "unnamed"
    expectValue (← runAsync (conn.executeCached "SELECT 'u'")) "u" "unnamed again"
    expect ((← conn.statementCacheStats).unnamed == 2) "capacity zero counts unnamed plans"

/-- A statement belongs to one session: a new connection prepares again. -/
def reconnectChecks : IO Unit := do
  let steps : Array Step := #[
    { label := "prepare", expected := #["Parse pg_lean_s0"] ++ portal "pg_lean_s0"
      reply := parseComplete ++ rowsReply "v" },
    { label := "reuse", expected := portal "pg_lean_s0", reply := rowsReply "v" }]
  for _ in [0:2] do
    withServer steps StatementCache.defaultCapacity fun conn => do
      expectValue (← runAsync (conn.executeCached "SELECT v")) "v" "prepare"
      expectValue (← runAsync (conn.executeCached "SELECT v")) "v" "reuse"
      let stats ← conn.statementCacheStats
      expect (stats.prepared == 1 && stats.reused == 1) s!"per-connection counters: {repr stats}"

def main : IO Unit := do
  pureChecks
  reuseChecks
  staleChecks
  sharedStaleChecks
  reanalysisChecks
  copyOutChecks
  oversizedBindChecks
  evictionChecks
  reconnectChecks
  IO.println "statement cache: all checks passed"
