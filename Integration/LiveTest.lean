import Pg.Connection
import Pg.Config
import Pg.Pool
import Pg.Transaction
import Pg.Types.Codec
import Pg.Crypto.Hex

/-!
Live conformance checklist, run on demand against a real server (never part
of `bazel test`): `PG_URL=postgres://... bazel run //Integration:pg_live_test`, or via
`scripts/pg-live.sh [17|18] [trust|scram|password|md5]
[plain|tls|tls-verify|tls-cb]`. The lightweight
`--connect URL` mode performs one connection and checks PostgreSQL's TLS
status and the negotiated ALPN protocol. `--connect-expect-client-cert URL`
also requires PostgreSQL to report a client certificate for this session.
`--connect-expect-mechanism URL MECHANISM` additionally checks the exact
SASL mechanism selected by the client.
One PASS/FAIL line per checklist item; nonzero exit on any failure. Full pass
across {17,18} × {trust,scram,password,md5} is the project's "complete" bar.
-/

open Pg
open Pg.Protocol
open Std.Async

structure Ctx where
  url : String
  failures : IO.Ref Nat

def item (ctx : Ctx) (name : String) (act : Async (Option String)) : Async Unit := do
  match ← try act catch e => pure (some s!"exception: {e}") with
  | none => IO.println s!"PASS {name}"
  | some why =>
    IO.println s!"FAIL {name}: {why}"
    ctx.failures.modify (· + 1)

def ok! (r : Except Error α) : Async α :=
  match r with
  | .ok v => pure v
  | .error e => throw (IO.userError (toString e))

def expectIs (cond : Bool) (why : String) : Async (Option String) :=
  pure (if cond then none else some why)

def okEq [BEq α] (r : Except String α) (v : α) : Bool :=
  match r with
  | .ok x => x == v
  | .error _ => false

def readyStatuses (events : Array Machine.Event) : Array TxStatus :=
  events.filterMap fun
    | .ready tx => some tx
    | _ => none

def serverErrors (events : Array Machine.Event) : Array ErrorFields :=
  events.filterMap fun
    | .errorResponse fields => some fields
    | _ => none

def combineWhy (first second : Option String) : Option String :=
  match first, second with
  | none, other | other, none => other
  | some a, some b => some s!"{a}; {b}"

def freshTableName (stem : String) : IO String := do
  pure s!"pg_lean_{stem}_{← IO.monoNanosNow}"

/-- Check both pool accounting and every physical session's reported state.
The short server sleep keeps all checkouts live at once, so a pool of size N
cannot satisfy this check repeatedly with only one healthy LIFO entry. -/
def poolIsIdle (pool : Pool) (size : Nat) : Async (Option String) := do
  let before ← pool.stats
  let mut tasks : Array
      (AsyncTask (Except Pool.Error (Except Pg.Error (Option TxStatus)))) := #[]
  for _ in [:size] do
    tasks := tasks.push (← Async.toIO <| pool.withConnection fun conn => do
      let status ← conn.quiescentTransactionStatus?
      match ← conn.query "SELECT pg_sleep(0.05)" with
      | .ok _ => pure (.ok status)
      | .error error => pure (.error error))
  let mut statuses : Array (Option TxStatus) := #[]
  let mut checkoutFailure : Option String := none
  for task in tasks do
    match ← Async.ofAsyncTask task with
    | .error error => checkoutFailure := some s!"health checkout: {error}"
    | .ok (.error error) => checkoutFailure := some s!"health query: {error}"
    | .ok (.ok status) => statuses := statuses.push status
  let after ← pool.stats
  let accountingOk :=
    before.idle == size && before.active == 0 && before.opening == 0 &&
    before.retiring == 0 && before.queuedWaiters == 0 && !before.closing &&
    after.idle == size && after.active == 0 && after.opening == 0 &&
    after.retiring == 0 && after.queuedWaiters == 0 && !after.closing
  let statusesOk :=
    statuses.size == size && statuses.all (fun status => status == some .idle)
  if let some why := checkoutFailure then
    pure (some why)
  else if !accountingOk then
    pure (some s!"pool accounting before={repr before} after={repr after}")
  else if !statusesOk then
    pure (some s!"session statuses {repr statuses}")
  else
    pure none

def adminExec (ctx : Ctx) (sql : String) : Async (Option String) := do
  let conn ← connectUri ctx.url
  let result ← conn.exec sql
  conn.close
  match result with
  | .ok _ => pure none
  | .error error => pure (some (toString error))

-- ── items ──────────────────────────────────────────────────────────────────

def copyRoundtrip (ctx : Ctx) : Async (Option String) := do
  let conn ← connectUri ctx.url
  let _ ← ok! (← conn.exec "CREATE TEMP TABLE copy_test (id int4, label text)")
  let rows := 100000
  let chunk ← IO.mkRef 0
  let tagIn ← ok! (← conn.copyIn "COPY copy_test FROM STDIN" do
    let i ← chunk.get
    if i ≥ rows then
      pure none
    else do
      let mut buf := ByteArray.empty
      for j in [i:min rows (i + 5000)] do
        buf := buf ++ s!"{j}\tvalue-{j}\n".toUTF8
      chunk.set (i + 5000)
      pure (some buf))
  if tagIn != s!"COPY {rows}" then
    return some s!"copy in tag {tagIn}"
  let check ← ok! (← conn.query "SELECT count(*), sum(id)::int8 FROM copy_test")
  let cnt := (check[0]!.get (α := Int) 0 0).toOption.getD 0
  let sum := (check[0]!.get (α := Int) 0 1).toOption.getD 0
  if cnt != rows || sum != rows * (rows - 1) / 2 then
    return some s!"count {cnt} sum {sum}"
  let linesOut ← IO.mkRef 0
  let tagOut ← ok! (← conn.copyOut "COPY copy_test TO STDOUT" (fun b => do
    linesOut.modify (· + (b.toList.filter (· == 10)).length)))
  conn.close
  if tagOut != s!"COPY {rows}" then
    return some s!"copy out tag {tagOut}"
  expectIs ((← linesOut.get) == rows) s!"copy out lines {← linesOut.get}"

def copyRecovery (ctx : Ctx) : Async (Option String) := do
  let conn ← connectUri ctx.url
  try
    discard <| ok! (← conn.exec "CREATE TEMP TABLE copy_modes (v int4)")
    let sql := "COPY copy_modes FROM STDIN"
    let unexpected := IO.userError "unexpected COPY callback"
    let .error (.server fields) ← conn.query sql
      | return some "query did not abort COPY IN"
    unless fields.sqlState? == some "57014" do return some s!"unexpected COPY error {repr fields}"
    let .error (.server fields) ← conn.copyOut sql (fun _ => throw unexpected)
      | return some "copyOut did not abort COPY IN"
    unless fields.sqlState? == some "57014" do return some s!"unexpected COPY error {repr fields}"
    let producerRan ← IO.mkRef false
    let producer : Async (Option ByteArray) := do
      producerRan.set true
      pure none
    let .error (.rejected (.rejectedInvalid "unexpected CopyOutResponse")) ←
        conn.copyIn "COPY (SELECT 1) TO STDOUT" producer
      | return some "copyIn did not reject COPY OUT"
    let .error (.server fields) ← conn.copyIn "COPY pg_temp.missing FROM STDIN" producer
      | return some "copyIn lost missing table error"
    if ← producerRan.get then return some "producer ran before CopyInResponse"
    unless fields.sqlState? == some "42P01" do return some s!"unexpected COPY error {repr fields}"
    let .error (.server fields) ← conn.copyOut "COPY pg_temp.missing TO STDOUT" (fun _ => throw unexpected)
      | return some "copyOut lost missing table error"
    unless fields.sqlState? == some "42P01" do return some s!"unexpected COPY error {repr fields}"
    let rows ← ok! (← conn.query "SELECT count(*) FROM copy_modes")
    expectIs (okEq (rows[0]!.get (α := Int) 0 0) 0) "COPY recovery left data behind"
  finally
    conn.close

def listenNotify (ctx : Ctx) : Async (Option String) := do
  let listener ← connectUri ctx.url
  let sender ← connectUri ctx.url
  let _ ← ok! (← listener.listen "pg_lean_events")
  let _ ← ok! (← sender.notify "pg_lean_events" "payload-1")
  let n1 ← ok! (← listener.waitNotification 5000)
  let r ← match n1 with
    | some n =>
      if n.channel == "pg_lean_events" && n.payload == "payload-1" then
        let _ ← ok! (← sender.notify "pg_lean_events" "")
        match ← ok! (← listener.waitNotification 5000) with
        | some n2 => expectIs (n2.payload == "") s!"second payload {n2.payload}"
        | none => pure (some "second notification timed out")
      else
        pure (some s!"channel {n.channel} payload {n.payload}")
    | none => pure (some "notification timed out")
  listener.close
  sender.close
  pure r

def cancelSleep (ctx : Ctx) : Async (Option String) := do
  let conn ← connectUri ctx.url
  let task ← Async.toIO (conn.query "SELECT pg_sleep(30)")
  Std.Async.sleep (Std.Time.Millisecond.Offset.ofNat 500)
  conn.cancel
  let outcome : Except IO.Error (Except Error (Array Rows)) ←
    try
      pure (Except.ok (← Async.ofAsyncTask task))
    catch e => pure (Except.error e)
  let r ← match outcome with
    | .error e => pure (some s!"task error {e}")
    | .ok (.error (.server fields)) =>
      expectIs (fields.sqlState? == some "57014")
        s!"sqlstate {fields.sqlState?.getD "?"}"
    | .ok (.error e) => pure (some s!"unexpected error {toString e}")
    | .ok (.ok _) => pure (some "query completed despite cancel")
  match ← conn.query "SELECT 1" with
  | .ok _ =>
    conn.close
    pure r
  | .error e =>
    conn.close
    pure (some s!"connection unusable after cancel: {toString e}")

def extendedPrepare (ctx : Ctx) : Async (Option String) := do
  let conn ← connectUri ctx.url
  let stmt ← ok! (← conn.prepare "st" "SELECT $1::int4 + $2::int4 AS total")
  let r ←
    if stmt.paramTypes != #[23, 23] then
      pure (some s!"param oids {stmt.paramTypes}")
    else if stmt.columns.map (·.name) != #["total"] then
      pure (some "column metadata")
    else
      match ← conn.execute "st" #[some "40".toUTF8, some "2".toUTF8] with
      | .error e => pure (some (toString e))
      | .ok rows =>
        expectIs (okEq (rows.get (α := Int) 0 0) 42 && rows.tag == "SELECT 1")
          s!"result {repr rows.rows}"
  conn.close
  pure r

private def expectCachedInt (conn : Connection) (sql : String) (expected : Int)
    (params : Array (Option ByteArray) := #[]) : Async Unit := do
  let rows ← ok! (← conn.executeCached sql params)
  let value := rows.get (α := Int) 0 0
  unless rows.tag == "SELECT 1" && rows.rows.size == 1 && okEq value expected do
    throw (IO.userError s!"expected one row with {expected}, got {rows.tag}, {repr value}")

private def expectCacheStats (conn : Connection) (expected : StatementCache.Stats) : Async Unit := do
  let actual ← conn.statementCacheStats
  unless actual == expected do
    throw (IO.userError s!"expected cache counters {repr expected}, got {repr actual}")

def statementCacheReuse (ctx : Ctx) : Async (Option String) := do
  let conn ← connectUri ctx.url
  try
    let sql := "SELECT $1::int4 + 1"
    expectCachedInt conn sql 42 #[some "41".toUTF8]
    expectCachedInt conn sql 10 #[some "9".toUTF8]
    expectCachedInt conn sql 0 #[some "-1".toUTF8]
    expectCacheStats conn { prepared := 1, reused := 2 }
    pure none
  finally
    conn.close

def statementCacheCopyOut (ctx : Ctx) : Async (Option String) := do
  let cfg ← IO.ofExcept (ConnectConfig.parseUri ctx.url)
  let conn ← connect cfg (statementCacheCapacity := 1)
  try
    for _ in [:3] do
      let .error (.rejected (.rejectedInvalid "unexpected CopyOutResponse")) ←
          conn.executeCached "COPY (SELECT 1) TO STDOUT"
        | return some "expected COPY OUT to fail after draining"
    expectCachedInt conn "SELECT 1" 1
    let rows ← ok! (← conn.query "SELECT count(*)::int4 FROM pg_prepared_statements")
    expectIs (okEq (rows[0]!.get (α := Int) 0 0) 1) "COPY OUT leaked a prepared statement"
  finally
    conn.close

def statementCacheDeallocateAll (ctx : Ctx) : Async (Option String) := do
  let conn ← connectUri ctx.url
  try
    let sql := "SELECT $1::int4"
    expectCachedInt conn sql 1 #[some "1".toUTF8]
    let _ ← ok! (← conn.exec "DEALLOCATE ALL")
    expectCachedInt conn sql 2 #[some "2".toUTF8]
    expectCacheStats conn { prepared := 2, reused := 1, invalidated := 1 }
    expectCachedInt conn sql 3 #[some "3".toUTF8]
    expectCacheStats conn { prepared := 2, reused := 2, invalidated := 1 }
    pure none
  finally
    conn.close

def statementCacheDdlReanalysis (ctx : Ctx) : Async (Option String) := do
  let conn ← connectUri ctx.url
  try
    let _ ← ok! (← conn.exec "CREATE TEMP TABLE cached_reanalysis (id int4, v text)")
    let _ ← ok! (← conn.exec "INSERT INTO cached_reanalysis VALUES (1, '41'), (2, '42')")
    let sql := "SELECT id FROM cached_reanalysis WHERE v = $1"
    expectCachedInt conn sql 1 #[some "41".toUTF8]
    -- The result stays int4. Reanalysis fails because the old Parse fixed $1 as text.
    let _ ← ok! (← conn.exec "ALTER TABLE cached_reanalysis ALTER COLUMN v TYPE int4 USING v::int4")
    expectCachedInt conn sql 2 #[some "42".toUTF8]
    expectCacheStats conn { prepared := 2, reused := 1, invalidated := 1 }
    pure none
  finally
    conn.close

def statementCacheStaleInTransaction (ctx : Ctx) : Async (Option String) := do
  let conn ← connectUri ctx.url
  try
    let _ ← ok! (← conn.exec "CREATE TEMP TABLE cached_transaction (v int4)")
    let _ ← ok! (← conn.exec "INSERT INTO cached_transaction VALUES (7)")
    let sql := "SELECT v FROM cached_transaction"
    expectCachedInt conn sql 7
    let _ ← ok! (← conn.exec "BEGIN")
    let _ ← ok! (← conn.exec "ALTER TABLE cached_transaction ALTER COLUMN v TYPE int8")
    match ← conn.executeCached sql with
    | .error (.server fields) =>
      unless fields.sqlState? == some "0A000" do
        return some s!"expected SQLSTATE 0A000, got {fields.sqlState?.getD "?"}"
    | .error e => return some s!"expected a stale statement error, got {e}"
    | .ok _ => return some "expected a stale statement error"
    let status ← conn.quiescentTransactionStatus?
    unless status == some .failed do
      return some s!"expected a failed transaction, got {repr status}"
    expectCacheStats conn { prepared := 1, reused := 1, invalidated := 1 }
    let _ ← ok! (← conn.exec "ROLLBACK")
    expectCachedInt conn sql 7
    expectCacheStats conn { prepared := 2, reused := 1, invalidated := 1 }
    pure none
  finally
    conn.close

def portalSuspend (ctx : Ctx) : Async (Option String) := do
  let conn ← connectUri ctx.url
  let _ ← ok! (← conn.exec "BEGIN")
  let events ← ok! (← conn.run #[
    .parse "" "SELECT generate_series(1, 5)",
    .bind "cur" "",
    .execute "cur" 2,
    .sync])
  let r ←
    if !events.any (· matches .portalSuspended) then
      pure (some "no PortalSuspended after row-limited Execute")
    else do
      let rest ← ok! (← conn.run #[.execute "cur" 0, .closePortal "cur", .sync])
      let rows := rest.filterMap fun
        | .dataRow cols => some cols
        | _ => none
      expectIs (rows.size == 3 && rest.any (· matches .closeComplete))
        s!"resume yielded {rows.size} rows"
  let _ ← ok! (← conn.exec "COMMIT")
  conn.close
  pure r

def codecParamRoundtrip (ctx : Ctx) : Async (Option String) := do
  let conn ← connectUri ctx.url
  let bad ← IO.mkRef (#[] : Array String)
  let roundtrip (α : Type) [PgDecode α] [PgEncode α] [BEq α] [Repr α]
      (cast : String) (x : α) : Async Unit := do
    let fmt := PgEncode.format α
    let bytes := PgEncode.encode x
    let record (why : String) : IO Unit := bad.modify (·.push s!"{cast}: {why}")
    match ← conn.prepare "" s!"SELECT $1::{cast} AS v" with
    | .error e => record (toString e)
    | .ok _ =>
      match ← conn.execute "" #[bytes] #[fmt] #[1] with
      | .error e => record (toString e)
      | .ok rows =>
        match rows.get (α := α) 0 0 with
        | .error e => record s!"decode: {e}"
        | .ok y =>
          -- A lossy encoder can give two different values identical bytes.
          unless x == y do record s!"sent {repr x}, got back {repr y}"
  let roundtripBinary (encoded decoded : Type) [PgEncode encoded] [PgDecode decoded]
      [BEq decoded] [Repr decoded] (cast : String) (x : encoded) (want : decoded) : Async Unit := do
    let record (why : String) : IO Unit := bad.modify (·.push s!"binary {cast}: {why}")
    match ← conn.prepare "" s!"SELECT $1::{cast} AS v"
        #[PgEncode.typeOid encoded] with
    | .error e => record (toString e)
    | .ok _ =>
      match ← conn.execute "" #[PgEncode.encode x] #[PgEncode.format encoded] #[1] with
      | .error e => record (toString e)
      | .ok rows =>
        match rows.get (α := decoded) 0 0 with
        | .error e => record s!"decode: {e}"
        | .ok got =>
          unless got == want do
            record s!"got {repr got}, want {repr want}"
  roundtrip Int "int8" 9007199254740993
  roundtrip Int "int4" (-42)
  roundtrip Int "oid" 4294967295
  roundtripBinary BinaryInt16 Int16 "int2" (binaryInt16 (-2)) (-2)
  roundtripBinary BinaryInt32 Int32 "int4" (binaryInt32 (-2)) (-2)
  roundtripBinary BinaryInt64 Int64 "int8" (binaryInt64 (-2)) (-2)
  roundtrip Float "float8" 1.5
  roundtrip Float "float8" 1e-7
  roundtrip Float "float8" 1.0000000000000002
  roundtrip Float "float8" 1e20
  roundtrip Bool "bool" true
  roundtrip String "text" "héllo — 世界"
  roundtrip ByteArray "bytea" ((Crypto.ofHex? "deadbeef00ff").getD ByteArray.empty)
  roundtrip Std.Time.PlainDate "date"
    (Std.Time.PlainDate.ofEpochDay (uv (8780 + pgEpochDays)))
  roundtrip Std.Time.PlainTime "time" (Std.Time.PlainTime.ofNanoseconds (uv 47045500000000))
  roundtrip PgTime "time" .endOfDay
  roundtrip Std.Time.PlainDateTime "timestamp" (dateTimeOfPgMicros 758966400000000)
  roundtrip Std.Time.Timestamp "timestamptz"
    (Std.Time.Timestamp.ofNanosecondsSinceUnixEpoch (uv ((pgEpochSeconds + 987) * 1000000000)))
  match PgNumeric.fromString "12345.678" with
  | .ok n => roundtrip PgNumeric "numeric" n
  | .error e => bad.modify (·.push s!"numeric fixture: {e}")
  roundtrip PgInterval "interval" ⟨14, 3, 14706789000⟩
  conn.close
  let failures ← bad.get
  expectIs failures.isEmpty (String.intercalate "; " failures.toList)

def pipelineMidError (ctx : Ctx) : Async (Option String) := do
  let conn ← connectUri ctx.url
  let first := conn.run #[
    .parse "pa" "SELECT 1",
    .bind "" "pa", .execute "" 0, .sync]
  let failing := conn.run #[
    .parse "pb" "SELECT * FROM nonexistent_table_xyz",
    .bind "" "pb", .execute "" 0, .sync]
  let last := conn.run #[
    .parse "pc" "SELECT 3",
    .bind "" "pc", .execute "" 0, .sync]
  let (firstResult, failingResult, lastResult) ← do
    let (firstResult, rest) ← Async.concurrently first (Async.concurrently failing last)
    pure (firstResult, rest.1, rest.2)
  let firstEvents ← ok! firstResult
  let failingEvents ← ok! failingResult
  let lastEvents ← ok! lastResult
  conn.close
  let events := firstEvents ++ failingEvents ++ lastEvents
  let readies := readyStatuses events
  let errors := serverErrors events
  let parses := (events.filter (· matches .parseComplete)).size
  expectIs (readies.size == 3 && errors.size == 1 &&
      (errors[0]!.sqlState? == some "42P01") && parses == 2)
    s!"readies {readies.size} errors {errors.size} parses {parses}"

def txStatusTracking (ctx : Ctx) : Async (Option String) := do
  let conn ← connectUri ctx.url
  let lastTx (events : Array Machine.Event) : Option TxStatus :=
    (readyStatuses events)[0]?
  let e1 ← ok! (← conn.run #[.simpleQuery "BEGIN"])
  let e2 ← ok! (← conn.run #[.simpleQuery "SELECT 1/0"])
  let e3 ← ok! (← conn.run #[.simpleQuery "ROLLBACK"])
  conn.close
  expectIs (lastTx e1 == some .inTransaction && lastTx e2 == some .failed &&
      lastTx e3 == some .idle && (serverErrors e2)[0]?.bind (·.sqlState?) == some "22012")
    s!"tx {repr (lastTx e1)} {repr (lastTx e2)} {repr (lastTx e3)}"

def bigRow (ctx : Ctx) : Async (Option String) := do
  let conn ← connectUri ctx.url
  let n := 10 * 1024 * 1024
  let rows ← ok! (← conn.query s!"SELECT repeat('x', {n}) AS big")
  conn.close
  match rows[0]!.get (α := String) 0 0 with
  | .ok s => expectIs (s.length == n) s!"length {s.length}"
  | .error e => pure (some e)

def unicodeRoundtrip (ctx : Ctx) : Async (Option String) := do
  let conn ← connectUri ctx.url
  let _ ← ok! (← conn.exec "CREATE TEMP TABLE データ (名前 text)")
  let _ ← ok! (← conn.exec "INSERT INTO データ VALUES ('héllo🐘')")
  let rows ← ok! (← conn.query "SELECT 名前 FROM データ")
  let encoding ← conn.parameter? "server_encoding"
  conn.close
  let r := rows[0]!.getByName (α := String) 0 "名前"
  expectIs (okEq r "héllo🐘" && encoding != some "SQL_ASCII") s!"got {repr r}"

def errorFieldCompleteness (ctx : Ctx) : Async (Option String) := do
  let conn ← connectUri ctx.url
  let _ ← ok! (← conn.exec "CREATE TEMP TABLE dup_test (id int4 PRIMARY KEY)")
  let _ ← ok! (← conn.exec "INSERT INTO dup_test VALUES (1)")
  let r ← match ← conn.exec "INSERT INTO dup_test VALUES (1)" with
    | .error (.server fields) =>
      expectIs (fields.sqlState? == some "23505" && fields.constraintName?.isSome &&
          fields.tableName? == some "dup_test" && fields.schemaName?.isSome &&
          fields.detail?.isSome && fields.severityCode? == some "ERROR")
        s!"fields {repr fields.fields}"
    | other => pure (some s!"expected unique violation, got ok={other matches .ok _}")
  conn.close
  pure r

def noticeDelivery (ctx : Ctx) : Async (Option String) := do
  let delivered : Std.Channel Unit ← Std.Channel.new
  let conn ← connectUri ctx.url (onNotice := fun fields => do
    if fields.message? == some "pg-lean says hi" then
      discard <| delivered.trySend ())
  let _ ← ok! (← conn.exec "DO $$ BEGIN RAISE NOTICE 'pg-lean says hi'; END $$")
  conn.close
  -- A callback can itself call close, so close cannot join its worker.
  Selectable.one #[
    .case delivered.recvSelector (fun _ => pure none),
    .case (← Selector.sleep 5000) (fun _ => pure (some "notice delivery timed out"))]

def simpleShapes (ctx : Ctx) : Async (Option String) := do
  let conn ← connectUri ctx.url
  let empty ← ok! (← conn.query "")
  let multi ← ok! (← conn.query "SELECT 1 AS a; SELECT 2 AS b, 3 AS c")
  conn.close
  expectIs (empty.map (·.tag) == #["EMPTY"] && multi.size == 2 &&
      okEq (multi[1]!.get (α := Int) 0 1) 3)
    s!"empty {repr (empty.map (·.tag))} multi {multi.size}"

def transportSecurity (url : String) (expectClientCert : Bool := false) : Async (Option String) := do
  let cfg ← match ConnectConfig.parseUri url with
    | .ok cfg => pure cfg
    | .error e => return some s!"url: {e}"
  let conn ← connect cfg
  let localTls := conn.usesTls
  let certificate := ← conn.peerCertificate?
  let verified := (← conn.verifiedPeerChain?).isSome
  let alpn ← conn.alpnProtocol?
  let expectedAlpn := if cfg.sslNegotiation == .direct then some "postgresql" else none
  let result ← conn.query
    "SELECT ssl, client_dn IS NOT NULL FROM pg_stat_ssl WHERE pid = pg_backend_pid()"
  conn.close
  let rows ← ok! result
  let some serverTls := rows[0]?.bind fun row => (row.get (α := Bool) 0 0).toOption
    | return some "missing pg_stat_ssl entry"
  let clientCert := rows[0]?.bind fun row => (row.get (α := Bool) 0 1).toOption
  if localTls != serverTls then
    pure (some s!"client TLS={localTls}, pg_stat_ssl={serverTls}")
  else if localTls && certificate.isNone then
    pure (some "TLS connection did not expose the server leaf certificate")
  else if cfg.sslMode.policy.requireEncryption && !localTls then
    pure (some s!"sslmode={repr cfg.sslMode} connected without TLS")
  else if cfg.sslMode == .disable && localTls then
    pure (some "sslmode=disable unexpectedly used TLS")
  else if cfg.sslMode == .verifyFull && !verified then
    pure (some "verify-full did not authenticate the server during the handshake")
  else if alpn != expectedAlpn then
    pure (some s!"expected ALPN {repr expectedAlpn}, got {repr alpn}")
  else if expectClientCert && clientCert != some true then
    pure (some "pg_stat_ssl did not report a client certificate")
  else
    pure none

def poolParallelBackends (ctx : Ctx) : Async (Option String) := do
  let pool ← match ← Pool.connectUri ctx.url { size := 4 } with
    | .ok pool => pure pool
    | .error e => return some s!"pool startup: {e}"
  let started ← IO.monoNanosNow
  let mut tasks := #[]
  for _ in [0:4] do
    tasks := tasks.push (← Async.toIO do
      match ← pool.withConnection fun conn => do
        match ← conn.query "SELECT pg_backend_pid(), pg_sleep(0.25)" with
        | .error _ => pure none
        | .ok rows => pure ((rows[0]!.get (α := Int) 0 0).toOption)
      with
      | .ok pid => pure pid
      | .error _ => pure none)
  let mut pids := #[]
  for task in tasks do
    if let some pid ← Async.ofAsyncTask task then
      unless pids.contains pid do
        pids := pids.push pid
  let elapsedMs := ((← IO.monoNanosNow) - started) / 1000000
  pool.close
  expectIs (pids.size == 4 && elapsedMs < 800)
    s!"backends {repr pids}, elapsed {elapsedMs}ms (four serial sleeps need about 1000ms)"

def poolReplacesTerminatedBackend (ctx : Ctx) : Async (Option String) := do
  let pool ← match ← Pool.connectUri ctx.url { size := 1 } with
    | .ok pool => pure pool
    | .error e => return some s!"pool startup: {e}"
  let first ← pool.withConnection fun conn => do
    match ← conn.query "SELECT pg_backend_pid()" with
    | .error e => pure (none, some s!"initial pid: {e}")
    | .ok rows =>
      match (rows[0]!.get (α := Int) 0 0).toOption with
      | none => pure (none, some "initial pid did not decode")
      | some pid =>
        let killer ← connectUri ctx.url
        let killed ← killer.query s!"SELECT pg_terminate_backend({pid})"
        killer.close
        match killed with
        | .error e => pure (some pid, some s!"terminate: {e}")
        | .ok _ =>
          -- The checked-out physical session must surface its original
          -- disconnect once; the pool never retries user SQL implicitly.
          match ← conn.query "SELECT 1" with
          | .error _ => pure (some pid, none)
          | .ok _ => pure (some pid, some "query unexpectedly survived termination")
  let result ← match first with
    | .error e => pure (some s!"first checkout: {e}")
    | .ok (_, some why) => pure (some why)
    | .ok (none, none) => pure (some "first checkout returned no pid")
    | .ok (some oldPid, none) =>
      match ← pool.withConnection fun conn => do
        match ← conn.query "SELECT pg_backend_pid()" with
        | .error _ => pure none
        | .ok rows => pure ((rows[0]!.get (α := Int) 0 0).toOption)
      with
      | .error e => pure (some s!"replacement checkout: {e}")
      | .ok none => pure (some "replacement pid did not decode")
      | .ok (some newPid) =>
        expectIs (newPid != oldPid) s!"replacement reused terminated pid {oldPid}"
  pool.close
  pure result

def transactionConsumedError (ctx : Ctx) : Async (Option String) := do
  let conn ← connectUri ctx.url
  try
    discard <| ok! (← conn.exec "CREATE TEMP TABLE tx_abort AS SELECT 1 AS v")
    let result ← conn.withTransaction {} fun tx => do
      discard <| ok! (← tx.exec "UPDATE tx_abort SET v = 2")
      let .error e ← tx.query "SELECT 1/0"
        | throw (IO.userError "expected division by zero")
      unless e.sqlState? == some "22012" do return .error e
      pure (.ok ())
    let .error (.transactionAborted tags) := result
      | return some s!"expected rollback, got {repr result}"
    unless tags == #["ROLLBACK"] do return some s!"unexpected tags {tags}"
    let rows ← ok! (← conn.query "SELECT v FROM tx_abort")
    expectIs (okEq (rows[0]!.get (α := Int) 0 0) 1) "aborted UPDATE persisted"
  finally
    conn.close

def transactionSavepointRecovery (ctx : Ctx) : Async (Option String) := do
  let pool ← match ← Pool.connectUri ctx.url { size := 1 } with
    | .ok pool => pure pool
    | .error e => return some s!"pool startup: {e}"
  let tx ← pool.withTransaction {} fun conn => do
    match ← conn.exec
        "CREATE TEMP TABLE pg_lean_tx_savepoint (id int4 PRIMARY KEY)" with
    | .error error => return .error error
    | .ok _ => pure ()
    match ← conn.exec "INSERT INTO pg_lean_tx_savepoint VALUES (1)" with
    | .error error => return .error error
    | .ok _ => pure ()
    let duplicate ← conn.withSavepoint fun nested =>
      nested.exec "INSERT INTO pg_lean_tx_savepoint VALUES (1)"
    let duplicateWhy := match duplicate with
      | .error (.actionFailed error) =>
        if error.sqlState? == some "23505" then none
        else some s!"savepoint SQLSTATE {repr error.sqlState?}"
      | .error failure => some s!"savepoint failure {repr failure}"
      | .ok _ => some "duplicate insert unexpectedly succeeded"
    -- This statement can succeed only if ROLLBACK TO SAVEPOINT restored the
    -- transaction from PostgreSQL's failed state before the error returned.
    match ← conn.exec "INSERT INTO pg_lean_tx_savepoint VALUES (2)" with
    | .error error => return .error error
    | .ok _ => pure (.ok duplicateWhy)
  let txWhy := match tx with
    | .error error => some s!"pool transaction: {error}"
    | .ok (.error failure) => some s!"transaction: {repr failure}"
    | .ok (.ok why) => why
  let landed ← pool.withConnection fun conn =>
    conn.query "SELECT count(*)::int8, sum(id)::int8 FROM pg_lean_tx_savepoint"
  let landedWhy := match landed with
    | .error error => some s!"landing checkout: {error}"
    | .ok (.error error) => some s!"landing query: {error}"
    | .ok (.ok rows) =>
      let count := rows[0]?.bind fun row => (row.get (α := Int) 0 0).toOption
      let sum := rows[0]?.bind fun row => (row.get (α := Int) 0 1).toOption
      if count == some 2 && sum == some 3 then none
      else some s!"committed rows count={repr count} sum={repr sum}"
  let _ ← pool.withConnection fun conn =>
    conn.exec "DROP TABLE IF EXISTS pg_lean_tx_savepoint"
  let healthWhy ← poolIsIdle pool 1
  pool.close
  pure (combineWhy (combineWhy txWhy landedWhy) healthWhy)

def transactionNonretryableOnce (ctx : Ctx) : Async (Option String) := do
  let pool ← match ← Pool.connectUri ctx.url { size := 1 } with
    | .ok pool => pure pool
    | .error e => return some s!"pool startup: {e}"
  let calls ← IO.mkRef 0
  let retried ← pool.withTransactionRetry {} {
      maxAttempts := 5, initialBackoffMs := 0, maxBackoffMs := 0 } fun conn => do
    calls.modify (· + 1)
    conn.exec "SELECT 1 / 0"
  let callCount ← calls.get
  let resultWhy := match retried.result with
    | .error (.transaction (.actionFailed error)) =>
      if error.sqlState? == some "22012" then none
      else some s!"nonretryable SQLSTATE {repr error.sqlState?}"
    | other => some s!"nonretryable result {repr other}"
  let attemptsWhy :=
    if retried.attempts == 1 && callCount == 1 then none
    else some s!"reported attempts={retried.attempts}, callback calls={callCount}"
  let healthWhy ← poolIsIdle pool 1
  pool.close
  pure (combineWhy (combineWhy resultWhy attemptsWhy) healthWhy)

def transactionConnectionFatalRetry (ctx : Ctx) : Async (Option String) := do
  let pool ← match ← Pool.connectUri ctx.url { size := 1 } with
    | .ok pool => pure pool
    | .error e => return some s!"pool startup: {e}"
  let calls ← IO.mkRef 0
  let pids ← IO.mkRef (#[] : Array Int)
  let killProblem ← IO.mkRef (none : Option String)
  let retried ← pool.withTransactionRetry {} {
      maxAttempts := 3, initialBackoffMs := 0, maxBackoffMs := 0 } fun conn => do
    calls.modify (· + 1)
    let attempt ← calls.get
    match ← conn.query "SELECT pg_backend_pid()" with
    | .error error => return .error error
    | .ok rows =>
      let some pid := rows[0]?.bind fun row =>
          (row.get (α := Int) 0 0).toOption
        | return .ok (-1)
      pids.modify (·.push pid)
      if attempt == 1 then
        let killer ← connectUri ctx.url
        let killed ← killer.query s!"SELECT pg_terminate_backend({pid})"
        killer.close
        match killed with
        | .ok rows =>
          unless rows[0]?.bind (fun row =>
              (row.get (α := Bool) 0 0).toOption) == some true do
            killProblem.set (some "pg_terminate_backend returned false")
        | .error error =>
          killProblem.set (some s!"pg_terminate_backend: {error}")
        -- The action reports the dead session.  The retry loop must release
        -- this lease before acquiring the next physical backend.
        match ← conn.query "SELECT 1" with
        | .error error => pure (.error error)
        | .ok _ =>
          killProblem.set (some "terminated backend accepted another query")
          pure (.ok pid)
      else
        pure (.ok pid)
  let callbackCount ← calls.get
  let seen ← pids.get
  let resultWhy := match retried.result with
    | .ok finalPid =>
      if seen.size == 2 && seen[0]? != seen[1]? && seen[1]? == some finalPid then none
      else some s!"backend sequence {repr seen}, final={finalPid}"
    | .error error => some s!"fatal retry result {repr error}"
  let attemptsWhy :=
    if retried.attempts == 2 && callbackCount == 2 then none
    else some s!"reported attempts={retried.attempts}, callback calls={callbackCount}"
  let healthWhy ← poolIsIdle pool 1
  pool.close
  pure (combineWhy
    (combineWhy (combineWhy resultWhy attemptsWhy) (← killProblem.get)) healthWhy)

def transactionSerializationRetry (ctx : Ctx) : Async (Option String) := do
  let table ← freshTableName "tx_serial"
  if let some why ← adminExec ctx
      s!"CREATE TABLE {table} (id int4 PRIMARY KEY, value int4 NOT NULL); \
         INSERT INTO {table} VALUES (1, 0)" then
    return some s!"fixture setup: {why}"
  let pool ← match ← Pool.connectUri ctx.url { size := 2 } with
    | .ok pool => pure pool
    | .error e =>
      discard <| adminExec ctx s!"DROP TABLE IF EXISTS {table}"
      return some s!"pool startup: {e}"
  let snapshotTaken : IO.Promise Unit ← IO.Promise.new
  let competitorDone : IO.Promise Unit ← IO.Promise.new
  let calls ← IO.mkRef 0
  let transientStates ← IO.mkRef (#[] : Array String)
  let options : Transaction.Options := { isolation := .serializable }
  let retryTask ← Async.toIO <| pool.withTransactionRetry options {
      maxAttempts := 3, initialBackoffMs := 0, maxBackoffMs := 0 } fun conn => do
    calls.modify (· + 1)
    let attempt ← calls.get
    if attempt == 1 then
      -- Establish the losing transaction's serializable snapshot before the
      -- competitor changes and commits the row.
      match ← conn.query s!"SELECT value FROM {table} WHERE id = 1" with
      | .error error => return .error error
      | .ok _ => pure ()
      discard <| snapshotTaken.resolve ()
      await competitorDone
    let update ← conn.exec s!"UPDATE {table} SET value = value + 1 WHERE id = 1"
    if let .error error := update then
      if let some state := error.sqlState? then
        transientStates.modify (·.push state)
    pure update
  await snapshotTaken
  let competitor ← pool.withTransaction options fun conn => do
    match ← conn.query s!"SELECT value FROM {table} WHERE id = 1" with
    | .error error => return .error error
    | .ok _ => conn.exec s!"UPDATE {table} SET value = value + 1 WHERE id = 1"
  discard <| competitorDone.resolve ()
  let retried ← Async.ofAsyncTask retryTask
  let callCount ← calls.get
  let states ← transientStates.get
  let competitorWhy := match competitor with
    | .ok (.ok _) => none
    | other => some s!"serialization competitor {repr other}"
  let retryWhy := match retried.result with
    | .ok _ =>
      if retried.attempts == 2 && callCount == 2 && states.contains "40001" then none
      else some s!"attempts={retried.attempts}, calls={callCount}, states={repr states}"
    | .error error => some s!"serialization retry {repr error}; states={repr states}"
  let valueResult ← pool.withConnection fun conn =>
    conn.query s!"SELECT value FROM {table} WHERE id = 1"
  let valueWhy := match valueResult with
    | .error error => some s!"value checkout: {error}"
    | .ok (.error error) => some s!"value query: {error}"
    | .ok (.ok rows) =>
      let value := rows[0]?.bind fun row => (row.get (α := Int) 0 0).toOption
      if value == some 2 then none else some s!"final value {repr value}"
  let healthWhy ← poolIsIdle pool 2
  pool.close
  let cleanupWhy ← adminExec ctx s!"DROP TABLE IF EXISTS {table}"
  pure (combineWhy
    (combineWhy (combineWhy (combineWhy competitorWhy retryWhy) valueWhy) healthWhy)
    (cleanupWhy.map ("fixture cleanup: " ++ ·)))

def transactionDeadlock (ctx : Ctx) : Async (Option String) := do
  let table ← freshTableName "tx_deadlock"
  if let some why ← adminExec ctx
      s!"CREATE TABLE {table} (id int4 PRIMARY KEY, value int4 NOT NULL); \
         INSERT INTO {table} VALUES (1, 0), (2, 0)" then
    return some s!"fixture setup: {why}"
  let pool ← match ← Pool.connectUri ctx.url { size := 2 } with
    | .ok pool => pure pool
    | .error e =>
      discard <| adminExec ctx s!"DROP TABLE IF EXISTS {table}"
      return some s!"pool startup: {e}"
  let firstLocked : IO.Promise Unit ← IO.Promise.new
  let secondLocked : IO.Promise Unit ← IO.Promise.new
  let firstTask ← Async.toIO <| pool.withTransaction {} fun conn => do
    match ← conn.exec s!"UPDATE {table} SET value = value + 1 WHERE id = 1" with
    | .error error => return .error error
    | .ok _ => pure ()
    discard <| firstLocked.resolve ()
    await secondLocked
    conn.exec s!"UPDATE {table} SET value = value + 1 WHERE id = 2"
  let secondTask ← Async.toIO <| pool.withTransaction {} fun conn => do
    match ← conn.exec s!"UPDATE {table} SET value = value + 1 WHERE id = 2" with
    | .error error => return .error error
    | .ok _ => pure ()
    discard <| secondLocked.resolve ()
    await firstLocked
    conn.exec s!"UPDATE {table} SET value = value + 1 WHERE id = 1"
  let first ← Async.ofAsyncTask firstTask
  let second ← Async.ofAsyncTask secondTask
  let stateOf := fun result => match result with
    | .ok (.error failure) => failure.error?.bind Error.sqlState?
    | _ => none
  let firstState := stateOf first
  let secondState := stateOf second
  let successCount :=
    (if first matches .ok (.ok _) then 1 else 0) +
    (if second matches .ok (.ok _) then 1 else 0)
  let outcomeWhy :=
    if successCount == 1 &&
        ((firstState == some "40P01") != (secondState == some "40P01")) then none
    else some s!"deadlock first={repr first}, second={repr second}"
  let values ← pool.withConnection fun conn =>
    conn.query s!"SELECT sum(value)::int8 FROM {table}"
  let valueWhy := match values with
    | .error error => some s!"value checkout: {error}"
    | .ok (.error error) => some s!"value query: {error}"
    | .ok (.ok rows) =>
      let sum := rows[0]?.bind fun row => (row.get (α := Int) 0 0).toOption
      if sum == some 2 then none else some s!"committed value sum {repr sum}"
  let healthWhy ← poolIsIdle pool 2
  pool.close
  let cleanupWhy ← adminExec ctx s!"DROP TABLE IF EXISTS {table}"
  pure (combineWhy (combineWhy (combineWhy outcomeWhy valueWhy) healthWhy)
    (cleanupWhy.map ("fixture cleanup: " ++ ·)))

def protocolNegotiation (ctx : Ctx) : Async (Option String) := do
  let cfg ← match ConnectConfig.parseUri ctx.url with
    | .ok cfg => pure cfg
    | .error e => return some s!"url: {e}"
  let conn ← connect { cfg with requestedVersion := .v3_2 }
  let version ← conn.protocolVersion
  let server := (← conn.parameter? "server_version").getD "?"
  let keySize := (conn.cancelKey.map (·.secret.size)).getD 0
  let modern := !(server.startsWith "17") && !(server.startsWith "16") &&
    !(server.startsWith "15") && !(server.startsWith "14")
  let r ←
    if modern then
      -- PG 18+: 3.2 accepted, variable-length cancel key
      if version != .v3_2 then pure (some s!"expected 3.2, got {repr version}")
      else if keySize ≤ 4 then pure (some s!"expected long cancel key, got {keySize}")
      else do
        -- cancellation must work with the long key
        let task ← Async.toIO (conn.query "SELECT pg_sleep(30)")
        Std.Async.sleep (Std.Time.Millisecond.Offset.ofNat 500)
        conn.cancel
        let outcome : Except IO.Error (Except Error (Array Rows)) ←
          try
            pure (Except.ok (← Async.ofAsyncTask task))
          catch e => pure (Except.error e)
        match outcome with
        | .ok (.error (.server fields)) =>
          expectIs (fields.sqlState? == some "57014") "3.2 cancel sqlstate"
        | _ => pure (some "3.2 cancel did not interrupt")
    else
      -- pre-18 servers negotiate down to 3.0 with a 4-byte key
      expectIs (version == .v3_0 && keySize == 4)
        s!"expected downgrade to 3.0/4-byte key, got {repr version}/{keySize}"
  let alive ← conn.query "SELECT 1"
  conn.close
  match alive with
  | .ok _ => pure r
  | .error e => pure (some s!"connection dead after negotiation: {toString e}")

def runChecklist : Async UInt32 := do
  let some url ← IO.getEnv "PG_URL"
    | do
      IO.eprintln "PG_URL not set (postgres://user[:pass]@host:port/db)"
      return 2
  let ctx : Ctx := { url, failures := ← IO.mkRef 0 }
  let probe ← connectUri url
  IO.println s!"live checklist (server {(← probe.parameter? "server_version").getD "?"})"
  probe.close
  item ctx "transport.sslmode" (transportSecurity ctx.url)
  item ctx "simple.shapes" (simpleShapes ctx)
  item ctx "extended.prepare_describe" (extendedPrepare ctx)
  item ctx "extended.portal_suspend" (portalSuspend ctx)
  item ctx "statement_cache.reuse" (statementCacheReuse ctx)
  item ctx "statement_cache.copy_out" (statementCacheCopyOut ctx)
  item ctx "statement_cache.deallocate_all" (statementCacheDeallocateAll ctx)
  item ctx "statement_cache.ddl_reanalysis" (statementCacheDdlReanalysis ctx)
  item ctx "statement_cache.stale_in_transaction" (statementCacheStaleInTransaction ctx)
  item ctx "codec.param_roundtrip" (codecParamRoundtrip ctx)
  item ctx "pipeline.mid_error" (pipelineMidError ctx)
  item ctx "tx.status_tracking" (txStatusTracking ctx)
  item ctx "errors.field_completeness" (errorFieldCompleteness ctx)
  item ctx "notices.raise_notice" (noticeDelivery ctx)
  item ctx "unicode.identifiers_data" (unicodeRoundtrip ctx)
  item ctx "bigrow.10mb" (bigRow ctx)
  item ctx "copy.roundtrip_100k" (copyRoundtrip ctx)
  item ctx "copy.direction_and_server_errors" (copyRecovery ctx)
  item ctx "notify.cross_connection" (listenNotify ctx)
  item ctx "cancel.pg_sleep" (cancelSleep ctx)
  item ctx "pool.parallel_four_backends" (poolParallelBackends ctx)
  item ctx "pool.replaces_terminated_backend" (poolReplacesTerminatedBackend ctx)
  item ctx "transaction.savepoint_unique_recovery" (transactionSavepointRecovery ctx)
  item ctx "transaction.consumed_error_rollback" (transactionConsumedError ctx)
  item ctx "transaction.nonretryable_once" (transactionNonretryableOnce ctx)
  item ctx "transaction.serialization_retry" (transactionSerializationRetry ctx)
  item ctx "transaction.deadlock_40P01" (transactionDeadlock ctx)
  item ctx "transaction.connection_fatal_retry" (transactionConnectionFatalRetry ctx)
  item ctx "protocol.negotiate_3_2" (protocolNegotiation ctx)
  let failures ← ctx.failures.get
  if failures == 0 then
    IO.println "ALL PASS"
    return 0
  else
    IO.println s!"{failures} FAILURE(S)"
    return 1

def connectOnly (url : String) (expectClientCert : Bool := false) : Async UInt32 := do
  try
    if let some reason ← transportSecurity url expectClientCert then
      IO.eprintln s!"CONNECT FAIL: {reason}"
      return (1 : UInt32)
    IO.println "CONNECT PASS"
    return (0 : UInt32)
  catch e =>
    IO.eprintln s!"CONNECT FAIL: {e}"
    return (1 : UInt32)

def connectExpectMechanism (url expected : String) : Async UInt32 := do
  try
    let conn ← connectUri url
    let actual ← conn.negotiatedSaslMechanism?
    if actual != some expected then
      conn.close
      IO.eprintln s!"CONNECT FAIL: expected SASL mechanism {expected}, got {repr actual}"
      return (1 : UInt32)
    match ← conn.query "SELECT 1" with
    | .ok _ =>
      conn.close
      IO.println s!"CONNECT PASS mechanism={expected}"
      return (0 : UInt32)
    | .error e =>
      conn.close
      IO.eprintln s!"CONNECT FAIL: {e}"
      return (1 : UInt32)
  catch e =>
    IO.eprintln s!"CONNECT FAIL: {e}"
    return (1 : UInt32)

private def asyncMain (args : List String) : Async UInt32 := do
  match args with
  | [] => runChecklist
  | ["--connect", url] => connectOnly url
  | ["--connect-expect-client-cert", url] => connectOnly url true
  | ["--connect-expect-mechanism", url, mechanism] =>
    connectExpectMechanism url mechanism
  | _ =>
    IO.eprintln
      "usage: pg_live_test [--connect URL | --connect-expect-client-cert URL | \
        --connect-expect-mechanism URL MECHANISM]"
    return (2 : UInt32)

def main (args : List String) : IO UInt32 :=
  Async.block (asyncMain args)
