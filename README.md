# pg-lean

[![CI](https://github.com/pb64-lean/pg-lean/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/pb64-lean/pg-lean/actions/workflows/ci.yml) [![PG live](https://github.com/pb64-lean/pg-lean/actions/workflows/pg-live.yml/badge.svg?branch=main)](https://github.com/pb64-lean/pg-lean/actions/workflows/pg-live.yml) [![Assurance](https://github.com/pb64-lean/pg-lean/actions/workflows/assurance.yml/badge.svg?branch=main)](https://github.com/pb64-lean/pg-lean/actions/workflows/assurance.yml)

A PostgreSQL client for Lean 4 built on the standard library's networking
foundations (`Std.Async.TCP`). Lean implements the PostgreSQL and TLS 1.3
state machines. PostgreSQL message decoding uses a bounded C scan for ASCII
CStrings. A second C helper interrupts stalled socket operations at their
deadline. The cooperative connection loop drives the sans-I/O `Tls.Client`
state machine from `tls13-lean`, which provides native cryptographic primitives
from HACL\*/Vale, BearSSL, Fiat-Crypto, and mlkem-native.

Bazel fetches `rules_lean` and `tls13-lean` as public GitHub source archives
pinned by full commit SHA and SHA-256 integrity in `MODULE.bazel`. Lake
fetches `tls13-lean` from its public Git repository at the same commit.
`lake build` produces the `Pg` static library, including both C helpers.
Bazel and Lake both support native executables. Lake automatically builds and
links the dependency's `tls13_native` archive for downstream executables.
For offline native builds, set `TLS13_LAKE_ARCHIVE_CACHE` to a directory
containing the four pinned source archives. Lake verifies their SHA-256 hashes.

## Status

The live checklist covers **PostgreSQL 17 and 18** over plaintext and TLS 1.3
with **trust, SCRAM-SHA-256, cleartext-password, and md5** authentication.
The TLS verification matrix also exercises PostgreSQL certificate authentication.
PostgreSQL 18 deprecates md5 authentication. The checklist exercises wire
protocol **3.0 and 3.2**. PostgreSQL 18 accepts 3.2 with variable-length cancel
keys, and PostgreSQL 17 negotiates down via `NegotiateProtocolVersion`.

```
$ scripts/pg-live.sh 18 scram tls
...
PASS statement_cache.reuse
PASS statement_cache.deallocate_all
PASS statement_cache.ddl_reanalysis
PASS statement_cache.stale_in_transaction
...
ALL PASS
```

## Usage

```lean
import Pg

open Std.Async

def demo : Async Unit := do
  -- `verify-full` authenticates both the certificate chain and server name.
  let conn ← Pg.connectUri
    "postgres://bill:secret@localhost:5432/mydb?sslmode=verify-full&sslrootcert=/path/to/root.crt"
  -- simple query (multi-statement capable)
  let results ← conn.query "SELECT id, name FROM users WHERE active"
  match results with
  | .ok rows =>
    for i in [0:rows[0]!.rows.size] do
      let id ← IO.ofExcept (rows[0]!.get (α := Int) i 0)
      let name ← IO.ofExcept (rows[0]!.getByName (α := String) i "name")
      IO.println s!"{id}: {name}"
  | .error e => IO.eprintln (toString e)   -- SQLSTATE preserved: e.sqlState?
  -- extended protocol with typed parameters
  let _ ← conn.prepare "by_id" "SELECT name FROM users WHERE id = $1"
  let _ ← conn.execute "by_id" #[some "42".toUTF8]
  -- same, with the statement cached per connection: Parse is sent on first
  -- use only, later calls bind the server-side statement (bounded LRU cache;
  -- see `Connection.executeCached` for invalidation and pooler caveats)
  let _ ← conn.executeCached "SELECT name FROM users WHERE id = $1" #[some "42".toUTF8]
  -- COPY, LISTEN/NOTIFY, cancellation
  let _ ← conn.copyInChunks "COPY t FROM STDIN" #["1\ta\n".toUTF8]
  let _ ← conn.listen "events"
  let _ ← conn.waitNotification 1000
  conn.cancel   -- from another task, via a separate CancelRequest connection
  conn.close

-- Block once, at the executable boundary; library callers compose `demo`
-- directly with other cooperative `Async` work.
def main : IO Unit := demo.block
```

Connection and query operations return `Std.Async.Async`. Multiple callers may
submit bounded batches to one connection concurrently; none of them drives the
socket or occupies a worker while waiting for its reply.

`ConnectConfig.connectTimeoutMs` defaults to 15 seconds. One monotonic
deadline covers address resolution, connection attempts (including fallback),
TLS negotiation, startup, authentication (including periodic checks during
SCRAM key derivation) and cleanup. Cancellation uses the same budget on a
fresh socket to the original peer IP and port. On plaintext it waits for TCP
EOF. On TLS it sends `close_notify` after the request and waits for the peer's
`close_notify`.
Set the timeout to `0` to disable it. Timed reads unregister their receive
selector. A stalled connect or write triggers
socket shutdown and the client waits for the native operation to finish.

The optional `onNotice` callback runs asynchronously in wire order, one notice
at a time per connection. It can call `conn.close` while a query is in flight.
Neither query completion nor `close` waits for callbacks. Callback exceptions
leave the connection and later notices unaffected.

For independent PostgreSQL backends, use the fixed-size connection pool. Pool
construction opens every physical connection concurrently and succeeds
all-or-nothing; `withConnection` gives its callback exclusive use of one
session and always returns the lease:

```lean
def pooledDemo : Async Unit := do
  let pool ← match ← Pg.Pool.connectUri
      "postgres://bill:secret@localhost:5432/mydb"
      { size := 8, acquireTimeoutMs := 15000, maxWaiters := 1024 } with
    | .ok pool => pure pool
    | .error e => throw (IO.userError s!"pool startup: {e}")
  match ← pool.withConnection fun conn =>
      conn.query "SELECT id, name FROM jobs WHERE ready" with
  | .error poolError => IO.eprintln s!"checkout: {poolError}"
  | .ok (.error pgError) => IO.eprintln s!"query: {pgError}"
  | .ok (.ok rows) => IO.println s!"{rows[0]!.rows.size} job(s)"
  pool.close
```

Waiters are FIFO, bounded by `maxWaiters`, and subject to
`acquireTimeoutMs` (`0` means no timeout). Hold one lease for the whole
transaction, COPY stream, prepared-statement sequence, or LISTEN lifetime so
all operations retain physical-session affinity. Returning an open connection
while a transaction is active or failed triggers one `ROLLBACK`; fatal and
non-quiescent connections are retired and replaced on a later checkout (or
immediately when a waiter already needs the slot). User SQL is never retried.
Prepared statements and other session state remain local to their physical
connection: the pool deliberately does not run `DISCARD ALL`, so borrowers
must clean up `SET`, temporary objects, advisory locks, and LISTEN state they
do not want a later borrower to inherit. Do not retain a connection or leave
spawned work using it after the callback returns.

`Pool.close` rejects queued and future checkouts, closes idle sessions, and
waits for active callbacks before returning; concurrent calls are idempotent.
Call it outside `withConnection`: invoking `close` from inside a lease callback
would wait for that same callback to return.
The optional notice callback passed to `Pool.connect`/`connectUri` can run for
multiple physical connections, so shared callback state must be concurrency
safe. `Pool.stats` exposes configured, idle, active, opening, retiring, and
queued counts for diagnostics.

Transactions use typed options and keep the lease scoped automatically:

```lean
let outcome ← pool.withTransaction {
    isolation := .serializable, readOnly := false } fun conn => do
  conn.exec "UPDATE accounts SET balance = balance - 10 WHERE id = 1"
```

`Connection.withTransaction` is the corresponding entry point when a session
is already leased. Nested transactions become scoped savepoints.
`Connection.withSavepoint` returns `.actionFailed error` only after rolling
back to and releasing its internally named savepoint, so the caller can inspect
`error.sqlState?` and continue the outer transaction. Transaction failures
distinguish action, cleanup, connection-loss, and unknown-outcome COMMIT errors.
Success requires an idle session and exactly one `COMMIT` tag. If a callback
consumes a server error and PostgreSQL rolls the transaction back, the result
is `.transactionAborted #["ROLLBACK"]` even if the connection drops between
the `ROLLBACK` tag and `ReadyForQuery`.

`Pool.withTransactionRetry` retries the entire callback outside the lease for
serialization failures, deadlocks, selected resource/operator SQLSTATEs, and
connection loss before commit. A disconnect while `COMMIT` is in flight is
not retried by default because the transaction may already have landed;
idempotent callers can opt in with a custom classifier. The result includes
the exact attempt count. The callback may run more than once: it must not
perform observable side effects outside the database. Set `jitter := false`
(the default) for deterministic capped exponential backoff; replace
`retryable` to narrow or extend classification.

`pg_lean` (`Cmd/PgLean.lean`) is the command-line query client — a minimal
non-interactive psql that works against any supported connection (all auth
modes, TLS options, protocol 3.2). One-shot statements via the simple
protocol, or a prepared statement with parameters via `-e`:

```
bazel run //Cmd:pg_lean -- postgres://postgres@localhost/postgres "SELECT version()"
bazel run //Cmd:pg_lean -- -e -b postgres://postgres@localhost/postgres \
    'SELECT $1::int4 + $2::int4' 40 2        # extended protocol, binary results
```

## Feature surface

- **Startup/auth**: trust, cleartext password, md5, SCRAM-SHA-256, and
  SCRAM-SHA-256-PLUS with `tls-server-end-point` channel binding (pure-Lean
  crypto, RFC 7677-vector-tested, server signature verified — mutual auth).
  `channel_binding=prefer` is the default and chooses PLUS whenever a TLS
  server offers it; `require` fails closed without PLUS; `disable` forces
  ordinary SCRAM.
- **TLS 1.3** uses PostgreSQL `SSLRequest` by default (`sslnegotiation=postgres`).
  With [PostgreSQL 17 or later](https://www.postgresql.org/docs/17/protocol-flow.html#PROTOCOL-FLOW-SSL),
  `sslnegotiation=direct` skips that round trip and requires the server to
  select ALPN `postgresql`. Use `require`, `verify-ca`, or `verify-full` for
  direct TLS. Other modes fail before opening a socket.
  The client checks ALPN in `EncryptedExtensions`, before generating a
  client certificate message or signing `CertificateVerify`.
  The client offers
  AES-128-GCM/SHA-256, AES-256-GCM/SHA-384, and ChaCha20-Poly1305/SHA-256.
  The first ClientHello carries hybrid X25519MLKEM768, X25519, and P-256
  key shares. Servers can also select P-384 or P-521 via HelloRetryRequest.
  The client sends SNI only for valid DNS names, stripping one trailing dot
  and omitting IP literals, including legacy IPv4 spellings.
  It verifies Finished and CertificateVerify, processes session tickets and
  peer KeyUpdate messages, and proactively rotates write keys before the
  record limit. Only an authenticated `close_notify` marks a clean TLS EOF.
- **All six libpq `sslmode` values** are active. `verify-ca` validates the
  X.509 path and validity window. `verify-full` also requires a matching
  subject alternative name (SAN). A Common Name alone never suffices.
  With SSLRequest, `prefer` accepts plaintext only on PostgreSQL's `N`
  response. A startup error over TLS never triggers a plaintext retry.
  In `allow` mode, a standard English pg_hba transport-mismatch FATAL on
  plaintext allows a fresh TLS attempt.
- **Trust roots** come from `sslrootcert`, then `PGSSLROOTCERT`, then
  `~/.postgresql/root.crt`. Explicit PEM bundles are parsed strictly.
  For `sslmode=verify-full&sslrootcert=system`, a nonempty `SSL_CERT_FILE`
  selects the only file to load. Otherwise the client tries standard Linux
  and macOS PEM paths in order and reads the first existing bundle. The
  system bundle must yield at least one decodable trust anchor. The loader
  skips unsupported roots.

  **Set `sslmode=verify-full` explicitly.** With no `sslmode`,
  `sslrootcert=system` leaves pg-lean at its default `sslmode=disable`.
  Starting with [libpq 16](https://www.postgresql.org/docs/16/libpq-connect.html#LIBPQ-CONNECT-SSLROOTCERT),
  libpq promotes the default to `verify-full` for `system`.
- **Client certificates (mTLS)** require `sslmode=verify-full`. Each path is
  selected independently, in order of precedence.

  | File | URI | Environment | Default |
  |---|---|---|---|
  | Leaf-first PEM chain | `sslcert` | `PGSSLCERT` | `~/.postgresql/postgresql.crt` |
  | Unencrypted PEM private key | `sslkey` | `PGSSLKEY` | `~/.postgresql/postgresql.key` |

  Supported keys include Ed25519, ECDSA P-256/P-384/P-521, and RSA
  2048–8192 in PKCS#8, SEC1 or PKCS#1 as applicable. With no certificate
  and no explicit key, the connection uses server authentication alone.
  An incomplete or invalid identity fails the connection.
  On Unix, restrict access to `sslkey` in your deployment. pg-lean does
  not check the key's owner or file mode.
- **Simple query** incl. multi-statement and empty-query; **extended query**
  (Parse/Bind/Describe/Execute/Close/Flush/Sync), named statements, portals
  with suspension/resume, parameter + result formats (text and binary).
- **Concurrent, owner-tagged pipelining**: bounded batches are admitted and
  written in coordinator order, while one background reader attributes every
  reply to the submitting caller. Admission enforces that extended batches end
  in their own Sync and that a simple query is a batch of its own, so
  skip-until-Sync recovery cannot cross an owner boundary
  (`taggedStep_error_stays_in_batch`). Generic `run` rejects ambiguous
  multi-boundary, mixed extended/simple-query, and protocol-control batches.
  If a bad frame follows `ReadyForQuery`, the completed reply is delivered.
  The framing error fails the remaining calls or, if none are pending, the
  next submission. The connection is then unavailable for reuse.
- **Fixed-size connection pooling**: eager all-or-nothing startup, exclusive
  callback-scoped leases, exact FIFO/bounded waiting with acquisition timeouts,
  graceful idempotent close, transaction rollback on return, dead-session
  eviction, and demand-driven single-slot replacement without retrying user
  SQL.
- **COPY IN/OUT** streaming with exclusive connection ownership for the COPY
  lifetime; **LISTEN/NOTIFY** with an independent queue that receives messages
  even while no request is pending; **cancellation** via separate-connection
  CancelRequest (3.0 4-byte and 3.2 variable-length keys), with a fresh TLS
  handshake using the original negotiation, verification policy and resolved
  client credential paths when the original connection used TLS.
  Use `copyIn` for `FROM STDIN` and `copyOut` for `TO STDOUT`. An unexpected
  direction fails the operation. For unexpected simple-query input the
  reader sends `CopyFail` and allows one second to regain `ReadyForQuery`.
  If another request is already queued, the reader retires the session
  immediately because PostgreSQL can ignore that request during COPY IN.
- `Frontend.parse`, `Frontend.bind` and `Frontend.bindUnnamedUtf8` return
  `Except String ByteArray`. Parameter, type and format counts above 65,535
  are rejected before submission.
- **Codecs** (text + binary): bool, int2/4/8, unsigned oid, float4/8, text/varchar/bpchar,
  bytea, uuid, json/jsonb, date/time/timestamp/timestamptz on `Std.Time`
  (PG↔Unix epoch handled), `PgNumeric` (lossless base-10000), `PgInterval`
  (months/days/micros), 1-D arrays with NULLs (`renderArrayText` sends one as
  a text parameter). For `time`, use `PgTime` to distinguish `.endOfDay`
  (`24:00:00`) from `.time PlainTime.midnight`. The `PlainTime` decoder reports
  an error at `24:00:00` because its hours range from 0 to 23.
- **Errors**: full §53.8 field set with accessors (SQLSTATE, constraint,
  table, position, ...); statement errors are values, connection-fatal
  errors are typed separately.
- **Protocol 3.0 default, 3.2 opt-in** (`?protocol=3.2` or
  `requestedVersion := .v3_2`) with NegotiateProtocolVersion downgrade.
  Note: servers send the *full* version code (196608) in
  NegotiateProtocolVersion despite the docs saying "newest minor" — both
  encodings are accepted.
- **Connection URIs** support percent-decoding, `connect_timeout`,
  `channel_binding`, and the TLS settings above. `sslMode` defaults to
  `disable`. For a server with a publicly trusted certificate, a direct
  connection can use
  `postgres://alice@db.example.com/orders?sslmode=verify-full&sslnegotiation=direct&sslrootcert=system`.
  `Connection.alpnProtocol?` exposes the selection and
  `Connection.verifiedPeerChain?` exposes the chain verified by the engine
  under `verify-full`.
  The URI parser rejects unsupported libpq client options such as `service`,
  `hostaddr`, `target_session_attrs`, `load_balance_hosts` and `sslpassword`.
  Parse errors omit parameter values and malformed URI text. Before opening a
  socket, `connect` rejects client-only options in `ConnectConfig.parameters`.
  Server settings such as `application_name`, `options` and `search_path`
  still go into the startup message.

## Security compromises (by design, documented)

| Area | Status | Notes |
|---|---|---|
| SCRAM-SHA-256 | Full, pure Lean | SHA-256/HMAC/PBKDF2 implemented here; FIPS/RFC vectors in `bazel test` |
| SASLprep (RFC 4013) | Partial | ASCII exact (SASLprep is identity); non-ASCII passwords sent as raw UTF-8 (matches several production drivers; works against PG in practice) |
| md5 auth | Full | Supported on PG 17 and 18, deprecated in PG 18 |
| Cleartext auth | Full | Plaintext on the wire — see TLS row |
| TLS 1.3 encryption | `SSLRequest` or direct TLS | Direct TLS has no plaintext fallback. The client sends KeyUpdate when at most 1,024 records remain under the current key. The AES-GCM limit is `2^24` records per key. |
| Direct TLS ALPN | Requires `postgresql` | A missing selection triggers fatal alert 120 (`no_application_protocol`). An unoffered selection, including a non-UTF-8 protocol ID, triggers fatal alert 47 (`illegal_parameter`, [RFC 9846 §6.2](https://www.rfc-editor.org/rfc/rfc9846.html#section-6.2)). Both failures precede client authentication. |
| TLS server identity | Authenticated in verification modes | Every TLS mode requires CertificateVerify proof of possession. `verify-ca` checks the X.509 chain, validity, CA constraints, key usage, certificate purpose, name constraints, policies, and critical extensions. `verify-full` adds SAN-only matching against a DNS name or the exact address bytes of a canonical IPv4 or IPv6 literal. `require` encrypts without authenticating a CA-trusted server identity. |
| System trust | `verify-full` only | `verify-ca` rejects `system` because public CAs issue certificates for unrelated hosts. Non-verifying modes ignore all root settings. An unreadable or unusable `SSL_CERT_FILE` fails closed. |
| mTLS | `verify-full` only | The TLS engine verifies the server chain and SAN before disclosing a client certificate, signing CertificateVerify or sending client Finished. Weaker modes reject explicit client credentials and skip default files. |
| Private key permissions | Deployment responsibility | pg-lean does not enforce [libpq's Unix permission checks](https://www.postgresql.org/docs/17/libpq-ssl.html#LIBPQ-SSL-CLIENTCERT) on `sslkey`. Set mode `0600` on user-owned keys and restrict access with OS permissions. |
| SCRAM-SHA-256-PLUS | Supported | `tls-server-end-point` binds SCRAM to this connection's exact leaf certificate. This detects a TLS-terminating credential-relay MITM even under `sslmode=require` without CA trust. `channel_binding=prefer` (default), `require`, and `disable` match libpq policy |
| GSSAPI / SSPI / Kerberos | Unsupported | Enterprise SSO out of scope |
| CSPRNG | OS randomness | TLS uses `HaclStar.Random` for the ClientHello random, legacy session ID, ephemeral scalars, ML-KEM seed, RSA-PSS salt and RSA blinding. SCRAM uses `IO.getRandomBytes` for per-connection nonces. |
| Timing side channels | Mixed | Lean protocol and control code makes no timing guarantees. |

## Architecture

Sans-IO core + thin async shell (the grpc-lean/PostgresNIO pattern):

- `Pg/Protocol/Message.lean` — byte layer: BE primitives, tagged framing,
  incremental `DecodeState`, startup-phase messages.
- `Pg/Protocol/Backend.lean` / `Frontend.lean` — the full typed message
  catalog (decoders / encoders).
- `Pg/Protocol/Machine.lean` — **pure** connection state machine: phases
  startup/running/closed ("ready" is just an empty pipeline), a pipeline of
  op descriptors with per-op reply progress, `step`/`feed` (server-driven)
  and `submit` (user-driven) with a three-way error taxonomy: fatal =
  `Except.error` (no state to continue with — poisoned by construction),
  recoverable server errors = events + internal drain/abort transitions,
  user mistakes = rejections that leave state untouched. Zero `partial`.
- `Pg/Crypto/*`, `Pg/Sasl/Scram.lean` — pure crypto + the SCRAM sub-machine.
- `Pg/Tls/TrustStore.lean` and `Pg/Tls/ClientCredentials.lean` separate pure
  source selection from environment lookups, PEM loading and identity checks.
  The X.509 primitives, TLS codecs, record layer, key schedule and client
  state machine come from `tls13-lean`.
- `Pg/Types/*` — OIDs, `PgDecode`/`PgEncode`, `PgNumeric`, `PgInterval`. Every
  codec is explicit recursion, not a `for` loop over mutable state: a `forIn`
  body is opaque to the kernel, so the roundtrip laws would not be statable.
- `Pg/Connection.lean` — cooperative shell over `Std.Async.TCP`: one reader,
  one writer, and a short-held coordinator that assigns owner tags, advances
  the pure machine, seals TLS records, and inserts socket-ready bytes in the
  same order. User callbacks, COPY producers/sinks, notification waits, and
  all socket waits run outside the coordinator. COPY is exclusive; ordinary
  bounded batches pipeline concurrently. Only CLI/test `main` functions call
  `Async.block`.
- `Cmd/PgLean.lean` and `Integration/LiveTest.lean` — query CLI and live
  conformance checklist.

## Proved properties (kernel-checked, no `sorry`, core + Std only)

Machine-checked theorems live next to the code they describe; each module's
section docstring states its scope.

- **Framing** (`Pg/Protocol/Message.lean`) — byte conservation, partition
  invariance (a byte stream decodes the same however it is chunked), totalized
  buffered parsing.
- **Machine invariants** (`Pg/Protocol/Machine.lean`) — `State.WellFormed`
  preserved by `submit`/`submitAll`/`step`/`feed`; `feed` factored through the
  framing decoder with exact byte accounting.
- **Correlation / FIFO attribution** — the shell's event-driven completion FIFO
  (`shellStep`) is proved to equal the machine's pending-op queue
  (`Pipeline.pending`) after every accepted message (`step_fifo`,
  `runSteps_fifo`, `feed_fifo`) and submission (`submit_fifo`). Headline:
  `terminal_pops_head` — every user-visible success pops exactly the head
  operation, in submission order, COPY included — with
  `nonterminal_preserves_fifo` and `error_drops_to_sync` as complements. The
  owner-tagged refinement proves erasing owner metadata commutes with recovery,
  each event, whole feeds, and append; `tagged_terminal_pops_head` proves a
  terminal event removes exactly the tagged head used by the live
  coordinator's completion criterion. For the batch shapes admission allows,
  error recovery is owner-local: `taggedStep_error_stays_in_batch` proves a
  server error on a validated extended batch drops ops only up to that batch's
  own trailing Sync (never a later owner's), and
  `taggedStep_error_keeps_simpleQuery` that a lone simple query drops nothing
  at all.
- **Prepared statement lifetime** (`Pg/StatementCache.lean`) — `plan_users`
  and `settle_users` track outstanding users of each name. `plan_close_idle`
  requires zero users even for a deferred Close. `settle_shared_no_close`
  proves that settling one of several users cannot let the next plan close
  their shared statement.
- **Startup ordering** — `AuthStep`/`AuthReach` are PostgreSQL's documented
  authentication sequences; `step_startup_order` and `runSteps_startup_order`
  prove the machine refines them, `authStep_stage_le` that the exchange never
  runs backwards, `authStep_scram` that SCRAM's server-signature check can
  never be skipped, and `startup_ready` that a completed startup enters
  `running` with an empty pipeline.
- **Progress and completion** — `step_progress` covers expected replies.
  `step_errorResponse_progress` proves that a recoverable error during an
  operation emits exactly one error event and no bytes.
  `step_terminal_errorResponse` proves that FATAL and PANIC end the session
  with the original server fields.
  `expectedReply_nonempty` proves every coherent operation has an expected
  reply. The documented reply sequence pops the operation for
  Parse/Bind/Close/Describe/Sync, Execute with any number of streamed rows,
  Execute over COPY IN and COPY OUT, and the simple-query cycle.
- **SCRAM** (`Pg/Sasl/Scram.lean`) — construction laws,
  `parseServerFirst_render` (render→parse roundtrip), and `verifyServerFinal`'s
  byte-exact mutual-authentication spec.
- **TLS policy** uses one `sslmode` table for connection attempts, peer
  verification and credential selection. `policy_no_insecure_fallback`
  excludes retries for modes that require encryption. The whole-client
  audit pins these additional statements in `assurance_types.bzl`.
  - `Pg.sslNegotiation_direct_requires_encryption` and
    `Pg.sslNegotiation_direct_no_fallback` prove that valid direct
    configurations require encryption and forbid fallback.
    `Pg.initialAttemptWith_direct` proves that any successful direct
    transport selection yields `ConnectPolicy.directTls`.
  - `Pg.Tls.TrustStore.select_system_requires_verifyFull` and
    `Pg.Tls.ClientCredentials.select_requires_verifyFull` restrict system
    roots and client identities to `verify-full`.
  - `Pg.Tls.ClientCredentials.select_none_without_explicit_non_verifyFull`
    rules out implicit client identities in every weaker mode.
- **Connection strings** (`Pg/Config.lean`) — `percentDecode_percentEncode`
  (percent-encoding roundtrips every byte, so non-ASCII passwords such as the
  live suite's `pg-lean-läuft` survive), `parseUri_renderUri` (parsing a
  rendered URI recovers user, password, host, port, and database),
  `applyQueryParam_unknown` and `applyQueryPairs_render` (unknown query
  parameters can neither fail the parse nor disturb a recognized setting, and
  land in `parameters` in order). The pinned
  `Pg.ConnectConfig.applyQueryPairs_render` includes preservation of
  `sslNegotiation`, `sslCert` and `sslKey`. The two halves join in
  `parseUri_renderUri_query`: **rendering a config together with its startup
  parameters produces a URI that parses back to both** — the authority, path
  *and* every query field, in order. The supporting
  `splitAllChar_renderQuery` lemma proves that a rendered query string splits
  back into exactly its fields.
- **Codecs** (`Pg/Types/Codec.lean`) — text and binary integer roundtrips and
  `PgInterval.fromBinary_toBinary`; `PgNumeric.fromBinary_toBinary` — **binary
  `numeric` is lossless**: sign, weight, display scale and every base-10000
  digit are recovered exactly for unsigned 16-bit digit counts (0–65,535),
  signed 16-bit weights, scales from 0 to 32,767 and digits below 10,000, with
  `fromBinary_toBinary_special` for NaN/±Infinity; and the temporal text
  codecs — `parseDate_renderDate` (a rendered AD date parses back to the same
  `PlainDate`), `parseTimeNanos_renderTimeNanos` (a rendered time-of-day parses
  back to the same nanosecond count, at PostgreSQL's microsecond resolution),
  and `timestampFields_renderTimestamp` (a rendered timestamp splits back into
  that date and those nanoseconds). Underneath them, in
  `Pg/Types/Digits.lean`, `parseNatField_padDigits`: a zero-padded decimal
  field reads back as the number it was rendered from, at any width. That
  module is the kernel-visible decimal substrate every text codec is proved
  through — core's `Nat.repr`/`String.toNat?`/`String.splitOn` are all opaque
  to the kernel, so pg-lean renders and parses decimals with its own
  `natDigits`/`padDigits`/`natOfDigits` and splits with `List.splitOn`.

  On the text side, `PgNumeric.fromString_toString` — **a rendered `numeric`
  parses back to the same value**: every base-10000 digit, the sign, the
  weight and the display scale, with no precision lost in the regrouping. It
  holds for every `PgNumeric.Canonical` value, which is what PostgreSQL sends:
  digits in base-10000 range, no leading or trailing zero group, zero spelled
  canonically, and a display scale wide enough to reach the last digit. (Those
  hypotheses are the law, not fine print — without the last one the rendering
  genuinely truncates, and the theorem would be false.) The lemma the whole
  argument turns on is `PgNumeric.group4_flatMap`: regrouping a rendered digit
  string four characters at a time returns exactly the groups it came from.

  For `interval`, the text side matches the binary one:
  `PgInterval.fromString_toString` — **a rendered interval parses back to the
  same triple**, unconditionally. Months, days and microseconds are
  independent (a month is not a fixed number of days), the sign and the
  sub-second fraction survive, and no side condition is needed.

  For 1-D arrays, `decode_encode_array`: an array of element texts sent as a
  text parameter is read back by `decodeValue` as the same array, NULLs
  included — and an element whose text is literally `NULL` stays a value,
  because `renderArrayText` quotes every non-NULL element (escaping `"` and
  `\`). The parser-level half is `parseArrayText_renderArrayText`; lifting it
  to the public API needs "`Array.mapM` with a function that never fails
  succeeds", which core does not have for a `match`-shaped function
  (`mapM_ok_of_pure`, via `funext` into `Array.mapM_pure`).

  Float text encoding uses up to 17 significant digits for binary64 values.
  Tests check exact bits across the finite range and compare values returned
  by PostgreSQL. The proofs do not cover floating-point rounding.
  The temporal laws stop where `Std.Time` begins. `PlainTime.ofNanoseconds` and
  the `Timestamp` epoch conversions are not reasoned about (`Std.Time` ships no
  lemmas and does not expose its definitions), so the laws cover the text
  codecs pg-lean actually owns.

### Mechanically enforced

Four `lean_assurance_test` targets audit the compiled environment at build
time, so a regression is a red build rather than a stale claim:

| target | scope |
| --- | --- |
| `//Pg/Protocol:protocol_assurance` | framing, `State.WellFormed`, FIFO attribution, byte accounting, progress/recovery, startup order, the ten `completes_*` |
| `//Pg/Types:types_assurance` | codec roundtrips (integers, `numeric`, `interval`, temporal text) |
| `//Pg/Sasl:sasl_assurance` | SCRAM construction and mutual authentication |
| `//:pg_lean_assurance` | Whole client, including transport negotiation, trust and client credential selection, and connection-string roundtrips |

Each target checks that its named theorems match their pinned statements
definitionally and close over an allowed axiom set. The whole-client target
scans **every** first-party `Pg` module for `sorry`, stray axioms, `unsafe`,
and `@[extern]`. Exact mode requires every module the audited environment
imports to be covered by `module_prefixes`, `unaudited_module_prefixes`, or
the toolchain allowlist. The root target declares `HaclStar`/`TLS13`/`Tls` as
unaudited here because the tls13-lean dependency's own assurance targets audit
them; the three per-library targets import nothing outside `Pg` and the
toolchain, so importing an unlisted module anywhere fails the build.
The whole-client inventory contains no `sorry` or `unsafe` constants. It
pins four `partial` definitions (the loops `recvTransport`, `readerLoop`,
`writerLoop`, and `pumpCopyOut` in `Pg/Connection.lean`) and two first-party
`@[extern]` declarations.

- `Pg.Protocol.getAsciiCString?` scans up to 8192 bytes for a NUL-terminated
  ASCII string. On a miss, the decoder uses the full UTF-8 path. The Lean
  definition specifies the expected behavior, and the message tests exercise
  the compiled implementation.
- `tcpAbortAction` is the sole opaque first-party declaration. It captures
  the descriptor of an idle, bound Lean TCP socket using libuv's `uv_fileno`.
  Its C binding depends on the handle pointer being the first field of
  Lean 4.35's `lean_uv_tcp_socket_object`. Recheck that layout on toolchain
  upgrades. The action retains the socket while shutting down both directions.
  Lean's runtime owns the descriptor and all outstanding I/O buffers.

The protocol and types audits pin the CString declaration. The whole-client
audit pins both symbols, their native targets, and the native TLS targets.
The SASL audit has no native dependencies. `tls13-lean` audits its own native
bindings.

The allowed axiom set is **exactly the standard three** — `propext`,
`Classical.choice`, `Quot.sound` — and the scan reports `declared axioms in
scope: none`. There is no `sorry`, no `native_decide`, and no SAT/LRAT
certificate anywhere in the trusted surface.

The big-endian byte (de)composition proofs operate at the `Nat` level:
`Nat.shiftLeft_add_eq_or_of_lt` turns a disjoint `|||` into `+` (`or_add_lt`),
and `omega` decides the extraction identities over `/` and `%` by literal
powers of two. See `pack_nat16`/`pack_nat32`/`unpack_pack16`/`unpack_pack32` in
[`Pg/Protocol/Message.lean`](Pg/Protocol/Message.lean) and
`pack_nat64`/`unpack_pack64` in [`Pg/Types/Codec.lean`](Pg/Types/Codec.lean).
Neither module imports `Std.Tactic.BVDecide`; any axiom outside the three-item
allowlist fails every assurance target and requires explicit policy approval.

## Testing (the yardstick)

`bazel test --lockfile_mode=error //...` runs 23 hermetic test suites and four
assurance targets. The suites cover
crypto vectors (FIPS 180-4, RFC 4231, PBKDF2, RFC 1321, RFC 4648), the RFC
7677 SCRAM exchange byte-for-byte, hand-frozen wire goldens for the whole
message catalog + fragmentation torture + corrupt-payload rejection, machine
unit tests (submit gating, taxonomy, abort recovery), scripted full-protocol
flows each re-run under 1/3/7-byte chunking, codec KATs, and an in-process
fake server over real loopback TCP. TLS tests cover deterministic handshakes
across all three cipher suites, HelloRetryRequest, SNI filtering, SAN-only
verification, record limits and tampering, hostile transport fragmentation,
Finished and CertificateVerify failures, strict Certificate-list capture,
application traffic, tickets, proactive and peer-initiated KeyUpdate, and
`close_notify`. Tests load mixed system bundles and Ed25519, P-256 and
RSA-2048 client identities. A loopback TLS server verifies authenticated
cancellation and checks that missing ALPN (alert 120) and unoffered ALPN
(alert 47) abort direct TLS before any client identity is sent. Tests check
alert 42 and the exact chain or SAN diagnostic with both coalesced and split
handshake records. Direct TLS also rejects plaintext PostgreSQL errors,
malformed records and early EOF.

Live, on demand —
`scripts/pg-live.sh [17|18] [trust|scram|password|md5] [plain|tls|tls-verify|tls-cb]`
runs against disposable Docker containers.
`plain` and `tls` execute the 26-item conformance checklist, including
four-backend pool overlap, forced-backend replacement, and prepared statement
cache reuse, recovery after `DEALLOCATE ALL` or a column type change, and
stale-statement handling inside a transaction. `tls-verify` generates
throwaway roots and server and client certificates. It covers untrusted,
expired, self-signed, name-mismatched and CN-only server certificates,
direct TLS, and system trust via `SSL_CERT_FILE`. PostgreSQL `cert` auth
checks P-256 and RSA-2048 identities, missing and untrusted clients, and
configuration, environment and home-directory discovery. The probes check
ALPN and `pg_stat_ssl`. Run both versions with
`scripts/pg-live.sh 17 scram tls-verify` and
`scripts/pg-live.sh 18 scram tls-verify`. `tls-cb` (with
`scram`) proves that `require` and TLS `prefer` negotiate
SCRAM-SHA-256-PLUS, plaintext `require` fails closed, and plaintext `prefer`
uses ordinary SCRAM-SHA-256.

Pool throughput, on demand — `scripts/pg-pool-bench.sh [17|18]` starts a
disposable server and runs an optimized benchmark. It compares 64 callers on
one shared pipelined connection with pool sizes 1/2/4/8/16/32/64 for `SELECT 1`
and `pg_sleep(1ms)`: one-second warmup, three eight-second trials. Every trial
reports successes, errors, request IOPS, mean/p50/p95 latency, and observed
backend PIDs; on Linux it also reports process-wide client CPU per request and
the equivalent number of CPU cores. The `MAX_8S_MEDIAN` line identifies the
maximum eight-second median. The ceiling run sets acquisition timeout to zero so a
saturated checkout does not allocate a deadline timer; set
`PG_POOL_BENCH_ACQUIRE_TIMEOUT_MS` to measure a production timeout policy
instead. Set `PG_POOL_BENCH_DIRECT_SIZE=64` (or the selected worker count) to
add a one-worker-per-connection diagnostic that isolates pool checkout/return
cost from connection and protocol cost without changing the default matrix.
Set `LEAN_NUM_THREADS` to pin the Lean runtime scheduler width when comparing
runs; leave it unset to retain Lean's hardware-derived default. The benchmark
config line reports the configured value or `hardware-default`. Set `PG_URL`
to use an existing server, or override the documented `PG_POOL_BENCH_*`
environment variables in the wrapper for a shorter probe. The wrapper never
prints the supplied URL, which may contain database credentials.

## Toolchain notes

Bazel uses the Lean 4.35.0 Nix toolchain from the pinned `rules_lean` archive
at `@rules_lean//nix:toolchain.nix`. The checked-in `lean-toolchain` selects
the same release for Lake and editors. Restart the language server after
initializing the checkout.

## Unsupported surface

- CRL/OCSP certificate revocation checking for X.509 verification modes.
- Encrypted client private keys, hardware key providers, `sslpassword` and
  `sslcertmode`. pg-lean does not enforce libpq's Unix `0600` check for
  user-owned `sslkey` files. Lean 4.35's `IO.FS.Metadata` exposes neither
  Unix mode nor owner ID, so deployments must secure keys with OS permissions.
- System trust uses PEM bundles only. Native keychains and
  hashed CA directories (`SSL_CERT_DIR`) are unsupported.
- Full SASLprep (NFKC tables) for non-ASCII passwords.
- `date`/`timestamp` ±infinity (Std.Time has no representation; decoding
  returns an error), BC dates, multi-dimensional arrays, exotic types via an
  extensible registry.
- Unix-domain sockets, multi-host URIs, GSSAPI.
