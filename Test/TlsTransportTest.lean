module

import all Pg.Connection
import Tls.Server
import Test.Support.Backend
import Test.Support.Hex

/-! Exercise the PostgreSQL transport adapter with real TLS records. -/

open Std.Async Tls Pg.TestSupport Pg.TestSupport.Be

private def expect (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private def connected (read write : Record.TrafficKeys) : Client.State :=
  { phase := .connected, x25519Private := .empty, legacySessionId := .empty
    suite := write.suite, readKeys? := some read, writeKeys? := some write }

private def expectTerminated (state : Client.State) (context : String) : IO Unit :=
  expect (state.fatalClosed && state.writeKeys?.isNone && state.readKeys?.isNone &&
    !(Client.receiveEOF state).isOk) s!"{context} retained keys or accepted EOF"

/-- Start one record below the soft limit. Only the final byte needs new keys. -/
private def testRekey (suite : CipherSuite) : IO Unit := do
  let keys ← IO.ofExcept (Record.deriveTrafficKeys ⟨Array.replicate suite.hash.length 0x31⟩ suite)
  let write := { keys with seq := (Record.maxRecordsPerKey suite - 1025).toUInt64 }
  let state := connected keys write
  let ref ← IO.mkRef state
  let full : ByteArray := ⟨Array.replicate Record.maxPlaintextLength 0x61⟩
  let tail := hex "62"
  let wire ← Pg.sealTransportBytes (some ref) (full ++ tail)
  let expected ← IO.ofExcept (Client.run state [.send full, .requestKeyUpdate false, .send tail])
  let next ← ref.get
  expect (wire == expected.wireBytes && next.writeKeys? == expected.state.writeKeys? &&
    next.sendingKeyUpdates == 1 && !next.peerKeyUpdatePending)
    "KeyUpdate must separate the two application records, with no peer update requested"

private def testRead (read write : Record.TrafficKeys) : IO Unit := do
  let state := connected read write
  let peer := connected write read
  let ref ← IO.mkRef state
  let payload := "last application bytes".toUTF8
  for bytes in [ByteArray.empty, payload] do
    ref.set state
    let sent ← IO.ofExcept (Client.run peer [.send bytes, .close])
    let .ok plaintext reply true ← Pg.openTransportBytes (some ref) sent.wireBytes
      | throw (IO.userError "missed close_notify")
    expect (plaintext == (if bytes.isEmpty then none else some bytes) && reply.isEmpty &&
      (Client.receiveEOF (← ref.get)).isOk) "lost data before close_notify"
  expect (!(Client.receiveEOF state).isOk) "bare TCP EOF accepted"

  -- A complete KeyUpdate must commit before the following invalid header.
  ref.set state
  let request ← IO.ofExcept (Client.requestKeyUpdate peer true)
  let badHeader := hex "ff 03 03 00 00"
  let .error _ (.flush committed alert) ←
      Pg.openTransportBytes (some ref) (request.wireBytes ++ badHeader)
    | throw (IO.userError "accepted a malformed record after KeyUpdate")
  let update ← IO.ofExcept (Client.feed state request.wireBytes)
  let expected ← IO.ofExcept (Client.sealFatalAlert update.state 10)
  expect (!committed.isEmpty && committed == update.wireBytes && alert == expected.wireBytes)
    "expected reciprocal KeyUpdate before the fatal unexpected_message alert"
  expectTerminated (← ref.get) "local failure"

  -- The same pending reply must be suppressed for a peer alert.
  ref.set state
  let fatal ← IO.ofExcept (Client.sealFatalAlert request.state 42)
  let input := request.wireBytes ++ fatal.wireBytes
  let .error failure := Client.feedWithFailure state input
    | throw (IO.userError "expected KeyUpdate followed by fatal alert")
  expect (failure.wireBytes == committed) "fixture has no pending KeyUpdate"
  let .error (.peerAlert 2 42) .abort ← Pg.openTransportBytes (some ref) input
    | throw (IO.userError "peer alert did not suppress pending KeyUpdate")
  expectTerminated (← ref.get) "peer alert"

  ref.set { state with phase := .waitingServerFinished }
  let close ← IO.ofExcept (Client.closeNotify peer)
  let .error .peerClosedDuringHandshake .abort ← Pg.openTransportBytes (some ref) close.wireBytes
    | throw (IO.userError "answered close_notify during handshake")
  expectTerminated (← ref.get) "handshake close"

  ref.set (← IO.ofExcept (Client.closeNotify state)).state
  let .error _ (.flush committed alert) ← Pg.openTransportBytes (some ref) badHeader
    | throw (IO.userError "expected terminal read error")
  expect (committed.isEmpty && alert.isEmpty && (← ref.get).fatalClosed)
    "sent an alert after local close"

private def readExact (socket : TCP.Socket.Client) (size : Nat) : IO ByteArray := do
  let mut bytes := ByteArray.empty
  while bytes.size < size do
    let some chunk ← (Pg.timedIO 5000 (socket.recv? (size - bytes.size).toUInt64)).block
      | throw (IO.userError "timed out waiting for client record")
    let some chunk := chunk | throw (IO.userError "unexpected client EOF")
    bytes := bytes ++ chunk
  return bytes

private def readRecord (socket : TCP.Socket.Client) : IO ByteArray := do
  let header ← readExact socket Record.headerLength
  return header ++ (← readExact socket (Record.getUInt16 header 3).toNat)

private def expectSilentEof (socket : TCP.Socket.Client) : IO Unit := do
  let some reply ← (Pg.timedIO 5000 (socket.recv? 1)).block
    | throw (IO.userError "timed out waiting for client FIN")
  expect reply.isNone "expected TCP EOF, received additional TLS output"

private def testServer (cert : ByteArray) : Server.State :=
  -- Public test identity from tls13-lean's Test/Fixtures/Tls.
  Server.start {
    serverRandom := ⟨Array.replicate 32 0x44⟩, x25519Private := ⟨Array.replicate 32 0x55⟩
    mlkemEntropy := some ⟨Array.replicate 32 0x66⟩
    certificateChain := #[cert], cipherSuites := [.aes256GcmSha384]
    signingKey := .ed25519 (hex "471761974da12938977eca1b40cc0ea3d6e9c52897648a1661681e88fd31f4be") }

private def fatalFlight (flight : Server.Output) : IO ByteArray := do
  -- The server has installed application write keys. Use them before waiting
  -- for client Finished so the client has both Finished and a KeyUpdate pending.
  let tail ← IO.ofExcept (Server.run { flight.state with phase := .connected }
    [.requestKeyUpdate true, .fatalAlert 42])
  return flight.wireBytes ++ tail.wireBytes

/-- Inspect the same transition used by startTls before it drops the failed ref. -/
private def testHandshakeFatal (cert : ByteArray) : IO Unit := do
  let client ← IO.ofExcept (Client.start {
    clientRandom := ⟨Array.replicate 32 0x11⟩, x25519Private := ⟨Array.replicate 32 0x22⟩ })
  let flight ← IO.ofExcept (Server.feed (testServer cert) client.wireBytes)
  let input ← fatalFlight flight
  let .error failure := Client.feedWithFailure client.state input
    | throw (IO.userError "expected a fatal server flight")
  expect (!failure.wireBytes.isEmpty && failure.state.sendingKeyUpdates == 1)
    "flight did not commit client Finished and KeyUpdate"
  let ref ← IO.mkRef client.state
  let .error (.peerAlert 2 42) .abort ← Pg.openTransportBytes (some ref) input
    | throw (IO.userError "handshake alert did not suppress pending output")
  expectTerminated (← ref.get) "handshake alert"

/-- Admit a real query with the writer held back until the test starts it. -/
private def queuedQuery (socket : TCP.Socket.Client) (ref : IO.Ref Client.State) :
    IO (Pg.Connection × IO.Promise Pg.CallResult) := do
  let (initial, _) := Pg.Protocol.Machine.start { user := "u" }
  let .ok (machine, _, _) := Pg.Protocol.Machine.feed initial (authOk ++ readyForQuery 'I')
    | throw (IO.userError "expected a ready connection")
  let conn : Pg.Connection := {
    socket, tls := some ref, tlsLock := ← Std.Mutex.new (), state := ← Std.Mutex.new { machine }
    outbound := ← Std.CloseableChannel.new, notifications := ← Std.CloseableChannel.new
    background := ← IO.mkRef {}, drained := ← IO.Promise.new, closeDone := ← IO.Promise.new
    host := "127.0.0.1", port := 0, connectTimeoutMs := 5000
    onNotice := fun _ => pure (), cancelKey := none, statements := ← IO.mkRef { capacity := 0 } }
  let .ok (.ordinary _ completion ..) ← conn.submitBatch #[.simpleQuery "SELECT 1"]
    | throw (IO.userError "failed to queue the query")
  expect ((← ref.get).writeKeys?.any (·.seq == 1)) "query was not sealed"
  return (conn, completion)

private def testWriterFailure (read write : Record.TrafficKeys) : IO Unit := do
  -- An unconnected socket makes the first send fail without a racing reader.
  let ref ← IO.mkRef (connected read write)
  let (conn, completion) ← queuedQuery (← TCP.Socket.Client.mk) ref
  let some () ← (Pg.timedIO 5000 (Pg.writerLoop conn)).block
    | throw (IO.userError "writer failed to stop on send error")
  let some (.error (.transport _)) ←
      (Pg.timedIO 5000 (Pg.Connection.awaitCallCompletion completion)).block
    | throw (IO.userError "writer failure did not fail the pending call")
  expectTerminated (← ref.get) "writer failure"

/-- Keep TCP writable so a premature shutdown cannot mask a writer that drains. -/
private def testPeerFatal (read write : Record.TrafficKeys) : IO Unit := do
  let listener ← TCP.Socket.Server.mk
  listener.bind (.v4 { addr := Std.Net.IPv4Addr.ofParts 127 0 0 1, port := 0 })
  listener.listen 1
  let socket ← TCP.Socket.Client.mk
  (socket.connect (← listener.getSockName)).block
  let peer ← listener.accept.block
  let ref ← IO.mkRef (connected read write)
  let (conn, completion) ← queuedQuery socket ref
  let fatal ← IO.ofExcept (Client.run (connected write read) [.requestKeyUpdate true, .fatalAlert 42])
  let .abort error calls ← Pg.processWireChunk conn fatal.wireBytes
    | throw (IO.userError "peer fatal alert did not abort the writer")
  Pg.finishFailure conn error calls
  let some (.error (.transport message)) ←
      (Pg.timedIO 5000 (Pg.Connection.awaitCallCompletion completion)).block
    | throw (IO.userError "queued query did not fail with a transport error")
  expect (message == toString (Pg.tlsFailure "read failed" (.peerAlert 2 42))) message
  expectTerminated (← ref.get) "peer alert with queued query"
  let some () ← (Pg.timedIO 5000 (Pg.writerLoop conn)).block
    | throw (IO.userError "writer failed to stop")
  socket.shutdown.block
  expectSilentEof peer
  peer.shutdown.block

private inductive Scenario where
  | malformed
  | untrusted
  | peerFatalHandshake
  | peerFatal
  | startupClose
  | finalResult
  | truncated
  | serverFatal
  deriving BEq, Repr

private def serverFlight (socket : TCP.Socket.Client) (cert : ByteArray) : IO Server.Output := do
  let request := Pg.Protocol.encodeSSLRequest
  expect ((← readExact socket request.size) == request) "expected PostgreSQL SSLRequest"
  (socket.send "S".toUTF8).block
  let wire ← readRecord socket
  let msg ← IO.ofExcept (Handshake.decode (wire.extract Record.headerLength wire.size))
  let hello ← IO.ofExcept (Handshake.parseClientHello msg)
  expect (hello.serverName.isNone && hello.legacySessionId.size == 32 &&
    hello.cipherSuites == CipherSuite.all.toArray.map CipherSuite.code &&
    hello.supportedGroups == #[.x25519mlkem768, .x25519, .secp256r1, .secp384r1, .secp521r1] &&
    hello.keyShares.map (·.group) == #[.x25519mlkem768, .x25519, .secp256r1])
    "unexpected ClientHello on the IPv4 connection"
  IO.ofExcept (Server.feed (testServer cert) wire)

/-- A PostgreSQL peer that reads exactly one TLS record at a time, so it can
verify the client's Finished before interpreting the next encrypted record. -/
private def serve (listener : TCP.Socket.Server) (cert : ByteArray) (scenario : Scenario) :
    IO Unit := do
  let socket ← listener.accept.block
  try
    let flight ← serverFlight socket cert
    if scenario == .peerFatalHandshake then
      (socket.send (← fatalFlight flight)).block
      return ← expectSilentEof socket
    let suffix := if scenario == .malformed then hex "ff 03 03 00 00" else ByteArray.empty
    (socket.send (flight.wireBytes ++ suffix)).block
    let mut state := flight.state
    while !state.connected do
      state := (← IO.ofExcept (Server.feed state (← readRecord socket))).state
    let next := Server.feed state (← readRecord socket)
    if scenario == .malformed || scenario == .untrusted then
      -- TCP can deliver the malformed header in a later read, after the
      -- client's StartupMessage. The fatal alert must still follow Finished.
      let next ← match scenario, next with
        | .malformed, .ok startup => pure (Server.feed startup.state (← readRecord socket))
        | _, _ => pure next
      let .error (.peerAlert 2 description) := next
        | throw (IO.userError "expected encrypted fatal alert after client Finished")
      expect (description == if scenario == .untrusted then 42 else 10) "wrong fatal alert"
      return
    let startup ← IO.ofExcept next
    expect (Pg.Protocol.getUInt32? startup.plaintext 4 == some Pg.Protocol.protocolVersion)
      "missing StartupMessage"
    let ready ← IO.ofExcept (Server.sealApplication startup.state (authOk ++ readyForQuery 'I'))
    let result ← if scenario == .startupClose then pure ready else do
      (socket.send ready.wireBytes).block
      let query ← IO.ofExcept (Server.feed ready.state (← readRecord socket))
      expect (query.plaintext[0]? == some 81) "missing Query"
      if scenario == .truncated then return -- TCP FIN with a pending call, no TLS alert
      if scenario == .peerFatal then
        let fatal ← IO.ofExcept (Server.run query.state [.requestKeyUpdate true, .fatalAlert 42])
        (socket.send fatal.wireBytes).block
        return ← expectSilentEof socket
      let response := commandComplete "SELECT 0" ++ readyForQuery 'I'
      -- The machine is idle after ReadyForQuery. An unsolicited ErrorResponse
      -- in this same record fails the feed before the query promise is routed.
      let final := if scenario == .serverFatal then errorResponse "FATAL" "57P01" "shutdown"
        else noticeResponse "NOTICE" "00000" "closing" ++ notification 7 "jobs" "done"
      IO.ofExcept (Server.sealApplication query.state (response ++ final))
    let close ← IO.ofExcept (Server.closeNotify result.state)
    (socket.send (result.wireBytes ++ close.wireBytes)).block
    -- Withhold TCP FIN until the peer acknowledges our close_notify.
    let ack ← IO.ofExcept (Server.feed close.state (← readRecord socket))
    expect (ack.state.closed && !ack.state.fatalClosed) "missing reciprocal close_notify"
    expectSilentEof socket
  finally
    socket.shutdown.block
    if scenario == .truncated then expectSilentEof socket

private def testSocket (cert : ByteArray) (scenario : Scenario) : IO Unit := do
  let listener ← TCP.Socket.Server.mk
  listener.bind (.v4 { addr := Std.Net.IPv4Addr.ofParts 127 0 0 1, port := 0 })
  listener.listen 1
  let .v4 addr ← listener.getSockName | throw (IO.userError "expected IPv4")
  let server ← IO.asTask (serve listener cert scenario)
  let cfg : Pg.ConnectConfig := {
    host := "127.0.0.1", port := addr.port, user := "u", connectTimeoutMs := 5000
    sslMode := if scenario == .untrusted then .verifyFull else .require
    sslRootCert := some "Test/Fixtures/TlsCertificateVerify/rsa.pem" }
  let target ← IO.mkRef (none : Option Pg.Connection)
  let noticeDone : IO.Promise Bool ← IO.Promise.new
  let onNotice : Pg.Protocol.ErrorFields → IO Unit := fun fields => do
    let some conn ← target.swap none | throw (IO.userError "unexpected notice")
    let done ← conn.closeDone.isResolved
    let closed ← (Pg.timedIO 1000 conn.close).block
    noticeDone.resolve (done && closed.isSome && fields.message? == some "closing")
    -- A throwing callback must still allow the writer to finish the alert.
    throw (IO.userError "test notice exception")
  try
    -- Check startup errors directly, before any query can fail on a closed connection.
    match ← (Pg.connect cfg onNotice).block.toBaseIO with
    | .error e =>
      let message := toString e
      match scenario with
      | .startupClose => expect (message == toString Pg.Error.disconnected) message
      | .untrusted =>
        let leaf ← IO.ofExcept (TLS13.X509.Certificate.decode cert)
        let serial := leaf.tbsCertificate.serialNumber
        expect (message == s!"TLS certificate verification failed (unknown issuer): \
          certificate {serial} has no issuer in the presented chain or trust store") message
      | .peerFatalHandshake =>
        expect (message == toString (Pg.tlsFailure "handshake failed" (.peerAlert 2 42))) message
      | .malformed => expect (message.contains "unsupported TLS content type") message
      | _ => throw e
    | .ok conn =>
      if scenario == .finalResult then target.set (some conn)
      unless scenario matches .finalResult | .truncated | .serverFatal | .peerFatal do
        throw (IO.userError s!"connect unexpectedly succeeded for {repr scenario}")
      let some result ← (Pg.timedIO 5000 (conn.exec "SELECT 1 WHERE false")).block
        | throw (IO.userError "timed out awaiting query completion")
      match scenario, result with
      | .finalResult, .ok tags =>
        expect (tags == #["SELECT 0"]) "last query result lost"
        expect ((← (Pg.timedIO 5000 (await noticeDone)).block) == some true)
          "final notice missing or reentrant close blocked"
        let some n ← conn.notifications.tryRecv | throw (IO.userError "final notification lost")
        expect (n.processId == 7 && n.channel == "jobs" && n.payload == "done")
          "wrong final notification"
      | .truncated, .error (.transport message) | .peerFatal, .error (.transport message) =>
        let expected := if scenario == .truncated then "TLS connection closed without close_notify"
          else toString (Pg.tlsFailure "read failed" (.peerAlert 2 42))
        expect (message == expected) message
        let some ref := conn.tls | throw (IO.userError "expected TLS")
        let state ← conn.tlsLock.atomically do ref.get
        expectTerminated state message
      | .serverFatal, .error (.fatal (.serverFatal fields)) =>
        expect (fields.severity? == some "FATAL" && fields.sqlState? == some "57P01" &&
          fields.message? == some "shutdown") "lost server fatal error fields"
      | _, _ => throw (IO.userError s!"unexpected {repr scenario} result {repr result}")
  finally
    -- Keep the join sequenced after connect. A pure Task.get can be hoisted.
    if let .error e ← IO.wait server then throw e

public def main (args : List String) : IO Unit := do
  testRekey .aes128GcmSha256
  testRekey .aes256GcmSha384
  let read ← IO.ofExcept (Record.deriveTrafficKeys ⟨Array.replicate 32 1⟩)
  let write ← IO.ofExcept (Record.deriveTrafficKeys ⟨Array.replicate 32 2⟩)
  testRead read write
  testWriterFailure read write
  testPeerFatal read write
  let [path] := args | throw (IO.userError "missing server certificate path")
  let certs ← IO.ofExcept (TLS13.X509.PEM.decodeCertificates (← IO.FS.readFile path))
  testHandshakeFatal certs[0]!
  for scenario in [Scenario.malformed, .untrusted, .peerFatalHandshake, .peerFatal, .startupClose,
      .finalResult, .truncated, .serverFatal] do
    testSocket certs[0]! scenario
