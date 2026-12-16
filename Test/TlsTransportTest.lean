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
  let ready := authOk ++ readyForQuery 'I'
  for bytes in [ByteArray.empty, payload, ready] do
    ref.set state
    let sent ← IO.ofExcept (Client.run peer [.send bytes, .close])
    let .ok plaintext reply true ← Pg.openTransportBytes (some ref) sent.wireBytes
      | throw (IO.userError "missed close_notify")
    expect (plaintext == (if bytes.isEmpty then none else some bytes) && reply.isEmpty &&
      (Client.receiveEOF (← ref.get)).isOk) "lost data before close_notify"
    if bytes == ready then
      -- Pin the coalesced case independently of the socket's segmentation.
      let .error error ← (Pg.ensureStartupOpen (some ref)).toBaseIO
        | throw (IO.userError "accepted ReadyForQuery coalesced with close_notify")
      expect (toString error == toString Pg.Error.disconnected) (toString error)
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

private def within (ms : Nat) (op : Async α) : Async (Option α) := do
  let some result ← Pg.selectUntil ((← IO.monoNanosNow) + ms * 1000000)
      (Pg.completionSelector (← op.toIO)) | return none
  return some (← IO.ofExcept result)

private def readExact (socket : TCP.Socket.Client) (size : Nat) : IO ByteArray := do
  let mut bytes := ByteArray.empty
  while bytes.size < size do
    let some chunk ← (Pg.selectUntil ((← IO.monoNanosNow) + 5000000000)
        (socket.recvSelector (size - bytes.size).toUInt64)).block
      | throw (IO.userError "timed out waiting for client record")
    let some chunk := chunk | throw (IO.userError "unexpected client EOF")
    bytes := bytes ++ chunk
  return bytes

private def readRecord? (socket : TCP.Socket.Client) : IO (Option ByteArray) := do
  let some first ← (Pg.selectUntil ((← IO.monoNanosNow) + 5000000000)
      (socket.recvSelector Record.headerLength.toUInt64)).block
    | throw (IO.userError "timed out waiting for client record or EOF")
  let some first := first | return none
  let header := first ++ (← readExact socket (Record.headerLength - first.size))
  return some (header ++ (← readExact socket (Record.getUInt16 header 3).toNat))

private def readRecord (socket : TCP.Socket.Client) : IO ByteArray := do
  let some record ← readRecord? socket | throw (IO.userError "unexpected client EOF")
  return record

private def expectSilentEof (socket : TCP.Socket.Client) : IO Unit := do
  let some reply ← (Pg.selectUntil ((← IO.monoNanosNow) + 5000000000) (socket.recvSelector 1)).block
    | throw (IO.userError "timed out waiting for client FIN")
  expect reply.isNone "expected TCP EOF, received additional TLS output"

private def testServer (cert : ByteArray) : Server.State :=
  -- Public test identity from tls13-lean's Test/Fixtures/Tls.
  Server.start {
    serverRandom := ⟨Array.replicate 32 0x44⟩, x25519Private := ⟨Array.replicate 32 0x55⟩
    mlkemEntropy := some ⟨Array.replicate 32 0x66⟩
    certificateChain := #[cert], cipherSuites := [.aes256GcmSha384]
    signingKey := .ed25519 (hex "471761974da12938977eca1b40cc0ea3d6e9c52897648a1661681e88fd31f4be") }

private def loopback : IO (Pg.Attempt × TCP.Socket.Client) := do
  let listener ← TCP.Socket.Server.mk
  listener.bind (.v4 { addr := Std.Net.IPv4Addr.ofParts 127 0 0 1, port := 0 })
  listener.listen 1
  let .v4 addr ← listener.getSockName | throw (IO.userError "expected IPv4")
  let a ← (Pg.connectSocket "127.0.0.1" addr.port (← (Pg.deadlineFromNow 5000).block)).block
  return (a, ← listener.accept.block)

/-- No sleeps to guess whether a losing receive is still live. Send only
after timeout, then require the *next* read to collect the complete record.
A late TLS decode would also advance the epoch and answer the KeyUpdate. -/
private def testReadTimeout (read write : Record.TrafficKeys) : IO Unit := do
  let (a, peer) ← loopback
  let state := connected read write
  let ref ← IO.mkRef state
  let update ← IO.ofExcept (Client.requestKeyUpdate (connected write read) true)
  let timed := { a with deadline := ← (Pg.deadlineFromNow 30).block }
  let .error e ← (Pg.recvTransport timed (some ref)).block.toBaseIO
    | throw (IO.userError "stalled TLS receive succeeded")
  expect ((toString e).contains "timed out") (toString e)
  (peer.send update.wireBytes).block
  expect ((← readExact a.socket update.wireBytes.size) == update.wireBytes)
    "a stale receive consumed the next record"
  let actual ← ref.get
  expect (actual.readKeys? == state.readKeys? && actual.writeKeys? == state.writeKeys?)
    "timed-out TLS read changed keys"
  a.shutdown.block
  expectSilentEof peer

/-- Hold the receive window shut until the write deadline fires. Only then
drain the kernel's accepted prefix. A detached uv_write would now finish
sending the entire message, or keep the socket open indefinitely. -/
private def testStalledWrite (peerFin : Bool) : IO Unit := do
  let (a, peer) ← loopback
  if peerFin then
    -- Observe the FIN before queuing the write. The peer can still receive.
    peer.shutdown.block
    expectSilentEof a.socket
  let mut payload := hex "61"
  for _ in [:24] do payload := payload ++ payload
  let timed := { a with deadline := ← (Pg.deadlineFromNow 100).block }
  let send ← (Pg.sendTransport timed none payload).toIO
  let some (.error e) ← (Pg.selectUntil ((← IO.monoNanosNow) + 5000000000)
      (Pg.completionSelector send)).block
    | throw (IO.userError "stalled startup write did not fail within budget")
  expect ((toString e).contains "write timed out") (toString e)
  let mut received := 0
  let endNs := (← IO.monoNanosNow) + 5000000000
  repeat
    let some chunk ← (Pg.selectUntil endNs (peer.recvSelector 65536)).block
      | throw (IO.userError "stalled write survived the timeout")
    let some chunk := chunk | break
    received := received + chunk.size
  expect (0 < received && received < payload.size) "expected a truncated startup write"

/-- Seed the decoder with Finished and an exact prefix of the next encrypted
record. TCP segmentation cannot move the split point in this regression. -/
private def testFinishedBoundary (cert : ByteArray) : IO Unit := do
  let client ← IO.ofExcept (Client.start {
    clientRandom := ⟨Array.replicate 32 0x11⟩, x25519Private := ⟨Array.replicate 32 0x22⟩ })
  let flight ← IO.ofExcept (Server.feed (testServer cert) client.wireBytes)
  let server := { flight.state with phase := .connected }
  let some keys := server.writeKeys? | throw (IO.userError "missing server application keys")
  let early ← IO.ofExcept (Server.sealApplication server (authOk ++ readyForQuery 'I'))
  let close ← IO.ofExcept (Server.closeNotify server)
  let ticket ← IO.ofExcept (Handshake.encodeNewSessionTicket 60 17 (hex "01") (hex "ab"))
  let (_, ticketWire) ← IO.ofExcept (Record.«seal» keys .handshake ticket.encoded)
  for split in [2, Record.headerLength + 3] do
    for wire in [early.wireBytes, close.wireBytes, ticketWire] do
      let (a, peer) ← loopback
      let first := wire.extract 0 split
      let output ← IO.ofExcept (Client.feed client.state (flight.wireBytes ++ first))
      expect (output.state.connected && output.state.decoder.buffered == first)
        "fixture did not split a record at Finished"
      let ref ← IO.mkRef output.state
      (peer.send (wire.extract split wire.size)).block
      let result ← (Pg.checkStartupBoundary a ref).block.toBaseIO
      if wire == ticketWire then
        let .ok () := result | throw (IO.userError "partial NewSessionTicket rejected")
        let state ← ref.get
        expect (state.decoder.buffered.isEmpty && state.receivedTickets.size == 1)
          "partial ticket escaped the startup boundary"
      else
        let .error e := result | throw (IO.userError "partial record bypassed startup guard")
        let expected := if wire == close.wireBytes then toString Pg.Error.disconnected
          else "TLS server sent application data before PostgreSQL startup"
        expect (toString e == expected) (toString e)
        if wire == close.wireBytes then
          let finished ← IO.ofExcept (Server.feed flight.state output.wireBytes)
          let ack ← IO.ofExcept (Server.feed finished.state (← readRecord peer))
          expect ack.state.peerClosed "no response to split close_notify"
      a.shutdown.block
      expectSilentEof peer

private def fatalFlight (flight : Server.Output) : IO ByteArray := do
  -- The server has installed application write keys. Use them before waiting
  -- for client Finished so the client has both Finished and a KeyUpdate pending.
  let tail ← IO.ofExcept (Server.run { flight.state with phase := .connected }
    [.requestKeyUpdate true, .fatalAlert 42])
  return flight.wireBytes ++ tail.wireBytes

/-- A peer fatal alert suppresses all pending output in a coalesced handshake. -/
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
    peer := default, host := "127.0.0.1", port := 0, connectTimeoutMs := 5000
    onNotice := fun _ => pure (), cancelKey := none, statements := ← IO.mkRef { capacity := 0 } }
  let .ok (.ordinary _ completion ..) ← conn.submitBatch #[.simpleQuery "SELECT 1"]
    | throw (IO.userError "failed to queue the query")
  expect ((← ref.get).writeKeys?.any (·.seq == 1)) "query was not sealed"
  return (conn, completion)

private def testWriterFailure (read write : Record.TrafficKeys) : IO Unit := do
  -- An unconnected socket makes the first send fail without a racing reader.
  let ref ← IO.mkRef (connected read write)
  let (conn, completion) ← queuedQuery (← TCP.Socket.Client.mk) ref
  let some () ← (within 5000 (Pg.writerLoop conn)).block
    | throw (IO.userError "writer failed to stop on send error")
  let some (.error (.transport _)) ←
      (within 5000 (Pg.Connection.awaitCallCompletion completion)).block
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
      (within 5000 (Pg.Connection.awaitCallCompletion completion)).block
    | throw (IO.userError "queued query did not fail with a transport error")
  expect (message == toString (Pg.tlsFailure "read failed" (.peerAlert 2 42))) message
  expectTerminated (← ref.get) "peer alert with queued query"
  let some () ← (within 5000 (Pg.writerLoop conn)).block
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
  | startupReject (peerClose : Bool)
  | startupFramingError
  | clientCertificateRequired
  | afterReadyFatal
  | finalResult
  | truncated
  | serverFatal
  | copyInFatal
  deriving BEq, Repr

private def serverFlight (socket : TCP.Socket.Client) (cert : ByteArray) : IO Server.Output := do
  let request := Pg.Protocol.encodeSSLRequest
  expect ((← readExact socket request.size) == request) "expected PostgreSQL SSLRequest"
  (socket.send "S".toUTF8).block
  let wire ← readRecord socket
  let msg ← IO.ofExcept (Handshake.decode (wire.extract Record.headerLength wire.size))
  let hello ← IO.ofExcept (Handshake.parseClientHello msg)
  expect (hello.serverName.isNone && hello.alpnProtocolBytes.isEmpty && hello.legacySessionId.size == 32 &&
    hello.cipherSuites == CipherSuite.all.toArray.map CipherSuite.code &&
    hello.supportedGroups == #[.x25519mlkem768, .x25519, .secp256r1, .secp384r1, .secp521r1] &&
    hello.keyShares.map (·.group) == #[.x25519mlkem768, .x25519, .secp256r1])
    "unexpected ClientHello on the IPv4 connection"
  IO.ofExcept (Server.feed (testServer cert) wire)

/-- If TCP splits Finished, KeyUpdate and a fatal alert, the client can
legitimately send earlier responses before it sees the alert. Decrypt every
such record until EOF. The coalesced cases above separately require silence. -/
private def expectPreAlertRecords (socket : TCP.Socket.Client) (initial : Server.State) :
    IO Unit := do
  let mut state := initial
  let mut sawUpdate := false
  let mut sawStartup := false
  while let some wire ← readRecord? socket do
    let out ← IO.ofExcept (Server.feed state wire)
    expect (!out.state.peerClosed && !out.state.fatalClosed && out.wireBytes.isEmpty)
      "unexpected client response to fatal alert"
    if state.connected then
      if out.plaintext.isEmpty then
        expect (!sawUpdate && out.state.consecutiveKeyUpdates == 1) "unexpected TLS control record"
        sawUpdate := true
      else
        expect (!initial.connected && !sawStartup &&
          Pg.Protocol.getUInt32? out.plaintext 4 == some Pg.Protocol.protocolVersion)
          "unexpected PostgreSQL message before fatal alert"
        sawStartup := true
    state := out.state

/-- A PostgreSQL peer that reads exactly one TLS record at a time, so it can
verify the client's Finished before interpreting the next encrypted record. -/
private def serve (listener : TCP.Socket.Server) (cert : ByteArray) (scenario : Scenario) :
    IO Unit := do
  let socket ← listener.accept.block
  try
    let flight ← serverFlight socket cert
    if scenario == .peerFatalHandshake then
      (socket.send (← fatalFlight flight)).block
      return ← expectPreAlertRecords socket flight.state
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
    if scenario matches .startupReject _ | .startupFramingError | .clientCertificateRequired then
      let peerClose := scenario == .startupReject true
      -- Whether the server also closes or withholds its alert, require
      -- exactly one decrypted client close_notify followed by TCP EOF.
      let response := match scenario with
        -- Keep the valid prefix and bad header in one TLS record so the
        -- decoder defers the error until after delivering AuthenticationOk.
        | .startupFramingError => authOk ++ hex "44 00 00 00 03"
        | .clientCertificateRequired =>
          errorResponseFields #[('V', "ERROR"), ('C', "28000"),
            ('M', "client certificate required for SSL encryption")]
        | _ => errorResponse "FATAL" "28000" "startup denied"
      let rejection ← IO.ofExcept (Server.run startup.state
        (if peerClose then [.send response, .close] else [.send response]))
      (socket.send rejection.wireBytes).block
      let ack ← IO.ofExcept (Server.feed rejection.state (← readRecord socket))
      expect (ack.state.peerClosed && !ack.state.fatalClosed && ack.plaintext.isEmpty)
        "missing client close_notify on startup rejection"
      return ← expectSilentEof socket
    let ready ← IO.ofExcept (Server.sealApplication startup.state (authOk ++ readyForQuery 'I'))
    let result ← if scenario == .startupClose then pure ready else do
      (socket.send ready.wireBytes).block
      let query ← IO.ofExcept (Server.feed ready.state (← readRecord socket))
      expect (query.plaintext[0]? == some 81) "missing Query"
      if scenario == .truncated then return -- TCP FIN with a pending call, no TLS alert
      if scenario == .peerFatal then
        let fatal ← IO.ofExcept (Server.run query.state [.requestKeyUpdate true, .fatalAlert 42])
        (socket.send fatal.wireBytes).block
        return ← expectPreAlertRecords socket query.state
      let response := commandComplete "SELECT 0" ++ readyForQuery 'I'
      let fatal := errorResponseFields #[('S', "localized"), ('V', "FATAL"),
        ('C', "57P01"), ('M', "shutdown")]
      if scenario == .serverFatal || scenario == .copyInFatal then
        -- No ReadyForQuery and no peer closure to wake a mistaken recovery loop.
        -- One TLS record keeps CopyInResponse and FATAL in the same plaintext read.
        let bytes := if scenario == .copyInFatal then copyInResponse 0 #[] ++ fatal else fatal
        let failure ← IO.ofExcept (Server.sealApplication query.state bytes)
        (socket.send failure.wireBytes).block
        let ack ← IO.ofExcept (Server.feed failure.state (← readRecord socket))
        expect ack.state.peerClosed "in-flight FATAL did not close the connection"
        return ← expectSilentEof socket
      let final := if scenario == .afterReadyFatal then fatal
        else noticeResponse "NOTICE" "00000" "closing" ++ notification 7 "jobs" "done"
      IO.ofExcept (Server.sealApplication query.state (response ++ final))
    let close ← IO.ofExcept (Server.closeNotify result.state)
    if scenario == .afterReadyFatal then
      -- A terminal PostgreSQL error already closes the client on its own.
      (socket.send (result.wireBytes ++ close.wireBytes)).block
    else
      -- Force distinct writes, including a split close_notify header. The
      -- reader may receive any grouping of these bytes.
      (socket.send result.wireBytes).block
      (socket.send (close.wireBytes.extract 0 2)).block
      (socket.send (close.wireBytes.extract 2 close.wireBytes.size)).block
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
    sslMode := if scenario == .untrusted then .verifyCa
      else if scenario == .clientCertificateRequired then .prefer else .require
    sslRootCert := some "Test/Fixtures/TlsCertificateVerify/rsa.pem" }
  let target ← IO.mkRef (none : Option Pg.Connection)
  let noticeDone : IO.Promise Bool ← IO.Promise.new
  let onNotice : Pg.Protocol.ErrorFields → IO Unit := fun fields => do
    let some conn ← target.swap none | throw (IO.userError "unexpected notice")
    -- The notice may be dispatched before the following TLS record arrives.
    -- Let the reader finish the reciprocal close before reentering close.
    let done ← (within 5000 (await conn.closeDone)).block
    let closed ← (within 1000 conn.close).block
    noticeDone.resolve (done.isSome && closed.isSome && fields.message? == some "closing")
    -- A throwing callback cannot change the final query result.
    throw (IO.userError "test notice exception")
  try
    -- Check startup errors directly, before any query can fail on a closed connection.
    match ← (Pg.connect cfg onNotice).block.toBaseIO with
    | .error e =>
      let message := toString e
      match scenario with
      | .startupReject _ =>
        expect (message == "fatal server error 28000: startup denied") message
      | .startupFramingError =>
        expect (message == toString (Pg.Error.fatal (.decode "invalid message length 3 (tag 68)")))
          message
      | .clientCertificateRequired =>
        expect (message == "fatal server error 28000: client certificate required for SSL encryption")
          message
        expect (← listener.acceptSelector.tryFn.block).isNone "plaintext retry after startup rejection"
      | .startupClose => expect (message == toString Pg.Error.disconnected) message
      | .untrusted =>
        let leaf ← IO.ofExcept (TLS13.X509.Certificate.decode cert)
        let serial := leaf.tbsCertificate.serialNumber
        expect (message == s!"TLS certificate verification failed (unknown issuer): \
          certificate {serial} has no issuer in the presented chain or trust store") message
      | .peerFatalHandshake =>
        expect (["handshake failed", "read failed"].any fun context =>
          message == toString (Pg.tlsFailure context (.peerAlert 2 42))) message
      | .malformed => expect (message.contains "unsupported TLS content type") message
      | _ => throw e
    | .ok conn =>
      expect (← conn.alpnProtocol?.block).isNone "SSLRequest connection negotiated ALPN"
      if scenario == .startupClose then
        -- ReadyForQuery can be received before any part of close_notify.
        -- In that case the background reader must finish the peer close.
        let some () ← (within 5000 (await conn.closeDone)).block
          | throw (IO.userError "fragmented startup close_notify did not close the connection")
        expect (← conn.quiescentTransactionStatus?.block).isNone "closed peer remained usable"
        let some ref := conn.tls | throw (IO.userError "expected TLS")
        expect (Client.receiveEOF (← ref.get)).isOk "missing authenticated startup EOF"
        return
      if scenario == .finalResult then target.set (some conn)
      unless scenario matches .finalResult | .truncated | .serverFatal | .copyInFatal |
          .afterReadyFatal | .peerFatal do
        throw (IO.userError s!"connect unexpectedly succeeded for {repr scenario}")
      let producerRan ← IO.mkRef false
      let query : Async (Except Pg.Error (Array String)) := do
        if scenario == .copyInFatal then
          let result ← conn.copyIn "COPY t FROM STDIN" do
            producerRan.set true
            pure none
          return result.map fun tag => #[tag]
        conn.exec "SELECT 1 WHERE false"
      let some result ← (within 5000 query).block
        | throw (IO.userError "timed out awaiting query completion")
      match scenario, result with
      | .finalResult, .ok tags =>
        expect (tags == #["SELECT 0"]) "last query result lost"
        expect ((← (within 5000 (await noticeDone)).block) == some true)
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
      | .afterReadyFatal, .ok tags =>
        expect (tags == #["SELECT 0"]) "FATAL stole a completed query"
        expect (← conn.quiescentTransactionStatus?.block).isNone "FATAL left a usable connection"
      | .serverFatal, .error (.fatal (.serverFatal fields))
      | .copyInFatal, .error (.fatal (.serverFatal fields)) =>
        expect (fields.severityCode? == some "FATAL" && fields.sqlState? == some "57P01" &&
          fields.message? == some "shutdown") "lost server fatal error fields"
        expect (!(← producerRan.get)) "COPY IN producer ran after a coalesced FATAL"
      | _, _ => throw (IO.userError s!"unexpected {repr scenario} result {repr result}")
      if scenario matches .serverFatal | .copyInFatal | .afterReadyFatal then
        let some () ← (within 5000 conn.close).block
          | throw (IO.userError "close blocked after fatal error")
        let some writer := (← conn.background.get).writer | throw (IO.userError "missing writer")
        expect (← IO.hasFinished writer) "close returned before the final writer flush"
  finally
    -- Keep the join sequenced after connect. A pure Task.get can be hoisted.
    if let .error e ← IO.wait server then throw e

private inductive Framing where
  | coalesced
  | split
  deriving BEq, Repr

private inductive DirectCase where
  | encrypted
  | missingAlpn (requestMtls : Bool)
  | wrongAlpn (selected : ByteArray)
  | mutual
  | untrusted (records : Framing)
  | wrongHostname (records : Framing)
  | postgresError
  | garbage
  | earlyEof
  deriving BEq, Repr

/-- Reuse a real key exchange to send either an unoffered opaque ALPN ID
or one handshake message per record. Only the reframed bytes go on the wire. -/
private def reframeFlight (server : Server.State) (msg : Handshake.Message)
    (hello : Handshake.ClientHello) (unoffered : Option ByteArray) : IO (Server.State × ByteArray) := do
  let some share := Server.clientShare? hello .x25519
    | throw (IO.userError "missing X25519 share")
  let some shared := HaclStar.X25519.ecdh server.x25519Private share
    | throw (IO.userError "bad X25519 share")
  let (state, wire) ← IO.ofExcept (Server.completeClientHello
    { server with suite := .aes256GcmSha384, alpnProtocols := ["postgresql"] }
    hello .x25519 msg.encoded)
  let some (sh, offset) ← IO.ofExcept (Record.decodeStepAt wire 0)
    | throw (IO.userError "missing ServerHello")
  let some (ccs, start) ← IO.ofExcept (Record.decodeStepAt wire offset)
    | throw (IO.userError "missing compatibility record")
  expect (ccs.contentType == .changeCipherSpec) "expected compatibility record"
  let hash := state.suite.hash
  let secret := TLS13.KeySchedule.handshakeSecretFor hash (TLS13.KeySchedule.earlySecretFor hash)
    shared (hash.digest .empty)
  let hellos := msg.encoded ++ sh.fragment
  let keys ← IO.ofExcept (Record.deriveTrafficKeys
    (TLS13.KeySchedule.deriveSecretFor hash secret "s hs traffic" (hash.digest hellos)) state.suite)
  let mut bytes := wire.extract 0 start
  if let some selected := unoffered then
    let protocol ← IO.ofExcept (Handshake.encodeVector8 selected)
    let alpn := Handshake.Extension.mk Handshake.alpnExtension
      (← IO.ofExcept (Handshake.encodeVector16 protocol))
    let body ← IO.ofExcept (Handshake.encodeVector16 (Handshake.extensionBytes alpn))
    let ee ← IO.ofExcept (Handshake.frame Handshake.encryptedExtensionsType body)
    let (_, record) ← IO.ofExcept (Record.«seal» keys .handshake ee.encoded)
    return (state, bytes ++ record)
  let mut remaining := state.transcript.extract hellos.size state.transcript.size
  expect (!remaining.isEmpty) "expected a retained mTLS transcript"
  let mut keys := keys
  while !remaining.isEmpty do
    let (message, rest) ← IO.ofExcept (Handshake.decodeOne remaining)
    let (next, record) ← IO.ofExcept (Record.«seal» keys .handshake message.encoded)
    bytes := bytes ++ record
    keys := next
    remaining := rest
  return (state, bytes)

private def readDirectHello (socket : TCP.Socket.Client) :
    IO (ByteArray × Handshake.Message × Handshake.ClientHello) := do
  -- The very first bytes must form a TLS record, with no SSLRequest prefix.
  let wire ← readRecord socket
  let msg ← IO.ofExcept (Handshake.decode (wire.extract Record.headerLength wire.size))
  let hello ← IO.ofExcept (Handshake.parseClientHello msg)
  expect (hello.alpnProtocolBytes == #["postgresql".toUTF8]) "wrong direct TLS ALPN offer"
  return (wire, msg, hello)

private def directFlight (socket : TCP.Socket.Client) (server : Server.State)
    (scenario : DirectCase) : IO Server.State := do
  let (wire, msg, hello) ← readDirectHello socket
  let (state, bytes) ← match scenario with
    | .wrongAlpn selected => reframeFlight server msg hello (some selected)
    | .untrusted .split | .wrongHostname .split => reframeFlight server msg hello none
    | _ => do
      let protocols := if scenario matches .missingAlpn _ then [] else ["postgresql"]
      let out ← IO.ofExcept (Server.feed { server with alpnProtocols := protocols } wire)
      if scenario matches .untrusted .coalesced | .wrongHostname .coalesced then
        -- No earlier protected record can have committed the peer chain.
        let (decoder, records) ← IO.ofExcept (({} : Record.Decoder).feed out.wireBytes)
        expect (decoder.buffered.isEmpty && records.map (·.contentType) ==
          #[.handshake, .changeCipherSpec, .applicationData]) "expected one protected server record"
      pure (out.state, out.wireBytes)
  (socket.send bytes).block
  return state

private def expectAlert (socket : TCP.Socket.Client) (state : Server.State) (code : UInt8) :
    IO Unit := do
  let .error (.peerAlert 2 alert) := Server.feed state (← readRecord socket)
    | throw (IO.userError s!"expected fatal alert {code} before any other client record")
  expect (alert == code) s!"expected alert {code}, got {alert}"
  expectSilentEof socket

private def finishHandshake (socket : TCP.Socket.Client) (initial : Server.State) :
    IO Server.State := do
  let mut state := initial
  while !state.connected do
    state := (← IO.ofExcept (Server.feed state (← readRecord socket))).state
  if initial.clientAuth.isSome then
    expect (state.clientCertificateVerified && state.verifiedPeerChain?.isSome)
      "server did not verify client identity and CertificateVerify"
  pure state

private inductive CancelClose where
  | immediateFin
  | serverFirst
  | clientFirst
  deriving BEq, Repr

private def cancelCloseOrders : List CancelClose := [.immediateFin, .serverFirst, .clientFirst]

private def readCancelClose (socket : TCP.Socket.Client) (state : Server.State) : IO Server.State := do
  let close ← IO.ofExcept (Server.feed state (← readRecord socket))
  expect (close.state.peerClosed && !close.state.fatalClosed && close.plaintext.isEmpty)
    "missing client close_notify on cancellation"
  return close.state

private def serveDirect (listener : TCP.Socket.Server) (server : Server.State)
    (scenario : DirectCase) : IO Unit := do
  let some socket ← (Pg.selectUntil ((← IO.monoNanosNow) + 5000000000) listener.acceptSelector).block
    | throw (IO.userError "no direct connection")
  try
    if scenario matches .postgresError | .garbage | .earlyEof then
      discard (readDirectHello socket)
      if scenario == .earlyEof then return
      let bytes := if scenario == .postgresError then errorResponse "FATAL" "28000" "spoofed diagnostic"
        else hex "ff 00 81 37 42"
      (socket.send bytes).block
      return ← expectAlert socket server 10
    let flight ← directFlight socket server scenario
    -- Read exactly one alert and then EOF. Even for a trusted server asking
    -- for mTLS, no Certificate, CertificateVerify or Finished may precede it.
    match scenario with
    | .missingAlpn _ => return ← expectAlert socket flight 120
    | .wrongAlpn _ => return ← expectAlert socket flight 47
    | .untrusted _ | .wrongHostname _ => return ← expectAlert socket flight 42
    | _ => pure ()
    let state ← finishHandshake socket flight
    let startup ← IO.ofExcept (Server.feed state (← readRecord socket))
    expect (Pg.Protocol.getUInt32? startup.plaintext 4 == some Pg.Protocol.protocolVersion)
      "missing direct StartupMessage"
    let secret := hex "12 34 56 78"
    let ready ← IO.ofExcept (Server.sealApplication startup.state
      (authOk ++ backendKeyData 17 secret ++ readyForQuery 'I'))
    (socket.send ready.wireBytes).block
    if scenario == .mutual then
      for order in cancelCloseOrders do
        let some cancel ← (Pg.selectUntil ((← IO.monoNanosNow) + 5000000000)
            listener.acceptSelector).block
          | throw (IO.userError "missing cancellation connection")
        try
          let fresh ← finishHandshake cancel (← directFlight cancel server scenario)
          let request ← IO.ofExcept (Server.feed fresh (← readRecord cancel))
          expect (request.plaintext == Pg.Protocol.encodeCancelRequest 17 secret)
            "expected authenticated direct CancelRequest"
          -- In the client-first case withhold both close_notify and TCP FIN.
          let state ← if order == .clientFirst then readCancelClose cancel request.state
            else pure request.state
          let closed ← IO.ofExcept (Server.closeNotify state)
          (cancel.send closed.wireBytes).block
          if order == .serverFirst then
            -- Withhold TCP FIN until the client reciprocates the TLS shutdown.
            discard (readCancelClose cancel closed.state)
        finally
          cancel.shutdown.block
    let terminate ← IO.ofExcept (Server.feed ready.state (← readRecord socket))
    expect (terminate.plaintext[0]? == some 88) "expected encrypted Terminate"
    let close ← IO.ofExcept (Server.feed terminate.state (← readRecord socket))
    expect close.state.peerClosed "missing close_notify"
  finally
    socket.shutdown.block
    if scenario == .earlyEof then expectSilentEof socket

private def testDirect (cert : ByteArray) (serverPath clientCA : System.FilePath)
    (scenario : DirectCase) : IO Unit := do
  let some dir := clientCA.parent | throw (IO.userError "missing identity directory")
  let trustedMtls := scenario matches .mutual | .missingAlpn true
  let useMtls := trustedMtls || (scenario matches .untrusted .split | .wrongHostname .split)
  let verify := trustedMtls || (scenario matches .untrusted _ | .wrongHostname _)
  let mut server := testServer cert
  if useMtls then
    let trustStore ← IO.ofExcept (TLS13.X509.Chain.TrustStore.decodePEM (← IO.FS.readFile clientCA))
    let now := (← Std.Time.Timestamp.now).toSecondsSinceUnixEpoch.toInt
    server := { server with clientAuth := some { trustStore, now } }
  if scenario matches .wrongHostname _ then
    -- Signed by the configured CA but DNS:localhost does not cover an IP literal.
    let chain ← IO.ofExcept (TLS13.X509.PEM.decodeCertificates (← IO.FS.readFile (dir / "server.pem")))
    let key ← IO.ofExcept (TLS13.X509.PrivateKey.decodePEM (← IO.FS.readFile (dir / "server-key.pem")))
    server := { server with certificateChain := chain, signingKey := some key.toSigningKey }
  let listener ← TCP.Socket.Server.mk
  listener.bind (.v4 { addr := Std.Net.IPv4Addr.ofParts 127 0 0 1, port := 0 })
  listener.listen 2
  let .v4 addr ← listener.getSockName | throw (IO.userError "expected IPv4")
  let task ← IO.asTask (serveDirect listener server scenario)
  let cfg : Pg.ConnectConfig := {
    host := "127.0.0.1", port := addr.port, user := "u", connectTimeoutMs := 5000
    sslMode := if verify then .verifyFull else .require
    sslNegotiation := .direct
    sslRootCert := some (if trustedMtls then serverPath else clientCA)
    sslCert := if useMtls then some (dir / "client.pem") else none
    sslKey := if useMtls then some (dir / "client-key.pem") else none }
  try
    match ← (Pg.connect cfg).block.toBaseIO with
    | .ok conn =>
      try
        expect (scenario == .encrypted || scenario == .mutual) s!"accepted {repr scenario}"
        expect ((← conn.alpnProtocol?.block) == some "postgresql") "missing ALPN"
        expect ((← conn.verifiedPeerChain?.block).isSome == verify) "unexpected verified chain"
        if useMtls then
          let noDeadline := { conn with connectTimeoutMs := 0 }
          for order in cancelCloseOrders do
            if order == .immediateFin then conn.cancel.block else
              let some () ← (within 5000 noDeadline.cancel).block
                | throw (IO.userError s!"TLS cancellation stalled during {repr order} shutdown")
      finally
        conn.close.block
    | .error error =>
      let reason := toString error
      match scenario with
      | .missingAlpn _ =>
        expect (reason == "direct TLS negotiation failed: server did not select ALPN protocol postgresql")
          reason
      | .wrongAlpn _ =>
        expect (reason == toString (Pg.tlsFailure "handshake failed"
          (.illegalParameter "server selected an ALPN protocol that the client did not offer"))) reason
      | .untrusted _ =>
        let leaf ← IO.ofExcept (TLS13.X509.Certificate.decode cert)
        expect (reason == toString (Pg.Error.tlsChainVerification
          (.unknownIssuer leaf.tbsCertificate.serialNumber))) reason
      | .wrongHostname _ =>
        expect (reason == toString (Pg.Error.tlsHostnameVerification .ipAddressMismatch)) reason
      | .postgresError | .garbage =>
        let tag := if scenario == .postgresError then 69 else 0xff
        expect (reason == toString (Pg.tlsFailure "handshake failed"
          (.recordLayer (.unsupportedContentType tag)))) reason
      | .earlyEof => expect (reason == "server closed the connection during TLS handshake") reason
      | _ => throw error
  finally
    if let .error e ← IO.wait task then throw e

public def main (args : List String) : IO Unit := do
  testRekey .aes128GcmSha256
  testRekey .aes256GcmSha384
  let read ← IO.ofExcept (Record.deriveTrafficKeys ⟨Array.replicate 32 1⟩)
  let write ← IO.ofExcept (Record.deriveTrafficKeys ⟨Array.replicate 32 2⟩)
  testRead read write
  testReadTimeout read write
  testStalledWrite false
  testStalledWrite true
  testWriterFailure read write
  testPeerFatal read write
  let [path, clientCA] := args | throw (IO.userError "missing certificate paths")
  let certs ← IO.ofExcept (TLS13.X509.PEM.decodeCertificates (← IO.FS.readFile path))
  testHandshakeFatal certs[0]!
  testFinishedBoundary certs[0]!
  for scenario in [Scenario.malformed, .untrusted, .peerFatalHandshake, .peerFatal, .startupClose,
      .startupReject false, .startupReject true, .startupFramingError, .clientCertificateRequired,
      .finalResult, .truncated, .serverFatal, .copyInFatal, .afterReadyFatal] do
    testSocket certs[0]! scenario
  for scenario in [DirectCase.encrypted, .missingAlpn false, .missingAlpn true,
      .wrongAlpn "h2".toUTF8, .wrongAlpn ⟨#[0xff]⟩, .mutual, .untrusted .coalesced,
      .wrongHostname .coalesced, .untrusted .split, .wrongHostname .split,
      .postgresError, .garbage, .earlyEof] do
    testDirect certs[0]! path clientCA scenario
