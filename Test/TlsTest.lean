import Tls.Record
import Tls.Handshake
import Tls.Client
import HaclStar.Curve25519
import HaclStar.ECDH
import HaclStar.P256
import Pg.Crypto.Hex
import TLS13.KeySchedule
import TLS13.X509

/-!
Hermetic tests for pg-lean's sans-I/O TLS 1.3 implementation.

The synthetic peer below uses independent server-side transcript and traffic
state. No socket, wall clock, random source, certificate store, or PostgreSQL
installation is involved.
-/

open Tls

def expect (condition : Bool) (message : String) : IO Unit := do
  unless condition do
    throw (IO.userError message)

def must [ToString ε] (result : Except ε α) (label : String) : IO α :=
  match result with
  | .ok value => pure value
  | .error error => throw (IO.userError s!"{label}: {error}")

def bytes (count : Nat) (value : UInt8) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  for _ in [0:count] do
    out := out.push value
  return out

def u16 (value : UInt16) : ByteArray :=
  ByteArray.mk #[(value >>> 8).toUInt8, value.toUInt8]

def u24 (value : Nat) : ByteArray :=
  ByteArray.mk #[
    UInt8.ofNat (value >>> 16),
    UInt8.ofNat (value >>> 8),
    UInt8.ofNat value
  ]

def u32 (value : UInt32) : ByteArray :=
  ByteArray.mk #[
    (value >>> 24).toUInt8,
    (value >>> 16).toUInt8,
    (value >>> 8).toUInt8,
    value.toUInt8
  ]

def vec8 (value : ByteArray) : ByteArray :=
  (ByteArray.empty.push (UInt8.ofNat value.size)) ++ value

def vec16 (value : ByteArray) : ByteArray :=
  u16 (UInt16.ofNat value.size) ++ value

def vec24 (value : ByteArray) : ByteArray :=
  u24 value.size ++ value

def extension (extensionType : UInt16) (data : ByteArray) : ByteArray :=
  u16 extensionType ++ vec16 data

def encodedRecordHeader (contentType : Record.ContentType) (length : Nat) : ByteArray :=
  ByteArray.mk #[
    contentType.toUInt8, 0x03, 0x03,
    UInt8.ofNat (length >>> 8), UInt8.ofNat length
  ]

def feedRecordChunks (wire : ByteArray) (chunkSize : Nat) :
    IO (Record.Decoder × Array Record.RawRecord) := do
  let mut decoder : Record.Decoder := {}
  let mut records : Array Record.RawRecord := #[]
  let mut offset := 0
  let chunkSize := max chunkSize 1
  while offset < wire.size do
    let stop := min wire.size (offset + chunkSize)
    let (next, produced) ← must (decoder.feed (wire.extract offset stop))
      s!"record feed/{chunkSize}"
    decoder := next
    records := records ++ produced
    offset := stop
  pure (decoder, records)

def decodeSingleRecord (wire : ByteArray) : IO Record.RawRecord := do
  let (decoder, records) ← must (({} : Record.Decoder).feed wire) "decode record"
  expect decoder.buffered.isEmpty "complete record left buffered bytes"
  expect (records.size == 1) s!"expected one record, got {records.size}"
  pure records[0]!

def expectRecordError (result : Except Record.Error α)
    (predicate : Record.Error → Bool) (label : String) : IO Unit := do
  match result with
  | .ok _ => throw (IO.userError s!"{label}: expected error")
  | .error error =>
    unless predicate error do
      throw (IO.userError s!"{label}: unexpected error {error}")

def testRecordFraming : IO Unit := do
  let first ← must (Record.encodePlaintext .handshake "first".toUTF8) "encode first"
  let second ← must (Record.encodePlaintext .alert (ByteArray.mk #[1, 0])) "encode second"
  let wire := first ++ second
  for chunkSize in [1, 2, 3, 7, wire.size] do
    let (decoder, records) ← feedRecordChunks wire chunkSize
    expect decoder.buffered.isEmpty s!"record fragmentation/{chunkSize}: residual bytes"
    expect (records.size == 2) s!"record fragmentation/{chunkSize}: record count"
    expect (records[0]!.contentType == .handshake &&
      records[0]!.fragment == "first".toUTF8) "first plaintext record"
    expect (records[1]!.contentType == .alert &&
      records[1]!.fragment == ByteArray.mk #[1, 0]) "second plaintext record"

  let split := first.size - 1
  let (decoder, records) ← must (({} : Record.Decoder).feed (first.extract 0 split))
    "partial record"
  expect (records.isEmpty && !decoder.buffered.isEmpty) "partial record was not retained"
  let (decoder, records) ← must (decoder.feed (first.extract split first.size))
    "finish partial record"
  expect (decoder.buffered.isEmpty && records.size == 1) "partial record did not complete"

def testRecordProtection : IO Unit := do
  let secret := bytes 32 0x42
  let keys ← must (Record.deriveTrafficKeys secret) "derive traffic keys"
  expect (keys.key.size == 32 && keys.iv.size == 12 && keys.seq == 0)
    "derived traffic-key shape"

  let plaintext := "postgres over tls".toUTF8
  let (writeKeys, wire) ← must (Record.seal keys .applicationData plaintext 9) "seal"
  expect (writeKeys.seq == 1) "seal did not advance sequence"
  let raw ← decodeSingleRecord wire
  expect (raw.contentType == .applicationData) "ciphertext outer type"
  let (readKeys, opened) ← must (Record.open keys raw) "open"
  expect (readKeys.seq == 1) "open did not advance sequence"
  expect (opened.contentType == .applicationData) "inner content type"
  expect (opened.fragment == plaintext && opened.paddingLength == 9)
    "opened plaintext/padding"

  let tamperedWire := wire.set! (wire.size - 1) (wire.get! (wire.size - 1) ^^^ 1)
  let tampered ← decodeSingleRecord tamperedWire
  expectRecordError (Record.open keys tampered)
    (fun | .authenticationFailed => true | _ => false) "tamper rejection"

  let updated ← must keys.update "traffic update"
  expect (updated.seq == 0 && updated.secret != keys.secret &&
    updated.key != keys.key && updated.iv != keys.iv) "traffic update/reset"

  let exhausted : Record.TrafficKeys := {
    keys with seq := (0xffffffffffffffff : UInt64)
  }
  expectRecordError (Record.seal exhausted .applicationData ByteArray.empty)
    (fun | .sequenceExhausted => true | _ => false) "sequence exhaustion"

def testRecordLimits : IO Unit := do
  let maxPlain := bytes Record.maxPlaintextLength 0x61
  let _ ← must (Record.encodePlaintext .handshake maxPlain) "maximum plaintext"
  expectRecordError
    (Record.encodePlaintext .handshake (maxPlain.push 0x61))
    (fun | .plaintextTooLong _ => true | _ => false) "plaintext cap"

  let keys ← must (Record.deriveTrafficKeys (bytes 32 0x19)) "limit keys"
  let _ ← must (Record.seal keys .applicationData maxPlain) "maximum protected fragment"
  expectRecordError
    (Record.seal keys .applicationData (maxPlain.push 0x61))
    (fun | .plaintextTooLong _ => true | _ => false) "protected plaintext cap"
  expectRecordError
    (Record.seal keys .applicationData ByteArray.empty Record.maxInnerPlaintextLength)
    (fun | .innerPlaintextTooLong _ => true | _ => false) "inner plaintext cap"

  let tooLongHeader := encodedRecordHeader .applicationData (Record.maxCiphertextLength + 1)
  expectRecordError
    (({} : Record.Decoder).feed tooLongHeader)
    (fun | .ciphertextTooLong _ => true | _ => false) "ciphertext cap from header"
  let tooShortHeader := encodedRecordHeader .applicationData Record.aeadTagLength
  expectRecordError
    (({} : Record.Decoder).feed tooShortHeader)
    (fun | .ciphertextTooShort _ => true | _ => false) "ciphertext minimum from header"
  -- RFC 8446 §5.1: the decoder ignores TLSPlaintext.legacy_record_version
  -- (0x0301 ClientHello records are commonplace); `open` still requires
  -- 0x0303 on protected TLSCiphertext records.
  let (_, legacyRecords) ← must
    (({} : Record.Decoder).feed (ByteArray.mk #[22, 3, 1, 0, 0]))
    "legacy plaintext record version tolerated"
  expect (legacyRecords.size == 1 && legacyRecords[0]!.legacyVersion == 0x0301)
    "legacy plaintext record version was not preserved"
  let ciphertextLegacy : Record.RawRecord := {
    contentType := .applicationData
    legacyVersion := 0x0301
    fragment := bytes (Record.aeadTagLength + 1) 0
  }
  expectRecordError (Record.open keys ciphertextLegacy)
    (fun | .invalidLegacyVersion _ => true | _ => false) "legacy record version"

def clientHelloExtensions (hello : Handshake.Message) :
    Except String (Array Handshake.Extension) := do
  unless hello.msgType == Handshake.clientHelloType do
    throw "not a ClientHello"
  let reader : Handshake.Reader := { bytes := hello.body }
  let (legacyVersion, reader) ← reader.readUInt16
  unless legacyVersion == Handshake.legacyTls12Version do throw "bad legacy version"
  let (_, reader) ← reader.take 32
  let (_, reader) ← reader.readVector8
  let (cipherSuites, reader) ← reader.readVector16
  unless cipherSuites == Handshake.uint16ListBytes (CipherSuite.all.map CipherSuite.code) do
    throw "unexpected cipher suites"
  let (compression, reader) ← reader.readVector8
  unless compression == ByteArray.mk #[0] do throw "bad compression methods"
  let (extensionBytes, reader) ← reader.readVector16
  reader.requireEnd "ClientHello"
  -- tls13-lean's own extension-block parser (proved: `parseExtensions_extensionsBytes`),
  -- so this test checks the shipped parser rather than a hand-rolled copy.
  Handshake.parseExtensions extensionBytes

def extractClientHelloShares (hello : Handshake.Message) :
    Except String (Array Handshake.ClientKeyShare) := do
  let extensions ← clientHelloExtensions hello
  let some keyShare := extensions.find? (·.extensionType == Handshake.keyShareExtension)
    | throw "missing client key_share"
  let keyReader : Handshake.Reader := { bytes := keyShare.data }
  let (shares, keyReader) ← keyReader.readVector16
  keyReader.requireEnd "client key_share extension"
  -- tls13-lean's own key_share parser (proved: `parseKeyShareEntries_keyShareEntriesBytes`
  -- and `parseKeyShareEntries_image`), so this test checks the shipped parser
  -- rather than a hand-rolled copy. Unknown/GREASE groups are retained only as
  -- identifiers, which is why the entries come back paired with the id list.
  let (_, entries) ← Handshake.parseKeyShareEntries shares
  pure entries

def extractClientHelloKey (hello : Handshake.Message) : Except String ByteArray := do
  let shares ← extractClientHelloShares hello
  let some share := shares.find? (·.group == .x25519)
    | throw "missing client x25519 share"
  unless share.keyExchange.size == 32 do throw "wrong client x25519 key length"
  pure share.keyExchange

def extractClientHelloGroups (hello : Handshake.Message) :
    Except String (Array Handshake.NamedGroup) := do
  let extensions ← clientHelloExtensions hello
  let some supportedGroups :=
      extensions.find? (·.extensionType == Handshake.supportedGroupsExtension)
    | throw "missing supported_groups"
  let reader : Handshake.Reader := { bytes := supportedGroups.data }
  let (encodedGroups, reader) ← reader.readVector16
  reader.requireEnd "supported_groups extension"
  -- tls13-lean's own uint16-vector parser (proved: `parseUInt16List_uint16ListBytes`,
  -- `parseUInt16List_image`, `parseUInt16List_injective`) plus its `knownGroups`
  -- projection, rather than a hand-rolled copy.
  let ids ← Handshake.parseUInt16List encodedGroups
  pure (Handshake.knownGroups ids.toList)

def makeServerHelloForGroup (random publicKey : ByteArray)
    (group : Handshake.NamedGroup)
    (legacySessionId : ByteArray := ByteArray.empty) : Except String Handshake.Message := do
  let extensions :=
    extension Handshake.supportedVersionsExtension (u16 Handshake.tls13Version) ++
    extension Handshake.keyShareExtension
      (u16 group.toUInt16 ++ vec16 publicKey)
  let body :=
    u16 Handshake.legacyTls12Version ++ random ++ vec8 legacySessionId ++
    u16 Handshake.tlsChaCha20Poly1305Sha256 ++ ByteArray.mk #[0] ++
    vec16 extensions
  Handshake.frame Handshake.serverHelloType body

def makeServerHello (random publicKey : ByteArray)
    (legacySessionId : ByteArray := ByteArray.empty) : Except String Handshake.Message :=
  makeServerHelloForGroup random publicKey .x25519 legacySessionId

def makeEncryptedExtensions : Except String Handshake.Message :=
  Handshake.frame Handshake.encryptedExtensionsType (vec16 ByteArray.empty)

def makeCertificateChain (certificates : Array ByteArray) :
    Except String Handshake.Message := do
  if certificates.isEmpty then
    throw "synthetic Certificate list must not be empty"
  let entries := certificates.foldl (fun result der =>
    result ++ vec24 der ++ vec16 ByteArray.empty) ByteArray.empty
  Handshake.frame Handshake.certificateType
    (vec8 ByteArray.empty ++ vec24 entries)

def makeCertificate (leaf : ByteArray) : Except String Handshake.Message :=
  makeCertificateChain #[leaf]

def makeCertificateVerify (algorithm : UInt16) (signature : ByteArray) :
    Except String Handshake.Message :=
  Handshake.frame Handshake.certificateVerifyType
    (u16 algorithm ++ vec16 signature)

def testHandshakeCodecs : IO Unit := do
  let config : Handshake.ClientHelloConfig := {
    random := bytes 32 0x11
    x25519PublicKey := bytes 32 0x22
    serverName := some "db.example.test"
  }
  let hello ← must (Handshake.encodeClientHello config) "ClientHello"
  expect (hello.msgType == Handshake.clientHelloType) "ClientHello type"
  expect (hello.encoded.extract 0 4 ==
    ByteArray.mk #[Handshake.clientHelloType] ++ u24 hello.body.size) "ClientHello frame"
  let decoded ← must (Handshake.decode hello.encoded) "ClientHello decode"
  expect (decoded == hello) "ClientHello exact encoded roundtrip"
  let parsed ← must (Handshake.parseClientHello hello) "parse default cipher offer"
  expect (parsed.cipherSuites == #[0x1303, 0x1301, 0x1302])
    "expected ChaCha20-Poly1305, AES-128-GCM and AES-256-GCM in ClientHello"
  expect ((← must (extractClientHelloKey hello) "parse ClientHello key") ==
    config.x25519PublicKey) "ClientHello x25519 key"

  let p256Private := bytes 32 0x23
  let some p256Public := HaclStar.P256.publicKey p256Private
    | throw (IO.userError "valid deterministic P-256 scalar was rejected")
  expect (p256Public.size == 65 && p256Public.get! 0 == 4)
    "P-256 public key is not SEC1 uncompressed"
  let dualHello ← must (Handshake.encodeClientHello {
    config with p256PublicKey := some p256Public
  }) "dual-share ClientHello"
  let groups ← must (extractClientHelloGroups dualHello) "dual supported_groups"
  expect (groups == #[.x25519, .secp256r1])
    "supported_groups must advertise x25519 then secp256r1"
  let shares ← must (extractClientHelloShares dualHello) "dual key_share"
  expect (shares.size == 2 &&
    shares[0]!.group == .x25519 &&
    shares[0]!.keyExchange == config.x25519PublicKey &&
    shares[1]!.group == .secp256r1 &&
    shares[1]!.keyExchange == p256Public)
    "key_share must encode x25519 then the SEC1 P-256 point"
  match Handshake.encodeClientHello {
      config with p256PublicKey := some (bytes 65 0x05)
    } with
  | .error _ => pure ()
  | .ok _ => throw (IO.userError "P-256 point without SEC1 0x04 prefix was accepted")

  match Handshake.encodeClientHello { config with random := bytes 31 0 } with
  | .error _ => pure ()
  | .ok _ => throw (IO.userError "short ClientHello random accepted")
  match Handshake.encodeLength8 256 with
  | .error _ => pure ()
  | .ok _ => throw (IO.userError "uint8 length overflow accepted")
  match Handshake.decode (ByteArray.mk #[Handshake.finishedType, 0, 0, 32, 1]) with
  | .error _ => pure ()
  | .ok _ => throw (IO.userError "truncated handshake frame accepted")
  match Handshake.decode (hello.encoded.push 0) with
  | .error _ => pure ()
  | .ok _ => throw (IO.userError "trailing handshake byte accepted")

  let serverPublic := bytes 32 0x44
  let serverHello ← must (makeServerHello (bytes 32 0x33) serverPublic) "make SH"
  let parsedServerHello ← must (Handshake.parseServerHello serverHello) "parse SH"
  expect (parsedServerHello.selectedGroup == .x25519 &&
    parsedServerHello.keyExchange == serverPublic) "ServerHello key extraction"
  let p256ServerHello ← must
    (makeServerHelloForGroup (bytes 32 0x34) p256Public .secp256r1)
    "make P-256 ServerHello"
  let parsedP256ServerHello ← must
    (Handshake.parseServerHello p256ServerHello) "parse P-256 ServerHello"
  expect (parsedP256ServerHello.selectedGroup == .secp256r1 &&
    parsedP256ServerHello.keyExchange == p256Public)
    "P-256 ServerHello key extraction"

  let cookie := bytes 8 0xab
  let hrr ← must (Handshake.encodeHelloRetryRequest config.legacySessionId
    (some .secp384r1) CipherSuite.aes256GcmSha384.code (some cookie)) "encode HRR"
  expect (Handshake.isHelloRetryRequest hrr && !Handshake.isHelloRetryRequest serverHello)
    "HelloRetryRequest random discriminator"
  expect (!(Handshake.parseServerHello hrr).isOk) "parsed HRR as a regular ServerHello"
  let retry ← must (Handshake.parseHelloRetryRequest hrr) "parse HRR"
  expect (retry.selectedGroup == some .secp384r1 && retry.cookie == some cookie &&
    retry.cipherSuite == CipherSuite.aes256GcmSha384.code && retry.encoded == hrr.encoded)
    "HelloRetryRequest fields"

  let ee ← must makeEncryptedExtensions "make EE"
  let _ ← must (Handshake.parseEncryptedExtensions ee) "parse EE"
  let cert ← must (makeCertificate (ByteArray.mk #[0x30, 0x01, 0x00])) "make cert"
  let parsedCert ← must (Handshake.parseCertificate cert) "parse cert"
  expect (parsedCert.leafDer == ByteArray.mk #[0x30, 0x01, 0x00]) "leaf DER"
  let cv ← must (makeCertificateVerify Handshake.ed25519 (bytes 64 0x5a)) "make CV"
  let parsedCv ← must (Handshake.parseCertificateVerify cv) "parse CV"
  expect (parsedCv.algorithm == Handshake.ed25519 &&
    parsedCv.signature == bytes 64 0x5a) "CertificateVerify structure"
  let forbiddenCv ← must
    (makeCertificateVerify Handshake.rsaPkcs1Sha256 (bytes 256 0x5a))
    "make forbidden PKCS#1 CV"
  let parsedForbiddenCv ← must
    (Handshake.parseCertificateVerify forbiddenCv)
    "structurally parse forbidden PKCS#1 CV"
  expect (parsedForbiddenCv.algorithm == Handshake.rsaPkcs1Sha256)
    "CertificateVerify parser changed the wire scheme"

  let finished ← must (Handshake.encodeFinished (bytes 32 0x77)) "encode Finished"
  let parsedFinished ← must (Handshake.parseFinished finished) "parse Finished"
  expect (parsedFinished.verifyData == bytes 32 0x77) "Finished verify_data"
  let shortFinished ← must (Handshake.frame Handshake.finishedType (bytes 31 0))
    "short Finished"
  match Handshake.parseFinished shortFinished with
  | .error _ => pure ()
  | .ok _ => throw (IO.userError "short Finished accepted")

  let ticketBody :=
    u32 60 ++ u32 0x12345678 ++ vec8 (ByteArray.mk #[1, 2]) ++
    vec16 (ByteArray.mk #[3, 4, 5]) ++ vec16 ByteArray.empty
  let ticket ← must (Handshake.frame Handshake.newSessionTicketType ticketBody) "make NST"
  let parsedTicket ← must (Handshake.parseNewSessionTicket ticket) "parse NST"
  expect (parsedTicket.ticketLifetime == 60 &&
    parsedTicket.ticket == ByteArray.mk #[3, 4, 5]) "NewSessionTicket structure"
  for request in [Handshake.KeyUpdateRequest.updateNotRequested,
      Handshake.KeyUpdateRequest.updateRequested] do
    let update ← must (Handshake.encodeKeyUpdate request) "encode KeyUpdate"
    let parsed ← must (Handshake.parseKeyUpdate update) "parse KeyUpdate"
    expect (parsed.request == request) "KeyUpdate roundtrip"

structure ClientDrive where
  state : Client.State
  wireBytes : ByteArray := ByteArray.empty
  plaintext : ByteArray := ByteArray.empty

def driveClientChunks (initial : Client.State) (wire : ByteArray) (chunkSize : Nat) :
    Except Client.Error ClientDrive := do
  let mut state := initial
  let mut outbound := ByteArray.empty
  let mut plaintext := ByteArray.empty
  let mut offset := 0
  let chunkSize := max chunkSize 1
  while offset < wire.size do
    let stop := min wire.size (offset + chunkSize)
    let output ← Client.feed state (wire.extract offset stop)
    state := output.state
    outbound := outbound ++ output.wireBytes
    plaintext := plaintext ++ output.plaintext
    offset := stop
  pure { state, wireBytes := outbound, plaintext }

def decodeRecords (wire : ByteArray) : IO (Array Record.RawRecord) := do
  let (decoder, records) ← must (({} : Record.Decoder).feed wire) "decode record stream"
  expect decoder.buffered.isEmpty "record stream ended with a partial record"
  pure records

def tlsFinishedVerifyData (hash : TLS13.KeySchedule.Hash)
    (trafficSecret transcript : ByteArray) : ByteArray :=
  let finishedKey := TLS13.KeySchedule.expandLabelFor hash trafficSecret "finished"
    ByteArray.empty hash.length
  hash.hmac finishedKey (hash.digest transcript)

structure CertificateVerifyVector where
  name : String
  certificatePath : String
  algorithm : UInt16
  group : Handshake.NamedGroup := .x25519
  suite : CipherSuite := .chacha20Poly1305Sha256
  legacySessionId : ByteArray := bytes 8 0xa5
  expectedTranscriptHashHex : String
  signatureHex : String

def rsaCertificateVerifyVector : CertificateVerifyVector := {
  name := "RSA-PSS-RSAE"
  certificatePath := "Test/Fixtures/TlsCertificateVerify/rsa.pem"
  algorithm := Handshake.rsaPssRsaeSha256
  expectedTranscriptHashHex :=
    "6ee4d5f61128c3da17fdd619782ba70b7a05f2a49d0fc46811403ba8ae2c887a"
  signatureHex :=
    "05c0d1a8f5888b9c85fbd5fc82afc20169443fac65b048ebb06d63d96acd4851" ++
    "3515de2a23ef10cd452bbdf533f8467fd16da8acb23b338abdd433dd0c1a872d" ++
    "7557ac893bb172eacb3b64307acbc387f73d36d34129dccc7d7a9b14e6328ca2" ++
    "bb85eaac575ad3260865144d8881a9976910fc38f873b0135e9db5afe5f0031b" ++
    "df8478f7d2dc8506f84199d8f5fcb7fd3eae0c2df38807612d3c3791f0772496" ++
    "cac22f731b3831f584b434f04c968b8161155e8b74759fc6a45180680860eb54" ++
    "9984052c3b0a28023fa59f996f30fab21e4b5b761004775b0b3553270736059c" ++
    "18e4b35886330881cf1f5b762e9cdff1ddf1beaca24191ded8a90e5f40a79a4a"
}

def p256CertificateVerifyVector : CertificateVerifyVector := {
  name := "ECDSA-P256"
  certificatePath := "Test/Fixtures/TlsCertificateVerify/p256.pem"
  algorithm := Handshake.ecdsaSecp256r1Sha256
  expectedTranscriptHashHex :=
    "f07991b1205b6d59c5ca0c248c53878fe5564c06f8d14f9a1ca1c1d60c5177d9"
  signatureHex :=
    "304502210092bc15d379a3c104fec4e725309834e8f0ba8a2178c65b36d2ce8a" ++
    "9e3fa392f902206e26d6ed37a347d1c42392ed6c7bb3bfc948831ac8094a8bed" ++
    "51bcca53dfbfb9"
}

def ed25519CertificateVerifyVector : CertificateVerifyVector := {
  name := "Ed25519"
  certificatePath := "Test/Fixtures/TlsCertificateVerify/ed25519.pem"
  algorithm := Handshake.ed25519
  expectedTranscriptHashHex :=
    "f30c2911864c90ffe2bb975220e680b1d9766df35c85a76329b72eca132d5e29"
  signatureHex :=
    "d53d12e9ca1ebade0b1130f35ff7535b863c0858abc2369b446a0e2e82dafdc1" ++
    "6c28b52ef4d6679ccf42125d418083d0be7833a645e8c2dc83a7fa1e539c6108"
}

def ed25519EmptySessionIdVector : CertificateVerifyVector :=
  { ed25519CertificateVerifyVector with
    name := "Ed25519-empty-session-id"
    legacySessionId := .empty
    expectedTranscriptHashHex :=
      "bbf0bac149953adcbcf59f979e52fd6e0e089c6f05446b722932a39fbbb69556"
    signatureHex :=
      "ce38b7657facd3fcb5a800c20d7693e6aaa2bd3e0b6a8b37ec605fa32e74ec67" ++
      "e914086549e28f432638de09c081037f89005b5d4ddd78f84c9add7b0eef4401"
  }

def ed25519P256KeyExchangeVector : CertificateVerifyVector :=
  { ed25519CertificateVerifyVector with
    name := "Ed25519-P256-key-exchange"
    group := .secp256r1
    suite := .aes128GcmSha256
    expectedTranscriptHashHex :=
      "88549441b4ba1b34d724449bc5eb153aa0856a6a1bcedf416bbe95db46fd2771"
    signatureHex :=
      "f921ed1615acd4c59a94de215e59da26bbfeda871c6a243d644a7f46fc8760e4" ++
      "d49a4698e01381d63beb7bc91cfe927712be326190b0c6e1165d5303a2a27206"
  }

def hybridVector : CertificateVerifyVector :=
  { ed25519CertificateVerifyVector with
    name := "Ed25519-X25519MLKEM768"
    group := .x25519mlkem768
    suite := .aes256GcmSha384
    expectedTranscriptHashHex :=
      "3ad35a3dfcee1576e2ef72d74e4f3aa67213dd0d4dadcf2b7a7f3ec2526ee05a" ++
      "4a6e5266072e65eaf953248ce5d7e745"
    signatureHex :=
      "f711aed48f7169aaaa62dda7235479fc1b533c1e57c29335308c2352e6574293" ++
      "646cd357904b6e1c0a2d6be56fe961e9396c1b4c4a152165af0aa22894f72c0c"
  }

def p384RetryVector : CertificateVerifyVector :=
  { ed25519CertificateVerifyVector with
    name := "Ed25519-P384-HRR"
    group := .secp384r1
    suite := .aes256GcmSha384
    expectedTranscriptHashHex :=
      "2c2b827fd07d1d81c7bc44fecf5bc492fd6e42b526f8fca986c55228d75c9212" ++
      "1a3f1d63a17c2bdcc51d42e54a0c2478"
    signatureHex :=
      "a82c37c6245c517538eb75fe5387e4ba4d7cda055827aedc60c8013ed540cc64" ++
      "ae05f6448cb37230e5fe10a8d24aa9f185038da6e07aa2c3d076f871d87a6c04"
  }

def p521RetryVector : CertificateVerifyVector :=
  { ed25519CertificateVerifyVector with
    name := "Ed25519-P521-HRR"
    group := .secp521r1
    suite := .aes128GcmSha256
    expectedTranscriptHashHex :=
      "6753b9bae8afe1731027fea0b208bbf5f93331dd169dce1cda9359ec7b3927f6"
    signatureHex :=
      "8bd28cdb9ee4308e9e504dab04cff17626b9c7265e352247464145342ed3baa3" ++
      "2498cea9901c60ec81f86f93fe67eacaec087e0a9089cdcdc0231e5462fb400b"
  }

inductive CertificateVerifyMode where
  | valid
  | tamperedSignature
  | scheme (algorithm : UInt16)
  | omitted

def readCertificateDER (path : String) : IO ByteArray := do
  let text ← IO.FS.readFile path
  let certificates ← must (TLS13.X509.Certificate.decodePEM text) path
  expect (certificates.size == 1) s!"{path}: expected exactly one certificate"
  pure certificates[0]!.encoded

def vectorSignature (vector : CertificateVerifyVector) : IO ByteArray := do
  let some signature := Pg.Crypto.ofHex? vector.signatureHex
    | throw (IO.userError s!"{vector.name}: malformed signature hex")
  expect (!signature.isEmpty) s!"{vector.name}: signature fixture is empty"
  pure signature

structure SyntheticPeer where
  selectedGroup : Handshake.NamedGroup
  initialState : Client.State
  serverHelloWire : ByteArray
  stateAfterServerHello : Client.State
  encryptedFlight : ByteArray
  clientHello : Handshake.Message
  serverHello : Handshake.Message
  encryptedExtensions : Handshake.Message
  certificate : Handshake.Message
  certificateVerify? : Option Handshake.Message
  serverFinished : Handshake.Message
  transcriptThroughServerFinished : ByteArray
  clientHandshakeKeys : Record.TrafficKeys
  serverHandshakeKeys : Record.TrafficKeys
  clientApplicationKeys : Record.TrafficKeys
  serverApplicationKeys : Record.TrafficKeys
  leafCertificate : ByteArray

def initialGroups : Array Handshake.NamedGroup := #[.x25519mlkem768, .x25519, .secp256r1]

/-- Ask for a deferred NIST share and independently rebuild the RFC 8446 §4.4.1
transcript. The compatibility CCS precedes CH2, so it must not recur at Finished. -/
def retryClient (state : Client.State) (first : Handshake.ClientHello)
    (group : Handshake.NamedGroup) (suite : CipherSuite) (chunkSize : Nat) :
    IO (Client.State × Handshake.ClientHello × ByteArray) := do
  let cookie := bytes 8 0xab
  let retry ← must (Handshake.encodeHelloRetryRequest first.legacySessionId
    (some group) suite.code (some cookie)) "make HRR"
  let wire ← must (Record.encodePlaintext .handshake retry.encoded) "frame HRR"
  let second ← must (driveClientChunks state wire chunkSize) "feed HRR"
  expect (second.state.phase == .waitingRetryServerHello &&
    second.state.readKeys?.isNone && second.state.writeKeys?.isNone)
    "HRR installed traffic keys"
  let records ← decodeRecords second.wireBytes
  expect (records.map (·.contentType) == #[.changeCipherSpec, .handshake] &&
    records[0]!.fragment == ByteArray.mk #[1]) "expected CCS before second ClientHello"
  let message ← must (Handshake.decode records[1]!.fragment) "decode second ClientHello"
  let hello ← must (Handshake.parseClientHello message) "parse second ClientHello"
  expect (hello.keyShareGroupIds == #[group.toUInt16] && hello.cookie == some cookie &&
    hello.supportedGroups == first.supportedGroups && hello.cipherSuites == first.cipherSuites &&
    hello.random == first.random && hello.legacySessionId == first.legacySessionId &&
    hello.serverName == first.serverName) "unexpected second ClientHello"
  let messageHash := ByteArray.mk #[254] ++ vec24 (suite.hash.digest first.encoded)
  let transcript := messageHash ++ retry.encoded ++ hello.encoded
  expect (second.state.transcript == transcript) "retry transcript mismatch"
  pure (second.state, hello, transcript)

def serverNistExchange (curve : HaclStar.ECDSA.Curve) (peerKey : ByteArray) :
    IO (ByteArray × ByteArray) := do
  let privateKey := (bytes (curve.scalarBytes - 1) 0).push 0x4b
  let some publicKey := HaclStar.ECDSA.publicKey curve privateKey
    | throw (IO.userError "synthetic server NIST scalar rejected")
  let some secret := HaclStar.ECDH.ecdh curve privateKey peerKey
    | throw (IO.userError "synthetic server NIST ECDH failed")
  pure (publicKey, secret)

def serverExchange (share : Handshake.ClientKeyShare) : IO (ByteArray × ByteArray) := do
  let scalar := bytes 32 0x39
  match share.group with
  | .x25519 =>
    let some secret := HaclStar.X25519.ecdh scalar share.keyExchange
      | throw (IO.userError "synthetic server X25519 failed")
    pure (HaclStar.X25519.base scalar, secret)
  | .x25519mlkem768 =>
    let some exchange := Hybrid.encapsulate .native scalar (bytes 32 0x5d) share.keyExchange
      | throw (IO.userError "synthetic server X25519MLKEM768 failed")
    pure exchange
  | .secp256r1 => serverNistExchange .p256 share.keyExchange
  | .secp384r1 => serverNistExchange .p384 share.keyExchange
  | .secp521r1 => serverNistExchange .p521 share.keyExchange

def prepareSyntheticPeer (chunkSize : Nat) (badFinished : Bool := false)
    (certificateVerifyVector : CertificateVerifyVector :=
      ed25519CertificateVerifyVector)
    (certificateVerifyMode : CertificateVerifyMode := .valid) :
    IO SyntheticPeer := do
  let selectedGroup := certificateVerifyVector.group
  let suite := certificateVerifyVector.suite
  let hash := suite.hash
  let legacySessionId := certificateVerifyVector.legacySessionId
  let clientPrivate := bytes 32 0x17
  let clientP256Private := bytes 32 0x23
  let started ← must (Client.start {
    clientRandom := bytes 32 0x21
    x25519Private := clientPrivate
    p256Private := some clientP256Private
    p384Private := some (bytes 48 0x24)
    p521Private := some ((bytes 65 0).push 0x25)
    mlkemSeed := some (bytes 64 0x26)
    initialKeyShareGroups := some initialGroups
    legacySessionId
    serverName := some "db.example.test"
  }) "start TLS client"
  let clientRecord ← decodeSingleRecord started.wireBytes
  expect (clientRecord.contentType == .handshake) "initial ClientHello record"
  let clientHello ← must (Handshake.decode clientRecord.fragment) "decode emitted ClientHello"
  let first ← must (Handshake.parseClientHello clientHello) "parse emitted ClientHello"
  let some p256Public := HaclStar.P256.publicKey clientP256Private
    | throw (IO.userError "synthetic client P-256 scalar rejected")
  expect (first.cipherSuites == CipherSuite.all.toArray.map CipherSuite.code &&
    first.supportedGroups == initialGroups ++ #[.secp384r1, .secp521r1] &&
    first.keyShares.map (·.group) == initialGroups &&
    first.keyShares[1]!.keyExchange == HaclStar.X25519.base clientPrivate &&
    first.keyShares[2]!.keyExchange == p256Public) "unexpected initial TLS offer"
  let (initialState, offer, prior) ←
    if initialGroups.contains selectedGroup then
      pure (started.state, first, first.encoded)
    else
      retryClient started.state first selectedGroup suite chunkSize
  let some selectedClientShare := offer.keyShares.find? (·.group == selectedGroup)
    | throw (IO.userError s!"ClientHello omitted {repr selectedGroup} key share")
  let (serverPublic, sharedSecret) ← serverExchange selectedClientShare
  let serverHello ← must
    (Handshake.encodeServerHello (bytes 32 0x31) legacySessionId selectedGroup
      serverPublic suite.code) "make ServerHello"
  let serverHelloWire ← must
    (Record.encodePlaintext .handshake serverHello.encoded) "frame ServerHello record"
  let afterServerHello ← must
    (driveClientChunks initialState serverHelloWire chunkSize) "feed ServerHello"
  expect (afterServerHello.state.phase == .waitingEncryptedExtensions)
    "client did not install handshake keys after ServerHello"
  expect (afterServerHello.wireBytes.isEmpty && afterServerHello.plaintext.isEmpty)
    "ServerHello produced output"

  let emptyHash := hash.digest ByteArray.empty
  let earlySecret := TLS13.KeySchedule.earlySecretFor hash
  let handshakeSecret :=
    TLS13.KeySchedule.handshakeSecretFor hash earlySecret sharedSecret emptyHash
  let helloTranscript := prior ++ serverHello.encoded
  let helloHash := hash.digest helloTranscript
  let clientHandshakeSecret :=
    TLS13.KeySchedule.deriveSecretFor hash handshakeSecret "c hs traffic" helloHash
  let serverHandshakeSecret :=
    TLS13.KeySchedule.deriveSecretFor hash handshakeSecret "s hs traffic" helloHash
  let clientHandshakeKeys ← must
    (Record.deriveTrafficKeys clientHandshakeSecret suite) "client handshake keys"
  let serverHandshakeKeys ← must
    (Record.deriveTrafficKeys serverHandshakeSecret suite) "server handshake keys"

  let encryptedExtensions ← must makeEncryptedExtensions "make EncryptedExtensions"
  let leafCertificate ← readCertificateDER certificateVerifyVector.certificatePath
  let certificate ← must (makeCertificate leafCertificate) "make Certificate"
  let transcriptThroughCertificate :=
    helloTranscript ++ encryptedExtensions.encoded ++ certificate.encoded
  let transcriptHash := hash.digest transcriptThroughCertificate
  expect
    (Pg.Crypto.toHexLower transcriptHash ==
      certificateVerifyVector.expectedTranscriptHashHex)
    s!"{certificateVerifyVector.name}: synthetic transcript changed"
  let fixtureSignature ← vectorSignature certificateVerifyVector
  let signature :=
    match certificateVerifyMode with
    | .tamperedSignature =>
      fixtureSignature.set! (fixtureSignature.size / 2)
        (fixtureSignature.get! (fixtureSignature.size / 2) ^^^ 0x01)
    | _ => fixtureSignature
  let algorithm :=
    match certificateVerifyMode with
    | .scheme algorithm => algorithm
    | _ => certificateVerifyVector.algorithm
  let certificateVerify? ←
    match certificateVerifyMode with
    | .omitted => pure none
    | _ =>
      some <$> must (makeCertificateVerify algorithm signature)
        "make CertificateVerify"
  let beforeServerFinished :=
    match certificateVerify? with
    | some certificateVerify =>
      transcriptThroughCertificate ++ certificateVerify.encoded
    | none => transcriptThroughCertificate
  let correctVerifyData :=
    tlsFinishedVerifyData hash serverHandshakeSecret beforeServerFinished
  let verifyData :=
    if badFinished then
      correctVerifyData.set! 0 (correctVerifyData.get! 0 ^^^ 1)
    else
      correctVerifyData
  let serverFinished ← must (Handshake.encodeFinished verifyData hash) "make server Finished"
  let transcriptThroughServerFinished := beforeServerFinished ++ serverFinished.encoded
  let protectedHandshake :=
    encryptedExtensions.encoded ++ certificate.encoded ++
      (certificateVerify?.map (·.encoded)).getD ByteArray.empty ++
      serverFinished.encoded
  -- Coalesce all four encrypted handshake messages in one record. A dummy
  -- server CCS immediately before it exercises compatibility mode as well.
  let (_, protectedWire) ← must
    (Record.seal serverHandshakeKeys .handshake protectedHandshake)
    "seal synthetic server flight"
  let ccs ← must
    (Record.encodePlaintext .changeCipherSpec (ByteArray.mk #[1])) "server CCS"
  let encryptedFlight := ccs ++ protectedWire

  let masterSecret := TLS13.KeySchedule.masterSecretFor hash handshakeSecret emptyHash
  let applicationHash := hash.digest transcriptThroughServerFinished
  let clientApplicationSecret :=
    TLS13.KeySchedule.deriveSecretFor hash masterSecret "c ap traffic" applicationHash
  let serverApplicationSecret :=
    TLS13.KeySchedule.deriveSecretFor hash masterSecret "s ap traffic" applicationHash
  let clientApplicationKeys ← must
    (Record.deriveTrafficKeys clientApplicationSecret suite) "client application keys"
  let serverApplicationKeys ← must
    (Record.deriveTrafficKeys serverApplicationSecret suite) "server application keys"

  pure {
    selectedGroup
    initialState
    serverHelloWire
    stateAfterServerHello := afterServerHello.state
    encryptedFlight
    clientHello
    serverHello
    encryptedExtensions
    certificate
    certificateVerify?
    serverFinished
    transcriptThroughServerFinished
    clientHandshakeKeys
    serverHandshakeKeys
    clientApplicationKeys
    serverApplicationKeys
    leafCertificate
  }

def completeSyntheticHandshake (chunkSize : Nat)
    (certificateVerifyVector : CertificateVerifyVector :=
      ed25519CertificateVerifyVector) :
    IO (SyntheticPeer × Client.State) := do
  let peer ← prepareSyntheticPeer chunkSize false certificateVerifyVector
  let suite := certificateVerifyVector.suite
  let connected ← must
    (driveClientChunks peer.stateAfterServerHello peer.encryptedFlight chunkSize)
    s!"feed encrypted server flight/{chunkSize}"
  expect connected.state.connected s!"client did not connect under {chunkSize}-byte fragmentation"
  expect (connected.state.suite == suite) "negotiated cipher suite"
  expect connected.plaintext.isEmpty "handshake surfaced application plaintext"
  expect (connected.state.leafCertificate? == some peer.leafCertificate)
    "client did not retain the leaf certificate"
  expect (connected.state.peerCertificates.size == 1 &&
    connected.state.peerCertificates[0]!.encoded == peer.leafCertificate)
    "client did not retain the strict-parsed Certificate list"

  let clientRecords ← decodeRecords connected.wireBytes
  let encryptedFinished ←
    if certificateVerifyVector.legacySessionId.isEmpty ||
        peer.initialState.hrrCipherSuite?.isSome then do
      expect (clientRecords.size == 1) "expected Finished without a compatibility CCS"
      pure clientRecords[0]!
    else do
      expect (clientRecords.size == 2) "compatibility client flight should contain CCS + Finished"
      expect (clientRecords[0]!.contentType == .changeCipherSpec &&
        clientRecords[0]!.fragment == ByteArray.mk #[1]) "client compatibility CCS"
      pure clientRecords[1]!
  expect (encryptedFinished.contentType == .applicationData)
    "client Finished was not protected"
  let (_, finishedPlaintext) ← must
    (Record.open peer.clientHandshakeKeys encryptedFinished) "decrypt client Finished"
  expect (finishedPlaintext.contentType == .handshake) "client Finished inner type"
  let finishedMessage ← must
    (Handshake.decode finishedPlaintext.fragment) "decode client Finished"
  let finished ← must (Handshake.parseFinished finishedMessage suite.hash) "parse client Finished"
  let expectedVerifyData :=
    tlsFinishedVerifyData suite.hash peer.clientHandshakeKeys.secret
      peer.transcriptThroughServerFinished
  expect (finished.verifyData == expectedVerifyData) "client Finished verify_data"
  expect (connected.state.transcript.isEmpty &&
    connected.state.x25519Private.isEmpty &&
    connected.state.p256Private.isNone &&
    connected.state.p384Private.isNone &&
    connected.state.p521Private.isNone &&
    connected.state.mlkemKeys.isNone &&
    connected.state.initialHello?.isNone &&
    connected.state.hrrCipherSuite?.isNone &&
    connected.state.hrrSelectedGroup?.isNone &&
    connected.state.leafPublicKey?.isNone &&
    connected.state.handshakeSecret?.isNone &&
    connected.state.clientHandshakeTrafficSecret?.isNone &&
    connected.state.serverHandshakeTrafficSecret?.isNone)
    "client retained obsolete handshake secrets"
  pure (peer, connected.state)

def testSyntheticHandshake : IO Unit := do
  -- The server flight is record-coalesced internally, then each complete
  -- exchange is driven under hostile TCP fragmentation.
  for chunkSize in [1, 3, 7, 65536] do
    discard <| completeSyntheticHandshake chunkSize
  -- Zero-length session IDs deliberately opt out of compatibility CCS.
  discard <| completeSyntheticHandshake 5 ed25519EmptySessionIdVector
  for vector in [hybridVector, p384RetryVector, p521RetryVector] do
    let (peer, state) ← completeSyntheticHandshake 7 vector
    let payload := vector.name.toUTF8
    let sent ← must (Client.sealApplication state payload) "seal after handshake"
    let record ← decodeSingleRecord sent.wireBytes
    let (_, opened) ← must (Record.open peer.clientApplicationKeys record)
      s!"{vector.name}: decrypt application data"
    expect (opened.contentType == .applicationData && opened.fragment == payload)
      s!"{vector.name}: application traffic keys disagree"

  let badPeer ← prepareSyntheticPeer 3 true
  match driveClientChunks badPeer.stateAfterServerHello badPeer.encryptedFlight 3 with
  | .error .finishedMismatch => pure ()
  | .error error => throw (IO.userError s!"bad Finished: unexpected error {error}")
  | .ok _ => throw (IO.userError "bad server Finished was accepted")

def testCertificateVerify : IO Unit := do
  -- Each captured OpenSSL signature covers the deterministic raw synthetic
  -- transcript through Certificate. Completion proves the engine dispatches
  -- on the wire scheme and the leaf SPKI for all three supported key types.
  for vector in [
      rsaCertificateVerifyVector,
      p256CertificateVerifyVector,
      ed25519CertificateVerifyVector
    ] do
    let (_, connected) ← completeSyntheticHandshake 3 vector
    expect connected.connected s!"{vector.name}: CertificateVerify handshake"

  let tampered ← prepareSyntheticPeer 3 false
    ed25519CertificateVerifyVector .tamperedSignature
  match driveClientChunks tampered.stateAfterServerHello tampered.encryptedFlight 3 with
  | .error .certificateVerifyFailed => pure ()
  | .error error =>
    throw (IO.userError s!"tampered CertificateVerify: unexpected error {error}")
  | .ok _ => throw (IO.userError "tampered CertificateVerify was accepted")
  let coalescedFailure ←
    match Client.feedWithFailure tampered.initialState
        (tampered.serverHelloWire ++ tampered.encryptedFlight) with
    | .error failure =>
      match failure.error with
      | .certificateVerifyFailed => pure failure
      | error =>
        throw (IO.userError
          s!"coalesced tampered CertificateVerify: unexpected error {error}")
    | .ok _ =>
      throw (IO.userError
        "coalesced ServerHello/tampered CertificateVerify was accepted")
  expect coalescedFailure.state.writeKeys?.isSome
    "coalesced CertificateVerify failure lost handshake write keys"
  expect
    (Client.Error.fatalAlertDescription? .certificateVerifyFailed == some 51)
    "CertificateVerify failure did not map to decrypt_error"
  let fatalAlert ← must
    (Client.sealFatalAlert coalescedFailure.state 51)
    "seal CertificateVerify decrypt_error"
  let fatalRecords ← decodeRecords fatalAlert.wireBytes
  expect (fatalRecords.size == 1) "fatal alert record count"
  let (_, fatalPlaintext) ← must
    (Record.open tampered.clientHandshakeKeys fatalRecords[0]!)
    "open CertificateVerify decrypt_error"
  expect (fatalPlaintext.contentType == .alert &&
    fatalPlaintext.fragment == ByteArray.mk #[2, 51])
    "CertificateVerify failure alert payload"

  let mismatch ← prepareSyntheticPeer 3 false
    ed25519CertificateVerifyVector
    (.scheme Handshake.ecdsaSecp256r1Sha256)
  match driveClientChunks mismatch.stateAfterServerHello mismatch.encryptedFlight 3 with
  | .error (.certificateVerifySchemeMismatch algorithm) =>
    expect (algorithm == Handshake.ecdsaSecp256r1Sha256)
      "scheme/key mismatch reported the wrong algorithm"
  | .error error =>
    throw (IO.userError s!"scheme/key mismatch: unexpected error {error}")
  | .ok _ => throw (IO.userError "CertificateVerify scheme/key mismatch was accepted")
  expect
    (Client.Error.fatalAlertDescription?
      (.certificateVerifySchemeMismatch Handshake.ecdsaSecp256r1Sha256) ==
        some 47)
    "CertificateVerify scheme mismatch did not map to illegal_parameter"

  let forbidden ← prepareSyntheticPeer 3 false
    rsaCertificateVerifyVector (.scheme Handshake.rsaPkcs1Sha256)
  match driveClientChunks forbidden.stateAfterServerHello forbidden.encryptedFlight 3 with
  | .error (.certificateVerifySchemeMismatch algorithm) =>
    expect (algorithm == Handshake.rsaPkcs1Sha256)
      "PKCS#1 CertificateVerify reported the wrong algorithm"
  | .error error =>
    throw (IO.userError s!"PKCS#1 CertificateVerify: unexpected error {error}")
  | .ok _ => throw (IO.userError "TLS 1.3 PKCS#1 CertificateVerify was accepted")

  let omitted ← prepareSyntheticPeer 3 false
    ed25519CertificateVerifyVector .omitted
  match driveClientChunks omitted.stateAfterServerHello omitted.encryptedFlight 3 with
  | .error (.unexpectedHandshake .waitingCertificateVerify actual) =>
    expect (actual == Handshake.finishedType)
      "missing CertificateVerify reported the wrong next message"
  | .error error =>
    throw (IO.userError s!"missing CertificateVerify: unexpected error {error}")
  | .ok _ => throw (IO.userError "missing CertificateVerify was accepted")
  expect
    (Client.Error.fatalAlertDescription?
      (.unexpectedHandshake .waitingCertificateVerify Handshake.finishedType) ==
        some 10)
    "missing CertificateVerify did not map to unexpected_message"

def testCertificateListRetention : IO Unit := do
  let peer ← prepareSyntheticPeer 3
  let certificate ← must
    (makeCertificateChain #[peer.leafCertificate, peer.leafCertificate])
    "make two-entry Certificate"
  let (_, wire) ← must
    (Record.seal peer.serverHandshakeKeys .handshake
      (peer.encryptedExtensions.encoded ++ certificate.encoded))
    "seal two-entry Certificate flight"
  let waiting ← must
    (driveClientChunks peer.stateAfterServerHello wire 2)
    "feed two-entry Certificate flight"
  expect (waiting.state.phase == .waitingCertificateVerify &&
    waiting.state.peerCertificates.size == 2 &&
    waiting.state.peerCertificates[0]!.encoded == peer.leafCertificate &&
    waiting.state.peerCertificates[1]!.encoded == peer.leafCertificate)
    "client did not strict-parse and retain every Certificate-list entry"

  let malformedCertificate ← must
    (makeCertificateChain #[
      peer.leafCertificate,
      ByteArray.mk #[0x30, 0x01, 0x00]
    ])
    "make malformed-intermediate Certificate"
  let (_, malformedWire) ← must
    (Record.seal peer.serverHandshakeKeys .handshake
      (peer.encryptedExtensions.encoded ++ malformedCertificate.encoded))
    "seal malformed-intermediate Certificate flight"
  match driveClientChunks peer.stateAfterServerHello malformedWire 2 with
  | .error (.badCertificate _) => pure ()
  | .error error =>
    throw (IO.userError s!"malformed intermediate: unexpected error {error}")
  | .ok _ =>
    throw (IO.userError "malformed intermediate certificate was retained")

def testP256Client : IO Unit := do
  let (peer, connectedState) ← completeSyntheticHandshake 3 ed25519P256KeyExchangeVector
  expect (peer.selectedGroup == .secp256r1 && connectedState.connected)
    "P-256 synthetic handshake did not connect"
  let payload := "P-256 application traffic".toUTF8
  let (_, wire) ← must
    (Record.seal peer.serverApplicationKeys .applicationData payload)
    "seal P-256 server application data"
  let received ← must (driveClientChunks connectedState wire 1)
    "feed P-256 application data"
  expect (received.plaintext == payload)
    "P-256 application traffic keys disagree"

  -- The SEC1 shape is valid, so the handshake codec accepts it; (0,0) is not
  -- on P-256, and the ECDH primitive must reject it before any key is derived.
  let sessionId := bytes 8 0xb6
  let clientStarted ← must (Client.start {
    clientRandom := bytes 32 0x61
    x25519Private := bytes 32 0x17
    p256Private := some (bytes 32 0x23)
    legacySessionId := sessionId
  }) "start bad-point P-256 client"
  let invalidPoint := (ByteArray.empty.push 4) ++ bytes 64 0
  let invalidHello ← must
    (makeServerHelloForGroup (bytes 32 0x62) invalidPoint .secp256r1 sessionId)
    "make off-curve P-256 ServerHello"
  let parsedInvalid ← must (Handshake.parseServerHello invalidHello)
    "structurally parse off-curve P-256 ServerHello"
  expect (parsedInvalid.selectedGroup == .secp256r1)
    "off-curve fixture did not select P-256"
  let invalidWire ← must
    (Record.encodePlaintext .handshake invalidHello.encoded)
    "frame off-curve P-256 ServerHello"
  match Client.feed clientStarted.state invalidWire with
  | .error .keyExchangeFailed => pure ()
  | .error error =>
    throw (IO.userError s!"off-curve P-256 point: unexpected error {error}")
  | .ok _ => throw (IO.userError "off-curve P-256 ServerHello was accepted")

def testApplicationAndPostHandshake : IO Unit := do
  let (peer, connectedState) ← completeSyntheticHandshake 3

  let serverPayload := "server application bytes".toUTF8
  let (serverKeys, serverWire) ← must
    (Record.seal peer.serverApplicationKeys .applicationData serverPayload)
    "seal server application data"
  let received ← must (driveClientChunks connectedState serverWire 2)
    "feed server application data"
  expect (received.plaintext == serverPayload && received.wireBytes.isEmpty)
    "server application roundtrip"

  let clientPayload := "client application bytes".toUTF8
  let sent ← must (Client.sealApplication received.state clientPayload)
    "seal client application data"
  let sentRecords ← decodeRecords sent.wireBytes
  expect (sentRecords.size == 1) "small client write record count"
  let (peerClientReadKeys, clientPlaintext) ← must
    (Record.open peer.clientApplicationKeys sentRecords[0]!)
    "open client application data"
  expect (clientPlaintext.contentType == .applicationData &&
    clientPlaintext.fragment == clientPayload) "client application roundtrip"

  let expectedLargeChunks := #[
    bytes Record.maxPlaintextLength 0x41,
    bytes Record.maxPlaintextLength 0x42,
    ByteArray.mk #[0x43]
  ]
  let largePayload := expectedLargeChunks.foldl (· ++ ·) ByteArray.empty
  let largeSent ← must (Client.sealApplication sent.state largePayload)
    "seal split client application data"
  let largeRecords ← decodeRecords largeSent.wireBytes
  expect (largeRecords.size == 3)
    s!"32769-byte client write produced {largeRecords.size} records, expected 3"
  let mut peerClientReadKeys := peerClientReadKeys
  let mut openedLarge := ByteArray.empty
  for i in [0:largeRecords.size] do
    let (nextKeys, plaintext) ← must
      (Record.open peerClientReadKeys largeRecords[i]!)
      s!"open split client application record {i}"
    peerClientReadKeys := nextKeys
    expect (plaintext.contentType == .applicationData &&
      plaintext.fragment == expectedLargeChunks[i]!)
      s!"split client application record {i} length/order"
    openedLarge := openedLarge ++ plaintext.fragment
  expect (openedLarge == largePayload)
    "split client application records did not decrypt in order"

  let ticketBody :=
    u32 120 ++ u32 0x87654321 ++ vec8 (ByteArray.mk #[9]) ++
    vec16 (ByteArray.mk #[8, 7, 6]) ++ vec16 ByteArray.empty
  let ticket ← must
    (Handshake.frame Handshake.newSessionTicketType ticketBody) "post-handshake NST"
  let (serverKeys, ticketWire) ← must
    (Record.seal serverKeys .handshake ticket.encoded) "seal NST"
  let afterTicket ← must (driveClientChunks largeSent.state ticketWire 4) "feed NST"
  expect (afterTicket.state.connected && afterTicket.plaintext.isEmpty &&
    afterTicket.wireBytes.isEmpty) "NewSessionTicket handling"

  let keyUpdate ← must
    (Handshake.encodeKeyUpdate .updateRequested) "server KeyUpdate"
  let (oldServerKeys, updateWire) ← must
    (Record.seal serverKeys .handshake keyUpdate.encoded) "seal KeyUpdate"
  let updatedServerKeys ← must oldServerKeys.update "update server write keys"
  let afterUpdate ← must
    (driveClientChunks afterTicket.state updateWire 1) "feed KeyUpdate"
  expect (!afterUpdate.wireBytes.isEmpty && afterUpdate.plaintext.isEmpty)
    "requested KeyUpdate did not produce a response"
  let updateResponseRecords ← decodeRecords afterUpdate.wireBytes
  expect (updateResponseRecords.size == 1) "KeyUpdate response record count"
  let (oldPeerClientReadKeys, updatePlaintext) ← must
    (Record.open peerClientReadKeys updateResponseRecords[0]!)
    "open KeyUpdate response"
  expect (updatePlaintext.contentType == .handshake) "KeyUpdate response inner type"
  let updateResponse ← must
    (Handshake.decode updatePlaintext.fragment) "decode KeyUpdate response"
  let parsedUpdate ← must
    (Handshake.parseKeyUpdate updateResponse) "parse KeyUpdate response"
  expect (parsedUpdate.request == .updateNotRequested) "KeyUpdate response value"
  let updatedPeerClientReadKeys ← must oldPeerClientReadKeys.update
    "update peer client-read keys"

  let closeAlert := ByteArray.mk #[1, 0]
  let (_, closeWire) ← must
    (Record.seal updatedServerKeys .alert closeAlert) "seal peer close_notify"
  let peerClosed ← must (driveClientChunks afterUpdate.state closeWire 2) "feed close_notify"
  expect (peerClosed.state.peerClosed && !peerClosed.state.localClosed &&
    peerClosed.wireBytes.isEmpty)
    "peer close_notify did not preserve the local write direction"
  let closed ← must (Client.closeNotify peerClosed.state) "reciprocate close_notify"
  expect closed.state.closed "explicit close_notify did not close both directions"
  let closeResponseRecords ← decodeRecords closed.wireBytes
  expect (closeResponseRecords.size == 1) "close_notify response record count"
  let (_, closePlaintext) ← must
    (Record.open updatedPeerClientReadKeys closeResponseRecords[0]!)
    "open close_notify response"
  expect (closePlaintext.contentType == .alert &&
    closePlaintext.fragment == closeAlert) "close_notify response"
  let repeated ← must (Client.closeNotify closed.state) "repeat close_notify"
  expect repeated.wireBytes.isEmpty "repeated close_notify was not idempotent"

def main : IO Unit := do
  testRecordFraming
  testRecordProtection
  testRecordLimits
  testHandshakeCodecs
  testSyntheticHandshake
  testCertificateVerify
  testCertificateListRetention
  testP256Client
  testApplicationAndPostHandshake
  IO.println "all TLS record/handshake/client assertions passed"
