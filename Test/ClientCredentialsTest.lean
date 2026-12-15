module

import Pg.Tls.ClientCredentials

open Pg Pg.Tls.ClientCredentials

private def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private def expectSelection (result : Except String (Option Selection))
    (certSource : Source) (certPath : System.FilePath)
    (keySource : Source) (keyPath : System.FilePath) : IO Unit := do
  let some sel ← IO.ofExcept result
    | throw (IO.userError "expected client credentials")
  check (sel.certSource == certSource && sel.certPath == certPath)
    s!"wrong client certificate source or path for {certPath}"
  check (sel.keySource == keySource && sel.keyPath == keyPath)
    s!"wrong private key source or path for {keyPath}"

private def reject (result : Except String (Option Selection)) (reason : String) : IO Unit := do
  let .error message := result | throw (IO.userError s!"expected rejection for {reason}")
  check (message.contains reason) s!"expected {reason}, got {message}"

private def testSelection : IO Unit := do
  let cert : System.FilePath := "client.crt"
  let key : System.FilePath := "client.key"
  let envCert : System.FilePath := "env.crt"
  let envKey : System.FilePath := "env.key"
  let home : System.FilePath := "/home/test"
  let defaultCert := home / ".postgresql" / "postgresql.crt"
  let defaultKey := home / ".postgresql" / "postgresql.key"
  expectSelection (select .verifyFull (some cert) (some key) (some envCert) (some envKey)
    (some home) true true) .configured cert .configured key
  expectSelection (select .verifyFull (some cert) (some key) (some "") (some "") none false false)
    .configured cert .configured key
  expectSelection (select .verifyFull (some cert) none (some "") (some envKey) none false false)
    .configured cert .environment envKey
  expectSelection (select .verifyFull none (some key) (some envCert) (some "") none false false)
    .environment envCert .configured key
  expectSelection (select .verifyFull none none (some envCert) (some envKey)
    (some home) true true) .environment envCert .environment envKey
  expectSelection (select .verifyFull (some cert) none none (some envKey) none false false)
    .configured cert .environment envKey
  expectSelection (select .verifyFull none (some key) none none (some home) true false)
    .default defaultCert .configured key
  expectSelection (select .verifyFull none none none none (some home) true true)
    .default defaultCert .default defaultKey
  expectSelection (select .verifyFull none none (some envCert) none (some home) true true)
    .environment envCert .default defaultKey
  check (← IO.ofExcept (select .verifyFull none none none none (some home) false true)).isNone
    "an orphaned default key enabled mTLS"
  check (← IO.ofExcept (select .verifyFull none none none none none false false)).isNone
    "missing HOME should allow server-only authentication"
  reject (select .verifyFull none (some key) none none (some home) false true)
    "sslkey was specified without a client certificate"
  reject (select .verifyFull none none none (some envKey) none false false)
    "sslkey was specified without a client certificate"
  reject (select .verifyFull (some cert) none none none (some home) true false)
    defaultKey.toString
  reject (select .verifyFull (some cert) none none none none false false) "HOME"
  reject (select .verifyFull (some "") none (some envCert) none (some home) true true)
    "certificate path must not be empty"
  reject (select .verifyFull none (some "") none (some envKey) (some home) true true)
    "private key path must not be empty"
  reject (select .verifyFull none none (some "") none (some home) true true)
    "certificate path must not be empty"
  reject (select .verifyFull none none none (some "") (some home) true true)
    "private key path must not be empty"
  for mode in [SslMode.disable, .allow, .prefer, .require, .verifyCa] do
    check (← IO.ofExcept (select mode none none none none (some home) true true)).isNone
      "weak mode used default client credentials"
    let reason := "TLS client certificate authentication requires sslmode=verify-full"
    reject (select mode (some cert) none none none (some home) true true) reason
    reject (select mode none (some key) none none (some home) true true) reason
    reject (select mode none none (some envCert) none (some home) true true) reason
    reject (select mode none none none (some envKey) (some home) true true) reason

-- Within all three fixtures' validity windows (2030-01-01 UTC).
private def now : Int := 1893456000

private def expectIdentity (cert : Option System.FilePath) (key : System.FilePath)
    (family : String) : IO Unit := do
  let some loaded ← loadForConnection .verifyFull cert (some key) now
    | throw (IO.userError s!"no {family} identity")
  check (loaded.identity.signingKey.name == family &&
    loaded.identity.certificateChain.size == 1 && loaded.identity.purpose == .clientAuth)
    s!"incorrect {family} client identity"
  check (loaded.selection.keySource == .configured &&
    loaded.selection.certSource == if cert.isSome then .configured else .environment)
    s!"incorrect {family} source precedence"
  let entropy ← signingEntropy loaded.identity
  match loaded.identity.signingKey with
  | .rsa material =>
    check (material.n.size == 256 && entropy.nonce.map (·.size) == some 64 &&
      entropy.blind.map (·.size) == some 256) "missing RSA-PSS entropy or blinding"
  | _ => check (entropy.nonce.isNone && entropy.blind.isNone) "unexpected signing entropy"

private def rejectIdentity (cert key : System.FilePath) (reason : String)
    (time : Int := now) : IO Unit := do
  try
    let _ ← loadForConnection .verifyFull (some cert) (some key) time
  catch error =>
    check (error.toString.contains reason) s!"expected {reason}, got {error}"
    return
  throw (IO.userError s!"accepted invalid identity, expected {reason}")

private def testLoading (fixtures : System.FilePath) : IO Unit := do
  let idDir := fixtures / "Identity"
  let cert := idDir / "client.pem"
  let key := idDir / "client-key.pem"
  let otherKey := idDir / "server-key.pem"
  let some env ← resolve .verifyFull
    | throw (IO.userError "missing environment credentials")
  check (env.certSource == .environment && env.keySource == .environment &&
    env.keyPath.toString == "missing-env.key") "PGSSLCERT/PGSSLKEY resolution failed"
  expectIdentity (some cert) key "Ed25519"
  -- The P-256 cert is provided by PGSSLCERT. sslkey overrides PGSSLKEY.
  expectIdentity none (fixtures / "Certs" / "p256-sec1.key") "P-256"
  expectIdentity (some "Test/Fixtures/ClientCredentials/rsa2048.pem")
    (fixtures / "RSA" / "rsa2048-pkcs1.key") "RSA"
  rejectIdentity cert otherKey "key does not match"
  rejectIdentity (idDir / "server.pem") otherKey "purpose is not permitted"
  rejectIdentity cert key "not currently valid" 2208988800
  rejectIdentity cert cert "invalid TLS client private key file"
  rejectIdentity key key "invalid TLS client certificate file"
  rejectIdentity "missing-cert.pem" key "missing-cert.pem"
  rejectIdentity cert "missing-key.pem" "missing-key.pem"

public def main (args : List String) : IO Unit := do
  let [client] := args | throw (IO.userError "missing client certificate fixture")
  let some fixtures := (System.FilePath.mk client).parent.bind (·.parent)
    | throw (IO.userError "missing TLS fixture directory")
  testSelection
  testLoading fixtures
  IO.println "all TLS client credential assertions passed"
