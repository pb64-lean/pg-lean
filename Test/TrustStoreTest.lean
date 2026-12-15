module

public import Pg

public section

namespace Pg
namespace Test

private def check (label : String) (condition : Bool) : IO Unit := do
  unless condition do
    throw (IO.userError s!"{label}: assertion failed")

private def path (value : String) : System.FilePath := value

private def expectSelection
    (label : String) (result : Except String (Option Tls.TrustStore.Selection))
    (source : Tls.TrustStore.Source) (target : Tls.TrustStore.Target) : IO Unit :=
  match result with
  | .ok (some selection) => do
    check (label ++ " source") (selection.source == source)
    check (label ++ " target") (selection.target == target)
  | .ok none =>
    throw (IO.userError s!"{label}: unexpectedly selected no trust file")
  | .error error =>
    throw (IO.userError s!"{label}: unexpected error: {error}")

private def expectSelectionError
    (label : String) (result : Except String (Option Tls.TrustStore.Selection)) :
    IO Unit :=
  match result with
  | .error _ => pure ()
  | .ok _ => throw (IO.userError s!"{label}: invalid trust selection was accepted")

private def testPureSelection : IO Unit := do
  let configured := path "/configured/root.pem"
  let environment := path "/environment/root.pem"
  let home := path "/home/tester"
  let system := path "system"

  expectSelection "configured precedence"
    (Tls.TrustStore.select .verifyCa
      (some configured) (some environment) (some home) true)
    .configured (.file configured)
  expectSelection "environment precedence"
    (Tls.TrustStore.select .verifyFull
      none (some environment) (some home) true)
    .environment (.file environment)
  expectSelection "default path"
    (Tls.TrustStore.select .verifyCa none none (some home) true)
    .default (.file "/home/tester/.postgresql/root.crt")
  expectSelection "configured system"
    (Tls.TrustStore.select .verifyFull (some system) (some environment) none false)
    .configured .system
  expectSelection "system via PGSSLROOTCERT"
    (Tls.TrustStore.select .verifyFull none (some system) (some home) true)
    .environment .system
  expectSelection "configured file overrides PGSSLROOTCERT=system"
    (Tls.TrustStore.select .verifyCa (some configured) (some system) none false)
    .configured (.file configured)
  for (cfg, env) in [(some system, none), (none, some system)] do
    match Tls.TrustStore.select .verifyCa cfg env (some home) true with
    | .error "sslrootcert=system requires sslmode=verify-full" => pure ()
    | _ => throw (IO.userError "verify-ca did not reject system roots")
    match Tls.TrustStore.select .require cfg env none false with
    | .ok none => pure ()
    | _ => throw (IO.userError "require did not ignore system roots")

  -- Bad values are intentionally not inspected outside verify modes.
  match Tls.TrustStore.select .require
      (some (path "")) (some (path "system")) none false with
  | .ok none => pure ()
  | _ => throw (IO.userError "sslmode=require consulted root certificate inputs")

  expectSelectionError "empty configured path"
    (Tls.TrustStore.select .verifyCa (some (path "")) none (some home) true)
  expectSelectionError "missing default root"
    (Tls.TrustStore.select .verifyCa none none (some home) false)
  expectSelectionError "missing HOME"
    (Tls.TrustStore.select .verifyCa none none none false)

private def testFileLoading : IO Unit := do
  let fixture := path "Test/Fixtures/TlsCertificateVerify/rsa.pem"
  let some loaded ← Tls.TrustStore.loadForVerification .verifyCa (some fixture)
    | throw (IO.userError "verify-ca did not load configured trust file")
  check "loaded configured source" (loaded.source == .configured)
  check "loaded configured path" (loaded.path.toString == fixture.toString)
  check "loaded anchor count" (loaded.trustStore.anchors.size == 1)

  -- A nonexistent configured path proves the early mode guard performs no
  -- trust-file I/O for require.
  let skipped ← Tls.TrustStore.loadForVerification .require
    (some (path "definitely-does-not-exist.pem"))
  check "require skips configured root file" skipped.isNone

private def expectLoadError (configured : Option System.FilePath) (expected : String) :
    IO Unit := do
  try
    let _ ← Tls.TrustStore.loadForVerification .verifyFull configured
  catch error =>
    check s!"expected {expected}, got {error}" (error.toString.contains expected)
    return
  throw (IO.userError s!"unexpectedly loaded trust store, expected {expected}")

private def testSystemLoading (unsupported : System.FilePath) : IO Unit := do
  let find (env : Option String) (present : System.FilePath → Bool) : Option System.FilePath :=
    Tls.TrustStore.systemBundlePath? (m := Id) env present
  let first := path "/etc/ssl/certs/ca-certificates.crt"
  let second := path "/etc/pki/tls/certs/ca-bundle.crt"
  let last := path "/etc/ssl/cert.pem"
  check "unset SSL_CERT_FILE respects search order" (find none (fun _ => true) == some first)
  check "empty SSL_CERT_FILE skips missing files" (find (some "") (· != first) == some second)
  check "macOS system path" (find none (· == last) == some last)
  check "no system bundle" (find none (fun _ => false)).isNone
  check "missing override takes precedence" (find (some "missing") (· == first) == some "missing")
  let good ← IO.FS.readFile "Test/Fixtures/TlsCertificateVerify/rsa.pem"
  let ed448 ← IO.FS.readFile unsupported
  -- Bazel sets SSL_CERT_FILE to a relative name. Isolate its contents so
  -- the same override can exercise missing, unusable and mixed bundles.
  let bundle := path "system-bundle.pem"
  let cwd ← IO.currentDir
  IO.FS.withTempDir fun dir => do
    IO.Process.setCurrentDir dir
    try
      expectLoadError (some "system") s!"failed to read TLS root certificate file {bundle}"
      IO.FS.writeFile bundle ed448
      expectLoadError none s!"invalid TLS root certificate file {bundle}"
      IO.FS.writeFile bundle (ed448 ++ "\n" ++ good)
      let some loaded ← Tls.TrustStore.loadForVerification .verifyFull
        | throw (IO.userError "PGSSLROOTCERT=system failed to load mixed bundle")
      check "system source" (loaded.source == .environment)
      check "system records actual SSL_CERT_FILE path" (loaded.path == bundle)
      let expected ← IO.ofExcept (TLS13.X509.Chain.TrustStore.decodePEM good)
      check "system retains only supported anchors" (loaded.trustStore == expected)
      expectLoadError (some bundle) s!"invalid TLS root certificate file {bundle}"
    finally
      IO.Process.setCurrentDir cwd

/-- The parts of the TLS decision table the laws deliberately leave open:
which transport each opportunistic mode starts with and retries with. The
safety properties themselves (chain ⇒ encryption, hostname ⇒ chain, no
insecure fallback) are kernel-checked in `Pg/Config.lean`. -/
private def testTlsPolicyTable : IO Unit := do
  check "disable starts plaintext" (SslMode.disable.initialAttempt == .plaintext)
  check "allow starts plaintext" (SslMode.allow.initialAttempt == .plaintext)
  check "prefer starts optional TLS"
    (SslMode.prefer.initialAttempt == .negotiateTls false)
  check "require starts required TLS"
    (SslMode.require.initialAttempt == .negotiateTls true)
  check "verify-full starts required TLS"
    (SslMode.verifyFull.initialAttempt == .negotiateTls true)
  check "allow retries with required TLS"
    (SslMode.allow.fallbackAttempt == some (.negotiateTls true))
  check "prefer retries in plaintext"
    (SslMode.prefer.fallbackAttempt == some .plaintext)
  check "require never retries" (SslMode.require.fallbackAttempt == none)
  check "verify-ca never retries" (SslMode.verifyCa.fallbackAttempt == none)
  check "verify-full never retries" (SslMode.verifyFull.fallbackAttempt == none)
  check "verify-full checks the hostname"
    (SslMode.verifyFull.policy).requireHostname
  check "verify-ca does not check the hostname"
    (!(SslMode.verifyCa.policy).requireHostname)
  check "require validates no chain" (!(SslMode.require.policy).requireChain)

def run (unsupported : System.FilePath) : IO Unit := do
  testPureSelection
  testFileLoading
  testSystemLoading unsupported
  testTlsPolicyTable
  IO.println "all TLS trust-store assertions passed"

end Test
end Pg

def main (args : List String) : IO Unit := do
  let [unsupported] := args | throw (IO.userError "expected Ed448 certificate fixture path")
  Pg.Test.run unsupported
