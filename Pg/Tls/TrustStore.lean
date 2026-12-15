module

public import Pg.Config
public import TLS13.X509

public section

/-!
libpq-style root-certificate discovery and loading.

This module is the I/O boundary around tls13-lean's pure PEM and path
validation code. The connection layer supplies the configured `sslrootcert`
value and consumes the loaded anchors only in peer-verifying modes.
-/

namespace Pg
namespace Tls
namespace TrustStore

inductive Source where
  | configured
  | environment
  | default
  deriving Repr, BEq, DecidableEq

inductive Target where
  | file (path : System.FilePath)
  | system
  deriving Repr, BEq, DecidableEq

structure Selection where
  source : Source
  target : Target

structure Loaded where
  source : Source
  /-- The actual PEM file read, including when the target was `system`. -/
  path : System.FilePath
  trustStore : TLS13.X509.Chain.TrustStore

/-- Only libpq's two peer-verifying modes may consult trust configuration. -/
def verificationRequested : SslMode → Bool
  | .verifyCa | .verifyFull => true
  | _ => false

/-- The trust-store gate is exactly the policy table's chain requirement:
`select`/`resolve`/`loadForVerification` load anchors for precisely the modes
`SslMode.policy` says must validate a chain. -/
theorem verificationRequested_eq_policy (mode : SslMode) :
    verificationRequested mode = (mode.policy).requireChain := by
  cases mode <;> rfl

private def defaultPath (home : System.FilePath) : System.FilePath :=
  home / ".postgresql" / "root.crt"

/-- Precedence is an explicit connection value, `PGSSLROOTCERT`, then an
existing `$HOME/.postgresql/root.crt`. Non-verifying modes return `none`
before inspecting any supplied value. Public roots require hostname checks. -/
def select
    (mode : SslMode)
    (configured environment home : Option System.FilePath)
    (defaultExists : Bool) : Except String (Option Selection) :=
  if verificationRequested mode then
    match configured.map (Source.configured, ·) <|> environment.map (Source.environment, ·) with
    | some (source, path) =>
      if path.toString.isEmpty then
        .error "TLS root certificate path must not be empty"
      else if path.toString == "system" then
        if mode.policy.requireHostname then .ok (some { source, target := .system })
        else .error "sslrootcert=system requires sslmode=verify-full"
      else .ok (some { source, target := .file path })
    | none =>
      match home with
      | none => .error "HOME is not set; specify sslrootcert for certificate verification"
      | some home =>
        if home.toString.isEmpty then
          .error "HOME is empty; specify sslrootcert for certificate verification"
        else if defaultExists then
          .ok (some { source := .default, target := .file (defaultPath home) })
        else .error s!"TLS root certificate file does not exist: {defaultPath home}"
  else .ok none

/-- Trust anchors are never even looked up for a mode that does not require a
validated chain (`select` returns `none` before inspecting any input). -/
theorem select_none_of_not_requireChain {mode : SslMode}
    (h : (mode.policy).requireChain = false)
    (configured environment home : Option System.FilePath) (defaultExists : Bool) :
    select mode configured environment home defaultExists = .ok none := by
  unfold select
  rw [show verificationRequested mode = false from
    by rw [verificationRequested_eq_policy]; exact h]
  rfl

/-- A certificate issued by a public CA can authenticate a server only when
its identity is checked against the requested host. -/
theorem select_system_requires_verifyFull
    {mode : SslMode} {configured environment home : Option System.FilePath}
    {defaultExists : Bool} {sel : Selection}
    (h : select mode configured environment home defaultExists = .ok (some sel))
    (hs : sel.target = .system) : mode = .verifyFull := by
  unfold select at h
  repeat' first | split at h | cases h
  all_goals first | contradiction | cases mode <;> first | rfl | contradiction

/-- Resolve only those inputs needed for the selected mode and source. -/
def resolve
    (mode : SslMode) (configured : Option System.FilePath := none) :
    IO (Option Selection) := do
  unless verificationRequested mode do
    return none
  if configured.isSome then
    return ← IO.ofExcept (select mode configured none none false)
  if let some value ← IO.getEnv "PGSSLROOTCERT" then
    return ← IO.ofExcept (select mode none (some value) none false)
  let home := (← IO.getEnv "HOME").map System.FilePath.mk
  let defaultExists ← match home with
    | some dir => if dir.toString.isEmpty then pure false else (defaultPath dir).pathExists
    | none => pure false
  IO.ofExcept (select mode none none home defaultExists)

private def systemBundlePaths : List System.FilePath := [
  "/etc/ssl/certs/ca-certificates.crt",
  "/etc/pki/tls/certs/ca-bundle.crt",
  "/etc/ssl/ca-bundle.pem",
  "/etc/pki/ca-trust/extracted/pem/tls-ca-bundle.pem",
  "/etc/ssl/cert.pem"
]

/-- A nonempty `SSL_CERT_FILE` designates the only acceptable system bundle,
even if that file is missing. Otherwise probe Linux and macOS paths in order.
Passing a pure predicate (`m := Id`) makes the search deterministic in tests. -/
def systemBundlePath? {m : Type → Type} [Monad m] (certFile : Option String)
    (pathExists : System.FilePath → m Bool) : m (Option System.FilePath) :=
  if let some path := certFile.filter (!·.isEmpty) then pure (some path)
  else systemBundlePaths.findM? pathExists

private def resolveSystemBundle : IO System.FilePath := do
  let some path ← systemBundlePath? (m := BaseIO) (← IO.getEnv "SSL_CERT_FILE") System.FilePath.pathExists
    | throw (IO.userError
        "no system TLS root certificate bundle found (set SSL_CERT_FILE or sslrootcert)")
  pure path

private def loadSelection (selection : Selection) : IO Loaded := do
  let path ← match selection.target with
    | .file path => pure path
    | .system => resolveSystemBundle
  let text ←
    try IO.FS.readFile path
    catch error =>
      throw (IO.userError s!"failed to read TLS root certificate file {path}: {error}")
  let decoded := match selection.target with
    | .file _ => TLS13.X509.Chain.TrustStore.decodePEM text
    | .system => (TLS13.X509.Chain.TrustStore.decodePEMResilient text).map Prod.fst
  let trustStore ← IO.ofExcept (decoded.mapError fun error =>
    s!"invalid TLS root certificate file {path}: {error}")
  pure { source := selection.source, path, trustStore }

/-- Load explicit bundles strictly. System bundles may contain unsupported
roots and must yield at least one decodable trust anchor. Only non-verifying modes
return `none`. -/
def loadForVerification
    (mode : SslMode) (configured : Option System.FilePath := none) :
    IO (Option Loaded) := do
  let some selection ← resolve mode configured
    | return none
  some <$> loadSelection selection

end TrustStore
end Tls
end Pg
