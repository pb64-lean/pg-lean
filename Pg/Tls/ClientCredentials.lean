module

public import Pg.Config
public import Tls.Identity
import HaclStar.Random

public section

/-!
PostgreSQL client certificate and key selection. An explicit request in a
weaker mode fails even if a plaintext transport would otherwise be allowed.
Only `verify-full` authenticates the server before revealing a client identity.
-/

namespace Pg.Tls.ClientCredentials

inductive Source where
  | configured
  | environment
  | default
  deriving Repr, BEq, DecidableEq

structure Selection where
  certSource : Source
  certPath : System.FilePath
  keySource : Source
  keyPath : System.FilePath

structure Loaded where
  selection : Selection
  identity : Tls.Identity

private def explicitSource (configured : Option System.FilePath) : Source :=
  if configured.isSome then .configured else .environment

private def defaultPath (home : Option System.FilePath) (name : String) :
    Option System.FilePath :=
  (home.filter fun path => !path.toString.isEmpty).map (· / ".postgresql" / name)

private def selectVerified
    (cert key : Option (Source × System.FilePath)) (home : Option System.FilePath)
    (defaultCertExists defaultKeyExists : Bool) : Except String (Option Selection) := do
  let cert := cert <|> if defaultCertExists then
      (defaultPath home "postgresql.crt").map (Source.default, ·)
    else none
  let some (certSource, certPath) := cert
    | if key.isSome then throw "sslkey was specified without a client certificate"
      else pure none
  let (keySource, keyPath) ← match key with
    | some pair => pure pair
    | none => do
      let some path := defaultPath home "postgresql.key"
        | throw "HOME is not set or empty; specify sslkey for the TLS client certificate"
      unless defaultKeyExists do
        throw s!"TLS client private key file does not exist: {path}"
      pure (.default, path)
  pure (some { certSource, certPath, keySource, keyPath })

/-- Resolve the two sources independently, giving explicit connection options
precedence over the environment. Default files never enable mTLS in a mode
that would disclose a certificate before checking the server name. -/
def select (mode : SslMode)
    (configuredCert configuredKey envCert envKey home : Option System.FilePath)
    (defaultCertExists defaultKeyExists : Bool) : Except String (Option Selection) :=
  let cert := configuredCert.orElse (fun _ => envCert)
  let key := configuredKey.orElse (fun _ => envKey)
  if mode.policy.requireHostname then
    if cert.any (·.toString.isEmpty) then
      .error "TLS client certificate path must not be empty"
    else if key.any (·.toString.isEmpty) then
      .error "TLS client private key path must not be empty"
    else
      selectVerified (cert.map (explicitSource configuredCert, ·))
        (key.map (explicitSource configuredKey, ·)) home defaultCertExists defaultKeyExists
  else if cert.isSome || key.isSome then
    .error "TLS client certificate authentication requires sslmode=verify-full"
  else .ok none

theorem select_requires_verifyFull (mode : SslMode)
    (configuredCert configuredKey envCert envKey home : Option System.FilePath)
    (defaultCertExists defaultKeyExists : Bool) (sel : Selection) :
    select mode configuredCert configuredKey envCert envKey home defaultCertExists
      defaultKeyExists = .ok (some sel) → mode = .verifyFull := by
  intro h
  dsimp only [select] at h
  split at h
  · rename_i hostname
    cases mode <;> first | rfl | exact absurd hostname (by decide)
  · split at h <;> cases h

theorem select_none_without_explicit_non_verifyFull (mode : SslMode)
    (home : Option System.FilePath) (defaultCertExists defaultKeyExists : Bool) :
    mode ≠ .verifyFull →
    select mode none none none none home defaultCertExists defaultKeyExists = .ok none := by
  intro h
  cases mode <;> first | rfl | exact absurd rfl h

private def envPath (name : String) : IO (Option System.FilePath) := do
  return (← IO.getEnv name).map System.FilePath.mk

/-- Probe defaults only for missing options, with no HOME lookup in weaker
modes and no default key lookup unless a certificate is available. -/
def resolve (mode : SslMode)
    (configuredCert configuredKey : Option System.FilePath := none) :
    IO (Option Selection) := do
  let envCert ← if configuredCert.isSome then pure none else envPath "PGSSLCERT"
  let envKey ← if configuredKey.isSome then pure none else envPath "PGSSLKEY"
  let choose := select mode configuredCert configuredKey envCert envKey
  let cert := configuredCert <|> envCert
  let key := configuredKey <|> envKey
  if !mode.policy.requireHostname || (cert.isSome && key.isSome) ||
      cert.any (·.toString.isEmpty) || key.any (·.toString.isEmpty) then
    return ← IO.ofExcept (choose none false false)
  let home ← envPath "HOME"
  let mut defaultCertExists := false
  let mut defaultKeyExists := false
  if cert.isNone then
    if let some path := defaultPath home "postgresql.crt" then
      defaultCertExists ← path.pathExists
  if key.isNone && (cert.isSome || defaultCertExists) then
    if let some path := defaultPath home "postgresql.key" then
      defaultKeyExists ← path.pathExists
  IO.ofExcept (choose home defaultCertExists defaultKeyExists)

private def readPEM {α : Type} (label : String) (path : System.FilePath)
    (decode : String → Except String α) : IO α := do
  let text ← try IO.FS.readFile path
    catch error => throw (IO.userError s!"failed to read TLS client {label} file {path}: {error}")
  IO.ofExcept ((decode text).mapError fun error =>
    s!"invalid TLS client {label} file {path}: {error}")

/-- Parse the leaf-first chain and unencrypted key. Validate the identity
against the same timestamp used to authenticate the server. -/
def loadForConnection (mode : SslMode)
    (configuredCert configuredKey : Option System.FilePath := none) (now : Int) :
    IO (Option Loaded) := do
  let some selection ← resolve mode configuredCert configuredKey
    | return none
  let certs ← readPEM "certificate" selection.certPath TLS13.X509.Certificate.decodePEM
  if certs.isEmpty then
    throw (IO.userError s!"empty TLS client certificate chain: {selection.certPath}")
  let chain := certs.map (·.encoded)
  let key ← readPEM "private key" selection.keyPath TLS13.X509.PrivateKey.decodePEM
  let identity ← IO.ofExcept
    ((Tls.Identity.createWithKey chain key.toSigningKey .clientAuth now).mapError fun error =>
      s!"invalid TLS client identity ({selection.certPath}, {selection.keyPath}): {error}")
  pure (some { selection, identity })

/-- Fresh RSA-PSS salt and blinding for this handshake. Ed25519 and ECDSA
use the TLS engine's deterministic signing algorithms. -/
def signingEntropy (identity : Tls.Identity) : IO Tls.Signing.Entropy := do
  match identity.signingKey with
  | .rsa material =>
    return {
      nonce := some (← HaclStar.Random.bytes 64)
      blind := some (← HaclStar.Random.sampleRSABlinding material.n) }
  | _ => return {}

end Pg.Tls.ClientCredentials
