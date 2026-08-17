import Pg.Protocol.Frontend

/-!
# PostgreSQL unnamed-portal frontend-frame benchmark

Focused differential and counter harness for the cached frames used by every
ordinary and span-retaining prepared execution.  The reference freezes the
former generic encoders.  The candidate calls the public production encoders,
whose `DescribePortal ""` and `Execute "" 0` results are persistent values.

Each invocation first checks exact reference/candidate equality across a
directed cross-product of empty, ASCII, embedded-NUL, Unicode, and long portal
names with UInt32 row-limit boundaries.  The measured `unnamed` fixture is the
production pair; `named` is a generic-path branch-overhead control.  Fixture
construction and full-wire equality checks happen before warmup.  Each
measured iteration contains exactly two no-inline encoder calls and consumes
each result through its size plus three fixed byte reads; it excludes batch
append, machine state, connection admission, IO, and server work.

Example:

```
bazel run -c opt //Integration:frontend_portal_frame_bench -- \
  candidate unnamed 1000000 1000
```
-/

open Pg.Protocol

@[noinline] private def describePortalReference (name : String) : ByteArray :=
  frame .describe (putCString (ByteArray.empty.push 80) name)

@[noinline] private def executeReference (portal : String) (maxRows : UInt32) : ByteArray :=
  frame .execute (putUInt32 (putCString ByteArray.empty portal) maxRows)

@[noinline] private def describePortalCandidate (name : String) : ByteArray :=
  Frontend.describePortal name

@[noinline] private def executeCandidate (portal : String) (maxRows : UInt32) : ByteArray :=
  Frontend.execute portal maxRows

private def portalNames : Array String :=
  let nul := String.singleton (Char.ofNat 0)
  #["", "p", "portal", "P", nul, "p" ++ nul ++ "tail", "μ", "🚀",
    "xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx"]

private def executeLimits : Array UInt32 :=
  #[0, 1, 255, 256, 65535, 65536, 0x7fffffff, 0x80000000, 0xffffffff]

private structure Fixture where
  label : String
  portal : String
  maxRows : UInt32

private def fixture? : String → Option Fixture
  | "unnamed" => some { label := "unnamed", portal := "", maxRows := 0 }
  | "named" => some { label := "named", portal := "benchmark_portal", maxRows := 50 }
  | _ => none

/- Constant-work result token: retain and observe each encoded frame without
letting a full wire scan dilute the fixed frame-construction delta.  Both
selected fixtures produce frames longer than five bytes. -/
@[inline] private def frameToken (bytes : @& ByteArray) : UInt64 :=
  UInt64.ofNat bytes.size * 257 * 257 * 257 +
    UInt64.ofNat (bytes.get! 0).toNat * 257 * 257 +
    UInt64.ofNat (bytes.get! 4).toNat * 257 +
    UInt64.ofNat (bytes.get! (bytes.size - 1)).toNat

@[inline] private def pairDigest (describe execute : @& ByteArray) : UInt64 :=
  frameToken describe * 65537 + frameToken execute

private def validateCorpus : IO Nat := do
  let mut cases := 0
  for portal in portalNames do
    let reference := describePortalReference portal
    let candidate := describePortalCandidate portal
    unless reference == candidate do
      throw (IO.userError s!"describe portal differs for {repr portal}")
    cases := cases + 1
    for maxRows in executeLimits do
      let reference := executeReference portal maxRows
      let candidate := executeCandidate portal maxRows
      unless reference == candidate do
        throw (IO.userError
          s!"execute differs for portal={repr portal} maxRows={maxRows}")
      cases := cases + 1
  pure cases

@[noinline] private def runReference (fixture : @& Fixture)
    (iterations : Nat) : UInt64 := Id.run do
  let mut checksum : UInt64 := 0
  for _ in [0:iterations] do
    let describe := describePortalReference fixture.portal
    let execute := executeReference fixture.portal fixture.maxRows
    checksum := checksum + pairDigest describe execute
  return checksum

@[noinline] private def runCandidate (fixture : @& Fixture)
    (iterations : Nat) : UInt64 := Id.run do
  let mut checksum : UInt64 := 0
  for _ in [0:iterations] do
    let describe := describePortalCandidate fixture.portal
    let execute := executeCandidate fixture.portal fixture.maxRows
    checksum := checksum + pairDigest describe execute
  return checksum

private inductive Mode where
  | reference
  | candidate

private def runIterations (mode : Mode) (fixture : @& Fixture)
    (iterations : Nat) : UInt64 :=
  match mode with
  | .reference => runReference fixture iterations
  | .candidate => runCandidate fixture iterations

private def parsePositive (label value : String) : IO Nat := do
  let some parsed := value.toNat?
    | throw (IO.userError s!"{label} must be a positive decimal integer")
  unless parsed > 0 do
    throw (IO.userError s!"{label} must be positive")
  pure parsed

private def parseNatural (label value : String) : IO Nat := do
  let some parsed := value.toNat?
    | throw (IO.userError s!"{label} must be a nonnegative decimal integer")
  pure parsed

def main (args : List String) : IO Unit := do
  let (modeName, fixtureName, iterations, warmup) ← match args with
    | [mode, fixture, iterations, warmup] =>
      pure (mode, fixture,
        ← parsePositive "iterations" iterations,
        ← parseNatural "warmup" warmup)
    | _ => throw (IO.userError <|
        "usage: frontend_portal_frame_bench (reference|candidate) " ++
          "(unnamed|named) iterations warmup")
  let mode ← match modeName with
    | "reference" => pure Mode.reference
    | "candidate" => pure Mode.candidate
    | _ => throw (IO.userError "mode must be reference or candidate")
  let some fixture := fixture? fixtureName
    | throw (IO.userError "fixture must be unnamed or named")

  let semanticCases ← validateCorpus
  let digest := pairDigest
    (describePortalCandidate fixture.portal)
    (executeCandidate fixture.portal fixture.maxRows)
  unless digest != 0 do
    throw (IO.userError s!"{fixture.label}: selected fixture digest is zero")
  let warmupChecksum := runIterations mode fixture warmup
  unless warmupChecksum == digest * UInt64.ofNat warmup do
    throw (IO.userError s!"{fixture.label}: warmup checksum mismatch")
  let checksum := runIterations mode fixture iterations
  let expected := digest * UInt64.ofNat iterations
  unless checksum == expected do
    throw (IO.userError s!"checksum {checksum} != expected {expected}")
  IO.println <| s!"benchmark=postgres_frontend_portal_frame_cache_v1 mode={modeName} " ++
    s!"fixture={fixture.label} portal_bytes={fixture.portal.toUTF8.size} " ++
    s!"max_rows={fixture.maxRows} frames_per_iteration=2 " ++
    "token_reads_per_frame=3 " ++
    s!"iterations={iterations} warmup={warmup} checksum={checksum}"
  IO.println <|
    s!"frontend_portal_frame_validation=pass cases={semanticCases} " ++
      "wire=exact reference=candidate expected=pass"
