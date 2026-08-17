import Pg.Protocol.Frontend

open Pg.Protocol

/-!
Exact differential coverage for the persistent unnamed-portal frontend
frames.  The reference definitions freeze the former generic encoders.  The
corpus crosses every fast/generic branch combination and includes empty,
ASCII, embedded-NUL, Unicode, and long portal names plus UInt32 boundaries.
-/

private def describePortalReference (name : String) : ByteArray :=
  frame .describe (putCString (ByteArray.empty.push 80) name)

private def executeReference (portal : String) (maxRows : UInt32) : ByteArray :=
  frame .execute (putUInt32 (putCString ByteArray.empty portal) maxRows)

private def portalNames : Array String :=
  let nul := String.singleton (Char.ofNat 0)
  #["", "p", "portal", "P", nul, "p" ++ nul ++ "tail", "μ", "🚀",
    "xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx"]

private def executeLimits : Array UInt32 :=
  #[0, 1, 255, 256, 65535, 65536, 0x7fffffff, 0x80000000, 0xffffffff]

private def expectBytes (got want : ByteArray) (label : String) : IO Unit := do
  unless got == want do
    throw (IO.userError s!"{label}: wire bytes differ")

/- The cached values are persistent Lean objects, so ByteArray operations must
take their copy-on-write paths.  Exercise the operations most likely to reuse
the left-hand buffer, then refetch the cached value after each one. -/
@[noinline] private def dynamicEmpty (nonce : Nat) : String :=
  ("".drop nonce).toString

@[noinline] private def fetchDescribeUnnamed (nonce : Nat) : ByteArray :=
  Frontend.describePortal (dynamicEmpty nonce)

@[noinline] private def fetchExecuteUnnamedUnlimited (nonce : Nat) : ByteArray :=
  Frontend.execute (dynamicEmpty nonce) 0

private def expectPersistentCow (label : String) (fresh : Nat → ByteArray)
    (reference : ByteArray) : IO Unit := do
  let initial := fresh 0
  expectBytes initial reference s!"{label} initial"

  let changedHead := reference.get! 0 ^^^ 0xff
  let mutated := (fresh 1).set! 0 changedHead
  expectBytes mutated (reference.set! 0 changedHead) s!"{label} set"
  let afterSet := fresh 2
  expectBytes afterSet reference s!"{label} after set"

  let grown := (fresh 3).push 0xa5
  expectBytes grown (reference.push 0xa5) s!"{label} push"
  let afterPush := fresh 4
  expectBytes afterPush reference s!"{label} after push"

  let suffix := (ByteArray.empty.push 0x5a).push 0xc3
  let appended := (fresh 5) ++ suffix
  expectBytes appended (reference ++ suffix) s!"{label} left append"
  let afterAppend := fresh 6
  expectBytes afterAppend reference s!"{label} after left append"

def main : IO Unit := do
  expectPersistentCow "describe unnamed"
    fetchDescribeUnnamed (describePortalReference "")
  expectPersistentCow "execute unnamed unlimited"
    fetchExecuteUnnamedUnlimited (executeReference "" 0)

  let mut describeCases := 0
  let mut executeCases := 0
  for portal in portalNames do
    expectBytes (Frontend.describePortal portal) (describePortalReference portal)
      s!"describe portal {repr portal}"
    describeCases := describeCases + 1
    for maxRows in executeLimits do
      expectBytes (Frontend.execute portal maxRows) (executeReference portal maxRows)
        s!"execute portal={repr portal} maxRows={maxRows}"
      executeCases := executeCases + 1
  unless describeCases == portalNames.size do
    throw (IO.userError "describe differential case count mismatch")
  unless executeCases == portalNames.size * executeLimits.size do
    throw (IO.userError "execute differential case count mismatch")
  IO.println <| s!"frontend portal frame differential tests pass: " ++
    s!"describe={describeCases} execute={executeCases} persistent_cow=pass"
