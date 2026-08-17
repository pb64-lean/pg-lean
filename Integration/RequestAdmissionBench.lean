import Pg.Connection

/-!
# PostgreSQL request-admission routing benchmark

Compares the logical pre-fusion request tagging path with the exact production
array-indexed routing path.  Fixture construction and one-shot differential
validation happen before the selected implementation is warmed and repeated.

Example:

```
bazel run -c opt //Integration:request_admission_bench -- \
  candidate extended 1000000 1000
```
-/

open Pg
open Pg.Protocol

private structure Fixture where
  label : String
  requests : Array Machine.Request
  expectedKinds : List Machine.OpKind

private def fixture? (name : String) : Option Fixture :=
  match name with
  | "simple" => some {
      label := name
      requests := #[.simpleQuery "SELECT 1"]
      expectedKinds := [.simpleQuery] }
  | "extended" => some {
      label := name
      requests := #[
        .bind "" "",
        .describePortal "",
        .execute "" 0,
        .sync]
      expectedKinds := [.bind, .describePortal, .execute, .sync] }
  | _ => none

private def benchmarkOwner : Machine.OwnerId := 37

private def expectedTags (fixture : @& Fixture) : List Machine.TaggedOp :=
  fixture.expectedKinds.map fun kind => { owner := benchmarkOwner, kind }

private def kindCode : Machine.OpKind → Nat
  | .simpleQuery => 1
  | .parse => 2
  | .bind => 3
  | .describeStatement => 4
  | .describePortal => 5
  | .execute => 6
  | .close => 7
  | .sync => 8

@[inline] private def routeDigest (tags : @& List Machine.TaggedOp) : Nat :=
  tags.foldl (init := 0) fun digest tagged =>
    digest + tagged.owner * 17 + kindCode tagged.kind

private def validateFixture (fixture : @& Fixture) : IO Nat := do
  let expected := expectedTags fixture
  let reference := ConnectionQueueBenchmark.routeRequestsReference
    benchmarkOwner fixture.requests
  let candidate := ConnectionQueueBenchmark.routeRequestsCandidate
    benchmarkOwner fixture.requests
  unless reference == expected do
    throw (IO.userError s!"{fixture.label}: reference routing output mismatch")
  unless candidate == expected do
    throw (IO.userError s!"{fixture.label}: candidate routing output mismatch")
  unless reference == candidate do
    throw (IO.userError s!"{fixture.label}: reference/candidate output mismatch")
  pure (routeDigest expected)

@[noinline] private def runReference (requests : @& Array Machine.Request)
    (iterations : Nat) : Nat := Id.run do
  let mut checksum := 0
  for _ in [0:iterations] do
    checksum := checksum + routeDigest
      (ConnectionQueueBenchmark.routeRequestsReference benchmarkOwner requests)
  return checksum

@[noinline] private def runCandidate (requests : @& Array Machine.Request)
    (iterations : Nat) : Nat := Id.run do
  let mut checksum := 0
  for _ in [0:iterations] do
    checksum := checksum + routeDigest
      (ConnectionQueueBenchmark.routeRequestsCandidate benchmarkOwner requests)
  return checksum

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
  let (mode, fixtureName, iterations, warmup) ← match args with
    | [mode, fixtureName, iterations, warmup] =>
      pure (mode, fixtureName,
        ← parsePositive "iterations" iterations,
        ← parseNatural "warmup" warmup)
    | _ => throw (IO.userError <|
        "usage: request_admission_bench (reference|candidate) " ++
          "(simple|extended) iterations warmup")
  unless mode == "reference" || mode == "candidate" do
    throw (IO.userError "mode must be reference or candidate")
  let some fixture := fixture? fixtureName
    | throw (IO.userError "fixture must be simple or extended")
  let digest ← validateFixture fixture
  let warmupChecksum := match mode with
    | "reference" => runReference fixture.requests warmup
    | _ => runCandidate fixture.requests warmup
  unless warmupChecksum == digest * warmup do
    throw (IO.userError s!"{fixture.label}: warmup checksum mismatch")
  let checksum := match mode with
    | "reference" => runReference fixture.requests iterations
    | "candidate" => runCandidate fixture.requests iterations
    | _ => 0
  let expected := digest * iterations
  unless checksum == expected do
    throw (IO.userError s!"checksum {checksum} != expected {expected}")
  IO.println <| s!"benchmark=postgres_request_admission_v1 mode={mode} " ++
    s!"fixture={fixture.label} requests_per_iteration={fixture.requests.size} " ++
    s!"iterations={iterations} warmup={warmup} checksum={checksum}"
  IO.println "request_admission_validation=pass reference=candidate expected=pass"
