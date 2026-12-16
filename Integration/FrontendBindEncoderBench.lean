import Pg.Protocol.Frontend

/-!
# PostgreSQL Bind direct-encoder benchmark

Focused reference/String/cached-name harness for the encoder paid by every
prepared execution.  The five Acme fixtures preserve the generated request shapes and
wire sizes (91/105/166/178/93 bytes); deterministic payload stand-ins realize
those complete wire sizes.  Controls cover NULL/value mixtures, mixed
format arrays, Unicode and embedded NUL CStrings, the fully empty message,
the largest legal UInt16 counts, and a 65536-byte value.

Fixture construction and full-wire validation happen before warmup.  Each
measured iteration performs one no-inline Bind call and consumes a constant
number of result bytes, excluding machine batching, connection work, IO, and
server execution.

Example:

```
bazel run -c opt //Integration:frontend_bind_encoder_bench -- \
  cached get 1000000 1000
```
-/

open Pg.Protocol

@[noinline] private def bindReference (portal statement : String)
    (paramFormats : Array UInt16) (params : Array (Option ByteArray))
    (resultFormats : Array UInt16) : ByteArray :=
  let body := putCString (putCString ByteArray.empty portal) statement
  let body := putUInt16 body (UInt16.ofNat paramFormats.size)
  let body := paramFormats.foldl putUInt16 body
  let body := putUInt16 body (UInt16.ofNat params.size)
  let body := params.foldl (fun out param =>
    match param with
    | none => putInt32 out (-1)
    | some value => putUInt32 out (UInt32.ofNat value.size) ++ value) body
  let body := putUInt16 body (UInt16.ofNat resultFormats.size)
  frame .bind (resultFormats.foldl putUInt16 body)

@[noinline] private def bindCandidate (portal statement : String)
    (paramFormats : Array UInt16) (params : Array (Option ByteArray))
    (resultFormats : Array UInt16) : ByteArray :=
  (Frontend.bind portal statement paramFormats params resultFormats).toOption.get!

private def bytesOfSize (size seed : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity size
  for index in [0:size] do
    out := out.push (UInt8.ofNat (seed + index))
  return out

private def statementName : String :=
  "pgx_" ++ String.ofList (List.replicate 48 's')

private def int8Value (seed : Nat) : ByteArray :=
  bytesOfSize 8 seed

private def acmeTextValues : Array ByteArray :=
  #[bytesOfSize 17 41, bytesOfSize 16 79, bytesOfSize 20 113]

private structure Fixture where
  label : String
  portal : String
  statement : String
  paramFormats : Array UInt16
  params : Array (Option ByteArray)
  resultFormats : Array UInt16
  expectedWireSize : Option Nat := none

private def fixture? : String → Option Fixture
  | "get" => some {
      label := "get", portal := "", statement := statementName
      paramFormats := #[1]
      params := #[some (int8Value 1)]
      resultFormats := #[1, 1, 0, 0, 1, 0]
      expectedWireSize := some 91
    }
  | "list" => some {
      label := "list", portal := "", statement := statementName
      paramFormats := #[1, 1]
      params := #[some (int8Value 1), some (int8Value 17)]
      resultFormats := #[1, 1, 0, 0, 1, 0]
      expectedWireSize := some 105
    }
  | "insert" => some {
      label := "insert", portal := "", statement := statementName
      paramFormats := #[1, 0, 0, 1, 0]
      params := #[some (int8Value 1), some acmeTextValues[0]!,
        some acmeTextValues[1]!, some (int8Value 17), some acmeTextValues[2]!]
      resultFormats := #[1]
      expectedWireSize := some 166
    }
  | "update" => some {
      label := "update", portal := "", statement := statementName
      paramFormats := #[1, 1, 0, 0, 1, 0]
      params := #[some (int8Value 1), some (int8Value 17),
        some acmeTextValues[0]!, some acmeTextValues[1]!,
        some (int8Value 33), some acmeTextValues[2]!]
      resultFormats := #[]
      expectedWireSize := some 178
    }
  | "delete" => some {
      label := "delete", portal := "", statement := statementName
      paramFormats := #[1, 1]
      params := #[some (int8Value 1), some (int8Value 17)]
      resultFormats := #[]
      expectedWireSize := some 93
    }
  | "null-mixed" => some {
      label := "null-mixed", portal := "portal", statement := "statement"
      paramFormats := #[1, 0, 1, 0xffff]
      params := #[none, some ByteArray.empty, some (bytesOfSize 3 7), none]
      resultFormats := #[0, 1, 0, 0xffff]
    }
  | "unicode-nul" =>
      let nul := String.singleton (Char.ofNat 0)
      some {
        label := "unicode-nul", portal := "π" ++ nul ++ "🚀"
        statement := "名" ++ nul ++ "statement"
        paramFormats := #[0, 1]
        params := #[some "héllo".toUTF8, none]
        resultFormats := #[1, 0]
      }
  | "empty" => some {
      label := "empty", portal := "", statement := ""
      paramFormats := #[], params := #[], resultFormats := #[]
    }
  | "count-edge" => some {
      label := "count-edge", portal := "", statement := "s"
      paramFormats := Array.replicate 65535 1
      params := Array.replicate 65535 none
      resultFormats := Array.replicate 65535 0
    }
  | "length-edge" => some {
      label := "length-edge", portal := "", statement := statementName
      paramFormats := #[1]
      params := #[some (bytesOfSize 65536 131)]
      resultFormats := #[]
    }
  | _ => none

private def fixtureNames : Array String :=
  #["get", "list", "insert", "update", "delete", "null-mixed",
    "unicode-nul", "empty", "count-edge", "length-edge"]

@[inline] private def frameToken (bytes : @& ByteArray) : UInt64 :=
  UInt64.ofNat bytes.size * 257 * 257 * 257 * 257 +
    UInt64.ofNat (bytes.get! 0).toNat * 257 * 257 * 257 +
    UInt64.ofNat (bytes.get! 1).toNat * 257 * 257 +
    UInt64.ofNat (bytes.get! 4).toNat * 257 +
    UInt64.ofNat (bytes.get! (bytes.size - 1)).toNat

private def encodeReference (fixture : @& Fixture) : ByteArray :=
  bindReference fixture.portal fixture.statement fixture.paramFormats fixture.params
    fixture.resultFormats

private def encodeCandidate (fixture : @& Fixture) : ByteArray :=
  bindCandidate fixture.portal fixture.statement fixture.paramFormats fixture.params
    fixture.resultFormats

@[noinline] private def encodeCached (fixture : @& Fixture)
    (encoded : @& Frontend.EncodedUtf8 fixture.statement) : ByteArray :=
  (Frontend.bindUnnamedUtf8 encoded fixture.paramFormats fixture.params
    fixture.resultFormats).toOption.get!

private def validateCorpus : IO Nat := do
  let mut cases := 0
  for name in fixtureNames do
    let some fixture := fixture? name
      | throw (IO.userError s!"internal fixture missing: {name}")
    let reference := encodeReference fixture
    let candidate := encodeCandidate fixture
    unless reference == candidate do
      throw (IO.userError s!"{fixture.label}: reference/candidate wire differs")
    if fixture.portal.isEmpty then
      let cached := encodeCached fixture
        (Frontend.EncodedUtf8.ofString fixture.statement)
      unless reference == cached do
        throw (IO.userError s!"{fixture.label}: cached-name wire differs")
    match fixture.expectedWireSize with
    | some expected =>
      unless candidate.size == expected do
        throw (IO.userError
          s!"{fixture.label}: wire size {candidate.size} != expected {expected}")
    | none => pure ()
    cases := cases + 1
  pure cases

@[noinline] private def runReference (fixture : @& Fixture)
    (iterations : Nat) : UInt64 := Id.run do
  let mut checksum : UInt64 := 0
  for _ in [0:iterations] do
    checksum := checksum + frameToken (encodeReference fixture)
  return checksum

@[noinline] private def runCandidate (fixture : @& Fixture)
    (iterations : Nat) : UInt64 := Id.run do
  let mut checksum : UInt64 := 0
  for _ in [0:iterations] do
    checksum := checksum + frameToken (encodeCandidate fixture)
  return checksum

@[noinline] private def runCached (fixture : @& Fixture)
    (encoded : @& Frontend.EncodedUtf8 fixture.statement)
    (iterations : Nat) : UInt64 := Id.run do
  let mut checksum : UInt64 := 0
  for _ in [0:iterations] do
    checksum := checksum + frameToken (encodeCached fixture encoded)
  return checksum

private inductive Mode where
  | reference
  | candidate
  | cached

private def runIterations (mode : Mode) (fixture : @& Fixture)
    (encoded : @& Frontend.EncodedUtf8 fixture.statement)
    (iterations : Nat) : UInt64 :=
  match mode with
  | .reference => runReference fixture iterations
  | .candidate => runCandidate fixture iterations
  | .cached => runCached fixture encoded iterations

private def parseNatural (label value : String) : IO Nat := do
  let some parsed := value.toNat?
    | throw (IO.userError s!"{label} must be a nonnegative decimal integer")
  pure parsed

def main (args : List String) : IO Unit := do
  let (modeName, fixtureName, iterations, warmup) ← match args with
    | [mode, fixture, iterations, warmup] =>
      pure (mode, fixture,
        ← parseNatural "iterations" iterations,
        ← parseNatural "warmup" warmup)
    | _ => throw (IO.userError <|
        "usage: frontend_bind_encoder_bench (reference|candidate|cached) " ++
          "(get|list|insert|update|delete|null-mixed|unicode-nul|empty|" ++
          "count-edge|length-edge) iterations warmup")
  let mode ← match modeName with
    | "reference" => pure Mode.reference
    | "candidate" => pure Mode.candidate
    | "cached" => pure Mode.cached
    | _ => throw (IO.userError "mode must be reference, candidate, or cached")
  let some fixture := fixture? fixtureName
    | throw (IO.userError "unknown fixture")
  if mode matches .cached then
    unless fixture.portal.isEmpty do
      throw (IO.userError "cached mode requires the production unnamed portal")
  let encoded := Frontend.EncodedUtf8.ofString fixture.statement

  let semanticCases ← validateCorpus
  let candidate := encodeCandidate fixture
  let digest := frameToken candidate
  unless digest != 0 do
    throw (IO.userError s!"{fixture.label}: selected fixture digest is zero")
  let warmupChecksum := runIterations mode fixture encoded warmup
  unless warmupChecksum == digest * UInt64.ofNat warmup do
    throw (IO.userError s!"{fixture.label}: warmup checksum mismatch")
  let checksum := runIterations mode fixture encoded iterations
  let expected := digest * UInt64.ofNat iterations
  unless checksum == expected do
    throw (IO.userError s!"checksum {checksum} != expected {expected}")
  IO.println <| s!"benchmark=postgres_frontend_bind_direct_v2 mode={modeName} " ++
    s!"fixture={fixture.label} wire_size={candidate.size} " ++
    s!"param_formats={fixture.paramFormats.size} params={fixture.params.size} " ++
    s!"result_formats={fixture.resultFormats.size} binds_per_iteration=1 " ++
    s!"token_reads_per_bind=4 iterations={iterations} warmup={warmup} " ++
    s!"checksum={checksum}"
  IO.println <| s!"frontend_bind_validation=pass cases={semanticCases} " ++
    "acme_shapes=5 controls=5 wire=exact reference=candidate cached_unnamed=exact " ++
      "expected=pass"
