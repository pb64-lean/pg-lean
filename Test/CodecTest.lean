import Pg.Types.Codec
import Test.Support.Hex

/-!
Codec known-answer tests: text and binary wire formats for the core type set,
including NULL/Option handling, PG-epoch temporal conversions, numeric
base-10000 layout, interval triples, and 1-D arrays.
-/

open Pg
open Pg.TestSupport
open Std.Time

def expect (cond : Bool) (msg : String) : IO Unit := do
  unless cond do throw (IO.userError msg)

def expectOk [BEq α] [Repr α] (got : Except String α) (want : α) (label : String) : IO Unit := do
  match got with
  | .ok v =>
    unless v == want do
      throw (IO.userError s!"{label}: got {repr v}, want {repr want}")
  | .error e => throw (IO.userError s!"{label}: unexpected error {e}")

def expectErr (got : Except String α) (label : String) : IO Unit := do
  match got with
  | .ok _ => throw (IO.userError s!"{label}: expected error, got ok")
  | .error _ => pure ()

def expectSame [BEq α] [Repr α] (got want : Except String α) (label : String) : IO Unit := do
  match got, want with
  | .ok actual, .ok expected =>
      unless actual == expected do
        throw (IO.userError s!"{label}: got {repr actual}, want {repr expected}")
  | .error actual, .error expected =>
      unless actual == expected do
        throw (IO.userError s!"{label}: got error {actual}, want error {expected}")
  | .ok actual, .error expected =>
      throw (IO.userError s!"{label}: got {repr actual}, want error {expected}")
  | .error actual, .ok expected =>
      throw (IO.userError s!"{label}: got error {actual}, want {repr expected}")

def dText (α : Type) [PgDecode α] (oid : UInt32) (s : String) : Except String α :=
  PgDecode.decodeText oid s

def dBin (α : Type) [PgDecode α] (oid : UInt32) (b : ByteArray) : Except String α :=
  PgDecode.decodeBinary oid b

/-- Keep the ownership boundary out of the test caller so returning the exact
borrowed payload exercises the increment required at an escape point. -/
@[noinline] def decodeOwnedBytea (value : Option ByteArray) : Except String ByteArray :=
  decodeValue Oid.bytea 1 value

/-- Introduce the proof from a runtime fixture without baking a second decoder
into the test.  The failure branch makes a malformed fixture fail distinctly
instead of silently exercising the compatibility decoder's missing-cell path. -/
def decodeRetainedAt (α : Type) [PgDecode α] [PgDecodeSpan α]
    (oid : UInt32) (format : UInt16) (row : Protocol.DataRowSpans)
    (index : Nat) : Except String α :=
  if h : index < row.size then
    decodeDataRowValueAt (α := α) oid format row index h
  else
    throw s!"test fixture has no retained column {index}"

/-- Exercise the fixed binary entry point using a runtime fixture proof. -/
def decodeRetainedBinaryAt (α : Type) [PgDecode α] [PgDecodeSpan α]
    (oid : UInt32) (row : Protocol.DataRowSpans) (index : Nat) : Except String α :=
  if h : index < row.size then
    decodeDataRowBinaryAt (α := α) oid row index h
  else
    throw s!"test fixture has no retained column {index}"

/-- Exercise the fixed text entry point using a runtime fixture proof. -/
def decodeRetainedTextAt (α : Type) [PgDecode α]
    (oid : UInt32) (row : Protocol.DataRowSpans) (index : Nat) : Except String α :=
  if h : index < row.size then
    decodeDataRowTextAt (α := α) oid row index h
  else
    throw s!"test fixture has no retained column {index}"

/-- A downstream-style positional `PgDecode.mk` declaration. Its continued
compilation pins the established three-field constructor shape, while the
generic `PgDecodeSpan` instance supplies exact-cell fallback automatically. -/
structure LegacyBinary where
  bytes : ByteArray
  deriving Repr, BEq

instance : PgDecode LegacyBinary := PgDecode.mk
  (fun _ text => pure ⟨text.toUTF8⟩)
  (fun _ bytes => pure ⟨bytes⟩)
  (throw "legacy binary does not accept NULL")

/-- Fixed-format entry points preserve the dynamic decoder's complete value
or error after a prepared batch has selected format 1 or 0 once. -/
def testFixedDataRowFormats (spanValues invalidUtf8Span : Protocol.DataRowSpans) :
    IO Unit := do
  expectSame
    (decodeRetainedBinaryAt Int64 Oid.int8 spanValues 1)
    (decodeRetainedAt Int64 Oid.int8 1 spanValues 1)
    "fixed binary span int8"
  expectSame
    (decodeRetainedBinaryAt LegacyBinary Oid.bytea spanValues 4)
    (decodeRetainedAt LegacyBinary Oid.bytea 1 spanValues 4)
    "fixed binary span generic fallback"
  expectSame
    (decodeRetainedBinaryAt (Option Int) Oid.int8 spanValues 5)
    (decodeRetainedAt (Option Int) Oid.int8 1 spanValues 5)
    "fixed binary span NULL option"
  expectSame
    (decodeRetainedBinaryAt Int Oid.int8 spanValues 5)
    (decodeRetainedAt Int Oid.int8 1 spanValues 5)
    "fixed binary span rejected NULL"
  expectSame
    (decodeRetainedBinaryAt Int64 Oid.int8 spanValues 0)
    (decodeRetainedAt Int64 Oid.int8 1 spanValues 0)
    "fixed binary span codec error"
  expectSame
    (decodeRetainedTextAt String Oid.text spanValues 0)
    (decodeRetainedAt String Oid.text 0 spanValues 0)
    "fixed text span nonempty"
  expectSame
    (decodeRetainedTextAt LegacyBinary Oid.text spanValues 0)
    (decodeRetainedAt LegacyBinary Oid.text 0 spanValues 0)
    "fixed text span custom codec"
  expectSame
    (decodeRetainedTextAt String Oid.text spanValues 6)
    (decodeRetainedAt String Oid.text 0 spanValues 6)
    "fixed text span empty"
  expectSame
    (decodeRetainedTextAt (Option String) Oid.text spanValues 5)
    (decodeRetainedAt (Option String) Oid.text 0 spanValues 5)
    "fixed text span NULL option"
  expectSame
    (decodeRetainedTextAt String Oid.text invalidUtf8Span 0)
    (decodeRetainedAt String Oid.text 0 invalidUtf8Span 0)
    "fixed text span invalid UTF-8"

def encText (α : Type) [PgEncode α] (x : α) : String :=
  match PgEncode.encode x with
  | some bytes => (String.fromUTF8? bytes).getD "<bad utf8>"
  | none => "<null>"

/-- Reference implementations retained in the test so the exact-width fast
paths are checked against the former width-polymorphic semantics, including
the complete error value. -/
def legacyInt64Binary (b : ByteArray) : Except String Int64 := do
  pure (Int64.ofInt (← rdIntAny b))

def legacyInt32Binary (b : ByteArray) : Except String Int32 := do
  pure (Int32.ofInt (← intInRange (← rdIntAny b) (-2147483648) 2147483647 "int4"))

def legacyInt16Binary (b : ByteArray) : Except String Int16 := do
  pure (Int16.ofInt (← intInRange (← rdIntAny b) (-32768) 32767 "int2"))

def expectParam (α : Type) [PgEncode α] (x : α) (oid : UInt32)
    (bytes : ByteArray) (label : String) : IO Unit := do
  expect (PgEncode.format α == 1) s!"{label}: format code"
  expect (PgEncode.typeOid α == oid) s!"{label}: type OID"
  match PgEncode.encode x with
  | none => throw (IO.userError s!"{label}: unexpectedly encoded NULL")
  | some got =>
    expect (got.size == bytes.size)
      s!"{label}: width {got.size}, want {bytes.size}"
    expect (got == bytes)
      s!"{label}: got {hexDump got}, want {hexDump bytes}"

def main : IO Unit := do
  -- ── integers ────────────────────────────────────────────────────────────
  expectOk (dText Int 0 "-42") (-42) "int text"
  expectErr (dText Int 0 "4x2") "int text junk"
  expectErr (dText Int 0 "-4_2") "int digit separator"
  expectErr (dText Int16 Oid.int2 "4_2") "int2 digit separator"
  expectErr (dText Int32 Oid.int4 "-4_2") "int4 digit separator"
  expectErr (dText Int64 Oid.int8 "4_2") "int8 digit separator"
  expectOk (dBin Int 0 (hex "00 2a")) 42 "int2 binary widen"
  expectOk (dBin Int 0 (hex "ff ff ff ff ff ff ff f6")) (-10) "int8 binary negative"
  expectOk (dBin Int64 0 (hex "00 2a")) 42 "int2 binary widen to int64"
  expectOk (dBin Int32 0 (hex "00 2a")) 42 "int2 binary widen to int32"
  expectOk (dBin Int64 0 (hex "7f ff ff ff ff ff ff ff")) 9223372036854775807 "int8 max"
  expectOk (dBin Int32 0 (hex "80 00 00 00")) (-2147483648) "int4 min"
  expectErr (dText Int32 0 "2147483648") "int4 range"
  expectErr (dText Int16 0 "40000") "int2 range"
  expectErr (dBin Int 0 (hex "01 02 03")) "int bad width"
  let maxOid := hex "ff ff ff ff"
  expectOk (dBin Int Oid.oid maxOid) 4294967295 "unsigned oid"
  expectOk (dBin Int64 Oid.oid maxOid) 4294967295 "unsigned oid widened"
  expectOk ((dBin Int Oid.oid maxOid).map (encText Int)) "4294967295" "render max oid"
  expectErr (dBin Int32 Oid.oid maxOid) "unsigned oid overflows int4"
  expectErr (dBin Int Oid.oid (hex "ff ff")) "truncated oid"
  expectOk (dBin Int Oid.int4 maxOid) (-1) "same bytes as signed int4"
  let oidRow := Protocol.DataRowSpans.ofCells #[some (ascii "guard"), some maxOid]
  expectOk (decodeRetainedBinaryAt Int Oid.oid oidRow 1) 4294967295 "unsigned oid span"
  expectOk (decodeRetainedBinaryAt Int64 Oid.oid oidRow 1) 4294967295 "widened oid span"
  expectErr (decodeRetainedBinaryAt Int32 Oid.oid oidRow 1) "oid span overflows int4"
  let integerBinaryCorpus := #[
    hex "", hex "80", hex "00 00", hex "80 00", hex "ff ff", hex "7f ff",
    hex "01 02 03", hex "00 00 00 00", hex "80 00 00 00", hex "ff ff ff ff",
    hex "7f ff ff ff", hex "00 00 80 00", hex "00 00 00 80 00 00 00",
    hex "00 00 00 00 00 00 00 00", hex "80 00 00 00 00 00 00 00",
    hex "ff ff ff ff ff ff ff ff", hex "7f ff ff ff ff ff ff ff",
    hex "00 00 00 00 80 00 00 00", hex "00 00 00 00 00 00 00 00 00"]
  for bytes in integerBinaryCorpus do
    let suffix := hexDump bytes
    expectSame (dBin Int64 0 bytes) (legacyInt64Binary bytes)
      s!"int64 binary differential [{suffix}]"
    expectSame (dBin Int32 0 bytes) (legacyInt32Binary bytes)
      s!"int32 binary differential [{suffix}]"
    expectSame (dBin Int16 0 bytes) (legacyInt16Binary bytes)
      s!"int16 binary differential [{suffix}]"
  expect (encText Int (-7) == "-7") "int encode"

  -- Binary integer parameters are explicit wrappers.  The ordinary
  -- instances remain text so container/domain renderers do not change.
  expect (PgEncode.format Int16 == 0) "int2 default remains text"
  expect (PgEncode.format Int32 == 0) "int4 default remains text"
  expect (PgEncode.format Int64 == 0) "int8 default remains text"
  expect (encText Int16 (-2) == "-2") "int2 text preserved"
  expect (encText Int32 (-2) == "-2") "int4 text preserved"
  expect (encText Int64 (-2) == "-2") "int8 text preserved"
  expectParam BinaryInt16 (binaryInt16 (-2)) 21 (hex "ff fe") "binary int2 -2"
  expectParam BinaryInt32 (binaryInt32 (-2)) 23 (hex "ff ff ff fe") "binary int4 -2"
  expectParam BinaryInt64 (binaryInt64 (-2)) 20
    (hex "ff ff ff ff ff ff ff fe") "binary int8 -2"
  expectParam BinaryInt16 (binaryInt16 Int16.minValue) 21 (hex "80 00") "binary int2 min"
  expectParam BinaryInt32 (binaryInt32 Int32.minValue) 23
    (hex "80 00 00 00") "binary int4 min"
  expectParam BinaryInt64 (binaryInt64 Int64.minValue) 20
    (hex "80 00 00 00 00 00 00 00") "binary int8 min"

  -- ── floats ──────────────────────────────────────────────────────────────
  expectOk (dBin Float 0 (hex "3f f8 00 00 00 00 00 00")) 1.5 "float8 binary"
  expectOk (dBin Float 0 (hex "c0 20 00 00")) (-2.5) "float4 binary"
  expectOk (dText Float 0 "1.5") 1.5 "float text"
  expectOk (dText Float 0 "-1.5e2") (-150.0) "float text exponent"
  expectOk (dText Float Oid.float8 "1e+20") 1e20 "positive float exponent"
  expectOk (dText Float Oid.float8 "1E-7") 1e-7 "uppercase float exponent"
  expectOk (dText Float Oid.float8 "+1.25E+2") 125.0 "signed mantissa and exponent"
  expectOk (dText Float Oid.float8 ".5") 0.5 "float without integer digits"
  expectOk (dText Float Oid.float8 "1.") 1.0 "float without fractional digits"
  for bad in ["1E2e3", "1e+", "1e+-2", "e10", ".", "1.2_3", "1_0.0", "1e1_0",
              "1e+1_0", "1E-1_0", "1_.2", "1._2", "1.２"] do
    expectErr (dText Float Oid.float8 bad) s!"bad float {bad}"
  -- Check the bits, including signed zero, subnormals, the smallest normal,
  -- adjacent values and the largest finite number in both directions.
  for x in [1e-7, 1e20, 0.1, 0.0, 1.0, 1.0000000000000002, 3.141592653589793,
            Float.ofBits 1, Float.ofBits 0x000fffffffffffff,
            Float.ofBits 0x0010000000000000, Float.ofBits 0x7fefffffffffffff, floatInf] do
    for v in [x, -x] do
      let wire := encText Float v
      expectOk ((dText Float Oid.float8 wire).map Float.toBits) v.toBits
        s!"float bit roundtrip {wire}"
  expect (encText Float floatNan == "NaN") "float NaN encoding"
  expectOk (dText Float 0 "0.25") 0.25 "float text fraction"
  match dText Float 0 "NaN" with
  | .ok v => expect v.isNaN "float NaN"
  | .error e => throw (IO.userError s!"float NaN: {e}")
  match dText Float 0 "-Infinity" with
  | .ok v => expect (v < 0 && v.isInf) "float -inf"
  | .error e => throw (IO.userError s!"float -inf: {e}")
  expectErr (dText Float 0 "abc") "float junk"

  -- ── bool, string, bytea ─────────────────────────────────────────────────
  expectOk (dText Bool 0 "t") true "bool t"
  expectOk (dText Bool 0 "f") false "bool f"
  expectOk (dBin Bool 0 (hex "01")) true "bool binary"
  expectErr (dBin Bool 0 (hex "01 00")) "bool width"
  expectOk (dText String Oid.text "héllo") "héllo" "string text"
  expectOk (dBin String Oid.text (ascii "plain")) "plain" "string binary"
  expectOk (dBin String Oid.uuid (hex "a0 ee bc 99 9c 0b 4e f8 bb 6d 6b b9 bd 38 0a 11"))
    "a0eebc99-9c0b-4ef8-bb6d-6bb9bd380a11" "uuid binary"
  expectErr (dBin String Oid.uuid (hex "00 01")) "uuid width"
  expectOk (dBin String Oid.jsonb (hex "01" ++ ascii "{\"a\":1}")) "{\"a\":1}" "jsonb version strip"
  expectErr (dBin String Oid.jsonb (hex "02" ++ ascii "{}")) "jsonb bad version"
  expectOk (dText ByteArray 0 "\\xdeadbeef") (hex "de ad be ef") "bytea text"
  expectErr (dText ByteArray 0 "deadbeef") "bytea missing prefix"
  expectOk (dBin ByteArray 0 (hex "00 ff")) (hex "00 ff") "bytea binary"
  expectOk (decodeOwnedBytea (some (hex "de ad be ef"))) (hex "de ad be ef")
    "borrowed bytea escape"

  -- Span decoding reads nonzero-offset cells from one retained DataRow owner.
  -- The bytea result must be the exact cell, never the surrounding payload.
  let spanValues := Protocol.DataRowSpans.ofCells #[
    some (ascii "guard"),
    some (hex "ff ff ff ff ff ff ff f6"),
    some (hex "80 00 00 00"),
    some (hex "ff fe"),
    some (hex "de ad be ef"),
    none,
    some ByteArray.empty]
  expectOk (decodeDataRowValue (α := Int64) Oid.int8 1 spanValues 1) (-10)
    "span int8 at nonzero offset"
  let spanInt64Owner := hex (
    "aa " ++
    "7f ff ff ff ff ff ff ff " ++
    "80 00 00 00 00 00 00 00 " ++
    "ff ff ff ff ff ff ff ff")
  expectOk (PgDecodeSpan.decodeBinarySpan (α := Int64) Oid.int8 spanInt64Owner 1 8)
    9223372036854775807 "span direct int8 max"
  expectOk (PgDecodeSpan.decodeBinarySpan (α := Int64) Oid.int8 spanInt64Owner 9 8)
    (-9223372036854775808) "span direct int8 min"
  expectOk (PgDecodeSpan.decodeBinarySpan (α := Int64) Oid.int8 spanInt64Owner 17 8)
    (-1) "span direct int8 negative one"
  expectSame
    (PgDecodeSpan.decodeBinarySpan (α := Int64) Oid.int8 (hex "aa 00 00 00 00 00 00 00") 1 8)
    (.error "truncated int64") "span direct int8 truncated owner"
  expectSame
    (PgDecodeSpan.decodeBinarySpan (α := Int64) Oid.int8 spanInt64Owner 1 7)
    (.error "unexpected integer width 7") "span direct int8 unexpected width"
  expectOk (decodeDataRowValue (α := Int32) Oid.int4 1 spanValues 2)
    (-2147483648) "span int4 at nonzero offset"
  expectOk (decodeDataRowValue (α := Int16) Oid.int2 1 spanValues 3) (-2)
    "span int2 at nonzero offset"
  expectOk (decodeDataRowValue (α := ByteArray) Oid.bytea 1 spanValues 4)
    (hex "de ad be ef") "span bytea exact slice"
  expectOk (decodeDataRowValue (α := LegacyBinary) Oid.bytea 1 spanValues 4)
    ⟨hex "de ad be ef"⟩ "generic span fallback exact slice"
  expectOk (decodeDataRowValue (α := Option Int) Oid.int8 1 spanValues 5) none
    "span NULL option"
  expectOk (decodeDataRowValue (α := String) Oid.text 0 spanValues 6) ""
    "span empty text is not NULL"
  expectErr (decodeDataRowValue (α := Int) Oid.int8 1 spanValues 7)
    "span missing column"

  -- A caller that already proved the row arity sees exactly the compatibility
  -- decoder's value or complete error, while each packed descriptor is the
  -- successful result of the former optional lookup.
  for index in [0:spanValues.size] do
    if h : index < spanValues.size then
      expect (spanValues.spans[index]? == some (spanValues.spanAt index h))
        s!"proof-indexed span accessor {index}"
  expectSame
    (decodeRetainedAt Int64 Oid.int8 1 spanValues 1)
    (decodeDataRowValue (α := Int64) Oid.int8 1 spanValues 1)
    "proof-indexed span int8"
  expectSame
    (decodeRetainedAt String Oid.text 0 spanValues 0)
    (decodeDataRowValue (α := String) Oid.text 0 spanValues 0)
    "proof-indexed span nonempty text"
  expectSame
    (decodeRetainedAt ByteArray Oid.bytea 1 spanValues 4)
    (decodeDataRowValue (α := ByteArray) Oid.bytea 1 spanValues 4)
    "proof-indexed span bytea"
  expectSame
    (decodeRetainedAt LegacyBinary Oid.bytea 1 spanValues 4)
    (decodeDataRowValue (α := LegacyBinary) Oid.bytea 1 spanValues 4)
    "proof-indexed span generic fallback"
  expectSame
    (decodeRetainedAt (Option Int) Oid.int8 1 spanValues 5)
    (decodeDataRowValue (α := Option Int) Oid.int8 1 spanValues 5)
    "proof-indexed span NULL"
  expectSame
    (decodeRetainedAt Int Oid.int8 1 spanValues 5)
    (decodeDataRowValue (α := Int) Oid.int8 1 spanValues 5)
    "proof-indexed span rejected NULL"
  expectSame
    (decodeRetainedAt String Oid.text 0 spanValues 6)
    (decodeDataRowValue (α := String) Oid.text 0 spanValues 6)
    "proof-indexed span empty text"
  expectSame
    (decodeRetainedAt Int64 Oid.int8 1 spanValues 0)
    (decodeDataRowValue (α := Int64) Oid.int8 1 spanValues 0)
    "proof-indexed span binary codec error"
  let invalidUtf8Span := Protocol.DataRowSpans.ofCells #[some (hex "ff fe")]
  expectSame
    (decodeRetainedAt String Oid.text 0 invalidUtf8Span 0)
    (decodeDataRowValue (α := String) Oid.text 0 invalidUtf8Span 0)
    "proof-indexed span invalid UTF-8"

  testFixedDataRowFormats spanValues invalidUtf8Span

  -- ── NULL and Option ─────────────────────────────────────────────────────
  expectOk (decodeValue (α := Option Int) 0 0 none) none "null option"
  expectErr (decodeValue (α := Int) 0 0 none) "null non-option"
  expectOk (decodeValue (α := Option String) Oid.text 0 (some ByteArray.empty))
    (some "") "empty string is not NULL"

  -- ── temporal ────────────────────────────────────────────────────────────
  expectOk (dText PlainDate 0 "2024-01-15")
    (PlainDate.ofEpochDay (uv (8780 + pgEpochDays))) "date text"
  expectOk (dBin PlainDate 0 (hex "00 00 22 4c"))
    (PlainDate.ofEpochDay (uv (8780 + pgEpochDays))) "date binary"
  expect (encText PlainDate (PlainDate.ofEpochDay (uv (8780 + pgEpochDays)))
    == "2024-01-15") "date render"
  expectErr (dText PlainDate 0 "infinity") "date infinity text"
  expectErr (dBin PlainDate 0 (hex "7f ff ff ff")) "date infinity binary"
  expectErr (dText PlainDate 0 "2024-02-30") "date invalid day"

  expectOk (dText PlainTime 0 "13:04:05.5")
    (PlainTime.ofNanoseconds (uv 47045500000000)) "time text"
  expectOk (dBin PlainTime 0 (hex "00 00 00 0a f4 21 5c 60"))
    (PlainTime.ofNanoseconds (uv 47045500000000)) "time binary"
  expect (encText PlainTime (PlainTime.ofNanoseconds (uv 47045500000000))
    == "13:04:05.500000") "time render"
  let endOfDay := putInt64BE 86400000000
  expectOk (dBin PgTime Oid.time endOfDay) .endOfDay "binary end of day"
  expectOk (dText PgTime Oid.time "24:00:00.000000") .endOfDay "text end of day"
  expect (encText PgTime .endOfDay == "24:00:00") "render end of day"
  expectOk (dBin PgTime Oid.time (putInt64BE 0)) (.time PlainTime.midnight) "midnight"
  expectErr (dBin PlainTime Oid.time endOfDay) "PlainTime cannot wrap end of day"
  expectErr (dText PlainTime Oid.time "24:00:00") "PlainTime text cannot wrap end of day"
  expectErr (dBin PgTime Oid.time (putInt64BE (-1))) "negative time"
  expectErr (dBin PgTime Oid.time (putInt64BE 86400000001)) "overlong day"
  expectErr (dText PgTime Oid.time "24:00:00.000001") "nonzero fraction at hour 24"
  expectErr (dText PgTime Oid.time "00:00:00.123456789_0") "bad fraction past nanoseconds"

  -- timestamp: binary 1,000,000 µs past the PG epoch = 2000-01-01 00:00:01
  expect (encText PlainDateTime (dateTimeOfPgMicros 1000000)
    == "2000-01-01 00:00:01") "timestamp epoch"
  expectOk (dBin PlainDateTime 0 (hex "00 00 00 00 00 0f 42 40"))
    (dateTimeOfPgMicros 1000000) "timestamp binary"
  expectOk (dText PlainDateTime 0 "2000-01-01 00:00:01")
    (dateTimeOfPgMicros 1000000) "timestamp text"
  expectOk (dText PlainDateTime Oid.timestamp "1999-12-31 24:00:00")
    (dateTimeOfPgMicros 0) "timestamp end of day carries date"
  expectErr (dBin PlainDateTime 0 (hex "7f ff ff ff ff ff ff ff")) "timestamp infinity"

  -- timestamptz: +02 offset shifts to UTC
  expectOk (splitZoneSuffix "1900-01-01 00:00:00+00:09:21")
    ("1900-01-01 00:00:00", 561) "zone offset seconds"
  expectOk (splitZoneSuffix "1900-01-01 00:00:00-00:09:21")
    ("1900-01-01 00:00:00", -561) "negative zone offset seconds"
  expectErr (splitZoneSuffix "1900-01-01 00:00:00+00:09:60") "invalid zone seconds"
  expectOk (dText Timestamp Oid.timestamptz "1970-01-01 00:09:21+00:09:21")
    (Timestamp.ofNanosecondsSinceUnixEpoch (uv 0)) "sub-minute offset to UTC"
  match dText Timestamp 0 "2024-01-15 10:00:00+02" with
  | .error e => throw (IO.userError s!"tstz text: {e}")
  | .ok ts =>
    expect (encText Timestamp ts == "2024-01-15 08:00:00+00") "tstz offset to UTC"
  match dText Timestamp 0 "2024-01-15 03:30:00-05:30" with
  | .error e => throw (IO.userError s!"tstz negative offset: {e}")
  | .ok ts =>
    expect (encText Timestamp ts == "2024-01-15 09:00:00+00") "tstz negative offset"
  expectOk (dBin Timestamp 0 (hex "00 00 00 00 00 0f 42 40"))
    (Timestamp.ofNanosecondsSinceUnixEpoch (uv ((pgEpochSeconds + 1) * 1000000000)))
    "tstz binary"

  -- ── numeric ─────────────────────────────────────────────────────────────
  for s in ["0", "42", "-1.5", "0.00001", "12345.678", "9999.9999", "1000000",
            "0.000", "123456789012345678901234567890.1"] do
    match PgNumeric.fromString s with
    | .error e => throw (IO.userError s!"numeric parse {s}: {e}")
    | .ok n =>
      expect (n.toString == s) s!"numeric roundtrip {s} (got {n.toString})"
      expectOk (dBin PgNumeric 0 n.toBinary) n s!"numeric binary roundtrip {s}"
  expectOk (dBin PgNumeric 0 (hex "00 03 00 01 00 00 00 03 00 01 09 29 1a 7c"))
    (⟨false, #[1, 2345, 6780], 1, 3, none⟩ : PgNumeric) "numeric binary KAT"
  match PgNumeric.fromString "NaN" with
  | .ok n => expect (n.special == some .nan && n.toString == "NaN") "numeric NaN"
  | .error e => throw (IO.userError s!"numeric NaN: {e}")
  match PgNumeric.fromString "-Infinity" with
  | .ok n =>
    expect (n.toString == "-Infinity") "numeric -inf"
    expectOk (dBin PgNumeric 0 n.toBinary) n "numeric -inf binary"
  | .error e => throw (IO.userError s!"numeric -inf: {e}")
  expectErr (PgNumeric.fromString "1e10") "numeric rejects e-notation"
  expectErr (PgNumeric.fromString "1.2_3") "numeric digit separator"
  for invalid in ["-.", ".", "+.", "", "-", "+", "  .  "] do
    expectErr (PgNumeric.fromString invalid) s!"numeric needs a digit [{invalid}]"
  expectOk ((PgNumeric.fromString "-.5").map PgNumeric.toString) "-0.5" "numeric fraction"
  for count in [32768, 65535] do
    let n : PgNumeric := { digits := Array.replicate count 9999, weight := 32767 }
    let wire := n.toBinary
    expect (wire.size == 8 + 2 * count) s!"numeric length {count}"
    expect (Protocol.getUInt16? wire 0 == some count.toUInt16) s!"numeric ndigits {count}"
    expectOk (dBin PgNumeric Oid.numeric wire) n s!"numeric unsigned count {count}"
    expectErr (dBin PgNumeric Oid.numeric (wire.extract 0 (wire.size - 1)))
      s!"numeric truncated digit {count}"
  expectErr (dBin PgNumeric Oid.numeric (hex "80 00 7f ff 00 00 00 00"))
    "numeric header with missing digits"
  expectErr (dBin PgNumeric Oid.numeric (hex "00 00 00 00 00 00 00 00 00 01"))
    "numeric trailing digit"
  -- the value-level direction `PgNumeric.fromString_toString` proves (the
  -- kernel cannot evaluate `natDigits`, so this half is checked at runtime)
  for n in [(⟨false, #[1, 2345, 6780], 1, 3, none⟩ : PgNumeric),
            ⟨true, #[5000], -1, 4, none⟩, ⟨false, #[], 0, 0, none⟩,
            ⟨false, #[], 0, 2, none⟩, ⟨true, #[12, 3400], 2, 0, none⟩] do
    expectOk (PgNumeric.fromString n.toString) n s!"numeric text roundtrip {n.toString}"

  -- ── interval ────────────────────────────────────────────────────────────
  expectOk (dText PgInterval 0 "1 year 2 mons 3 days 04:05:06.789")
    ⟨14, 3, 14706789000⟩ "interval text"
  expectOk (dText PgInterval 0 "-00:00:01.5") ⟨0, 0, -1500000⟩ "interval negative time"
  expectOk (dText PgInterval Oid.interval "-1 mons +2 days") ⟨-1, 2, 0⟩ "mixed signs"
  expectOk (dText PgInterval Oid.interval "-1 year +2 mons -3 days +00:00:01.25")
    ⟨-10, -3, 1250000⟩ "mixed signs with positive time"
  expectErr (dText PgInterval Oid.interval "-1 mons + days") "interval requires digits"
  expectErr (dText PgInterval Oid.interval "+1_0 days") "interval digit separator"
  expectErr (dText PgInterval Oid.interval "00:00:00.123456_7") "bad fraction past microseconds"
  expectOk (dText PgInterval 0 "00:00:00") ⟨0, 0, 0⟩ "interval zero"
  expectOk (dBin PgInterval 0 (hex "00 00 00 00 00 0f 42 40 00 00 00 00 00 00 00 00"))
    ⟨0, 0, 1000000⟩ "interval binary KAT"
  for iv in [(⟨14, 3, 14706789000⟩ : PgInterval), ⟨-2, -3, -5000001⟩, ⟨0, 0, 0⟩] do
    expectOk (dBin PgInterval 0 iv.toBinary) iv s!"interval binary roundtrip {iv.toString}"
    expectOk (dText PgInterval 0 iv.toString) iv s!"interval text roundtrip {iv.toString}"
  -- `PgInterval.fromString_toString` holds for every interval; spot-check the
  -- shapes with zero components, which take the other branches of `tokens`
  for iv in [(⟨5, 0, 0⟩ : PgInterval), ⟨0, 7, 0⟩, ⟨0, 0, -1⟩, ⟨-1, -1, -1⟩,
             ⟨0, 0, 90061000001⟩] do
    expectOk (PgInterval.fromString iv.toString) iv s!"interval text roundtrip {iv.toString}"

  -- ── arrays ──────────────────────────────────────────────────────────────
  expectOk (dText (Array Int) Oid.int4Array "{1,2,3}") #[1, 2, 3] "int array text"
  expectOk (dText (Array (Option Int)) Oid.int4Array "{1,NULL,3}")
    #[some 1, none, some 3] "int array with NULL"
  expectErr (dText (Array Int) Oid.int4Array "{1,NULL}") "NULL in strict array"
  expectOk (dText (Array String) Oid.textArray "{}") #[] "empty array"
  expectOk (dText (Array String) Oid.textArray "{plain,\"quo\\\"ted\",\"NULL\"}")
    #["plain", "quo\"ted", "NULL"] "quoted array elements"
  expectOk (dText (Array (Option String)) Oid.textArray "{NULL,\"NULL\"}")
    #[none, some "NULL"] "NULL vs quoted NULL"
  expectOk (dBin (Array (Option Int)) Oid.int4Array
    (hex "00 00 00 01 00 00 00 01 00 00 00 17 00 00 00 02 00 00 00 01 00 00 00 04 00 00 00 01 ff ff ff ff"))
    #[some 1, none] "array binary KAT"
  expectOk (dBin (Array Int) Oid.int4Array (hex "00 00 00 00 00 00 00 00 00 00 00 17"))
    #[] "array binary empty"
  let oneDim := hex "00 00 00 01 00 00 00 00 00 00 00 17"
  expectErr (dBin (Array Int) Oid.int4Array (oneDim ++ hex "ff ff ff ff"))
    "negative dimension with missing lower bound"
  expectErr (dBin (Array Int) Oid.int4Array (oneDim ++ hex "ff ff ff ff 00 00 00 01"))
    "negative dimension with complete header"
  expectErr (dBin (Array Int) Oid.int4Array (oneDim ++ hex "00 00 00 00 00 00 00"))
    "empty dimension missing final lower bound byte"
  expectOk (dBin (Array Int) Oid.int4Array (oneDim ++ hex "00 00 00 00 ff ff ff ff"))
    #[] "valid empty dimension with negative lower bound"
  expectErr (dBin (Array ByteArray) Oid.byteaArray
    (hex "00 00 00 01 00 00 00 00 00 00 00 11 00 00 00 01 00 00 00 01 ff ff ff fe"))
    "array element length below NULL sentinel"
  expectOk (dBin (Array Int) Oid.oidArray
    (hex "00 00 00 01 00 00 00 00 00 00 00 1a 00 00 00 01 00 00 00 01 00 00 00 04 ff ff ff ff"))
    #[4294967295] "unsigned oid array"
  expectErr (dText (Array Int) 0 "1,2") "not an array literal"
  -- the array renderer: every non-NULL element is quoted, so "NULL"-as-text
  -- survives, and quotes/backslashes are escaped
  expect (encText (Array (Option String)) #[some "a", none, some "NULL"]
    == "{\"a\",NULL,\"NULL\"}") "array text render"
  expect (encText (Array (Option String)) #[] == "{}") "empty array render"
  for a in [#[some "a", none, some "NULL"], #[], #[some "quo\"te\\back", some " sp "],
      #[none]] do
    expectOk (parseArrayText (renderArrayText a.toList)) a
      s!"array render/parse roundtrip {renderArrayText a.toList}"

  IO.println "all codec assertions passed"
