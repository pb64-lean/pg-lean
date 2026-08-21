import Pg.Protocol.Frontend

open Pg.Protocol

/-!
Exact differential coverage for the direct Bind encoder.  `bindReference`
freezes the former compositional implementation independently of production.
The small corpus crosses strings, formats, NULL/value layouts, and result
formats; directed controls cover UInt16 count truncation and practical payload
length boundaries without requiring multi-gigabyte allocations.
-/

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
  Frontend.bind portal statement paramFormats params resultFormats

private def bytesOfSize (size seed : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity size
  for index in [0:size] do
    out := out.push (UInt8.ofNat (seed + index))
  return out

private structure BindCase where
  label : String
  portal : String
  statement : String
  paramFormats : Array UInt16
  params : Array (Option ByteArray)
  resultFormats : Array UInt16

private def portals : Array String :=
  let nul := String.singleton (Char.ofNat 0)
  #["", "p", nul, "portal" ++ nul ++ "tail", "π🚀",
    String.ofList (List.replicate 128 'p')]

private def statements : Array String :=
  let nul := String.singleton (Char.ofNat 0)
  #["", "s", "statement", "名" ++ nul ++ "🚀",
    String.ofList (List.replicate 128 's')]

private def formatCases : Array (Array UInt16) :=
  #[#[], #[0], #[1], #[0, 1, 0xffff]]

private def paramCases : Array (Array (Option ByteArray)) :=
  #[#[], #[none], #[some ByteArray.empty], #[some (bytesOfSize 1 17)],
    #[none, some (bytesOfSize 3 91), none],
    #[some (bytesOfSize 255 7), some (bytesOfSize 256 11)]]

private def resultFormatCases : Array (Array UInt16) :=
  #[#[], #[0], #[1], #[1, 0, 1, 0xffff]]

private def expectBind (testCase : BindCase) : IO Unit := do
  let reference := bindReference testCase.portal testCase.statement
    testCase.paramFormats testCase.params testCase.resultFormats
  let candidate := bindCandidate testCase.portal testCase.statement
    testCase.paramFormats testCase.params testCase.resultFormats
  unless candidate == reference do
    throw (IO.userError s!"{testCase.label}: wire bytes differ")
  if testCase.portal.isEmpty then
    let cached := Frontend.bindUnnamedUtf8
      (Frontend.EncodedUtf8.ofString testCase.statement)
      testCase.paramFormats testCase.params testCase.resultFormats
    unless cached == reference do
      throw (IO.userError s!"{testCase.label}: cached-name wire bytes differ")
  unless candidate.size >= 5 do
    throw (IO.userError s!"{testCase.label}: frame shorter than header")
  unless candidate.get! 0 == FrontendTag.bind.toUInt8 do
    throw (IO.userError s!"{testCase.label}: wrong Bind tag")
  let some length := getUInt32? candidate 1
    | throw (IO.userError s!"{testCase.label}: missing length field")
  unless length.toNat + 1 == candidate.size do
    throw (IO.userError s!"{testCase.label}: length field does not cover frame")

private def directedCases : Array BindCase :=
  let statement := "pgx_" ++ String.ofList (List.replicate 48 's')
  #[
    { label := "value length 0", portal := "", statement,
      paramFormats := #[1], params := #[some ByteArray.empty], resultFormats := #[] },
    { label := "value length 1", portal := "", statement,
      paramFormats := #[1], params := #[some (bytesOfSize 1 1)], resultFormats := #[] },
    { label := "value length 255", portal := "", statement,
      paramFormats := #[1], params := #[some (bytesOfSize 255 2)], resultFormats := #[] },
    { label := "value length 256", portal := "", statement,
      paramFormats := #[1], params := #[some (bytesOfSize 256 3)], resultFormats := #[] },
    { label := "value length 65535", portal := "", statement,
      paramFormats := #[1], params := #[some (bytesOfSize 65535 4)], resultFormats := #[] },
    { label := "value length 65536", portal := "", statement,
      paramFormats := #[1], params := #[some (bytesOfSize 65536 5)], resultFormats := #[] },
    { label := "cstring length 255/256",
      portal := String.ofList (List.replicate 255 'p'),
      statement := String.ofList (List.replicate 256 's'),
      paramFormats := #[], params := #[], resultFormats := #[] }
  ]

def main : IO Unit := do
  let mut smallCount := 0
  for portal in portals do
    for statement in statements do
      for paramFormats in formatCases do
        for params in paramCases do
          for resultFormats in resultFormatCases do
            expectBind {
              label := s!"small {smallCount}"
              portal, statement, paramFormats, params, resultFormats
            }
            smallCount := smallCount + 1

  let mut directedCount := 0
  for testCase in directedCases do
    expectBind testCase
    directedCount := directedCount + 1

  /- The old encoder truncates the advertised counts through `UInt16.ofNat`
  while still emitting every element.  Preserve that behavior on both sides
  of the boundary instead of silently introducing validation. -/
  for count in #[65535, 65536, 65537] do
    expectBind {
      label := s!"parameter format count {count}", portal := "", statement := "s"
      paramFormats := Array.replicate count 1, params := #[], resultFormats := #[]
    }
    expectBind {
      label := s!"result format count {count}", portal := "", statement := "s"
      paramFormats := #[], params := #[], resultFormats := Array.replicate count 1
    }
    expectBind {
      label := s!"parameter count {count}", portal := "", statement := "s"
      paramFormats := #[], params := Array.replicate count none, resultFormats := #[]
    }
    directedCount := directedCount + 3

  unless smallCount ==
      portals.size * statements.size * formatCases.size * paramCases.size *
        resultFormatCases.size do
    throw (IO.userError "small differential case count mismatch")
  unless directedCount == directedCases.size + 9 do
    throw (IO.userError "directed differential case count mismatch")
  IO.println <| s!"frontend Bind differential tests pass: small={smallCount} " ++
    s!"directed={directedCount} count_edges=9 wire=exact"
