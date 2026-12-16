module

public import Pg.Protocol.Message

public section

namespace Pg
namespace Protocol
namespace Frontend

/-!
Typed frontend message encoders (post-startup, tagged). Startup-phase
encoders (`encodeStartup`, `encodeSSLRequest`, `encodeCancelRequest`) live in
`Message.lean` since they share the untagged framing.
-/

/-- Parse and Bind counts are unsigned two-byte fields. Validate the
arrays before allocating a payload or narrowing any of their lengths. -/
@[inline] def validateParseCount (oids : Array UInt32) : Except String Unit :=
  if oids.size < UInt16.size then .ok ()
  else .error "Parse accepts at most 65535 parameter types"

@[inline] def validateBindCounts (paramFormats : Array UInt16)
    (params : Array (Option ByteArray)) (resultFormats : Array UInt16) :
    Except String Unit :=
  if paramFormats.size ≥ UInt16.size then .error "Bind accepts at most 65535 parameter formats"
  else if params.size ≥ UInt16.size then .error "Bind accepts at most 65535 parameters"
  else if resultFormats.size ≥ UInt16.size then .error "Bind accepts at most 65535 result formats"
  else .ok ()

/-- `Parse`: named (or unnamed, `""`) prepared statement from SQL, with
optional parameter-type OIDs (0 or absent = infer). -/
def parse (name query : String) (paramTypeOids : Array UInt32 := #[]) :
    Except String ByteArray := do
  validateParseCount paramTypeOids
  let body := putCString (putCString ByteArray.empty name) query
  let body := putUInt16 body (UInt16.ofNat paramTypeOids.size)
  return frame .parse (paramTypeOids.foldl putUInt32 body)

/- Bind encoder internals. -/
private def appendCStringBytes (out bytes : ByteArray) : ByteArray :=
  (out ++ bytes).push 0

/- Avoid allocating a zero-capacity UTF-8 array for the unnamed portal (and
for any other empty CString) while retaining exactly the same bytes. -/
private def utf8OrEmpty (value : String) : ByteArray :=
  if value.isEmpty then ByteArray.empty else value.toUTF8

private theorem utf8OrEmpty_eq_toUTF8 (value : String) :
    utf8OrEmpty value = value.toUTF8 := by
  unfold utf8OrEmpty
  split
  next h =>
    have : value = "" := String.isEmpty_iff.mp h
    subst value
    simp only [String.toUTF8_eq_toByteArray, String.toByteArray_empty]
  next => rfl

/-- UTF-8 bytes indexed by the exact string they encode.  The equality proof
is erased, so compiled values have the same representation as `ByteArray`.
Keeping the index prevents a cached prepared-statement name from drifting away
from the `String` used to create it. -/
abbrev EncodedUtf8 (value : String) :=
  { bytes : ByteArray // bytes = value.toUTF8 }

/-- Cache the existing UTF-8 representation of a string. -/
@[inline, expose] def EncodedUtf8.ofString (value : String) : EncodedUtf8 value :=
  if h : value.isEmpty then
    ⟨ByteArray.empty, by
      have : value = "" := String.isEmpty_iff.mp h
      subst value
      simp only [String.toUTF8_eq_toByteArray, String.toByteArray_empty]⟩
  else
    ⟨value.toUTF8, rfl⟩

private def appendBindParam (out : ByteArray) : Option ByteArray → ByteArray
  | none => putInt32 out (-1)
  | some value => putUInt32 out (UInt32.ofNat value.size) ++ value

private def bindParamSize : Option ByteArray → Nat
  | none => 4
  | some value => 4 + value.size

/- Append only the Bind payload.  Taking an accumulator lets the executable
encoder place the payload directly after the final frame header. -/
private def appendBindBody (out portal statement : ByteArray)
    (paramFormats : Array UInt16) (params : Array (Option ByteArray))
    (resultFormats : Array UInt16) : ByteArray :=
  let out := appendCStringBytes (appendCStringBytes out portal) statement
  let out := putUInt16 out (UInt16.ofNat paramFormats.size)
  let out := paramFormats.foldl putUInt16 out
  let out := putUInt16 out (UInt16.ofNat params.size)
  let out := params.foldl appendBindParam out
  let out := putUInt16 out (UInt16.ofNat resultFormats.size)
  resultFormats.foldl putUInt16 out

/- Exact payload size after validating counts. -/
private def bindBodySize (portal statement : ByteArray)
    (paramFormats : Array UInt16) (params : Array (Option ByteArray))
    (resultFormats : Array UInt16) : Nat :=
  let size := portal.size + 1 + statement.size + 1
  let size := size + 2 + 2 * paramFormats.size + 2
  let size := params.foldl (fun size param => size + bindParamSize param) size
  size + 2 + 2 * resultFormats.size

/- The former compositional encoder remains the logical definition. -/
private def bindReference (portal statement : String) (paramFormats : Array UInt16)
    (params : Array (Option ByteArray)) (resultFormats : Array UInt16) : ByteArray :=
  let portal := portal.toUTF8
  let statement := statement.toUTF8
  frame .bind
    (appendBindBody ByteArray.empty portal statement paramFormats params resultFormats)

/- The production encoder owns one final array from the first tag byte onward.
The retained `2 * wireSize` capacity matches the capacity of the former Acme
hot-path frames while removing every intermediate body growth and the final
body-to-frame copy. -/
@[inline] private def bindBytesCandidate (portal statement : @& ByteArray)
    (paramFormats : Array UInt16 := #[])
    (params : Array (Option ByteArray) := #[])
    (resultFormats : Array UInt16 := #[]) : ByteArray :=
  let bodySize := bindBodySize portal statement paramFormats params resultFormats
  let wireSize := 1 + lengthFieldSize + bodySize
  let out := ByteArray.emptyWithCapacity (2 * wireSize)
  let out := out.push FrontendTag.bind.toUInt8
  let out := putUInt32 out (bodySize + lengthFieldSize).toUInt32
  appendBindBody out portal statement paramFormats params resultFormats

private def bindFrameCandidate (portal statement : String)
    (paramFormats : Array UInt16 := #[])
    (params : Array (Option ByteArray) := #[])
    (resultFormats : Array UInt16 := #[]) : ByteArray :=
  bindBytesCandidate (utf8OrEmpty portal) (utf8OrEmpty statement)
    paramFormats params resultFormats

private theorem appendCStringBytes_append_left (pre out bytes : ByteArray) :
    appendCStringBytes (pre ++ out) bytes =
      pre ++ appendCStringBytes out bytes := by
  simp only [appendCStringBytes, ByteArray.append_assoc, push_append_left]

private theorem foldl_append_left (items : Array α)
    (write : ByteArray → α → ByteArray)
    (hwrite : ∀ pre out item,
      write (pre ++ out) item = pre ++ write out item)
    (pre out : ByteArray) :
    items.foldl write (pre ++ out) =
      pre ++ items.foldl write out := by
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  induction items.toList generalizing out with
  | nil => simp
  | cons item rest ih =>
      simp only [List.foldl_cons]
      rw [hwrite, ih]

private theorem foldlPutUInt16_append_left (items : Array UInt16)
    (pre out : ByteArray) :
    items.foldl putUInt16 (pre ++ out) =
      pre ++ items.foldl putUInt16 out :=
  foldl_append_left items putUInt16 putUInt16_append_left pre out

private theorem appendBindParam_append_left (pre out : ByteArray)
    (param : Option ByteArray) :
    appendBindParam (pre ++ out) param =
      pre ++ appendBindParam out param := by
  cases param with
  | none => exact putInt32_append_left pre out (-1)
  | some value =>
      simp only [appendBindParam, putUInt32_append_left,
        ByteArray.append_assoc]

private theorem foldlBindParam_append_left (items : Array (Option ByteArray))
    (pre out : ByteArray) :
    items.foldl appendBindParam (pre ++ out) =
      pre ++ items.foldl appendBindParam out :=
  foldl_append_left items appendBindParam appendBindParam_append_left pre out

private theorem appendBindBody_append_left (pre out portal statement : ByteArray)
    (paramFormats : Array UInt16) (params : Array (Option ByteArray))
    (resultFormats : Array UInt16) :
    appendBindBody (pre ++ out) portal statement paramFormats params resultFormats =
      pre ++ appendBindBody out portal statement paramFormats params resultFormats := by
  simp only [appendBindBody, appendCStringBytes_append_left,
    putUInt16_append_left, foldlPutUInt16_append_left,
    foldlBindParam_append_left]

private theorem appendBindBody_eq_append_empty (out portal statement : ByteArray)
    (paramFormats : Array UInt16) (params : Array (Option ByteArray))
    (resultFormats : Array UInt16) :
    appendBindBody out portal statement paramFormats params resultFormats =
      out ++ appendBindBody ByteArray.empty portal statement paramFormats params
        resultFormats := by
  simpa only [ByteArray.append_empty] using
    appendBindBody_append_left out ByteArray.empty portal statement paramFormats
      params resultFormats

private theorem appendCStringBytes_size (out bytes : ByteArray) :
    (appendCStringBytes out bytes).size = out.size + bytes.size + 1 := by
  simp only [appendCStringBytes, ByteArray.size_push, ByteArray.size_append]

private theorem appendBindParam_size (out : ByteArray) (param : Option ByteArray) :
    (appendBindParam out param).size = out.size + bindParamSize param := by
  cases param with
  | none => simp only [appendBindParam, bindParamSize, putInt32_size]
  | some value =>
      simp only [appendBindParam, bindParamSize, ByteArray.size_append,
        putUInt32_size]
      omega

private theorem foldlWriter_size (items : Array α)
    (write : ByteArray → α → ByteArray) (itemSize : α → Nat)
    (hwrite : ∀ out item, (write out item).size = out.size + itemSize item)
    (out : ByteArray) :
    (items.foldl write out).size =
      items.foldl (fun size item => size + itemSize item) out.size := by
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  induction items.toList generalizing out with
  | nil => rfl
  | cons item rest ih =>
      simp only [List.foldl_cons]
      rw [ih, hwrite]

private theorem foldlPutUInt16_size (items : Array UInt16) (out : ByteArray) :
    (items.foldl putUInt16 out).size = out.size + 2 * items.size := by
  rw [foldlWriter_size items putUInt16 (fun _ => 2) putUInt16_size]
  simp only [Array.foldl_add_const]

private theorem foldlBindParam_size (items : Array (Option ByteArray))
    (out : ByteArray) :
    (items.foldl appendBindParam out).size =
      items.foldl (fun size param => size + bindParamSize param) out.size :=
  foldlWriter_size items appendBindParam bindParamSize appendBindParam_size out

private theorem appendBindBody_empty_size (portal statement : ByteArray)
    (paramFormats : Array UInt16) (params : Array (Option ByteArray))
    (resultFormats : Array UInt16) :
    (appendBindBody ByteArray.empty portal statement paramFormats params
      resultFormats).size =
      bindBodySize portal statement paramFormats params resultFormats := by
  simp only [appendBindBody, bindBodySize, appendCStringBytes_size,
    putUInt16_size, foldlPutUInt16_size, foldlBindParam_size,
    ByteArray.size_empty, Nat.zero_add]

private theorem emptyWithCapacity_eq_empty (capacity : Nat) :
    ByteArray.emptyWithCapacity capacity = ByteArray.empty := by
  rfl

private theorem bindFrameCandidate_eq_reference (portal statement : String)
    (paramFormats : Array UInt16) (params : Array (Option ByteArray))
    (resultFormats : Array UInt16) :
    bindFrameCandidate portal statement paramFormats params resultFormats =
      bindReference portal statement paramFormats params resultFormats := by
  simp only [bindFrameCandidate, bindBytesCandidate, bindReference,
    utf8OrEmpty_eq_toUTF8]
  rw [appendBindBody_eq_append_empty, frame_eq_header_append]
  simp only [emptyWithCapacity_eq_empty]
  rw [appendBindBody_empty_size]

private def bindCandidate (portal statement : String)
    (paramFormats : Array UInt16 := #[]) (params : Array (Option ByteArray) := #[])
    (resultFormats : Array UInt16 := #[]) : Except String ByteArray := do
  validateBindCounts paramFormats params resultFormats
  return bindFrameCandidate portal statement paramFormats params resultFormats

/-- `Bind`: create a portal from a prepared statement. `paramFormats` and
`resultFormats` follow the protocol's shorthand: empty = all text, one entry =
that format for everything, else one per parameter/column. `none` parameters
are NULL. -/
@[implemented_by bindCandidate]
def bind (portal statement : String) (paramFormats : Array UInt16 := #[])
    (params : Array (Option ByteArray) := #[])
    (resultFormats : Array UInt16 := #[]) : Except String ByteArray := do
  validateBindCounts paramFormats params resultFormats
  return bindReference portal statement paramFormats params resultFormats

private theorem bindCandidate_eq_bind (portal statement : String)
    (paramFormats : Array UInt16) (params : Array (Option ByteArray))
    (resultFormats : Array UInt16) :
    bindCandidate portal statement paramFormats params resultFormats =
      bind portal statement paramFormats params resultFormats := by
  simp only [bindCandidate, bind, bindFrameCandidate_eq_reference]

/-- `Bind` the unnamed portal using a statement name whose UTF-8 bytes were
cached earlier.  The final wire frame still owns a copy of the name bytes;
this entry point avoids materializing them again on each prepared execution. -/
def bindUnnamedUtf8 {statement : String} (encoded : @& EncodedUtf8 statement)
    (paramFormats : Array UInt16 := #[])
    (params : Array (Option ByteArray) := #[])
    (resultFormats : Array UInt16 := #[]) : Except String ByteArray := do
  validateBindCounts paramFormats params resultFormats
  return bindBytesCandidate ByteArray.empty encoded.val paramFormats params resultFormats

/-- Cached statement-name bytes produce exactly the established String Bind
result, including identical errors for oversized counts. -/
theorem bindUnnamedUtf8_eq_bind {statement : String}
    (encoded : EncodedUtf8 statement) (paramFormats : Array UInt16)
    (params : Array (Option ByteArray)) (resultFormats : Array UInt16) :
    bindUnnamedUtf8 encoded paramFormats params resultFormats =
      bind "" statement paramFormats params resultFormats := by
  rw [← bindCandidate_eq_bind]
  unfold bindUnnamedUtf8 bindCandidate
  rw [encoded.property]
  simp only [bindFrameCandidate, utf8OrEmpty_eq_toUTF8,
    String.toUTF8_eq_toByteArray, String.toByteArray_empty]

def describeStatement (name : String) : ByteArray :=
  frame .describe (putCString (ByteArray.empty.push 83) name)  -- 'S'

private def describePortalGeneric (name : String) : ByteArray :=
  frame .describe (putCString (ByteArray.empty.push 80) name)  -- 'P'

/- The high-level ordinary and span-retaining prepared-execution APIs use the
unnamed portal.  Keep its fixed wire frame persistent, just like `sync`,
instead of rebuilding a CString payload and copying it behind a fresh frame
header for every prepared execution. -/
private def describeUnnamedPortal : ByteArray :=
  describePortalGeneric ""

def describePortal (name : String) : ByteArray :=
  if name.isEmpty then describeUnnamedPortal else describePortalGeneric name

/-- `Execute`: run a portal; `maxRows = 0` means no limit, nonzero suspends
the portal after that many rows (`PortalSuspended`). -/
private def executeGeneric (portal : String) (maxRows : UInt32) : ByteArray :=
  frame .execute (putUInt32 (putCString ByteArray.empty portal) maxRows)

/- The ordinary and span-retaining prepared APIs execute the unnamed portal
without a row limit.  This complete frame is therefore constant. -/
private def executeUnnamedPortal : ByteArray :=
  executeGeneric "" 0

def execute (portal : String) (maxRows : UInt32 := 0) : ByteArray :=
  if portal.isEmpty && maxRows == 0 then
    executeUnnamedPortal
  else
    executeGeneric portal maxRows

def closeStatement (name : String) : ByteArray :=
  frame .close (putCString (ByteArray.empty.push 83) name)  -- 'S'

def closePortal (name : String) : ByteArray :=
  frame .close (putCString (ByteArray.empty.push 80) name)  -- 'P'

def flush : ByteArray := frame .flush

def sync : ByteArray := frame .sync

/-- Cleartext or md5 password response (auth phase). -/
def password (secret : String) : ByteArray :=
  frame .password (putCString ByteArray.empty secret)

/-- `SASLInitialResponse`: mechanism name plus the initial client response. -/
def saslInitialResponse (mechanism : String) (initial : ByteArray) : ByteArray :=
  let body := putCString ByteArray.empty mechanism
  let body := putUInt32 body (UInt32.ofNat initial.size)
  frame .password (body ++ initial)

/-- `SASLResponse`: continuation data, raw (no length prefix of its own). -/
def saslResponse (data : ByteArray) : ByteArray :=
  frame .password data

def copyData (data : ByteArray) : ByteArray :=
  frame .copyData data

def copyDone : ByteArray := frame .copyDone

def copyFail (reason : String) : ByteArray :=
  frame .copyFail (putCString ByteArray.empty reason)

end Frontend
end Protocol
end Pg
