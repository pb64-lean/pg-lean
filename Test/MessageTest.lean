import Pg.Protocol.Message

open Pg.Protocol

def expect (cond : Bool) (msg : String) : IO Unit := do
  unless cond do throw (IO.userError msg)

def main : IO Unit := do
  -- primitive roundtrips
  let bytes := putUInt32 (putUInt16 ByteArray.empty 0xBEEF) 0xDEADBEEF
  expect (getUInt16? bytes 0 == some 0xBEEF) "u16 roundtrip"
  expect (getUInt32? bytes 2 == some 0xDEADBEEF) "u32 roundtrip"
  expect (getUInt32? bytes 3 == none) "u32 out of bounds"
  let cs := putCString ByteArray.empty "hello"
  expect (getCString? cs 0 == some ("hello", 6)) "cstring roundtrip"
  expect (getCString? (ByteArray.mk #[104, 105]) 0 == none) "cstring missing nul"

  -- startup message golden: 3.0 version, one param, terminator
  let startup := encodeStartup #[("user", "bill")]
  expect (getUInt32? startup 0 == some startup.size.toUInt32) "startup length prefix"
  expect (getUInt32? startup 4 == some protocolVersion) "startup version"
  expect (startup.get! (startup.size - 1) == 0) "startup terminator"
  expect (getCString? startup 8 == some ("user", 13)) "startup param key"

  -- tagged framing roundtrip through the incremental decoder, split mid-message
  let q := encodeQuery "SELECT 1"
  let t := encodeTerminate
  let stream := q ++ t
  let half := stream.extract 0 7
  let rest := stream.extract 7 stream.size
  let st ← IO.ofExcept ((({} : DecodeState).feed half))
  expect (st.messages.isEmpty) "no message from partial chunk"
  let st ← IO.ofExcept (st.feed rest)
  let (msgs, st) := st.take
  expect (msgs.size == 2) s!"two messages, got {msgs.size}"
  expect (st.buffered.isEmpty) "no residual bytes"
  expect (msgs[0]!.tag == FrontendTag.query.toUInt8) "query tag"
  expect (getCString? msgs[0]!.payload 0 == some ("SELECT 1", 9)) "query payload"
  expect (msgs[1]!.tag == FrontendTag.terminate.toUInt8) "terminate tag"
  expect (msgs[1]!.payload.isEmpty) "terminate empty payload"

  -- A socket read commonly contains several complete backend frames followed
  -- by the start of the next one.  The cursor scanner must retain that tail
  -- exactly and resume from it on the next feed.
  let q2 := encodeQuery "SELECT 2"
  let q2Head := q2.extract 0 3
  let q2Tail := q2.extract 3 q2.size
  let batched ← IO.ofExcept (({} : DecodeState).feed (q ++ t ++ q2Head))
  let (batchedMsgs, batched) := batched.take
  expect (batchedMsgs.size == 2) s!"batched complete frames, got {batchedMsgs.size}"
  expect (batched.buffered == q2Head) "batched partial tail retained exactly"
  let resumed ← IO.ofExcept (batched.feed q2Tail)
  let (resumedMsgs, resumed) := resumed.take
  expect (resumedMsgs.size == 1) s!"resumed frame count, got {resumedMsgs.size}"
  expect (resumedMsgs[0]!.encode == q2) "resumed frame bytes"
  expect resumed.buffered.isEmpty "resumed residual bytes"

  -- Exercise the same resume path with the split inside the payload rather
  -- than its header.
  let q2BodyHead := q2.extract 0 (q2.size - 2)
  let q2BodyTail := q2.extract (q2.size - 2) q2.size
  let bodySplit ← IO.ofExcept (({} : DecodeState).feed (q ++ q2BodyHead))
  let (bodySplitMsgs, bodySplit) := bodySplit.take
  expect (bodySplitMsgs.size == 1) s!"body-split complete frames, got {bodySplitMsgs.size}"
  expect (bodySplit.buffered == q2BodyHead) "body-split partial frame retained exactly"
  let bodyResumed ← IO.ofExcept (bodySplit.feed q2BodyTail)
  let (bodyResumedMsgs, bodyResumed) := bodyResumed.take
  expect (bodyResumedMsgs.size == 1)
    s!"body-split resumed frame count, got {bodyResumedMsgs.size}"
  expect (bodyResumedMsgs[0]!.encode == q2) "body-split resumed frame bytes"
  expect bodyResumed.buffered.isEmpty "body-split resumed residual bytes"

  -- backend tag mapping is a bijection on known tags
  expect (BackendTag.ofUInt8 90 == .readyForQuery) "Z tag"
  expect ((BackendTag.ofUInt8 (BackendTag.errorResponse.toUInt8)) == .errorResponse) "tag roundtrip"
  expect (BackendTag.ofUInt8 33 == .unknown 33) "unknown tag"

  -- corrupt length is rejected
  let bad := ByteArray.mk #[90, 0, 0, 0, 1]
  match ({} : DecodeState).feed bad with
  | .error _ => pure ()
  | .ok _ => throw (IO.userError "expected invalid-length error")

  IO.println "all pg protocol assertions passed"
