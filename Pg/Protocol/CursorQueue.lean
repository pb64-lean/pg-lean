module

public import Init.Data.Array.Extract
import Lean.Elab.Tactic.Omega

@[expose] public section

namespace Pg
namespace Protocol

/-!
# Cursor-backed FIFO queue

`CursorQueue` keeps live entries in the suffix of an `Array`. Removing the
front normally advances a cursor without copying that suffix. Exhausted
queues are reset to the canonical empty representation, and `push` compacts
only after at least 64 entries have been consumed and the dead prefix is at
least as large as the live suffix. Thus a long-lived queue does not retain an
unbounded dead prefix, while each compaction is paid for by at least as many
previous constant-time removals.

The proof fields make every publicly constructible value safe: the cursor is
within the backing array, and a logically empty queue must be represented by
the physical empty array at cursor zero.
-/

structure CursorQueue (α : Type u) where
  data : Array α
  head : Nat
  head_le_size : head ≤ data.size
  empty_head : head = data.size → head = 0
  deriving Repr

namespace CursorQueue

/-- The canonical empty queue. -/
def empty : CursorQueue α where
  data := #[]
  head := 0
  head_le_size := by simp
  empty_head := by simp

instance : EmptyCollection (CursorQueue α) := ⟨empty⟩

instance : Inhabited (CursorQueue α) := ⟨empty⟩

/-- Treat every element of an array as live, in its existing order. -/
def ofArray (xs : Array α) : CursorQueue α where
  data := xs
  head := 0
  head_le_size := Nat.zero_le _
  empty_head := by simp

/-- Number of live elements. -/
@[inline] def size (q : CursorQueue α) : Nat := q.data.size - q.head

/-- Whether the queue has no live elements. -/
@[inline] def isEmpty (q : CursorQueue α) : Bool := q.size == 0

/-- The live element at logical index `i`, if one exists. -/
@[inline] def get? (q : CursorQueue α) (i : Nat) : Option α := q.data[q.head + i]?

/-- The oldest live element, if one exists. -/
@[inline] def front? (q : CursorQueue α) : Option α := q.get? 0

/-- Copy the live suffix to a standalone array. -/
def toArray (q : CursorQueue α) : Array α := q.data.extract q.head q.data.size

/-- List view of the live suffix. -/
def toList (q : CursorQueue α) : List α := q.toArray.toList

/-- Test a predicate over the live suffix without first copying it. -/
@[inline] def all (q : CursorQueue α) (p : α → Bool) : Bool :=
  q.data.all p q.head q.data.size

/-- Whether the next append should first discard the consumed prefix. -/
@[inline] def shouldCompact (q : CursorQueue α) : Bool :=
  64 ≤ q.head && q.size ≤ q.head

/-- Append at the newest end. Compaction is amortized over prior removals. -/
@[inline] def push (q : CursorQueue α) (x : α) : CursorQueue α :=
  if q.shouldCompact then
    ofArray (q.toArray.push x)
  else
    { data := q.data.push x
      head := q.head
      head_le_size := Nat.le_trans q.head_le_size (by simp)
      empty_head := by
        have hle := q.head_le_size
        simp only [Array.size_push]
        omega }

/-- Append a list in order. `List.foldl` keeps the intermediate backing array
uniquely owned, so its `Array.push` operations are amortized O(1); the queue's
usual push-side compaction rule still applies. -/
def pushList (q : CursorQueue α) (xs : List α) : CursorQueue α :=
  xs.foldl push q

@[simp] theorem pushList_nil (q : CursorQueue α) : q.pushList [] = q := rfl

@[simp] theorem pushList_cons (q : CursorQueue α) (x : α) (xs : List α) :
    q.pushList (x :: xs) = (q.push x).pushList xs := rfl

@[simp] theorem pushList_append (q : CursorQueue α) (xs ys : List α) :
    q.pushList (xs ++ ys) = (q.pushList xs).pushList ys := by
  simp [pushList, List.foldl_append]

/-- Remove the oldest live element, if any. -/
def popFront (q : CursorQueue α) : CursorQueue α :=
  if h : q.head + 1 < q.data.size then
    { data := q.data
      head := q.head + 1
      head_le_size := Nat.le_of_lt h
      empty_head := by omega }
  else
    empty

/-- Remove the oldest live element while replacing its consumed physical slot.
This releases references held by the dead prefix without changing the queue's
logical contents. Empty queues and final removals return canonical `empty`. -/
def popFrontClearing (q : CursorQueue α) (cleared : α) : CursorQueue α :=
  if h : q.head + 1 < q.data.size then
    { data := q.data.set q.head cleared (by omega)
      head := q.head + 1
      head_le_size := by simp only [Array.size_set]; omega
      empty_head := by simp only [Array.size_set]; omega }
  else
    empty

/-- On a non-final removal, the consumed backing-array slot is overwritten. -/
theorem data_getElem?_popFrontClearing (q : CursorQueue α) (cleared : α)
    (h : q.head + 1 < q.data.size) :
    (q.popFrontClearing cleared).data[q.head]? = some cleared := by
  unfold popFrontClearing
  simp only [h, dite_true]
  rw [Array.getElem?_set]
  simp

/-- Remove the first `n` live elements (or all of them when fewer remain). -/
def drop (q : CursorQueue α) (n : Nat) : CursorQueue α :=
  let next := min (q.head + n) q.data.size
  if h : next < q.data.size then
    { data := q.data
      head := next
      head_le_size := Nat.le_of_lt h
      empty_head := by omega }
  else
    empty

@[simp] theorem data_empty : (empty : CursorQueue α).data = #[] := rfl

@[simp] theorem head_empty : (empty : CursorQueue α).head = 0 := rfl

@[simp] theorem size_empty : (empty : CursorQueue α).size = 0 := rfl

@[simp] theorem isEmpty_empty : (empty : CursorQueue α).isEmpty = true := rfl

@[simp] theorem toArray_empty : (empty : CursorQueue α).toArray = #[] := by
  simp [toArray, empty]

@[simp] theorem toList_empty : (empty : CursorQueue α).toList = [] := by
  simp [toList]

@[simp] theorem size_ofArray (xs : Array α) : (ofArray xs).size = xs.size := by
  simp [size, ofArray]

@[simp] theorem toArray_ofArray (xs : Array α) : (ofArray xs).toArray = xs := by
  simp [toArray, ofArray]

@[simp] theorem toList_ofArray (xs : Array α) : (ofArray xs).toList = xs.toList := by
  simp [toList]

/-- A queue is physically canonical whenever it is logically empty. -/
theorem eq_empty_of_size_eq_zero {q : CursorQueue α} (h : q.size = 0) :
    q = empty := by
  have hle := q.head_le_size
  have hhead : q.head = q.data.size := by
    unfold size at h
    omega
  have hz : q.head = 0 := q.empty_head hhead
  have hdata : q.data = #[] := Array.eq_empty_of_size_eq_zero (by omega)
  cases q
  simp_all [empty]

@[simp] theorem size_eq_zero_iff {q : CursorQueue α} :
    q.size = 0 ↔ q = empty := by
  constructor
  · exact eq_empty_of_size_eq_zero
  · rintro rfl
    rfl

@[simp] theorem isEmpty_eq_true_iff {q : CursorQueue α} :
    q.isEmpty = true ↔ q = empty := by
  simp [isEmpty]

@[simp] theorem toArray_size (q : CursorQueue α) : q.toArray.size = q.size := by
  simp [toArray, size]

@[simp] theorem toList_length (q : CursorQueue α) : q.toList.length = q.size := by
  simp [toList]

@[simp] theorem toList_eq_nil_iff {q : CursorQueue α} :
    q.toList = [] ↔ q = empty := by
  rw [← List.length_eq_zero_iff, toList_length, size_eq_zero_iff]

@[simp] theorem toArray_eq_empty_iff {q : CursorQueue α} :
    q.toArray = #[] ↔ q = empty := by
  rw [← Array.size_eq_zero_iff, toArray_size, size_eq_zero_iff]

@[simp] theorem get?_toArray (q : CursorQueue α) (i : Nat) :
    q.toArray[i]? = q.get? i := by
  simp [toArray, get?, Array.getElem?_extract]
  omega

@[simp] theorem get?_toList (q : CursorQueue α) (i : Nat) :
    q.toList[i]? = q.get? i := by
  simp [toList]

@[simp] theorem front?_eq_get? (q : CursorQueue α) : q.front? = q.get? 0 := rfl

@[simp] theorem front?_toList (q : CursorQueue α) : q.toList[0]? = q.front? := by
  simp

@[simp] theorem get?_empty (i : Nat) : (empty : CursorQueue α).get? i = none := by
  simp [get?, empty]

@[simp] theorem front?_empty : (empty : CursorQueue α).front? = none := by
  simp

@[simp] theorem front?_eq_none_iff {q : CursorQueue α} :
    q.front? = none ↔ q = empty := by
  constructor
  · intro hnone
    apply toList_eq_nil_iff.mp
    cases hlist : q.toList with
    | nil => rfl
    | cons x rest =>
      have hsome : q.front? = some x := by
        rw [← front?_toList, hlist]
        rfl
      rw [hnone] at hsome
      cases hsome
  · rintro rfl
    rfl

@[simp] theorem front?_ne_none_iff {q : CursorQueue α} :
    q.front? ≠ none ↔ q ≠ empty := by
  simp only [ne_eq, front?_eq_none_iff]

theorem front?_eq_some_iff {q : CursorQueue α} {x : α} :
    q.front? = some x ↔ ∃ rest, q.toList = x :: rest := by
  rw [← front?_toList]
  cases hlist : q.toList with
  | nil => simp
  | cons y rest =>
    simp only [List.getElem?_cons_zero, Option.some.injEq]
    constructor
    · intro h
      subst y
      exact ⟨rest, rfl⟩
    · rintro ⟨rest', h⟩
      simp_all

theorem all_eq_toArray_all (q : CursorQueue α) (p : α → Bool) :
    q.all p = q.toArray.all p := by
  apply Bool.eq_iff_iff.mpr
  simp only [all, Array.all_iff_forall, toArray, Array.getElem_extract,
    Array.size_extract]
  constructor <;> intro h i hi hmem
  · exact h (q.head + i) (by omega) (by omega)
  · obtain ⟨hlo, hhi⟩ := hmem
    have hi' : i - q.head < min q.data.size q.data.size - q.head := by omega
    simpa [Nat.add_sub_of_le hlo] using h (i - q.head) hi' (by omega)

@[simp] theorem toList_all (q : CursorQueue α) (p : α → Bool) :
    q.toList.all p = q.all p := by
  rw [toList, Array.all_toList, all_eq_toArray_all]

@[simp] theorem toArray_push (q : CursorQueue α) (x : α) :
    (q.push x).toArray = q.toArray.push x := by
  unfold push
  split
  · simp
  · simp only [toArray]
    simp [Array.extract_push, q.head_le_size]

@[simp] theorem toList_push (q : CursorQueue α) (x : α) :
    (q.push x).toList = q.toList ++ [x] := by
  simp [toList]

@[simp] theorem toList_pushList (q : CursorQueue α) (xs : List α) :
    (q.pushList xs).toList = q.toList ++ xs := by
  induction xs generalizing q with
  | nil => simp
  | cons x xs ih =>
    rw [pushList_cons, ih, toList_push, List.append_assoc]
    rfl

@[simp] theorem toArray_pushList (q : CursorQueue α) (xs : List α) :
    (q.pushList xs).toArray = q.toArray ++ xs.toArray := by
  apply Array.ext'
  rw [Array.toList_append]
  change (q.pushList xs).toList = q.toList ++ xs.toArray.toList
  rw [toList_pushList, List.toList_toArray]

@[simp] theorem size_push (q : CursorQueue α) (x : α) :
    (q.push x).size = q.size + 1 := by
  rw [← toArray_size, toArray_push, Array.size_push, toArray_size]

@[simp] theorem size_pushList (q : CursorQueue α) (xs : List α) :
    (q.pushList xs).size = q.size + xs.length := by
  rw [← toList_length, toList_pushList, List.length_append, toList_length]

@[simp] theorem isEmpty_push (q : CursorQueue α) (x : α) :
    (q.push x).isEmpty = false := by
  simp [isEmpty]

@[simp] theorem all_push (q : CursorQueue α) (p : α → Bool) (x : α) :
    (q.push x).all p = (q.all p && p x) := by
  rw [← toList_all, toList_push, List.all_append, toList_all]
  simp

@[simp] theorem toArray_popFront (q : CursorQueue α) :
    q.popFront.toArray = q.toArray.extract 1 q.toArray.size := by
  have hle := q.head_le_size
  unfold popFront
  split <;> rename_i h
  · simp only [toArray, Array.extract_extract, Array.size_extract]
    congr 2
    omega
  · have hsize : q.size ≤ 1 := by unfold size; omega
    have hright : q.toArray.extract 1 q.toArray.size = #[] := by
      apply Array.extract_eq_empty_of_le
      simp
      omega
    exact toArray_empty.trans hright.symm

@[simp] theorem toArray_popFrontClearing (q : CursorQueue α) (cleared : α) :
    (q.popFrontClearing cleared).toArray = q.popFront.toArray := by
  unfold popFrontClearing popFront
  split <;> rename_i h
  · simp only [toArray, Array.size_set]
    rw [Array.extract_set]
    simp
  · rfl

private theorem extract_toList_size (xs : Array α) (n : Nat) :
    (xs.extract n xs.size).toList = xs.toList.drop n := by
  rw [Array.toList_extract, List.extract_eq_take_drop, ← Array.length_toList,
    ← List.length_drop (i := n) (l := xs.toList)]
  exact List.take_length

@[simp] theorem toList_popFront (q : CursorQueue α) :
    q.popFront.toList = q.toList.drop 1 := by
  rw [toList, toArray_popFront, extract_toList_size, toList]

@[simp] theorem toList_popFrontClearing (q : CursorQueue α) (cleared : α) :
    (q.popFrontClearing cleared).toList = q.popFront.toList := by
  simp only [toList, toArray_popFrontClearing]

@[simp] theorem popFront_empty : (empty : CursorQueue α).popFront = empty := by
  rfl

@[simp] theorem popFrontClearing_empty (cleared : α) :
    (empty : CursorQueue α).popFrontClearing cleared = empty := by
  rfl

/-- A successful front lookup decomposes the FIFO into that front followed by
the exact logical contents of `popFront`. -/
theorem cons_toList_popFront {q : CursorQueue α} {x : α}
    (h : q.front? = some x) : x :: q.popFront.toList = q.toList := by
  obtain ⟨rest, hlist⟩ := front?_eq_some_iff.mp h
  rw [toList_popFront, hlist]
  rfl

@[simp] theorem size_popFront (q : CursorQueue α) :
    q.popFront.size = q.size - 1 := by
  rw [← toList_length, toList_popFront, List.length_drop, toList_length]

@[simp] theorem size_popFrontClearing (q : CursorQueue α) (cleared : α) :
    (q.popFrontClearing cleared).size = q.popFront.size := by
  rw [← toArray_size, toArray_popFrontClearing, toArray_size]

@[simp] theorem popFrontClearing_eq_empty_iff (q : CursorQueue α) (cleared : α) :
    q.popFrontClearing cleared = empty ↔ q.size ≤ 1 := by
  rw [← size_eq_zero_iff, size_popFrontClearing, size_popFront]
  omega

@[simp] theorem toArray_drop (q : CursorQueue α) (n : Nat) :
    (q.drop n).toArray = q.toArray.extract n q.toArray.size := by
  have hle := q.head_le_size
  unfold drop
  dsimp only
  split <;> rename_i h
  · simp only [toArray, Array.extract_extract, Array.size_extract, Nat.min_self]
    rw [Nat.add_sub_of_le hle, Nat.min_self]
    congr 1
    omega
  · have hsum : q.data.size ≤ q.head + n := by
      by_cases hs : q.data.size ≤ q.head + n
      · exact hs
      · have hlt : q.head + n < q.data.size := Nat.lt_of_not_ge hs
        exact False.elim (h (by
          rw [Nat.min_eq_left (Nat.le_of_lt hlt)]
          exact hlt))
    have hsize : q.size ≤ n := by
      unfold size
      omega
    have hright : q.toArray.extract n q.toArray.size = #[] := by
      apply Array.extract_eq_empty_of_le
      rw [Nat.min_self, toArray_size]
      exact hsize
    exact toArray_empty.trans hright.symm

@[simp] theorem toList_drop (q : CursorQueue α) (n : Nat) :
    (q.drop n).toList = q.toList.drop n := by
  rw [toList, toArray_drop, extract_toList_size, toList]

@[simp] theorem drop_empty (n : Nat) : (empty : CursorQueue α).drop n = empty := by
  rfl

@[simp] theorem size_drop (q : CursorQueue α) (n : Nat) :
    (q.drop n).size = q.size - n := by
  rw [← toList_length, toList_drop, List.length_drop, toList_length]

end CursorQueue
end Protocol
end Pg
