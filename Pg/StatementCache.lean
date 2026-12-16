module

public import Init.Data.List.Lemmas
public import Init.Data.List.Pairwise
import Lean.Elab.Tactic.Omega

@[expose] public section

namespace Pg

/-!
# Per-connection prepared-statement cache (pure bookkeeping)

A PostgreSQL named prepared statement belongs to one backend session, so the
cache belongs to one `Connection`: a replaced connection starts with an empty
cache and prepares again.  This module decides, for one SQL text, whether the
next batch may `Bind` an already parsed server-side statement, must `Parse` a
new one, or must fall back to the unnamed statement.  It performs no IO; the
connection shell (`Connection.executeCached`) turns a `Plan` into one request
batch and reports what the server did with `settle`.

Rules the plan obeys, each stated as a theorem below:

* the cache never holds more than `capacity` statements (`plan_length_le`,
  `settle_length_le`);
* a `reuse` names a statement whose `ParseComplete` was observed, for exactly
  the requested SQL text (`plan_reuse_sound`);
* a `prepare` uses a name no live entry has (`plan_prepare_fresh`,
  `plan_ids_lt`);
* each named plan acquires one reference, and every settlement releases one
  (`plan_users`, `settle_users`, `requeue_users`);
* a server-side `Close` is planned only for a statement no in-flight batch
  refers to, even when it was invalidated by another user (`plan_close_idle`).

Callers may pipeline concurrently on one connection.  An entry whose `Parse`
has not been acknowledged is therefore never handed to a second caller (its
`Bind` could reach the server before the `Parse`, or the `Parse` could fail),
and an entry with in-flight users is never evicted.  Both cases fall back to
the unnamed statement, which costs one `Parse` and is always correct.
-/

namespace StatementCache

/-- One server-side named statement known to this connection. -/
structure Entry where
  sql : String
  /-- Connection-local identifier; the wire name is `statementName id`. -/
  id : Nat
  /-- `ParseComplete` was observed for this name. -/
  ready : Bool := false
  /-- Invalidated by a settled batch. Outstanding users still pin this name. -/
  retiring : Bool := false
  /-- Admitted batches that refer to the name and have not been settled. -/
  users : Nat := 1
  /-- Value of the cache clock at the latest plan that chose this entry. -/
  lastUsed : Nat := 0
  deriving Repr, BEq, Inhabited

/-- Monotone counters, for tests and diagnostics. -/
structure Stats where
  /-- Plans that sent a named `Parse`. -/
  prepared : Nat := 0
  /-- Plans that bound an existing named statement without parsing. -/
  reused : Nat := 0
  /-- Plans that used the unnamed statement. -/
  unnamed : Nat := 0
  /-- Entries displaced to make room for another SQL text. -/
  evicted : Nat := 0
  /-- Entries dropped because the server no longer had a usable statement or
  the `Parse` did not complete. -/
  invalidated : Nat := 0
  deriving Repr, BEq, Inhabited

/-- Each live identifier has just one reference count. Pending closes have
already left the cache, and neither kind of name can be allocated again. -/
structure Names (live garbage : List Nat) (nextId : Nat) : Prop where
  unique : live.Nodup
  issued : ∀ id ∈ live, id < nextId
  retired : ∀ id ∈ garbage, id < nextId ∧ id ∉ live

end StatementCache

structure StatementCache where
  capacity : Nat := 64
  entries : List StatementCache.Entry := []
  nextId : Nat := 0
  clock : Nat := 0
  /-- Names that still exist on the server but are no longer cached.  They are
  closed by a later batch. -/
  garbage : List Nat := []
  stats : StatementCache.Stats := {}
  names : StatementCache.Names (entries.map StatementCache.Entry.id) garbage nextId :=
    by constructor <;> simp
  deriving Repr, Inhabited

namespace StatementCache

/-- Default number of statements one connection keeps prepared. -/
def defaultCapacity : Nat := 64

/-- Wire name of a cached statement.  The `pg_lean_s` prefix is reserved:
statements a caller names itself with `Connection.prepare` must not use it. -/
def statementName (id : Nat) : String := s!"pg_lean_s{id}"

/-- How a batch refers to its statement. -/
inductive Use where
  /-- `Bind` the named statement `id`; no `Parse`. -/
  | reuse (id : Nat)
  /-- `Parse` the SQL as named statement `id`, then `Bind` it. -/
  | prepare (id : Nat)
  /-- `Parse` and `Bind` the unnamed statement; nothing is cached. -/
  | unnamed
  deriving Repr, BEq, Inhabited

structure Plan where
  /-- Named statements to `Close` at the start of the batch. -/
  close : List Nat
  use : Use
  deriving Repr, BEq, Inhabited

/-- What the server did with the batch's statement. -/
inductive Outcome where
  /-- The named statement exists on the server and is usable. -/
  | kept
  /-- The name was never created: `Parse` did not complete, or the batch was
  never sent. -/
  | absent
  /-- The server rejected the name as missing or no longer valid. -/
  | stale
  deriving Repr, BEq, Inhabited

/-- A batch closes at most this many leftover names, so the request batch
stays small whatever the cache has accumulated. -/
def maxClosesPerPlan : Nat := 16

/-- The least recently used entry that no in-flight batch refers to. -/
def victim? : List Entry → Option Entry
  | [] => none
  | entry :: rest =>
    match victim? rest with
    | none => if entry.users == 0 then some entry else none
    | some best =>
      if entry.users == 0 && entry.lastUsed < best.lastUsed then some entry else some best

/-- Record one more in-flight user of `id`. -/
def touch (id clock : Nat) (entries : List Entry) : List Entry :=
  entries.map fun entry =>
    if entry.id == id then { entry with users := entry.users + 1, lastUsed := clock }
    else entry

namespace Names

variable {ids garbage : List Nat} {nextId : Nat}

theorem drop (h : Names ids garbage nextId) (n : Nat) :
    Names ids (garbage.drop n) nextId :=
  ⟨h.unique, h.issued, fun id hm => h.retired id (List.mem_of_mem_drop hm)⟩

theorem subset (h : Names ids garbage nextId) {ids' : List Nat} (hs : ids'.Sublist ids) :
    Names ids' garbage nextId :=
  ⟨h.unique.sublist hs, fun id hm => h.issued id (hs.subset hm),
    fun id hm => ⟨(h.retired id hm).1, fun hin => (h.retired id hm).2 (hs.subset hin)⟩⟩

theorem issue (h : Names ids garbage nextId) :
    Names (nextId :: ids) garbage (nextId + 1) := by
  have hf : nextId ∉ ids := fun hm => Nat.lt_irrefl _ (h.issued _ hm)
  refine ⟨List.nodup_cons.mpr ⟨hf, h.unique⟩, ?_, ?_⟩
  · intro id hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (h.issued id hm)
  · intro id hm
    obtain ⟨hlt, hout⟩ := h.retired id hm
    exact ⟨Nat.lt_succ_of_lt hlt, by simp [Nat.ne_of_lt hlt, hout]⟩

theorem enqueue (h : Names ids garbage nextId) (close : List Nat)
    (hc : ∀ id ∈ close, id < nextId ∧ id ∉ ids) :
    Names ids (close ++ garbage) nextId := by
  refine ⟨h.unique, h.issued, fun id hm => ?_⟩
  exact (List.mem_append.mp hm).elim (hc id) (h.retired id)

end Names

@[simp] theorem touch_ids (id clock : Nat) (entries : List Entry) :
    (touch id clock entries).map Entry.id = entries.map Entry.id := by
  simp only [touch, List.map_map]
  congr 1
  funext entry
  simp only [Function.comp_apply]
  split <;> rfl

/-- Choose how to run `sql` and account for the batch about to be submitted.
Every plan must later be passed to `settle` exactly once. -/
def plan (cache : StatementCache) (sql : String) : StatementCache × Plan :=
  let clock := cache.clock + 1
  let close := cache.garbage.take maxClosesPerPlan
  let cache := { cache with
    clock
    garbage := cache.garbage.drop maxClosesPerPlan
    names := cache.names.drop maxClosesPerPlan }
  match cache.entries.find? (·.sql == sql) with
  | some entry =>
    if entry.ready && !entry.retiring then
      ({ cache with
          entries := touch entry.id clock cache.entries
          names := by rw [touch_ids]; exact cache.names
          stats := { cache.stats with reused := cache.stats.reused + 1 } },
        { close, use := .reuse entry.id })
    else
      ({ cache with stats := { cache.stats with unnamed := cache.stats.unnamed + 1 } },
        { close, use := .unnamed })
  | none =>
    let fresh : Entry :=
      { sql, id := cache.nextId, ready := false, users := 1, lastUsed := clock }
    if cache.entries.length < cache.capacity then
      ({ cache with
          entries := fresh :: cache.entries
          nextId := cache.nextId + 1
          names := cache.names.issue
          stats := { cache.stats with prepared := cache.stats.prepared + 1 } },
        { close, use := .prepare fresh.id })
    else
      match victim? cache.entries with
      | some victim =>
        ({ cache with
            entries := fresh :: cache.entries.filter (·.id != victim.id)
            nextId := cache.nextId + 1
            names := (cache.names.subset (List.filter_sublist.map Entry.id)).issue
            stats := { cache.stats with
              prepared := cache.stats.prepared + 1
              evicted := cache.stats.evicted + 1 } },
          { close := victim.id :: close, use := .prepare fresh.id })
      | none =>
        ({ cache with stats := { cache.stats with unnamed := cache.stats.unnamed + 1 } },
          { close, use := .unnamed })

/-- Release exactly one user, even if its batch invalidated the name. -/
def release (id : Nat) (entries : List Entry) (retiring : Bool := false) : List Entry :=
  entries.map fun entry =>
    if entry.id == id then
      { entry with users := entry.users - 1, ready := true, retiring }
    else entry

@[simp] theorem release_ids (id : Nat) (entries : List Entry) (retiring : Bool) :
    (release id entries retiring).map Entry.id = entries.map Entry.id := by
  simp only [release, List.map_map]
  congr 1
  funext entry
  simp only [Function.comp_apply]
  split <;> rfl

/-- Put back the closes of a batch that was never sent. Only previously
allocated identifiers that have left the cache can be requeued. -/
def requeue (cache : StatementCache) (close : List Nat) : StatementCache :=
  let ids := cache.entries.map Entry.id
  let retired := close.filter fun id => id < cache.nextId && !ids.contains id
  { cache with
    garbage := retired ++ cache.garbage
    names := cache.names.enqueue retired (by simp [retired, ids]) }

/-- Invalidating a shared name immediately prevents new binds. Only the last
settlement can remove it and queue a Close, even if that last batch succeeded. -/
def settleNamed (cache : StatementCache) (id : Nat) (outcome : Outcome) : StatementCache :=
  match cache.entries.find? (·.id == id) with
  | none => cache
  | some entry =>
    let retiring := entry.retiring || outcome != .kept
    let stats := if retiring && !entry.retiring then
        { cache.stats with invalidated := cache.stats.invalidated + 1 }
      else cache.stats
    if retiring && entry.users ≤ 1 then
      let cache := { cache with
        entries := cache.entries.filter (·.id != id)
        names := cache.names.subset (List.filter_sublist.map Entry.id)
        stats }
      if entry.retiring || outcome == .stale then cache.requeue [id] else cache
    else
      { cache with
        entries := release id cache.entries retiring
        names := by rw [release_ids]; exact cache.names
        stats }

/-- Report what happened to a plan's statement exactly once. -/
def settle (cache : StatementCache) (use : Use) (outcome : Outcome) : StatementCache :=
  match use with
  | .unnamed => cache
  | .reuse id | .prepare id => cache.settleNamed id outcome

/-- Number of named statements currently cached. -/
def size (cache : StatementCache) : Nat := cache.entries.length

/-! ### Laws -/

theorem victim?_mem {entries : List Entry} {victim : Entry}
    (h : victim? entries = some victim) : victim ∈ entries ∧ victim.users = 0 := by
  induction entries generalizing victim with
  | nil => simp [victim?] at h
  | cons entry rest ih =>
    unfold victim? at h
    split at h
    · split at h
      · next idle =>
        cases h
        exact ⟨List.mem_cons_self, by simpa using idle⟩
      · simp at h
    · next best hbest =>
      split at h
      · next idle =>
        cases h
        simp only [Bool.and_eq_true, beq_iff_eq] at idle
        exact ⟨List.mem_cons_self, idle.1⟩
      · cases h
        exact ⟨List.mem_cons_of_mem _ (ih hbest).1, (ih hbest).2⟩

@[simp] theorem length_touch (id clock : Nat) (entries : List Entry) :
    (touch id clock entries).length = entries.length := by
  simp [touch]

@[simp] theorem length_release (id : Nat) (entries : List Entry) :
    (release id entries).length = entries.length := by
  simp [release]

/-- **Bound.** Planning never grows the cache past its capacity: a full cache
admits a new statement only by displacing one. -/
theorem plan_length_le (cache : StatementCache) (sql : String)
    (h : cache.entries.length ≤ cache.capacity) :
    (cache.plan sql).1.entries.length ≤ (cache.plan sql).1.capacity := by
  unfold plan
  simp only
  split
  · split <;> simp [h]
  · split
    · simp only [List.length_cons]; omega
    · split
      · next victim hvictim =>
        have hmem := (victim?_mem hvictim).1
        have hlt : (cache.entries.filter (·.id != victim.id)).length <
            cache.entries.length :=
          List.length_filter_lt_length_iff_exists.mpr ⟨victim, hmem, by simp⟩
        simp only [List.length_cons]
        omega
      · simpa using h

/-- **Bound.** Settling never adds an entry. -/
theorem settle_length_le (cache : StatementCache) (use : Use) (outcome : Outcome) :
    (cache.settle use outcome).entries.length ≤ cache.entries.length := by
  suffices ∀ id, (cache.settleNamed id outcome).entries.length ≤ cache.entries.length by
    cases use <;> simp [settle, this]
  intro id
  unfold settleNamed
  split
  · exact Nat.le_refl _
  · simp only
    split
    · split <;> exact List.length_filter_le _ _
    · simp [release]

/-- **Reuse is sound.** A `reuse` plan names an entry for exactly this SQL
text whose `ParseComplete` was observed. -/
theorem plan_reuse_sound (cache : StatementCache) (sql : String) (id : Nat)
    (h : (cache.plan sql).2.use = .reuse id) :
    ∃ entry ∈ cache.entries, entry.id = id ∧ entry.sql = sql ∧
      entry.ready = true ∧ entry.retiring = false := by
  unfold plan at h
  simp only at h
  split at h
  · next entry hfind =>
    split at h
    · next hready =>
      simp only [Use.reuse.injEq] at h
      have hsql := List.find?_some hfind
      exact ⟨entry, List.mem_of_find?_eq_some hfind, h, by simpa using hsql,
        by simpa using hready⟩
    · simp at h
  · split at h
    · simp at h
    · split at h <;> simp at h

/-- **Fresh names.** A `prepare` plan uses the next unused identifier. -/
theorem plan_prepare_fresh (cache : StatementCache) (sql : String) (id : Nat)
    (h : (cache.plan sql).2.use = .prepare id) :
    id = cache.nextId ∧ (cache.plan sql).1.nextId = cache.nextId + 1 := by
  unfold plan at h ⊢
  simp only at h ⊢
  split at h
  · split at h <;> simp at h
  · split at h
    · next hroom =>
      simp only [Use.prepare.injEq] at h
      simp [hroom, h.symm]
    · next hfull =>
      split at h
      · next victim hvictim =>
        simp only [Use.prepare.injEq] at h
        simp [hfull, h.symm]
      · simp at h

/-- **Fresh names.** Every cached identifier stays below `nextId`, so the
identifier of a `prepare` plan (`plan_prepare_fresh`) is not a live name. -/
theorem plan_ids_lt (cache : StatementCache) (sql : String) :
    ∀ entry ∈ (cache.plan sql).1.entries, entry.id < (cache.plan sql).1.nextId := by
  intro entry hmem
  exact (cache.plan sql).1.names.issued entry.id (List.mem_map.mpr ⟨entry, hmem, rfl⟩)

/-- Settling keeps every cached identifier below `nextId`. -/
theorem settle_ids_lt (cache : StatementCache) (use : Use) (outcome : Outcome) :
    ∀ entry ∈ (cache.settle use outcome).entries,
      entry.id < (cache.settle use outcome).nextId := by
  intro entry hmem
  exact (cache.settle use outcome).names.issued entry.id (List.mem_map.mpr ⟨entry, hmem, rfl⟩)

private theorem close_source (cache : StatementCache) (sql : String) (id : Nat)
    (h : id ∈ (cache.plan sql).2.close) :
    id ∈ cache.garbage ∨ ∃ entry ∈ cache.entries, entry.id = id ∧ entry.users = 0 := by
  have htake : ∀ {n : Nat}, id ∈ cache.garbage.take n → id ∈ cache.garbage :=
    fun hmem => List.mem_of_mem_take hmem
  unfold plan at h
  simp only at h
  split at h
  · split at h <;> exact .inl (htake h)
  · split at h
    · exact .inl (htake h)
    · split at h
      · next victim hvictim =>
        simp only [List.mem_cons] at h
        rcases h with rfl | h
        · exact .inr ⟨victim, (victim?_mem hvictim).1, rfl, (victim?_mem hvictim).2⟩
        · exact .inl (htake h)
      · exact .inl (htake h)

/-- Outstanding batches referencing a name, including a retiring one. -/
def users (entries : List Entry) (id : Nat) : Nat :=
  ((entries.find? (·.id == id)).map Entry.users).getD 0

def Use.count (use : Use) (id : Nat) : Nat :=
  match use with
  | .prepare n | .reuse n => if n = id then 1 else 0
  | .unnamed => 0

theorem users_of_mem (cache : StatementCache) {entry : Entry} (hm : entry ∈ cache.entries) :
    users cache.entries entry.id = entry.users := by
  have unique := cache.names.unique
  unfold users
  generalize cache.entries = xs at *
  induction xs with
  | nil => simp at hm
  | cons e rest ih =>
    simp only [List.map_cons, List.nodup_cons] at unique
    rcases List.mem_cons.mp hm with rfl | hm
    · simp
    · have hne : e.id ≠ entry.id := fun he =>
        unique.1 (List.mem_map.mpr ⟨entry, hm, he.symm⟩)
      simpa [hne] using ih hm unique.2

private theorem users_touch (entries : List Entry) (n clock id : Nat)
    (hm : n = id → n ∈ entries.map Entry.id) :
    users (touch n clock entries) id = users entries id + (Use.reuse n).count id := by
  induction entries with
  | nil =>
    have hne : n ≠ id := by simpa using hm
    simp [touch, users, Use.count, hne]
  | cons e rest ih =>
    by_cases hn : e.id = n
    · subst n
      by_cases hid : e.id = id
      · simp [users, touch, Use.count, hid]
      · simpa [users, touch, hid] using ih (fun he => (hid he).elim)
    · have hm' : n = id → n ∈ rest.map Entry.id := by simpa [Ne.symm hn] using hm
      by_cases hid : e.id = id
      · subst id
        simp [users, touch, Use.count, hn, Ne.symm hn]
      · simpa [users, touch, hn, hid] using ih hm'

private theorem users_filter (entries : List Entry) (n id : Nat) :
    users (entries.filter (·.id != n)) id = if n = id then 0 else users entries id := by
  induction entries with
  | nil => simp [users]
  | cons e rest ih =>
    by_cases hn : e.id = n
    · subst n
      by_cases hid : e.id = id <;> simpa [users, hid] using ih
    · by_cases hid : e.id = id
      · subst id
        simp [users, hn, Ne.symm hn]
      · simpa [users, hn, hid] using ih

private theorem users_release (entries : List Entry) (n id : Nat) (retiring : Bool) :
    users (release n entries retiring) id = users entries id - (Use.reuse n).count id := by
  induction entries with
  | nil => simp [users, release]
  | cons e rest ih =>
    by_cases hn : e.id = n <;> by_cases hid : e.id = id
    · subst n
      simp [users, release, hid, Use.count]
    · subst n
      simpa [users, release, hid] using ih
    · subst id
      simp [users, release, hn, Ne.symm hn, Use.count]
    · simpa [users, release, hn, hid] using ih

private theorem users_fresh (cache : StatementCache) :
    users cache.entries cache.nextId = 0 := by
  have h : cache.entries.find? (·.id == cache.nextId) = none := by
    apply List.find?_eq_none.mpr
    intro entry hm
    exact fun he => Nat.ne_of_lt (cache.names.issued _ (List.mem_map.mpr ⟨entry, hm, rfl⟩))
      (beq_iff_eq.mp he)
  simp [users, h]

/-- Planning adds precisely the reference taken by the returned plan. -/
theorem plan_users (cache : StatementCache) (sql : String) (id : Nat) :
    users (cache.plan sql).1.entries id = users cache.entries id + (cache.plan sql).2.use.count id := by
  have consFresh (xs : List Entry) (clock : Nat) :
      users ({ sql, id := cache.nextId, lastUsed := clock } :: xs) id =
        (if cache.nextId = id then 1 else users xs id) := by
    by_cases h : cache.nextId = id <;> simp [users, h]
  unfold plan
  simp only
  split
  · next entry hfind =>
    split
    · exact users_touch cache.entries entry.id _ id
        (fun _ => List.mem_map.mpr ⟨entry, List.mem_of_find?_eq_some hfind, rfl⟩)
    · rfl
  · split
    · simp only [consFresh, Use.count]
      split
      · next h => simp [← h, users_fresh]
      · rfl
    · split
      · next victim hvictim =>
        simp only [consFresh, Use.count, users_filter]
        have ⟨hm, hu⟩ := victim?_mem hvictim
        split
        · next h => simp [← h, users_fresh]
        · split
          · next h => simp [← h, users_of_mem cache hm, hu]
          · rfl
      · rfl

/-- Every outcome releases exactly one reference, including stale failures
that resolve before a previously admitted peer. -/
theorem settle_users (cache : StatementCache) (use : Use) (outcome : Outcome) (id : Nat) :
    users (cache.settle use outcome).entries id = users cache.entries id - use.count id := by
  suffices ∀ n, users (cache.settleNamed n outcome).entries id =
      users cache.entries id - (Use.reuse n).count id by
    cases use with
    | unnamed => rfl
    | prepare n | reuse n => exact this n
  intro n
  unfold settleNamed
  split
  · next h =>
    by_cases hn : n = id
    · subst n
      simp [users, h]
    · simp [Use.count, hn]
  · next entry h =>
    simp only
    split
    · next hlast =>
      have hle : entry.users ≤ 1 := by simp at hlast; exact hlast.2
      have hr : users (cache.entries.filter (·.id != n)) id =
          users cache.entries id - (Use.reuse n).count id := by
        rw [users_filter, Use.count]
        split
        · next hn =>
          subst n
          simp [users, h, Nat.sub_eq_zero_of_le hle]
        · rfl
      split <;> exact hr
    · exact users_release _ _ _ _

theorem requeue_users (cache : StatementCache) (close : List Nat) (id : Nat) :
    users (cache.requeue close).entries id = users cache.entries id := rfl

/-- **Close is safe.** Even a pending Close from a stale or unsent batch
requires zero outstanding references. -/
theorem plan_close_idle (cache : StatementCache) (sql : String) (id : Nat)
    (h : id ∈ (cache.plan sql).2.close) :
    users cache.entries id = 0 ∧
      (∀ entry ∈ cache.entries, entry.id = id → entry.users = 0) ∧
      (id ∈ cache.garbage ∨ ∃ entry ∈ cache.entries, entry.id = id ∧ entry.users = 0) := by
  have source := close_source cache sql id h
  suffices idle : users cache.entries id = 0 by
    refine ⟨idle, ?_, source⟩
    rintro entry hm rfl
    exact (users_of_mem cache hm).symm.trans idle
  rcases source with hg | ⟨entry, hm, rfl, hu⟩
  · have hnone : cache.entries.find? (·.id == id) = none :=
      List.find?_eq_none.mpr fun e he hid =>
        (cache.names.retired id hg).2 (List.mem_map.mpr ⟨e, he, beq_iff_eq.mp hid⟩)
    simp [users, hnone]
  · exact (users_of_mem cache hm).trans hu

/-- In particular, a stale result cannot permit a Close while another
batch is outstanding. This holds for any outcome and any follow-up SQL. -/
theorem settle_shared_no_close (cache : StatementCache) (use : Use) (outcome : Outcome)
    (sql : String) (entry : Entry) (hm : entry ∈ cache.entries) (hbusy : 1 < entry.users) :
    entry.id ∉ ((cache.settle use outcome).plan sql).2.close := by
  intro h
  have idle := (plan_close_idle _ sql entry.id h).1
  rw [settle_users, users_of_mem cache hm] at idle
  have bound : use.count entry.id ≤ 1 := by
    cases use <;> simp [Use.count] <;> split <;> decide
  omega

end StatementCache

end Pg
