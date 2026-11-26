module

public import Init.Data.List.Lemmas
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
* a server-side `Close` is planned only for a statement no in-flight batch
  refers to, or one already found unusable (`plan_close_idle`).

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

/-- Choose how to run `sql` and account for the batch about to be submitted.
Every plan must later be passed to `settle` exactly once. -/
def plan (cache : StatementCache) (sql : String) : StatementCache × Plan :=
  let clock := cache.clock + 1
  let close := cache.garbage.take maxClosesPerPlan
  let cache := { cache with clock, garbage := cache.garbage.drop maxClosesPerPlan }
  match cache.entries.find? (·.sql == sql) with
  | some entry =>
    if entry.ready then
      ({ cache with
          entries := touch entry.id clock cache.entries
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
          stats := { cache.stats with prepared := cache.stats.prepared + 1 } },
        { close, use := .prepare fresh.id })
    else
      match victim? cache.entries with
      | some victim =>
        ({ cache with
            entries := fresh :: cache.entries.filter (·.id != victim.id)
            nextId := cache.nextId + 1
            stats := { cache.stats with
              prepared := cache.stats.prepared + 1
              evicted := cache.stats.evicted + 1 } },
          { close := victim.id :: close, use := .prepare fresh.id })
      | none =>
        ({ cache with stats := { cache.stats with unnamed := cache.stats.unnamed + 1 } },
          { close, use := .unnamed })

/-- The batch is over and the named statement is usable. -/
def release (id : Nat) (entries : List Entry) : List Entry :=
  entries.map fun entry =>
    if entry.id == id then { entry with users := entry.users - 1, ready := true } else entry

/-- Report what happened to a plan's statement.  `stale` schedules a `Close`
so a statement the server still holds but will not run is not leaked. -/
def settle (cache : StatementCache) (use : Use) (outcome : Outcome) : StatementCache :=
  match use with
  | .unnamed => cache
  | .reuse id | .prepare id =>
    match outcome with
    | .kept => { cache with entries := release id cache.entries }
    | .absent =>
      { cache with
        entries := cache.entries.filter (·.id != id)
        stats := { cache.stats with invalidated := cache.stats.invalidated + 1 } }
    | .stale =>
      { cache with
        entries := cache.entries.filter (·.id != id)
        garbage := id :: cache.garbage
        stats := { cache.stats with invalidated := cache.stats.invalidated + 1 } }

/-- Put back the closes of a batch that was never sent. -/
def requeue (cache : StatementCache) (close : List Nat) : StatementCache :=
  { cache with garbage := close ++ cache.garbage }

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
  unfold settle
  cases use <;> cases outcome <;> simp [List.length_filter_le]

/-- **Reuse is sound.** A `reuse` plan names an entry for exactly this SQL
text whose `ParseComplete` was observed. -/
theorem plan_reuse_sound (cache : StatementCache) (sql : String) (id : Nat)
    (h : (cache.plan sql).2.use = .reuse id) :
    ∃ entry ∈ cache.entries, entry.id = id ∧ entry.sql = sql ∧ entry.ready = true := by
  unfold plan at h
  simp only at h
  split at h
  · next entry hfind =>
    split at h
    · next hready =>
      simp only [Use.reuse.injEq] at h
      have hsql := List.find?_some hfind
      exact ⟨entry, List.mem_of_find?_eq_some hfind, h, by simpa using hsql, hready⟩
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
theorem plan_ids_lt (cache : StatementCache) (sql : String)
    (h : ∀ entry ∈ cache.entries, entry.id < cache.nextId) :
    ∀ entry ∈ (cache.plan sql).1.entries, entry.id < (cache.plan sql).1.nextId := by
  unfold plan
  simp only
  split
  · split
    · intro entry hmem
      simp only [touch, List.mem_map] at hmem
      obtain ⟨source, hsource, rfl⟩ := hmem
      have := h source hsource
      split <;> simpa using this
    · simpa using h
  · split
    · intro entry hmem
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · simp
      · exact Nat.lt_succ_of_lt (h entry hmem)
    · split
      · intro entry hmem
        simp only [List.mem_cons, List.mem_filter] at hmem
        rcases hmem with rfl | hmem
        · simp
        · exact Nat.lt_succ_of_lt (h entry hmem.1)
      · simpa using h

/-- Settling keeps every cached identifier below `nextId`. -/
theorem settle_ids_lt (cache : StatementCache) (use : Use) (outcome : Outcome)
    (h : ∀ entry ∈ cache.entries, entry.id < cache.nextId) :
    ∀ entry ∈ (cache.settle use outcome).entries,
      entry.id < (cache.settle use outcome).nextId := by
  unfold settle
  cases use <;> cases outcome <;> simp only <;> intro entry hmem
  all_goals first
    | exact h entry hmem
    | (simp only [List.mem_filter] at hmem; exact h entry hmem.1)
    | (simp only [release, List.mem_map] at hmem
       obtain ⟨source, hsource, rfl⟩ := hmem
       have := h source hsource
       split <;> simpa using this)

/-- **Close is safe.** A planned `Close` targets either a name already found
unusable, or a cached statement no in-flight batch refers to. -/
theorem plan_close_idle (cache : StatementCache) (sql : String) (id : Nat)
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

end StatementCache

end Pg
