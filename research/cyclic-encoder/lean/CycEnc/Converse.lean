import CycEnc.Text

/-!
# A satisfying assignment gives a colouring

The other direction: an assignment that satisfies `formula n k sym` gives a colouring in orbit form with at least `k`
orbits (`Model n k 0`, without normalisation), provided that the hash table has room for all keys
(`(rawKeys n).length < cells`, which holds for `n ≤ 223`).
-/

set_option autoImplicit false

namespace CycEnc

open Std.Sat

/-! ## Reading clauses -/

theorem holds2 {a : Nat → Bool} {v w : Nat} (h : CNF.Clause.eval a [neg v, pos w] = true) (hv : a v = true) :
    a w = true := by
  rw [eval_neg, eval_pos, hv] at h
  simpa using h

theorem holds2' {a : Nat → Bool} {v w : Nat} (h : CNF.Clause.eval a [neg v, neg w] = true) (hv : a v = true) :
    a w = false := by
  rw [eval_neg, eval_neg, hv] at h
  simpa using h

/-! ## Orbits -/

theorem orbitBlock_of_part {a : Nat → Bool} {n : Nat} (ds : List Nat) : ∀ nv, SatAll a (orbitPart n ds nv).1 →
    ∀ d ∈ ds, ∃ nv', SatAll a (orbitBlock n d nv') := by
  induction ds with
  | nil => exact fun _ _ d hd => absurd hd (by simp)
  | cons e ds ih =>
    intro nv h d hd
    simp only [orbitPart] at h
    rw [satAll_append] at h
    rcases List.mem_cons.mp hd with rfl | hd
    · exact ⟨nv, h.1⟩
    · exact ih _ h.2 d hd

/-- What the clauses of an orbit say. -/
structure OrbitFacts (a : Nat → Bool) (n d : Nat) : Prop where
  some : a (P n d) = true → ∃ g, g < n ∧ a (X n d g) = true
  pres : ∀ g, g < n → a (X n d g) = true → a (P n d) = true
  uniq : ∀ g g', g < n → g' < n → a (X n d g) = true → a (X n d g') = true → g = g'

theorem orbitFacts {a : Nat → Bool} {n d nv : Nat} (h : SatAll a (orbitBlock n d nv)) : OrbitFacts a n d := by
  rw [orbitBlock, satAll_cons, satAll_append] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hamo : ∀ g, g < n → SatAll a (amo n d nv g) := fun g hg c hc =>
    h3 c (List.mem_flatMap.mpr ⟨g, List.mem_range.mpr hg, hc⟩)
  -- the chain
  have c1 : ∀ g, g < n - 1 → a (X n d g) = true → a (nv + 1 + g) = true := by
    intro g hg hx
    have := hamo g (by omega)
    unfold amo at this
    rw [if_pos hg, satAll_cons] at this
    exact holds2 this.1 hx
  have c2 : ∀ g, 0 < g → g < n - 1 → a (nv + g) = true → a (nv + 1 + g) = true := by
    intro g h0 hg hx
    have := hamo g (by omega)
    unfold amo at this
    rw [if_pos hg, if_pos h0, satAll_cons, satAll_cons] at this
    exact holds2 this.2.1 hx
  have c3 : ∀ g, 0 < g → g < n → a (nv + g) = true → a (X n d g) = false := by
    intro g h0 hg hx
    have := hamo g hg
    unfold amo at this
    split at this
    · rw [satAll_cons, satAll_cons, satAll_cons] at this
      exact holds2' this.2.2.1 hx
    · rw [satAll_cons] at this
      exact holds2' this.1 hx
  have chain : ∀ g, a (X n d g) = true → ∀ j, g + j < n - 1 → a (nv + 1 + (g + j)) = true := by
    intro g hx j
    induction j with
    | zero => exact fun hj => c1 g hj hx
    | succ j ih =>
      intro hj
      have := c2 (g + (j + 1)) (by omega) hj
      rw [show nv + (g + (j + 1)) = nv + 1 + (g + j) by omega] at this
      exact this (ih (by omega))
  have lt : ∀ g g', g < g' → g' < n → a (X n d g) = true → a (X n d g') = true → False := by
    intro g g' hlt hg' hx hx'
    have e := chain g hx (g' - 1 - g) (by omega)
    rw [show nv + 1 + (g + (g' - 1 - g)) = nv + g' by omega] at e
    rw [c3 g' (by omega) hg' e] at hx'
    exact absurd hx' (by decide)
  refine ⟨fun hp => ?_, fun g hg hx => ?_, fun g g' hg hg' hx hx' => ?_⟩
  · rw [eval_neg, hp, Bool.not_true, Bool.false_or] at h1
    simp only [CNF.Clause.eval, List.any_map, List.any_eq_true, List.mem_range] at h1
    obtain ⟨g, hg, h⟩ := h1
    exact ⟨g, hg, by simpa [pos] using h⟩
  · exact holds2 (h2 _ (List.mem_map.mpr ⟨g, List.mem_range.mpr hg, rfl⟩)) hx
  · rcases Nat.lt_trichotomy g g' with hlt | heq | hlt
    · exact absurd (lt g g' hlt hg' hx hx') id
    · exact heq
    · exact absurd (lt g' g hlt hg hx' hx) id

/-- The offset of an orbit, read off an assignment. -/
def offOf (a : Nat → Bool) (n d : Nat) : Nat := ((List.range n).find? fun g => a (X n d g)).getD 0

theorem offOf_lt {a : Nat → Bool} {n d : Nat} (hn : 0 < n) : offOf a n d < n := by
  unfold offOf
  cases h : (List.range n).find? fun g => a (X n d g) with
  | none => exact hn
  | some g => exact List.mem_range.mp (List.mem_of_find?_eq_some h)

theorem offOf_spec {a : Nat → Bool} {n d : Nat} (hf : OrbitFacts a n d) (hp : a (P n d) = true) :
    a (X n d (offOf a n d)) = true := by
  obtain ⟨g, hg, hx⟩ := hf.some hp
  have hs : ((List.range n).find? fun g => a (X n d g)).isSome = true := by
    rw [List.find?_isSome]
    exact ⟨g, List.mem_range.mpr hg, hx⟩
  obtain ⟨g', h'⟩ := Option.isSome_iff_exists.mp hs
  have := List.find?_some h'
  rw [offOf, h', Option.getD_some]
  exact this

/-! ## The hash table -/

/-- Every occupied cell is in the list of the entries. -/
def TableInv (t : Table) : Prop := ∀ (j : Nat) (q : Key), t.cell[j]? = some q → (j, q) ∈ t.log

theorem probe_none (cell : Std.HashMap Nat Key) (k : Key) : ∀ fuel i, i < cells → probe cell k fuel i = none →
    (∃ j : Nat, cell[j]? = some k) ∨ ∀ j, j < fuel → ∃ q, cell[(i + j) % cells]? = some q := by
  intro fuel
  induction fuel with
  | zero => exact fun i _ _ => Or.inr fun j hj => absurd hj (by omega)
  | succ fuel ih =>
    intro i hi h
    rw [probe] at h
    cases hc : cell[i]? with
    | none => rw [hc] at h; exact absurd h (by simp)
    | some k' =>
      rw [hc] at h
      simp only at h
      by_cases hk : k' = k
      · exact Or.inl ⟨i, by rw [hc, hk]⟩
      · rw [if_neg hk] at h
        rcases ih ((i + 1) % cells) (Nat.mod_lt _ (by unfold cells; omega)) h with h | h
        · exact Or.inl h
        · refine Or.inr fun j hj => ?_
          cases j with
          | zero => exact ⟨k', by rw [Nat.add_zero, Nat.mod_eq_of_lt hi, hc]⟩
          | succ j =>
            have := h j (by omega)
            rwa [Nat.mod_add_mod, show i + 1 + j = i + (j + 1) by omega] at this

/-- A list that contains `0 .. N - 1` has at least `N` entries. -/
theorem length_ge_of_mem (N : Nat) : ∀ l : List Nat, (∀ j, j < N → j ∈ l) → N ≤ l.length := by
  induction N with
  | zero => exact fun _ _ => Nat.zero_le _
  | succ N ih =>
    intro l h
    have hN : N ∈ l := h N (by omega)
    have h1 := ih (l.filter fun j => j != N) fun j hj =>
      List.mem_filter.mpr ⟨h j (by omega), by simp; omega⟩
    have h2 : (l.filter fun j => j != N).length < l.length := by
      rw [List.length_filter_lt_length_iff_exists]
      exact ⟨N, hN, by simp⟩
    omega

theorem home_lt (k : Key) : home k < cells := Nat.mod_lt _ (by unfold cells; omega)

theorem mem_of_probe_none {t : Table} (hi : TableInv t) (hl : t.log.length < cells) {k : Key}
    (h : probe t.cell k cells (home k) = none) : ∃ j, (j, k) ∈ t.log := by
  rcases probe_none t.cell k cells (home k) (home_lt k) h with ⟨j, hj⟩ | hfull
  · exact ⟨j, hi j k hj⟩
  · exfalso
    have : cells ≤ (t.log.map fun e => e.1).length := by
      apply length_ge_of_mem
      intro c hc
      have hh := home_lt k
      have hj : ∃ j, j < cells ∧ (home k + j) % cells = c := by
        by_cases hle : home k ≤ c
        · refine ⟨c - home k, by omega, ?_⟩
          rw [show home k + (c - home k) = c by omega, Nat.mod_eq_of_lt hc]
        · refine ⟨c + cells - home k, by omega, ?_⟩
          rw [show home k + (c + cells - home k) = c + cells by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hc]
      obtain ⟨j, hj, e⟩ := hj
      obtain ⟨q, hq⟩ := hfull j hj
      rw [e] at hq
      exact List.mem_map.mpr ⟨(c, q), hi c q hq, rfl⟩
    rw [List.length_map] at this
    omega

theorem ins_facts {t : Table} (hi : TableInv t) (hl : t.log.length < cells) (k : Key) :
    TableInv (t.ins k) ∧ (∃ j, (j, k) ∈ (t.ins k).log) ∧ (∀ e ∈ t.log, e ∈ (t.ins k).log) ∧
      (t.ins k).log.length ≤ t.log.length + 1 := by
  unfold Table.ins
  cases h : probe t.cell k cells (home k) with
  | none => exact ⟨hi, mem_of_probe_none hi hl h, fun e he => he, by simp⟩
  | some i =>
    refine ⟨fun j q hq => ?_, ⟨i, List.mem_cons_self⟩, fun e he => List.mem_cons_of_mem _ he, by simp⟩
    simp only at hq ⊢
    rw [Std.HashMap.getElem?_insert] at hq
    split at hq
    · next e =>
      obtain rfl := Option.some.inj hq
      rw [← eq_of_beq e]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hi j q hq)

theorem foldl_ins_facts (ks : List Key) : ∀ t, TableInv t → t.log.length + ks.length ≤ cells →
    TableInv (ks.foldl Table.ins t) ∧ (∀ e ∈ t.log, e ∈ (ks.foldl Table.ins t).log) ∧
      (∀ q ∈ ks, ∃ j, (j, q) ∈ (ks.foldl Table.ins t).log) ∧
      (ks.foldl Table.ins t).log.length ≤ t.log.length + ks.length := by
  induction ks with
  | nil => exact fun t hi _ => ⟨hi, fun e he => he, fun q hq => absurd hq (by simp), by simp⟩
  | cons k ks ih =>
    intro t hi hl
    rw [List.length_cons] at hl
    obtain ⟨a1, ⟨j, a2⟩, a3, a4⟩ := ins_facts hi (by omega) k
    obtain ⟨b1, b2, b3, b4⟩ := ih (t.ins k) a1 (by omega)
    refine ⟨b1, fun e he => b2 e (a3 e he), fun q hq => ?_, ?_⟩
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨j, b2 _ a2⟩
      · exact b3 q hq
    · rw [List.foldl_cons, List.length_cons]
      omega

theorem mem_scan {t : Table} {q : Key} : q ∈ t.scan ↔ ∃ j, (j, q) ∈ t.log := by
  simp only [Table.scan, List.mem_map, List.mem_mergeSort]
  constructor
  · rintro ⟨⟨j, q'⟩, h, rfl⟩
    exact ⟨j, h⟩
  · rintro ⟨j, h⟩
    exact ⟨(j, q), h, rfl⟩

section Room

variable {n : Nat} (hroom : (rawKeys n).length < cells)
include hroom

theorem table_facts : TableInv (table n) ∧ (∀ q ∈ rawKeys n, q ∈ (table n).scan) ∧ (table n).log.length < cells := by
  have h0 : TableInv ⟨∅, []⟩ := fun j q h => by simp at h
  obtain ⟨b1, _, b3, b4⟩ := foldl_ins_facts (rawKeys n) ⟨∅, []⟩ h0 (by simp only [List.length_nil]; omega)
  refine ⟨b1, fun q hq => mem_scan.mpr (b3 q hq), ?_⟩
  simp only [List.length_nil, Nat.zero_add] at b4
  exact Nat.lt_of_le_of_lt b4 hroom

theorem has_mem {q : Key} (h : (table n).has q = true) : q ∈ (table n).scan := by
  obtain ⟨h1, _, h3⟩ := table_facts hroom
  unfold Table.has at h
  rw [Option.isNone_iff_eq_none] at h
  exact mem_scan.mpr (mem_of_probe_none h1 h3 h)

/-- Every key is kept or there is a kept key with the same difference and fewer other orbits. -/
theorem kept_or {q : Key} (hq : q ∈ (table n).scan) :
    ∃ r ∈ (table n).scan.filter (fun q => !subsumed (table n) q), r.da = q.da ∧ r.db = q.db ∧ r.dl = q.dl ∧
      (r.o1 ≠ 0 → r.o1 = q.o1 ∨ r.o1 = q.o2) ∧ (r.o2 ≠ 0 → r.o2 = q.o1 ∨ r.o2 = q.o2) := by
  -- the key without other orbits is kept as soon as it is in the table
  have h0 : (table n).has ⟨q.da, q.db, q.dl, 0, 0⟩ = true →
      ∃ r ∈ (table n).scan.filter (fun q => !subsumed (table n) q), r.da = q.da ∧ r.db = q.db ∧ r.dl = q.dl ∧
        (r.o1 ≠ 0 → r.o1 = q.o1 ∨ r.o1 = q.o2) ∧ (r.o2 ≠ 0 → r.o2 = q.o1 ∨ r.o2 = q.o2) := by
    intro h
    refine ⟨⟨q.da, q.db, q.dl, 0, 0⟩, List.mem_filter.mpr ⟨has_mem hroom h, ?_⟩, rfl, rfl, rfl, fun h => absurd rfl h,
      fun h => absurd rfl h⟩
    simp [subsumed]
  -- a key with one other orbit
  have h1 : ∀ o, o = q.o1 ∨ o = q.o2 → (table n).has ⟨q.da, q.db, q.dl, 0, o⟩ = true →
      ∃ r ∈ (table n).scan.filter (fun q => !subsumed (table n) q), r.da = q.da ∧ r.db = q.db ∧ r.dl = q.dl ∧
        (r.o1 ≠ 0 → r.o1 = q.o1 ∨ r.o1 = q.o2) ∧ (r.o2 ≠ 0 → r.o2 = q.o1 ∨ r.o2 = q.o2) := by
    intro o ho h
    cases hs : subsumed (table n) ⟨q.da, q.db, q.dl, 0, o⟩ with
    | false =>
      exact ⟨⟨q.da, q.db, q.dl, 0, o⟩, List.mem_filter.mpr ⟨has_mem hroom h, by simp [hs]⟩, rfl, rfl, rfl,
        fun h => absurd rfl h, fun _ => ho⟩
    | true =>
      simp only [subsumed, Bool.and_eq_true, Bool.or_eq_true, bne_self_eq_false, Bool.false_and, Bool.false_eq_true,
        or_false] at hs
      exact h0 hs.2
  cases hs : subsumed (table n) q with
  | false => exact ⟨q, List.mem_filter.mpr ⟨hq, by simp [hs]⟩, rfl, rfl, rfl, fun _ => Or.inl rfl, fun _ => Or.inr rfl⟩
  | true =>
    simp only [subsumed, Bool.and_eq_true, Bool.or_eq_true] at hs
    rcases hs.2 with h | ⟨_, h | h⟩
    · exact h0 h
    · exact h1 q.o2 (Or.inr rfl) h
    · exact h1 q.o1 (Or.inl rfl) h

end Room

/-! ## Forbidden differences -/

theorem keyFold_mono {n : Nat} (ks : List Key) : ∀ st, ∀ b ∈ st.out, b ∈ (ks.foldl (keyStep n) st).out := by
  induction ks with
  | nil => exact fun _ _ hb => hb
  | cons q ks ih =>
    intro st b hb
    apply ih
    unfold keyStep
    split
    · exact List.mem_cons_of_mem _ hb
    · exact List.mem_cons_of_mem _ hb

/-- The definition of an auxiliary variable depends only on the triple. -/
theorem defY_congr {n y : Nat} {q r : Key} (h : (q.da, q.db, q.dl) = (r.da, r.db, r.dl)) : defY n y q = defY n y r := by
  simp only [Prod.mk.injEq] at h
  simp only [defY, h.1, h.2.1, h.2.2]

theorem keyFold_clauses {a : Nat → Bool} {n : Nat} (ks : List Key) : ∀ st,
    (∀ b ∈ (ks.foldl (keyStep n) st).out, SatAll a b) →
    (∀ (t : Nat × Nat × Nat) (y : Nat), st.yv[t]? = some y → ∀ q : Key, (q.da, q.db, q.dl) = t → SatAll a (defY n y q)) →
    ∀ q ∈ ks, ∃ y, SatAll a (defY n y q) ∧ CNF.Clause.eval a (forbid n y q) = true := by
  induction ks with
  | nil => exact fun _ _ _ q hq => absurd hq (by simp)
  | cons r ks ih =>
    intro st hout hy
    rw [List.foldl_cons] at hout
    have hmono := keyFold_mono (n := n) ks (keyStep n st r)
    cases hc : st.yv[(r.da, r.db, r.dl)]? with
    | some y =>
      have hst : keyStep n st r = ⟨st.nv, st.yv, [forbid n y r] :: st.out⟩ := by
        unfold keyStep
        rw [hc]
      have hf : CNF.Clause.eval a (forbid n y r) = true :=
        hout _ (hmono [forbid n y r] (by rw [hst]; exact List.mem_cons_self)) _ List.mem_cons_self
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨y, hy _ y hc _ rfl, hf⟩
      · exact ih (keyStep n st r) hout (by rw [hst]; exact hy) q hq
    | none =>
      have hst : keyStep n st r = ⟨st.nv + 1, st.yv.insert (r.da, r.db, r.dl) (st.nv + 1),
          (defY n (st.nv + 1) r ++ [forbid n (st.nv + 1) r]) :: st.out⟩ := by
        unfold keyStep
        rw [hc]
      have hb := hout _ (hmono (defY n (st.nv + 1) r ++ [forbid n (st.nv + 1) r]) (by rw [hst]; exact List.mem_cons_self))
      rw [satAll_append, satAll_cons] at hb
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨st.nv + 1, hb.1, hb.2.1⟩
      · refine ih (keyStep n st r) hout ?_ q hq
        rw [hst]
        intro t y ht s hs
        simp only at ht
        rw [Std.HashMap.getElem?_insert] at ht
        split at ht
        · next e =>
          obtain rfl := Option.some.inj ht
          rw [defY_congr (hs.trans (eq_of_beq e).symm)]
          exact hb.1
        · exact hy t y ht s hs

theorem key_excluded {a : Nat → Bool} {n y g : Nat} {q : Key} (hy : SatAll a (defY n y q))
    (hf : CNF.Clause.eval a (forbid n y q) = true) (hg : g < n) (ha : a (X n q.da g) = true)
    (hb : a (X n q.db (g + n - q.dl)) = true) (h1 : q.o1 ≠ 0 → a (P n q.o1) = true)
    (h2 : q.o2 ≠ 0 → a (P n q.o2) = true) : False := by
  have hdef := hy _ (List.mem_map.mpr ⟨g, List.mem_range.mpr hg, rfl⟩)
  rw [eval_neg, eval_neg, eval_pos, ha, hb] at hdef
  have hyt : a y = true := by simpa using hdef
  rw [forbid, eval_neg, eval_clause_append, hyt, Bool.not_true, Bool.false_or, Bool.or_eq_true] at hf
  rcases hf with hf | hf
  · split at hf
    · exact absurd hf (by simp)
    · next h => rw [eval_neg, h1 h] at hf; exact absurd hf (by simp)
  · split at hf
    · exact absurd hf (by simp)
    · next h => rw [eval_neg, h2 h] at hf; exact absurd hf (by simp)

/-! ## Counting -/

theorem cardRows_sound {a : Nat → Bool} {n m : Nat} (hm : 0 < m) (len : Nat) : ∀ i0 nv,
    SatAll a (cardRows n m (List.range' (i0 + 1) len) nv).1 → absent (fun d => a (P n d)) i0 ≤ m → m ≤ nv →
    (0 < i0 → ∀ j, 1 ≤ j → j ≤ m → j ≤ absent (fun d => a (P n d)) i0 → a (nv - m + j) = true) →
    absent (fun d => a (P n d)) (i0 + len) ≤ m := by
  induction len with
  | zero => exact fun i0 nv _ h _ _ => h
  | succ len ih =>
    intro i0 nv hsat hle hmv hprev
    rw [List.range'_succ] at hsat
    simp only [cardRows] at hsat
    rw [satAll_append] at hsat
    obtain ⟨hrow, hrest⟩ := hsat
    have hs := absent_succ (fun d => a (P n d)) i0
    rw [cardRow, satAll_cons, eval_pos, eval_pos] at hrow
    obtain ⟨hfirst, hrow⟩ := hrow
    -- the new values
    have hnew : ∀ j, 1 ≤ j → j ≤ m → j ≤ absent (fun d => a (P n d)) (i0 + 1) → a (nv + j) = true := by
      intro j h1 h2 h3
      by_cases hi : i0 = 0
      · subst hi
        simp only [absent] at hs h3
        cases hp : a (P n (0 + 1)) with
        | true => simp only [hp, if_true] at h3; omega
        | false =>
          simp only [hp, Bool.false_eq_true, if_false] at h3
          obtain rfl : j = 1 := by omega
          rw [hp] at hfirst
          simpa using hfirst
      · rw [if_neg (by omega), satAll_append, satAll_append] at hrow
        obtain ⟨r1, r2, r3⟩ := hrow
        have hprev := hprev (by omega)
        cases hp : a (P n (i0 + 1)) with
        | true =>
          simp only [hp, if_true] at hs
          have hc := r1 _ (List.mem_map.mpr ⟨j - 1, List.mem_range.mpr (by omega), rfl⟩)
          rw [show j - 1 + 1 = j by omega] at hc
          exact holds2 hc (hprev j h1 h2 (by omega))
        | false =>
          simp only [hp, Bool.false_eq_true, if_false] at hs
          by_cases h1j : j = 1
          · subst h1j
            rw [hp] at hfirst
            simpa using hfirst
          · have hc := r2 _ (List.mem_map.mpr ⟨j - 2, List.mem_range.mpr (by omega), rfl⟩)
            rw [show j - 2 + 1 = j - 1 by omega, show j - 2 + 2 = j by omega, eval_pos, eval_neg, eval_pos, hp,
              hprev (j - 1) (by omega) (by omega) (by omega)] at hc
            simpa using hc
    have hle' : absent (fun d => a (P n d)) (i0 + 1) ≤ m := by
      by_cases hi : i0 = 0
      · subst hi
        simp only [absent]
        split <;> omega
      · rw [if_neg (by omega), satAll_append, satAll_append] at hrow
        obtain ⟨r1, r2, r3⟩ := hrow
        cases hp : a (P n (i0 + 1)) with
        | true => simp only [hp, if_true] at hs; omega
        | false =>
          simp only [hp, Bool.false_eq_true, if_false] at hs
          by_cases he : absent (fun d => a (P n d)) i0 = m
          · exfalso
            rw [satAll_cons, eval_pos, eval_neg, hp, hprev (by omega) m (by omega) (Nat.le_refl _) (by omega)] at r3
            simp at r3
          · omega
    have := ih (i0 + 1) (nv + m) hrest hle' (by omega) (fun _ j h1 h2 h3 => by
      rw [show nv + m - m + j = nv + j by omega]
      exact hnew j h1 h2 h3)
    rwa [show i0 + 1 + len = i0 + (len + 1) by omega] at this

theorem cardPart_sound {a : Nat → Bool} {n k nv : Nat} (h : SatAll a (cardPart n k nv).1) (hv : baseVars n ≤ nv) :
    absent (fun d => a (P n d)) (orbs n) + k ≤ orbs n := by
  unfold cardPart at h
  split at h
  · exfalso
    rw [satAll_cons, satAll_cons, eval_pos, eval_neg] at h
    obtain ⟨h1, h2, _⟩ := h
    simp only [CNF.Clause.eval_nil, Bool.or_false] at h1 h2
    rw [h1] at h2
    exact absurd h2 (by decide)
  · split at h
    · have hz : ∀ i, i ≤ orbs n → absent (fun d => a (P n d)) i = 0 := by
        intro i
        induction i with
        | zero => exact fun _ => rfl
        | succ i ih =>
          intro hi
          have hp := h _ (List.mem_map.mpr ⟨i + 1, mem_orbitList.mpr ⟨by omega, hi⟩, rfl⟩)
          rw [eval_pos, CNF.Clause.eval_nil, Bool.or_false] at hp
          rw [absent_succ, ih (by omega)]
          simp [hp]
      rw [hz _ (Nat.le_refl _)]
      omega
    · have := cardRows_sound (a := a) (n := n) (m := orbs n - k) (by omega) (orbs n) 0 nv h (Nat.zero_le _)
        (by unfold baseVars at hv; omega) (fun h => absurd h (by omega))
      rw [Nat.zero_add] at this
      omega

/-! ## The colouring -/

/-- The clauses of the orbits. -/
theorem orbitFacts_of_sat {a : Nat → Bool} {n k sym : Nat} (h : CNF.eval a (formula n k sym) = true) {d : Nat}
    (d1 : 1 ≤ d) (d2 : d ≤ orbs n) : OrbitFacts a n d := by
  rw [eval_eq_true_iff] at h
  simp only [formula, build] at h
  rw [satAll_append] at h
  obtain ⟨nv', hs⟩ := orbitBlock_of_part (orbitList n) _ h.1 d (mem_orbitList.mpr ⟨d1, d2⟩)
  exact orbitFacts hs

/-- The colouring of a satisfying assignment: presence and offsets are read off. -/
theorem model_of_sat_facts {a : Nat → Bool} {n k sym : Nat} (hn : 0 < n) (hroom : (rawKeys n).length < cells)
    (h : CNF.eval a (formula n k sym) = true) :
    ∃ M : Model n k 0, M.p = (fun d => a (P n d)) ∧ M.off = offOf a n := by
  have hfacts : ∀ d, 1 ≤ d → d ≤ orbs n → OrbitFacts a n d := fun d d1 d2 => orbitFacts_of_sat h d1 d2
  rw [eval_eq_true_iff] at h
  simp only [formula, build] at h
  rw [satAll_append, satAll_append, satAll_append] at h
  obtain ⟨_, h2, h3, _⟩ := h
  have hb : baseVars n ≤ orbs n * n + orbs n := Nat.le_refl _
  obtain ⟨a1, _⟩ := orbitPart_rng (n := n) (orbitList n) (orbs n * n + orbs n) (fun d hd => mem_orbitList.mp hd) hb
  obtain ⟨b1, _⟩ := keyPart_rng (n := n) (nv := (orbitPart n (orbitList n) (orbs n * n + orbs n)).2)
    (ks := (table n).scan.filter fun q => !subsumed (table n) q) (by omega) fun q hq => mem_kept hq
  have hkeys := keyFold_clauses (a := a) (n := n) ((table n).scan.filter fun q => !subsumed (table n) q)
    ⟨(orbitPart n (orbitList n) (orbs n * n + orbs n)).2, ∅, []⟩
    (fun b hb c hc => h2 c (List.mem_flatten.mpr ⟨b, List.mem_reverse.mpr hb, hc⟩))
    (fun t y ht => by simp at ht)
  refine ⟨⟨fun d => a (P n d), offOf a n, fun d => offOf_lt hn, ?_, cardPart_sound h3 (by omega),
    fun h => absurd h (by decide), fun h => absurd h (by decide)⟩, rfl, rfl⟩
  intro q hq ha hb' ho1 ho2 heq
  obtain ⟨_, hall, _⟩ := table_facts hroom
  obtain ⟨r, hr, e1, e2, e3, e4, e5⟩ := kept_or hroom (hall q hq)
  obtain ⟨y, hy, hf⟩ := hkeys r hr
  have hrange := rawKeys_range (mem_kept hr)
  have hdl := hrange.dl_lt
  have hA := offOf_spec (hfacts r.da hrange.da_pos hrange.da_le) (by rw [e1]; exact ha)
  have hB := offOf_spec (hfacts r.db hrange.db_pos hrange.db_le) (by rw [e2]; exact hb')
  rw [← e1, ← e2, ← e3] at heq
  have hBlt : offOf a n r.db < n := offOf_lt hn
  have hX : X n r.db (offOf a n r.da + n - r.dl) = X n r.db (offOf a n r.db) := by
    unfold X
    congr 1
    rw [heq]
    by_cases hlt : offOf a n r.db + r.dl < n
    · rw [Nat.mod_eq_of_lt hlt, show offOf a n r.db + r.dl + n - r.dl = offOf a n r.db + n by omega, Nat.add_mod_right]
    · have : (offOf a n r.db + r.dl) % n = offOf a n r.db + r.dl - n := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [this, show offOf a n r.db + r.dl - n + n - r.dl = offOf a n r.db by omega]
  refine key_excluded hy hf (offOf_lt hn) hA (by rw [hX]; exact hB) (fun h0 => ?_) (fun h0 => ?_)
  · rcases e4 h0 with e | e
    · rw [e]; exact ho1 (by rw [← e]; exact h0)
    · rw [e]; exact ho2 (by rw [← e]; exact h0)
  · rcases e5 h0 with e | e
    · rw [e]; exact ho1 (by rw [← e]; exact h0)
    · rw [e]; exact ho2 (by rw [← e]; exact h0)

/-- **A satisfying assignment gives a colouring in orbit form with at least `k` orbits.** -/
theorem model_of_sat {a : Nat → Bool} {n k sym : Nat} (hn : 0 < n) (hroom : (rawKeys n).length < cells)
    (h : CNF.eval a (formula n k sym) = true) : Nonempty (Model n k 0) := by
  obtain ⟨M, _⟩ := model_of_sat_facts hn hroom h
  exact ⟨M⟩

/-! ## The table has room for all keys when `n ≤ 223` -/

theorem length_flatMap_le {β γ : Type} (l : List β) (f : β → List γ) (B : Nat) (h : ∀ x ∈ l, (f x).length ≤ B) :
    (l.flatMap f).length ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have h1 := h x (by simp)
    have h2 := ih fun y hy => h y (by simp [hy])
    omega

theorem pairKey_length (n : Nat) (s t : Nat × Nat) (x y : Nat) : (pairKey n s t x y).length ≤ 1 := by
  unfold pairKey
  split
  · simp
  · split <;> simp

theorem closedKeys_length (n v1 v2 v3 : Nat) : (closedKeys n v1 v2 v3).length ≤ 6 := by
  unfold closedKeys
  split
  · next s0 s1 s2 s3 _ _ _ _ =>
    simp only [walkKeys, List.length_append]
    have a := pairKey_length n s0 s1 s2.1 s3.1
    have b := pairKey_length n s0 s2 s1.1 s3.1
    have c := pairKey_length n s0 s3 s1.1 s2.1
    have d := pairKey_length n s1 s2 s0.1 s3.1
    have e := pairKey_length n s1 s3 s0.1 s2.1
    have f := pairKey_length n s2 s3 s0.1 s1.1
    omega
  · simp

theorem rawKeys_length (n : Nat) : (rawKeys n).length ≤ n * (n * (n * 6)) := by
  have h := length_flatMap_le (List.range n) (fun v1 =>
    if v1 = 0 ∨ step n 0 v1 = none then [] else
    (List.range n).flatMap fun v2 =>
      if v2 = 0 ∨ v2 = v1 ∨ step n v1 v2 = none then [] else
      (List.range n).flatMap fun v3 =>
        if v3 = 0 ∨ v3 = v1 ∨ v3 = v2 then [] else closedKeys n v1 v2 v3) (n * (n * 6)) (by
    intro v1 _
    dsimp only
    split
    · simp
    · have h2 := length_flatMap_le (List.range n) (fun v2 =>
        if v2 = 0 ∨ v2 = v1 ∨ step n v1 v2 = none then [] else
        (List.range n).flatMap fun v3 =>
          if v3 = 0 ∨ v3 = v1 ∨ v3 = v2 then [] else closedKeys n v1 v2 v3) (n * 6) (by
        intro v2 _
        dsimp only
        split
        · simp
        · have h3 := length_flatMap_le (List.range n) (fun v3 =>
            if v3 = 0 ∨ v3 = v1 ∨ v3 = v2 then [] else closedKeys n v1 v2 v3) 6 (by
            intro v3 _
            dsimp only
            split
            · simp
            · exact closedKeys_length n v1 v2 v3)
          rwa [List.length_range] at h3)
      rwa [List.length_range] at h2)
  rw [List.length_range] at h
  exact h

theorem room {n : Nat} (hn : n ≤ 223) : (rawKeys n).length < cells := by
  have h := rawKeys_length n
  have h1 : n * (n * (n * 6)) ≤ 223 * (223 * (223 * 6)) :=
    Nat.mul_le_mul hn (Nat.mul_le_mul hn (Nat.mul_le_mul hn (Nat.le_refl 6)))
  have h2 : 223 * (223 * (223 * 6)) < cells := by decide
  omega

end CycEnc

#print axioms CycEnc.table_facts
#print axioms CycEnc.model_of_sat
#print axioms CycEnc.room
