import CycEnc.Generator

/-!
# The formula is satisfied by every normalised colouring

`Model n k sym` collects what the formula needs to know about a colouring in orbit form: which orbits are present, their
offsets, that no forbidden difference occurs, that at least `k` orbits are present, and the two normalisations (the first
present orbit has the offset 0; the presence vector is lexicographically maximal under the multipliers).
`Model.sat` says that `formula n k sym` is then satisfiable.  Everything holds for all `n`, `k`, `sym`.
-/

set_option autoImplicit false

namespace CycEnc

open Std.Sat

/-! ## Evaluation -/

theorem eval_pos (a : Nat → Bool) (v : Nat) (c : Cls) :
    CNF.Clause.eval a (pos v :: c) = (a v || CNF.Clause.eval a c) := by
  simp [pos, CNF.Clause.eval_cons]

theorem eval_neg (a : Nat → Bool) (v : Nat) (c : Cls) :
    CNF.Clause.eval a (neg v :: c) = (!a v || CNF.Clause.eval a c) := by
  simp only [neg, CNF.Clause.eval_cons]
  cases a v <;> rfl

theorem eval_clause_append (a : Nat → Bool) (c d : Cls) :
    CNF.Clause.eval a (c ++ d) = (CNF.Clause.eval a c || CNF.Clause.eval a d) := by
  simp [CNF.Clause.eval, List.any_append]

/-- Some literal of a list of positive literals is true. -/
theorem eval_map_pos (a : Nat → Bool) {β : Type} (l : List β) (f : β → Nat) (x : β) (hx : x ∈ l) (h : a (f x) = true) :
    CNF.Clause.eval a (l.map fun y => pos (f y)) = true := by
  simp only [CNF.Clause.eval, List.any_map, List.any_eq_true]
  exact ⟨x, hx, by simp [pos, h]⟩

/-- All clauses of a list are true. -/
def SatAll (a : Nat → Bool) (cs : List Cls) : Prop := ∀ c ∈ cs, CNF.Clause.eval a c = true

theorem satAll_nil (a : Nat → Bool) : SatAll a [] := fun _ h => absurd h (by simp)

theorem satAll_cons {a : Nat → Bool} {c : Cls} {cs : List Cls} :
    SatAll a (c :: cs) ↔ CNF.Clause.eval a c = true ∧ SatAll a cs := by simp [SatAll]

theorem satAll_append {a : Nat → Bool} {cs ds : List Cls} : SatAll a (cs ++ ds) ↔ SatAll a cs ∧ SatAll a ds := by
  simp only [SatAll, List.mem_append]
  constructor
  · exact fun h => ⟨fun c hc => h c (Or.inl hc), fun c hc => h c (Or.inr hc)⟩
  · rintro ⟨h1, h2⟩ c (hc | hc)
    · exact h1 c hc
    · exact h2 c hc

theorem satAll_map {β : Type} {a : Nat → Bool} {l : List β} {f : β → Cls}
    (h : ∀ x ∈ l, CNF.Clause.eval a (f x) = true) : SatAll a (l.map f) := by
  intro c hc
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
  exact h x hx

theorem satAll_flatMap {β : Type} {a : Nat → Bool} {l : List β} {f : β → List Cls}
    (h : ∀ x ∈ l, SatAll a (f x)) : SatAll a (l.flatMap f) := by
  intro c hc
  obtain ⟨x, hx, hcx⟩ := List.mem_flatMap.mp hc
  exact h x hx c hcx

theorem eval_eq_true_iff (a : Nat → Bool) (f : CNF Nat) : CNF.eval a f = true ↔ SatAll a f := by
  simp [CNF.eval, SatAll, List.all_eq_true]

/-! ## Variable numbers -/

/-- All variable numbers of the clauses are in `1 .. nv`. -/
def Rng (cs : List Cls) (nv : Nat) : Prop := ∀ c ∈ cs, ∀ l ∈ c, 1 ≤ l.1 ∧ l.1 ≤ nv

/-- All variable numbers of the clause are in `1 .. nv`. -/
def RngC (c : Cls) (nv : Nat) : Prop := ∀ l ∈ c, 1 ≤ l.1 ∧ l.1 ≤ nv

theorem rngC_nil (nv : Nat) : RngC [] nv := fun _ h => absurd h (by simp)

theorem rngC_pos {v nv : Nat} {c : Cls} : RngC (pos v :: c) nv ↔ (1 ≤ v ∧ v ≤ nv) ∧ RngC c nv := by simp [RngC, pos]

theorem rngC_neg {v nv : Nat} {c : Cls} : RngC (neg v :: c) nv ↔ (1 ≤ v ∧ v ≤ nv) ∧ RngC c nv := by simp [RngC, neg]

theorem rngC_append {c d : Cls} {nv : Nat} : RngC (c ++ d) nv ↔ RngC c nv ∧ RngC d nv := by
  simp only [RngC, List.mem_append]
  constructor
  · exact fun h => ⟨fun l hl => h l (Or.inl hl), fun l hl => h l (Or.inr hl)⟩
  · rintro ⟨h1, h2⟩ l (hl | hl)
    · exact h1 l hl
    · exact h2 l hl

theorem rngC_map_pos {β : Type} {l : List β} {f : β → Nat} {nv : Nat} (h : ∀ x ∈ l, 1 ≤ f x ∧ f x ≤ nv) :
    RngC (l.map fun x => pos (f x)) nv := by
  intro m hm
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
  exact h x hx

theorem rng_nil (nv : Nat) : Rng [] nv := fun _ h => absurd h (by simp)

theorem rng_cons {c : Cls} {cs : List Cls} {nv : Nat} : Rng (c :: cs) nv ↔ RngC c nv ∧ Rng cs nv := by
  simp [Rng, RngC]

theorem rng_append {cs ds : List Cls} {nv : Nat} : Rng (cs ++ ds) nv ↔ Rng cs nv ∧ Rng ds nv := by
  simp only [Rng, List.mem_append]
  constructor
  · exact fun h => ⟨fun l hl => h l (Or.inl hl), fun l hl => h l (Or.inr hl)⟩
  · rintro ⟨h1, h2⟩ l (hl | hl)
    · exact h1 l hl
    · exact h2 l hl

theorem rng_map {β : Type} {l : List β} {f : β → Cls} {nv : Nat} (h : ∀ x ∈ l, RngC (f x) nv) : Rng (l.map f) nv := by
  intro c hc
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
  exact h x hx

theorem rng_flatMap {β : Type} {l : List β} {f : β → List Cls} {nv : Nat} (h : ∀ x ∈ l, Rng (f x) nv) :
    Rng (l.flatMap f) nv := by
  intro c hc
  obtain ⟨x, hx, hcx⟩ := List.mem_flatMap.mp hc
  exact h x hx c hcx

theorem Rng.mono {cs : List Cls} {nv nv' : Nat} (h : Rng cs nv) (hle : nv ≤ nv') : Rng cs nv' :=
  fun c hc l hl => ⟨(h c hc l hl).1, Nat.le_trans (h c hc l hl).2 hle⟩

/-- Two assignments agree on the variables up to `nv`. -/
def Agree (a a' : Nat → Bool) (nv : Nat) : Prop := ∀ v, v ≤ nv → a' v = a v

theorem Agree.refl (a : Nat → Bool) (nv : Nat) : Agree a a nv := fun _ _ => rfl

theorem Agree.trans {a b c : Nat → Bool} {nv nv' : Nat} (h1 : Agree a b nv) (h2 : Agree b c nv') (hle : nv ≤ nv') :
    Agree a c nv := fun v hv => (h2 v (Nat.le_trans hv hle)).trans (h1 v hv)

theorem eval_congr {a a' : Nat → Bool} {c : Cls} {nv : Nat} (h : RngC c nv) (ha : Agree a a' nv) :
    CNF.Clause.eval a' c = CNF.Clause.eval a c := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    rw [CNF.Clause.eval_cons, CNF.Clause.eval_cons, ha l.1 (h l (by simp)).2, ih fun m hm => h m (by simp [hm])]

theorem SatAll.congr {a a' : Nat → Bool} {cs : List Cls} {nv : Nat} (hs : SatAll a cs) (h : Rng cs nv)
    (ha : Agree a a' nv) : SatAll a' cs := fun c hc => by
  rw [eval_congr (h c hc) ha]
  exact hs c hc

/-! ## The variables of the orbits -/

theorem pos_of_orb {n d : Nat} (h1 : 1 ≤ d) (h2 : d ≤ orbs n) : 3 ≤ n := by
  unfold orbs at h2
  omega

theorem two_orbs_lt {n : Nat} (hn : 0 < n) : 2 * orbs n < n := by
  unfold orbs
  omega

/-- The number of variables of the orbits. -/
def baseVars (n : Nat) : Nat := orbs n * n + orbs n

theorem X_range {n d : Nat} (g : Nat) (h1 : 1 ≤ d) (h2 : d ≤ orbs n) : 1 ≤ X n d g ∧ X n d g ≤ orbs n * n := by
  have hn := pos_of_orb h1 h2
  have hm := Nat.mod_lt g (show 0 < n by omega)
  have e1 : (d - 1) * n + n = d * n := by
    rw [← Nat.succ_mul]
    congr 1
    omega
  have e2 : d * n ≤ orbs n * n := Nat.mul_le_mul_right n h2
  unfold X
  omega

theorem X_rng {n d : Nat} (g : Nat) {nv : Nat} (h1 : 1 ≤ d) (h2 : d ≤ orbs n) (hv : baseVars n ≤ nv) :
    1 ≤ X n d g ∧ X n d g ≤ nv := by
  have := X_range g h1 h2
  unfold baseVars at hv
  omega

theorem P_rng {n d nv : Nat} (h1 : 1 ≤ d) (h2 : d ≤ orbs n) (hv : baseVars n ≤ nv) : 1 ≤ P n d ∧ P n d ≤ nv := by
  unfold baseVars at hv
  unfold P
  omega

/-! ## Keys -/

theorem step_range {n v w : Nat} (hv : v < n) (hw : w < n) {s : Nat × Nat} (h : step n v w = some s) :
    1 ≤ s.1 ∧ s.1 ≤ orbs n ∧ s.2 < n := by
  simp only [step] at h
  split at h
  · next hc =>
    obtain rfl := Option.some.inj h
    exact ⟨hc.1, hc.2, hv⟩
  · split at h
    · next hc =>
      obtain rfl := Option.some.inj h
      exact ⟨hc.1, hc.2, hw⟩
    · exact absurd h (by simp)

/-- The ranges of a key. -/
structure Key.InRange (n : Nat) (k : Key) : Prop where
  da_pos : 1 ≤ k.da
  da_le : k.da ≤ orbs n
  db_pos : 1 ≤ k.db
  db_le : k.db ≤ orbs n
  dl_lt : k.dl < n
  o1_le : k.o1 ≤ orbs n
  o2_le : k.o2 ≤ orbs n

theorem others_le {da db x y m : Nat} (hx : x ≤ m) (hy : y ≤ m) : (others da db x y).1 ≤ m ∧ (others da db x y).2 ≤ m := by
  simp only [others]
  constructor
  · split <;> split <;> omega
  · split <;> split <;> omega

theorem mkKey_range {n : Nat} {s t : Nat × Nat} {x y : Nat} (hn : 0 < n) (hs : 1 ≤ s.1 ∧ s.1 ≤ orbs n)
    (ht : 1 ≤ t.1 ∧ t.1 ≤ orbs n) (hx : x ≤ orbs n) (hy : y ≤ orbs n) : (mkKey n s t x y).InRange n where
  da_pos := hs.1
  da_le := hs.2
  db_pos := ht.1
  db_le := ht.2
  dl_lt := Nat.mod_lt _ hn
  o1_le := (others_le hx hy).1
  o2_le := (others_le hx hy).2

theorem pairKey_range {n : Nat} {s t : Nat × Nat} {x y : Nat} (hn : 0 < n) (hs : 1 ≤ s.1 ∧ s.1 ≤ orbs n)
    (ht : 1 ≤ t.1 ∧ t.1 ≤ orbs n) (hx : x ≤ orbs n) (hy : y ≤ orbs n) : ∀ k ∈ pairKey n s t x y, k.InRange n := by
  intro k hk
  simp only [pairKey] at hk
  split at hk
  · rw [List.mem_singleton.mp hk]
    exact mkKey_range hn hs ht hx hy
  · split at hk
    · rw [List.mem_singleton.mp hk]
      exact mkKey_range hn ht hs hx hy
    · exact absurd hk (by simp)

/-- A key of the list comes from a four-cycle through 0. -/
theorem mem_rawKeys {n : Nat} {k : Key} (h : k ∈ rawKeys n) : ∃ v1 v2 v3 s0 s1 s2 s3,
    v1 < n ∧ v2 < n ∧ v3 < n ∧ v1 ≠ 0 ∧ v2 ≠ 0 ∧ v3 ≠ 0 ∧ v2 ≠ v1 ∧ v3 ≠ v1 ∧ v3 ≠ v2 ∧
    step n 0 v1 = some s0 ∧ step n v1 v2 = some s1 ∧ step n v2 v3 = some s2 ∧ step n v3 0 = some s3 ∧
    k ∈ walkKeys n s0 s1 s2 s3 := by
  simp only [rawKeys, List.mem_flatMap, List.mem_range] at h
  obtain ⟨v1, h1, h⟩ := h
  split at h
  · exact absurd h (by simp)
  next c1 =>
  simp only [List.mem_flatMap, List.mem_range] at h
  obtain ⟨v2, h2, h⟩ := h
  split at h
  · exact absurd h (by simp)
  next c2 =>
  simp only [List.mem_flatMap, List.mem_range] at h
  obtain ⟨v3, h3, h⟩ := h
  split at h
  · exact absurd h (by simp)
  next c3 =>
  simp only [closedKeys] at h
  split at h
  · next s0 s1 s2 s3 e0 e1 e2 e3 =>
    refine ⟨v1, v2, v3, s0, s1, s2, s3, h1, h2, h3, ?_, ?_, ?_, ?_, ?_, ?_, e0, e1, e2, e3, h⟩
    · exact fun e => c1 (Or.inl e)
    · exact fun e => c2 (Or.inl e)
    · exact fun e => c3 (Or.inl e)
    · exact fun e => c2 (Or.inr (Or.inl e))
    · exact fun e => c3 (Or.inr (Or.inl e))
    · exact fun e => c3 (Or.inr (Or.inr e))
  · exact absurd h (by simp)

theorem rawKeys_range {n : Nat} {k : Key} (h : k ∈ rawKeys n) : k.InRange n := by
  obtain ⟨v1, v2, v3, s0, s1, s2, s3, h1, h2, h3, _, _, _, _, _, _, e0, e1, e2, e3, hk⟩ := mem_rawKeys h
  have hn : 0 < n := by omega
  have r0 := step_range hn h1 e0
  have r1 := step_range h1 h2 e1
  have r2 := step_range h2 h3 e2
  have r3 := step_range h3 hn e3
  simp only [walkKeys, List.mem_append] at hk
  rcases hk with hk | hk | hk | hk | hk | hk
  · exact pairKey_range hn ⟨r0.1, r0.2.1⟩ ⟨r1.1, r1.2.1⟩ r2.2.1 r3.2.1 k hk
  · exact pairKey_range hn ⟨r0.1, r0.2.1⟩ ⟨r2.1, r2.2.1⟩ r1.2.1 r3.2.1 k hk
  · exact pairKey_range hn ⟨r0.1, r0.2.1⟩ ⟨r3.1, r3.2.1⟩ r1.2.1 r2.2.1 k hk
  · exact pairKey_range hn ⟨r1.1, r1.2.1⟩ ⟨r2.1, r2.2.1⟩ r0.2.1 r3.2.1 k hk
  · exact pairKey_range hn ⟨r1.1, r1.2.1⟩ ⟨r3.1, r3.2.1⟩ r0.2.1 r2.2.1 k hk
  · exact pairKey_range hn ⟨r2.1, r2.2.1⟩ ⟨r3.1, r3.2.1⟩ r0.2.1 r1.2.1 k hk

theorem ins_log (t : Table) (k : Key) : ∀ e ∈ (t.ins k).log, e ∈ t.log ∨ e.2 = k := by
  intro e he
  unfold Table.ins at he
  split at he
  · exact Or.inl he
  · rcases List.mem_cons.mp he with rfl | he
    · exact Or.inr rfl
    · exact Or.inl he

theorem foldl_ins_log (ks : List Key) : ∀ (t : Table), ∀ e ∈ (ks.foldl Table.ins t).log, e ∈ t.log ∨ e.2 ∈ ks := by
  induction ks with
  | nil => exact fun t e he => Or.inl he
  | cons k ks ih =>
    intro t e he
    rcases ih (t.ins k) e he with h | h
    · rcases ins_log t k e h with h | h
      · exact Or.inl h
      · exact Or.inr (by simp [h])
    · exact Or.inr (by simp [h])

/-- The table contains nothing but keys of four-cycles. -/
theorem mem_scan_table {n : Nat} {k : Key} (h : k ∈ (table n).scan) : k ∈ rawKeys n := by
  simp only [Table.scan, List.mem_map, List.mem_mergeSort] at h
  obtain ⟨e, he, rfl⟩ := h
  rcases foldl_ins_log (rawKeys n) ⟨∅, []⟩ e he with h | h
  · exact absurd h (by simp)
  · exact h

end CycEnc
