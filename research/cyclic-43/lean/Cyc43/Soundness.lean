import Cyc43.KeyMeaning

/-!
# The formula `gen` is satisfied by every normalised colouring

`Model` collects what the formula needs to know about a colouring in orbit form: which orbits are present, their
offsets, that no forbidden difference occurs, that at most ten orbits are absent, that the first present orbit has
offset 0, and that the presence vector is lexicographically maximal under the twenty multipliers.  `gen_sat` says that
the formula `gen` is then satisfiable.
-/

set_option autoImplicit false

namespace Cyc43

open Std.Sat

/-- The number of absent orbits among `1 .. i`. -/
def absent (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | i + 1 => absent p i + (if p (i + 1) = true then 0 else 1)

/-- The presence vector and its image under the `b`-th multiplier agree on the orbits `1 .. e`. -/
def agree (p : Nat → Bool) (b : Nat) : Nat → Bool
  | 0 => true
  | e + 1 => agree p b e && (p (e + 1) == p (orbitOf (multiplier b * (e + 1) % 43)))

/-- A normalised colouring in orbit form. -/
structure Model where
  /-- presence of the orbits `1 .. 21` -/
  p : Nat → Bool
  /-- offsets -/
  off : Nat → Nat
  off_lt : ∀ d, off d < 43
  forbidden : ∀ k, Valid k → p k.da = true → p k.db = true → (k.o1 ≠ 0 → p k.o1 = true) →
    (k.o2 ≠ 0 → p k.o2 = true) → off k.da ≠ (off k.db + k.dl) % 43
  count : absent p 21 ≤ 10
  first : ∀ d, 1 ≤ d → d ≤ 21 → p d = true → (∀ e, 1 ≤ e → e < d → p e = false) → off d = 0
  lex : ∀ b, b < 20 → ∀ e, 1 ≤ e → e ≤ 21 → agree p b (e - 1) = true →
    p (orbitOf (multiplier b * e % 43)) = true → p e = true

variable (M : Model)

/-- Meaning of the auxiliary variable of a triple `t = da + 32 db + 1024 dl`. -/
def Model.sem (t : Nat) : Bool :=
  M.p (t % 32) && (M.p (t / 32 % 32) && decide (M.off (t % 32) = (M.off (t / 32 % 32) + t / 1024) % 43))

/-- The assignment of a normalised colouring. -/
def Model.val (v : Nat) : Bool :=
  if v < 904 then M.p ((v - 1) / 43 + 1) && decide (M.off ((v - 1) / 43 + 1) = (v - 1) % 43)
  else if v < 925 then M.p (v - 903)
  else if v < 1807 then M.p ((v - 925) / 42 + 1) && decide (M.off ((v - 925) / 42 + 1) ≤ (v - 925) % 42)
  else if v < 10837 then M.sem (tripleAt (v - 1807))
  else if v < 11047 then decide ((v - 10837) % 10 + 1 ≤ absent M.p ((v - 10837) / 10 + 1))
  else agree M.p ((v - 11047) / 20) ((v - 11047) % 20 + 1)

/-! ## Values of the variables -/

theorem Model.val_x {d g : Nat} (h1 : 1 ≤ d) (h2 : d ≤ 21) (hg : g < 43) :
    M.val (xVar d g) = (M.p d && decide (M.off d = g)) := by
  have e1 : (xVar d g - 1) / 43 + 1 = d := by simp only [xVar]; omega
  have e2 : (xVar d g - 1) % 43 = g := by simp only [xVar]; omega
  have e3 : xVar d g < 904 := by simp only [xVar]; omega
  rw [Model.val, if_pos e3, e1, e2]

theorem Model.val_p {d : Nat} (h1 : 1 ≤ d) (h2 : d ≤ 21) : M.val (pVar d) = M.p d := by
  have e1 : ¬ pVar d < 904 := by simp only [pVar]; omega
  have e2 : pVar d < 925 := by simp only [pVar]; omega
  have e3 : pVar d - 903 = d := by simp only [pVar]; omega
  rw [Model.val, if_neg e1, if_pos e2, e3]

theorem Model.val_amo {d g : Nat} (h1 : 1 ≤ d) (h2 : d ≤ 21) (hg : g < 42) :
    M.val (amoVar d g) = (M.p d && decide (M.off d ≤ g)) := by
  have e1 : ¬ amoVar d g < 904 := by simp only [amoVar]; omega
  have e2 : ¬ amoVar d g < 925 := by simp only [amoVar]; omega
  have e3 : amoVar d g < 1807 := by simp only [amoVar]; omega
  have e4 : (amoVar d g - 925) / 42 + 1 = d := by simp only [amoVar]; omega
  have e5 : (amoVar d g - 925) % 42 = g := by simp only [amoVar]; omega
  rw [Model.val, if_neg e1, if_neg e2, if_pos e3, e4, e5]

theorem Model.val_y {k : Key} (hk : Valid k) : M.val (yVar k.idx) =
    (M.p k.da && (M.p k.db && decide (M.off k.da = (M.off k.db + k.dl) % 43))) := by
  have h := hk.idx_lt
  have e1 : ¬ yVar k.idx < 904 := by simp only [yVar]; omega
  have e2 : ¬ yVar k.idx < 925 := by simp only [yVar]; omega
  have e3 : ¬ yVar k.idx < 1807 := by simp only [yVar]; omega
  have e4 : yVar k.idx < 10837 := by simp only [yVar]; omega
  have e5 : yVar k.idx - 1807 = k.idx := by simp only [yVar]; omega
  rw [Model.val, if_neg e1, if_neg e2, if_neg e3, if_pos e4, e5, hk.triple, Model.sem]
  have hda := hk.da_lt_db
  have hdb := hk.db_le
  have f1 : (k.da + 32 * k.db + 1024 * k.dl) % 32 = k.da := by omega
  have f2 : (k.da + 32 * k.db + 1024 * k.dl) / 32 % 32 = k.db := by omega
  have f3 : (k.da + 32 * k.db + 1024 * k.dl) / 1024 = k.dl := by omega
  rw [f1, f2, f3]

theorem Model.val_cnt {i j : Nat} (h1 : 1 ≤ i) (h2 : i ≤ 21) (h3 : 1 ≤ j) (h4 : j ≤ 10) :
    M.val (cntVar i j) = decide (j ≤ absent M.p i) := by
  have e1 : ¬ cntVar i j < 904 := by simp only [cntVar]; omega
  have e2 : ¬ cntVar i j < 925 := by simp only [cntVar]; omega
  have e3 : ¬ cntVar i j < 1807 := by simp only [cntVar]; omega
  have e4 : ¬ cntVar i j < 10837 := by simp only [cntVar]; omega
  have e5 : cntVar i j < 11047 := by simp only [cntVar]; omega
  have e6 : (cntVar i j - 10837) % 10 + 1 = j := by simp only [cntVar]; omega
  have e7 : (cntVar i j - 10837) / 10 + 1 = i := by simp only [cntVar]; omega
  rw [Model.val, if_neg e1, if_neg e2, if_neg e3, if_neg e4, if_pos e5, e6, e7]

theorem Model.val_lex {b e : Nat} (h3 : 1 ≤ e) (h4 : e ≤ 20) : M.val (lexVar b e) = agree M.p b e := by
  have e1 : ¬ lexVar b e < 904 := by simp only [lexVar]; omega
  have e2 : ¬ lexVar b e < 925 := by simp only [lexVar]; omega
  have e3 : ¬ lexVar b e < 1807 := by simp only [lexVar]; omega
  have e4 : ¬ lexVar b e < 10837 := by simp only [lexVar]; omega
  have e5 : ¬ lexVar b e < 11047 := by simp only [lexVar]; omega
  have e6 : (lexVar b e - 11047) / 20 = b := by simp only [lexVar]; omega
  have e7 : (lexVar b e - 11047) % 20 + 1 = e := by simp only [lexVar]; omega
  rw [Model.val, if_neg e1, if_neg e2, if_neg e3, if_neg e4, if_neg e5, e6, e7]

/-! ## Evaluation -/

theorem eval_pos (a : Nat → Bool) (v : Nat) (c : CNF.Clause Nat) :
    CNF.Clause.eval a (pos v :: c) = (a v || CNF.Clause.eval a c) := by
  simp [pos, CNF.Clause.eval_cons]

theorem eval_neg (a : Nat → Bool) (v : Nat) (c : CNF.Clause Nat) :
    CNF.Clause.eval a (neg v :: c) = (!a v || CNF.Clause.eval a c) := by
  simp only [neg, CNF.Clause.eval_cons]
  cases a v <;> rfl

theorem eval_clause_append (a : Nat → Bool) (c d : CNF.Clause Nat) :
    CNF.Clause.eval a (c ++ d) = (CNF.Clause.eval a c || CNF.Clause.eval a d) := by
  simp [CNF.Clause.eval, List.any_append]

theorem eval_flatMap {β : Type} (a : Nat → Bool) (l : List β) (f : β → CNF Nat)
    (h : ∀ x ∈ l, CNF.eval a (f x) = true) : CNF.eval a (l.flatMap f) = true := by
  rw [eval_eq_true_iff]
  intro c hc
  obtain ⟨x, hx, hcx⟩ := List.mem_flatMap.mp hc
  exact (eval_eq_true_iff a (f x)).mp (h x hx) c hcx

theorem eval_map {β : Type} (a : Nat → Bool) (l : List β) (f : β → CNF.Clause Nat)
    (h : ∀ x ∈ l, CNF.Clause.eval a (f x) = true) : CNF.eval a (l.map f) = true := by
  rw [eval_eq_true_iff]
  intro c hc
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
  exact h x hx

theorem eval_singleton (a : Nat → Bool) (c : CNF.Clause Nat) (h : CNF.Clause.eval a c = true) :
    CNF.eval a [c] = true := by
  simp [h]

/-! ## The orbits -/

theorem Model.presence_sat {d : Nat} (h1 : 1 ≤ d) (h2 : d ≤ 21) : CNF.Clause.eval M.val (presence d) = true := by
  rw [show presence d = neg (pVar d) :: (List.range 43).map (fun g => pos (xVar d g)) from rfl, eval_neg,
    M.val_p h1 h2]
  cases hp : M.p d with
  | false => rfl
  | true =>
    simp only [Bool.not_true, Bool.false_or, CNF.Clause.eval, List.any_map, List.any_eq_true, List.mem_range]
    refine ⟨M.off d, M.off_lt d, ?_⟩
    simp [pos, M.val_x h1 h2 (M.off_lt d), hp]

theorem Model.amo_sat {d g : Nat} (h1 : 1 ≤ d) (h2 : d ≤ 21) (hg : g < 43) :
    CNF.eval M.val (amoClauses d g) = true := by
  unfold amoClauses
  split
  · simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true, eval_neg, eval_pos, CNF.Clause.eval_nil, Bool.or_false,
      M.val_x h1 h2 (by omega : 0 < 43), M.val_amo h1 h2 (by omega : 0 < 42)]
    cases M.p d <;> simp
  · split
    · next h0 h42 =>
      simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true, eval_neg, eval_pos, CNF.Clause.eval_nil, Bool.or_false,
        M.val_x h1 h2 hg, M.val_amo h1 h2 h42, M.val_amo h1 h2 (by omega : g - 1 < 42)]
      cases M.p d with
      | false => simp
      | true =>
        simp only [Bool.true_and, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
          decide_eq_true_eq]
        omega
    · next h0 h42 =>
      simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true, eval_neg, CNF.Clause.eval_nil, Bool.or_false,
        M.val_x h1 h2 hg, M.val_amo h1 h2 (by omega : g - 1 < 42)]
      cases M.p d with
      | false => simp
      | true =>
        simp only [Bool.true_and, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
        omega

theorem Model.orbit_sat {d : Nat} (h1 : 1 ≤ d) (h2 : d ≤ 21) : CNF.eval M.val (orbitClauses d) = true := by
  rw [orbitClauses, CNF.eval_cons, CNF.eval_append, M.presence_sat h1 h2, Bool.true_and, Bool.and_eq_true]
  constructor
  · apply eval_map
    intro g hg
    rw [eval_neg, eval_pos, M.val_x h1 h2 (List.mem_range.mp hg), M.val_p h1 h2]
    cases M.p d <;> simp
  · apply eval_flatMap
    intro g hg
    exact M.amo_sat h1 h2 (List.mem_range.mp hg)

/-! ## The forbidden differences -/

theorem Model.def_sat {k : Key} (hk : Valid k) : CNF.eval M.val (defClauses k) = true := by
  apply eval_map
  intro g hg
  have hg := List.mem_range.mp hg
  have a1 := hk.da_pos
  have a2 := hk.da_lt_db
  have a3 := hk.db_le
  have a4 := hk.dl_lt
  rw [eval_neg, eval_neg, eval_pos, M.val_x a1 (by omega) hg, M.val_x (by omega) a3 (by omega), M.val_y hk]
  cases M.p k.da <;> cases M.p k.db <;> simp
  omega

theorem Model.forbid_sat {k : Key} (hk : Valid k) : CNF.Clause.eval M.val (forbid k) = true := by
  rw [forbid, eval_neg, eval_clause_append, M.val_y hk]
  have key := M.forbidden k hk
  cases h1 : M.p k.da with
  | false => simp
  | true =>
    cases h2 : M.p k.db with
    | false => simp
    | true =>
      have part1 : k.o1 ≠ 0 → M.p k.o1 = false →
          CNF.Clause.eval M.val (if k.o1 = 0 then [] else [neg (pVar k.o1)]) = true := by
        intro h0 hp
        rw [if_neg h0, eval_neg, M.val_p (by omega) hk.o1_le, hp]
        rfl
      have part2 : k.o2 ≠ 0 → M.p k.o2 = false →
          CNF.Clause.eval M.val (if k.o2 = 0 then [] else [neg (pVar k.o2)]) = true := by
        intro h0 hp
        rw [if_neg h0, eval_neg, M.val_p (by omega) hk.o2_le, hp]
        rfl
      by_cases q1 : k.o1 ≠ 0 ∧ M.p k.o1 = false
      · simp [part1 q1.1 q1.2]
      · by_cases q2 : k.o2 ≠ 0 ∧ M.p k.o2 = false
        · simp [part2 q2.1 q2.2]
        · have r1 : k.o1 ≠ 0 → M.p k.o1 = true := fun h => by
            cases hp : M.p k.o1 with
            | true => rfl
            | false => exact absurd ⟨h, hp⟩ q1
          have r2 : k.o2 ≠ 0 → M.p k.o2 = true := fun h => by
            cases hp : M.p k.o2 with
            | true => rfl
            | false => exact absurd ⟨h, hp⟩ q2
          have := key h1 h2 r1 r2
          simp [this]

theorem Model.key_sat {k : Key} (hk : Valid k) : CNF.eval M.val (keyClauses k) = true := by
  rw [keyClauses, CNF.eval_append, Bool.and_eq_true]
  constructor
  · split
    · exact M.def_sat hk
    · rfl
  · exact eval_singleton _ _ (M.forbid_sat hk)

/-! ## The counter -/

theorem absent_succ (p : Nat → Bool) (i : Nat) :
    absent p (i + 1) = absent p i + (if p (i + 1) = true then 0 else 1) := rfl

theorem absent_le (p : Nat → Bool) {i j : Nat} (h : i ≤ j) : absent p i ≤ absent p j := by
  induction j with
  | zero => rw [Nat.le_zero.mp h]; exact Nat.le_refl _
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le h with h | h
    · rw [h]; exact Nat.le_refl _
    · have := ih (by omega)
      rw [absent_succ]
      omega

theorem Model.count_sat {i : Nat} (h1 : i < 21) : CNF.eval M.val (countClauses (i + 1)) = true := by
  have hs := absent_succ M.p i
  have hlast := absent_le M.p (show i + 1 ≤ 21 by omega)
  have hcount := M.count
  rw [countClauses, CNF.eval_cons, eval_pos, eval_pos, M.val_p (by omega) (by omega),
    M.val_cnt (by omega) (by omega) (by omega) (by omega), CNF.Clause.eval_nil, Bool.or_false, Bool.and_eq_true]
  constructor
  · cases hp : M.p (i + 1) with
    | true => rfl
    | false =>
      simp only [hp, Bool.false_eq_true, if_false] at hs
      simp only [Bool.false_or, decide_eq_true_eq]
      omega
  · split
    · rfl
    · next hi =>
      rw [CNF.eval_append, CNF.eval_append, Bool.and_eq_true, Bool.and_eq_true]
      refine ⟨?_, ?_, ?_⟩
      · apply eval_map
        intro j hj
        have hj := List.mem_range.mp hj
        rw [eval_neg, eval_pos, M.val_cnt (by omega) (by omega) (by omega) (by omega),
          M.val_cnt (by omega) (by omega) (by omega) (by omega), Nat.add_sub_cancel]
        simp only [CNF.Clause.eval_nil, Bool.or_false, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
          decide_eq_true_eq]
        omega
      · apply eval_map
        intro j hj
        have hj := List.mem_range.mp hj
        rw [eval_pos, eval_neg, eval_pos, M.val_p (by omega) (by omega),
          M.val_cnt (by omega) (by omega) (by omega) (by omega),
          M.val_cnt (by omega) (by omega) (by omega) (by omega), Nat.add_sub_cancel]
        cases hp : M.p (i + 1) with
        | true => rfl
        | false =>
          simp only [hp, Bool.false_eq_true, if_false] at hs
          simp only [Bool.false_or, CNF.Clause.eval_nil, Bool.or_false, Bool.or_eq_true, Bool.not_eq_true',
            decide_eq_false_iff_not, decide_eq_true_eq]
          omega
      · apply eval_singleton
        rw [eval_pos, eval_neg, M.val_p (by omega) (by omega),
          M.val_cnt (by omega) (by omega) (by omega) (by omega), Nat.add_sub_cancel]
        cases hp : M.p (i + 1) with
        | true => rfl
        | false =>
          simp only [hp, Bool.false_eq_true, if_false] at hs
          simp only [Bool.false_or, CNF.Clause.eval_nil, Bool.or_false, Bool.not_eq_true', decide_eq_false_iff_not]
          omega

/-! ## The first present orbit -/

theorem Model.first_sat {d : Nat} (h1 : 1 ≤ d) (h2 : d ≤ 21) : CNF.Clause.eval M.val (firstClause d) = true := by
  rw [firstClause, eval_neg, eval_clause_append, eval_pos, M.val_p h1 h2, M.val_x h1 h2 (by omega)]
  cases hp : M.p d with
  | false => rfl
  | true =>
    by_cases h : ∃ e, 1 ≤ e ∧ e < d ∧ M.p e = true
    · obtain ⟨e, e1, e2, hpe⟩ := h
      have : CNF.Clause.eval M.val ((List.range (d - 1)).map fun e => pos (pVar (e + 1))) = true := by
        simp only [CNF.Clause.eval, List.any_map, List.any_eq_true, List.mem_range]
        refine ⟨e - 1, by omega, ?_⟩
        have : e - 1 + 1 = e := by omega
        simp [pos, this, M.val_p e1 (by omega : e ≤ 21), hpe]
      simp [this]
    · have := M.first d h1 h2 hp fun e e1 e2 => by
        cases hpe : M.p e with
        | false => rfl
        | true => exact absurd ⟨e, e1, e2, hpe⟩ h
      simp [this]

/-! ## The lex-leader clauses -/

theorem orbitOf_range {t : Nat} (h1 : 1 ≤ t) (h2 : t ≤ 42) : 1 ≤ orbitOf t ∧ orbitOf t ≤ 21 := by
  unfold orbitOf
  split <;> omega

theorem multiplier_mul_ne : ∀ b, b < 20 → ∀ e, 1 ≤ e → e ≤ 21 →
    1 ≤ multiplier b * e % 43 ∧ multiplier b * e % 43 ≤ 42 := by
  have h : ∀ b : Fin 20, ∀ e : Fin 21, 1 ≤ multiplier b.1 * (e.1 + 1) % 43 ∧ multiplier b.1 * (e.1 + 1) % 43 ≤ 42 := by
    decide +kernel
  intro b hb e h1 h2
  have := h ⟨b, hb⟩ ⟨e - 1, by omega⟩
  simpa [show e - 1 + 1 = e by omega] using this

theorem agree_succ (p : Nat → Bool) (b e : Nat) :
    agree p b (e + 1) = (agree p b e && (p (e + 1) == p (orbitOf (multiplier b * (e + 1) % 43)))) := rfl

theorem Model.lex_sat {b e : Nat} (hb : b < 20) (h1 : 1 ≤ e) (h2 : e ≤ 21) :
    CNF.eval M.val (lexClauses b e) = true := by
  obtain ⟨m1, m2⟩ := multiplier_mul_ne b hb e h1 h2
  obtain ⟨f1, f2⟩ := orbitOf_range m1 m2
  have hlex := M.lex b hb e h1 h2
  have hpre : CNF.Clause.eval M.val (if e = 1 then [] else [neg (lexVar b (e - 1))]) = !agree M.p b (e - 1) := by
    split
    · next h => subst h; rfl
    · next h =>
      rw [eval_neg, M.val_lex (by omega) (by omega), CNF.Clause.eval_nil, Bool.or_false]
  have hag : agree M.p b e = (agree M.p b (e - 1) && (M.p e == M.p (orbitOf (multiplier b * e % 43)))) := by
    have := agree_succ M.p b (e - 1)
    rwa [show e - 1 + 1 = e by omega] at this
  simp only [lexClauses, CNF.eval_cons, eval_clause_append, eval_pos, eval_neg, CNF.Clause.eval_nil, Bool.or_false,
    hpre, M.val_p h1 h2, M.val_p f1 f2, Bool.and_eq_true]
  constructor
  · cases hA : agree M.p b (e - 1) with
    | false => rfl
    | true =>
      cases hf : M.p (orbitOf (multiplier b * e % 43)) with
      | false => simp
      | true => simp [hlex hA hf]
  · split
    · rfl
    · next h21 =>
      simp only [CNF.eval_cons, CNF.eval_nil, eval_clause_append, eval_pos, eval_neg, CNF.Clause.eval_nil,
        Bool.or_false, hpre, M.val_p h1 h2, M.val_p f1 f2, M.val_lex h1 (by omega : e ≤ 20), Bool.and_true, hag]
      cases agree M.p b (e - 1) <;> cases M.p e <;> cases M.p (orbitOf (multiplier b * e % 43)) <;> rfl

/-! ## The whole formula -/

/-- **Every normalised colouring satisfies the formula.** -/
theorem Model.gen_sat : CNF.eval M.val gen = true := by
  rw [gen, CNF.eval_append, CNF.eval_append, CNF.eval_append, CNF.eval_append, Bool.and_eq_true, Bool.and_eq_true,
    Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply eval_flatMap
    intro i hi
    have hi := List.mem_range.mp hi
    exact M.orbit_sat (by omega) (by omega)
  · apply eval_flatMap
    intro n hn
    exact M.key_sat (keys_valid n hn)
  · apply eval_flatMap
    intro i hi
    exact M.count_sat (List.mem_range.mp hi)
  · apply eval_map
    intro i hi
    have hi := List.mem_range.mp hi
    exact M.first_sat (by omega) (by omega)
  · apply eval_flatMap
    intro b hb
    apply eval_flatMap
    intro i hi
    have hi := List.mem_range.mp hi
    exact M.lex_sat (List.mem_range.mp hb) (by omega) (by omega)

end Cyc43

#print axioms Cyc43.Model.gen_sat
