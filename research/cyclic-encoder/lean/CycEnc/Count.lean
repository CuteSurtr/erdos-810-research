import CycEnc.Model

/-!
# The counter, the first present orbit and the lex-leader clauses
-/

set_option autoImplicit false

namespace CycEnc

open Std.Sat

variable {n k sym : Nat} {M : Model n k sym}

theorem mem_orbitList {d : Nat} : d ∈ orbitList n ↔ 1 ≤ d ∧ d ≤ orbs n := by
  unfold orbitList
  rw [List.mem_range'_1]
  omega

/-! ## At least `k` orbits -/

theorem absent_succ (p : Nat → Bool) (i : Nat) :
    absent p (i + 1) = absent p i + (if p (i + 1) = true then 0 else 1) := rfl

theorem absent_mono (p : Nat → Bool) {i j : Nat} (h : i ≤ j) : absent p i ≤ absent p j := by
  induction j with
  | zero => rw [Nat.le_zero.mp h]; exact Nat.le_refl _
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le h with h | h
    · rw [h]; exact Nat.le_refl _
    · have := ih (by omega)
      rw [absent_succ]
      omega

theorem cardRow_rng {m i nv : Nat} (hv : baseVars n ≤ nv) (hm : 0 < m) (hm' : m ≤ orbs n) (h1 : 1 ≤ i) (h2 : i ≤ orbs n) :
    Rng (cardRow n m i nv) (nv + m) := by
  have hP := P_rng h1 h2 (show baseVars n ≤ nv + m by omega)
  have hmv : m ≤ nv := by unfold baseVars at hv; omega
  rw [cardRow, rng_cons, rngC_pos, rngC_pos]
  refine ⟨⟨hP, by omega, rngC_nil _⟩, ?_⟩
  split
  · exact rng_nil _
  · rw [rng_append, rng_append]
    refine ⟨rng_map fun j hj => ?_, rng_map fun j hj => ?_, ?_⟩
    · have hj := List.mem_range.mp hj
      rw [rngC_neg, rngC_pos]
      exact ⟨by omega, by omega, rngC_nil _⟩
    · have hj := List.mem_range.mp hj
      rw [rngC_pos, rngC_neg, rngC_pos]
      exact ⟨hP, by omega, by omega, rngC_nil _⟩
    · rw [rng_cons, rngC_pos, rngC_neg]
      exact ⟨⟨hP, by omega, rngC_nil _⟩, rng_nil _⟩

theorem cardRows_rng {m : Nat} (hm : 0 < m) (hm' : m ≤ orbs n) (is : List Nat) : ∀ nv, (∀ i ∈ is, 1 ≤ i ∧ i ≤ orbs n) →
    baseVars n ≤ nv → nv ≤ (cardRows n m is nv).2 ∧ Rng (cardRows n m is nv).1 (cardRows n m is nv).2 := by
  induction is with
  | nil => exact fun nv _ _ => ⟨Nat.le_refl _, rng_nil _⟩
  | cons i is ih =>
    intro nv hi hv
    obtain ⟨i1, i2⟩ := ih (nv + m) (fun e he => hi e (by simp [he])) (by omega)
    have hi0 := hi i (by simp)
    simp only [cardRows]
    exact ⟨by omega, rng_append.mpr ⟨(cardRow_rng hv hm hm' hi0.1 hi0.2).mono i1, i2⟩⟩

/-- The rows of the counter from `i0 + 1` on. -/
theorem cardRows_ext {m : Nat} (hm : 0 < m) (hm' : m ≤ orbs n) (hc : absent M.p (orbs n) ≤ m) (len : Nat) :
    ∀ i0 nv a, i0 + len = orbs n → baseVars n ≤ nv → Base M a →
      (0 < i0 → ∀ j, 1 ≤ j → j ≤ m → a (nv - m + j) = decide (j ≤ absent M.p i0)) →
      ∃ a', Agree a a' nv ∧ SatAll a' (cardRows n m (List.range' (i0 + 1) len) nv).1 := by
  induction len with
  | zero => exact fun i0 nv a _ _ _ _ => ⟨a, Agree.refl a nv, satAll_nil a⟩
  | succ len ih =>
    intro i0 nv a hlen hv ha hprev
    have hmv : m ≤ nv := by unfold baseVars at hv; omega
    let b : Nat → Bool := fun v => if nv < v then decide (v - nv ≤ absent M.p (i0 + 1)) else a v
    have hab : Agree a b nv := fun v hle => by
      show (if nv < v then _ else a v) = a v
      rw [if_neg (by omega)]
    have hS : ∀ j, 1 ≤ j → b (nv + j) = decide (j ≤ absent M.p (i0 + 1)) := fun j hj => by
      show (if nv < nv + j then _ else _) = _
      rw [if_pos (by omega), show nv + j - nv = j by omega]
    have hb := ha.congr hv hab
    have h1 : 1 ≤ i0 + 1 := by omega
    have h2 : i0 + 1 ≤ orbs n := by omega
    have hs := absent_succ M.p i0
    have hlast := absent_mono M.p h2
    -- the row itself
    have hrow : SatAll b (cardRow n m (i0 + 1) nv) := by
      rw [cardRow, satAll_cons, eval_pos, eval_pos, hb.p _ h1 h2, hS 1 (by omega)]
      constructor
      · cases hp : M.p (i0 + 1) with
        | true => rfl
        | false =>
          simp only [hp, Bool.false_eq_true, if_false] at hs
          simp only [Bool.false_or, CNF.Clause.eval_nil, Bool.or_false, decide_eq_true_eq]
          omega
      · split
        · exact satAll_nil _
        · next hi =>
          have hP : ∀ j, 1 ≤ j → j ≤ m → b (nv - m + j) = decide (j ≤ absent M.p i0) := fun j j1 j2 => by
            rw [hab _ (by omega)]
            exact hprev (by omega) j j1 j2
          rw [satAll_append, satAll_append]
          refine ⟨satAll_map fun j hj => ?_, satAll_map fun j hj => ?_, ?_⟩
          · have hj := List.mem_range.mp hj
            rw [eval_neg, eval_pos, hP _ (by omega) (by omega), hS _ (by omega)]
            simp only [CNF.Clause.eval_nil, Bool.or_false, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
              decide_eq_true_eq]
            omega
          · have hj := List.mem_range.mp hj
            rw [eval_pos, eval_neg, eval_pos, hb.p _ h1 h2, hP _ (by omega) (by omega), hS _ (by omega)]
            cases hp : M.p (i0 + 1) with
            | true => rfl
            | false =>
              simp only [hp, Bool.false_eq_true, if_false] at hs
              simp only [Bool.false_or, CNF.Clause.eval_nil, Bool.or_false, Bool.or_eq_true, Bool.not_eq_true',
                decide_eq_false_iff_not, decide_eq_true_eq]
              omega
          · rw [satAll_cons, eval_pos, eval_neg, hb.p _ h1 h2, hP _ (by omega) (by omega)]
            refine ⟨?_, satAll_nil _⟩
            cases hp : M.p (i0 + 1) with
            | true => rfl
            | false =>
              simp only [hp, Bool.false_eq_true, if_false] at hs
              simp only [Bool.false_or, CNF.Clause.eval_nil, Bool.or_false, Bool.not_eq_true', decide_eq_false_iff_not]
              omega
    obtain ⟨c, hbc, hcsat⟩ := ih (i0 + 1) (nv + m) b (by omega) (by omega) hb (fun _ j j1 j2 => by
      rw [show nv + m - m + j = nv + j by omega]
      exact hS j j1)
    refine ⟨c, hab.trans hbc (by omega), ?_⟩
    rw [List.range'_succ]
    simp only [cardRows]
    exact satAll_append.mpr ⟨hrow.congr (cardRow_rng hv hm hm' h1 h2) hbc, hcsat⟩

theorem cardPart_rng {nv : Nat} (hv : baseVars n ≤ nv) (hnv : orbs n < k → 1 ≤ nv) :
    nv ≤ (cardPart n k nv).2 ∧ Rng (cardPart n k nv).1 (cardPart n k nv).2 := by
  unfold cardPart
  split
  · next h =>
    have := hnv h
    refine ⟨Nat.le_refl _, ?_⟩
    simp only [rng_cons, rngC_pos, rngC_neg, rngC_nil, rng_nil, and_true]
    omega
  · split
    · refine ⟨Nat.le_refl _, rng_map fun d hd => ?_⟩
      have := mem_orbitList.mp hd
      exact rngC_pos.mpr ⟨P_rng this.1 this.2 hv, rngC_nil _⟩
    · exact cardRows_rng (by omega) (by omega) _ nv (fun i hi => mem_orbitList.mp hi) hv

theorem cardPart_ext {nv : Nat} (hv : baseVars n ≤ nv) : Ext M nv (cardPart n k nv).1 := by
  intro a ha
  have hc := M.count
  unfold cardPart
  split
  · omega
  · split
    · refine ⟨a, Agree.refl a nv, satAll_map fun d hd => ?_⟩
      obtain ⟨d1, d2⟩ := mem_orbitList.mp hd
      rw [eval_pos, ha.p d d1 d2]
      obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      have hs := absent_succ M.p d
      have hlast := absent_mono M.p d2
      cases hp : M.p (d + 1) with
      | true => rfl
      | false =>
        simp only [hp, Bool.false_eq_true, if_false] at hs
        omega
    · exact cardRows_ext (by omega) (by omega) (by omega) (orbs n) 0 nv a (by omega) hv ha (fun h => absurd h (by omega))

/-! ## The smallest present orbit -/

theorem firstClause_rng {d nv : Nat} (hv : baseVars n ≤ nv) (h1 : 1 ≤ d) (h2 : d ≤ orbs n) : RngC (firstClause n d) nv := by
  rw [firstClause, rngC_neg, rngC_append, rngC_pos]
  refine ⟨P_rng h1 h2 hv, rngC_map_pos fun e he => ?_, X_rng 0 h1 h2 hv, rngC_nil _⟩
  have := List.mem_range.mp he
  exact P_rng (by omega) (by omega) hv

theorem firstClause_sat {a : Nat → Bool} {d : Nat} (hb : Base M a) (hsym : sym % 2 = 1) (h1 : 1 ≤ d) (h2 : d ≤ orbs n) :
    CNF.Clause.eval a (firstClause n d) = true := by
  rw [firstClause, eval_neg, eval_clause_append, eval_pos, hb.p d h1 h2, hb.x d 0 h1 h2]
  cases hp : M.p d with
  | false => rfl
  | true =>
    by_cases h : ∃ e, 1 ≤ e ∧ e < d ∧ M.p e = true
    · obtain ⟨e, e1, e2, hpe⟩ := h
      rw [eval_map_pos a _ _ (e - 1) (List.mem_range.mpr (by omega))]
      · simp
      · rw [show e - 1 + 1 = e by omega, hb.p e e1 (by omega), hpe]
    · have := M.first hsym d h1 h2 hp fun e e1 e2 => by
        cases hpe : M.p e with
        | false => rfl
        | true => exact absurd ⟨e, e1, e2, hpe⟩ h
      simp [this]

/-! ## The lex-leader clauses -/

/-- The presence vector and its image under the multiplier `w` agree on the orbits `1 .. e`. -/
def agree (n : Nat) (p : Nat → Bool) (w : Nat) : Nat → Bool
  | 0 => true
  | e + 1 => agree n p w e && (p (e + 1) == p (orbitOf n (w * (e + 1))))

theorem agree_spec (p : Nat → Bool) (w : Nat) : ∀ i, agree n p w i = true →
    ∀ e, 1 ≤ e → e ≤ i → p e = p (orbitOf n (w * e)) := by
  intro i
  induction i with
  | zero => intro _ e h1 h2; omega
  | succ i ih =>
    intro h e h1 h2
    rw [agree, Bool.and_eq_true, beq_iff_eq] at h
    rcases Nat.eq_or_lt_of_le h2 with rfl | h2
    · exact h.2
    · exact ih h.1 e h1 (by omega)

/-- A multiplier that has an inverse permutes the orbits. -/
theorem orbitOf_range {u w e : Nat} (hu : u * w % n = 1) (h1 : 1 ≤ e) (h2 : e ≤ orbs n) :
    1 ≤ orbitOf n (w * e) ∧ orbitOf n (w * e) ≤ orbs n := by
  have hn : 3 ≤ n := pos_of_orb h1 h2
  have h2n := two_orbs_lt (show 0 < n by omega)
  have hlt : w * e % n < n := Nat.mod_lt _ (by omega)
  -- multiplication by u gives e back
  have key : ∀ c, u * (c * (w * e % n)) % n = c * e % n := by
    intro c
    have e1 : u * (c * (w * e % n)) % n = u * (c * (w * e)) % n := by
      rw [Nat.mul_mod, Nat.mul_mod c, Nat.mod_mod, ← Nat.mul_mod c, ← Nat.mul_mod]
    have e2 : u * (c * (w * e)) = u * w * (c * e) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm c w e]
    rw [e1, e2, Nat.mul_mod, hu, Nat.one_mul, Nat.mod_mod]
  have k1 := key 1
  have k2 := key 2
  rw [Nat.one_mul, Nat.one_mul, Nat.mod_eq_of_lt (show e < n by omega)] at k1
  rw [Nat.mod_eq_of_lt (show 2 * e < n by omega)] at k2
  have z1 : w * e % n ≠ 0 := by
    intro h
    rw [h, Nat.mul_zero, Nat.zero_mod] at k1
    omega
  have z2 : 2 * (w * e % n) ≠ n := by
    intro h
    rw [h, Nat.mul_mod_left] at k2
    omega
  unfold orbitOf
  unfold orbs at h2 h2n ⊢
  split <;> omega

theorem lexChain_rng {u w : Nat} (hu : u * w % n = 1) (es : List Nat) : ∀ prev nv, (∀ e ∈ es, 1 ≤ e ∧ e ≤ orbs n) →
    baseVars n ≤ nv → prev ≤ nv →
    nv ≤ (lexChain n w es prev nv).2 ∧ Rng (lexChain n w es prev nv).1 (lexChain n w es prev nv).2 := by
  induction es with
  | nil => exact fun prev nv _ _ _ => ⟨Nat.le_refl _, rng_nil _⟩
  | cons e es ih =>
    intro prev nv he hv hp
    obtain ⟨h1, h2⟩ := he e (by simp)
    have hes : ∀ e' ∈ es, 1 ≤ e' ∧ e' ≤ orbs n := fun e' h => he e' (by simp [h])
    obtain ⟨f1, f2⟩ := orbitOf_range hu h1 h2
    have hpre : ∀ nv', nv ≤ nv' → RngC (if prev = 0 then [] else [neg prev]) nv' := by
      intro nv' hle
      split
      · exact rngC_nil _
      · exact rngC_neg.mpr ⟨by omega, rngC_nil _⟩
    simp only [lexChain]
    split
    · exact ih prev nv hes hv hp
    · split
      · obtain ⟨i1, i2⟩ := ih (nv + 1) (nv + 1) hes (by omega) (Nat.le_refl _)
        refine ⟨by omega, ?_⟩
        have hv' : baseVars n ≤ (lexChain n w es (nv + 1) (nv + 1)).2 := by omega
        have hle : nv ≤ (lexChain n w es (nv + 1) (nv + 1)).2 := by omega
        have hn : 1 ≤ nv + 1 ∧ nv + 1 ≤ (lexChain n w es (nv + 1) (nv + 1)).2 := by omega
        simp only [rng_cons, rngC_append, rngC_pos, rngC_neg]
        exact ⟨⟨hpre _ hle, P_rng h1 h2 hv', P_rng f1 f2 hv', rngC_nil _⟩,
          ⟨hpre _ hle, P_rng h1 h2 hv', P_rng f1 f2 hv', hn, rngC_nil _⟩,
          ⟨hpre _ hle, P_rng h1 h2 hv', P_rng f1 f2 hv', hn, rngC_nil _⟩, i2⟩
      · obtain ⟨i1, i2⟩ := ih prev nv hes hv hp
        refine ⟨i1, ?_⟩
        have hv' : baseVars n ≤ (lexChain n w es prev nv).2 := by omega
        simp only [rng_cons, rngC_append, rngC_pos, rngC_neg]
        exact ⟨⟨hpre _ i1, P_rng h1 h2 hv', P_rng f1 f2 hv', rngC_nil _⟩, i2⟩

/-- The chain from the orbit `e0 + 1` on. -/
theorem lexChain_ext {u : Nat} (hsym : sym / 2 % 2 = 1) (hu : u ∈ units n) (hinv : u * inverse n u % n = 1) (len : Nat) :
    ∀ e0 prev nv a, e0 + len = orbs n → baseVars n ≤ nv → prev ≤ nv → Base M a →
      (prev = 0 → agree n M.p (inverse n u) e0 = true) → (prev ≠ 0 → a prev = agree n M.p (inverse n u) e0) →
      ∃ a', Agree a a' nv ∧ SatAll a' (lexChain n (inverse n u) (List.range' (e0 + 1) len) prev nv).1 := by
  induction len with
  | zero => exact fun e0 prev nv a _ _ _ _ _ _ => ⟨a, Agree.refl a nv, satAll_nil a⟩
  | succ len ih =>
    intro e0 prev nv a hlen hv hp ha h0 h1
    have g1 : 1 ≤ e0 + 1 := by omega
    have g2 : e0 + 1 ≤ orbs n := by omega
    obtain ⟨f1, f2⟩ := orbitOf_range hinv g1 g2
    have hag : agree n M.p (inverse n u) (e0 + 1)
        = (agree n M.p (inverse n u) e0 && (M.p (e0 + 1) == M.p (orbitOf n (inverse n u * (e0 + 1))))) := rfl
    -- the value of the prefix
    have hpre : ∀ b, Agree a b nv →
        CNF.Clause.eval b (if prev = 0 then [] else [neg prev]) = !agree n M.p (inverse n u) e0 := by
      intro b hab
      split
      · next h => rw [h0 h]; rfl
      · next h => rw [eval_neg, hab prev hp, h1 h, CNF.Clause.eval_nil, Bool.or_false]
    -- the comparison
    have hcmp : ∀ b, Base M b → Agree a b nv → CNF.Clause.eval b ((if prev = 0 then [] else [neg prev]) ++
        [pos (P n (e0 + 1)), neg (P n (orbitOf n (inverse n u * (e0 + 1))))]) = true := by
      intro b hb hab
      rw [eval_clause_append, hpre b hab, eval_pos, eval_neg, hb.p _ g1 g2, hb.p _ f1 f2]
      cases hA : agree n M.p (inverse n u) e0 with
      | false => rfl
      | true =>
        cases hf : M.p (orbitOf n (inverse n u * (e0 + 1))) with
        | false => simp
        | true =>
          have := M.lex hsym u hu (e0 + 1) g1 g2
            (fun e' c1 c2 => agree_spec M.p (inverse n u) e0 hA e' c1 (by omega)) hf
          simp [this]
    rw [List.range'_succ]
    simp only [lexChain]
    split
    · next hfix =>
      exact ih (e0 + 1) prev nv a (by omega) hv hp ha
        (fun h => by rw [hag, hfix, h0 h]; simp) (fun h => by rw [hag, hfix, h1 h]; simp)
    · split
      · let b : Nat → Bool := fun v => if v = nv + 1 then agree n M.p (inverse n u) (e0 + 1) else a v
        have hab : Agree a b nv := fun v hle => by
          show (if v = nv + 1 then _ else a v) = a v
          rw [if_neg (by omega)]
        have hn : b (nv + 1) = agree n M.p (inverse n u) (e0 + 1) := by
          show (if nv + 1 = nv + 1 then _ else _) = _
          rw [if_pos rfl]
        have hb := ha.congr hv hab
        obtain ⟨c, hbc, hc⟩ := ih (e0 + 1) (nv + 1) (nv + 1) b (by omega) (by omega) (Nat.le_refl _) hb
          (fun h => absurd h (by omega)) (fun _ => hn)
        have hac : Agree a c nv := hab.trans hbc (by omega)
        have hcb : Base M c := ha.congr hv hac
        have hcn : c (nv + 1) = agree n M.p (inverse n u) (e0 + 1) := by rw [hbc _ (Nat.le_refl _), hn]
        refine ⟨c, hac, ?_⟩
        rw [satAll_cons, satAll_cons, satAll_cons]
        refine ⟨hcmp c hcb hac, ?_, ?_, hc⟩
        · rw [eval_clause_append, hpre c hac, eval_neg, eval_neg, eval_pos, hcb.p _ g1 g2, hcb.p _ f1 f2, hcn, hag]
          cases agree n M.p (inverse n u) e0 <;> cases M.p (e0 + 1) <;>
            cases M.p (orbitOf n (inverse n u * (e0 + 1))) <;> rfl
        · rw [eval_clause_append, hpre c hac, eval_pos, eval_pos, eval_pos, hcb.p _ g1 g2, hcb.p _ f1 f2, hcn, hag]
          cases agree n M.p (inverse n u) e0 <;> cases M.p (e0 + 1) <;>
            cases M.p (orbitOf n (inverse n u * (e0 + 1))) <;> rfl
      · next hlt =>
        obtain rfl : len = 0 := by omega
        refine ⟨a, Agree.refl a nv, ?_⟩
        rw [satAll_cons]
        exact ⟨hcmp a ha (Agree.refl a nv), satAll_nil _⟩

theorem lexPart_rng (us : List Nat) : ∀ nv, (∀ u ∈ us, u * inverse n u % n = 1) → baseVars n ≤ nv →
    nv ≤ (lexPart n us nv).2 ∧ Rng (lexPart n us nv).1 (lexPart n us nv).2 := by
  induction us with
  | nil => exact fun nv _ _ => ⟨Nat.le_refl _, rng_nil _⟩
  | cons u us ih =>
    intro nv hu hv
    obtain ⟨c1, c2⟩ := lexChain_rng (hu u (by simp)) (orbitList n) 0 nv (fun e he => mem_orbitList.mp he) hv (by omega)
    obtain ⟨i1, i2⟩ := ih (lexChain n (inverse n u) (orbitList n) 0 nv).2 (fun v h => hu v (by simp [h])) (by omega)
    simp only [lexPart]
    exact ⟨by omega, rng_append.mpr ⟨c2.mono i1, i2⟩⟩

theorem lexPart_ext (hsym : sym / 2 % 2 = 1) (us : List Nat) : ∀ nv, (∀ u ∈ us, u ∈ units n) →
    (∀ u ∈ us, u * inverse n u % n = 1) → baseVars n ≤ nv → Ext M nv (lexPart n us nv).1 := by
  induction us with
  | nil => exact fun nv _ _ _ => Ext.nil nv
  | cons u us ih =>
    intro nv hmem hu hv
    obtain ⟨c1, c2⟩ := lexChain_rng (hu u (by simp)) (orbitList n) 0 nv (fun e he => mem_orbitList.mp he) hv (by omega)
    simp only [lexPart]
    refine Ext.append hv ?_ c2 c1 (ih _ (fun v h => hmem v (by simp [h])) (fun v h => hu v (by simp [h])) (by omega))
    intro a ha
    exact lexChain_ext hsym (hmem u (by simp)) (hu u (by simp)) (orbs n) 0 0 nv a (by omega) hv (by omega) ha
      (fun _ => rfl) (fun h => absurd rfl h)

/-! ## The whole formula -/

theorem mem_kept {n : Nat} {q : Key} (h : q ∈ (table n).scan.filter fun q => !subsumed (table n) q) : q ∈ rawKeys n :=
  mem_scan_table (List.mem_filter.mp h).1

/-- All variable numbers of the formula are between 1 and the number in the header, provided the encoder finds the
inverses of the units. -/
theorem build_rng (n k sym : Nat) (hn : 3 ≤ n) (hinv : ∀ u ∈ units n, u * inverse n u % n = 1) :
    Rng (build n k sym).clauses (build n k sym).vars := by
  have hb : baseVars n ≤ orbs n * n + orbs n := Nat.le_refl _
  obtain ⟨a1, a2⟩ := orbitPart_rng (n := n) (orbitList n) (orbs n * n + orbs n) (fun d hd => mem_orbitList.mp hd) hb
  obtain ⟨b1, b2⟩ := keyPart_rng (n := n) (nv := (orbitPart n (orbitList n) (orbs n * n + orbs n)).2)
    (ks := (table n).scan.filter fun q => !subsumed (table n) q) (by omega) fun q hq => mem_kept hq
  have hnv : 1 ≤ orbs n * n := Nat.mul_pos (by unfold orbs; omega) (by omega)
  obtain ⟨c1, c2⟩ := cardPart_rng (n := n) (k := k) (nv := (keyPart n ((table n).scan.filter fun q => !subsumed (table n) q)
    (orbitPart n (orbitList n) (orbs n * n + orbs n)).2).nv) (by omega) (fun _ => by omega)
  have hus : ∀ u ∈ (if sym / 2 % 2 = 1 then units n else []), u * inverse n u % n = 1 := by
    intro u hu
    split at hu
    · exact hinv u hu
    · exact absurd hu (by simp)
  obtain ⟨d1, d2⟩ := lexPart_rng (n := n) (if sym / 2 % 2 = 1 then units n else []) _ hus
    (Nat.le_trans (Nat.le_trans hb a1) (Nat.le_trans b1 c1))
  simp only [build]
  refine rng_append.mpr ⟨a2.mono (by omega), rng_append.mpr ⟨b2.mono (by omega), rng_append.mpr ⟨c2.mono d1,
    rng_append.mpr ⟨?_, d2⟩⟩⟩⟩
  split
  · refine rng_map fun d hd => ?_
    have := mem_orbitList.mp hd
    exact firstClause_rng (by omega) this.1 this.2
  · exact rng_nil _

/-- Every normalised colouring satisfies the formula, by an assignment that says what the colouring says about the
orbits. -/
theorem Model.sat_base (M : Model n k sym) (hinv : ∀ u ∈ units n, u * inverse n u % n = 1) :
    ∃ a, Base M a ∧ CNF.eval a (formula n k sym) = true := by
  have hb : baseVars n ≤ orbs n * n + orbs n := Nat.le_refl _
  obtain ⟨a1, a2⟩ := orbitPart_rng (n := n) (orbitList n) (orbs n * n + orbs n) (fun d hd => mem_orbitList.mp hd) hb
  obtain ⟨b1, b2⟩ := keyPart_rng (n := n) (nv := (orbitPart n (orbitList n) (orbs n * n + orbs n)).2)
    (ks := (table n).scan.filter fun q => !subsumed (table n) q) (by omega) fun q hq => mem_kept hq
  have hbc : baseVars n ≤ (keyPart n ((table n).scan.filter fun q => !subsumed (table n) q)
    (orbitPart n (orbitList n) (orbs n * n + orbs n)).2).nv := by omega
  have key : Ext M (orbs n * n + orbs n) (formula n k sym) := by
    simp only [formula, build]
    refine Ext.append hb (orbitPart_ext _ _ (fun d hd => mem_orbitList.mp hd) hb) a2 a1 ?_
    refine Ext.append (by omega) (keyPart_ext (by omega) fun q hq => mem_kept hq) b2 b1 ?_
    intro a ha
    -- the counter; the clauses of the first orbit take no new variables
    by_cases hk : orbs n < k
    · have := M.count
      omega
    obtain ⟨c1, c2⟩ := cardPart_rng (n := n) (k := k) hbc fun h => absurd h hk
    obtain ⟨b, hab, hbs⟩ := (cardPart_ext (M := M) hbc) a ha
    have hbB := ha.congr hbc hab
    have hext : Ext M (cardPart n k (keyPart n ((table n).scan.filter fun q => !subsumed (table n) q)
        (orbitPart n (orbitList n) (orbs n * n + orbs n)).2).nv).2 (lexPart n (if sym / 2 % 2 = 1 then units n else [])
        (cardPart n k (keyPart n ((table n).scan.filter fun q => !subsumed (table n) q)
        (orbitPart n (orbitList n) (orbs n * n + orbs n)).2).nv).2).1 := by
      split
      · next h => exact lexPart_ext h (units n) _ (fun u hu => hu) hinv (by omega)
      · exact Ext.nil _
    obtain ⟨c, hbc', hcs⟩ := hext b hbB
    have hcB := hbB.congr (by omega) hbc'
    refine ⟨c, hab.trans hbc' c1, ?_⟩
    rw [satAll_append, satAll_append]
    refine ⟨hbs.congr c2 hbc', ?_, hcs⟩
    split
    · next h =>
      refine satAll_map fun d hd => ?_
      have := mem_orbitList.mp hd
      exact firstClause_sat hcB h this.1 this.2
    · exact satAll_nil _
  obtain ⟨a, hag, ha⟩ := key M.val M.base_val
  exact ⟨a, M.base_val.congr hb hag, (eval_eq_true_iff a _).mpr ha⟩

/-- **Every normalised colouring satisfies the formula.** -/
theorem Model.sat (M : Model n k sym) (hinv : ∀ u ∈ units n, u * inverse n u % n = 1) :
    ∃ a, CNF.eval a (formula n k sym) = true := by
  obtain ⟨a, _, ha⟩ := M.sat_base hinv
  exact ⟨a, ha⟩

end CycEnc

#print axioms CycEnc.build_rng
#print axioms CycEnc.Model.sat
