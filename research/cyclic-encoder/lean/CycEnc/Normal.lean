import CycEnc.Converse

/-!
# A satisfying assignment gives a normalised colouring

The colouring that is read off a satisfying assignment also has the two normalisations that the formula asks for.
-/

set_option autoImplicit false

namespace CycEnc

open Std.Sat

/-! ## The lex-leader clauses -/

theorem lexPart_chains {a : Nat → Bool} {n : Nat} (us : List Nat) : ∀ nv, SatAll a (lexPart n us nv).1 →
    ∀ u ∈ us, ∃ nv', SatAll a (lexChain n (inverse n u) (orbitList n) 0 nv').1 := by
  induction us with
  | nil => exact fun _ _ u hu => absurd hu (by simp)
  | cons v us ih =>
    intro nv h u hu
    simp only [lexPart] at h
    rw [satAll_append] at h
    rcases List.mem_cons.mp hu with rfl | hu
    · exact ⟨nv, h.1⟩
    · exact ih _ h.2 u hu

/-- The chain from the orbit `e0 + 1` on: the first orbit at which the presence vector and its image differ is present. -/
theorem lexChain_sound {a : Nat → Bool} {n w : Nat} (len : Nat) : ∀ e0 prev nv, e0 + len = orbs n →
    SatAll a (lexChain n w (List.range' (e0 + 1) len) prev nv).1 →
    ((∀ e', 1 ≤ e' → e' ≤ e0 → a (P n e') = a (P n (orbitOf n (w * e')))) → prev = 0 ∨ a prev = true) →
    ∀ e, e0 < e → e ≤ orbs n → (∀ e', 1 ≤ e' → e' < e → a (P n e') = a (P n (orbitOf n (w * e')))) →
      a (P n (orbitOf n (w * e))) = true → a (P n e) = true := by
  induction len with
  | zero => intro e0 prev nv hlen _ _ e h1 h2; omega
  | succ len ih =>
    intro e0 prev nv hlen hsat hprev e he1 he2 hag hq
    rw [List.range'_succ] at hsat
    simp only [lexChain] at hsat
    have hle : ∀ e', 1 ≤ e' → e' ≤ e0 → a (P n e') = a (P n (orbitOf n (w * e'))) := fun e' g1 g2 => hag e' g1 (by omega)
    have hpre : CNF.Clause.eval a (if prev = 0 then [] else [neg prev]) = false := by
      rcases hprev hle with h | h
      · rw [if_pos h]; rfl
      · split
        · rfl
        · rw [eval_neg, h]; rfl
    by_cases hfix : orbitOf n (w * (e0 + 1)) = e0 + 1
    · rw [if_pos hfix] at hsat
      rcases Nat.eq_or_lt_of_le (show e0 + 1 ≤ e from he1) with rfl | hlt
      · rw [hfix] at hq
        exact hq
      · exact ih (e0 + 1) prev nv (by omega) hsat (fun h => hprev fun e' g1 g2 => h e' g1 (by omega)) e hlt he2 hag hq
    · rw [if_neg hfix] at hsat
      by_cases hlast : e0 + 1 < orbs n
      · rw [if_pos hlast, satAll_cons, satAll_cons, satAll_cons] at hsat
        obtain ⟨c1, c2, c3, hrest⟩ := hsat
        rcases Nat.eq_or_lt_of_le (show e0 + 1 ≤ e from he1) with rfl | hlt
        · rw [eval_clause_append, hpre, Bool.false_or, eval_pos, eval_neg, hq] at c1
          simpa using c1
        · refine ih (e0 + 1) (nv + 1) (nv + 1) (by omega) hrest (fun h => Or.inr ?_) e hlt he2 hag hq
          have hx := h (e0 + 1) (by omega) (Nat.le_refl _)
          rw [eval_clause_append, hpre, Bool.false_or, eval_neg, eval_neg, eval_pos, ← hx] at c2
          rw [eval_clause_append, hpre, Bool.false_or, eval_pos, eval_pos, eval_pos, ← hx] at c3
          cases hp : a (P n (e0 + 1)) with
          | true => rw [hp] at c2; simpa using c2
          | false => rw [hp] at c3; simpa using c3
      · rw [if_neg hlast, satAll_cons] at hsat
        have : e = e0 + 1 := by omega
        subst this
        have c1 := hsat.1
        rw [eval_clause_append, hpre, Bool.false_or, eval_pos, eval_neg, hq] at c1
        simpa using c1

/-! ## The first present orbit -/

theorem firstClause_sound {a : Nat → Bool} {n d : Nat} (hf : OrbitFacts a n d) (hn : 0 < n)
    (h : CNF.Clause.eval a (firstClause n d) = true) (hp : a (P n d) = true)
    (hfirst : ∀ e, 1 ≤ e → e < d → a (P n e) = false) : offOf a n d = 0 := by
  rw [firstClause, eval_neg, eval_clause_append, eval_pos, hp, Bool.not_true, Bool.false_or, Bool.or_eq_true] at h
  rcases h with h | h
  · exfalso
    simp only [CNF.Clause.eval, List.any_map, List.any_eq_true, List.mem_range] at h
    obtain ⟨e, he, h⟩ := h
    have := hfirst (e + 1) (by omega) (by omega)
    simp [pos, this] at h
  · rw [CNF.Clause.eval_nil, Bool.or_false] at h
    exact hf.uniq _ _ (offOf_lt hn) hn (offOf_spec hf hp) h

/-! ## The normalised colouring -/

/-- **A satisfying assignment gives a normalised colouring in orbit form**; presence and offsets are read off. -/
theorem model_of_sat_sym {a : Nat → Bool} {n k sym : Nat} (hn : 0 < n) (hroom : (rawKeys n).length < cells)
    (h : CNF.eval a (formula n k sym) = true) :
    ∃ M : Model n k sym, M.p = (fun d => a (P n d)) ∧ M.off = offOf a n := by
  obtain ⟨M, hMp, hMo⟩ := model_of_sat_facts hn hroom h
  have hfacts : ∀ d, 1 ≤ d → d ≤ orbs n → OrbitFacts a n d := fun d d1 d2 => orbitFacts_of_sat h d1 d2
  rw [eval_eq_true_iff] at h
  simp only [formula, build] at h
  rw [satAll_append, satAll_append, satAll_append, satAll_append] at h
  obtain ⟨_, _, _, h4, h5⟩ := h
  refine ⟨⟨fun d => a (P n d), offOf a n, fun d => offOf_lt hn, ?_, ?_, ?_, ?_⟩, rfl, rfl⟩
  · have := M.cycles
    rw [hMp, hMo] at this
    exact this
  · have := M.count
    rw [hMp] at this
    exact this
  · intro hs d d1 d2 hp hfirst
    rw [if_pos hs] at h4
    exact firstClause_sound (hfacts d d1 d2) hn (h4 _ (List.mem_map.mpr ⟨d, mem_orbitList.mpr ⟨d1, d2⟩, rfl⟩)) hp hfirst
  · intro hs u hu e e1 e2 hag hq
    rw [if_pos hs] at h5
    obtain ⟨nv', hc⟩ := lexPart_chains (units n) _ h5 u hu
    exact lexChain_sound (orbs n) 0 0 nv' (by omega) hc (fun _ => Or.inl rfl) e e1 e2 hag hq

/-- The values of the variables of the orbits in a satisfying assignment. -/
theorem value_x {a : Nat → Bool} {n k sym : Nat} (h : CNF.eval a (formula n k sym) = true) {d g : Nat} (d1 : 1 ≤ d)
    (d2 : d ≤ orbs n) (hg : g < n) : a (X n d g) = (a (P n d) && decide (offOf a n d = g)) := by
  have hf := orbitFacts_of_sat h d1 d2
  cases hx : a (X n d g) with
  | true =>
    have hp := hf.pres g hg hx
    have he := hf.uniq _ _ (offOf_lt (by omega)) hg (offOf_spec hf hp) hx
    simp [hp, he]
  | false =>
    cases hp : a (P n d) with
    | false => rfl
    | true =>
      have : offOf a n d ≠ g := by
        intro e
        have := offOf_spec hf hp
        rw [e, hx] at this
        exact absurd this (by decide)
      simp [this]

end CycEnc

#print axioms CycEnc.model_of_sat_sym
#print axioms CycEnc.value_x
