import PolySupp.Elementary
import PolySupp.Graph
import PolySupp.Energy

/-!
# Final statements

* `polynomial_affine_supports`: the theorem of the note, written out without auxiliary structures;
* `polynomial_affine_supports_unconditional`, `exists_const_unconditional`,
  `edges_small_unconditional`: the unconditional form;
* `ncard_edges_le_of_weil`, `ncard_edges_le_unconditional`: the same bounds for the number of edges
  of the selected graph;
* `master_of_weil`: the master spectral inequality for arbitrary intercepts (Section 2 of the
  companion note on common affine supports).
-/

set_option autoImplicit false

open Finset

namespace PolySupp

/-- **The theorem of the note, written out.**  Let `p` be a prime for which Weil's bound for
Kloosterman sums holds, let `β` be a polynomial of degree `D ≥ 2` over `ZMod p`, let `A` be a set
of nonzero slopes, and for each `a ∈ A` let `dom a ⊆ X` be a set of rows.  Colour `a` selects the
edges from row `x ∈ dom a` to column `a x + β(a)`.  Suppose that no edge is selected with two
colours and that the four colours of every selected rectangle (rows `x ≠ z`, columns `y ≠ w`) are
different.  Then `∑ |dom a| ≤ (1 + (2 D + 1) ^ (1 / 4)) p ^ (19 / 10) + √2 p √(∑ (|X| - |dom a|))`.
-/
theorem polynomial_affine_supports (p : ℕ) [Fact p.Prime] (hWeil : WeilKloosterman p)
    (β : Polynomial (ZMod p)) (hD : 2 ≤ β.natDegree) (A : Finset (ZMod p)ˣ)
    (X : Finset (ZMod p)) (dom : (ZMod p)ˣ → Finset (ZMod p)) (hdom : ∀ a ∈ A, dom a ⊆ X)
    (hsimple : ∀ a ∈ A, ∀ c ∈ A, ∀ x ∈ dom a, x ∈ dom c →
      (a : ZMod p) * x + β.eval (a : ZMod p) = (c : ZMod p) * x + β.eval (c : ZMod p) → a = c)
    (hrainbow : ∀ a₁ ∈ A, ∀ a₂ ∈ A, ∀ a₃ ∈ A, ∀ a₄ ∈ A, ∀ x z y w : ZMod p, x ≠ z → y ≠ w →
      x ∈ dom a₁ → (a₁ : ZMod p) * x + β.eval (a₁ : ZMod p) = y →
      z ∈ dom a₂ → (a₂ : ZMod p) * z + β.eval (a₂ : ZMod p) = y →
      z ∈ dom a₃ → (a₃ : ZMod p) * z + β.eval (a₃ : ZMod p) = w →
      x ∈ dom a₄ → (a₄ : ZMod p) * x + β.eval (a₄ : ZMod p) = w →
      a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₁ ≠ a₄ ∧ a₂ ≠ a₃ ∧ a₂ ≠ a₄ ∧ a₃ ≠ a₄) :
    ((∑ a ∈ A, (dom a).card : ℕ) : ℝ) ≤
      (1 + (2 * (β.natDegree : ℝ) + 1) ^ ((1 : ℝ) / 4)) * (p : ℝ) ^ ((19 : ℝ) / 10) +
        √2 * (p : ℝ) * √(∑ a ∈ A, ((X.card : ℝ) - ((dom a).card : ℝ))) := by
  let P : Palette (ZMod p) := ⟨A, fun a => β.eval (a : ZMod p), dom⟩
  have hB : P.CondB := by
    refine Palette.condB_iff.mpr ⟨?_, ?_⟩
    · rintro a c x y ⟨ha, hx, h⟩ ⟨hc, hx', h'⟩
      exact hsimple a ha c hc x hx hx' (h.trans h'.symm)
    · rintro a₁ a₂ a₃ a₄ x z y w hxz hyw ⟨h1, h1', e1⟩ ⟨h2, h2', e2⟩ ⟨h3, h3', e3⟩ ⟨h4, h4', e4⟩
      exact hrainbow a₁ h1 a₂ h2 a₃ h3 a₄ h4 x z y w hxz hyw h1' e1 h2' e2 h3' e3 h4' e4
  exact edges_le_of_weil p hWeil β hD P (fun _ _ => rfl) X hdom hB

/-- **The unconditional form, written out**: the same hypotheses without Weil's bound give the
exponent `40 / 21`. -/
theorem polynomial_affine_supports_unconditional (p : ℕ) [Fact p.Prime]
    (β : Polynomial (ZMod p)) (hD : 2 ≤ β.natDegree) (A : Finset (ZMod p)ˣ)
    (X : Finset (ZMod p)) (dom : (ZMod p)ˣ → Finset (ZMod p)) (hdom : ∀ a ∈ A, dom a ⊆ X)
    (hsimple : ∀ a ∈ A, ∀ c ∈ A, ∀ x ∈ dom a, x ∈ dom c →
      (a : ZMod p) * x + β.eval (a : ZMod p) = (c : ZMod p) * x + β.eval (c : ZMod p) → a = c)
    (hrainbow : ∀ a₁ ∈ A, ∀ a₂ ∈ A, ∀ a₃ ∈ A, ∀ a₄ ∈ A, ∀ x z y w : ZMod p, x ≠ z → y ≠ w →
      x ∈ dom a₁ → (a₁ : ZMod p) * x + β.eval (a₁ : ZMod p) = y →
      z ∈ dom a₂ → (a₂ : ZMod p) * z + β.eval (a₂ : ZMod p) = y →
      z ∈ dom a₃ → (a₃ : ZMod p) * z + β.eval (a₃ : ZMod p) = w →
      x ∈ dom a₄ → (a₄ : ZMod p) * x + β.eval (a₄ : ZMod p) = w →
      a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₁ ≠ a₄ ∧ a₂ ≠ a₃ ∧ a₂ ≠ a₄ ∧ a₃ ≠ a₄) :
    ((∑ a ∈ A, (dom a).card : ℕ) : ℝ) ≤
      (1 + (2 * (β.natDegree : ℝ) + (6 * (β.natDegree : ℝ)) ^ ((1 : ℝ) / 4)) ^ ((1 : ℝ) / 4)) *
        (p : ℝ) ^ ((40 : ℝ) / 21) +
        √2 * (p : ℝ) * √(∑ a ∈ A, ((X.card : ℝ) - ((dom a).card : ℝ))) := by
  let P : Palette (ZMod p) := ⟨A, fun a => β.eval (a : ZMod p), dom⟩
  have hB : P.CondB := by
    refine Palette.condB_iff.mpr ⟨?_, ?_⟩
    · rintro a c x y ⟨ha, hx, h⟩ ⟨hc, hx', h'⟩
      exact hsimple a ha c hc x hx hx' (h.trans h'.symm)
    · rintro a₁ a₂ a₃ a₄ x z y w hxz hyw ⟨h1, h1', e1⟩ ⟨h2, h2', e2⟩ ⟨h3, h3', e3⟩ ⟨h4, h4', e4⟩
      exact hrainbow a₁ h1 a₂ h2 a₃ h3 a₄ h4 x z y w hxz hyw h1' e1 h2' e2 h3' e3 h4' e4
  exact edges_le_elem_prime p β hD P (fun _ _ => rfl) X hdom hB

/-- The bound of the note for the number of edges of the selected graph. -/
theorem ncard_edges_le_of_weil (p : ℕ) [Fact p.Prime] (hWeil : WeilKloosterman p)
    (β : Polynomial (ZMod p)) (hD : 2 ≤ β.natDegree) (P : Palette (ZMod p))
    (hβ : ∀ a ∈ P.A, P.b a = β.eval (a : ZMod p)) (X : Finset (ZMod p))
    (hX : ∀ a ∈ P.A, P.dom a ⊆ X) (hB : P.CondB) :
    (P.graph.edgeSet.ncard : ℝ) ≤ polyConst β.natDegree * (p : ℝ) ^ ((19 : ℝ) / 10) +
      √2 * (p : ℝ) * √(P.R X) := by
  rw [Palette.ncard_edgeSet hB]
  exact edges_le_of_weil p hWeil β hD P hβ X hX hB

/-- The unconditional bound for the number of edges of the selected graph. -/
theorem ncard_edges_le_unconditional (p : ℕ) [Fact p.Prime]
    (β : Polynomial (ZMod p)) (hD : 2 ≤ β.natDegree) (P : Palette (ZMod p))
    (hβ : ∀ a ∈ P.A, P.b a = β.eval (a : ZMod p)) (X : Finset (ZMod p))
    (hX : ∀ a ∈ P.A, P.dom a ⊆ X) (hB : P.CondB) :
    (P.graph.edgeSet.ncard : ℝ) ≤ elemConst β.natDegree * (p : ℝ) ^ ((40 : ℝ) / 21) +
      √2 * (p : ℝ) * √(P.R X) := by
  rw [Palette.ncard_edgeSet hB]
  exact edges_le_elem_prime p β hD P hβ X hX hB

/-- The quantifier structure of the note, unconditionally and with exponent `40 / 21`: for each
`D ≥ 2` there is a constant `C`, independent of `p`, `β`, `A`, `X` and the supports. -/
theorem exists_const_unconditional (D : ℕ) (hD : 2 ≤ D) : ∃ C : ℝ, ∀ (p : ℕ) [Fact p.Prime],
    ∀ β : Polynomial (ZMod p), β.natDegree = D → ∀ P : Palette (ZMod p),
      (∀ a ∈ P.A, P.b a = β.eval (a : ZMod p)) → ∀ X : Finset (ZMod p),
        (∀ a ∈ P.A, P.dom a ⊆ X) → P.CondB →
          (P.m : ℝ) ≤ C * (p : ℝ) ^ ((40 : ℝ) / 21) + √2 * (p : ℝ) * √(P.R X) := by
  refine ⟨elemConst D, ?_⟩
  intro p _ β hβD P hβ X hX hB
  have h := edges_le_elem_prime p β (by omega) P hβ X hX hB
  rwa [hβD] at h

/-- Few omissions, unconditionally: for each fixed degree `D ≥ 2`, `R = o(p²)` implies
`m = o(p²)`, with explicit thresholds and no analytic hypothesis. -/
theorem edges_small_unconditional (D : ℕ) (hD : 2 ≤ D) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
      ∀ β : Polynomial (ZMod p), β.natDegree = D → ∀ P : Palette (ZMod p),
        (∀ a ∈ P.A, P.b a = β.eval (a : ZMod p)) → ∀ X : Finset (ZMod p),
          (∀ a ∈ P.A, P.dom a ⊆ X) → P.CondB → P.R X ≤ η * (p : ℝ) ^ 2 →
            (P.m : ℝ) ≤ ε * (p : ℝ) ^ 2 := by
  have hC : 0 ≤ elemConst D := by
    have h1 : 0 ≤ (6 * (D : ℝ)) ^ ((1 : ℝ) / 4) := Real.rpow_nonneg (by positivity) _
    have h2 : 0 ≤ (2 * (D : ℝ) + (6 * (D : ℝ)) ^ ((1 : ℝ) / 4)) ^ ((1 : ℝ) / 4) :=
      Real.rpow_nonneg (by positivity) _
    unfold elemConst
    linarith
  refine ⟨ε ^ 2 / 8, by positivity, ⌈(2 * elemConst D / ε) ^ ((21 : ℝ) / 2)⌉₊, ?_⟩
  intro p _ hp β hβD P hβ X hX hB hR
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have h := edges_le_elem_prime p β (by omega) P hβ X hX hB
  rw [hβD] at h
  have hbase : 0 ≤ 2 * elemConst D / ε := by positivity
  -- the main term
  have h1 : elemConst D * (p : ℝ) ^ ((40 : ℝ) / 21) ≤ ε / 2 * (p : ℝ) ^ 2 := by
    have h2 : (2 * elemConst D / ε) ^ ((21 : ℝ) / 2) ≤ (p : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hp)
    have h3 : 2 * elemConst D / ε ≤ (p : ℝ) ^ ((2 : ℝ) / 21) := by
      have h4 := Real.rpow_le_rpow (Real.rpow_nonneg hbase _) h2
        (by norm_num : (0 : ℝ) ≤ (2 : ℝ) / 21)
      have e1 : (21 : ℝ) / 2 * ((2 : ℝ) / 21) = 1 := by norm_num
      rw [← Real.rpow_mul hbase, e1, Real.rpow_one] at h4
      exact h4
    have h5 : elemConst D ≤ ε / 2 * (p : ℝ) ^ ((2 : ℝ) / 21) := by
      rw [div_le_iff₀ hε] at h3
      linarith
    have h6 : (p : ℝ) ^ ((2 : ℝ) / 21) * (p : ℝ) ^ ((40 : ℝ) / 21) = (p : ℝ) ^ 2 := by
      rw [← Real.rpow_add hp0, ← Real.rpow_natCast]
      norm_num
    calc elemConst D * (p : ℝ) ^ ((40 : ℝ) / 21)
        ≤ ε / 2 * (p : ℝ) ^ ((2 : ℝ) / 21) * (p : ℝ) ^ ((40 : ℝ) / 21) :=
          mul_le_mul_of_nonneg_right h5 (Real.rpow_nonneg hp0.le _)
      _ = ε / 2 * (p : ℝ) ^ 2 := by rw [mul_assoc, h6]
  -- the omission term
  have h2 : √2 * (p : ℝ) * √(P.R X) ≤ ε / 2 * (p : ℝ) ^ 2 := by
    have h3 : √(P.R X) ≤ √(ε ^ 2 / 8 * (p : ℝ) ^ 2) := Real.sqrt_le_sqrt hR
    have h4 : √2 * √(ε ^ 2 / 8 * (p : ℝ) ^ 2) = ε / 2 * (p : ℝ) := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have : 2 * (ε ^ 2 / 8 * (p : ℝ) ^ 2) = (ε / 2 * (p : ℝ)) ^ 2 := by ring
      rw [this, Real.sqrt_sq (by positivity)]
    calc √2 * (p : ℝ) * √(P.R X) = (p : ℝ) * (√2 * √(P.R X)) := by ring
      _ ≤ (p : ℝ) * (√2 * √(ε ^ 2 / 8 * (p : ℝ) ^ 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ hp0.le
          exact mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)
      _ = ε / 2 * (p : ℝ) ^ 2 := by rw [h4]; ring
  linarith

/-- **The master spectral inequality for arbitrary intercepts** (Section 2 of the companion note on
common affine supports, with `L + 1` instead of `L + 2`).  `L` bounds the number of palette points
on a nonvertical line, the affine quotient energy and the multiplicative energy enter through
`λ ^ 4`, and Weil's bound is a hypothesis. -/
theorem master_of_weil (p : ℕ) [Fact p.Prime] (hWeil : WeilKloosterman p) (P : Palette (ZMod p))
    (X : Finset (ZMod p)) (hX : ∀ a ∈ P.A, P.dom a ⊆ X) (hB : P.CondB) (L : ℕ)
    (hL : ∀ u v : ZMod p, (P.A.filter fun a : (ZMod p)ˣ => P.b a = u * (a : ZMod p) + v).card ≤ L)
    {lam : ℝ} (hl : 0 ≤ lam)
    (h1 : ((p : ℝ) - 1) * ((quotEnergy P.A P.b).card : ℝ) ≤ lam ^ 4)
    (h2 : (p : ℝ) * (((L : ℝ) + 1) * (P.d : ℝ) ^ 2) +
      2 * √(p : ℝ) * ((energySet P.A).card : ℝ) ≤ lam ^ 4) :
    ((P.d : ℝ) + lam) * (P.m : ℝ) ^ 2 ≤
      (p : ℝ) ^ 2 * ((1 + lam) * (P.m : ℝ) + 2 * (P.d : ℝ) * P.R X) := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hs1 : (1 : ℝ) ≤ √(p : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hp1
  have hK : KloostermanBound (ZMod.stdAddChar (N := p)) (2 * √(p : ℝ)) := hWeil
  have he : ((excSet P.A P.b).card : ℝ) ≤ ((L : ℝ) + 1) * (P.d : ℝ) ^ 2 := by
    exact_mod_cast card_excSet_le P.A P.b L hL
  have h := master_inequality hB hX (ZMod.isPrimitive_stdAddChar p) hK (by linarith) hl
    (by rw [ZMod.card, ← card_quotEnergy]; exact h1)
    (by
      rw [ZMod.card]
      have := mul_le_mul_of_nonneg_left he (by linarith : (0 : ℝ) ≤ (p : ℝ))
      linarith)
  rw [ZMod.card] at h
  exact h

/-- The useful form of the master inequality: `m ≤ p² (1 + λ) / d + √2 p √R`. -/
theorem master_bound_of_weil (p : ℕ) [Fact p.Prime] (hWeil : WeilKloosterman p)
    (P : Palette (ZMod p)) (X : Finset (ZMod p)) (hX : ∀ a ∈ P.A, P.dom a ⊆ X) (hB : P.CondB)
    (hd : 0 < P.d) (L : ℕ)
    (hL : ∀ u v : ZMod p, (P.A.filter fun a : (ZMod p)ˣ => P.b a = u * (a : ZMod p) + v).card ≤ L)
    {lam : ℝ} (hl : 0 ≤ lam)
    (h1 : ((p : ℝ) - 1) * ((quotEnergy P.A P.b).card : ℝ) ≤ lam ^ 4)
    (h2 : (p : ℝ) * (((L : ℝ) + 1) * (P.d : ℝ) ^ 2) +
      2 * √(p : ℝ) * ((energySet P.A).card : ℝ) ≤ lam ^ 4) :
    (P.m : ℝ) ≤ (p : ℝ) ^ 2 * (1 + lam) / (P.d : ℝ) + √2 * (p : ℝ) * √(P.R X) := by
  have h := master_of_weil p hWeil P X hX hB L hL hl h1 h2
  have hm2 : 0 ≤ lam * (P.m : ℝ) ^ 2 := mul_nonneg hl (by positivity)
  refine quadratic_bound (Nat.cast_nonneg p) (by exact_mod_cast hd) (Palette.R_nonneg hX) hl ?_
  nlinarith [h, hm2]

end PolySupp
