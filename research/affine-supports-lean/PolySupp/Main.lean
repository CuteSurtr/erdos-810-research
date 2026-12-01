import PolySupp.Core
import PolySupp.Counting
import PolySupp.Kloosterman
import PolySupp.Numeric
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# The edge bound for polynomial intercepts

* `master_inequality`: inequality (11) of the note for arbitrary intercepts;
* `edges_le_of_kloosterman`: the edge bound over any finite field from a bound for Kloosterman
  sums;
* `edges_le_of_weil`: the prime-field theorem with exponent `19 / 10`, with Weil's bound for
  Kloosterman sums as an explicit hypothesis `WeilKloosterman p`;
* `exists_const_of_weil`, `edges_le_common_of_weil`, `edges_le_dense_of_weil`,
  `edges_small_of_weil`: the quantifier form and the corollaries of the note.

The unconditional form (exponent `40 / 21`) is in `Elementary.lean`.
-/

set_option autoImplicit false

open Finset

namespace PolySupp

section General

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The number of missing incidences `R = ∑ (|X| - |D_a|)`. -/
noncomputable def Palette.R {F : Type*} [Field F] (P : Palette F) (X : Finset F) : ℝ :=
  ∑ a ∈ P.A, ((X.card : ℝ) - ((P.dom a).card : ℝ))

omit [Fintype F] in
theorem Palette.R_eq {P : Palette F} {X : Finset F} (hX : ∀ a ∈ P.A, P.dom a ⊆ X) :
    P.R X = ((∑ a ∈ P.A, (X \ P.dom a).card : ℕ) : ℝ) := by
  unfold Palette.R
  rw [Nat.cast_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [card_sdiff_of_subset (hX a ha), Nat.cast_sub (card_le_card (hX a ha))]

omit [Fintype F] in
theorem Palette.R_nonneg {P : Palette F} {X : Finset F} (hX : ∀ a ∈ P.A, P.dom a ⊆ X) :
    0 ≤ P.R X := by
  rw [Palette.R_eq hX]
  exact Nat.cast_nonneg _

omit [DecidableEq F] in
theorem Palette.m_le (P : Palette F) : (P.m : ℝ) ≤ (P.d : ℝ) * (Fintype.card F : ℝ) := by
  have h : P.m ≤ P.d * Fintype.card F := by
    unfold Palette.m Palette.d
    calc ∑ a ∈ P.A, (P.dom a).card ≤ ∑ _a ∈ P.A, Fintype.card F :=
          sum_le_sum fun a _ => card_le_univ _
      _ = P.A.card * Fintype.card F := by rw [sum_const, smul_eq_mul]
  exact_mod_cast h

open scoped ComplexConjugate in
/-- **The master inequality** (equation (11) of the note), for arbitrary intercepts, from bounds
for the fourth moments of the Fourier blocks. -/
theorem master_inequality_of_moments {P : Palette F} (hB : P.CondB) {X : Finset F}
    (hX : ∀ a ∈ P.A, P.dom a ⊆ X) {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive)
    {lam : ℝ} (hl : 0 ≤ lam)
    (hN : ∑ j, ∑ k, ‖∑ i, axisN ψ P.A P.b i j * conj (axisN ψ P.A P.b i k)‖ ^ 2 ≤ lam ^ 4)
    (hM : ∀ t, ∑ j, ∑ k,
      ‖∑ i, blockM ψ P.A P.b t i j * conj (blockM ψ P.A P.b t i k)‖ ^ 2 ≤ lam ^ 4) :
    ((P.d : ℝ) + lam) * (P.m : ℝ) ^ 2 ≤
      (Fintype.card F : ℝ) ^ 2 * ((1 + lam) * (P.m : ℝ) + 2 * (P.d : ℝ) * P.R X) := by
  have hs := spectral_inequality hψ P.E P.A P.b hl hN hM
  have hT : ((P.T : ℕ) : ℝ) ≤ (P.m : ℝ) + 2 * ((P.d : ℝ) * P.R X) := by
    have h := Palette.T_le hB hX
    rw [Palette.R_eq hX]
    exact_mod_cast h
  have hTdef : (∑ a ∈ P.A, (P.E.filter fun u =>
      (((a⁻¹ : Fˣ) : F) * (u.2 - P.b a), (a : F) * u.1 + P.b a) ∈ P.E).card) = P.T := rfl
  have hd : (P.A.card : ℝ) = (P.d : ℝ) := rfl
  rw [hTdef, Palette.card_E hB, hd] at hs
  have hq : (0 : ℝ) ≤ (Fintype.card F : ℝ) ^ 2 := by positivity
  have h3 := mul_le_mul_of_nonneg_left hT hq
  nlinarith

/-- The master inequality from a bound `W` for the Kloosterman sums. -/
theorem master_inequality {P : Palette F} (hB : P.CondB) {X : Finset F}
    (hX : ∀ a ∈ P.A, P.dom a ⊆ X) {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) {W : ℝ}
    (hK : KloostermanBound ψ W) (hW : 1 ≤ W) {lam : ℝ} (hl : 0 ≤ lam)
    (h1 : ((Fintype.card F : ℝ) - 1) * ((affSet P.A P.b).card : ℝ) ≤ lam ^ 4)
    (h2 : (Fintype.card F : ℝ) * ((excSet P.A P.b).card : ℝ) +
      W * ((energySet P.A).card : ℝ) ≤ lam ^ 4) :
    ((P.d : ℝ) + lam) * (P.m : ℝ) ^ 2 ≤
      (Fintype.card F : ℝ) ^ 2 * ((1 + lam) * (P.m : ℝ) + 2 * (P.d : ℝ) * P.R X) :=
  master_inequality_of_moments hB hX hψ hl ((axis_moment_le' hψ P.A P.b).trans h1)
    (fun t => (block_moment_le hψ hK hW P.A P.b t).trans h2)

/-- The choice of `λ` for polynomial intercepts of degree `D ≥ 2`:
`λ ^ 4 ≥ (2 D - 1) q d² + W d³` suffices. -/
theorem master_inequality_poly {P : Palette F} (hB : P.CondB) {X : Finset F}
    (hX : ∀ a ∈ P.A, P.dom a ⊆ X) {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) {W : ℝ}
    (hK : KloostermanBound ψ W) (hW : 1 ≤ W) (β : Polynomial F) (hD : 2 ≤ β.natDegree)
    (hβ : ∀ a ∈ P.A, P.b a = β.eval (a : F)) {lam : ℝ} (hl : 0 ≤ lam)
    (h : (2 * (β.natDegree : ℝ) - 1) * (Fintype.card F : ℝ) * (P.d : ℝ) ^ 2 +
      W * (P.d : ℝ) ^ 3 ≤ lam ^ 4) :
    ((P.d : ℝ) + lam) * (P.m : ℝ) ^ 2 ≤
      (Fintype.card F : ℝ) ^ 2 * ((1 + lam) * (P.m : ℝ) + 2 * (P.d : ℝ) * P.R X) := by
  have hq : (0 : ℝ) ≤ (Fintype.card F : ℝ) := Nat.cast_nonneg _
  have ha : ((affSet P.A P.b).card : ℝ) ≤ (2 * (β.natDegree : ℝ) - 1) * (P.d : ℝ) ^ 2 := by
    have h1 := card_affSet_le P.A P.b β hD hβ
    have h2 : ((affSet P.A P.b).card : ℝ) ≤ (((2 * β.natDegree - 1) * P.A.card ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast h1
    have h3 : (((2 * β.natDegree - 1) * P.A.card ^ 2 : ℕ) : ℝ) =
        (2 * (β.natDegree : ℝ) - 1) * (P.d : ℝ) ^ 2 := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_pow]
      push_cast
      rfl
    rw [← h3]
    exact h2
  have he : ((excSet P.A P.b).card : ℝ) ≤ (2 * (β.natDegree : ℝ) - 1) * (P.d : ℝ) ^ 2 := by
    refine le_trans ?_ ha
    exact_mod_cast card_le_card (excSet_subset_affSet P.A P.b)
  have hen : ((energySet P.A).card : ℝ) ≤ (P.d : ℝ) ^ 3 := by
    exact_mod_cast card_energySet_le P.A
  have hWd : 0 ≤ W * (P.d : ℝ) ^ 3 := mul_nonneg (by linarith) (by positivity)
  refine master_inequality hB hX hψ hK hW hl ?_ ?_
  · have h1 := mul_le_mul_of_nonneg_left ha hq
    have h2 : (0 : ℝ) ≤ ((affSet P.A P.b).card : ℝ) := Nat.cast_nonneg _
    nlinarith
  · have h1 := mul_le_mul_of_nonneg_left he hq
    have h2 := mul_le_mul_of_nonneg_left hen (by linarith : (0 : ℝ) ≤ W)
    nlinarith

/-- **The edge bound over a finite field**, from a bound `W ≤ ω q ^ w` for the Kloosterman sums of
one primitive additive character. -/
theorem edges_le_of_kloosterman {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) {W ω w : ℝ}
    (hK : KloostermanBound ψ W) (hW1 : 1 ≤ W) (hω : 0 ≤ ω)
    (hW : W ≤ ω * (Fintype.card F : ℝ) ^ w) (hw1 : 1 / 6 ≤ w)
    (β : Polynomial F) (hD : 2 ≤ β.natDegree) {P : Palette F}
    (hβ : ∀ a ∈ P.A, P.b a = β.eval (a : F)) {X : Finset F} (hX : ∀ a ∈ P.A, P.dom a ⊆ X)
    (hB : P.CondB) :
    (P.m : ℝ) ≤ (1 + (2 * (β.natDegree : ℝ) - 1 + ω) ^ ((1 : ℝ) / 4)) *
      (Fintype.card F : ℝ) ^ ((9 + w) / 5) + √2 * (Fintype.card F : ℝ) * √(P.R X) := by
  set q : ℝ := (Fintype.card F : ℝ) with hq
  have hq1 : 1 ≤ q := by
    have h0 : 1 ≤ Fintype.card F := Fintype.card_pos
    rw [hq]
    exact_mod_cast h0
  have hD' : (2 : ℝ) ≤ (β.natDegree : ℝ) := by exact_mod_cast hD
  set Y : ℝ := (2 * (β.natDegree : ℝ) - 1) * q * (P.d : ℝ) ^ 2 + ω * q ^ w * (P.d : ℝ) ^ 3 with hY
  have hqw : 0 ≤ q ^ w := Real.rpow_nonneg (by linarith) _
  have hY0 : 0 ≤ Y := by
    have h1 : 0 ≤ (2 * (β.natDegree : ℝ) - 1) * q * (P.d : ℝ) ^ 2 :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    have h2 : 0 ≤ ω * q ^ w * (P.d : ℝ) ^ 3 := mul_nonneg (mul_nonneg hω hqw) (by positivity)
    linarith
  have hlam0 : 0 ≤ Y ^ ((1 : ℝ) / 4) := Real.rpow_nonneg hY0 _
  have hlam : (Y ^ ((1 : ℝ) / 4)) ^ 4 = Y := rpow_quarter_pow hY0
  have h11 := master_inequality_poly hB hX hψ hK hW1 β hD hβ hlam0 (by
    rw [hlam, hY, ← hq]
    have := mul_le_mul_of_nonneg_right hW (by positivity : (0 : ℝ) ≤ (P.d : ℝ) ^ 3)
    linarith)
  rw [← hq] at h11
  refine final_numeric hq1 (Palette.R_nonneg hX) (by linarith) hω hw1 (Palette.m_le P)
    hlam0 (hlam.trans hY) ?_
  have hm2 : 0 ≤ Y ^ ((1 : ℝ) / 4) * (P.m : ℝ) ^ 2 := mul_nonneg hlam0 (by positivity)
  nlinarith [h11, hm2]

end General

/-! ### Prime fields -/

/-- **Weil's bound for Kloosterman sums over the prime field** (the only analytic input of the
theorem with exponent `19 / 10`; it is an explicit hypothesis, not proved here): for nonzero
`α, γ` modulo `p`, `|∑_{r ≠ 0} exp (2 π i (α r + γ / r) / p)| ≤ 2 √p`. -/
def WeilKloosterman (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ α γ : ZMod p, α ≠ 0 → γ ≠ 0 →
    ‖∑ r : (ZMod p)ˣ,
      ZMod.stdAddChar (α * (r : ZMod p) + γ * ((r⁻¹ : (ZMod p)ˣ) : ZMod p))‖ ≤ 2 * √(p : ℝ)

/-- The explicit constant `C_D = 1 + (2 D + 1) ^ (1 / 4)`. -/
noncomputable def polyConst (D : ℕ) : ℝ := 1 + (2 * (D : ℝ) + 1) ^ ((1 : ℝ) / 4)

theorem polyConst_nonneg (D : ℕ) : 0 ≤ polyConst D := by
  have : 0 ≤ (2 * (D : ℝ) + 1) ^ ((1 : ℝ) / 4) := Real.rpow_nonneg (by positivity) _
  unfold polyConst
  linarith

/-- **The theorem of the note, with an explicit constant, from Weil's bound.**  If the intercepts
are the values of a polynomial `β` of degree `D ≥ 2`, the supports satisfy `D_a ⊆ X`, and the
selected coloured graph satisfies condition B, then
`m ≤ C_D p ^ (19 / 10) + √2 p √R` with `C_D = 1 + (2 D + 1) ^ (1 / 4)`. -/
theorem edges_le_of_weil (p : ℕ) [Fact p.Prime] (hWeil : WeilKloosterman p)
    (β : Polynomial (ZMod p)) (hD : 2 ≤ β.natDegree) (P : Palette (ZMod p))
    (hβ : ∀ a ∈ P.A, P.b a = β.eval (a : ZMod p)) (X : Finset (ZMod p))
    (hX : ∀ a ∈ P.A, P.dom a ⊆ X) (hB : P.CondB) :
    (P.m : ℝ) ≤ polyConst β.natDegree * (p : ℝ) ^ ((19 : ℝ) / 10) +
      √2 * (p : ℝ) * √(P.R X) := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hs1 : (1 : ℝ) ≤ √(p : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hp1
  have hK : KloostermanBound (ZMod.stdAddChar (N := p)) (2 * √(p : ℝ)) := hWeil
  have h := edges_le_of_kloosterman (ZMod.isPrimitive_stdAddChar p) (W := 2 * √(p : ℝ)) (ω := 2)
    (w := 1 / 2) hK (by linarith) (by norm_num)
    (le_of_eq (by rw [ZMod.card, ← Real.sqrt_eq_rpow])) (by norm_num) β hD hβ hX hB
  rw [ZMod.card] at h
  have e1 : (9 + (1 : ℝ) / 2) / 5 = 19 / 10 := by norm_num
  have e2 : 2 * (β.natDegree : ℝ) - 1 + 2 = 2 * (β.natDegree : ℝ) + 1 := by ring
  rw [e1, e2] at h
  exact h

/-- The quantifier structure of the note: for each `D ≥ 2` there is a constant `C`, independent of
`p`, `β`, `A`, `X` and the supports. -/
theorem exists_const_of_weil (D : ℕ) (hD : 2 ≤ D) : ∃ C : ℝ, ∀ (p : ℕ) [Fact p.Prime],
    WeilKloosterman p → ∀ β : Polynomial (ZMod p), β.natDegree = D → ∀ P : Palette (ZMod p),
      (∀ a ∈ P.A, P.b a = β.eval (a : ZMod p)) → ∀ X : Finset (ZMod p),
        (∀ a ∈ P.A, P.dom a ⊆ X) → P.CondB →
          (P.m : ℝ) ≤ C * (p : ℝ) ^ ((19 : ℝ) / 10) + √2 * (p : ℝ) * √(P.R X) := by
  refine ⟨polyConst D, ?_⟩
  intro p _ hWeil β hβD P hβ X hX hB
  have h := edges_le_of_weil p hWeil β (by omega) P hβ X hX hB
  rwa [hβD] at h

/-- Common support: `O_D(p ^ (19 / 10))` edges. -/
theorem edges_le_common_of_weil (p : ℕ) [Fact p.Prime] (hWeil : WeilKloosterman p)
    (β : Polynomial (ZMod p)) (hD : 2 ≤ β.natDegree) (P : Palette (ZMod p))
    (hβ : ∀ a ∈ P.A, P.b a = β.eval (a : ZMod p)) (X : Finset (ZMod p))
    (hX : ∀ a ∈ P.A, P.dom a = X) (hB : P.CondB) :
    (P.m : ℝ) ≤ polyConst β.natDegree * (p : ℝ) ^ ((19 : ℝ) / 10) := by
  have h := edges_le_of_weil p hWeil β hD P hβ X (fun a ha => (hX a ha).le) hB
  have hR : P.R X = 0 := by
    unfold Palette.R
    exact sum_eq_zero fun a ha => by rw [hX a ha, sub_self]
  rw [hR, Real.sqrt_zero, mul_zero, add_zero] at h
  exact h

/-- Common support and a palette of size `d ≥ δ p`: `O_{D, δ}(p ^ (15 / 8))` edges. -/
theorem edges_le_dense_of_weil (p : ℕ) [Fact p.Prime] (hWeil : WeilKloosterman p)
    (β : Polynomial (ZMod p)) (hD : 2 ≤ β.natDegree) (P : Palette (ZMod p))
    (hβ : ∀ a ∈ P.A, P.b a = β.eval (a : ZMod p)) (X : Finset (ZMod p))
    (hX : ∀ a ∈ P.A, P.dom a = X) (hB : P.CondB) {δ : ℝ} (hδ : 0 < δ)
    (hd : δ * (p : ℝ) ≤ (P.d : ℝ)) :
    (P.m : ℝ) ≤ (1 / δ + ((2 * (β.natDegree : ℝ) - 1) / δ ^ 2 + 2 / δ) ^ ((1 : ℝ) / 4)) *
      (p : ℝ) ^ ((15 : ℝ) / 8) := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hs1 : (1 : ℝ) ≤ √(p : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hp1
  have hD' : (2 : ℝ) ≤ (β.natDegree : ℝ) := by exact_mod_cast hD
  have hK : KloostermanBound (ZMod.stdAddChar (N := p)) (2 * √(p : ℝ)) := hWeil
  have hR : P.R X = 0 := by
    unfold Palette.R
    exact sum_eq_zero fun a ha => by rw [hX a ha, sub_self]
  set Y : ℝ := (2 * (β.natDegree : ℝ) - 1) * (p : ℝ) * (P.d : ℝ) ^ 2 +
    2 * (p : ℝ) ^ ((1 : ℝ) / 2) * (P.d : ℝ) ^ 3 with hY
  have hY0 : 0 ≤ Y := by
    have h1 : 0 ≤ (2 * (β.natDegree : ℝ) - 1) * (p : ℝ) * (P.d : ℝ) ^ 2 :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    have h2 : 0 ≤ 2 * (p : ℝ) ^ ((1 : ℝ) / 2) * (P.d : ℝ) ^ 3 := by positivity
    linarith
  have hlam0 : 0 ≤ Y ^ ((1 : ℝ) / 4) := Real.rpow_nonneg hY0 _
  have hlam : (Y ^ ((1 : ℝ) / 4)) ^ 4 = Y := rpow_quarter_pow hY0
  have h11 := master_inequality_poly hB (fun a ha => (hX a ha).le)
    (ZMod.isPrimitive_stdAddChar p) hK (by linarith) β hD hβ hlam0 (le_of_eq (by
      rw [hlam, hY, ZMod.card, ← Real.sqrt_eq_rpow]))
  rw [ZMod.card, hR] at h11
  refine dense_numeric hp1 hδ hd (by linarith) hlam0 (hlam.trans hY) ?_
  have hm2 : 0 ≤ Y ^ ((1 : ℝ) / 4) * (P.m : ℝ) ^ 2 := mul_nonneg hlam0 (by positivity)
  nlinarith [h11, hm2]

/-- Few omissions: `R = o(p²)` implies `m = o(p²)` for each fixed degree, with explicit
thresholds. -/
theorem edges_small_of_weil (D : ℕ) (hD : 2 ≤ D) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p → WeilKloosterman p →
      ∀ β : Polynomial (ZMod p), β.natDegree = D → ∀ P : Palette (ZMod p),
        (∀ a ∈ P.A, P.b a = β.eval (a : ZMod p)) → ∀ X : Finset (ZMod p),
          (∀ a ∈ P.A, P.dom a ⊆ X) → P.CondB → P.R X ≤ η * (p : ℝ) ^ 2 →
            (P.m : ℝ) ≤ ε * (p : ℝ) ^ 2 := by
  refine ⟨ε ^ 2 / 8, by positivity, ⌈(2 * polyConst D / ε) ^ (10 : ℝ)⌉₊, ?_⟩
  intro p _ hp hWeil β hβD P hβ X hX hB hR
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have h := edges_le_of_weil p hWeil β (by omega) P hβ X hX hB
  rw [hβD] at h
  have hC := polyConst_nonneg D
  have hbase : 0 ≤ 2 * polyConst D / ε := by positivity
  -- the main term
  have h1 : polyConst D * (p : ℝ) ^ ((19 : ℝ) / 10) ≤ ε / 2 * (p : ℝ) ^ 2 := by
    have h2 : (2 * polyConst D / ε) ^ (10 : ℝ) ≤ (p : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hp)
    have h3 : 2 * polyConst D / ε ≤ (p : ℝ) ^ ((1 : ℝ) / 10) := by
      have h4 := Real.rpow_le_rpow (Real.rpow_nonneg hbase _) h2
        (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 10)
      have e10 : (10 : ℝ) * ((1 : ℝ) / 10) = 1 := by norm_num
      rw [← Real.rpow_mul hbase, e10, Real.rpow_one] at h4
      exact h4
    have h5 : polyConst D ≤ ε / 2 * (p : ℝ) ^ ((1 : ℝ) / 10) := by
      rw [div_le_iff₀ hε] at h3
      linarith
    have h6 : (p : ℝ) ^ ((1 : ℝ) / 10) * (p : ℝ) ^ ((19 : ℝ) / 10) = (p : ℝ) ^ 2 := by
      rw [← Real.rpow_add hp0, ← Real.rpow_natCast]
      norm_num
    calc polyConst D * (p : ℝ) ^ ((19 : ℝ) / 10)
        ≤ ε / 2 * (p : ℝ) ^ ((1 : ℝ) / 10) * (p : ℝ) ^ ((19 : ℝ) / 10) :=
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

/-! ### An elementary pointwise bound for Kloosterman sums -/

section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The elementary bound `W = (3 q ^ 3) ^ (1 / 4)`. -/
theorem kloostermanBound_elementary {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) :
    KloostermanBound ψ ((3 * (Fintype.card F : ℝ) ^ 3) ^ ((1 : ℝ) / 4)) := by
  intro α γ hα _
  have h := kl_pow_four_le hψ γ hα
  have h0 : (0 : ℝ) ≤ 3 * (Fintype.card F : ℝ) ^ 3 := by positivity
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.rpow_nonneg h0 _) (by norm_num :
    (4 : ℕ) ≠ 0)).mp ?_
  rw [rpow_quarter_pow h0]
  exact h

end

end PolySupp
