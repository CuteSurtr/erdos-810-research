import PolySupp.Main
import PolySupp.NumericElem
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.GroupWithZero.Units.Equiv

/-!
# The edge bound without Weil's theorem

For polynomial intercepts of degree `D ≥ 2` the products `κ₁ κ₂` of the two phase coefficients are
well distributed: every nonzero value is taken by at most `2 D d²` multiplicative quadruples.
Together with the elementary fourth moment of the Kloosterman sums this bounds the fourth moment of
the product blocks without any pointwise bound for Kloosterman sums.  The result is the exponent
`40 / 21` instead of `19 / 10` (and `15 / 8` for dense palettes with complete support), with no
hypothesis.
-/

set_option autoImplicit false

open Finset
open scoped ComplexConjugate

namespace PolySupp

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-! ### The polynomial equation for the third slope -/

/-- `z κ₁` as a polynomial in the third slope `z`. -/
noncomputable def uPoly (β : Polynomial F) (a y : F) : Polynomial F :=
  Polynomial.C ((β.eval y - β.eval a) / a) * Polynomial.X + β -
    β.comp (Polynomial.C (y / a) * Polynomial.X)

/-- `κ₂` as a polynomial in the third slope `z`. -/
noncomputable def vPoly (β : Polynomial F) (a y : F) : Polynomial F :=
  Polynomial.C (β.eval a - a / y * β.eval y) - β +
    Polynomial.C (a / y) * β.comp (Polynomial.C (y / a) * Polynomial.X)

/-- The polynomial which vanishes at `z` when `κ₁ κ₂ = κ`. -/
noncomputable def hPoly (β : Polynomial F) (a y κ : F) : Polynomial F :=
  uPoly β a y * vPoly β a y - Polynomial.C κ * Polynomial.X

omit [Fintype F] [DecidableEq F] in
theorem uPoly_coeff (β : Polynomial F) (a y : F) {n : ℕ} (hn : 2 ≤ n) :
    (uPoly β a y).coeff n = β.coeff n - β.coeff n * (y / a) ^ n := by
  unfold uPoly
  rw [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_of_ne_one (by omega), Polynomial.comp_C_mul_X_coeff, mul_zero, zero_add]

omit [Fintype F] [DecidableEq F] in
theorem vPoly_coeff (β : Polynomial F) (a y : F) {n : ℕ} (hn : 2 ≤ n) :
    (vPoly β a y).coeff n = a / y * (β.coeff n * (y / a) ^ n) - β.coeff n := by
  unfold vPoly
  rw [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Polynomial.coeff_C_ne_zero (by omega), Polynomial.comp_C_mul_X_coeff]
  ring

omit [Fintype F] [DecidableEq F] in
theorem uPoly_natDegree_le (β : Polynomial F) (a y : F) (hD : 2 ≤ β.natDegree) :
    (uPoly β a y).natDegree ≤ β.natDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [uPoly_coeff β a y (by omega), Polynomial.coeff_eq_zero_of_natDegree_lt hN]
  ring

omit [Fintype F] [DecidableEq F] in
theorem vPoly_natDegree_le (β : Polynomial F) (a y : F) (hD : 2 ≤ β.natDegree) :
    (vPoly β a y).natDegree ≤ β.natDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [vPoly_coeff β a y (by omega), Polynomial.coeff_eq_zero_of_natDegree_lt hN]
  ring

omit [Fintype F] [DecidableEq F] in
theorem hPoly_natDegree_le (β : Polynomial F) (a y κ : F) (hD : 2 ≤ β.natDegree) :
    (hPoly β a y κ).natDegree ≤ 2 * β.natDegree := by
  unfold hPoly
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · refine Polynomial.natDegree_mul_le.trans ?_
    have h1 := uPoly_natDegree_le β a y hD
    have h2 := vPoly_natDegree_le β a y hD
    omega
  · exact ((Polynomial.natDegree_C_mul_le κ Polynomial.X).trans
      Polynomial.natDegree_X_le).trans (by omega)

omit [Fintype F] [DecidableEq F] in
theorem hPoly_ne_zero (β : Polynomial F) {a y κ : F} (hy : y ≠ 0) (hay : a ≠ y)
    (hκ : κ ≠ 0) (hD : 2 ≤ β.natDegree) : hPoly β a y κ ≠ 0 := by
  intro h0
  have h1 : uPoly β a y * vPoly β a y = Polynomial.C κ * Polynomial.X := sub_eq_zero.mp h0
  have hne : (Polynomial.C κ * Polynomial.X : Polynomial F) ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.mpr hκ) Polynomial.X_ne_zero
  have hU : uPoly β a y ≠ 0 := by
    intro h
    rw [h, zero_mul] at h1
    exact hne h1.symm
  have hV : vPoly β a y ≠ 0 := by
    intro h
    rw [h, mul_zero] at h1
    exact hne h1.symm
  have hdeg : (uPoly β a y).natDegree + (vPoly β a y).natDegree = 1 := by
    rw [← Polynomial.natDegree_mul hU hV, h1, Polynomial.natDegree_C_mul_X κ hκ]
  have hlead : β.coeff β.natDegree ≠ 0 := by
    have : β ≠ 0 := by
      intro hβ
      rw [hβ, Polynomial.natDegree_zero] at hD
      omega
    exact Polynomial.leadingCoeff_ne_zero.mpr this
  have hUD : (uPoly β a y).coeff β.natDegree = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hVD : (vPoly β a y).coeff β.natDegree = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw [uPoly_coeff β a y hD] at hUD
  rw [vPoly_coeff β a y hD] at hVD
  have h2 : β.coeff β.natDegree * (y / a) ^ β.natDegree = β.coeff β.natDegree :=
    (sub_eq_zero.mp hUD).symm
  rw [h2] at hVD
  have h3 : β.coeff β.natDegree * (a / y - 1) = 0 := by
    linear_combination hVD
  have h4 := (mul_eq_zero.mp h3).resolve_left hlead
  have h5 : a / y = 1 := sub_eq_zero.mp h4
  exact hay ((div_eq_one_iff_eq hy).mp h5)

/-- **Distribution of the products of the phase coefficients**: every nonzero value is taken at
most `2 D d²` times. -/
theorem card_prod_fiber_le (A : Finset Fˣ) (b : Fˣ → F) (β : Polynomial F)
    (hD : 2 ≤ β.natDegree) (hb : ∀ a ∈ A, b a = β.eval (a : F)) (κ : F) (hκ : κ ≠ 0) :
    ((energySet A).filter fun w =>
      kap1 b w.1 w.2.1 w.2.2 * kap2 b w.1 w.2.1 w.2.2 = κ).card ≤
      2 * β.natDegree * A.card ^ 2 := by
  set D := β.natDegree with hDdef
  set G := (energySet A).filter fun w =>
    kap1 b w.1 w.2.1 w.2.2 * kap2 b w.1 w.2.1 w.2.2 = κ with hG
  have hmaps : Set.MapsTo (fun w : Fˣ × Fˣ × Fˣ => (w.1, w.2.1))
      ((G : Finset (Fˣ × Fˣ × Fˣ)) : Set (Fˣ × Fˣ × Fˣ))
      ((A ×ˢ A : Finset (Fˣ × Fˣ)) : Set (Fˣ × Fˣ)) := by
    intro w hw
    obtain ⟨-, h1, h2, -, -⟩ := mem_filter.mp (mem_filter.mp (mem_coe.mp hw)).1
    exact mem_coe.mpr (mem_product.mpr ⟨h1, h2⟩)
  rw [card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ z ∈ A ×ˢ A, (G.filter fun w => (w.1, w.2.1) = z).card ≤ 2 * D := by
    rintro ⟨a, y⟩ hz
    show (G.filter fun w => (w.1, w.2.1) = (a, y)).card ≤ 2 * D
    obtain ⟨haA, hyA⟩ := mem_product.mp hz
    simp only at haA hyA
    by_cases hay : a = y
    · by_contra hlt
      push_neg at hlt
      obtain ⟨w, hw⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hlt)
      obtain ⟨hw, e⟩ := mem_filter.mp hw
      obtain ⟨-, hk⟩ := mem_filter.mp hw
      obtain ⟨w1, w2, c⟩ := w
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      subst hay
      have h0 : kap1 b w1 w1 c = 0 := by
        unfold kap1
        have : w1 * c * w1⁻¹ = c := by rw [mul_comm w1 c, mul_inv_cancel_right]
        rw [this]
        ring
      have hk' : kap1 b w1 w1 c * kap2 b w1 w1 c = κ := hk
      rw [h0, zero_mul] at hk'
      exact hκ hk'.symm
    · have hay' : (a : F) ≠ (y : F) := fun h => hay (Units.ext h)
      have hne := hPoly_ne_zero β (κ := κ) y.ne_zero hay' hκ hD
      refine le_trans ?_ (card_roots_units_le (hPoly β (a : F) (y : F) κ) hne A
        (hPoly_natDegree_le β a y κ hD))
      refine card_le_card_of_injOn (fun w => w.2.2) ?_ ?_
      · intro w hw
        obtain ⟨hw, e⟩ := mem_filter.mp (mem_coe.mp hw)
        obtain ⟨hen, hk⟩ := mem_filter.mp hw
        obtain ⟨-, -, -, h3, h4⟩ := mem_filter.mp hen
        obtain ⟨w1, w2, c⟩ := w
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        refine mem_coe.mpr (mem_filter.mpr ⟨h3, ?_⟩)
        show (hPoly β (w1 : F) (w2 : F) κ).eval (c : F) = 0
        simp only [kap1, kap2] at hk h3 h4
        rw [hb _ haA, hb _ hyA, hb _ h3, hb _ h4] at hk
        have h1 := w1.ne_zero
        have h2 := w2.ne_zero
        have h5 := c.ne_zero
        have harg : ((w2 * c * w1⁻¹ : Fˣ) : F) = (w2 : F) / w1 * c := by field_eq
        rw [harg] at hk
        have heval : (hPoly β (w1 : F) (w2 : F) κ).eval (c : F) =
            (c : F) * (((β.eval (w2 : F) - β.eval (w1 : F)) * ((w1⁻¹ : Fˣ) : F) +
              (β.eval (c : F) - β.eval ((w2 : F) / w1 * c)) * ((c⁻¹ : Fˣ) : F)) *
              ((β.eval (w1 : F) - β.eval (c : F)) + ((w1 * w2⁻¹ : Fˣ) : F) *
                (β.eval ((w2 : F) / w1 * c) - β.eval (w2 : F))) - κ) := by
          unfold hPoly uPoly vPoly
          simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X]
          generalize Polynomial.eval ((w2 : F) / (w1 : F) * (c : F)) β = Z
          field_eq
        rw [heval, hk, sub_self, mul_zero]
      · intro w hw w' hw' h
        have e := (mem_filter.mp (mem_coe.mp hw)).2
        have e' := (mem_filter.mp (mem_coe.mp hw')).2
        obtain ⟨w1, w2, w3⟩ := w
        obtain ⟨w1', w2', w3'⟩ := w'
        simp only [Prod.mk.injEq] at e e' h ⊢
        exact ⟨e.1.trans e'.1.symm, e.2.trans e'.2.symm, h⟩
  refine (sum_le_sum hfib).trans (le_of_eq ?_)
  rw [sum_const, card_product, smul_eq_mul]
  ring

/-! ### Fourth moments -/

/-- A power-mean inequality with bounded fibres. -/
theorem sum_pow_four_le {ι κ : Type*} [Fintype κ] [DecidableEq κ] (G : Finset ι) (φ : ι → κ)
    (k : κ → ℝ) (B : ℕ)
    (hB : ∀ x ∈ G, (G.filter fun w => φ w = φ x).card ≤ B) :
    (∑ w ∈ G, k (φ w)) ^ 4 ≤ (G.card : ℝ) ^ 3 * ((B : ℝ) * ∑ x, k x ^ 4) := by
  have hc : (0 : ℝ) ≤ (G.card : ℝ) := Nat.cast_nonneg _
  have h1 : (∑ w ∈ G, k (φ w)) ^ 2 ≤ (G.card : ℝ) * ∑ w ∈ G, k (φ w) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have h2 : (∑ w ∈ G, k (φ w) ^ 2) ^ 2 ≤ (G.card : ℝ) * ∑ w ∈ G, (k (φ w) ^ 2) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have h3 : ∑ w ∈ G, (k (φ w) ^ 2) ^ 2 ≤ (B : ℝ) * ∑ x, k x ^ 4 := by
    have e : ∑ w ∈ G, (k (φ w) ^ 2) ^ 2 =
        ∑ x ∈ G.image φ, (G.filter fun w => φ w = x).card • (k x ^ 2) ^ 2 :=
      sum_comp (fun x => (k x ^ 2) ^ 2) φ
    rw [e, mul_sum]
    calc ∑ x ∈ G.image φ, (G.filter fun w => φ w = x).card • (k x ^ 2) ^ 2
        ≤ ∑ x ∈ G.image φ, (B : ℝ) * k x ^ 4 := by
          refine sum_le_sum fun x hx => ?_
          obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
          rw [nsmul_eq_mul]
          have h4 : (((G.filter fun v => φ v = φ w).card : ℕ) : ℝ) ≤ (B : ℝ) := by
            exact_mod_cast hB w hw
          have h5 : (k (φ w) ^ 2) ^ 2 = k (φ w) ^ 4 := by ring
          rw [h5]
          exact mul_le_mul_of_nonneg_right h4 (by positivity)
      _ ≤ ∑ x, (B : ℝ) * k x ^ 4 :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => by positivity
  have h6 : 0 ≤ ∑ w ∈ G, k (φ w) ^ 2 := sum_nonneg fun w _ => by positivity
  calc (∑ w ∈ G, k (φ w)) ^ 4 = ((∑ w ∈ G, k (φ w)) ^ 2) ^ 2 := by ring
    _ ≤ ((G.card : ℝ) * ∑ w ∈ G, k (φ w) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    _ = (G.card : ℝ) ^ 2 * (∑ w ∈ G, k (φ w) ^ 2) ^ 2 := by ring
    _ ≤ (G.card : ℝ) ^ 2 * ((G.card : ℝ) * ((B : ℝ) * ∑ x, k x ^ 4)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact h2.trans (mul_le_mul_of_nonneg_left h3 hc)
    _ = (G.card : ℝ) ^ 3 * ((B : ℝ) * ∑ x, k x ^ 4) := by ring

/-- The fourth moment of the Kloosterman sums `K(1, t x)` over all `x`. -/
theorem sum_kl_pow_four_le {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) (t : Fˣ) :
    ∑ x : F, ‖kl ψ 1 ((t : F) * x)‖ ^ 4 ≤ 3 * (Fintype.card F : ℝ) ^ 3 := by
  set n : ℝ := (Fintype.card Fˣ : ℝ) with hn
  set q : ℝ := (Fintype.card F : ℝ) with hq
  have hn0 : 0 < n := by
    rw [hn]
    exact_mod_cast Fintype.card_pos
  have hnq : n ≤ q := by
    rw [hn, hq]
    exact_mod_cast Fintype.card_le_of_injective (fun u : Fˣ => (u : F)) fun _ _ h => Units.ext h
  have h1 : ∑ x : F, ∑ y : F, ‖kl ψ x y‖ ^ 4 ≤ q ^ 2 * (3 * n ^ 2) := by
    have e : ∀ x y : F, ‖kl ψ x y‖ ^ 4 =
        ‖∑ w : Fˣ × Fˣ, ψ (x * (pairPt w).1 + y * (pairPt w).2)‖ ^ 2 := by
      intro x y
      rw [← kl_sq, norm_pow]
      ring
    rw [sum_congr rfl fun x _ => sum_congr rfl fun y _ => e x y, plancherel_map hψ pairPt]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := card_pairPt_le (F := F)
    rw [hn]
    exact_mod_cast this
  have h2 : n * ∑ x : F, ‖kl ψ 1 ((t : F) * x)‖ ^ 4 ≤ ∑ x : F, ∑ y : F, ‖kl ψ x y‖ ^ 4 := by
    have e1 : ∀ u : Fˣ, ∑ y : F, ‖kl ψ (u : F) y‖ ^ 4 =
        ∑ x : F, ‖kl ψ 1 ((t : F) * x)‖ ^ 4 := by
      intro u
      have hne : ((u⁻¹ * t : Fˣ) : F) ≠ 0 := Units.ne_zero _
      rw [← Equiv.sum_comp (Equiv.mulLeft₀ ((u⁻¹ * t : Fˣ) : F) hne)
        (fun y : F => ‖kl ψ (u : F) y‖ ^ 4)]
      refine sum_congr rfl fun x _ => ?_
      have h := kl_smul ψ 1 ((t : F) * x) u
      rw [one_mul] at h
      have harg : (t : F) * x * ((u⁻¹ : Fˣ) : F) = ((u⁻¹ * t : Fˣ) : F) * x := by
        rw [Units.val_mul]
        ring
      rw [harg] at h
      show ‖kl ψ (u : F) (((u⁻¹ * t : Fˣ) : F) * x)‖ ^ 4 = ‖kl ψ 1 ((t : F) * x)‖ ^ 4
      rw [h]
    have e2 : n * ∑ x : F, ‖kl ψ 1 ((t : F) * x)‖ ^ 4 =
        ∑ u : Fˣ, ∑ y : F, ‖kl ψ (u : F) y‖ ^ 4 := by
      rw [sum_congr rfl fun u _ => e1 u, sum_const, nsmul_eq_mul, card_univ, hn]
    rw [e2, sum_eq_zero_add_units (fun x : F => ∑ y : F, ‖kl ψ x y‖ ^ 4)]
    have h0 : 0 ≤ ∑ y : F, ‖kl ψ 0 y‖ ^ 4 := sum_nonneg fun y _ => by positivity
    linarith
  have h3 : n * ∑ x : F, ‖kl ψ 1 ((t : F) * x)‖ ^ 4 ≤ n * (3 * q ^ 2 * n) := by
    refine (h2.trans h1).trans (le_of_eq ?_)
    ring
  have h4 := le_of_mul_le_mul_left h3 hn0
  calc ∑ x : F, ‖kl ψ 1 ((t : F) * x)‖ ^ 4 ≤ 3 * q ^ 2 * n := h4
    _ ≤ 3 * q ^ 2 * q := mul_le_mul_of_nonneg_left hnq (by positivity)
    _ = 3 * q ^ 3 := by ring

/-- A complete sum with exactly one zero coefficient is `-1`. -/
theorem kl_eq_neg_one {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) {α γ : F}
    (h : ¬(α = 0 ∧ γ = 0)) (h0 : α = 0 ∨ γ = 0) : kl ψ α γ = -1 := by
  rcases h0 with hα | hγ
  · have hγ : γ ≠ 0 := fun h0 => h ⟨hα, h0⟩
    have h1 : kl ψ α γ = ∑ r : Fˣ, ψ ((r : F) * γ) := by
      unfold kl
      rw [← Equiv.sum_comp (Equiv.inv Fˣ) (fun r : Fˣ => ψ ((r : F) * γ))]
      refine sum_congr rfl fun r _ => ?_
      rw [hα, zero_mul, zero_add, mul_comm, Equiv.inv_apply]
    rw [h1, sum_char_units hψ, if_neg hγ, zero_sub]
  · have hα : α ≠ 0 := fun h0 => h ⟨h0, hγ⟩
    have h1 : kl ψ α γ = ∑ r : Fˣ, ψ ((r : F) * α) := by
      unfold kl
      refine sum_congr rfl fun r _ => ?_
      rw [hγ, zero_mul, add_zero, mul_comm]
    rw [h1, sum_char_units hψ, if_neg hα, zero_sub]

/-- For nonzero coefficients the sum depends only on their product. -/
theorem kl_eq_of_ne_zero (ψ : AddChar F ℂ) {α γ : F} (hα : α ≠ 0) :
    kl ψ α γ = kl ψ 1 (γ * α) := by
  have h := kl_smul ψ 1 (γ * α) (Units.mk0 α hα)
  rw [one_mul] at h
  have harg : γ * α * (((Units.mk0 α hα)⁻¹ : Fˣ) : F) = γ := by
    rw [Units.val_inv_eq_inv_val, Units.val_mk0, mul_assoc, mul_inv_cancel₀ hα, mul_one]
  rw [harg, Units.val_mk0] at h
  exact h

/-- **Fourth moment of a product block without Weil's theorem.** -/
theorem block_moment_elem {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) (A : Finset Fˣ) (b : Fˣ → F)
    (β : Polynomial F) (hD : 2 ≤ β.natDegree) (hb : ∀ a ∈ A, b a = β.eval (a : F)) (t : Fˣ) :
    ∑ j, ∑ k, ‖∑ i, blockM ψ A b t i j * conj (blockM ψ A b t i k)‖ ^ 2 ≤
      (Fintype.card F : ℝ) * ((excSet A b).card : ℝ) + (A.card : ℝ) ^ 3 +
        (6 * (β.natDegree : ℝ) * (Fintype.card F : ℝ) ^ 3 * (A.card : ℝ) ^ 11) ^ ((1 : ℝ) / 4) := by
  set S : ℝ := ∑ j, ∑ k, ‖∑ i, blockM ψ A b t i j * conj (blockM ψ A b t i k)‖ ^ 2 with hS
  have hS0 : 0 ≤ S := sum_nonneg fun j _ => sum_nonneg fun k _ => by positivity
  have h1 : S = ‖(S : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hS0]
  rw [h1, hS, block_moment_eq]
  refine (norm_sum_le _ _).trans ?_
  set φ : Fˣ × Fˣ × Fˣ → F := fun w => kap1 b w.1 w.2.1 w.2.2 * kap2 b w.1 w.2.1 w.2.2 with hφ
  set k : F → ℝ := fun x => ‖kl ψ 1 ((t : F) * x)‖ with hkdef
  set G := (energySet A).filter fun w => φ w ≠ 0 with hG
  have h2 : ∀ w ∈ energySet A,
      ‖kl ψ (kap1 b w.1 w.2.1 w.2.2) ((t : F) * kap2 b w.1 w.2.1 w.2.2)‖ ≤
        (if kap1 b w.1 w.2.1 w.2.2 = 0 ∧ kap2 b w.1 w.2.1 w.2.2 = 0
          then (Fintype.card F : ℝ) else 0) + 1 + (if φ w ≠ 0 then k (φ w) else 0) := by
    intro w _
    have hk0 : 0 ≤ (if φ w ≠ 0 then k (φ w) else 0) := by
      split_ifs
      · exact norm_nonneg _
      · exact le_rfl
    by_cases hexc : kap1 b w.1 w.2.1 w.2.2 = 0 ∧ kap2 b w.1 w.2.1 w.2.2 = 0
    · rw [if_pos hexc]
      have := kl_norm_le_card ψ (kap1 b w.1 w.2.1 w.2.2) ((t : F) * kap2 b w.1 w.2.1 w.2.2)
      linarith
    · rw [if_neg hexc]
      by_cases hzero : kap1 b w.1 w.2.1 w.2.2 = 0 ∨ kap2 b w.1 w.2.1 w.2.2 = 0
      · have e : kl ψ (kap1 b w.1 w.2.1 w.2.2) ((t : F) * kap2 b w.1 w.2.1 w.2.2) = -1 := by
          refine kl_eq_neg_one hψ (fun h => hexc ⟨h.1, ?_⟩) ?_
          · exact (mul_eq_zero.mp h.2).resolve_left t.ne_zero
          · rcases hzero with h | h
            · exact Or.inl h
            · exact Or.inr (by rw [h, mul_zero])
        rw [e, norm_neg, norm_one]
        linarith
      · push_neg at hzero
        have hne : φ w ≠ 0 := mul_ne_zero hzero.1 hzero.2
        rw [if_pos hne, kl_eq_of_ne_zero ψ hzero.1]
        have harg : (t : F) * kap2 b w.1 w.2.1 w.2.2 * kap1 b w.1 w.2.1 w.2.2 =
            (t : F) * φ w := by
          simp only [hφ]
          ring
        rw [harg]
        have : ‖kl ψ 1 ((t : F) * φ w)‖ = k (φ w) := rfl
        linarith
  refine (sum_le_sum h2).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul, mul_one, ← sum_filter]
  have hA0 : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
  have hen : ((energySet A).card : ℝ) ≤ (A.card : ℝ) ^ 3 := by
    exact_mod_cast card_energySet_le A
  have hGen : (G.card : ℝ) ≤ (A.card : ℝ) ^ 3 := by
    refine le_trans ?_ hen
    exact_mod_cast card_le_card (filter_subset _ _)
  have h3 : ∑ w ∈ G, k (φ w) ≤
      (6 * (β.natDegree : ℝ) * (Fintype.card F : ℝ) ^ 3 * (A.card : ℝ) ^ 11) ^ ((1 : ℝ) / 4) := by
    refine le_rpow_quarter (sum_nonneg fun w _ => norm_nonneg _) ?_
    have hB : ∀ x ∈ G, (G.filter fun w => φ w = φ x).card ≤ 2 * β.natDegree * A.card ^ 2 := by
      intro x hx
      have hx0 : φ x ≠ 0 := (mem_filter.mp hx).2
      refine le_trans (card_le_card ?_) (card_prod_fiber_le A b β hD hb (φ x) hx0)
      intro w hw
      obtain ⟨hw, e⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨(mem_filter.mp hw).1, e⟩
    have h4 := sum_pow_four_le G φ k _ hB
    have h5 : ∑ x : F, k x ^ 4 ≤ 3 * (Fintype.card F : ℝ) ^ 3 := sum_kl_pow_four_le hψ t
    have h6 : ((2 * β.natDegree * A.card ^ 2 : ℕ) : ℝ) =
        2 * (β.natDegree : ℝ) * (A.card : ℝ) ^ 2 := by push_cast; ring
    rw [h6] at h4
    have hBnn : 0 ≤ 2 * (β.natDegree : ℝ) * (A.card : ℝ) ^ 2 := by positivity
    calc (∑ w ∈ G, k (φ w)) ^ 4
        ≤ (G.card : ℝ) ^ 3 * (2 * (β.natDegree : ℝ) * (A.card : ℝ) ^ 2 * ∑ x, k x ^ 4) := h4
      _ ≤ ((A.card : ℝ) ^ 3) ^ 3 * (2 * (β.natDegree : ℝ) * (A.card : ℝ) ^ 2 *
            (3 * (Fintype.card F : ℝ) ^ 3)) := by
          refine mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hGen 3)
            (mul_le_mul_of_nonneg_left h5 hBnn) ?_ (by positivity)
          exact mul_nonneg hBnn (sum_nonneg fun x _ => by positivity)
      _ = 6 * (β.natDegree : ℝ) * (Fintype.card F : ℝ) ^ 3 * (A.card : ℝ) ^ 11 := by ring
  have hexcard : ((energySet A).filter fun w =>
      kap1 b w.1 w.2.1 w.2.2 = 0 ∧ kap2 b w.1 w.2.1 w.2.2 = 0) = excSet A b := rfl
  have hfin : ∑ w ∈ (energySet A).filter (fun w => φ w ≠ 0), k (φ w) ≤
      (6 * (β.natDegree : ℝ) * (Fintype.card F : ℝ) ^ 3 * (A.card : ℝ) ^ 11) ^ ((1 : ℝ) / 4) := h3
  rw [hexcard, mul_comm ((excSet A b).card : ℝ)]
  linarith

/-! ### The edge bounds -/

/-- The master inequality of the elementary argument: `λ ^ 4 = (2 D - 1) q d² + d³ + Z` with
`Z ^ 4 = 6 D q³ d¹¹`. -/
theorem master_inequality_elem {P : Palette F} (hB : P.CondB) {X : Finset F}
    (hX : ∀ a ∈ P.A, P.dom a ⊆ X) (β : Polynomial F) (hD : 2 ≤ β.natDegree)
    (hβ : ∀ a ∈ P.A, P.b a = β.eval (a : F)) :
    ∃ lam Z : ℝ, 0 ≤ lam ∧ 0 ≤ Z ∧
      Z ^ 4 = 6 * (β.natDegree : ℝ) * (Fintype.card F : ℝ) ^ 3 * (P.d : ℝ) ^ 11 ∧
      lam ^ 4 = (2 * (β.natDegree : ℝ) - 1) * (Fintype.card F : ℝ) * (P.d : ℝ) ^ 2 +
        (P.d : ℝ) ^ 3 + Z ∧
      ((P.d : ℝ) + lam) * (P.m : ℝ) ^ 2 ≤
        (Fintype.card F : ℝ) ^ 2 * ((1 + lam) * (P.m : ℝ) + 2 * (P.d : ℝ) * P.R X) := by
  have hq : (0 : ℝ) ≤ (Fintype.card F : ℝ) := Nat.cast_nonneg _
  have hd0 : (0 : ℝ) ≤ (P.d : ℝ) := Nat.cast_nonneg _
  have hD' : (2 : ℝ) ≤ (β.natDegree : ℝ) := by exact_mod_cast hD
  have hZarg : 0 ≤ 6 * (β.natDegree : ℝ) * (Fintype.card F : ℝ) ^ 3 * (P.d : ℝ) ^ 11 := by
    positivity
  set Z : ℝ := (6 * (β.natDegree : ℝ) * (Fintype.card F : ℝ) ^ 3 * (P.d : ℝ) ^ 11) ^
    ((1 : ℝ) / 4) with hZ
  have hZ0 : 0 ≤ Z := Real.rpow_nonneg hZarg _
  set Y : ℝ := (2 * (β.natDegree : ℝ) - 1) * (Fintype.card F : ℝ) * (P.d : ℝ) ^ 2 +
    (P.d : ℝ) ^ 3 + Z with hY
  have hK0 : 0 ≤ (2 * (β.natDegree : ℝ) - 1) * (Fintype.card F : ℝ) * (P.d : ℝ) ^ 2 :=
    mul_nonneg (mul_nonneg (by linarith) hq) (by positivity)
  have hd3 : 0 ≤ (P.d : ℝ) ^ 3 := by positivity
  have hY0 : 0 ≤ Y := by linarith
  have hlam : (Y ^ ((1 : ℝ) / 4)) ^ 4 = Y := rpow_quarter_pow hY0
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
  have hψ := AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F
  refine ⟨Y ^ ((1 : ℝ) / 4), Z, Real.rpow_nonneg hY0 _, hZ0, rpow_quarter_pow hZarg, hlam, ?_⟩
  refine master_inequality_of_moments hB hX hψ (Real.rpow_nonneg hY0 _) ?_ fun t => ?_
  · rw [hlam]
    refine (axis_moment_le hψ P.A P.b).trans ?_
    have h1 := mul_le_mul_of_nonneg_left ha hq
    linarith
  · rw [hlam]
    refine (block_moment_elem hψ P.A P.b β hD hβ t).trans ?_
    have h1 := mul_le_mul_of_nonneg_left he hq
    have h2 : (P.A.card : ℝ) = (P.d : ℝ) := rfl
    rw [h2, ← hZ]
    linarith

/-- The constant of the unconditional theorem. -/
noncomputable def elemConst (D : ℕ) : ℝ :=
  1 + (2 * (D : ℝ) + (6 * (D : ℝ)) ^ ((1 : ℝ) / 4)) ^ ((1 : ℝ) / 4)

/-- **Unconditional edge bound over any finite field**, exponent `40 / 21`. -/
theorem edges_le_elem (β : Polynomial F) (hD : 2 ≤ β.natDegree) (P : Palette F)
    (hβ : ∀ a ∈ P.A, P.b a = β.eval (a : F)) (X : Finset F) (hX : ∀ a ∈ P.A, P.dom a ⊆ X)
    (hB : P.CondB) :
    (P.m : ℝ) ≤ elemConst β.natDegree * (Fintype.card F : ℝ) ^ ((40 : ℝ) / 21) +
      √2 * (Fintype.card F : ℝ) * √(P.R X) := by
  obtain ⟨lam, Z, hl, hZ0, hZ, hlam, h11⟩ := master_inequality_elem hB hX β hD hβ
  have h0 : 1 ≤ Fintype.card F := Fintype.card_pos
  have hq1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast h0
  have hD' : (2 : ℝ) ≤ (β.natDegree : ℝ) := by exact_mod_cast hD
  have hm2 : 0 ≤ lam * (P.m : ℝ) ^ 2 := mul_nonneg hl (by positivity)
  have h := final_numeric_elem (K := 2 * (β.natDegree : ℝ) - 1) (c := 6 * (β.natDegree : ℝ)) hq1
    (Palette.R_nonneg hX) (by linarith) (by linarith) (Palette.m_le P) hl hZ0 hZ hlam
    (by nlinarith [h11, hm2])
  have e : 2 * (β.natDegree : ℝ) - 1 + 1 + (6 * (β.natDegree : ℝ)) ^ ((1 : ℝ) / 4) =
      2 * (β.natDegree : ℝ) + (6 * (β.natDegree : ℝ)) ^ ((1 : ℝ) / 4) := by ring
  rw [e] at h
  exact h

/-- **Unconditional prime-field theorem**, exponent `40 / 21`; no analytic hypothesis. -/
theorem edges_le_elem_prime (p : ℕ) [Fact p.Prime] (β : Polynomial (ZMod p))
    (hD : 2 ≤ β.natDegree) (P : Palette (ZMod p))
    (hβ : ∀ a ∈ P.A, P.b a = β.eval (a : ZMod p)) (X : Finset (ZMod p))
    (hX : ∀ a ∈ P.A, P.dom a ⊆ X) (hB : P.CondB) :
    (P.m : ℝ) ≤ elemConst β.natDegree * (p : ℝ) ^ ((40 : ℝ) / 21) +
      √2 * (p : ℝ) * √(P.R X) := by
  have h := edges_le_elem β hD P hβ X hX hB
  rw [ZMod.card] at h
  exact h

/-- **Unconditional dense case**: complete support `D_a = X` and `d ≥ δ q` give exponent `15 / 8`
over any finite field, without Weil's theorem. -/
theorem edges_le_dense_elem (β : Polynomial F) (hD : 2 ≤ β.natDegree) (P : Palette F)
    (hβ : ∀ a ∈ P.A, P.b a = β.eval (a : F)) (X : Finset F) (hX : ∀ a ∈ P.A, P.dom a = X)
    (hB : P.CondB) {δ : ℝ} (hδ : 0 < δ) (hd : δ * (Fintype.card F : ℝ) ≤ (P.d : ℝ)) :
    (P.m : ℝ) ≤ (1 / δ + ((2 * (β.natDegree : ℝ) - 1) / δ ^ 2 + 1 / δ +
      (6 * (β.natDegree : ℝ) / δ ^ 5) ^ ((1 : ℝ) / 4)) ^ ((1 : ℝ) / 4)) *
      (Fintype.card F : ℝ) ^ ((15 : ℝ) / 8) := by
  obtain ⟨lam, Z, hl, hZ0, hZ, hlam, h11⟩ :=
    master_inequality_elem hB (fun a ha => (hX a ha).le) β hD hβ
  have h0 : 1 ≤ Fintype.card F := Fintype.card_pos
  have hq1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast h0
  have hD' : (2 : ℝ) ≤ (β.natDegree : ℝ) := by exact_mod_cast hD
  have hm2 : 0 ≤ lam * (P.m : ℝ) ^ 2 := mul_nonneg hl (by positivity)
  have hR : P.R X = 0 := by
    unfold Palette.R
    exact sum_eq_zero fun a ha => by rw [hX a ha, sub_self]
  rw [hR] at h11
  exact dense_numeric_elem hq1 hδ hd (by linarith) (by linarith) hl hZ0 hZ hlam
    (by nlinarith [h11, hm2])

end PolySupp
