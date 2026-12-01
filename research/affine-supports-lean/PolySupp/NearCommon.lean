import PolySupp.CommonQualitative

/-!
# Nearly common support with arbitrary intercepts

The qualitative theorem of the companion note: `R = o(p²)` implies `m = o(p²)` for arbitrary
intercepts.  Two published theorems enter as explicit hypotheses and are not proved here: the affine
energy bound (`AffineEnergyBound`) and Solymosi's theorem on finite group tables
(`GroupTableTheorem`, needed here only for commutative groups).  Instead of Weil's bound the
elementary bound `|K|⁴ ≤ 3 p³` for Kloosterman sums is used, and it is proved.
-/

set_option autoImplicit false

open Finset Filter Asymptotics

namespace PolySupp

/-- **Solymosi's group-table theorem**, as a hypothesis (for finite commutative groups): a subset of
positive density of a sufficiently large group table contains a nondegenerate rectangle whose two
diagonal products are equal on one diagonal, `x y = x' y'`. -/
def GroupTableTheorem : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ n₀ : ℕ, ∀ (G : Type) [CommGroup G] [Fintype G] [DecidableEq G],
    n₀ ≤ Fintype.card G → ∀ S : Finset (G × G), δ * (Fintype.card G : ℝ) ^ 2 ≤ (S.card : ℝ) →
      ∃ x x' y y' : G, x ≠ x' ∧ y ≠ y' ∧ (x, y) ∈ S ∧ (x, y') ∈ S ∧ (x', y) ∈ S ∧ (x', y') ∈ S ∧
        x * y = x' * y'

/-- The group-table graph of the colours on one line of the coefficient plane contains no
nondegenerate rectangle with equal diagonal products. -/
theorem no_table_rectangle {F : Type*} [Field F] [Fintype F] [DecidableEq F] {P : Palette F}
    (hB : P.CondB) (u v : F) {T : Finset Fˣ} (hT : ∀ a ∈ T, a ∈ P.A ∧ P.b a = u * (a : F) + v)
    {S : Finset (Fˣ × Fˣ)}
    (hS : ∀ z ∈ S, z.1 * z.2 ∈ T ∧ ((z.1⁻¹ : Fˣ) : F) - u ∈ P.dom (z.1 * z.2))
    {x x' y y' : Fˣ} (hxy : (x, y) ∈ S) (hxy' : (x, y') ∈ S) (hx'y : (x', y) ∈ S)
    (hx'y' : (x', y') ∈ S) (heq : x * y = x' * y') : x = x' := by
  obtain ⟨t1, e1⟩ := hS _ hxy
  obtain ⟨t2, e2⟩ := hS _ hxy'
  obtain ⟨t3, e3⟩ := hS _ hx'y
  obtain ⟨t4, e4⟩ := hS _ hx'y'
  simp only at t1 e1 t2 e2 t3 e3 t4 e4
  rw [← heq] at t4 e4
  obtain ⟨a1, b1⟩ := hT _ t1
  obtain ⟨a2, b2⟩ := hT _ t2
  obtain ⟨a3, b3⟩ := hT _ t3
  have hxinv : (x : F) * ((x⁻¹ : Fˣ) : F) = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hxinv' : (x' : F) * ((x'⁻¹ : Fˣ) : F) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have heq' : (x : F) * y = (x' : F) * y' := by rw [← Units.val_mul, ← Units.val_mul, heq]
  have hline1 : P.line (x * y') (((x⁻¹ : Fˣ) : F) - u) = P.line (x * y) (((x'⁻¹ : Fˣ) : F) - u) := by
    simp only [Palette.line, b1, b2, Units.val_mul]
    linear_combination (y' : F) * hxinv - (y' : F) * hxinv' - ((x'⁻¹ : Fˣ) : F) * heq'
  have hline2 : P.line (x' * y) (((x'⁻¹ : Fˣ) : F) - u) = P.line (x * y) (((x⁻¹ : Fˣ) : F) - u) := by
    simp only [Palette.line, b1, b3, Units.val_mul]
    linear_combination (y : F) * hxinv' - (y : F) * hxinv
  have hrow : ((x⁻¹ : Fˣ) : F) - u = ((x'⁻¹ : Fˣ) : F) - u :=
    hB.opposite (a := x * y) (c := x * y') (e := x' * y) a1 e1 e4 ⟨a2, e2, hline1⟩
      ⟨a3, e3, hline2⟩
  have h1 : (x⁻¹ : Fˣ) = x'⁻¹ := Units.ext (sub_left_injective hrow)
  exact inv_injective h1

set_option maxHeartbeats 1000000 in
/-- If no nonvertical line contains many palette points and few incidences are missing, there are
few edges. -/
theorem small_of_lines {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (hE : AffineEnergyBound C₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ σ : ℝ, 0 < σ ∧ ∃ p₁ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₁ ≤ p →
      ∀ (P : Palette (ZMod p)) (X : Finset (ZMod p)), (∀ a ∈ P.A, P.dom a ⊆ X) → P.CondB →
        (∀ u v : ZMod p, ((P.A.filter fun a : (ZMod p)ˣ =>
          P.b a = u * (a : ZMod p) + v).card : ℝ) ≤ σ * (p : ℝ)) →
        P.R X ≤ ε ^ 2 / 16 * (p : ℝ) ^ 2 → (P.m : ℝ) ≤ ε * (p : ℝ) ^ 2 := by
  set θ : ℝ := ε ^ 2 / 4 with hθ
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  set τ : ℝ := θ ^ 4 / 3 with hτ
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  have hC1 : 0 < C₀ + 1 := by linarith
  set σ : ℝ := τ / (C₀ + 1) with hσ
  have hσ0 : 0 < σ := div_pos hτ0 hC1
  have hσ1 : σ ≤ τ := div_le_self hτ0.le (by linarith)
  have hσ2 : C₀ * σ ≤ τ := by
    rw [hσ, ← mul_div_assoc, div_le_iff₀ hC1]
    nlinarith
  obtain ⟨n1, hn1⟩ := exists_nat_ge
    (max (4 / ε ^ 2) (max (1 / σ ^ 2) (max (1 / τ) (3 / τ ^ 4))))
  refine ⟨σ, hσ0, n1, ?_⟩
  intro p _ hp P X hX hB hlines hRsmall
  have hpn : (n1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hbig := hn1.trans hpn
  have t2 : 4 / ε ^ 2 ≤ (p : ℝ) := (le_max_left _ _).trans hbig
  have t3 : 1 / σ ^ 2 ≤ (p : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hbig
  have t4 : 1 / τ ≤ (p : ℝ) :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hbig
  have t5 : 3 / τ ^ 4 ≤ (p : ℝ) :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hbig
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  rw [div_le_iff₀ (by positivity)] at t2 t3 t4 t5
  by_contra hcon
  push_neg at hcon
  have hd0 : (0 : ℝ) ≤ (P.d : ℝ) := Nat.cast_nonneg _
  have hdp : (P.d : ℝ) ≤ (p : ℝ) := by
    have h : P.A.card ≤ p := by
      refine (card_le_univ _).trans ?_
      rw [Fintype.card_units, ZMod.card]
      omega
    exact_mod_cast h
  have hd : ε * (p : ℝ) < (P.d : ℝ) := by
    by_contra h
    push_neg at h
    have h1 : (P.m : ℝ) ≤ (P.d : ℝ) * (p : ℝ) := by
      have := Palette.m_le P
      rwa [ZMod.card] at this
    have h2 : (P.d : ℝ) * (p : ℝ) ≤ ε * (p : ℝ) * (p : ℝ) :=
      mul_le_mul_of_nonneg_right h hp0.le
    have h3 : ε * (p : ℝ) * (p : ℝ) = ε * (p : ℝ) ^ 2 := by ring
    rw [h3] at h2
    exact absurd hcon (not_lt.mpr (h1.trans h2))
  -- the line occupancy
  set L : ℕ := ⌊σ * (p : ℝ)⌋₊ with hL
  have hLine : ∀ u v : ZMod p,
      (P.A.filter fun a : (ZMod p)ˣ => P.b a = u * (a : ZMod p) + v).card ≤ L :=
    fun u v => Nat.le_floor (hlines u v)
  have hLle : (L : ℝ) ≤ σ * (p : ℝ) := Nat.floor_le (by positivity)
  -- the affine energy
  have hd2 : (P.d : ℝ) ^ 2 ≤ (p : ℝ) ^ 2 := pow_le_pow_left₀ hd0 hdp 2
  have hd3 : (P.d : ℝ) ^ 3 ≤ (p : ℝ) ^ 3 := pow_le_pow_left₀ hd0 hdp 3
  have hd52 : (P.d : ℝ) ^ ((5 : ℝ) / 2) ≤ σ * (p : ℝ) ^ 3 := by
    have h1 : (P.d : ℝ) ^ ((5 : ℝ) / 2) ≤ (p : ℝ) ^ ((5 : ℝ) / 2) :=
      Real.rpow_le_rpow hd0 hdp (by norm_num)
    have h2 : (p : ℝ) ^ ((5 : ℝ) / 2) = (p : ℝ) ^ 2 * √(p : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (p : ℝ) 2, ← Real.rpow_add hp0]
      norm_num
    have h3 : √(p : ℝ) ≤ σ * (p : ℝ) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      calc (p : ℝ) = (p : ℝ) * 1 := (mul_one _).symm
        _ ≤ (p : ℝ) * ((p : ℝ) * σ ^ 2) := mul_le_mul_of_nonneg_left t3 hp0.le
        _ = (σ * (p : ℝ)) ^ 2 := by ring
    have h4 : (p : ℝ) ^ 2 * √(p : ℝ) ≤ (p : ℝ) ^ 2 * (σ * (p : ℝ)) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    calc (P.d : ℝ) ^ ((5 : ℝ) / 2) ≤ (p : ℝ) ^ ((5 : ℝ) / 2) := h1
      _ = (p : ℝ) ^ 2 * √(p : ℝ) := h2
      _ ≤ (p : ℝ) ^ 2 * (σ * (p : ℝ)) := h4
      _ = σ * (p : ℝ) ^ 3 := by ring
  have hLd : (L : ℝ) * (P.d : ℝ) ^ 2 ≤ σ * (p : ℝ) ^ 3 := by
    calc (L : ℝ) * (P.d : ℝ) ^ 2 ≤ σ * (p : ℝ) * (p : ℝ) ^ 2 :=
          mul_le_mul hLle hd2 (by positivity) (by positivity)
      _ = σ * (p : ℝ) ^ 3 := by ring
  have hEn : ((affSet P.A P.b).card : ℝ) ≤ 2 * τ * (p : ℝ) ^ 3 := by
    have h := hE p P.A P.b L hLine
    rw [card_quotEnergy] at h
    have hA : (P.A.card : ℝ) = (P.d : ℝ) := rfl
    rw [hA] at h
    have h1 : C₀ * ((P.d : ℝ) ^ ((5 : ℝ) / 2) + (L : ℝ) * (P.d : ℝ) ^ 2) ≤
        C₀ * (σ * (p : ℝ) ^ 3 + σ * (p : ℝ) ^ 3) :=
      mul_le_mul_of_nonneg_left (add_le_add hd52 hLd) hC₀
    have h2 : C₀ * (σ * (p : ℝ) ^ 3 + σ * (p : ℝ) ^ 3) = C₀ * σ * (2 * (p : ℝ) ^ 3) := by ring
    have h3 : C₀ * σ * (2 * (p : ℝ) ^ 3) ≤ τ * (2 * (p : ℝ) ^ 3) :=
      mul_le_mul_of_nonneg_right hσ2 (by positivity)
    calc ((affSet P.A P.b).card : ℝ) ≤ _ := h
      _ ≤ _ := h1
      _ = _ := h2
      _ ≤ _ := h3
      _ = 2 * τ * (p : ℝ) ^ 3 := by ring
  -- the Kloosterman bound
  set W : ℝ := (3 * (p : ℝ) ^ 3) ^ ((1 : ℝ) / 4) with hW
  have hW0 : 0 ≤ W := Real.rpow_nonneg (by positivity) _
  have hW1 : 1 ≤ W := by
    refine Real.one_le_rpow ?_ (by norm_num)
    have : (1 : ℝ) ≤ (p : ℝ) ^ 3 := one_le_pow₀ hp1
    linarith only [this]
  have hWle : W ≤ τ * (p : ℝ) := by
    refine (pow_le_pow_iff_left₀ hW0 (by positivity) (by norm_num : (4 : ℕ) ≠ 0)).mp ?_
    rw [hW, rpow_quarter_pow (by positivity)]
    have h1 : 3 * (p : ℝ) ^ 3 ≤ (p : ℝ) * τ ^ 4 * (p : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_right t5 (by positivity)
    calc 3 * (p : ℝ) ^ 3 ≤ (p : ℝ) * τ ^ 4 * (p : ℝ) ^ 3 := h1
      _ = (τ * (p : ℝ)) ^ 4 := by ring
  have hK : KloostermanBound (ZMod.stdAddChar (N := p)) W := by
    have h := kloostermanBound_elementary (ZMod.isPrimitive_stdAddChar p)
    rw [ZMod.card] at h
    exact h
  -- the choice of `λ`
  have hlam0 : 0 ≤ θ * (p : ℝ) := by positivity
  have hlam4 : (θ * (p : ℝ)) ^ 4 = 3 * τ * (p : ℝ) ^ 4 := by
    rw [hτ]
    ring
  have hp3 : (p : ℝ) ^ 3 ≤ τ * (p : ℝ) ^ 4 := by
    have h1 : 1 * (p : ℝ) ^ 3 ≤ (p : ℝ) * τ * (p : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_right t4 (by positivity)
    calc (p : ℝ) ^ 3 = 1 * (p : ℝ) ^ 3 := (one_mul _).symm
      _ ≤ (p : ℝ) * τ * (p : ℝ) ^ 3 := h1
      _ = τ * (p : ℝ) ^ 4 := by ring
  have hp4 : 0 ≤ τ * (p : ℝ) ^ 4 := by positivity
  have hexc : ((excSet P.A P.b).card : ℝ) ≤ (σ * (p : ℝ) + 1) * (p : ℝ) ^ 2 := by
    have h1 : ((excSet P.A P.b).card : ℝ) ≤ ((L : ℝ) + 1) * (P.d : ℝ) ^ 2 := by
      exact_mod_cast card_excSet_le P.A P.b L hLine
    refine h1.trans (mul_le_mul (by linarith only [hLle]) hd2 (by positivity) (by positivity))
  have hen : ((energySet P.A).card : ℝ) ≤ (p : ℝ) ^ 3 := by
    have h1 : ((energySet P.A).card : ℝ) ≤ (P.d : ℝ) ^ 3 := by
      exact_mod_cast card_energySet_le P.A
    exact h1.trans hd3
  have hmaster := master_inequality hB hX
    (ZMod.isPrimitive_stdAddChar p) hK hW1 hlam0
    (by
      rw [ZMod.card, hlam4]
      have h1 : ((p : ℝ) - 1) * ((affSet P.A P.b).card : ℝ) ≤
          (p : ℝ) * (2 * τ * (p : ℝ) ^ 3) :=
        mul_le_mul (by linarith only [hp0]) hEn (Nat.cast_nonneg _) hp0.le
      calc ((p : ℝ) - 1) * ((affSet P.A P.b).card : ℝ) ≤ (p : ℝ) * (2 * τ * (p : ℝ) ^ 3) := h1
        _ = 2 * (τ * (p : ℝ) ^ 4) := by ring
        _ ≤ 3 * (τ * (p : ℝ) ^ 4) := by linarith only [hp4]
        _ = 3 * τ * (p : ℝ) ^ 4 := by ring)
    (by
      rw [ZMod.card, hlam4]
      have h1 : (p : ℝ) * ((excSet P.A P.b).card : ℝ) ≤
          (p : ℝ) * ((σ * (p : ℝ) + 1) * (p : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hexc hp0.le
      have h2 : W * ((energySet P.A).card : ℝ) ≤ τ * (p : ℝ) * (p : ℝ) ^ 3 :=
        mul_le_mul hWle hen (Nat.cast_nonneg _) (by positivity)
      have h3 : (p : ℝ) * ((σ * (p : ℝ) + 1) * (p : ℝ) ^ 2) =
          σ * (p : ℝ) ^ 4 + (p : ℝ) ^ 3 := by ring
      have h4 : τ * (p : ℝ) * (p : ℝ) ^ 3 = τ * (p : ℝ) ^ 4 := by ring
      have h5 : σ * (p : ℝ) ^ 4 ≤ τ * (p : ℝ) ^ 4 :=
        mul_le_mul_of_nonneg_right hσ1 (by positivity)
      have h6 : 3 * τ * (p : ℝ) ^ 4 = 3 * (τ * (p : ℝ) ^ 4) := by ring
      rw [h6]
      rw [h3] at h1
      rw [h4] at h2
      linarith only [h1, h2, h5, hp3])
  rw [ZMod.card] at hmaster
  -- the contradiction
  have hR0 : 0 ≤ P.R X := Palette.R_nonneg hX
  have hdpos : 0 < (P.d : ℝ) := lt_of_le_of_lt (by positivity) hd
  have hlm : 0 ≤ θ * (p : ℝ) * (P.m : ℝ) ^ 2 := mul_nonneg hlam0 (by positivity)
  have hq : (P.m : ℝ) ≤ (p : ℝ) ^ 2 * (1 + θ * (p : ℝ)) / (P.d : ℝ) +
      √2 * (p : ℝ) * √(P.R X) := by
    refine quadratic_bound hp0.le hdpos hR0 hlam0 ?_
    calc (P.d : ℝ) * (P.m : ℝ) ^ 2
        = ((P.d : ℝ) + θ * (p : ℝ)) * (P.m : ℝ) ^ 2 - θ * (p : ℝ) * (P.m : ℝ) ^ 2 := by ring
      _ ≤ (p : ℝ) ^ 2 * ((1 + θ * (p : ℝ)) * (P.m : ℝ) + 2 * (P.d : ℝ) * P.R X) - 0 :=
          sub_le_sub hmaster hlm
      _ = (p : ℝ) ^ 2 * ((1 + θ * (p : ℝ)) * (P.m : ℝ) + 2 * (P.d : ℝ) * P.R X) := sub_zero _
  have hp2 : (p : ℝ) ^ 2 ≤ ε ^ 2 / 4 * (p : ℝ) ^ 3 := by
    have h1 : 4 * (p : ℝ) ^ 2 ≤ (p : ℝ) * ε ^ 2 * (p : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right t2 (by positivity)
    have h2 : (p : ℝ) * ε ^ 2 * (p : ℝ) ^ 2 = 4 * (ε ^ 2 / 4 * (p : ℝ) ^ 3) := by ring
    linarith only [h1, h2]
  have hfirst : (p : ℝ) ^ 2 * (1 + θ * (p : ℝ)) / (P.d : ℝ) ≤ ε / 2 * (p : ℝ) ^ 2 := by
    rw [div_le_iff₀ hdpos]
    have h1 : (p : ℝ) ^ 2 * (1 + θ * (p : ℝ)) ≤ ε ^ 2 / 2 * (p : ℝ) ^ 3 := by
      have h2 : (p : ℝ) ^ 2 * (1 + θ * (p : ℝ)) = (p : ℝ) ^ 2 + ε ^ 2 / 4 * (p : ℝ) ^ 3 := by
        rw [hθ]
        ring
      rw [h2]
      linarith only [hp2]
    have h3 : ε / 2 * (p : ℝ) ^ 2 * (ε * (p : ℝ)) ≤ ε / 2 * (p : ℝ) ^ 2 * (P.d : ℝ) :=
      mul_le_mul_of_nonneg_left hd.le (by positivity)
    calc (p : ℝ) ^ 2 * (1 + θ * (p : ℝ)) ≤ ε ^ 2 / 2 * (p : ℝ) ^ 3 := h1
      _ = ε / 2 * (p : ℝ) ^ 2 * (ε * (p : ℝ)) := by ring
      _ ≤ ε / 2 * (p : ℝ) ^ 2 * (P.d : ℝ) := h3
  have hsecond : √2 * (p : ℝ) * √(P.R X) ≤ ε / 2 * (p : ℝ) ^ 2 := by
    have h3 : √(P.R X) ≤ √(ε ^ 2 / 16 * (p : ℝ) ^ 2) := Real.sqrt_le_sqrt hRsmall
    have h4 : √2 * √(ε ^ 2 / 16 * (p : ℝ) ^ 2) ≤ ε / 2 * (p : ℝ) := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have h5 : 2 * (ε ^ 2 / 16 * (p : ℝ) ^ 2) = ε ^ 2 * (p : ℝ) ^ 2 / 8 := by ring
      have h6 : (ε / 2 * (p : ℝ)) ^ 2 = ε ^ 2 * (p : ℝ) ^ 2 / 4 := by ring
      have h7 : 0 ≤ ε ^ 2 * (p : ℝ) ^ 2 := by positivity
      rw [h5, h6]
      linarith only [h7]
    calc √2 * (p : ℝ) * √(P.R X) = (p : ℝ) * (√2 * √(P.R X)) := by ring
      _ ≤ (p : ℝ) * (√2 * √(ε ^ 2 / 16 * (p : ℝ) ^ 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ hp0.le
          exact mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)
      _ ≤ (p : ℝ) * (ε / 2 * (p : ℝ)) := mul_le_mul_of_nonneg_left h4 hp0.le
      _ = ε / 2 * (p : ℝ) ^ 2 := by ring
  have hfin : (P.m : ℝ) ≤ ε * (p : ℝ) ^ 2 := by
    calc (P.m : ℝ) ≤ _ := hq
      _ ≤ ε / 2 * (p : ℝ) ^ 2 + ε / 2 * (p : ℝ) ^ 2 := add_le_add hfirst hsecond
      _ = ε * (p : ℝ) ^ 2 := by ring
  exact absurd hcon (not_lt.mpr hfin)

set_option maxHeartbeats 1000000 in
/-- **The qualitative theorem of the companion note**: the affine energy bound and the group-table
theorem imply that `R = o(p²)` forces `m = o(p²)`, uniformly over all intercepts, palettes and
supports `D_a ⊆ X` satisfying condition B. -/
theorem near_common_support {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (hE : AffineEnergyBound C₀)
    (hG : GroupTableTheorem) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
      ∀ (P : Palette (ZMod p)) (X : Finset (ZMod p)), (∀ a ∈ P.A, P.dom a ⊆ X) → P.CondB →
        P.R X ≤ η * (p : ℝ) ^ 2 → (P.m : ℝ) ≤ ε * (p : ℝ) ^ 2 := by
  obtain ⟨σ, hσ0, p₁, hmain⟩ := small_of_lines hC₀ hE hε
  have hδ : 0 < σ * ε / 2 := by positivity
  obtain ⟨n₀, hn₀⟩ := hG (σ * ε / 2) hδ
  obtain ⟨n1, hn1⟩ := exists_nat_ge (4 / (σ * ε))
  refine ⟨min (σ * ε / 4) (ε ^ 2 / 16), by positivity, max p₁ (max (n₀ + 1) n1), ?_⟩
  intro p _ hp P X hX hB hR
  have hp1' : p₁ ≤ p := (le_max_left _ _).trans hp
  have hpn0 : n₀ + 1 ≤ p := ((le_max_left _ _).trans (le_max_right _ _)).trans hp
  have hpn1 : n1 ≤ p := ((le_max_right _ _).trans (le_max_right _ _)).trans hp
  have hbig : 4 / (σ * ε) ≤ (p : ℝ) := hn1.trans (by exact_mod_cast hpn1)
  have hp0 : (0 : ℝ) < (p : ℝ) := by
    have : 0 < p := by omega
    exact_mod_cast this
  rw [div_le_iff₀ (by positivity)] at hbig
  have hp2 : 0 ≤ (p : ℝ) ^ 2 := by positivity
  have hR1 : P.R X ≤ σ * ε / 4 * (p : ℝ) ^ 2 :=
    hR.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hp2)
  have hR2 : P.R X ≤ ε ^ 2 / 16 * (p : ℝ) ^ 2 :=
    hR.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hp2)
  by_cases hmsmall : (P.m : ℝ) ≤ ε * (p : ℝ) ^ 2
  · exact hmsmall
  push_neg at hmsmall
  refine hmain p hp1' P X hX hB ?_ hR2
  -- the support is large
  have hmle : (P.m : ℝ) ≤ (P.d : ℝ) * (X.card : ℝ) := by
    have h : P.m ≤ P.d * X.card := by
      unfold Palette.m Palette.d
      calc ∑ a ∈ P.A, (P.dom a).card ≤ ∑ _a ∈ P.A, X.card :=
            sum_le_sum fun a ha => card_le_card (hX a ha)
        _ = P.A.card * X.card := by rw [sum_const, smul_eq_mul]
    exact_mod_cast h
  have hdp : (P.d : ℝ) ≤ (p : ℝ) := by
    have h : P.A.card ≤ p := by
      refine (card_le_univ _).trans ?_
      rw [Fintype.card_units, ZMod.card]
      omega
    exact_mod_cast h
  have hx0 : (0 : ℝ) ≤ (X.card : ℝ) := Nat.cast_nonneg _
  have hx : ε * (p : ℝ) < (X.card : ℝ) := by
    by_contra h
    push_neg at h
    have h1 : (P.d : ℝ) * (X.card : ℝ) ≤ (p : ℝ) * (ε * (p : ℝ)) :=
      mul_le_mul hdp h hx0 hp0.le
    have h2 : (p : ℝ) * (ε * (p : ℝ)) = ε * (p : ℝ) ^ 2 := by ring
    rw [h2] at h1
    exact absurd hmsmall (not_lt.mpr (hmle.trans h1))
  intro u v
  by_contra hcon
  push_neg at hcon
  set T := P.A.filter fun a : (ZMod p)ˣ => P.b a = u * (a : ZMod p) + v with hT
  have hTmem : ∀ a ∈ T, a ∈ P.A ∧ P.b a = u * (a : ZMod p) + v := fun a ha => mem_filter.mp ha
  -- the retained part of the group table
  set S : Finset ((ZMod p)ˣ × (ZMod p)ˣ) := univ.filter fun z =>
    z.1 * z.2 ∈ T ∧ ((z.1⁻¹ : (ZMod p)ˣ) : ZMod p) - u ∈ P.dom (z.1 * z.2) with hS
  have hSmem : ∀ z ∈ S, z.1 * z.2 ∈ T ∧
      ((z.1⁻¹ : (ZMod p)ˣ) : ZMod p) - u ∈ P.dom (z.1 * z.2) := fun z hz => (mem_filter.mp hz).2
  -- its size
  have hScard : ∑ a ∈ T, ((P.dom a).card - 1) ≤ S.card := by
    have hmaps : Set.MapsTo (fun z : (ZMod p)ˣ × (ZMod p)ˣ => z.1 * z.2)
        ((S : Finset _) : Set ((ZMod p)ˣ × (ZMod p)ˣ)) ((T : Finset _) : Set (ZMod p)ˣ) :=
      fun z hz => mem_coe.mpr (hSmem z (mem_coe.mp hz)).1
    rw [card_eq_sum_card_fiberwise hmaps]
    refine sum_le_sum fun a ha => ?_
    have hsub : (P.dom a).erase (-u) ⊆ (S.filter fun z => z.1 * z.2 = a).image
        fun z => ((z.1⁻¹ : (ZMod p)ˣ) : ZMod p) - u := by
      intro x hx
      obtain ⟨hne, hxD⟩ := mem_erase.mp hx
      have h0 : x + u ≠ 0 := fun h => hne (eq_neg_of_add_eq_zero_left h)
      set w : (ZMod p)ˣ := Units.mk0 (x + u) h0 with hw
      have hwx : (((w⁻¹)⁻¹ : (ZMod p)ˣ) : ZMod p) - u = x := by
        rw [inv_inv, hw, Units.val_mk0, add_sub_cancel_right]
      have hprod : w⁻¹ * (w * a) = a := inv_mul_cancel_left _ _
      refine mem_image.mpr ⟨(w⁻¹, w * a), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, hprod⟩,
        hwx⟩
      simp only
      rw [hprod, hwx]
      exact ⟨ha, hxD⟩
    exact pred_card_le_card_erase.trans ((card_le_card hsub).trans card_image_le)
  have hTR : (T.card : ℝ) * (X.card : ℝ) - P.R X - (T.card : ℝ) ≤ (S.card : ℝ) := by
    have h1 : ∑ a ∈ T, (((P.dom a).card : ℝ) - 1) ≤ (S.card : ℝ) := by
      have h2 : (∑ a ∈ T, (((P.dom a).card : ℝ) - 1)) ≤
          ((∑ a ∈ T, ((P.dom a).card - 1) : ℕ) : ℝ) := by
        rw [Nat.cast_sum]
        refine sum_le_sum fun a _ => ?_
        have h3 : (P.dom a).card ≤ (P.dom a).card - 1 + 1 := by omega
        have h4 : ((P.dom a).card : ℝ) ≤ (((P.dom a).card - 1 : ℕ) : ℝ) + 1 := by
          exact_mod_cast h3
        linarith only [h4]
      exact h2.trans (by exact_mod_cast hScard)
    have h5 : ∑ a ∈ T, ((X.card : ℝ) - ((P.dom a).card : ℝ)) ≤ P.R X := by
      unfold Palette.R
      refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun a ha _ => ?_
      have : ((P.dom a).card : ℝ) ≤ (X.card : ℝ) := by
        exact_mod_cast card_le_card (hX a ha)
      linarith only [this]
    have h6 : ∑ a ∈ T, (((P.dom a).card : ℝ) - 1) =
        (T.card : ℝ) * (X.card : ℝ) - (T.card : ℝ) -
          ∑ a ∈ T, ((X.card : ℝ) - ((P.dom a).card : ℝ)) := by
      rw [sum_sub_distrib, sum_sub_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
      ring
    rw [h6] at h1
    linarith only [h1, h5]
  have hTp : (T.card : ℝ) ≤ (p : ℝ) := by
    have h : (T.card : ℝ) ≤ (P.d : ℝ) := by
      exact_mod_cast card_le_card (filter_subset _ _)
    exact h.trans hdp
  have hprod : σ * (p : ℝ) * (ε * (p : ℝ)) ≤ (T.card : ℝ) * (X.card : ℝ) :=
    mul_le_mul hcon.le hx.le (by positivity) (Nat.cast_nonneg _)
  have hcardG : Fintype.card (ZMod p)ˣ = p - 1 := by rw [Fintype.card_units, ZMod.card]
  have hGle : ((Fintype.card (ZMod p)ˣ : ℕ) : ℝ) ≤ (p : ℝ) := by
    have : Fintype.card (ZMod p)ˣ ≤ p := by omega
    exact_mod_cast this
  have hdens : σ * ε / 2 * ((Fintype.card (ZMod p)ˣ : ℕ) : ℝ) ^ 2 ≤ (S.card : ℝ) := by
    have h1 : ((Fintype.card (ZMod p)ˣ : ℕ) : ℝ) ^ 2 ≤ (p : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hGle 2
    have h2 : σ * ε / 2 * ((Fintype.card (ZMod p)ˣ : ℕ) : ℝ) ^ 2 ≤ σ * ε / 2 * (p : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left h1 hδ.le
    have h3 : (p : ℝ) ≤ σ * ε / 4 * (p : ℝ) ^ 2 := by
      have h4 : 4 * (p : ℝ) ≤ (p : ℝ) * (σ * ε) * (p : ℝ) :=
        mul_le_mul_of_nonneg_right hbig hp0.le
      have h5 : (p : ℝ) * (σ * ε) * (p : ℝ) = 4 * (σ * ε / 4 * (p : ℝ) ^ 2) := by ring
      linarith only [h4, h5]
    have h6 : σ * (p : ℝ) * (ε * (p : ℝ)) = σ * ε * (p : ℝ) ^ 2 := by ring
    rw [h6] at hprod
    have h7 : σ * ε / 2 * (p : ℝ) ^ 2 + σ * ε / 4 * (p : ℝ) ^ 2 + σ * ε / 4 * (p : ℝ) ^ 2 =
        σ * ε * (p : ℝ) ^ 2 := by ring
    linarith only [h2, h3, h7, hprod, hTR, hTp, hR1]
  obtain ⟨x, x', y, y', hxx, -, h1, h2, h3, h4, h5⟩ :=
    hn₀ (ZMod p)ˣ (by omega) S hdens
  exact hxx (no_table_rectangle hB u v hTmem hSmem h1 h2 h3 h4 h5)

end PolySupp
