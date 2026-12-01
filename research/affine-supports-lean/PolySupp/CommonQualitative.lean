import PolySupp.Statement
import PolySupp.CommonSupport
import Mathlib.Combinatorics.Additive.Corner.Roth

/-!
# Common support with arbitrary intercepts

The qualitative statement of the companion note for exact common support: `m = o(p²)` for arbitrary
intercepts.  The published affine energy bound of Petridis, Roche-Newton, Rudnev and Warren
(Theorem 2.1 of *An energy bound in the affine group*, for palettes with at most one point on a
vertical line) enters as the explicit hypothesis `AffineEnergyBound`; it is not proved here.  The
other inputs are proved: Roth's theorem is in Mathlib, and instead of Weil's bound the elementary
bound `|K|⁴ ≤ 3 p³` for Kloosterman sums suffices.  (The companion note treats `R = o(p²)` with a
further published theorem; that form is not formalized.)
-/

set_option autoImplicit false

open Finset Filter Asymptotics

namespace PolySupp

/-- **The published affine energy bound**, as a hypothesis: if at most `L` palette points lie on a
nonvertical line, the affine quotient energy is at most `C₀ (d ^ (5 / 2) + L d²)`. -/
def AffineEnergyBound (C₀ : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)ˣ) (b : (ZMod p)ˣ → ZMod p) (L : ℕ),
    (∀ u v : ZMod p, (A.filter fun a : (ZMod p)ˣ => b a = u * (a : ZMod p) + v).card ≤ L) →
      ((quotEnergy A b).card : ℝ) ≤
        C₀ * ((A.card : ℝ) ^ ((5 : ℝ) / 2) + (L : ℝ) * (A.card : ℝ) ^ 2)

set_option maxHeartbeats 1000000 in
/-- **Common support, arbitrary intercepts**: the published affine energy bound implies
`m = o(p²)` for common support `D_a = X`, uniformly over all palettes satisfying condition B. -/
theorem common_support_of_affineEnergy {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (hE : AffineEnergyBound C₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p → ∀ (P : Palette (ZMod p)) (X : Finset (ZMod p)),
      (∀ a ∈ P.A, P.dom a = X) → P.CondB → (P.m : ℝ) ≤ ε * (p : ℝ) ^ 2 := by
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
  have hη : 0 < σ * ε / 2 := by positivity
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp (isLittleO_iff.mp rothNumberNat_isLittleO_id hη)
  obtain ⟨n1, hn1⟩ := exists_nat_ge
    (max (max (2 / ε) (4 / ε ^ 2)) (max (1 / σ ^ 2) (max (1 / τ) (3 / τ ^ 4))))
  refine ⟨max (N0 + 1) n1, ?_⟩
  intro p _ hp P X hX hB
  have hp' : N0 + 1 ≤ p := (le_max_left _ _).trans hp
  have hpN : N0 ≤ p - 1 := by omega
  have hpn : (n1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (le_max_right (N0 + 1) n1).trans hp
  have hbig := hn1.trans hpn
  have t1 : 2 / ε ≤ (p : ℝ) := ((le_max_left _ _).trans (le_max_left _ _)).trans hbig
  have t2 : 4 / ε ^ 2 ≤ (p : ℝ) := ((le_max_right _ _).trans (le_max_left _ _)).trans hbig
  have t3 : 1 / σ ^ 2 ≤ (p : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hbig
  have t4 : 1 / τ ≤ (p : ℝ) :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hbig
  have t5 : 3 / τ ^ 4 ≤ (p : ℝ) :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hbig
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  rw [div_le_iff₀ hε] at t1
  rw [div_le_iff₀ (by positivity)] at t2 t3 t4 t5
  by_contra hcon
  push_neg at hcon
  -- sizes of the palette and of the support
  have hd0 : (0 : ℝ) ≤ (P.d : ℝ) := Nat.cast_nonneg _
  have hx0 : (0 : ℝ) ≤ (X.card : ℝ) := Nat.cast_nonneg _
  have hm : (P.m : ℝ) = (P.d : ℝ) * (X.card : ℝ) := by
    have h : P.m = P.d * X.card := by
      unfold Palette.m Palette.d
      rw [sum_congr rfl fun a ha => by rw [hX a ha], sum_const, smul_eq_mul]
    rw [h, Nat.cast_mul]
  have hdp : (P.d : ℝ) ≤ (p : ℝ) := by
    have h : P.A.card ≤ p := by
      refine (card_le_univ _).trans ?_
      rw [Fintype.card_units, ZMod.card]
      omega
    exact_mod_cast h
  have hxp : (X.card : ℝ) ≤ (p : ℝ) := by
    have h : X.card ≤ p := by
      refine (card_le_univ _).trans ?_
      rw [ZMod.card]
    exact_mod_cast h
  have hd : ε * (p : ℝ) < (P.d : ℝ) := by
    by_contra h
    push_neg at h
    have h1 : (P.d : ℝ) * (X.card : ℝ) ≤ ε * (p : ℝ) * (p : ℝ) :=
      mul_le_mul h hxp hx0 (by positivity)
    have h2 : ε * (p : ℝ) * (p : ℝ) = ε * (p : ℝ) ^ 2 := by ring
    rw [← hm, h2] at h1
    exact absurd hcon (not_lt.mpr h1)
  have hx : ε * (p : ℝ) < (X.card : ℝ) := by
    by_contra h
    push_neg at h
    have h1 : (P.d : ℝ) * (X.card : ℝ) ≤ (p : ℝ) * (ε * (p : ℝ)) :=
      mul_le_mul hdp h hx0 hp0.le
    have h2 : (p : ℝ) * (ε * (p : ℝ)) = ε * (p : ℝ) ^ 2 := by ring
    rw [← hm, h2] at h1
    exact absurd hcon (not_lt.mpr h1)
  have hx2 : (2 : ℝ) < (X.card : ℝ) := by linarith only [hx, t1]
  have hX2 : 2 < X.card := by exact_mod_cast hx2
  have hXpos : 0 < X.card - 1 := by omega
  -- the line occupancy, from Roth's theorem
  set r : ℕ := rothNumberNat (p - 1) with hr
  set L : ℕ := (p - 1) * r / (X.card - 1) with hL
  have hLine : ∀ u v : ZMod p,
      (P.A.filter fun a : (ZMod p)ˣ => P.b a = u * (a : ZMod p) + v).card ≤ L := by
    intro u v
    have h := pencil_le_rothNumberNat hB hX u v
    rw [ZMod.card] at h
    exact (Nat.le_div_iff_mul_le hXpos).mpr h
  have hrle : (r : ℝ) ≤ σ * ε / 2 * (p : ℝ) := by
    have h := hN0 (p - 1) hpN
    rw [Real.norm_natCast, Real.norm_natCast] at h
    have h1 : ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.sub_le p 1
    exact h.trans (mul_le_mul_of_nonneg_left h1 hη.le)
  have hLle : (L : ℝ) ≤ σ * (p : ℝ) := by
    have h1 : (L : ℝ) * ((X.card : ℝ) - 1) ≤ (p : ℝ) * (r : ℝ) := by
      have h2 : L * (X.card - 1) ≤ p * r :=
        (Nat.div_mul_le_self _ _).trans (Nat.mul_le_mul_right _ (Nat.sub_le p 1))
      have h3 : ((L * (X.card - 1) : ℕ) : ℝ) ≤ ((p * r : ℕ) : ℝ) := by exact_mod_cast h2
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one] at h3
      exact h3
    have h2 : (p : ℝ) * (r : ℝ) ≤ (p : ℝ) * (σ * ε / 2 * (p : ℝ)) :=
      mul_le_mul_of_nonneg_left hrle hp0.le
    have h3 : (0 : ℝ) < (X.card : ℝ) - 1 := by linarith only [hx2]
    have h4 : ε * (p : ℝ) / 2 ≤ (X.card : ℝ) - 1 := by linarith only [hx, t1]
    have h5 : σ * (p : ℝ) * (ε * (p : ℝ) / 2) ≤ σ * (p : ℝ) * ((X.card : ℝ) - 1) :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    refine le_of_mul_le_mul_right ?_ h3
    calc (L : ℝ) * ((X.card : ℝ) - 1) ≤ (p : ℝ) * (r : ℝ) := h1
      _ ≤ (p : ℝ) * (σ * ε / 2 * (p : ℝ)) := h2
      _ = σ * (p : ℝ) * (ε * (p : ℝ) / 2) := by ring
      _ ≤ σ * (p : ℝ) * ((X.card : ℝ) - 1) := h5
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
  have hmaster := master_inequality hB (fun a ha => (hX a ha).le)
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
  have hR : P.R X = 0 := by
    unfold Palette.R
    exact sum_eq_zero fun a ha => by rw [hX a ha, sub_self]
  rw [ZMod.card, hR, mul_zero, add_zero] at hmaster
  -- the contradiction
  have hm0 : 0 < (P.m : ℝ) := lt_of_le_of_lt (by positivity) hcon
  have hlm : 0 ≤ θ * (p : ℝ) * (P.m : ℝ) ^ 2 := mul_nonneg hlam0 (by positivity)
  have hdm : (P.d : ℝ) * (P.m : ℝ) ≤ (p : ℝ) ^ 2 * (1 + θ * (p : ℝ)) := by
    refine le_of_mul_le_mul_right ?_ hm0
    calc (P.d : ℝ) * (P.m : ℝ) * (P.m : ℝ)
        = ((P.d : ℝ) + θ * (p : ℝ)) * (P.m : ℝ) ^ 2 - θ * (p : ℝ) * (P.m : ℝ) ^ 2 := by ring
      _ ≤ (p : ℝ) ^ 2 * ((1 + θ * (p : ℝ)) * (P.m : ℝ)) - 0 := sub_le_sub hmaster hlm
      _ = (p : ℝ) ^ 2 * (1 + θ * (p : ℝ)) * (P.m : ℝ) := by ring
  have hlow : ε * (p : ℝ) * (ε * (p : ℝ) ^ 2) < (P.d : ℝ) * (P.m : ℝ) :=
    mul_lt_mul'' hd hcon (by positivity) (by positivity)
  have hp2 : (p : ℝ) ^ 2 ≤ ε ^ 2 / 4 * (p : ℝ) ^ 3 := by
    have h1 : 4 * (p : ℝ) ^ 2 ≤ (p : ℝ) * ε ^ 2 * (p : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right t2 (by positivity)
    have h2 : (p : ℝ) * ε ^ 2 * (p : ℝ) ^ 2 = 4 * (ε ^ 2 / 4 * (p : ℝ) ^ 3) := by ring
    linarith only [h1, h2]
  have hpos : 0 < ε ^ 2 * (p : ℝ) ^ 3 := by positivity
  have hexp : (p : ℝ) ^ 2 * (1 + θ * (p : ℝ)) = (p : ℝ) ^ 2 + ε ^ 2 / 4 * (p : ℝ) ^ 3 := by
    rw [hθ]
    ring
  have hlow' : ε * (p : ℝ) * (ε * (p : ℝ) ^ 2) = ε ^ 2 * (p : ℝ) ^ 3 := by ring
  rw [hexp] at hdm
  rw [hlow'] at hlow
  linarith only [hlow, hdm, hp2, hpos]

end PolySupp
