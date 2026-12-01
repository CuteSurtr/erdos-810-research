import PolySupp.CommonQualitative

/-!
# An explicit rate for exact common support

The first estimate in (Q) of the companion note (Section 8): for exact common support and arbitrary
intercepts, `m ≤ C p² (p ^ (-1 / 11) + (r₃(p - 1) / p) ^ (1 / 6))`, with `C = 128 (C₀ + 1)`.  The
published affine energy bound (with constant `C₀`) and Weil's bound for Kloosterman sums modulo `p`
enter as explicit hypotheses and are not proved here.
-/

set_option autoImplicit false

open Finset

namespace PolySupp

/-- The numerical part of the rate. -/
theorem rate_terms {p d x L F C₀ C ρ a f s : ℝ} (hp : 1 ≤ p) (hC₀ : 0 ≤ C₀)
    (hC : C = 128 * (C₀ + 1)) (ha0 : 0 < a) (ha1 : a ≤ 1) (ha : a ^ 11 * p = 1) (hf0 : 0 ≤ f)
    (hf : f ^ 6 = F) (hρ : C * (a + f) ≤ ρ) (hd : ρ * p ≤ d) (hdx : d * x = ρ * p ^ 2)
    (hL : L * x ≤ 2 * p ^ 2 * F) (hs : s ^ 2 = d ^ 5) :
    C₀ * p * s ≤ ρ ^ 4 * d ^ 4 / 64 ∧ (C₀ + 1) * p * L * d ^ 2 ≤ ρ ^ 4 * d ^ 4 / 64 ∧
      p * d ^ 2 ≤ ρ ^ 4 * d ^ 4 / 64 ∧ 2 * √p * d ^ 3 ≤ ρ ^ 4 * d ^ 4 / 64 ∧
      2 * p ^ 2 < d * (ρ * p ^ 2) := by
  have hp0 : 0 < p := by linarith only [hp]
  have hC128 : 128 ≤ C := by linarith only [hC, hC₀]
  have hC1 : 1 ≤ C := by linarith only [hC128]
  have hC0 : 0 ≤ C := by linarith only [hC1]
  have hCC : 64 * C₀ ≤ C := by linarith only [hC, hC₀]
  have hρa : C * a ≤ ρ := by
    have h1 : 0 ≤ C * f := mul_nonneg hC0 hf0
    linarith only [hρ, h1]
  have hρf : C * f ≤ ρ := by
    have h1 : 0 ≤ C * a := mul_nonneg hC0 ha0.le
    linarith only [hρ, h1]
  have hρ0 : 0 < ρ := lt_of_lt_of_le (mul_pos (by linarith only [hC1]) ha0) hρa
  have hd0 : 0 < d := lt_of_lt_of_le (mul_pos hρ0 hp0) hd
  have hpow : ∀ k : ℕ, k ≤ 11 → C ^ k ≤ ρ ^ k * p := by
    intro k hk
    have h1 : a ^ 11 ≤ a ^ k := pow_le_pow_of_le_one ha0.le ha1 hk
    have h2 : (C * a) ^ k ≤ ρ ^ k := pow_le_pow_left₀ (mul_nonneg hC0 ha0.le) hρa k
    calc C ^ k = C ^ k * (a ^ 11 * p) := by rw [ha, mul_one]
      _ ≤ C ^ k * (a ^ k * p) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hp0.le) (pow_nonneg hC0 k)
      _ = (C * a) ^ k * p := by rw [mul_pow]; ring
      _ ≤ ρ ^ k * p := mul_le_mul_of_nonneg_right h2 hp0.le
  have hC2 : (128 : ℝ) ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (by norm_num) hC128 2
  have hmono : ∀ k : ℕ, 2 ≤ k → C ^ 2 ≤ C ^ k := fun k hk => pow_le_pow_right₀ hC1 hk
  have hρ6F : C * F ≤ ρ ^ 6 := by
    have h1 : C ≤ C ^ 6 := le_self_pow₀ hC1 (by norm_num)
    have h2 : (C * f) ^ 6 ≤ ρ ^ 6 := pow_le_pow_left₀ (mul_nonneg hC0 hf0) hρf 6
    have h3 : 0 ≤ f ^ 6 := pow_nonneg hf0 6
    calc C * F = C * f ^ 6 := by rw [hf]
      _ ≤ C ^ 6 * f ^ 6 := mul_le_mul_of_nonneg_right h1 h3
      _ = (C * f) ^ 6 := by rw [mul_pow]
      _ ≤ ρ ^ 6 := h2
  have hρp0 : 0 ≤ ρ * p := (mul_pos hρ0 hp0).le
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (i)
    refine le_of_sq_le (by positivity) ?_
    have h1 : (ρ * p) ^ 3 ≤ d ^ 3 := pow_le_pow_left₀ hρp0 hd 3
    have h2 : C ^ 2 ≤ ρ ^ 11 * p := (hmono 11 (by norm_num)).trans (hpow 11 le_rfl)
    have h3 : (64 * C₀) ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (by positivity) hCC 2
    have h4 : (64 * C₀) ^ 2 * p ^ 2 ≤ ρ ^ 8 * d ^ 3 := by
      calc (64 * C₀) ^ 2 * p ^ 2 ≤ ρ ^ 11 * p * p ^ 2 :=
            mul_le_mul_of_nonneg_right (h3.trans h2) (by positivity)
        _ = ρ ^ 8 * (ρ * p) ^ 3 := by ring
        _ ≤ ρ ^ 8 * d ^ 3 := mul_le_mul_of_nonneg_left h1 (by positivity)
    have h5 : (64 * C₀) ^ 2 * p ^ 2 * d ^ 5 ≤ ρ ^ 8 * d ^ 3 * d ^ 5 :=
      mul_le_mul_of_nonneg_right h4 (by positivity)
    have e1 : (C₀ * p * s) ^ 2 = (64 * C₀) ^ 2 * p ^ 2 * d ^ 5 / 64 ^ 2 := by
      rw [← hs]
      ring
    have e2 : (ρ ^ 4 * d ^ 4 / 64) ^ 2 = ρ ^ 8 * d ^ 3 * d ^ 5 / 64 ^ 2 := by ring
    rw [e1, e2]
    exact div_le_div_of_nonneg_right h5 (by norm_num)
  · -- (ii)
    have h1 : L * ρ ≤ 2 * F * d := by
      have h2 : L * x * d ≤ 2 * p ^ 2 * F * d := mul_le_mul_of_nonneg_right hL hd0.le
      have h3 : L * x * d = p ^ 2 * (L * ρ) := by
        calc L * x * d = L * (d * x) := by ring
          _ = L * (ρ * p ^ 2) := by rw [hdx]
          _ = p ^ 2 * (L * ρ) := by ring
      have h4 : 2 * p ^ 2 * F * d = p ^ 2 * (2 * F * d) := by ring
      rw [h3, h4] at h2
      exact le_of_mul_le_mul_left h2 (by positivity)
    have h5 : 64 * (C₀ + 1) * p * L * ρ ≤ ρ ^ 4 * d ^ 2 * ρ := by
      have hc : 0 ≤ 64 * (C₀ + 1) * p := by positivity
      calc 64 * (C₀ + 1) * p * L * ρ = 64 * (C₀ + 1) * p * (L * ρ) := by ring
        _ ≤ 64 * (C₀ + 1) * p * (2 * F * d) := mul_le_mul_of_nonneg_left h1 hc
        _ = C * F * (p * d) := by rw [hC]; ring
        _ ≤ ρ ^ 6 * (p * d) := mul_le_mul_of_nonneg_right hρ6F (by positivity)
        _ = ρ ^ 5 * d * (ρ * p) := by ring
        _ ≤ ρ ^ 5 * d * d := mul_le_mul_of_nonneg_left hd (by positivity)
        _ = ρ ^ 4 * d ^ 2 * ρ := by ring
    have h6 : 64 * (C₀ + 1) * p * L ≤ ρ ^ 4 * d ^ 2 := le_of_mul_le_mul_right h5 hρ0
    have h7 : 64 * (C₀ + 1) * p * L * d ^ 2 ≤ ρ ^ 4 * d ^ 2 * d ^ 2 :=
      mul_le_mul_of_nonneg_right h6 (by positivity)
    have e1 : (C₀ + 1) * p * L * d ^ 2 = 64 * (C₀ + 1) * p * L * d ^ 2 / 64 := by ring
    have e2 : ρ ^ 4 * d ^ 4 / 64 = ρ ^ 4 * d ^ 2 * d ^ 2 / 64 := by ring
    rw [e1, e2]
    exact div_le_div_of_nonneg_right h7 (by norm_num)
  · -- (iii)
    have h1 : (ρ * p) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ hρp0 hd 2
    have h2 : (64 : ℝ) ≤ ρ ^ 6 * p := by
      have h3 := (hC2.trans (hmono 6 (by norm_num))).trans (hpow 6 (by norm_num))
      linarith only [h3]
    have h4 : 64 * p ≤ ρ ^ 4 * d ^ 2 := by
      calc 64 * p ≤ ρ ^ 6 * p * p := mul_le_mul_of_nonneg_right h2 hp0.le
        _ = ρ ^ 4 * (ρ * p) ^ 2 := by ring
        _ ≤ ρ ^ 4 * d ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
    have h5 : 64 * p * d ^ 2 ≤ ρ ^ 4 * d ^ 2 * d ^ 2 :=
      mul_le_mul_of_nonneg_right h4 (by positivity)
    have e1 : p * d ^ 2 = 64 * p * d ^ 2 / 64 := by ring
    have e2 : ρ ^ 4 * d ^ 4 / 64 = ρ ^ 4 * d ^ 2 * d ^ 2 / 64 := by ring
    rw [e1, e2]
    exact div_le_div_of_nonneg_right h5 (by norm_num)
  · -- (iv)
    have h1 : (ρ * p) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ hρp0 hd 2
    have h2 : (128 : ℝ) ^ 2 ≤ ρ ^ 10 * p :=
      (hC2.trans (hmono 10 (by norm_num))).trans (hpow 10 (by norm_num))
    have h3 : 128 * √p ≤ ρ ^ 4 * d := by
      refine le_of_sq_le (by positivity) ?_
      rw [mul_pow, Real.sq_sqrt hp0.le]
      calc (128 : ℝ) ^ 2 * p ≤ ρ ^ 10 * p * p := mul_le_mul_of_nonneg_right h2 hp0.le
        _ = ρ ^ 8 * (ρ * p) ^ 2 := by ring
        _ ≤ ρ ^ 8 * d ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (ρ ^ 4 * d) ^ 2 := by ring
    have h4 : 128 * √p * d ^ 3 ≤ ρ ^ 4 * d * d ^ 3 :=
      mul_le_mul_of_nonneg_right h3 (by positivity)
    have e1 : 2 * √p * d ^ 3 = 128 * √p * d ^ 3 / 64 := by ring
    have e2 : ρ ^ 4 * d ^ 4 / 64 = ρ ^ 4 * d * d ^ 3 / 64 := by ring
    rw [e1, e2]
    exact div_le_div_of_nonneg_right h4 (by norm_num)
  · -- (v)
    have h1 : (128 : ℝ) ^ 2 ≤ ρ ^ 2 * p := hC2.trans (hpow 2 (by norm_num))
    have h2 : ρ ^ 2 * p ≤ ρ * d := by
      calc ρ ^ 2 * p = ρ * (ρ * p) := by ring
        _ ≤ ρ * d := mul_le_mul_of_nonneg_left hd hρ0.le
    have h3 : (2 : ℝ) < ρ * d := by linarith only [h1, h2]
    have h4 : 2 * p ^ 2 < ρ * d * p ^ 2 := mul_lt_mul_of_pos_right h3 (by positivity)
    calc 2 * p ^ 2 < ρ * d * p ^ 2 := h4
      _ = d * (ρ * p ^ 2) := by ring

set_option maxHeartbeats 1000000 in
/-- **Rate for exact common support** (first estimate in (Q) of the companion note), from the
published affine energy bound and Weil's bound. -/
theorem common_support_rate {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (hE : AffineEnergyBound C₀)
    (p : ℕ) [Fact p.Prime] (hWeil : WeilKloosterman p) (P : Palette (ZMod p))
    (X : Finset (ZMod p)) (hX : ∀ a ∈ P.A, P.dom a = X) (hB : P.CondB) :
    (P.m : ℝ) ≤ 128 * (C₀ + 1) * (p : ℝ) ^ 2 * ((p : ℝ) ^ (-(1 : ℝ) / 11) +
      ((rothNumberNat (p - 1) : ℝ) / (p : ℝ)) ^ ((1 : ℝ) / 6)) := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith only [hp1]
  set C : ℝ := 128 * (C₀ + 1) with hC
  have hC128 : 128 ≤ C := by linarith only [hC, hC₀]
  set a : ℝ := (p : ℝ) ^ (-(1 : ℝ) / 11) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos hp0 _
  have ha1 : a ≤ 1 := by
    rw [ha]
    exact Real.rpow_le_one_of_one_le_of_nonpos hp1 (by norm_num)
  have ha11 : a ^ 11 * (p : ℝ) = 1 := by
    have h1 : a ^ 11 = (p : ℝ)⁻¹ := by
      rw [ha, ← Real.rpow_natCast ((p : ℝ) ^ (-(1 : ℝ) / 11)) 11, ← Real.rpow_mul hp0.le]
      have e : -(1 : ℝ) / 11 * ((11 : ℕ) : ℝ) = -1 := by norm_num
      rw [e, Real.rpow_neg_one]
    rw [h1, inv_mul_cancel₀ hp0.ne']
  set r : ℕ := rothNumberNat (p - 1) with hr
  set F : ℝ := (r : ℝ) / (p : ℝ) with hF
  have hF0 : 0 ≤ F := by positivity
  set f : ℝ := F ^ ((1 : ℝ) / 6) with hf
  have hf0 : 0 ≤ f := Real.rpow_nonneg hF0 _
  have hf6 : f ^ 6 = F := by
    rw [hf, ← Real.rpow_natCast (F ^ ((1 : ℝ) / 6)) 6, ← Real.rpow_mul hF0]
    norm_num
  by_contra hcon
  push_neg at hcon
  -- the density
  set ρ : ℝ := (P.m : ℝ) / (p : ℝ) ^ 2 with hρ
  have hp2 : 0 < (p : ℝ) ^ 2 := by positivity
  have hmρ : (P.m : ℝ) = ρ * (p : ℝ) ^ 2 := by
    rw [hρ, div_mul_cancel₀ _ hp2.ne']
  have hρlow : C * (a + f) ≤ ρ := by
    rw [hρ, le_div_iff₀ hp2]
    have e : C * (a + f) * (p : ℝ) ^ 2 = C * (p : ℝ) ^ 2 * (a + f) := by ring
    rw [e]
    exact hcon.le
  have hρa : C * a ≤ ρ := by
    have h1 : 0 ≤ C * f := mul_nonneg (by linarith only [hC128]) hf0
    linarith only [hρlow, h1]
  have hρ0 : 0 < ρ := lt_of_lt_of_le (mul_pos (by linarith only [hC128]) ha0) hρa
  -- sizes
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
  have hdx : (P.d : ℝ) * (X.card : ℝ) = ρ * (p : ℝ) ^ 2 := hm.symm.trans hmρ
  have hd : ρ * (p : ℝ) ≤ (P.d : ℝ) := by
    refine le_of_mul_le_mul_right ?_ hp0
    calc ρ * (p : ℝ) * (p : ℝ) = ρ * (p : ℝ) ^ 2 := by ring
      _ = (P.d : ℝ) * (X.card : ℝ) := hdx.symm
      _ ≤ (P.d : ℝ) * (p : ℝ) := mul_le_mul_of_nonneg_left hxp hd0
  have hx : ρ * (p : ℝ) ≤ (X.card : ℝ) := by
    refine le_of_mul_le_mul_left ?_ hp0
    calc (p : ℝ) * (ρ * (p : ℝ)) = ρ * (p : ℝ) ^ 2 := by ring
      _ = (P.d : ℝ) * (X.card : ℝ) := hdx.symm
      _ ≤ (p : ℝ) * (X.card : ℝ) := mul_le_mul_of_nonneg_right hdp hx0
  have hx128 : (128 : ℝ) ≤ (X.card : ℝ) := by
    have h1 : a ^ 11 ≤ a := by
      have := pow_le_pow_of_le_one ha0.le ha1 (by norm_num : 1 ≤ 11)
      rwa [pow_one] at this
    have h2 : 1 ≤ a * (p : ℝ) := by
      rw [← ha11]
      exact mul_le_mul_of_nonneg_right h1 hp0.le
    have h3 : C * (a * (p : ℝ)) ≤ ρ * (p : ℝ) := by
      have := mul_le_mul_of_nonneg_right hρa hp0.le
      calc C * (a * (p : ℝ)) = C * a * (p : ℝ) := by ring
        _ ≤ ρ * (p : ℝ) := this
    have h4 : C * 1 ≤ C * (a * (p : ℝ)) :=
      mul_le_mul_of_nonneg_left h2 (by linarith only [hC128])
    linarith only [h3, h4, hx, hC128]
  have hX2 : 2 ≤ X.card := by
    have h : (2 : ℝ) ≤ (X.card : ℝ) := by linarith only [hx128]
    exact_mod_cast h
  have hXpos : 0 < X.card - 1 := by omega
  -- the line occupancy
  set L : ℕ := (p - 1) * r / (X.card - 1) with hL
  have hLine : ∀ u v : ZMod p,
      (P.A.filter fun a : (ZMod p)ˣ => P.b a = u * (a : ZMod p) + v).card ≤ L := by
    intro u v
    have h := pencil_le_rothNumberNat hB hX u v
    rw [ZMod.card] at h
    exact (Nat.le_div_iff_mul_le hXpos).mpr h
  have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg _
  have hLx : (L : ℝ) * (X.card : ℝ) ≤ 2 * (p : ℝ) ^ 2 * F := by
    have h1 : (L : ℝ) * ((X.card : ℝ) - 1) ≤ (p : ℝ) * (r : ℝ) := by
      have h2 : L * (X.card - 1) ≤ p * r :=
        (Nat.div_mul_le_self _ _).trans (Nat.mul_le_mul_right _ (Nat.sub_le p 1))
      have h3 : ((L * (X.card - 1) : ℕ) : ℝ) ≤ ((p * r : ℕ) : ℝ) := by exact_mod_cast h2
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one] at h3
      exact h3
    have h4 : (X.card : ℝ) ≤ 2 * ((X.card : ℝ) - 1) := by linarith only [hx128]
    have h5 : (p : ℝ) * (r : ℝ) = (p : ℝ) ^ 2 * F := by
      rw [hF]
      field_simp
    calc (L : ℝ) * (X.card : ℝ) ≤ (L : ℝ) * (2 * ((X.card : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left h4 hL0
      _ = 2 * ((L : ℝ) * ((X.card : ℝ) - 1)) := by ring
      _ ≤ 2 * ((p : ℝ) * (r : ℝ)) := by linarith only [h1]
      _ = 2 * (p : ℝ) ^ 2 * F := by rw [h5]; ring
  -- the numerical inequalities
  set s : ℝ := (P.d : ℝ) ^ ((5 : ℝ) / 2) with hs
  have hs2 : s ^ 2 = (P.d : ℝ) ^ 5 := by
    rw [hs, ← Real.rpow_natCast ((P.d : ℝ) ^ ((5 : ℝ) / 2)) 2, ← Real.rpow_mul hd0]
    have e : (5 : ℝ) / 2 * ((2 : ℕ) : ℝ) = ((5 : ℕ) : ℝ) := by norm_num
    rw [e, Real.rpow_natCast]
  obtain ⟨q1, q2, q3, q4, q5⟩ := rate_terms hp1 hC₀ hC ha0 ha1 ha11 hf0 hf6 hρlow hd hdx hLx hs2
  set Q : ℝ := ρ ^ 4 * (P.d : ℝ) ^ 4 / 64 with hQ
  have hlam0 : 0 ≤ ρ * (P.d : ℝ) / 2 := by positivity
  have hlam4 : (ρ * (P.d : ℝ) / 2) ^ 4 = 4 * Q := by
    rw [hQ]
    ring
  have hEaff : ((affSet P.A P.b).card : ℝ) ≤ C₀ * (s + (L : ℝ) * (P.d : ℝ) ^ 2) := by
    have h := hE p P.A P.b L hLine
    rw [card_quotEnergy] at h
    exact h
  have hexc : ((excSet P.A P.b).card : ℝ) ≤ ((L : ℝ) + 1) * (P.d : ℝ) ^ 2 := by
    exact_mod_cast card_excSet_le P.A P.b L hLine
  have hen : ((energySet P.A).card : ℝ) ≤ (P.d : ℝ) ^ 3 := by
    exact_mod_cast card_energySet_le P.A
  have hLd : 0 ≤ (p : ℝ) * (L : ℝ) * (P.d : ℝ) ^ 2 := by positivity
  have hCLd : 0 ≤ C₀ * ((p : ℝ) * (L : ℝ) * (P.d : ℝ) ^ 2) := mul_nonneg hC₀ hLd
  have q2' : C₀ * ((p : ℝ) * (L : ℝ) * (P.d : ℝ) ^ 2) + (p : ℝ) * (L : ℝ) * (P.d : ℝ) ^ 2 ≤ Q := by
    calc C₀ * ((p : ℝ) * (L : ℝ) * (P.d : ℝ) ^ 2) + (p : ℝ) * (L : ℝ) * (P.d : ℝ) ^ 2
        = (C₀ + 1) * (p : ℝ) * (L : ℝ) * (P.d : ℝ) ^ 2 := by ring
      _ ≤ Q := q2
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  have hs1 : (1 : ℝ) ≤ √(p : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hp1
  have hK : KloostermanBound (ZMod.stdAddChar (N := p)) (2 * √(p : ℝ)) := hWeil
  have hmaster := master_inequality hB (fun a ha => (hX a ha).le)
    (ZMod.isPrimitive_stdAddChar p) hK (by linarith only [hs1]) hlam0
    (by
      rw [ZMod.card, hlam4]
      have h1 : ((p : ℝ) - 1) * ((affSet P.A P.b).card : ℝ) ≤
          (p : ℝ) * (C₀ * (s + (L : ℝ) * (P.d : ℝ) ^ 2)) :=
        mul_le_mul (by linarith only [hp0]) hEaff (Nat.cast_nonneg _) hp0.le
      have h2 : (p : ℝ) * (C₀ * (s + (L : ℝ) * (P.d : ℝ) ^ 2)) =
          C₀ * (p : ℝ) * s + C₀ * ((p : ℝ) * (L : ℝ) * (P.d : ℝ) ^ 2) := by ring
      rw [h2] at h1
      linarith only [h1, q1, q2', hLd, hQ0])
    (by
      rw [ZMod.card, hlam4]
      have h1 : (p : ℝ) * ((excSet P.A P.b).card : ℝ) ≤
          (p : ℝ) * (((L : ℝ) + 1) * (P.d : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hexc hp0.le
      have h2 : (p : ℝ) * (((L : ℝ) + 1) * (P.d : ℝ) ^ 2) =
          (p : ℝ) * (L : ℝ) * (P.d : ℝ) ^ 2 + (p : ℝ) * (P.d : ℝ) ^ 2 := by ring
      have h3 : 2 * √(p : ℝ) * ((energySet P.A).card : ℝ) ≤ 2 * √(p : ℝ) * (P.d : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_left hen (by positivity)
      rw [h2] at h1
      linarith only [h1, h3, q2', q3, q4, hCLd, hQ0])
  have hR : P.R X = 0 := by
    unfold Palette.R
    exact sum_eq_zero fun a ha => by rw [hX a ha, sub_self]
  rw [ZMod.card, hR, mul_zero, add_zero] at hmaster
  -- the contradiction
  have hm0 : 0 < (P.m : ℝ) := by
    rw [hmρ]
    exact mul_pos hρ0 hp2
  have hlm : 0 ≤ ρ * (P.d : ℝ) / 2 * (P.m : ℝ) ^ 2 := mul_nonneg hlam0 (by positivity)
  have hdm : (P.d : ℝ) * (P.m : ℝ) ≤ (p : ℝ) ^ 2 * (1 + ρ * (P.d : ℝ) / 2) := by
    refine le_of_mul_le_mul_right ?_ hm0
    calc (P.d : ℝ) * (P.m : ℝ) * (P.m : ℝ)
        = ((P.d : ℝ) + ρ * (P.d : ℝ) / 2) * (P.m : ℝ) ^ 2 -
            ρ * (P.d : ℝ) / 2 * (P.m : ℝ) ^ 2 := by ring
      _ ≤ (p : ℝ) ^ 2 * ((1 + ρ * (P.d : ℝ) / 2) * (P.m : ℝ)) - 0 := sub_le_sub hmaster hlm
      _ = (p : ℝ) ^ 2 * (1 + ρ * (P.d : ℝ) / 2) * (P.m : ℝ) := by ring
  rw [hmρ] at hdm
  have e : (p : ℝ) ^ 2 * (1 + ρ * (P.d : ℝ) / 2) =
      (p : ℝ) ^ 2 + (P.d : ℝ) * (ρ * (p : ℝ) ^ 2) / 2 := by ring
  rw [e] at hdm
  linarith only [hdm, q5]

end PolySupp
