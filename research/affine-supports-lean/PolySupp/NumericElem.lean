import PolySupp.Numeric

/-!
# The numerical end of the elementary argument

Here `λ ^ 4 = K q d² + d³ + Z` with `Z ^ 4 = c q³ d¹¹`.
-/

set_option autoImplicit false

namespace PolySupp

/-- A nonnegative number whose fourth power is at most `x` is at most `x ^ (1 / 4)`. -/
theorem le_rpow_quarter {a x : ℝ} (ha : 0 ≤ a) (h : a ^ 4 ≤ x) : a ≤ x ^ ((1 : ℝ) / 4) := by
  have hx : 0 ≤ x := le_trans (by positivity) h
  refine (pow_le_pow_iff_left₀ ha (Real.rpow_nonneg hx _) (by norm_num : (4 : ℕ) ≠ 0)).mp ?_
  rw [rpow_quarter_pow hx]
  exact h

theorem rpow_pow_four {q : ℝ} (hq : 0 ≤ q) (s : ℝ) : (q ^ s) ^ 4 = q ^ (s * 4) := by
  rw [← Real.rpow_natCast (q ^ s) 4, ← Real.rpow_mul hq]
  norm_num

/-- The optimization in the size of the palette for the elementary argument. -/
theorem final_numeric_elem {q m d R K c lam Z : ℝ} (hq : 1 ≤ q) (hR : 0 ≤ R)
    (hK : 0 ≤ K) (hc : 0 ≤ c) (hmd : m ≤ d * q) (hlam0 : 0 ≤ lam) (hZ0 : 0 ≤ Z)
    (hZ : Z ^ 4 = c * q ^ 3 * d ^ 11) (hlam : lam ^ 4 = K * q * d ^ 2 + d ^ 3 + Z)
    (h11 : d * m ^ 2 ≤ q ^ 2 * ((1 + lam) * m + 2 * d * R)) :
    m ≤ (1 + (K + 1 + c ^ ((1 : ℝ) / 4)) ^ ((1 : ℝ) / 4)) * q ^ ((40 : ℝ) / 21) +
      √2 * q * √R := by
  have hq0 : 0 < q := by linarith
  have hc4 : 0 ≤ c ^ ((1 : ℝ) / 4) := Real.rpow_nonneg hc _
  have hKc : 0 ≤ K + 1 + c ^ ((1 : ℝ) / 4) := by linarith
  have hC : 0 ≤ (K + 1 + c ^ ((1 : ℝ) / 4)) ^ ((1 : ℝ) / 4) := Real.rpow_nonneg hKc _
  have hP : 0 ≤ q ^ ((40 : ℝ) / 21) := Real.rpow_nonneg hq0.le _
  have hs0 : 0 ≤ √2 * q * √R := by positivity
  by_cases hsmall : d ≤ q ^ ((19 : ℝ) / 21)
  · have h1 : m ≤ q ^ ((40 : ℝ) / 21) := by
      calc m ≤ d * q := hmd
        _ ≤ q ^ ((19 : ℝ) / 21) * q := mul_le_mul_of_nonneg_right hsmall hq0.le
        _ = q ^ ((19 : ℝ) / 21) * q ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = q ^ ((40 : ℝ) / 21) := by
            rw [← Real.rpow_add hq0]
            norm_num
    have h2 : 0 ≤ (K + 1 + c ^ ((1 : ℝ) / 4)) ^ ((1 : ℝ) / 4) * q ^ ((40 : ℝ) / 21) :=
      mul_nonneg hC hP
    nlinarith
  · push_neg at hsmall
    set D0 : ℝ := q ^ ((19 : ℝ) / 21) with hD0
    have hD0pos : 0 < D0 := Real.rpow_pos_of_pos hq0 _
    have hdpos : 0 < d := hD0pos.trans hsmall
    have hE : 0 ≤ q ^ (-(8 : ℝ) / 21) := Real.rpow_nonneg hq0.le _
    have h12 := quadratic_bound hq0.le hdpos hR hlam0 h11
    have hfirst : q ^ 2 / d ≤ q ^ ((40 : ℝ) / 21) := by
      have h1 : q ^ 2 / d ≤ q ^ 2 / D0 :=
        div_le_div_of_nonneg_left (by positivity) hD0pos hsmall.le
      have h2 : q ^ 2 / D0 = q ^ ((23 : ℝ) / 21) := by
        rw [hD0, ← Real.rpow_natCast q 2, ← Real.rpow_sub hq0]
        norm_num
      have h3 : q ^ ((23 : ℝ) / 21) ≤ q ^ ((40 : ℝ) / 21) :=
        Real.rpow_le_rpow_of_exponent_le hq (by norm_num)
      linarith
    -- the three parts of `(lam / d) ^ 4`
    have b1 : q / d ^ 2 ≤ q ^ (-(8 : ℝ) / 21) := by
      have h1 : q / d ^ 2 ≤ q / D0 ^ 2 := by
        refine div_le_div_of_nonneg_left hq0.le (by positivity) ?_
        exact pow_le_pow_left₀ hD0pos.le hsmall.le 2
      have h2 : q / D0 ^ 2 = q ^ (-(17 : ℝ) / 21) := by
        calc q / D0 ^ 2 = q ^ (1 : ℝ) / q ^ ((19 : ℝ) / 21 * ((2 : ℕ) : ℝ)) := by
              rw [Real.rpow_one, Real.rpow_mul hq0.le, Real.rpow_natCast]
          _ = q ^ (1 - (19 : ℝ) / 21 * ((2 : ℕ) : ℝ)) := (Real.rpow_sub hq0 _ _).symm
          _ = q ^ (-(17 : ℝ) / 21) := by norm_num
      have h3 : q ^ (-(17 : ℝ) / 21) ≤ q ^ (-(8 : ℝ) / 21) :=
        Real.rpow_le_rpow_of_exponent_le hq (by norm_num)
      linarith
    have b2 : 1 / d ≤ q ^ (-(8 : ℝ) / 21) := by
      have h1 : 1 / d ≤ 1 / D0 := div_le_div_of_nonneg_left zero_le_one hD0pos hsmall.le
      have h2 : 1 / D0 = q ^ (-(19 : ℝ) / 21) := by
        calc 1 / D0 = q ^ (0 : ℝ) / q ^ ((19 : ℝ) / 21) := by rw [Real.rpow_zero]
          _ = q ^ ((0 : ℝ) - 19 / 21) := (Real.rpow_sub hq0 _ _).symm
          _ = q ^ (-(19 : ℝ) / 21) := by norm_num
      have h3 : q ^ (-(19 : ℝ) / 21) ≤ q ^ (-(8 : ℝ) / 21) :=
        Real.rpow_le_rpow_of_exponent_le hq (by norm_num)
      linarith
    have b3 : Z / d ^ 4 ≤ c ^ ((1 : ℝ) / 4) * q ^ (-(8 : ℝ) / 21) := by
      have hrhs : 0 ≤ c ^ ((1 : ℝ) / 4) * q ^ (-(8 : ℝ) / 21) := mul_nonneg hc4 hE
      have hpow : (Z / d ^ 4) ^ 4 ≤ (c ^ ((1 : ℝ) / 4) * q ^ (-(8 : ℝ) / 21)) ^ 4 := by
        have e1 : (Z / d ^ 4) ^ 4 = c * (q ^ 3 / d ^ 5) := by
          rw [div_pow, hZ]
          field_ring
        have e2 : (c ^ ((1 : ℝ) / 4) * q ^ (-(8 : ℝ) / 21)) ^ 4 = c * q ^ (-(32 : ℝ) / 21) := by
          rw [mul_pow, rpow_quarter_pow hc, rpow_pow_four hq0.le]
          norm_num
        have h1 : q ^ 3 / d ^ 5 ≤ q ^ 3 / D0 ^ 5 := by
          refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
          exact pow_le_pow_left₀ hD0pos.le hsmall.le 5
        have h2 : q ^ 3 / D0 ^ 5 = q ^ (-(32 : ℝ) / 21) := by
          calc q ^ 3 / D0 ^ 5 = q ^ ((3 : ℕ) : ℝ) / q ^ ((19 : ℝ) / 21 * ((5 : ℕ) : ℝ)) := by
                rw [Real.rpow_mul hq0.le, Real.rpow_natCast, Real.rpow_natCast]
            _ = q ^ (((3 : ℕ) : ℝ) - (19 : ℝ) / 21 * ((5 : ℕ) : ℝ)) :=
                (Real.rpow_sub hq0 _ _).symm
            _ = q ^ (-(32 : ℝ) / 21) := by norm_num
        rw [e1, e2, ← h2]
        exact mul_le_mul_of_nonneg_left h1 hc
      exact (pow_le_pow_iff_left₀ (div_nonneg hZ0 (by positivity)) hrhs
        (by norm_num : (4 : ℕ) ≠ 0)).mp hpow
    have hratio : lam / d ≤
        (K + 1 + c ^ ((1 : ℝ) / 4)) ^ ((1 : ℝ) / 4) * q ^ (-(2 : ℝ) / 21) := by
      have hrhs : 0 ≤ (K + 1 + c ^ ((1 : ℝ) / 4)) ^ ((1 : ℝ) / 4) * q ^ (-(2 : ℝ) / 21) :=
        mul_nonneg hC (Real.rpow_nonneg hq0.le _)
      have hpow : (lam / d) ^ 4 ≤
          ((K + 1 + c ^ ((1 : ℝ) / 4)) ^ ((1 : ℝ) / 4) * q ^ (-(2 : ℝ) / 21)) ^ 4 := by
        have e1 : (lam / d) ^ 4 = K * (q / d ^ 2) + 1 / d + Z / d ^ 4 := by
          rw [div_pow, hlam]
          field_ring
        have e2 : ((K + 1 + c ^ ((1 : ℝ) / 4)) ^ ((1 : ℝ) / 4) * q ^ (-(2 : ℝ) / 21)) ^ 4 =
            (K + 1 + c ^ ((1 : ℝ) / 4)) * q ^ (-(8 : ℝ) / 21) := by
          rw [mul_pow, rpow_quarter_pow hKc, rpow_pow_four hq0.le]
          norm_num
        rw [e1, e2, add_mul, add_mul, one_mul]
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left b1 hK) b2) b3
      exact (pow_le_pow_iff_left₀ (div_nonneg hlam0 hdpos.le) hrhs
        (by norm_num : (4 : ℕ) ≠ 0)).mp hpow
    have hsecond : q ^ 2 * (lam / d) ≤
        (K + 1 + c ^ ((1 : ℝ) / 4)) ^ ((1 : ℝ) / 4) * q ^ ((40 : ℝ) / 21) := by
      have h1 : q ^ 2 * (lam / d) ≤
          q ^ 2 * ((K + 1 + c ^ ((1 : ℝ) / 4)) ^ ((1 : ℝ) / 4) * q ^ (-(2 : ℝ) / 21)) :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
      have h3 : q ^ 2 * q ^ (-(2 : ℝ) / 21) = q ^ ((40 : ℝ) / 21) := by
        rw [← Real.rpow_natCast q 2, ← Real.rpow_add hq0]
        norm_num
      have h2 : q ^ 2 * ((K + 1 + c ^ ((1 : ℝ) / 4)) ^ ((1 : ℝ) / 4) * q ^ (-(2 : ℝ) / 21)) =
          (K + 1 + c ^ ((1 : ℝ) / 4)) ^ ((1 : ℝ) / 4) * q ^ ((40 : ℝ) / 21) := by
        rw [← h3]
        ring
      linarith
    have hsum : q ^ 2 * (1 + lam) / d = q ^ 2 / d + q ^ 2 * (lam / d) := by
      ring
    rw [hsum] at h12
    linarith

/-- The dense case with complete support for the elementary argument: exponent `15 / 8`. -/
theorem dense_numeric_elem {q m d K c δ lam Z : ℝ} (hq : 1 ≤ q) (hδ : 0 < δ) (hd : δ * q ≤ d)
    (hK : 0 ≤ K) (hc : 0 ≤ c) (hlam0 : 0 ≤ lam) (hZ0 : 0 ≤ Z)
    (hZ : Z ^ 4 = c * q ^ 3 * d ^ 11) (hlam : lam ^ 4 = K * q * d ^ 2 + d ^ 3 + Z)
    (h11 : d * m ^ 2 ≤ q ^ 2 * ((1 + lam) * m + 2 * d * 0)) :
    m ≤ (1 / δ + (K / δ ^ 2 + 1 / δ + (c / δ ^ 5) ^ ((1 : ℝ) / 4)) ^ ((1 : ℝ) / 4)) *
      q ^ ((15 : ℝ) / 8) := by
  have hq0 : 0 < q := by linarith
  have hδq : 0 < δ * q := mul_pos hδ hq0
  have hdpos : 0 < d := lt_of_lt_of_le hδq hd
  have hcδ : 0 ≤ c / δ ^ 5 := by positivity
  have hc4 : 0 ≤ (c / δ ^ 5) ^ ((1 : ℝ) / 4) := Real.rpow_nonneg hcδ _
  have hKc : 0 ≤ K / δ ^ 2 + 1 / δ + (c / δ ^ 5) ^ ((1 : ℝ) / 4) := by
    have h1 : 0 ≤ K / δ ^ 2 + 1 / δ := by positivity
    linarith
  have hC : 0 ≤ (K / δ ^ 2 + 1 / δ + (c / δ ^ 5) ^ ((1 : ℝ) / 4)) ^ ((1 : ℝ) / 4) :=
    Real.rpow_nonneg hKc _
  have hE : 0 ≤ q ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg hq0.le _
  have h12 := quadratic_bound hq0.le hdpos le_rfl hlam0 h11
  rw [Real.sqrt_zero, mul_zero, add_zero] at h12
  have hinv : q ^ (-1 : ℝ) ≤ q ^ (-(1 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hq (by norm_num)
  have hfirst : q ^ 2 / d ≤ 1 / δ * q ^ ((15 : ℝ) / 8) := by
    have h1 : q ^ 2 / d ≤ q ^ 2 / (δ * q) :=
      div_le_div_of_nonneg_left (by positivity) hδq hd
    have h2 : q ^ 2 / (δ * q) = 1 / δ * q := by
      field_ring
    have h3 : q ≤ q ^ ((15 : ℝ) / 8) := by
      calc q = q ^ (1 : ℝ) := (Real.rpow_one q).symm
        _ ≤ q ^ ((15 : ℝ) / 8) := Real.rpow_le_rpow_of_exponent_le hq (by norm_num)
    have h4 : 1 / δ * q ≤ 1 / δ * q ^ ((15 : ℝ) / 8) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    linarith
  have b1 : q / d ^ 2 ≤ 1 / δ ^ 2 * q ^ (-(1 : ℝ) / 2) := by
    have h1 : q / d ^ 2 ≤ q / (δ * q) ^ 2 := by
      refine div_le_div_of_nonneg_left hq0.le (by positivity) ?_
      exact pow_le_pow_left₀ hδq.le hd 2
    have h2 : q / (δ * q) ^ 2 = 1 / δ ^ 2 * q ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one]
      field_ring
    have h4 : 1 / δ ^ 2 * q ^ (-1 : ℝ) ≤ 1 / δ ^ 2 * q ^ (-(1 : ℝ) / 2) :=
      mul_le_mul_of_nonneg_left hinv (by positivity)
    linarith
  have b2 : 1 / d ≤ 1 / δ * q ^ (-(1 : ℝ) / 2) := by
    have h1 : 1 / d ≤ 1 / (δ * q) := div_le_div_of_nonneg_left zero_le_one hδq hd
    have h2 : 1 / (δ * q) = 1 / δ * q ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one]
      field_ring
    have h4 : 1 / δ * q ^ (-1 : ℝ) ≤ 1 / δ * q ^ (-(1 : ℝ) / 2) :=
      mul_le_mul_of_nonneg_left hinv (by positivity)
    linarith
  have b3 : Z / d ^ 4 ≤ (c / δ ^ 5) ^ ((1 : ℝ) / 4) * q ^ (-(1 : ℝ) / 2) := by
    have hrhs : 0 ≤ (c / δ ^ 5) ^ ((1 : ℝ) / 4) * q ^ (-(1 : ℝ) / 2) := mul_nonneg hc4 hE
    have hpow : (Z / d ^ 4) ^ 4 ≤ ((c / δ ^ 5) ^ ((1 : ℝ) / 4) * q ^ (-(1 : ℝ) / 2)) ^ 4 := by
      have e1 : (Z / d ^ 4) ^ 4 = c * (q ^ 3 / d ^ 5) := by
        rw [div_pow, hZ]
        field_ring
      have e2 : ((c / δ ^ 5) ^ ((1 : ℝ) / 4) * q ^ (-(1 : ℝ) / 2)) ^ 4 =
          c / δ ^ 5 * (q ^ 2)⁻¹ := by
        rw [mul_pow, rpow_quarter_pow hcδ, rpow_pow_four hq0.le]
        have e3 : -(1 : ℝ) / 2 * 4 = -((2 : ℕ) : ℝ) := by norm_num
        rw [e3, Real.rpow_neg hq0.le, Real.rpow_natCast]
      have h1 : q ^ 3 / d ^ 5 ≤ q ^ 3 / (δ * q) ^ 5 := by
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        exact pow_le_pow_left₀ hδq.le hd 5
      have h2 : c * (q ^ 3 / (δ * q) ^ 5) = c / δ ^ 5 * (q ^ 2)⁻¹ := by
        field_ring
      rw [e1, e2, ← h2]
      exact mul_le_mul_of_nonneg_left h1 hc
    exact (pow_le_pow_iff_left₀ (div_nonneg hZ0 (by positivity)) hrhs
      (by norm_num : (4 : ℕ) ≠ 0)).mp hpow
  have hratio : lam / d ≤
      (K / δ ^ 2 + 1 / δ + (c / δ ^ 5) ^ ((1 : ℝ) / 4)) ^ ((1 : ℝ) / 4) * q ^ (-(1 : ℝ) / 8) := by
    have hrhs : 0 ≤ (K / δ ^ 2 + 1 / δ + (c / δ ^ 5) ^ ((1 : ℝ) / 4)) ^ ((1 : ℝ) / 4) *
        q ^ (-(1 : ℝ) / 8) := mul_nonneg hC (Real.rpow_nonneg hq0.le _)
    have hpow : (lam / d) ^ 4 ≤
        ((K / δ ^ 2 + 1 / δ + (c / δ ^ 5) ^ ((1 : ℝ) / 4)) ^ ((1 : ℝ) / 4) *
          q ^ (-(1 : ℝ) / 8)) ^ 4 := by
      have e1 : (lam / d) ^ 4 = K * (q / d ^ 2) + 1 / d + Z / d ^ 4 := by
        rw [div_pow, hlam]
        field_ring
      have e2 : ((K / δ ^ 2 + 1 / δ + (c / δ ^ 5) ^ ((1 : ℝ) / 4)) ^ ((1 : ℝ) / 4) *
          q ^ (-(1 : ℝ) / 8)) ^ 4 =
          (K / δ ^ 2 + 1 / δ + (c / δ ^ 5) ^ ((1 : ℝ) / 4)) * q ^ (-(1 : ℝ) / 2) := by
        rw [mul_pow, rpow_quarter_pow hKc, rpow_pow_four hq0.le]
        norm_num
      rw [e1, e2, add_mul, add_mul]
      have c1 : K * (q / d ^ 2) ≤ K / δ ^ 2 * q ^ (-(1 : ℝ) / 2) := by
        calc K * (q / d ^ 2) ≤ K * (1 / δ ^ 2 * q ^ (-(1 : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_left b1 hK
          _ = K / δ ^ 2 * q ^ (-(1 : ℝ) / 2) := by ring
      exact add_le_add (add_le_add c1 b2) b3
    exact (pow_le_pow_iff_left₀ (div_nonneg hlam0 hdpos.le) hrhs
      (by norm_num : (4 : ℕ) ≠ 0)).mp hpow
  have hsecond : q ^ 2 * (lam / d) ≤
      (K / δ ^ 2 + 1 / δ + (c / δ ^ 5) ^ ((1 : ℝ) / 4)) ^ ((1 : ℝ) / 4) * q ^ ((15 : ℝ) / 8) := by
    have h1 : q ^ 2 * (lam / d) ≤
        q ^ 2 * ((K / δ ^ 2 + 1 / δ + (c / δ ^ 5) ^ ((1 : ℝ) / 4)) ^ ((1 : ℝ) / 4) *
          q ^ (-(1 : ℝ) / 8)) := mul_le_mul_of_nonneg_left hratio (by positivity)
    have h3 : q ^ 2 * q ^ (-(1 : ℝ) / 8) = q ^ ((15 : ℝ) / 8) := by
      rw [← Real.rpow_natCast q 2, ← Real.rpow_add hq0]
      norm_num
    have h2 : q ^ 2 * ((K / δ ^ 2 + 1 / δ + (c / δ ^ 5) ^ ((1 : ℝ) / 4)) ^ ((1 : ℝ) / 4) *
        q ^ (-(1 : ℝ) / 8)) =
        (K / δ ^ 2 + 1 / δ + (c / δ ^ 5) ^ ((1 : ℝ) / 4)) ^ ((1 : ℝ) / 4) *
          q ^ ((15 : ℝ) / 8) := by
      rw [← h3]
      ring
    linarith
  have hsum : q ^ 2 * (1 + lam) / d = q ^ 2 / d + q ^ 2 * (lam / d) := by
    ring
  rw [hsum] at h12
  linarith

end PolySupp
