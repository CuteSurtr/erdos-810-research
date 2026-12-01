import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The numerical end of the argument

From `d m² ≤ q² ((1 + λ) m + 2 d R)` to an explicit bound for `m`.
-/

set_option autoImplicit false

namespace PolySupp

/-- Closes a field identity by clearing denominators. -/
macro "field_ring" : tactic =>
  `(tactic| first | ring1 | (field_simp; done) | (field_simp; ring1))

theorem rpow_quarter_pow {x : ℝ} (hx : 0 ≤ x) : (x ^ ((1 : ℝ) / 4)) ^ 4 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

/-- From inequality (11) to the first line of (12). -/
theorem quadratic_bound {q m d R lam : ℝ} (hq : 0 ≤ q) (hd : 0 < d) (hR : 0 ≤ R)
    (hl : 0 ≤ lam) (h : d * m ^ 2 ≤ q ^ 2 * ((1 + lam) * m + 2 * d * R)) :
    m ≤ q ^ 2 * (1 + lam) / d + √2 * q * √R := by
  set B : ℝ := q ^ 2 * (1 + lam) / d with hB
  set s : ℝ := √2 * q * √R with hs
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hs2 : s ^ 2 = 2 * q ^ 2 * R := by
    rw [hs, mul_pow, mul_pow, Real.sq_sqrt hR, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h2 : m ^ 2 ≤ B * m + s ^ 2 := by
    have h3 : d * m ^ 2 ≤ d * (B * m + s ^ 2) := by
      have e : d * (B * m + s ^ 2) = q ^ 2 * ((1 + lam) * m + 2 * d * R) := by
        rw [hs2, hB]
        field_ring
      rw [e]
      exact h
    exact le_of_mul_le_mul_left h3 hd
  by_contra hlt
  push_neg at hlt
  have hm : 0 < m := by linarith
  have h4 : 0 < m * (m - B - s) := mul_pos hm (by linarith)
  have h5 : 0 ≤ s * (m - s) := mul_nonneg hs0 (by linarith)
  nlinarith

/-- The optimization in the size of the palette: if `λ ^ 4 = K q d² + ω q ^ w d³`, then
`m ≤ (1 + (K + ω) ^ (1 / 4)) q ^ ((9 + w) / 5) + √2 q √R`. -/
theorem final_numeric {q m d R K ω w lam : ℝ} (hq : 1 ≤ q) (hR : 0 ≤ R)
    (hK : 0 ≤ K) (hω : 0 ≤ ω) (hw1 : 1 / 6 ≤ w) (hmd : m ≤ d * q)
    (hlam0 : 0 ≤ lam) (hlam : lam ^ 4 = K * q * d ^ 2 + ω * q ^ w * d ^ 3)
    (h11 : d * m ^ 2 ≤ q ^ 2 * ((1 + lam) * m + 2 * d * R)) :
    m ≤ (1 + (K + ω) ^ ((1 : ℝ) / 4)) * q ^ ((9 + w) / 5) + √2 * q * √R := by
  have hq0 : 0 < q := by linarith
  have hC : 0 ≤ (K + ω) ^ ((1 : ℝ) / 4) := Real.rpow_nonneg (by linarith) _
  have hP : 0 ≤ q ^ ((9 + w) / 5) := Real.rpow_nonneg hq0.le _
  have hs0 : 0 ≤ √2 * q * √R := by positivity
  by_cases hsmall : d ≤ q ^ ((4 + w) / 5)
  · have h1 : m ≤ q ^ ((9 + w) / 5) := by
      calc m ≤ d * q := hmd
        _ ≤ q ^ ((4 + w) / 5) * q := mul_le_mul_of_nonneg_right hsmall hq0.le
        _ = q ^ ((4 + w) / 5) * q ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = q ^ ((9 + w) / 5) := by
            rw [← Real.rpow_add hq0]
            congr 1
            ring
    have h2 : 0 ≤ (K + ω) ^ ((1 : ℝ) / 4) * q ^ ((9 + w) / 5) := mul_nonneg hC hP
    nlinarith
  · push_neg at hsmall
    set D0 : ℝ := q ^ ((4 + w) / 5) with hD0
    have hD0pos : 0 < D0 := Real.rpow_pos_of_pos hq0 _
    have hdpos : 0 < d := hD0pos.trans hsmall
    have h12 := quadratic_bound hq0.le hdpos hR hlam0 h11
    -- the first term
    have hfirst : q ^ 2 / d ≤ q ^ ((9 + w) / 5) := by
      have h1 : q ^ 2 / d ≤ q ^ 2 / D0 :=
        div_le_div_of_nonneg_left (by positivity) hD0pos hsmall.le
      have h2 : q ^ 2 / D0 = q ^ ((6 - w) / 5) := by
        rw [hD0, ← Real.rpow_natCast q 2, ← Real.rpow_sub hq0]
        congr 1
        push_cast
        ring
      have h3 : q ^ ((6 - w) / 5) ≤ q ^ ((9 + w) / 5) :=
        Real.rpow_le_rpow_of_exponent_le hq (by linarith)
      linarith
    -- the second term
    have hratio : lam / d ≤ (K + ω) ^ ((1 : ℝ) / 4) * q ^ (-(1 - w) / 5) := by
      have hrhs : 0 ≤ (K + ω) ^ ((1 : ℝ) / 4) * q ^ (-(1 - w) / 5) :=
        mul_nonneg hC (Real.rpow_nonneg hq0.le _)
      have hpow : (lam / d) ^ 4 ≤ ((K + ω) ^ ((1 : ℝ) / 4) * q ^ (-(1 - w) / 5)) ^ 4 := by
        have e1 : (lam / d) ^ 4 = K * (q / d ^ 2) + ω * (q ^ w / d) := by
          rw [div_pow, hlam]
          generalize q ^ w = Z
          field_ring
        have e2 : ((K + ω) ^ ((1 : ℝ) / 4) * q ^ (-(1 - w) / 5)) ^ 4 =
            (K + ω) * q ^ (-4 * (1 - w) / 5) := by
          rw [mul_pow, rpow_quarter_pow (show (0 : ℝ) ≤ K + ω by linarith),
            ← Real.rpow_natCast (q ^ (-(1 - w) / 5)) 4, ← Real.rpow_mul hq0.le]
          congr 2
          push_cast
          ring
        have b1 : q / d ^ 2 ≤ q ^ (-4 * (1 - w) / 5) := by
          have h1 : q / d ^ 2 ≤ q / D0 ^ 2 := by
            refine div_le_div_of_nonneg_left hq0.le (by positivity) ?_
            exact pow_le_pow_left₀ hD0pos.le hsmall.le 2
          have h2 : q / D0 ^ 2 = q ^ (-(3 + 2 * w) / 5) := by
            calc q / D0 ^ 2 = q ^ (1 : ℝ) / q ^ ((4 + w) / 5 * ((2 : ℕ) : ℝ)) := by
                  rw [Real.rpow_one, Real.rpow_mul hq0.le, Real.rpow_natCast]
              _ = q ^ (1 - (4 + w) / 5 * ((2 : ℕ) : ℝ)) := (Real.rpow_sub hq0 _ _).symm
              _ = q ^ (-(3 + 2 * w) / 5) := by
                  congr 1
                  push_cast
                  ring
          have h3 : q ^ (-(3 + 2 * w) / 5) ≤ q ^ (-4 * (1 - w) / 5) :=
            Real.rpow_le_rpow_of_exponent_le hq (by linarith)
          linarith
        have b2 : q ^ w / d ≤ q ^ (-4 * (1 - w) / 5) := by
          have h1 : q ^ w / d ≤ q ^ w / D0 :=
            div_le_div_of_nonneg_left (Real.rpow_nonneg hq0.le _) hD0pos hsmall.le
          have h2 : q ^ w / D0 = q ^ (-4 * (1 - w) / 5) := by
            rw [hD0, ← Real.rpow_sub hq0]
            congr 1
            ring
          linarith
        rw [e1, e2, add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left b1 hK) (mul_le_mul_of_nonneg_left b2 hω)
      exact (pow_le_pow_iff_left₀ (div_nonneg hlam0 hdpos.le) hrhs (by norm_num)).mp hpow
    have hsecond : q ^ 2 * (lam / d) ≤ (K + ω) ^ ((1 : ℝ) / 4) * q ^ ((9 + w) / 5) := by
      have h1 : q ^ 2 * (lam / d) ≤
          q ^ 2 * ((K + ω) ^ ((1 : ℝ) / 4) * q ^ (-(1 - w) / 5)) :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
      have h2 : q ^ 2 * ((K + ω) ^ ((1 : ℝ) / 4) * q ^ (-(1 - w) / 5)) =
          (K + ω) ^ ((1 : ℝ) / 4) * q ^ ((9 + w) / 5) := by
        have h3 : q ^ 2 * q ^ (-(1 - w) / 5) = q ^ ((9 + w) / 5) := by
          rw [← Real.rpow_natCast q 2, ← Real.rpow_add hq0]
          congr 1
          push_cast
          ring
        rw [← h3]
        ring
      linarith
    have hsum : q ^ 2 * (1 + lam) / d = q ^ 2 / d + q ^ 2 * (lam / d) := by
      ring
    rw [hsum] at h12
    linarith

/-- The dense case with complete support: if `d ≥ δ q` and `W = 2 √q`, the exponent is `15 / 8`. -/
theorem dense_numeric {q m d K δ lam : ℝ} (hq : 1 ≤ q) (hδ : 0 < δ) (hd : δ * q ≤ d)
    (hK : 0 ≤ K) (hlam0 : 0 ≤ lam)
    (hlam : lam ^ 4 = K * q * d ^ 2 + 2 * q ^ ((1 : ℝ) / 2) * d ^ 3)
    (h11 : d * m ^ 2 ≤ q ^ 2 * ((1 + lam) * m + 2 * d * 0)) :
    m ≤ (1 / δ + (K / δ ^ 2 + 2 / δ) ^ ((1 : ℝ) / 4)) * q ^ ((15 : ℝ) / 8) := by
  have hq0 : 0 < q := by linarith
  have hdpos : 0 < d := lt_of_lt_of_le (mul_pos hδ hq0) hd
  have hCC : 0 ≤ K / δ ^ 2 + 2 / δ := by positivity
  have hC : 0 ≤ (K / δ ^ 2 + 2 / δ) ^ ((1 : ℝ) / 4) := Real.rpow_nonneg hCC _
  have h12 := quadratic_bound hq0.le hdpos le_rfl hlam0 h11
  rw [Real.sqrt_zero, mul_zero, add_zero] at h12
  have hfirst : q ^ 2 / d ≤ 1 / δ * q ^ ((15 : ℝ) / 8) := by
    have h1 : q ^ 2 / d ≤ q ^ 2 / (δ * q) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos hδ hq0) hd
    have h2 : q ^ 2 / (δ * q) = 1 / δ * q := by
      field_ring
    have h3 : q ≤ q ^ ((15 : ℝ) / 8) := by
      calc q = q ^ (1 : ℝ) := (Real.rpow_one q).symm
        _ ≤ q ^ ((15 : ℝ) / 8) := Real.rpow_le_rpow_of_exponent_le hq (by norm_num)
    have h4 : 1 / δ * q ≤ 1 / δ * q ^ ((15 : ℝ) / 8) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    linarith
  have hratio : lam / d ≤ (K / δ ^ 2 + 2 / δ) ^ ((1 : ℝ) / 4) * q ^ (-(1 : ℝ) / 8) := by
    have hrhs : 0 ≤ (K / δ ^ 2 + 2 / δ) ^ ((1 : ℝ) / 4) * q ^ (-(1 : ℝ) / 8) :=
      mul_nonneg hC (Real.rpow_nonneg hq0.le _)
    have hpow : (lam / d) ^ 4 ≤
        ((K / δ ^ 2 + 2 / δ) ^ ((1 : ℝ) / 4) * q ^ (-(1 : ℝ) / 8)) ^ 4 := by
      have e1 : (lam / d) ^ 4 = K * (q / d ^ 2) + 2 * (q ^ ((1 : ℝ) / 2) / d) := by
        rw [div_pow, hlam]
        generalize q ^ ((1 : ℝ) / 2) = Z
        field_ring
      have e2 : ((K / δ ^ 2 + 2 / δ) ^ ((1 : ℝ) / 4) * q ^ (-(1 : ℝ) / 8)) ^ 4 =
          (K / δ ^ 2 + 2 / δ) * q ^ (-(1 : ℝ) / 2) := by
        rw [mul_pow, rpow_quarter_pow hCC, ← Real.rpow_natCast (q ^ (-(1 : ℝ) / 8)) 4,
          ← Real.rpow_mul hq0.le]
        congr 2
        norm_num
      have b1 : q / d ^ 2 ≤ 1 / δ ^ 2 * q ^ (-(1 : ℝ) / 2) := by
        have h1 : q / d ^ 2 ≤ q / (δ * q) ^ 2 := by
          refine div_le_div_of_nonneg_left hq0.le (by positivity) ?_
          exact pow_le_pow_left₀ (mul_pos hδ hq0).le hd 2
        have h2 : q / (δ * q) ^ 2 = 1 / δ ^ 2 * q ^ (-1 : ℝ) := by
          rw [Real.rpow_neg_one]
          field_ring
        have h3 : q ^ (-1 : ℝ) ≤ q ^ (-(1 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_le hq (by norm_num)
        have h4 : 1 / δ ^ 2 * q ^ (-1 : ℝ) ≤ 1 / δ ^ 2 * q ^ (-(1 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
        linarith
      have b2 : q ^ ((1 : ℝ) / 2) / d ≤ 1 / δ * q ^ (-(1 : ℝ) / 2) := by
        have h1 : q ^ ((1 : ℝ) / 2) / d ≤ q ^ ((1 : ℝ) / 2) / (δ * q) :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg hq0.le _) (mul_pos hδ hq0) hd
        have h2 : q ^ ((1 : ℝ) / 2) / (δ * q) = 1 / δ * q ^ (-(1 : ℝ) / 2) := by
          have h3 : q ^ (-(1 : ℝ) / 2) = q ^ ((1 : ℝ) / 2) / q := by
            calc q ^ (-(1 : ℝ) / 2) = q ^ ((1 : ℝ) / 2 - 1) := by norm_num
              _ = q ^ ((1 : ℝ) / 2) / q ^ (1 : ℝ) := Real.rpow_sub hq0 _ _
              _ = q ^ ((1 : ℝ) / 2) / q := by rw [Real.rpow_one]
          rw [h3]
          generalize q ^ ((1 : ℝ) / 2) = Z
          field_ring
        linarith
      rw [e1, e2, add_mul]
      have c1 : K * (q / d ^ 2) ≤ K / δ ^ 2 * q ^ (-(1 : ℝ) / 2) := by
        have := mul_le_mul_of_nonneg_left b1 hK
        calc K * (q / d ^ 2) ≤ K * (1 / δ ^ 2 * q ^ (-(1 : ℝ) / 2)) := this
          _ = K / δ ^ 2 * q ^ (-(1 : ℝ) / 2) := by ring
      have c2 : 2 * (q ^ ((1 : ℝ) / 2) / d) ≤ 2 / δ * q ^ (-(1 : ℝ) / 2) := by
        have := mul_le_mul_of_nonneg_left b2 (by norm_num : (0 : ℝ) ≤ 2)
        calc 2 * (q ^ ((1 : ℝ) / 2) / d) ≤ 2 * (1 / δ * q ^ (-(1 : ℝ) / 2)) := this
          _ = 2 / δ * q ^ (-(1 : ℝ) / 2) := by ring
      exact add_le_add c1 c2
    exact (pow_le_pow_iff_left₀ (div_nonneg hlam0 hdpos.le) hrhs (by norm_num)).mp hpow
  have hsecond : q ^ 2 * (lam / d) ≤
      (K / δ ^ 2 + 2 / δ) ^ ((1 : ℝ) / 4) * q ^ ((15 : ℝ) / 8) := by
    have h1 : q ^ 2 * (lam / d) ≤
        q ^ 2 * ((K / δ ^ 2 + 2 / δ) ^ ((1 : ℝ) / 4) * q ^ (-(1 : ℝ) / 8)) :=
      mul_le_mul_of_nonneg_left hratio (by positivity)
    have h2 : q ^ 2 * ((K / δ ^ 2 + 2 / δ) ^ ((1 : ℝ) / 4) * q ^ (-(1 : ℝ) / 8)) =
        (K / δ ^ 2 + 2 / δ) ^ ((1 : ℝ) / 4) * q ^ ((15 : ℝ) / 8) := by
      have h3 : q ^ 2 * q ^ (-(1 : ℝ) / 8) = q ^ ((15 : ℝ) / 8) := by
        rw [← Real.rpow_natCast q 2, ← Real.rpow_add hq0]
        norm_num
      rw [← h3]
      ring
    linarith
  have hsum : q ^ 2 * (1 + lam) / d = q ^ 2 / d + q ^ 2 * (lam / d) := by
    ring
  rw [hsum] at h12
  linarith

end PolySupp
