import LinearPalette

/-! # the real-arithmetic endgame of Theorem S4-A and Cor S4-A.1

Input: the polynomial inequality `13e² ≤ 3n²e + 3ne + 3nB + 3(ε/2)n⁴` (from the finite core and the
rectangle bound with θ = ε/2), `e ≤ n²/2`, `εn ≥ 1`.  Here `B` is the number of ORDERED alternating
4-edge paths, `B = 2β`.
-/

set_option autoImplicit false

namespace Erdos810.F2

/-- Theorem S4-A, real-arithmetic step: `e ≤ (3/13 + ε)n² + B/n`. -/
theorem real_L1 {n e B ε : ℝ} (hn : 0 < n) (he0 : 0 ≤ e) (he : e ≤ n ^ 2 / 2) (hB : 0 ≤ B)
    (hε : 0 < ε) (hεn : 1 ≤ ε * n)
    (h : 13 * e ^ 2 ≤ 3 * n ^ 2 * e + 3 * n * e + 3 * n * B + 3 * (ε / 2) * n ^ 4) :
    e ≤ (3 / 13 + ε) * n ^ 2 + B / n := by
  by_contra hlt
  push_neg at hlt
  have hb0 : 0 ≤ B / n := div_nonneg hB hn.le
  have hn2 : 0 < n ^ 2 := pow_pos hn 2
  have hεn2 : 0 < ε * n ^ 2 := mul_pos hε hn2
  have hR1 : 3 / 13 * n ^ 2 ≤ (3 / 13 + ε) * n ^ 2 + B / n := by linarith
  have hpos : 0 < e - ((3 / 13 + ε) * n ^ 2 + B / n) := by linarith
  have hpos2 : 0 < 13 * (e + ((3 / 13 + ε) * n ^ 2 + B / n)) - 3 * n ^ 2 := by linarith
  have key := mul_pos hpos hpos2
  have hlow : 3 / 13 * n ^ 2 * (13 * ε * n ^ 2 + 13 * (B / n)) ≤
      ((3 / 13 + ε) * n ^ 2 + B / n) * (13 * ε * n ^ 2 + 13 * (B / n)) :=
    mul_le_mul_of_nonneg_right hR1 (by linarith)
  have hbn : B / n * n = B := div_mul_cancel₀ B hn.ne'
  have hBn : n * B = n ^ 2 * (B / n) := by
    calc n * B = n * (B / n * n) := by rw [hbn]
      _ = n ^ 2 * (B / n) := by ring
  have hn3 : n ^ 3 ≤ ε * n ^ 4 := by
    have := mul_le_mul_of_nonneg_left hεn (pow_nonneg hn.le 3)
    linarith
  have hne : n * e ≤ n ^ 3 / 2 := by
    have := mul_le_mul_of_nonneg_left he hn.le
    linarith
  first
  | linarith [key, hlow, hBn, hn3, hne, h]
  | nlinarith [key, hlow, hBn, hn3, hne, h]

/-- Cor S4-A.1, real-arithmetic step: `e ≥ (1/4 − δ)n² ⇒ B/2 ≥ (1/96 − 7δ/12 − ε/2)n³`
(any real `δ`). -/
theorem real_L3 {n e B ε δ : ℝ} (hn : 0 < n) (he : e ≤ n ^ 2 / 2) (hεn : 1 ≤ ε * n)
    (h : 13 * e ^ 2 ≤ 3 * n ^ 2 * e + 3 * n * e + 3 * n * B + 3 * (ε / 2) * n ^ 4)
    (hδ : (1 / 4 - δ) * n ^ 2 ≤ e) :
    (1 / 96 - 7 / 12 * δ - ε / 2) * n ^ 3 ≤ B / 2 := by
  have h1 : n ^ 4 / 16 - 7 / 2 * δ * n ^ 4 ≤ 13 * e ^ 2 - 3 * n ^ 2 * e := by
    have hsq := sq_nonneg (e - n ^ 2 / 4)
    have hm := mul_le_mul_of_nonneg_left hδ (by positivity : (0 : ℝ) ≤ 7 / 2 * n ^ 2)
    linarith
  have h2 : n * e ≤ n ^ 3 / 2 := by
    have := mul_le_mul_of_nonneg_left he hn.le
    linarith
  have h3 : n ^ 3 ≤ ε * n ^ 4 := by
    have := mul_le_mul_of_nonneg_left hεn (pow_nonneg hn.le 3)
    linarith
  have h4 : n ^ 4 / 16 - 7 / 2 * δ * n ^ 4 - 3 * ε * n ^ 4 ≤ 3 * n * B := by linarith
  have h5 : (1 / 96 - 7 / 12 * δ - ε / 2) * n ^ 3 * (6 * n) ≤ B / 2 * (6 * n) := by linarith
  exact le_of_mul_le_mul_right h5 (by linarith)

/-- `⌈1/ε⌉ ≤ n ⇒ 1 ≤ εn`. -/
theorem one_le_eps_mul {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : ⌈1 / ε⌉₊ ≤ n) : 1 ≤ ε * n := by
  have h1 : 1 / ε ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  rw [div_le_iff₀ hε] at h1
  linarith

end Erdos810.F2
