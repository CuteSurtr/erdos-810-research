import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # the final real arithmetic of Theorem B (1/√24) and of L-U3

Pure real-number lemmas.  Notation: n = |V|, k = |K| ≤ n (palette), e = e(G),
S2c = Σ_c s_c² (s_c = |S_c| = 2k_c, so S2c = 4K₂), S2 = Σ_x d_x², E1, E2, E3 the three ±1-products,
W2 = 2W_E (ordered count), η = ε/100 the model error (δ_G = ηn², δ_I = η(n+k)²).

* `finalB`: 6·S2c ≤ n³ + 24e − E1 − 6E2 (ordered (M1) under star with Q₀, T₀, T₃ ≥ 0), Lemma R
  (E1 ≥ −14nδ_G, E2 ≥ −(4kδ_G + 2nδ_I)), Cauchy–Schwarz (2e)² ≤ k·S2c ⇒ e ≤ (s + ε)n² for any s with
  s² = 1/24 and s ≥ 1/5 (`sqrt24_facts` supplies s = (√24)⁻¹).
* `finalU`: 6·S2c + 12·S2 − 12ne ≤ n³ + 24e + 24W2 − E1 − 12E3 (ordered (M2) with Q₀, T₀, T₃ ≥ 0),
  E1 ≥ −14nδ_G, E3 ≥ −2kδ_G, (2e)² ≤ k·S2c, (2e)² ≤ n·S2 ⇒ 3x² − x/2 − 1/24 ≤ W2/n³ + ε, x = e/n².
-/

set_option autoImplicit false

namespace Erdos810.F6

theorem sqrt24_facts : ((Real.sqrt 24)⁻¹) ^ 2 = 1 / 24 ∧ 1 / 5 ≤ (Real.sqrt 24)⁻¹ := by
  have h0 : 0 ≤ Real.sqrt 24 := Real.sqrt_nonneg _
  have h1 : Real.sqrt 24 ^ 2 = 24 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 24 := by nlinarith
  have h5 : Real.sqrt 24 ≤ 5 := by nlinarith
  refine ⟨?_, ?_⟩
  · rw [inv_pow, h1]
    norm_num
  · rw [le_inv_comm₀ (by norm_num) hpos]
    linarith

theorem finalB (n k e S2c E1 E2 ε s : ℝ) (hn : 0 < n) (hkn : k ≤ n) (he0 : 0 ≤ e)
    (hε : 0 < ε) (hεn : 4 ≤ ε * n) (hs2 : s ^ 2 = 1 / 24) (hs : 1 / 5 ≤ s)
    (hid : 6 * S2c ≤ n ^ 3 + 24 * e - E1 - 6 * E2)
    (hE1 : -(14 * n * (ε / 100 * n ^ 2)) ≤ E1)
    (hE2 : -(4 * k * (ε / 100 * n ^ 2) + 2 * n * (ε / 100 * (n + k) ^ 2)) ≤ E2)
    (hk0 : 0 ≤ k) (hS : 0 ≤ S2c) (hCS : (2 * e) ^ 2 ≤ k * S2c) (hen : 2 * e ≤ n * n) :
    e ≤ (s + ε) * n ^ 2 := by
  have h2 : (n + k) ^ 2 ≤ 4 * n ^ 2 := by nlinarith
  have a1 : 4 * k * (ε / 100 * n ^ 2) ≤ 4 * n * (ε / 100 * n ^ 2) := by
    have := mul_le_mul_of_nonneg_right hkn (by positivity : (0 : ℝ) ≤ 4 * (ε / 100 * n ^ 2))
    linarith
  have a2 : 2 * n * (ε / 100 * (n + k) ^ 2) ≤ 2 * n * (ε / 100 * (4 * n ^ 2)) := by
    have hc : (0 : ℝ) ≤ 2 * n * (ε / 100) := by positivity
    have := mul_le_mul_of_nonneg_left h2 hc
    linarith
  have key : 6 * S2c ≤ n ^ 3 + 24 * e + 86 / 100 * ε * n ^ 3 := by linarith
  have hkS : k * S2c ≤ n * S2c := mul_le_mul_of_nonneg_right hkn hS
  have key2 : 24 * e ^ 2 ≤ n ^ 4 + 24 * n * e + 86 / 100 * ε * n ^ 4 := by
    have := mul_le_mul_of_nonneg_left key hn.le
    nlinarith
  have hne : n * (2 * e) ≤ n * (n * n) := mul_le_mul_of_nonneg_left hen hn.le
  have hεn' : 0 ≤ (ε * n - 4) * n ^ 3 := mul_nonneg (by linarith) (by positivity)
  have hs0 : 0 ≤ s := by linarith
  by_contra hcon
  have hlt : (s + ε) * n ^ 2 < e := not_le.1 hcon
  have hsq : ((s + ε) * n ^ 2) * ((s + ε) * n ^ 2) < e * e :=
    mul_self_lt_mul_self (mul_nonneg (by linarith) (by positivity)) hlt
  have q1 : s ^ 2 * n ^ 4 = n ^ 4 / 24 := by rw [hs2]; ring
  have q2 : 1 / 5 * ε * n ^ 4 ≤ s * ε * n ^ 4 := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs hε.le)
      (by positivity : (0 : ℝ) ≤ n ^ 4)
    linarith
  have q3 : 0 ≤ ε ^ 2 * n ^ 4 := by positivity
  nlinarith

theorem finalU (n k e S2 S2c W2 E1 E3 ε : ℝ) (hn : 0 < n) (hkn : k ≤ n) (he0 : 0 ≤ e)
    (hε : 0 < ε) (hεn : 1 ≤ ε * n)
    (hid : 6 * S2c + 12 * S2 - 12 * n * e ≤ n ^ 3 + 24 * e + 24 * W2 - E1 - 12 * E3)
    (hE1 : -(14 * n * (ε / 100 * n ^ 2)) ≤ E1)
    (hE3 : -(2 * k * (ε / 100 * n ^ 2)) ≤ E3)
    (hS : 0 ≤ S2c) (hCS : (2 * e) ^ 2 ≤ k * S2c) (hCS2 : (2 * e) ^ 2 ≤ n * S2) (hen : 2 * e ≤ n * n) :
    3 * (e / n ^ 2) ^ 2 - e / n ^ 2 / 2 - 1 / 24 ≤ W2 / n ^ 3 + ε := by
  have a1 : 2 * k * (ε / 100 * n ^ 2) ≤ 2 * n * (ε / 100 * n ^ 2) := by
    have := mul_le_mul_of_nonneg_right hkn (by positivity : (0 : ℝ) ≤ 2 * (ε / 100 * n ^ 2))
    linarith
  have key : 6 * S2c + 12 * S2 - 12 * n * e ≤ n ^ 3 + 24 * e + 24 * W2 + 38 / 100 * ε * n ^ 3 := by
    linarith
  have hkS : k * S2c ≤ n * S2c := mul_le_mul_of_nonneg_right hkn hS
  have key2 : 72 * e ^ 2 - 12 * n ^ 2 * e ≤ n ^ 4 + 24 * n * e + 24 * n * W2 + 38 / 100 * ε * n ^ 4 := by
    have := mul_le_mul_of_nonneg_left key hn.le
    nlinarith
  have hne : n * (2 * e) ≤ n * (n * n) := mul_le_mul_of_nonneg_left hen hn.le
  have hεn' : 0 ≤ (ε * n - 1) * n ^ 3 := mul_nonneg (by linarith) (by positivity)
  have key3 : 72 * e ^ 2 - 12 * n ^ 2 * e - n ^ 4 ≤ 24 * n * W2 + 24 * ε * n ^ 4 := by nlinarith
  have hn4 : (0 : ℝ) < 24 * n ^ 4 := by positivity
  have hL : 3 * (e / n ^ 2) ^ 2 - e / n ^ 2 / 2 - 1 / 24
      = (72 * e ^ 2 - 12 * n ^ 2 * e - n ^ 4) / (24 * n ^ 4) := by
    field_simp
    try ring
  have hR : W2 / n ^ 3 + ε = (24 * n * W2 + 24 * ε * n ^ 4) / (24 * n ^ 4) := by
    field_simp
    try ring
  rw [hL, hR]
  exact div_le_div_of_nonneg_right key3 hn4.le

end Erdos810.F6
