import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # the final real arithmetic of Thm 5

Pure real-number lemma.  n = |V|, k = |K| ≤ n, e = e(G), S = S₂ = Σ d_x², Δ, t = t(G), and the two
half-model errors δ·(n+k)² (incidence graph, m = n+k vertices) and δ·n² (G itself), δ = ε/100:
  (★)  2Δ + 2t ≤ S + 2e
  (L1) S − k·2e/4 − 3n·δ(n+k)² ≤ Δ
  (L2) S − n·2e/4 − 3n·δn² ≤ 6t        (6t ≥ ordered triangles)
  (CS) (2e)² ≤ nS,   2e ≤ n·n,   εn ≥ 2
⇒ e ≤ (7/32 + ε)n².
((2/3)S₂ ≤ (7/12)ne + e + 12.5ηn³; here twice that, (4/3)S ≤ (7/6)ne + 2e + 25δn³.)
-/

set_option autoImplicit false

namespace Erdos810.F3

theorem final_arith (n k e S Δ t ε : ℝ) (hn : 0 < n) (hk0 : 0 ≤ k) (hkn : k ≤ n) (he0 : 0 ≤ e)
    (hε : 0 < ε) (hεn : 2 ≤ ε * n)
    (hstar : 2 * Δ + 2 * t ≤ S + 2 * e)
    (hL1 : S - k * (2 * e) / 4 - 3 * n * (ε / 100 * (n + k) ^ 2) ≤ Δ)
    (hL2 : S - n * (2 * e) / 4 - 3 * n * (ε / 100 * n ^ 2) ≤ 6 * t)
    (hCS : (2 * e) ^ 2 ≤ n * S) (hen : 2 * e ≤ n * n) :
    e ≤ (7 / 32 + ε) * n ^ 2 := by
  have h1 : k * (2 * e) / 4 ≤ n * (2 * e) / 4 := by
    have := mul_le_mul_of_nonneg_right hkn (by positivity : (0 : ℝ) ≤ 2 * e)
    linarith
  have h2 : (n + k) ^ 2 ≤ 4 * n ^ 2 := by nlinarith
  have h3 : 3 * n * (ε / 100 * (n + k) ^ 2) ≤ 3 * n * (ε / 100 * (4 * n ^ 2)) := by
    have hc : (0 : ℝ) ≤ 3 * n * (ε / 100) := by positivity
    have := mul_le_mul_of_nonneg_left h2 hc
    linarith
  have key : 4 / 3 * S ≤ 7 / 6 * n * e + 2 * e + 1 / 4 * ε * n ^ 3 := by linarith
  have key2 : 16 / 3 * e ^ 2 ≤ 7 / 6 * n ^ 2 * e + 2 * n * e + 1 / 4 * ε * n ^ 4 := by
    have := mul_le_mul_of_nonneg_left key hn.le
    linarith
  by_contra hcon
  have hlt : (7 / 32 + ε) * n ^ 2 < e := not_le.1 hcon
  have hA : ε * n ^ 2 ≤ e - 7 / 32 * n ^ 2 := by linarith
  have hn2 : (0 : ℝ) ≤ n ^ 2 := by positivity
  have hεn2 : (0 : ℝ) ≤ ε * n ^ 2 := by positivity
  have hB : 7 / 32 * n ^ 2 ≤ e := by linarith
  have hprod : 7 / 32 * n ^ 2 * (ε * n ^ 2) ≤ e * (e - 7 / 32 * n ^ 2) :=
    mul_le_mul hB hA (by positivity) he0
  have hne : n * (2 * e) ≤ n * (n * n) := mul_le_mul_of_nonneg_left hen hn.le
  have hεn' : 0 ≤ (ε * n - 2) * n ^ 3 := mul_nonneg (by linarith) (by positivity)
  have hn3 : 0 < n ^ 3 := by positivity
  linarith

end Erdos810.F3
