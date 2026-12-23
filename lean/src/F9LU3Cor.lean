import F6LU3

/-! # the L-U3 corollaries, from F6's `LU3_used`

`LU3_used` (F6): proper, ≤ n colours used, all C4 rainbow, n ≥ N₀(ε) ⇒
h(x) := 3x² − x/2 − 1/24 ≤ 2W_E/n³ + ε, x = e/n², W_E = `(WE C).ncard` (literal).
Pure real arithmetic then gives (δ quantified after N₀, i.e. uniformly in δ):
* `LU3_W_lower`     0 ≤ δ ≤ 1/6, e ≥ (1/4 − δ)n² ⇒ W_E ≥ (1/96 − δ/2 + 3δ²/2 − ε)n³;
* `LU3_W_lower_all` every real δ, e ≥ (1/4 − δ)n² ⇒ W_E ≥ (1/96 − δ/2 − ε)n³;
* `LU3_e_upper`     e ≤ ((1+√3)/12 + (4/√3)W_E/n³ + ε)n².
Arithmetic: h(1/4 − δ) = 1/48 − δ + 3δ²; h(x) − h(y) = (x − y)(3(x + y) − 1/2);
h(x) − (1/48 − δ) = 3(x − 1/4)² + (x − (1/4 − δ)); h(x) = 3(x − r)² + (√3/2)(x − r), r = (1+√3)/12.
-/

set_option autoImplicit false

open SimpleGraph

namespace Erdos810.F9

universe u v

/-! ## Real arithmetic -/

/-- 0 ≤ δ ≤ 1/6, x ≥ 1/4 − δ, h(x) ≤ 2w + ε ⇒ w ≥ 1/96 − δ/2 + 3δ²/2 − ε (ε ≥ 0). -/
theorem cor_delta (x w δ ε : ℝ) (hε : 0 ≤ ε) (h : 3 * x ^ 2 - x / 2 - 1 / 24 ≤ 2 * w + ε)
    (hx : 1 / 4 - δ ≤ x) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 6) :
    1 / 96 - δ / 2 + 3 * δ ^ 2 / 2 - ε ≤ w := by
  have hm : 0 ≤ (x - (1 / 4 - δ)) * (3 * (x + (1 / 4 - δ)) - 1 / 2) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith [hm]

/-- Every real δ: x ≥ 1/4 − δ, h(x) ≤ 2w + ε ⇒ w ≥ 1/96 − δ/2 − ε (ε ≥ 0). -/
theorem cor_all (x w δ ε : ℝ) (hε : 0 ≤ ε) (h : 3 * x ^ 2 - x / 2 - 1 / 24 ≤ 2 * w + ε)
    (hx : 1 / 4 - δ ≤ x) :
    1 / 96 - δ / 2 - ε ≤ w := by
  nlinarith [sq_nonneg (x - 1 / 4)]

/-- s = √3 (s² = 3, s > 0), w ≥ 0, h(x) ≤ 2w + ε/2 ⇒ x ≤ (1+s)/12 + (4/s)w + ε. -/
theorem cor_upper (x w ε s : ℝ) (hs : s ^ 2 = 3) (hs0 : 0 < s) (hε : 0 < ε)
    (h : 3 * x ^ 2 - x / 2 - 1 / 24 ≤ 2 * w + ε / 2) :
    x ≤ (1 + s) / 12 + 4 / s * w + ε := by
  have hs1 : 1 ≤ s := by nlinarith
  -- h(x) = 3(x − r)² + (s/2)(x − r), r = (1+s)/12
  have hid : 3 * x ^ 2 - x / 2 - 1 / 24 =
      3 * (x - (1 + s) / 12) ^ 2 + s / 2 * (x - (1 + s) / 12) := by
    linear_combination (1 / 48 : ℝ) * hs
  have key : s * (x - (1 + s) / 12) ≤ 4 * w + ε := by
    nlinarith [sq_nonneg (x - (1 + s) / 12)]
  have hsne : s ≠ 0 := hs0.ne'
  have h4 : s * (4 / s * w) = 4 * w := by field_simp
  by_contra hcon
  have hlt : (1 + s) / 12 + 4 / s * w + ε < x := lt_of_not_ge hcon
  have hm := mul_lt_mul_of_pos_left hlt hs0
  have hεs : ε ≤ s * ε := by nlinarith
  nlinarith [hm, h4, hεs]

/-- c ≤ W/n³ ⇒ c·n³ ≤ W (n > 0). -/
theorem mul_cube_le (n W c : ℝ) (hn : 0 < n) (h : c ≤ W / n ^ 3) : c * n ^ 3 ≤ W := by
  rwa [le_div_iff₀ (by positivity)] at h

/-! ## The three corollaries of L-U3 -/

/-- **L-U3 corollary, 0 ≤ δ ≤ 1/6**: e ≥ (1/4 − δ)n² ⇒ W_E ≥ (1/96 − δ/2 + 3δ²/2 − ε)n³
(N₀ independent of δ). Hypotheses = those of F6's `LU3_used`. -/
theorem LU3_W_lower (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (V : Type u) [Fintype V] (K : Type v) (G : SimpleGraph V) (C : G.EdgeLabeling K),
      N₀ ≤ Fintype.card V → (Set.range C).ncard ≤ Fintype.card V →
      C.IsProper → C.IsRainbowFor (cycleGraph 4) →
      ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 / 6 → (1 / 4 - δ) * (Fintype.card V : ℝ) ^ 2 ≤ (G.edgeSet.ncard : ℝ) →
        (1 / 96 - δ / 2 + 3 * δ ^ 2 / 2 - ε) * (Fintype.card V : ℝ) ^ 3 ≤ ((F6.WE C).ncard : ℝ) := by
  obtain ⟨N₀, h⟩ := F6.LU3_used.{u, v} ε hε
  refine ⟨max N₀ 1, fun V _ K G C hV hq hp hr δ hδ0 hδ1 he ↦ ?_⟩
  have hn : (0 : ℝ) < Fintype.card V := by
    have : 1 ≤ Fintype.card V := le_trans (le_max_right _ _) hV
    exact_mod_cast this
  have hh := h V K G C (le_trans (le_max_left _ _) hV) hq hp hr
  have hx : 1 / 4 - δ ≤ (G.edgeSet.ncard : ℝ) / (Fintype.card V : ℝ) ^ 2 := by
    rwa [le_div_iff₀ (by positivity)]
  have h2 : 2 * ((F6.WE C).ncard : ℝ) / (Fintype.card V : ℝ) ^ 3 =
      2 * (((F6.WE C).ncard : ℝ) / (Fintype.card V : ℝ) ^ 3) := by ring
  rw [h2] at hh
  exact mul_cube_le _ _ _ hn (cor_delta _ _ δ ε hε.le hh hx hδ0 hδ1)

/-- **L-U3 corollary, every real δ**: e ≥ (1/4 − δ)n² ⇒ W_E ≥ (1/96 − δ/2 − ε)n³. -/
theorem LU3_W_lower_all (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (V : Type u) [Fintype V] (K : Type v) (G : SimpleGraph V) (C : G.EdgeLabeling K),
      N₀ ≤ Fintype.card V → (Set.range C).ncard ≤ Fintype.card V →
      C.IsProper → C.IsRainbowFor (cycleGraph 4) →
      ∀ δ : ℝ, (1 / 4 - δ) * (Fintype.card V : ℝ) ^ 2 ≤ (G.edgeSet.ncard : ℝ) →
        (1 / 96 - δ / 2 - ε) * (Fintype.card V : ℝ) ^ 3 ≤ ((F6.WE C).ncard : ℝ) := by
  obtain ⟨N₀, h⟩ := F6.LU3_used.{u, v} ε hε
  refine ⟨max N₀ 1, fun V _ K G C hV hq hp hr δ he ↦ ?_⟩
  have hn : (0 : ℝ) < Fintype.card V := by
    have : 1 ≤ Fintype.card V := le_trans (le_max_right _ _) hV
    exact_mod_cast this
  have hh := h V K G C (le_trans (le_max_left _ _) hV) hq hp hr
  have hx : 1 / 4 - δ ≤ (G.edgeSet.ncard : ℝ) / (Fintype.card V : ℝ) ^ 2 := by
    rwa [le_div_iff₀ (by positivity)]
  have h2 : 2 * ((F6.WE C).ncard : ℝ) / (Fintype.card V : ℝ) ^ 3 =
      2 * (((F6.WE C).ncard : ℝ) / (Fintype.card V : ℝ) ^ 3) := by ring
  rw [h2] at hh
  exact mul_cube_le _ _ _ hn (cor_all _ _ δ ε hε.le hh hx)

/-- **L-U3 corollary, upper bound**: e ≤ ((1+√3)/12 + (4/√3)W_E/n³ + ε)n². -/
theorem LU3_e_upper (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (V : Type u) [Fintype V] (K : Type v) (G : SimpleGraph V) (C : G.EdgeLabeling K),
      N₀ ≤ Fintype.card V → (Set.range C).ncard ≤ Fintype.card V →
      C.IsProper → C.IsRainbowFor (cycleGraph 4) →
      (G.edgeSet.ncard : ℝ) ≤ ((1 + Real.sqrt 3) / 12
        + 4 / Real.sqrt 3 * (((F6.WE C).ncard : ℝ) / (Fintype.card V : ℝ) ^ 3) + ε)
          * (Fintype.card V : ℝ) ^ 2 := by
  obtain ⟨N₀, h⟩ := F6.LU3_used.{u, v} (ε / 2) (by positivity)
  refine ⟨max N₀ 1, fun V _ K G C hV hq hp hr ↦ ?_⟩
  have hn : (0 : ℝ) < Fintype.card V := by
    have : 1 ≤ Fintype.card V := le_trans (le_max_right _ _) hV
    exact_mod_cast this
  have hh := h V K G C (le_trans (le_max_left _ _) hV) hq hp hr
  have h2 : 2 * ((F6.WE C).ncard : ℝ) / (Fintype.card V : ℝ) ^ 3 =
      2 * (((F6.WE C).ncard : ℝ) / (Fintype.card V : ℝ) ^ 3) := by ring
  rw [h2] at hh
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hx := cor_upper _ _ ε _ hs hs0 hε hh
  rwa [div_le_iff₀ (by positivity)] at hx

end Erdos810.F9
