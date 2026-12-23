import F2Count
import F2Class
import F2Path
import F2Real

/-! # Theorem S4-A, Cor S4-A.1 and Cor 6.1

`altPaths C` is the set of ORDERED alternating 4-edge paths `(y₀,…,y₄)`: five distinct vertices
with `χ(y₀y₁) = χ(y₂y₃) ≠ χ(y₁y₂) = χ(y₃y₄)`.  Every undirected path is counted twice, so
`|altPaths C| = 2β` (proved in `F2Once.card_altPaths_eq`), and `|altPaths C| / n = 2β / n`.
-/

set_option autoImplicit false

open SimpleGraph Finset Filter

namespace Erdos810.F2

noncomputable section
open Classical

section Core

variable {V K : Type*} [Fintype V] [Fintype K] {G : SimpleGraph V}

/-- The finite core (proper + rainbow), all counts ordered:
`8 Σ_x d_x² ≤ 12 Σ_c e(S_c, V∖S_c) + 12 |altPaths| + Σ_c s_c² + 12 e`. -/
theorem core {C : G.EdgeLabeling K} (hp : ProperAtVertices C)
    (hr : C.IsRainbowFor (cycleGraph 4)) :
    8 * ∑ x, G.degree x ^ 2 ≤
      12 * ∑ c, (rectangle G (colorSupport C c) (outside (colorSupport C c))).card +
        12 * (altPaths C).card + ∑ c, (colorSupport C c).card ^ 2 + 12 * G.edgeSet.ncard := by
  have h1 := card_TT G
  have h2 := card_TT_split C
  have h3 := card_sigma_identity C
  have h4 := card_ME_le C
  have h5 := card_MM_split C
  have h6 := card_MN_eq hp
  have h7 := four_QG_le hp hr
  have h8 := card_QQ hp
  have h9 := sum_support_card C hp
  have h10 := sum_degree_ncard G
  have h11 := card_OO_eq hp
  have h12 := card_OC C
  have h13 := card_WW_le hp hr
  omega

/-- `Σ_c s_c (n − s_c) + Σ_c s_c² = n Σ_c s_c`. -/
theorem sum_support_outside (C : G.EdgeLabeling K) :
    ∑ c, (colorSupport C c).card * (outside (colorSupport C c)).card +
      ∑ c, (colorSupport C c).card ^ 2 = Fintype.card V * ∑ c, (colorSupport C c).card := by
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← card_outside (colorSupport C c)]
  ring

end Core

/-- `e(G) ≤ n²/2`. -/
theorem ncard_le_half_sq {n : ℕ} (G : SimpleGraph (Fin n)) :
    (G.edgeSet.ncard : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
  have h1 := ncard_edgeSet_le_choose_two G
  rw [Fintype.card_fin, Nat.choose_two_right] at h1
  have h2 : 2 * (n * (n - 1) / 2) ≤ n * (n - 1) := Nat.mul_div_le _ _
  have h3 : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left _ (Nat.sub_le n 1)
  have h4 : 2 * G.edgeSet.ncard ≤ n * n := by omega
  have h5 : (2 * G.edgeSet.ncard : ℝ) ≤ n * n := by exact_mod_cast h4
  linarith

/-- Polynomial form (§3, `t` eliminated), for proper rainbow colourings with `q ≤ n` colours:
`13 e² ≤ 3n² e + 3n e + 3n |altPaths| + 3θ n⁴`. -/
theorem poly_bound (θ : ℝ) (hθ : 0 < θ) :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, q ≤ n → ∀ (G : SimpleGraph (Fin n)) (C : G.EdgeLabeling (Fin q)),
      ProperAtVertices C → C.IsRainbowFor (cycleGraph 4) →
      13 * (G.edgeSet.ncard : ℝ) ^ 2 ≤ 3 * (n : ℝ) ^ 2 * G.edgeSet.ncard +
        3 * (n : ℝ) * G.edgeSet.ncard + 3 * (n : ℝ) * (altPaths C).card + 3 * θ * (n : ℝ) ^ 4 := by
  filter_upwards [Erdos810.RowAverage.linear_palette_rectangles 1 one_pos θ hθ] with n hn
  intro q hq G C hp hr
  have hLP := hn q (by omega) G C hr
  -- ℕ facts
  have hcore := core hp hr
  have hcs1 := cs_degrees G
  have hcs2 := cs_colors C
  rw [Fintype.card_fin] at hcs1 hcs2
  have hD := sum_degree_ncard G
  have h9 := sum_support_card C hp
  have hP := sum_support_outside C
  rw [Fintype.card_fin] at hP
  -- the rectangle bound, summed over colours
  have hrect : ((∑ c, (rectangle G (colorSupport C c) (outside (colorSupport C c))).card : ℕ) : ℝ) ≤
      ((∑ c, (colorSupport C c).card * (outside (colorSupport C c)).card : ℕ) : ℝ) / 2 +
        q * (θ * (n : ℝ) ^ 2) := by
    push_cast
    calc ∑ c, ((rectangle G (colorSupport C c) (outside (colorSupport C c))).card : ℝ)
        ≤ ∑ c, (((colorSupport C c).card : ℝ) * ((outside (colorSupport C c)).card : ℝ) / 2 +
            θ * (n : ℝ) ^ 2) := Finset.sum_le_sum fun c _ ↦ hLP _ _
      _ = (∑ c, ((colorSupport C c).card : ℝ) * ((outside (colorSupport C c)).card : ℝ)) / 2 +
            q * (θ * (n : ℝ) ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_div, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
  -- generalise the sums
  generalize ∑ x, G.degree x ^ 2 = S2 at hcore hcs1
  generalize ∑ x, G.degree x = D at hcs1 hD h9
  generalize ∑ c, (colorSupport C c).card ^ 2 = Q2 at hcore hcs2 hP
  generalize ∑ c, (colorSupport C c).card = S at hcs2 h9 hP
  generalize ∑ c, (rectangle G (colorSupport C c) (outside (colorSupport C c))).card = R
    at hcore hrect
  generalize ∑ c, (colorSupport C c).card * (outside (colorSupport C c)).card = P at hP hrect
  generalize (altPaths C).card = B at hcore ⊢
  generalize G.edgeSet.ncard = e at hcore hD ⊢
  -- cast to ℝ
  have c1 : 8 * (S2 : ℝ) ≤ 12 * R + 12 * B + Q2 + 12 * e := by exact_mod_cast hcore
  have c2 : (D : ℝ) ^ 2 ≤ n * S2 := by exact_mod_cast hcs1
  have c3 : (S : ℝ) ^ 2 ≤ q * Q2 := by exact_mod_cast hcs2
  have c4 : (D : ℝ) = 2 * e := by exact_mod_cast hD
  have c5 : (S : ℝ) = D := by exact_mod_cast h9
  have c6 : (P : ℝ) + Q2 = n * S := by exact_mod_cast hP
  have c8 : (q : ℝ) ≤ n := by exact_mod_cast hq
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hQ0 : (0 : ℝ) ≤ Q2 := Nat.cast_nonneg Q2
  rw [c5, c4] at c3
  rw [c5, c4] at c6
  rw [c4] at c2
  have p1 := mul_le_mul_of_nonneg_left c1 hn0
  have p2 := mul_le_mul_of_nonneg_left hrect hn0
  have p3 : (q : ℝ) * (θ * (n : ℝ) ^ 2) * n ≤ n * (θ * (n : ℝ) ^ 2) * n :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c8 (mul_nonneg hθ.le (sq_nonneg _))) hn0
  have p4 : (n : ℝ) * (P + Q2) = n * (n * (2 * e)) := by rw [c6]
  have p5 : (q : ℝ) * Q2 ≤ n * Q2 := mul_le_mul_of_nonneg_right c8 hQ0
  first
  | linarith [p1, p2, p3, p4, p5, c2, c3]
  | nlinarith [p1, p2, p3, p4, p5, c2, c3]

/-- **Theorem S4-A** (ordered form).  For every `ε > 0`, for all large `n`, every proper
`C₄`-rainbow colouring of a graph on `Fin n` with `q ≤ n` colours satisfies
`e ≤ (3/13 + ε) n² + |altPaths C| / n`  (`|altPaths C| = 2β`). -/
theorem theorem_S4A (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, q ≤ n → ∀ (G : SimpleGraph (Fin n)) (C : G.EdgeLabeling (Fin q)),
      ProperAtVertices C → C.IsRainbowFor (cycleGraph 4) →
      (G.edgeSet.ncard : ℝ) ≤ (3 / 13 + ε) * (n : ℝ) ^ 2 + ((altPaths C).card : ℝ) / n := by
  filter_upwards [poly_bound (ε / 2) (half_pos hε), eventually_ge_atTop (⌈1 / ε⌉₊ + 1)]
    with n hpoly hn
  intro q hq G C hp hr
  have h := hpoly q hq G C hp hr
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hεn := one_le_eps_mul hε (show ⌈1 / ε⌉₊ ≤ n by omega)
  exact real_L1 hn0 (Nat.cast_nonneg _) (ncard_le_half_sq G) (Nat.cast_nonneg _) hε hεn h

/-- **Cor S4-A.1** (ordered form).  `e ≥ (1/4 − δ) n² ⇒ |altPaths C|/2 ≥ (1/96 − 7δ/12 − ε) n³`,
for every real `δ`. -/
theorem cor_S4A1 (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, q ≤ n → ∀ (G : SimpleGraph (Fin n)) (C : G.EdgeLabeling (Fin q)),
      ProperAtVertices C → C.IsRainbowFor (cycleGraph 4) →
      ∀ δ : ℝ, (1 / 4 - δ) * (n : ℝ) ^ 2 ≤ G.edgeSet.ncard →
        (1 / 96 - 7 / 12 * δ - ε) * (n : ℝ) ^ 3 ≤ ((altPaths C).card : ℝ) / 2 := by
  filter_upwards [poly_bound (ε / 2) (half_pos hε), eventually_ge_atTop (⌈1 / ε⌉₊ + 1)]
    with n hpoly hn
  intro q hq G C hp hr δ hδ
  have h := hpoly q hq G C hp hr
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hεn := one_le_eps_mul hε (show ⌈1 / ε⌉₊ ≤ n by omega)
  have h3 := real_L3 hn0 (ncard_le_half_sq G) hεn h hδ
  have h4 : 0 ≤ ε / 2 * (n : ℝ) ^ 3 := mul_nonneg (half_pos hε).le (pow_nonneg (Nat.cast_nonneg n) 3)
  linarith

/-- **Cor 6.1** (ordered form): the same bound for an ARBITRARY (not necessarily proper)
`C₄`-rainbow colouring, with `altPaths C` the alternating paths of `C` itself. -/
theorem cor_6_1 (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, q ≤ n → ∀ (G : SimpleGraph (Fin n)) (C : G.EdgeLabeling (Fin q)),
      C.IsRainbowFor (cycleGraph 4) →
      (G.edgeSet.ncard : ℝ) ≤ (3 / 13 + ε) * (n : ℝ) ^ 2 + ((altPaths C).card : ℝ) / n := by
  filter_upwards [theorem_S4A (ε / 2) (half_pos hε),
    proper_subgraph_sparse_loss (ε / 2) (half_pos hε)] with n h1 h2
  intro q hq G C hr
  obtain ⟨F, hFG, hp, hrF, hcount⟩ := h2 (Fin q) G C hr
  have hF := h1 q hq F (C.pullback (Hom.ofLE hFG)) hp hrF
  have hmono : ((altPaths (C.pullback (Hom.ofLE hFG))).card : ℝ) ≤ (altPaths C).card := by
    exact_mod_cast Finset.card_le_card (altPaths_mono hFG C)
  have hdiv : ((altPaths (C.pullback (Hom.ofLE hFG))).card : ℝ) / n ≤
      ((altPaths C).card : ℝ) / n := by
    gcongr
  linarith

/-- **Cor 6.1, second part** (ordered form): for an arbitrary `C₄`-rainbow colouring,
`e ≥ (1/4 − δ) n² ⇒ |altPaths C|/2 ≥ (1/96 − 7δ/12 − ε) n³`. -/
theorem cor_6_1_count (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, q ≤ n → ∀ (G : SimpleGraph (Fin n)) (C : G.EdgeLabeling (Fin q)),
      C.IsRainbowFor (cycleGraph 4) →
      ∀ δ : ℝ, (1 / 4 - δ) * (n : ℝ) ^ 2 ≤ G.edgeSet.ncard →
        (1 / 96 - 7 / 12 * δ - ε) * (n : ℝ) ^ 3 ≤ ((altPaths C).card : ℝ) / 2 := by
  filter_upwards [cor_S4A1 (ε / 2) (half_pos hε),
    proper_subgraph_sparse_loss (ε / 4) (by linarith)] with n h1 h2
  intro q hq G C hr δ hδ
  obtain ⟨F, hFG, hp, hrF, hcount⟩ := h2 (Fin q) G C hr
  have hF := h1 q hq F (C.pullback (Hom.ofLE hFG)) hp hrF (δ + ε / 4) (by linarith)
  have hmono : ((altPaths (C.pullback (Hom.ofLE hFG))).card : ℝ) ≤ (altPaths C).card := by
    exact_mod_cast Finset.card_le_card (altPaths_mono hFG C)
  have h4 : 0 ≤ ε * (n : ℝ) ^ 3 := mul_nonneg hε.le (pow_nonneg (Nat.cast_nonneg n) 3)
  linarith

end

end Erdos810.F2
