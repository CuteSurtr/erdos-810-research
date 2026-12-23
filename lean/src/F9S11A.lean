import F6M1Lit
import F9PS

/-! # S11-A′ — the transfer step of the fractional route

Abstract part (any finite `V`, `K`; no graph): with `F = 1 − 2U`, `ν = 1 − 2W`, `a = 1 − 2A`, `ν* = 1 − 2I`,
`D = A − U`, `E = I − W`, cut bounds `δD` (for `D` on V×V) and `δE` (for `E` on V×K):
* (T1) `t_fff`  : Σ F_xyF_xzF_yz ≤ Σ a_xya_yza_zx + 14|V|δD             (U symmetric)
* (T2) `t_fnu`  : Σ F_xyν_xc(1−ν_yc) ≤ 2Σ a_xyν*_xc I_yc + 2|K|δD + 12|V|δE
* (T3) `t_R`    : Σ_c(Σ_x ν_xc)² ≤ Σ_c(Σ_x ν*_xc)² + 8|V|δE
* (T4) `t_s`    : Σ_x(Σ_y a_xy)² − 8|V|δD ≤ Σ_x f̂_x²
* (T5) `t_dev`  : Σ_x|f̂_x − ĝ_x| ≤ 4δD + 4δE                          (|K| = |V|, Σ_y A_xy = Σ_c I_xc)
* `transfer_main`: K1ₙ (F9PS `K1n`, no −n²/4) + (T1)–(T5):
  2Σ_x(Σ_y a_xy)² ≤ E1 + 6E2 + Σ_c(Σ_x ν*_xc)² + 48|V|δD + 56|V|δE.
Graph part: `M1prime` (E1 + 12M* = n³ + 24e − 24K₂ − 48(P₀+t₀) for star, all-C4-rainbow colourings),
`s11A` (S₂ + K₂ + 6(P₀+t₀) ≤ ne + 3e + 6nδD + 7nδE, any W ∈ [0,½]: no +n²/32) and `s11A_lead` (+n²/32).
-/

set_option autoImplicit false

open SimpleGraph Finset

namespace Erdos810.F9

open Erdos810.F3 Erdos810.F1 Erdos810.F6 RowAverage

section Bilin

variable {Ω K : Type*} [Fintype Ω] [Fintype K]

/-- f ∈ [0,1], g ∈ [−1,1] ⇒ |Σ f g D| ≤ 2δ (signed factor on the second index). -/
theorem bilin_signedR (D : Ω → K → ℝ) (δ : ℝ)
    (hD : ∀ (A : Finset Ω) (B : Finset K), |∑ x ∈ A, ∑ c ∈ B, D x c| ≤ δ)
    (f : Ω → ℝ) (g : K → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hg0 : ∀ c, -1 ≤ g c) (hg1 : ∀ c, g c ≤ 1) :
    |∑ x, ∑ c, f x * g c * D x c| ≤ 2 * δ := by
  have hsplit : ∀ c, g c = max (g c) 0 - max (-g c) 0 := by
    intro c
    rcases le_total (g c) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  have hp : |∑ x, ∑ c, f x * max (g c) 0 * D x c| ≤ δ :=
    bilinear_abs_le D δ hD f (fun c ↦ max (g c) 0) hf0 hf1 (fun c ↦ le_max_right _ _)
      (fun c ↦ max_le (hg1 c) zero_le_one)
  have hm : |∑ x, ∑ c, f x * max (-g c) 0 * D x c| ≤ δ :=
    bilinear_abs_le D δ hD f (fun c ↦ max (-g c) 0) hf0 hf1
      (fun c ↦ le_max_right _ _) (fun c ↦ max_le (by linarith [hg0 c]) zero_le_one)
  have e : ∑ x, ∑ c, f x * g c * D x c =
      (∑ x, ∑ c, f x * max (g c) 0 * D x c) - ∑ x, ∑ c, f x * max (-g c) 0 * D x c := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun x _ ↦ ?_)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun c _ ↦ ?_)
    linear_combination (f x * D x c) * hsplit c
  rw [e, abs_le]
  have a1 := abs_le.1 hp
  have a2 := abs_le.1 hm
  constructor <;> linarith

/-- Row sums: Σ_x |Σ_c D_xc| ≤ 2δ. -/
theorem rowsum_abs_le (D : Ω → K → ℝ) (δ : ℝ)
    (hD : ∀ (A : Finset Ω) (B : Finset K), |∑ x ∈ A, ∑ c ∈ B, D x c| ≤ δ) :
    ∑ x, |∑ c, D x c| ≤ 2 * δ := by
  have h : |∑ x, ∑ c, (if 0 ≤ ∑ c, D x c then (1 : ℝ) else -1) * 1 * D x c| ≤ 2 * δ :=
    bilinear_abs_le_signed D δ hD (fun x ↦ if 0 ≤ ∑ c, D x c then (1 : ℝ) else -1) (fun _ ↦ 1)
      (fun x ↦ by split_ifs <;> norm_num)
      (fun x ↦ by split_ifs <;> norm_num)
      (fun _ ↦ zero_le_one) (fun _ ↦ le_refl _)
  have e : ∑ x, ∑ c, (if 0 ≤ ∑ c, D x c then (1 : ℝ) else -1) * 1 * D x c
      = ∑ x, |∑ c, D x c| := by
    refine Finset.sum_congr rfl (fun x _ ↦ ?_)
    rw [← Finset.mul_sum]
    split_ifs with h0
    · rw [abs_of_nonneg h0]; ring
    · rw [abs_of_neg (not_le.1 h0)]; ring
  rw [e] at h
  exact le_trans (le_abs_self _) h

end Bilin

section Transfer

variable {V K : Type*} [Fintype V] [Fintype K]

/-- (T1): Σ F_xyF_xzF_yz ≤ E1(A) + 14|V|δ, F = 1 − 2U, U symmetric (telescoping of F6 `E1_lower`). -/
theorem t_fff (A U : V → V → ℝ) (δ : ℝ) (hA0 : ∀ x y, 0 ≤ A x y) (hA1 : ∀ x y, A x y ≤ 1)
    (hU0 : ∀ x y, 0 ≤ U x y) (hU1 : ∀ x y, U x y ≤ 1 / 2) (hUs : ∀ x y, U x y = U y x)
    (hcut : ∀ (S T : Finset V), |∑ x ∈ S, ∑ y ∈ T, (A x y - U x y)| ≤ δ) :
    ∑ x, ∑ y, ∑ z, (1 - 2 * U x y) * (1 - 2 * U x z) * (1 - 2 * U y z) ≤
      ∑ x, ∑ y, ∑ z, (1 - 2 * A x y) * (1 - 2 * A y z) * (1 - 2 * A z x)
        + 14 * (Fintype.card V : ℝ) * δ := by
  have hsym : ∑ x, ∑ y, ∑ z, (1 - 2 * U x y) * (1 - 2 * U x z) * (1 - 2 * U y z)
      = ∑ x, ∑ y, ∑ z, (1 - 2 * U x y) * (1 - 2 * U y z) * (1 - 2 * U z x) :=
    Finset.sum_congr rfl (fun x _ ↦ Finset.sum_congr rfl (fun y _ ↦ Finset.sum_congr rfl
      (fun z _ ↦ by rw [hUs x z]; ring)))
  have b1 : |∑ z, ∑ x, ∑ y, (1 - 2 * U z x) * (1 - 2 * U y z) * (A x y - U x y)|
      ≤ (Fintype.card V : ℝ) * δ :=
    abs_sum_le_card_mul' _ δ (fun z ↦ bilinear_abs_le (fun x y ↦ A x y - U x y) δ hcut
      (fun x ↦ 1 - 2 * U z x) (fun y ↦ 1 - 2 * U y z) (fun x ↦ by linarith [hU1 z x])
      (fun x ↦ by linarith [hU0 z x]) (fun y ↦ by linarith [hU1 y z]) (fun y ↦ by linarith [hU0 y z]))
  have b2 : |∑ x, ∑ y, ∑ z, (1 - 2 * A x y) * (1 - 2 * U z x) * (A y z - U y z)|
      ≤ (Fintype.card V : ℝ) * (2 * δ) :=
    abs_sum_le_card_mul' _ _ (fun x ↦ bilinear_abs_le_signed (fun y z ↦ A y z - U y z) δ hcut
      (fun y ↦ 1 - 2 * A x y) (fun z ↦ 1 - 2 * U z x) (fun y ↦ by linarith [hA1 x y])
      (fun y ↦ by linarith [hA0 x y]) (fun z ↦ by linarith [hU1 z x]) (fun z ↦ by linarith [hU0 z x]))
  have b3 : |∑ y, ∑ z, ∑ x, (1 - 2 * A y z) * (1 - 2 * A x y) * (A z x - U z x)|
      ≤ (Fintype.card V : ℝ) * (4 * δ) :=
    abs_sum_le_card_mul' _ _ (fun y ↦ bilinear_abs_le_signed2 (fun z x ↦ A z x - U z x) δ hcut
      (fun z ↦ 1 - 2 * A y z) (fun x ↦ 1 - 2 * A x y) (fun z ↦ by linarith [hA1 y z])
      (fun z ↦ by linarith [hA0 y z]) (fun x ↦ by linarith [hA1 x y]) (fun x ↦ by linarith [hA0 x y]))
  have hdiff : (∑ x, ∑ y, ∑ z, (1 - 2 * A x y) * (1 - 2 * A y z) * (1 - 2 * A z x))
      - (∑ x, ∑ y, ∑ z, (1 - 2 * U x y) * (1 - 2 * U y z) * (1 - 2 * U z x))
      = -2 * (∑ x, ∑ y, ∑ z, (1 - 2 * U z x) * (1 - 2 * U y z) * (A x y - U x y))
        - 2 * (∑ x, ∑ y, ∑ z, (1 - 2 * A x y) * (1 - 2 * U z x) * (A y z - U y z))
        - 2 * (∑ x, ∑ y, ∑ z, (1 - 2 * A y z) * (1 - 2 * A x y) * (A z x - U z x)) := by
    have h : ∀ x y z, (1 - 2 * A x y) * (1 - 2 * A y z) * (1 - 2 * A z x)
        = (1 - 2 * U x y) * (1 - 2 * U y z) * (1 - 2 * U z x)
          + (-2 * ((1 - 2 * U z x) * (1 - 2 * U y z) * (A x y - U x y))
          + (-2 * ((1 - 2 * A x y) * (1 - 2 * U z x) * (A y z - U y z))
          + -2 * ((1 - 2 * A y z) * (1 - 2 * A x y) * (A z x - U z x)))) := by
      intro x y z; ring
    simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have r1 : (∑ z, ∑ x, ∑ y, (1 - 2 * U z x) * (1 - 2 * U y z) * (A x y - U x y))
      = ∑ x, ∑ y, ∑ z, (1 - 2 * U z x) * (1 - 2 * U y z) * (A x y - U x y) :=
    (sum3_rot (fun x y z ↦ (1 - 2 * U z x) * (1 - 2 * U y z) * (A x y - U x y))).symm
  have r3 : (∑ y, ∑ z, ∑ x, (1 - 2 * A y z) * (1 - 2 * A x y) * (A z x - U z x))
      = ∑ x, ∑ y, ∑ z, (1 - 2 * A y z) * (1 - 2 * A x y) * (A z x - U z x) :=
    (sum3_rot2 (fun x y z ↦ (1 - 2 * A y z) * (1 - 2 * A x y) * (A z x - U z x))).symm
  rw [r1] at b1
  rw [r3] at b3
  have a1 := abs_le.1 b1
  have a2 := abs_le.1 b2
  have a3 := abs_le.1 b3
  rw [hsym]
  linarith

/-- (T2): Σ F_xyν_xc(1−ν_yc) ≤ 2·E2(A, I) + 2|K|δD + 12|V|δE, F = 1 − 2U, ν = 1 − 2W. -/
theorem t_fnu (A U : V → V → ℝ) (I W : V → K → ℝ) (δD δE : ℝ)
    (hA0 : ∀ x y, 0 ≤ A x y) (hA1 : ∀ x y, A x y ≤ 1)
    (hI0 : ∀ x c, 0 ≤ I x c) (hI1 : ∀ x c, I x c ≤ 1)
    (hW0 : ∀ x c, 0 ≤ W x c) (hW1 : ∀ x c, W x c ≤ 1 / 2)
    (hD : ∀ (S T : Finset V), |∑ x ∈ S, ∑ y ∈ T, (A x y - U x y)| ≤ δD)
    (hE : ∀ (S : Finset V) (T : Finset K), |∑ x ∈ S, ∑ c ∈ T, (I x c - W x c)| ≤ δE) :
    ∑ x, ∑ y, ∑ c, (1 - 2 * U x y) * (1 - 2 * W x c) * (1 - (1 - 2 * W y c)) ≤
      2 * ∑ x, ∑ y, ∑ c, (1 - 2 * A x y) * (1 - 2 * I x c) * I y c
        + 2 * (Fintype.card K : ℝ) * δD + 12 * (Fintype.card V : ℝ) * δE := by
  have hsplit : ∑ x, ∑ y, ∑ c, (1 - 2 * U x y) * (1 - 2 * W x c) * (1 - (1 - 2 * W y c))
      = 2 * (∑ x, ∑ y, ∑ c, (1 - 2 * W x c) * (2 * W y c) * (A x y - U x y))
        + 2 * (∑ x, ∑ y, ∑ c, (1 - 2 * A x y) * (2 * W y c) * (I x c - W x c))
        - 2 * (∑ x, ∑ y, ∑ c, (1 - 2 * A x y) * (1 - 2 * I x c) * (I y c - W y c))
        + 2 * (∑ x, ∑ y, ∑ c, (1 - 2 * A x y) * (1 - 2 * I x c) * I y c) := by
    have h : ∀ x y c, (1 - 2 * U x y) * (1 - 2 * W x c) * (1 - (1 - 2 * W y c))
        = 2 * ((1 - 2 * W x c) * (2 * W y c) * (A x y - U x y))
          + 2 * ((1 - 2 * A x y) * (2 * W y c) * (I x c - W x c))
          - 2 * ((1 - 2 * A x y) * (1 - 2 * I x c) * (I y c - W y c))
          + 2 * ((1 - 2 * A x y) * (1 - 2 * I x c) * I y c) := by
      intro x y c; ring
    simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have b1 : |∑ c, ∑ x, ∑ y, (1 - 2 * W x c) * (2 * W y c) * (A x y - U x y)|
      ≤ (Fintype.card K : ℝ) * δD :=
    abs_sum_le_card_mul' _ δD (fun c ↦ bilinear_abs_le (fun x y ↦ A x y - U x y) δD hD
      (fun x ↦ 1 - 2 * W x c) (fun y ↦ 2 * W y c) (fun x ↦ by linarith [hW1 x c])
      (fun x ↦ by linarith [hW0 x c]) (fun y ↦ by linarith [hW0 y c]) (fun y ↦ by linarith [hW1 y c]))
  have b2 : |∑ y, ∑ x, ∑ c, (1 - 2 * A x y) * (2 * W y c) * (I x c - W x c)|
      ≤ (Fintype.card V : ℝ) * (2 * δE) :=
    abs_sum_le_card_mul' _ _ (fun y ↦ bilinear_abs_le_signed (fun x c ↦ I x c - W x c) δE hE
      (fun x ↦ 1 - 2 * A x y) (fun c ↦ 2 * W y c) (fun x ↦ by linarith [hA1 x y])
      (fun x ↦ by linarith [hA0 x y]) (fun c ↦ by linarith [hW0 y c]) (fun c ↦ by linarith [hW1 y c]))
  have b3 : |∑ x, ∑ y, ∑ c, (1 - 2 * A x y) * (1 - 2 * I x c) * (I y c - W y c)|
      ≤ (Fintype.card V : ℝ) * (4 * δE) :=
    abs_sum_le_card_mul' _ _ (fun x ↦ bilinear_abs_le_signed2 (fun y c ↦ I y c - W y c) δE hE
      (fun y ↦ 1 - 2 * A x y) (fun c ↦ 1 - 2 * I x c) (fun y ↦ by linarith [hA1 x y])
      (fun y ↦ by linarith [hA0 x y]) (fun c ↦ by linarith [hI1 x c]) (fun c ↦ by linarith [hI0 x c]))
  have r1 : (∑ c, ∑ x, ∑ y, (1 - 2 * W x c) * (2 * W y c) * (A x y - U x y))
      = ∑ x, ∑ y, ∑ c, (1 - 2 * W x c) * (2 * W y c) * (A x y - U x y) :=
    (sum3_rot (fun x y c ↦ (1 - 2 * W x c) * (2 * W y c) * (A x y - U x y))).symm
  have r2 : (∑ y, ∑ x, ∑ c, (1 - 2 * A x y) * (2 * W y c) * (I x c - W x c))
      = ∑ x, ∑ y, ∑ c, (1 - 2 * A x y) * (2 * W y c) * (I x c - W x c) := Finset.sum_comm
  rw [r1] at b1
  rw [r2] at b2
  rw [hsplit]
  have a1 := abs_le.1 b1
  have a2 := abs_le.1 b2
  have a3 := abs_le.1 b3
  linarith

/-- (T3): Σ_c(Σ_x ν_xc)² ≤ Σ_c(Σ_x ν*_xc)² + 8|V|δE, ν = 1 − 2W, ν* = 1 − 2I. -/
theorem t_R (I W : V → K → ℝ) (δ : ℝ) (hI0 : ∀ x c, 0 ≤ I x c) (hI1 : ∀ x c, I x c ≤ 1)
    (hW0 : ∀ x c, 0 ≤ W x c) (hW1 : ∀ x c, W x c ≤ 1 / 2)
    (hE : ∀ (S : Finset V) (T : Finset K), |∑ x ∈ S, ∑ c ∈ T, (I x c - W x c)| ≤ δ) :
    ∑ c, (∑ x, (1 - 2 * W x c)) ^ 2 ≤
      ∑ c, (∑ x, (1 - 2 * I x c)) ^ 2 + 8 * (Fintype.card V : ℝ) * δ := by
  have pt : ∀ c, (∑ x, (1 - 2 * W x c)) ^ 2 - (∑ x, (1 - 2 * I x c)) ^ 2
      = 4 * ∑ z, ∑ x, (1 - W z c - I z c) * (I x c - W x c) := by
    intro c
    have e1 : ∑ x, (1 - 2 * W x c) = ∑ z, (1 - W z c - I z c) + ∑ x, (I x c - W x c) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun x _ ↦ by ring)
    have e2 : ∑ x, (1 - 2 * I x c) = ∑ z, (1 - W z c - I z c) - ∑ x, (I x c - W x c) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun x _ ↦ by ring)
    rw [e1, e2, ← Finset.sum_mul_sum]
    ring
  have hdiff : ∑ c, (∑ x, (1 - 2 * W x c)) ^ 2 - ∑ c, (∑ x, (1 - 2 * I x c)) ^ 2
      = 4 * ∑ z, ∑ x, ∑ c, 1 * (1 - W z c - I z c) * (I x c - W x c) := by
    rw [← Finset.sum_sub_distrib]
    simp only [pt, one_mul]
    rw [← Finset.mul_sum]
    congr 1
    exact sum3_rot2 (fun c z x ↦ (1 - W z c - I z c) * (I x c - W x c))
  have hb : |∑ z, ∑ x, ∑ c, 1 * (1 - W z c - I z c) * (I x c - W x c)|
      ≤ (Fintype.card V : ℝ) * (2 * δ) :=
    abs_sum_le_card_mul' _ _ (fun z ↦ bilin_signedR (fun x c ↦ I x c - W x c) δ hE (fun _ ↦ 1)
      (fun c ↦ 1 - W z c - I z c) (fun _ ↦ zero_le_one) (fun _ ↦ le_refl _)
      (fun c ↦ by linarith [hW1 z c, hI1 z c]) (fun c ↦ by linarith [hW0 z c, hI0 z c]))
  have a := abs_le.1 hb
  linarith

/-- (T4): Σ_x(Σ_y(1−2A_xy))² − 8|V|δ ≤ Σ_x(Σ_y(1−2U_xy))². -/
theorem t_s (A U : V → V → ℝ) (δ : ℝ) (hA0 : ∀ x y, 0 ≤ A x y) (hA1 : ∀ x y, A x y ≤ 1)
    (hcut : ∀ (S T : Finset V), |∑ x ∈ S, ∑ y ∈ T, (A x y - U x y)| ≤ δ) :
    ∑ x, (∑ y, (1 - 2 * A x y)) ^ 2 - 8 * (Fintype.card V : ℝ) * δ ≤
      ∑ x, (∑ y, (1 - 2 * U x y)) ^ 2 := by
  have hp : ∀ x, ∑ y, (1 - 2 * U x y) = ∑ y, (1 - 2 * A x y) + 2 * ∑ y, (A x y - U x y) := by
    intro x
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun y _ ↦ by ring)
  have hsq : ∀ x, (∑ y, (1 - 2 * A x y)) ^ 2 + 4 * ∑ z, ∑ y, (1 - 2 * A x z) * 1 * (A x y - U x y)
      ≤ (∑ y, (1 - 2 * U x y)) ^ 2 := by
    intro x
    have e : ∑ z, ∑ y, (1 - 2 * A x z) * 1 * (A x y - U x y)
        = (∑ y, (1 - 2 * A x y)) * ∑ y, (A x y - U x y) := by
      rw [Finset.sum_mul_sum]; simp only [mul_one]
    rw [e, hp x]
    nlinarith [sq_nonneg (∑ y, (A x y - U x y))]
  have hb : |∑ z, ∑ x, ∑ y, (1 - 2 * A x z) * 1 * (A x y - U x y)|
      ≤ (Fintype.card V : ℝ) * (2 * δ) :=
    abs_sum_le_card_mul' _ _ (fun z ↦ bilinear_abs_le_signed (fun x y ↦ A x y - U x y) δ hcut
      (fun x ↦ 1 - 2 * A x z) (fun _ ↦ 1) (fun x ↦ by linarith [hA1 x z])
      (fun x ↦ by linarith [hA0 x z]) (fun _ ↦ zero_le_one) (fun _ ↦ le_refl _))
  have hc : ∑ x, ∑ z, ∑ y, (1 - 2 * A x z) * 1 * (A x y - U x y)
      = ∑ z, ∑ x, ∑ y, (1 - 2 * A x z) * 1 * (A x y - U x y) := Finset.sum_comm
  have hsum := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) ↦ hsq x)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hc] at hsum
  have a := abs_le.1 hb
  linarith

/-- (T5): Σ_x|f̂_x − ĝ_x| ≤ 4δD + 4δE when |K| = |V| and Σ_y A_xy = Σ_c I_xc. -/
theorem t_dev (A U : V → V → ℝ) (I W : V → K → ℝ) (δD δE : ℝ)
    (hK : Fintype.card K = Fintype.card V) (hrow : ∀ x, ∑ y, A x y = ∑ c, I x c)
    (hD : ∀ (S T : Finset V), |∑ x ∈ S, ∑ y ∈ T, (A x y - U x y)| ≤ δD)
    (hE : ∀ (S : Finset V) (T : Finset K), |∑ x ∈ S, ∑ c ∈ T, (I x c - W x c)| ≤ δE) :
    ∑ x, |∑ y, (1 - 2 * U x y) - ∑ c, (1 - 2 * W x c)| ≤ 4 * δD + 4 * δE := by
  have hK' : (Fintype.card K : ℝ) = Fintype.card V := by exact_mod_cast hK
  have pt : ∀ x, ∑ y, (1 - 2 * U x y) - ∑ c, (1 - 2 * W x c)
      = 2 * ∑ y, (A x y - U x y) - 2 * ∑ c, (I x c - W x c) := by
    intro x
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_const_real]
    rw [hK', hrow x]; ring
  have h1 : ∑ x, |∑ y, (A x y - U x y)| ≤ 2 * δD := rowsum_abs_le (fun x y ↦ A x y - U x y) δD hD
  have h2 : ∑ x, |∑ c, (I x c - W x c)| ≤ 2 * δE := rowsum_abs_le (fun x c ↦ I x c - W x c) δE hE
  have h3 : ∀ x, |∑ y, (1 - 2 * U x y) - ∑ c, (1 - 2 * W x c)|
      ≤ 2 * |∑ y, (A x y - U x y)| + 2 * |∑ c, (I x c - W x c)| := by
    intro x
    rw [pt x]
    have u1 := neg_abs_le (∑ y, (A x y - U x y))
    have u2 := le_abs_self (∑ y, (A x y - U x y))
    have u3 := neg_abs_le (∑ c, (I x c - W x c))
    have u4 := le_abs_self (∑ c, (I x c - W x c))
    rw [abs_le]
    constructor <;> linarith
  have h4 := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) ↦ h3 x)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h4
  linarith

/-- K1ₙ (F9PS, no −n²/4) + (T1)–(T5): 2s* ≤ E1 + 6E2 + R* + 48|V|δD + 56|V|δE. -/
theorem transfer_main (A U : V → V → ℝ) (I W : V → K → ℝ) (δD δE : ℝ)
    (hA0 : ∀ x y, 0 ≤ A x y) (hA1 : ∀ x y, A x y ≤ 1)
    (hU0 : ∀ x y, 0 ≤ U x y) (hU1 : ∀ x y, U x y ≤ 1 / 2) (hUs : ∀ x y, U x y = U y x)
    (hI0 : ∀ x c, 0 ≤ I x c) (hI1 : ∀ x c, I x c ≤ 1)
    (hW0 : ∀ x c, 0 ≤ W x c) (hW1 : ∀ x c, W x c ≤ 1 / 2)
    (hK : Fintype.card K = Fintype.card V) (hrow : ∀ x, ∑ y, A x y = ∑ c, I x c)
    (hD : ∀ (S T : Finset V), |∑ x ∈ S, ∑ y ∈ T, (A x y - U x y)| ≤ δD)
    (hE : ∀ (S : Finset V) (T : Finset K), |∑ x ∈ S, ∑ c ∈ T, (I x c - W x c)| ≤ δE) :
    2 * ∑ x, (∑ y, (1 - 2 * A x y)) ^ 2 ≤
      ∑ x, ∑ y, ∑ z, (1 - 2 * A x y) * (1 - 2 * A y z) * (1 - 2 * A z x)
        + 6 * ∑ x, ∑ y, ∑ c, (1 - 2 * A x y) * (1 - 2 * I x c) * I y c
        + ∑ c, (∑ x, (1 - 2 * I x c)) ^ 2
        + 48 * (Fintype.card V : ℝ) * δD + 56 * (Fintype.card V : ℝ) * δE := by
  have hK1 : 2 * ∑ x, (∑ y, (1 - 2 * U x y)) ^ 2
      - 3 * (Fintype.card V : ℝ) * ∑ x, |∑ y, (1 - 2 * U x y) - ∑ c, (1 - 2 * W x c)| ≤
      ∑ x, ∑ y, ∑ z, (1 - 2 * U x y) * (1 - 2 * U x z) * (1 - 2 * U y z)
        + 3 * ∑ x, ∑ y, ∑ c, (1 - 2 * U x y) * (1 - 2 * W x c) * (1 - (1 - 2 * W y c))
        + ∑ c, (∑ x, (1 - 2 * W x c)) ^ 2 :=
    K1n (fun x y ↦ 1 - 2 * U x y) (fun x y ↦ by rw [hUs x y])
      (fun x y ↦ by linarith [hU1 x y]) (fun x y ↦ by linarith [hU0 x y])
      (fun x c ↦ 1 - 2 * W x c) (fun x c ↦ by linarith [hW1 x c])
      (fun x c ↦ by linarith [hW0 x c])
  have h1 := t_fff A U δD hA0 hA1 hU0 hU1 hUs hD
  have h2 := t_fnu A U I W δD δE hA0 hA1 hI0 hI1 hW0 hW1 hD hE
  have h3 := t_R I W δE hI0 hI1 hW0 hW1 hE
  have h4 := t_s A U δD hA0 hA1 hD
  have h5 := t_dev A U I W δD δE hK hrow hD hE
  have hn : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have h5' := mul_le_mul_of_nonneg_left h5 hn
  have hK' : (Fintype.card K : ℝ) = Fintype.card V := by exact_mod_cast hK
  rw [hK'] at h2
  linarith

end Transfer

section Graph

variable {V K : Type*} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K] {G : SimpleGraph V}
  [DecidableRel G.Adj] {C : G.EdgeLabeling K}

/-- 6t₃ ≤ 2W_E, ordered: T3 ≤ W2 (each three-apex triangle is counted by W2). -/
theorem T3_le_W2 : T3 C ≤ W2 C := by
  unfold T3 W2 Ts
  refine Finset.sum_le_sum (fun x _ ↦ Finset.sum_le_sum (fun y _ ↦ Finset.sum_le_sum (fun z _ ↦ ?_)))
  have h0 := Tr_nonneg (G := G) x y z
  have a1 : Mf C y z x ≤ 1 := (Mf_le_board (C := C) y z x).trans (board_mem G y z).2
  have a2 := Mf_nonneg (C := C) x z y
  have a3 := Mf_nonneg (C := C) x y z
  have hb : 0 ≤ Tr G x y z * (Mf C x z y * Mf C x y z) := mul_nonneg h0 (mul_nonneg a2 a3)
  have := mul_le_mul_of_nonneg_left a1 hb
  linarith

/-- Star ⇒ t₃ = 0 (ordered: T3 = 0). -/
theorem T3_eq_zero_of_star (hs : IsStar C) : T3 C = 0 := by
  have hW := W2_eq_zero_of_localStar ((isStar_iff_localStar hs.1).1 hs)
  have h1 := T3_le_W2 (C := C)
  have h0 := T3_nonneg (C := C)
  linarith

/-- s* = Σ_x(n − 2d_x)² = n³ − 8ne + 4S₂. -/
theorem sstar_eq : ∑ x, (∑ y, (1 - 2 * board G x y)) ^ 2
    = (Fintype.card V : ℝ) ^ 3 - 8 * (Fintype.card V : ℝ) * (G.edgeFinset.card : ℝ)
      + 4 * ∑ x, (G.degree x : ℝ) ^ 2 := by
  have h : ∀ x, (∑ y, (1 - 2 * board G x y)) ^ 2 = (Fintype.card V : ℝ) ^ 2
      - 4 * (Fintype.card V : ℝ) * (G.degree x : ℝ) + 4 * (G.degree x : ℝ) ^ 2 := by
    intro x
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_board_row, sum_const_real]
    ring
  rw [Finset.sum_congr rfl (fun x _ ↦ h x)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_const_real]
  rw [sum_degree_real]
  ring

/-- R* = Σ_c(n − 2s_c)² = |K|n² − 8ne + 4S2c. -/
theorem Rstar_eq (hp : ProperAtVertices C) : ∑ c, (∑ x, (1 - 2 * incF C x c)) ^ 2
    = (Fintype.card K : ℝ) * (Fintype.card V : ℝ) ^ 2
      - 8 * (Fintype.card V : ℝ) * (G.edgeFinset.card : ℝ) + 4 * S2c C := by
  have h : ∀ c, (∑ x, (1 - 2 * incF C x c)) ^ 2 = (Fintype.card V : ℝ) ^ 2
      - 4 * (Fintype.card V : ℝ) * sc C c + 4 * sc C c ^ 2 := by
    intro c
    rw [sc, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_const_real]
    ring
  rw [Finset.sum_congr rfl (fun c _ ↦ h c)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_const_real]
  rw [sum_sc hp, S2c]
  ring

/-- `M* = Σ_{x,y,c}(1−2A_xy) I_yc (½ − I_xc)`. -/
noncomputable def Mstar (C : G.EdgeLabeling K) : ℝ :=
  ∑ x, ∑ y, ∑ c, (1 - 2 * board G x y) * incF C y c * (1 / 2 - incF C x c)

theorem Mstar_eq : 12 * Mstar C = 6 * E2 C := by
  unfold Mstar E2
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ ↦ ?_)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ ↦ ?_)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun c _ ↦ ?_)
  ring

/-- **(M1′)** (step 4, §2.3): for every star, all-C4-rainbow colouring (any finite palette),
E1 + 12M* = n³ + 24e − 24K₂ − 48(P₀ + t₀).  From F6 `M1_literal` with W_E = 0 and t₃ = 0 (star). -/
theorem M1prime (hs : IsStar C) (hr : C.IsRainbowFor (cycleGraph 4)) :
    E1 G + 12 * Mstar C = (Fintype.card V : ℝ) ^ 3 + 24 * (G.edgeFinset.card : ℝ)
      - 24 * (K2 C : ℝ) - 48 * ((P0 C : ℝ) + (tri0 C : ℝ)) := by
  have hp : ProperAtVertices C := hs.1
  have hL := M1_literal hp hr
  have hW := W2_eq_zero_of_localStar ((isStar_iff_localStar hp).1 hs)
  rw [W2_eq_two_WE] at hW
  have h3 := T3_eq_zero_of_star hs
  rw [T3_eq] at h3
  rw [Mstar_eq]
  linarith

/-- **S11-A′** (no +n²/32).  |K| = |V| = n,
C proper star all-C4-rainbow, U symmetric with values in [0,½], W : V×K → [0,½] arbitrary, δD (δE) bounds
all rectangle sums of A − U on V×V (of I − W on V×K):
S₂ + K₂ + 6(P₀ + t₀) ≤ ne + 3e + 6nδD + 7nδE. -/
theorem s11A (hK : Fintype.card K = Fintype.card V) (hs : IsStar C)
    (hr : C.IsRainbowFor (cycleGraph 4))
    (U : V → V → ℝ) (hU0 : ∀ x y, 0 ≤ U x y) (hU1 : ∀ x y, U x y ≤ 1 / 2)
    (hUs : ∀ x y, U x y = U y x)
    (W : V → K → ℝ) (hW0 : ∀ x c, 0 ≤ W x c) (hW1 : ∀ x c, W x c ≤ 1 / 2) (δD δE : ℝ)
    (hD : ∀ (S T : Finset V), |∑ x ∈ S, ∑ y ∈ T, (board G x y - U x y)| ≤ δD)
    (hE : ∀ (S : Finset V) (T : Finset K), |∑ x ∈ S, ∑ c ∈ T, (incF C x c - W x c)| ≤ δE) :
    ∑ x, (G.degree x : ℝ) ^ 2 + (K2 C : ℝ) + 6 * ((P0 C : ℝ) + (tri0 C : ℝ)) ≤
      (Fintype.card V : ℝ) * (G.edgeFinset.card : ℝ) + 3 * (G.edgeFinset.card : ℝ)
        + 6 * (Fintype.card V : ℝ) * δD + 7 * (Fintype.card V : ℝ) * δE := by
  have hp : ProperAtVertices C := hs.1
  have hrow : ∀ x, ∑ y, board G x y = ∑ c, incF C x c := fun x ↦ by
    rw [sum_board_row, sum_incF_colour hp]
  have main := transfer_main (board G) U (incF C) W δD δE (fun x y ↦ (board_mem G x y).1)
    (fun x y ↦ (board_mem G x y).2) hU0 hU1 hUs (incF_nonneg C) (incF_le_one C) hW0 hW1 hK hrow hD hE
  have hE1 : ∑ x, ∑ y, ∑ z, (1 - 2 * board G x y) * (1 - 2 * board G y z) * (1 - 2 * board G z x)
      = E1 G := rfl
  have hE2 : ∑ x, ∑ y, ∑ c, (1 - 2 * board G x y) * (1 - 2 * incF C x c) * incF C y c = E2 C := rfl
  rw [hE1, hE2, sstar_eq, Rstar_eq hp, S2c_eq hp] at main
  have hM := M1_ordered hp hr
  have hW := W2_eq_zero_of_localStar ((isStar_iff_localStar hp).1 hs)
  have hT3 := T3_nonneg (C := C)
  rw [S2c_eq hp, Q0_eq, T0_eq] at hM
  have hK' : (Fintype.card K : ℝ) = Fintype.card V := by exact_mod_cast hK
  rw [hK'] at main
  linarith

/-- **S11-A′, literal form** (with the +n²/32 slack of the multi-affine route). -/
theorem s11A_lead (hK : Fintype.card K = Fintype.card V) (hs : IsStar C)
    (hr : C.IsRainbowFor (cycleGraph 4))
    (U : V → V → ℝ) (hU0 : ∀ x y, 0 ≤ U x y) (hU1 : ∀ x y, U x y ≤ 1 / 2)
    (hUs : ∀ x y, U x y = U y x)
    (W : V → K → ℝ) (hW0 : ∀ x c, 0 ≤ W x c) (hW1 : ∀ x c, W x c ≤ 1 / 2) (δD δE : ℝ)
    (hD : ∀ (S T : Finset V), |∑ x ∈ S, ∑ y ∈ T, (board G x y - U x y)| ≤ δD)
    (hE : ∀ (S : Finset V) (T : Finset K), |∑ x ∈ S, ∑ c ∈ T, (incF C x c - W x c)| ≤ δE) :
    ∑ x, (G.degree x : ℝ) ^ 2 + (K2 C : ℝ) + 6 * ((P0 C : ℝ) + (tri0 C : ℝ)) ≤
      (Fintype.card V : ℝ) * (G.edgeFinset.card : ℝ) + 3 * (G.edgeFinset.card : ℝ)
        + (Fintype.card V : ℝ) ^ 2 / 32
        + 6 * (Fintype.card V : ℝ) * δD + 7 * (Fintype.card V : ℝ) * δE := by
  have h := s11A hK hs hr U hU0 hU1 hUs W hW0 hW1 δD δE hD hE
  have h0 : (0 : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 32 := by positivity
  linarith

end Graph

end Erdos810.F9
