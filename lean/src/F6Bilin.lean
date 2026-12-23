import F3Lemma25
import Mathlib.Tactic.LinearCombination

/-! # Lemma R as finite real inequalities

Fact F (signed 0/1-extremality): if every rectangle sum of `D` is ≤ δ in absolute value, then
|Σ f(x)g(c)D(x,c)| ≤ δ for f, g ∈ [0,1] (F3 `bilinear_abs_le`), ≤ 2δ if one of f, g takes values in
[−1,1], ≤ 4δ if both do (split f = f⁺ − f⁻ with f± ∈ [0,1]).

Lemma R, abstract form (Ω, K finite; A : Ω×Ω → [0,1], U : Ω×Ω → [0,½], δ_G a cut bound for A − U on Ω×Ω;
I : Ω×K → [0,1], I′ : Ω×K → [0,½], δ_I a cut bound for I − I′ on Ω×K):
* `E1_lower`: Σ_{x,y,z}(1−2A_xy)(1−2A_yz)(1−2A_zx) ≥ −14|Ω|δ_G;
* `E2_lower`: Σ_{x,y,c}(1−2A_xy)(1−2I_xc)I_yc ≥ −(4|K|δ_G + 2|Ω|δ_I);
* `E3_lower`: Σ_{x,y,c}(1−2A_xy)I_xc(1−I_yc) ≥ −2|K|δ_G.
Proof: the model sums (A → U, I → I′) are ≥ 0 pointwise; the differences telescope, each
telescoped term is a sum over one free index of a bilinear form in D = A − U (or I − I′).
With δ_G = ηn², δ_I = η(n+q)² ≤ 4ηn², |Ω| = n, |K| = q ≤ n this is E1 ≥ −14ηn³, E2 ≥ −(4η+8η)n³,
E3 ≥ −2ηn³, the constants.  Symmetry of A or U is never used.
-/

set_option autoImplicit false

namespace Erdos810.F6

open Erdos810.F3

variable {Ω K : Type*} [Fintype Ω] [Fintype K]

/-- One factor signed: f ∈ [−1,1], g ∈ [0,1] ⇒ |Σ f g D| ≤ 2δ. -/
theorem bilinear_abs_le_signed (D : Ω → K → ℝ) (δ : ℝ)
    (hD : ∀ (A : Finset Ω) (B : Finset K), |∑ x ∈ A, ∑ c ∈ B, D x c| ≤ δ)
    (f : Ω → ℝ) (g : K → ℝ) (hf0 : ∀ x, -1 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hg0 : ∀ c, 0 ≤ g c) (hg1 : ∀ c, g c ≤ 1) :
    |∑ x, ∑ c, f x * g c * D x c| ≤ 2 * δ := by
  have hsplit : ∀ x, f x = max (f x) 0 - max (-f x) 0 := by
    intro x
    rcases le_total (f x) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  have hp := bilinear_abs_le D δ hD (fun x ↦ max (f x) 0) g (fun x ↦ le_max_right _ _)
    (fun x ↦ max_le (hf1 x) zero_le_one) hg0 hg1
  have hm := bilinear_abs_le D δ hD (fun x ↦ max (-f x) 0) g (fun x ↦ le_max_right _ _)
    (fun x ↦ max_le (by linarith [hf0 x]) zero_le_one) hg0 hg1
  have e : ∑ x, ∑ c, f x * g c * D x c =
      (∑ x, ∑ c, max (f x) 0 * g c * D x c) - ∑ x, ∑ c, max (-f x) 0 * g c * D x c := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun x _ ↦ ?_)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun c _ ↦ ?_)
    linear_combination (g c * D x c) * hsplit x
  rw [e, abs_le]
  have a1 := abs_le.1 hp
  have a2 := abs_le.1 hm
  constructor <;> linarith

/-- Both factors signed: f, g ∈ [−1,1] ⇒ |Σ f g D| ≤ 4δ. -/
theorem bilinear_abs_le_signed2 (D : Ω → K → ℝ) (δ : ℝ)
    (hD : ∀ (A : Finset Ω) (B : Finset K), |∑ x ∈ A, ∑ c ∈ B, D x c| ≤ δ)
    (f : Ω → ℝ) (g : K → ℝ) (hf0 : ∀ x, -1 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hg0 : ∀ c, -1 ≤ g c) (hg1 : ∀ c, g c ≤ 1) :
    |∑ x, ∑ c, f x * g c * D x c| ≤ 4 * δ := by
  have hsplit : ∀ c, g c = max (g c) 0 - max (-g c) 0 := by
    intro c
    rcases le_total (g c) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  have hp := bilinear_abs_le_signed D δ hD f (fun c ↦ max (g c) 0) hf0 hf1 (fun c ↦ le_max_right _ _)
    (fun c ↦ max_le (hg1 c) zero_le_one)
  have hm := bilinear_abs_le_signed D δ hD f (fun c ↦ max (-g c) 0) hf0 hf1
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

/-- Triple sums: rotate the innermost index to the outside. -/
theorem sum3_rot {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (F : α → β → γ → ℝ) :
    ∑ x, ∑ y, ∑ z, F x y z = ∑ z, ∑ x, ∑ y, F x y z := by
  calc ∑ x, ∑ y, ∑ z, F x y z = ∑ x, ∑ z, ∑ y, F x y z :=
        Finset.sum_congr rfl (fun x _ ↦ Finset.sum_comm)
    _ = ∑ z, ∑ x, ∑ y, F x y z := Finset.sum_comm

/-- Triple sums: move the outermost index to the inside. -/
theorem sum3_rot2 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (F : α → β → γ → ℝ) :
    ∑ x, ∑ y, ∑ z, F x y z = ∑ y, ∑ z, ∑ x, F x y z := by
  calc ∑ x, ∑ y, ∑ z, F x y z = ∑ y, ∑ x, ∑ z, F x y z := Finset.sum_comm
    _ = ∑ y, ∑ z, ∑ x, F x y z := Finset.sum_congr rfl (fun y _ ↦ Finset.sum_comm)

/-- A sum over `|ι|` terms each of absolute value ≤ δ (`abs_sum_le_card_mul` for any finite type). -/
theorem abs_sum_le_card_mul' {ι : Type*} [Fintype ι] (h : ι → ℝ) (δ : ℝ) (hh : ∀ y, |h y| ≤ δ) :
    |∑ y, h y| ≤ (Fintype.card ι : ℝ) * δ :=
  calc |∑ y, h y| ≤ ∑ y, |h y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _y : ι, δ := Finset.sum_le_sum (fun y _ ↦ hh y)
    _ = (Fintype.card ι : ℝ) * δ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **Lemma R, E1**: Σ(1−2A)(1−2A)(1−2A) ≥ −14|Ω|δ. -/
theorem E1_lower (A U : Ω → Ω → ℝ) (δ : ℝ) (hA0 : ∀ x y, 0 ≤ A x y) (hA1 : ∀ x y, A x y ≤ 1)
    (hU0 : ∀ x y, 0 ≤ U x y) (hU1 : ∀ x y, U x y ≤ 1 / 2)
    (hcut : ∀ (S T : Finset Ω), |∑ x ∈ S, ∑ y ∈ T, (A x y - U x y)| ≤ δ) :
    -(14 * (Fintype.card Ω : ℝ) * δ) ≤
      ∑ x, ∑ y, ∑ z, (1 - 2 * A x y) * (1 - 2 * A y z) * (1 - 2 * A z x) := by
  -- the model sum is ≥ 0 pointwise
  have hF : 0 ≤ ∑ x, ∑ y, ∑ z, (1 - 2 * U x y) * (1 - 2 * U y z) * (1 - 2 * U z x) := by
    refine Finset.sum_nonneg (fun x _ ↦ Finset.sum_nonneg (fun y _ ↦ Finset.sum_nonneg (fun z _ ↦ ?_)))
    have h1 : 0 ≤ 1 - 2 * U x y := by linarith [hU1 x y]
    have h2 : 0 ≤ 1 - 2 * U y z := by linarith [hU1 y z]
    have h3 : 0 ≤ 1 - 2 * U z x := by linarith [hU1 z x]
    positivity
  -- telescoping, pointwise
  have tel : ∀ x y z, (1 - 2 * A x y) * (1 - 2 * A y z) * (1 - 2 * A z x)
      - (1 - 2 * U x y) * (1 - 2 * U y z) * (1 - 2 * U z x)
      = -2 * ((1 - 2 * U z x) * (1 - 2 * U y z) * (A x y - U x y))
        - 2 * ((1 - 2 * A x y) * (1 - 2 * U z x) * (A y z - U y z))
        - 2 * ((1 - 2 * A y z) * (1 - 2 * A x y) * (A z x - U z x)) := by
    intro x y z; ring
  -- term 1: free index z, bilinear in (x, y) with weights in [0,1]
  have b1 : |∑ z, ∑ x, ∑ y, (1 - 2 * U z x) * (1 - 2 * U y z) * (A x y - U x y)| ≤ (Fintype.card Ω : ℝ) * δ :=
    abs_sum_le_card_mul' _ δ (fun z ↦ bilinear_abs_le (fun x y ↦ A x y - U x y) δ hcut
      (fun x ↦ 1 - 2 * U z x) (fun y ↦ 1 - 2 * U y z) (fun x ↦ by linarith [hU1 z x])
      (fun x ↦ by linarith [hU0 z x]) (fun y ↦ by linarith [hU1 y z]) (fun y ↦ by linarith [hU0 y z]))
  -- term 2: free index x, bilinear in (y, z), first weight signed
  have b2 : |∑ x, ∑ y, ∑ z, (1 - 2 * A x y) * (1 - 2 * U z x) * (A y z - U y z)| ≤ (Fintype.card Ω : ℝ) * (2 * δ) :=
    abs_sum_le_card_mul' _ _ (fun x ↦ bilinear_abs_le_signed (fun y z ↦ A y z - U y z) δ hcut
      (fun y ↦ 1 - 2 * A x y) (fun z ↦ 1 - 2 * U z x) (fun y ↦ by linarith [hA1 x y])
      (fun y ↦ by linarith [hA0 x y]) (fun z ↦ by linarith [hU1 z x]) (fun z ↦ by linarith [hU0 z x]))
  -- term 3: free index y, bilinear in (z, x), both weights signed
  have b3 : |∑ y, ∑ z, ∑ x, (1 - 2 * A y z) * (1 - 2 * A x y) * (A z x - U z x)| ≤ (Fintype.card Ω : ℝ) * (4 * δ) :=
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
      intro x y z; linarith [tel x y z]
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
  linarith

/-- **Lemma R, E2**: Σ(1−2A_xy)(1−2I_xc)I_yc ≥ −(4|K|δ_G + 2|Ω|δ_I). -/
theorem E2_lower (A U : Ω → Ω → ℝ) (I I' : Ω → K → ℝ) (δG δI : ℝ)
    (hA0 : ∀ x y, 0 ≤ A x y) (hA1 : ∀ x y, A x y ≤ 1)
    (hU0 : ∀ x y, 0 ≤ U x y) (hU1 : ∀ x y, U x y ≤ 1 / 2)
    (hI0 : ∀ x c, 0 ≤ I x c) (hI1 : ∀ x c, I x c ≤ 1)
    (hI'0 : ∀ x c, 0 ≤ I' x c) (hI'1 : ∀ x c, I' x c ≤ 1 / 2)
    (hcutG : ∀ (S T : Finset Ω), |∑ x ∈ S, ∑ y ∈ T, (A x y - U x y)| ≤ δG)
    (hcutI : ∀ (S : Finset Ω) (T : Finset K), |∑ x ∈ S, ∑ c ∈ T, (I x c - I' x c)| ≤ δI) :
    -(4 * (Fintype.card K : ℝ) * δG + 2 * (Fintype.card Ω : ℝ) * δI) ≤
      ∑ x, ∑ y, ∑ c, (1 - 2 * A x y) * (1 - 2 * I x c) * I y c := by
  have hF : 0 ≤ ∑ x, ∑ y, ∑ c, (1 - 2 * U x y) * (1 - 2 * I' x c) * I y c := by
    refine Finset.sum_nonneg (fun x _ ↦ Finset.sum_nonneg (fun y _ ↦ Finset.sum_nonneg (fun c _ ↦ ?_)))
    have h1 : 0 ≤ 1 - 2 * U x y := by linarith [hU1 x y]
    have h2 : 0 ≤ 1 - 2 * I' x c := by linarith [hI'1 x c]
    have h3 := hI0 y c
    positivity
  have tel : ∀ x y c, (1 - 2 * A x y) * (1 - 2 * I x c) * I y c
      - (1 - 2 * U x y) * (1 - 2 * I' x c) * I y c
      = -2 * ((1 - 2 * I x c) * I y c * (A x y - U x y))
        - 2 * ((1 - 2 * U x y) * I y c * (I x c - I' x c)) := by
    intro x y c; ring
  have b1 : |∑ c, ∑ x, ∑ y, (1 - 2 * I x c) * I y c * (A x y - U x y)| ≤
      (Fintype.card K : ℝ) * (2 * δG) :=
    abs_sum_le_card_mul' _ _ (fun c ↦ bilinear_abs_le_signed (fun x y ↦ A x y - U x y) δG hcutG
      (fun x ↦ 1 - 2 * I x c) (fun y ↦ I y c) (fun x ↦ by linarith [hI1 x c])
      (fun x ↦ by linarith [hI0 x c]) (fun y ↦ hI0 y c) (fun y ↦ hI1 y c))
  have b2 : |∑ y, ∑ x, ∑ c, (1 - 2 * U x y) * I y c * (I x c - I' x c)| ≤
      (Fintype.card Ω : ℝ) * δI :=
    abs_sum_le_card_mul' _ _ (fun y ↦ bilinear_abs_le (fun x c ↦ I x c - I' x c) δI hcutI
      (fun x ↦ 1 - 2 * U x y) (fun c ↦ I y c) (fun x ↦ by linarith [hU1 x y])
      (fun x ↦ by linarith [hU0 x y]) (fun c ↦ hI0 y c) (fun c ↦ hI1 y c))
  have hdiff : (∑ x, ∑ y, ∑ c, (1 - 2 * A x y) * (1 - 2 * I x c) * I y c)
      - (∑ x, ∑ y, ∑ c, (1 - 2 * U x y) * (1 - 2 * I' x c) * I y c)
      = -2 * (∑ x, ∑ y, ∑ c, (1 - 2 * I x c) * I y c * (A x y - U x y))
        - 2 * (∑ x, ∑ y, ∑ c, (1 - 2 * U x y) * I y c * (I x c - I' x c)) := by
    have h : ∀ x y c, (1 - 2 * A x y) * (1 - 2 * I x c) * I y c
        = (1 - 2 * U x y) * (1 - 2 * I' x c) * I y c
          + (-2 * ((1 - 2 * I x c) * I y c * (A x y - U x y))
          + -2 * ((1 - 2 * U x y) * I y c * (I x c - I' x c))) := by
      intro x y c; linarith [tel x y c]
    simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have r1 : (∑ c, ∑ x, ∑ y, (1 - 2 * I x c) * I y c * (A x y - U x y))
      = ∑ x, ∑ y, ∑ c, (1 - 2 * I x c) * I y c * (A x y - U x y) :=
    (sum3_rot (fun x y c ↦ (1 - 2 * I x c) * I y c * (A x y - U x y))).symm
  have r2 : (∑ y, ∑ x, ∑ c, (1 - 2 * U x y) * I y c * (I x c - I' x c))
      = ∑ x, ∑ y, ∑ c, (1 - 2 * U x y) * I y c * (I x c - I' x c) := Finset.sum_comm
  rw [r1] at b1
  rw [r2] at b2
  have a1 := abs_le.1 b1
  have a2 := abs_le.1 b2
  linarith

/-- **Lemma R, E3**: Σ(1−2A_xy)I_xc(1−I_yc) ≥ −2|K|δ_G. -/
theorem E3_lower (A U : Ω → Ω → ℝ) (I : Ω → K → ℝ) (δG : ℝ)
    (hU1 : ∀ x y, U x y ≤ 1 / 2)
    (hI0 : ∀ x c, 0 ≤ I x c) (hI1 : ∀ x c, I x c ≤ 1)
    (hcutG : ∀ (S T : Finset Ω), |∑ x ∈ S, ∑ y ∈ T, (A x y - U x y)| ≤ δG) :
    -(2 * (Fintype.card K : ℝ) * δG) ≤
      ∑ x, ∑ y, ∑ c, (1 - 2 * A x y) * I x c * (1 - I y c) := by
  have hF : 0 ≤ ∑ x, ∑ y, ∑ c, (1 - 2 * U x y) * I x c * (1 - I y c) := by
    refine Finset.sum_nonneg (fun x _ ↦ Finset.sum_nonneg (fun y _ ↦ Finset.sum_nonneg (fun c _ ↦ ?_)))
    have h1 : 0 ≤ 1 - 2 * U x y := by linarith [hU1 x y]
    have h2 := hI0 x c
    have h3 : 0 ≤ 1 - I y c := by linarith [hI1 y c]
    positivity
  have tel : ∀ x y c, (1 - 2 * A x y) * I x c * (1 - I y c) - (1 - 2 * U x y) * I x c * (1 - I y c)
      = -2 * (I x c * (1 - I y c) * (A x y - U x y)) := by
    intro x y c; ring
  have b1 : |∑ c, ∑ x, ∑ y, I x c * (1 - I y c) * (A x y - U x y)| ≤ (Fintype.card K : ℝ) * δG :=
    abs_sum_le_card_mul' _ _ (fun c ↦ bilinear_abs_le (fun x y ↦ A x y - U x y) δG hcutG
      (fun x ↦ I x c) (fun y ↦ 1 - I y c) (fun x ↦ hI0 x c) (fun x ↦ hI1 x c)
      (fun y ↦ by linarith [hI1 y c]) (fun y ↦ by linarith [hI0 y c]))
  have hdiff : (∑ x, ∑ y, ∑ c, (1 - 2 * A x y) * I x c * (1 - I y c))
      - (∑ x, ∑ y, ∑ c, (1 - 2 * U x y) * I x c * (1 - I y c))
      = -2 * (∑ x, ∑ y, ∑ c, I x c * (1 - I y c) * (A x y - U x y)) := by
    have h : ∀ x y c, (1 - 2 * A x y) * I x c * (1 - I y c)
        = (1 - 2 * U x y) * I x c * (1 - I y c) + -2 * (I x c * (1 - I y c) * (A x y - U x y)) := by
      intro x y c; linarith [tel x y c]
    simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have r1 : (∑ c, ∑ x, ∑ y, I x c * (1 - I y c) * (A x y - U x y))
      = ∑ x, ∑ y, ∑ c, I x c * (1 - I y c) * (A x y - U x y) :=
    (sum3_rot (fun x y c ↦ I x c * (1 - I y c) * (A x y - U x y))).symm
  rw [r1] at b1
  have a1 := abs_le.1 b1
  linarith

end Erdos810.F6
