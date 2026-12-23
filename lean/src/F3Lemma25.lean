import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Lemma 2.5 (triangle bound) as a finite real inequality

Paper. Let Ω, K be finite, F : Ω×K → {0,1},
F' : Ω×K → [0,½] with |Σ_{A×B}(F − F')| ≤ ηm² for all A ⊆ Ω, B ⊆ K, and E : Ω×Ω → [0,1].
With d_F(x) = Σ_c F(x,c):
  Σ_{x,y} E(x,y) Σ_c F(x,c)F(y,c) ≥ Σ_{x,y} E(x,y)(d_F(x)+d_F(y))/2 − |K|·ΣE/4 − 3|Ω|ηm².

`lemma_2_5` proves it with one error parameter `δ` (= ηm²) and with F only assumed to take values
in [0,1] (a weaker hypothesis); `lemma_2_5_paper` is the literal statement (F ∈ {0,1}, error ηm²).

Proof: three replacements F → F' (first factor, second factor, and d_F → d_{F'}), each costing
≤ |Ω|·δ by the 0/1-extremality of bilinear forms (`bilinear_abs_le`), and the pointwise inequality
F'F' ≥ (F'+F')/2 − ¼ for F' ≤ ½.  Every swap is done row by row (f = E(·,y) or E(x,·) ∈ [0,1],
g ∈ {F(y,·), F'(x,·), 1} ⊆ [0,1]), so no division by |Ω| occurs and Ω = ∅ needs no special case.
-/

set_option autoImplicit false

namespace Erdos810.F3

/-- A linear form with weights in [0,1] is at most the sum of the positive coefficients. -/
theorem linear_le_pos {ι : Type*} (s : Finset ι) (a f : ι → ℝ) (hf0 : ∀ i, 0 ≤ f i)
    (hf1 : ∀ i, f i ≤ 1) : ∃ A ⊆ s, ∑ i ∈ s, f i * a i ≤ ∑ i ∈ A, a i := by
  refine ⟨s.filter (fun i ↦ 0 < a i), Finset.filter_subset _ _, ?_⟩
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum (fun i _ ↦ ?_)
  split_ifs with h
  · exact mul_le_of_le_one_left h.le (hf1 i)
  · exact mul_nonpos_of_nonneg_of_nonpos (hf0 i) (not_lt.1 h)

variable {Ω K : Type*} [Fintype Ω] [Fintype K]

/-- One-sided 0/1-extremality of a bilinear form. -/
theorem bilinear_le (D : Ω → K → ℝ) (δ : ℝ)
    (hD : ∀ (A : Finset Ω) (B : Finset K), ∑ x ∈ A, ∑ c ∈ B, D x c ≤ δ)
    (f : Ω → ℝ) (g : K → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hg0 : ∀ c, 0 ≤ g c) (hg1 : ∀ c, g c ≤ 1) :
    ∑ x, ∑ c, f x * g c * D x c ≤ δ := by
  have h1 : ∑ x, ∑ c, f x * g c * D x c = ∑ x, f x * ∑ c, g c * D x c := by
    refine Finset.sum_congr rfl (fun x _ ↦ ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun c _ ↦ by ring)
  obtain ⟨A, -, h2⟩ := linear_le_pos Finset.univ (fun x ↦ ∑ c, g c * D x c) f hf0 hf1
  have h3 : ∑ x ∈ A, ∑ c, g c * D x c = ∑ c, g c * ∑ x ∈ A, D x c := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun c _ ↦ by rw [Finset.mul_sum])
  obtain ⟨B, -, h4⟩ := linear_le_pos Finset.univ (fun c ↦ ∑ x ∈ A, D x c) g hg0 hg1
  have h5 : ∑ c ∈ B, ∑ x ∈ A, D x c = ∑ x ∈ A, ∑ c ∈ B, D x c := Finset.sum_comm
  have h6 := hD A B
  linarith

/-- **0/1-extremality of bilinear forms (rectangular).** If every rectangle sum of `D` is at most
`δ` in absolute value, so is every bilinear form `Σ f(x) g(c) D(x,c)` with `f, g ∈ [0,1]`. -/
theorem bilinear_abs_le (D : Ω → K → ℝ) (δ : ℝ)
    (hD : ∀ (A : Finset Ω) (B : Finset K), |∑ x ∈ A, ∑ c ∈ B, D x c| ≤ δ)
    (f : Ω → ℝ) (g : K → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hg0 : ∀ c, 0 ≤ g c) (hg1 : ∀ c, g c ≤ 1) :
    |∑ x, ∑ c, f x * g c * D x c| ≤ δ := by
  have up := bilinear_le D δ (fun A B ↦ (abs_le.1 (hD A B)).2) f g hf0 hf1 hg0 hg1
  have lo := bilinear_le (fun x c ↦ -D x c) δ (fun A B ↦ by
      have := (abs_le.1 (hD A B)).1
      simp only [Finset.sum_neg_distrib]
      linarith) f g hf0 hf1 hg0 hg1
  have e : ∑ x, ∑ c, f x * g c * -D x c = -∑ x, ∑ c, f x * g c * D x c := by
    simp only [mul_neg, Finset.sum_neg_distrib]
  rw [e] at lo
  rw [abs_le]
  constructor <;> linarith

/-- A sum of `|Ω|` terms each at most `δ` in absolute value. -/
theorem abs_sum_le_card_mul (h : Ω → ℝ) (δ : ℝ) (hh : ∀ y, |h y| ≤ δ) :
    |∑ y, h y| ≤ (Fintype.card Ω : ℝ) * δ :=
  calc |∑ y, h y| ≤ ∑ y, |h y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _y : Ω, δ := Finset.sum_le_sum (fun y _ ↦ hh y)
    _ = (Fintype.card Ω : ℝ) * δ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **Lemma 2.5 (triangle bound)**, with the error `ηm²` written as one number `δ`, and with
`F` only required to take values in `[0,1]`. -/
theorem lemma_2_5 (F F' : Ω → K → ℝ) (E : Ω → Ω → ℝ) (δ : ℝ)
    (hF0 : ∀ x c, 0 ≤ F x c) (hF1 : ∀ x c, F x c ≤ 1)
    (hF'0 : ∀ x c, 0 ≤ F' x c) (hF'1 : ∀ x c, F' x c ≤ 1 / 2)
    (hE0 : ∀ x y, 0 ≤ E x y) (hE1 : ∀ x y, E x y ≤ 1)
    (hcut : ∀ (A : Finset Ω) (B : Finset K), |∑ x ∈ A, ∑ c ∈ B, (F x c - F' x c)| ≤ δ) :
    (∑ x, ∑ y, E x y * (((∑ c, F x c) + ∑ c, F y c) / 2))
        - (Fintype.card K : ℝ) * (∑ x, ∑ y, E x y) / 4 - 3 * (Fintype.card Ω : ℝ) * δ
      ≤ ∑ x, ∑ y, E x y * ∑ c, F x c * F y c := by
  have hF'1' : ∀ x c, F' x c ≤ 1 := fun x c ↦ (hF'1 x c).trans (by norm_num)
  -- Step 1: the first factor F(x,c) → F'(x,c), row by row in y.
  have e1 : (∑ x, ∑ y, E x y * ∑ c, F x c * F y c) - (∑ x, ∑ y, E x y * ∑ c, F' x c * F y c)
      = ∑ y, ∑ x, ∑ c, E x y * F y c * (F x c - F' x c) := by
    have h : ∀ x y, E x y * ∑ c, F x c * F y c - E x y * ∑ c, F' x c * F y c
        = ∑ c, E x y * F y c * (F x c - F' x c) := by
      intro x y
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun c _ ↦ by ring)
    simp only [← Finset.sum_sub_distrib, h]
    exact Finset.sum_comm
  have b1 : |∑ y, ∑ x, ∑ c, E x y * F y c * (F x c - F' x c)| ≤ (Fintype.card Ω : ℝ) * δ :=
    abs_sum_le_card_mul _ δ (fun y ↦ bilinear_abs_le (fun x c ↦ F x c - F' x c) δ hcut
      (fun x ↦ E x y) (fun c ↦ F y c) (fun x ↦ hE0 x y) (fun x ↦ hE1 x y)
      (fun c ↦ hF0 y c) (fun c ↦ hF1 y c))
  -- Step 2: the second factor F(y,c) → F'(y,c), row by row in x.
  have e2 : (∑ x, ∑ y, E x y * ∑ c, F' x c * F y c) - (∑ x, ∑ y, E x y * ∑ c, F' x c * F' y c)
      = ∑ x, ∑ y, ∑ c, E x y * F' x c * (F y c - F' y c) := by
    have h : ∀ x y, E x y * ∑ c, F' x c * F y c - E x y * ∑ c, F' x c * F' y c
        = ∑ c, E x y * F' x c * (F y c - F' y c) := by
      intro x y
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun c _ ↦ by ring)
    simp only [← Finset.sum_sub_distrib, h]
  have b2 : |∑ x, ∑ y, ∑ c, E x y * F' x c * (F y c - F' y c)| ≤ (Fintype.card Ω : ℝ) * δ :=
    abs_sum_le_card_mul _ δ (fun x ↦ bilinear_abs_le (fun y c ↦ F y c - F' y c) δ hcut
      (fun y ↦ E x y) (fun c ↦ F' x c) (fun y ↦ hE0 x y) (fun y ↦ hE1 x y)
      (fun c ↦ hF'0 x c) (fun c ↦ hF'1' x c))
  -- Step 3: pointwise (½ − a)(½ − b) ≥ 0, i.e. ab ≥ (a+b)/2 − ¼.
  have b3 : (∑ x, ∑ y, E x y * (((∑ c, F' x c) + ∑ c, F' y c) / 2))
      - (Fintype.card K : ℝ) * (∑ x, ∑ y, E x y) / 4 ≤ ∑ x, ∑ y, E x y * ∑ c, F' x c * F' y c := by
    have pt : ∀ x y, E x y * (((∑ c, F' x c) + ∑ c, F' y c) / 2) - (Fintype.card K : ℝ) / 4 * E x y
        ≤ E x y * ∑ c, F' x c * F' y c := by
      intro x y
      have hs : ∑ c, ((F' x c + F' y c) / 2 - 1 / 4) ≤ ∑ c, F' x c * F' y c :=
        Finset.sum_le_sum (fun c _ ↦ by
          nlinarith [mul_nonneg (sub_nonneg.2 (hF'1 x c)) (sub_nonneg.2 (hF'1 y c))])
      have hc : ∑ c, ((F' x c + F' y c) / 2 - 1 / 4)
          = ((∑ c, F' x c) + ∑ c, F' y c) / 2 - (Fintype.card K : ℝ) / 4 := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul]
        ring
      rw [hc] at hs
      have := mul_le_mul_of_nonneg_left hs (hE0 x y)
      linarith
    have hsum : ∑ x, ∑ y, (E x y * (((∑ c, F' x c) + ∑ c, F' y c) / 2)
        - (Fintype.card K : ℝ) / 4 * E x y) ≤ ∑ x, ∑ y, E x y * ∑ c, F' x c * F' y c :=
      Finset.sum_le_sum (fun x _ ↦ Finset.sum_le_sum (fun y _ ↦ pt x y))
    have e3 : ∑ x, ∑ y, (E x y * (((∑ c, F' x c) + ∑ c, F' y c) / 2)
        - (Fintype.card K : ℝ) / 4 * E x y)
        = (∑ x, ∑ y, E x y * (((∑ c, F' x c) + ∑ c, F' y c) / 2))
          - (Fintype.card K : ℝ) / 4 * ∑ x, ∑ y, E x y := by
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [e3] at hsum
    linarith
  -- Step 4: d_{F'} → d_F in the main term (weight ½ each), rows in y resp. x, g ≡ 1.
  have b4a : |∑ x, ∑ y, E x y * ∑ c, (F x c - F' x c)| ≤ (Fintype.card Ω : ℝ) * δ := by
    rw [Finset.sum_comm]
    refine abs_sum_le_card_mul _ δ (fun y ↦ ?_)
    show |∑ x, E x y * ∑ c, (F x c - F' x c)| ≤ δ
    have h := bilinear_abs_le (fun x c ↦ F x c - F' x c) δ hcut (fun x ↦ E x y) (fun _ ↦ (1 : ℝ))
      (fun x ↦ hE0 x y) (fun x ↦ hE1 x y) (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl)
    have e : ∑ x, E x y * ∑ c, (F x c - F' x c) = ∑ x, ∑ c, E x y * 1 * (F x c - F' x c) :=
      Finset.sum_congr rfl (fun x _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun c _ ↦ by ring))
    rw [e]
    exact h
  have b4b : |∑ x, ∑ y, E x y * ∑ c, (F y c - F' y c)| ≤ (Fintype.card Ω : ℝ) * δ := by
    refine abs_sum_le_card_mul _ δ (fun x ↦ ?_)
    show |∑ y, E x y * ∑ c, (F y c - F' y c)| ≤ δ
    have h := bilinear_abs_le (fun y c ↦ F y c - F' y c) δ hcut (fun y ↦ E x y) (fun _ ↦ (1 : ℝ))
      (fun y ↦ hE0 x y) (fun y ↦ hE1 x y) (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl)
    have e : ∑ y, E x y * ∑ c, (F y c - F' y c) = ∑ y, ∑ c, E x y * 1 * (F y c - F' y c) :=
      Finset.sum_congr rfl (fun y _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun c _ ↦ by ring))
    rw [e]
    exact h
  have e4 : (∑ x, ∑ y, E x y * (((∑ c, F x c) + ∑ c, F y c) / 2))
      - (∑ x, ∑ y, E x y * (((∑ c, F' x c) + ∑ c, F' y c) / 2))
      = ((∑ x, ∑ y, E x y * ∑ c, (F x c - F' x c))
        + (∑ x, ∑ y, E x y * ∑ c, (F y c - F' y c))) / 2 := by
    have h : ∀ x y, E x y * (((∑ c, F x c) + ∑ c, F y c) / 2)
        - E x y * (((∑ c, F' x c) + ∑ c, F' y c) / 2)
        = (E x y * ∑ c, (F x c - F' x c) + E x y * ∑ c, (F y c - F' y c)) / 2 := by
      intro x y
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      ring
    rw [← Finset.sum_sub_distrib]
    simp only [← Finset.sum_sub_distrib, h]
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl (fun x _ ↦ ?_)
    rw [← Finset.sum_add_distrib, Finset.sum_div]
  have a1 := abs_le.1 b1
  have a2 := abs_le.1 b2
  have a4 := abs_le.1 b4a
  have a5 := abs_le.1 b4b
  linarith

/-- **Lemma 2.5, literal form**: F : Ω×K → {0,1}, F' : Ω×K → [0,½], error ηm². -/
theorem lemma_2_5_paper (F : Ω → K → ℝ) (hF : ∀ x c, F x c = 0 ∨ F x c = 1)
    (F' : Ω → K → ℝ) (hF' : ∀ x c, F' x c ∈ Set.Icc (0 : ℝ) (1 / 2)) (η m : ℝ)
    (hcut : ∀ (A : Finset Ω) (B : Finset K), |∑ x ∈ A, ∑ c ∈ B, (F x c - F' x c)| ≤ η * m ^ 2)
    (E : Ω → Ω → ℝ) (hE : ∀ x y, E x y ∈ Set.Icc (0 : ℝ) 1) :
    ∑ x, ∑ y, E x y * ∑ c, F x c * F y c ≥
      (∑ x, ∑ y, E x y * (((∑ c, F x c) + ∑ c, F y c) / 2))
        - (Fintype.card K : ℝ) * (∑ x, ∑ y, E x y) / 4 - 3 * (Fintype.card Ω : ℝ) * η * m ^ 2 := by
  have h := lemma_2_5 F F' E (η * m ^ 2)
    (fun x c ↦ by rcases hF x c with h | h <;> rw [h]; norm_num)
    (fun x c ↦ by rcases hF x c with h | h <;> rw [h]; norm_num)
    (fun x c ↦ (hF' x c).1) (fun x c ↦ (hF' x c).2) (fun x y ↦ (hE x y).1) (fun x y ↦ (hE x y).2)
    hcut
  have e : 3 * (Fintype.card Ω : ℝ) * (η * m ^ 2) = 3 * (Fintype.card Ω : ℝ) * η * m ^ 2 := by ring
  rw [e] at h
  exact h

end Erdos810.F3
