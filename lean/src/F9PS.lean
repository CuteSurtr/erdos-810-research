import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! # Lemma PS, fractional PS and K1ₙ (§2.1–2.2, unnormalised)

F : V × V → [0,1] symmetric (diagonal arbitrary), f̂_x = Σ_y F_xy, T̂_x = Σ_{y,z} F_xy F_xz F_yz; all sums over all
ordered indices including diagonals.  Real division by 0 is 0 in Lean, which is the convention "Τ/f := 0 if f = 0".
* `fracPS`  for w ∈ [0,1]^V: 3Σ_{x,y}F_xy w_x w_y ≤ Σ_x w_x f̂_x + (Σ_x w_x)² + Σ_x w_x T̂_x/f̂_x
            (the proof of Lemma PS run with weights: α_x = Σ_y F_xy w_y, β_x = f̂_x − α_x; no Σ(w − w²) term).
* `fracPS_lead` step 2 (extra + Σ_x (w_x − w_x²)); `PS` the set form (step 1, literal).
* `K1n`     for ν ∈ [0,1]^{V×Z}: Σ FFF + 3Σ F_xy ν_xc(1−ν_yc) + Σ_c(Σ_x ν_xc)² ≥ 2Σ f̂² − 3|V|Σ|f̂ − ĝ|, ĝ_x = Σ_c ν_xc;
  `K1n_lead` step 3 (|V| = |Z| = n, extra −n²/4).
Only Mathlib is imported.
-/

set_option autoImplicit false

open Finset

namespace Erdos810.F9

variable {V : Type*} [Fintype V]

/-- Step (i): α > 0, α ≤ f, 0 ≤ Tw ≤ T, Tw ≤ α² ⇒ −(f − α) − T/f ≤ −Tw/α. -/
theorem ps_step1 (α f T Tw : ℝ) (hα : 0 < α) (hαf : α ≤ f) (hTw0 : 0 ≤ Tw) (hTwT : Tw ≤ T)
    (hTwα : Tw ≤ α ^ 2) : -(f - α) - T / f ≤ -(Tw / α) := by
  have hf : 0 < f := lt_of_lt_of_le hα hαf
  have hαne : α ≠ 0 := hα.ne'
  have hfne : f ≠ 0 := hf.ne'
  have h1 : Tw / α = Tw / f + Tw * (f - α) / (α * f) := by
    field_simp
    ring
  have hfa : 0 ≤ f - α := by linarith
  have h2 : Tw * (f - α) / (α * f) ≤ f - α := by
    rw [div_le_iff₀ (mul_pos hα hf)]
    have h3 : Tw ≤ α * f := le_trans hTwα (by nlinarith)
    nlinarith [mul_le_mul_of_nonneg_left h3 hfa]
  have h3 : Tw / f ≤ T / f := div_le_div_of_nonneg_right hTwT hf.le
  linarith

/-- 2g ≤ g(b/a + a/b) for g, a, b ≥ 0 when a = 0 or b = 0 forces g = 0. -/
theorem pair_ineq (g a b : ℝ) (hg : 0 ≤ g) (ha : 0 ≤ a) (hb : 0 ≤ b) (hga : a = 0 → g = 0)
    (hgb : b = 0 → g = 0) : 2 * g ≤ g * (b / a) + g * (a / b) := by
  rcases eq_or_lt_of_le ha with h | h
  · rw [hga h.symm]; simp
  rcases eq_or_lt_of_le hb with h' | h'
  · rw [hgb h'.symm]; simp
  have k : 2 ≤ b / a + a / b := by
    rw [div_add_div _ _ h.ne' h'.ne', le_div_iff₀ (mul_pos h h')]
    nlinarith [sq_nonneg (a - b)]
  nlinarith [mul_le_mul_of_nonneg_left k hg]

/-- **Fractional Lemma PS** (§2.1 with weights; stronger than `fracPS_lead`). -/
theorem fracPS (F : V → V → ℝ) (hs : ∀ x y, F x y = F y x) (h0 : ∀ x y, 0 ≤ F x y)
    (h1 : ∀ x y, F x y ≤ 1) (w : V → ℝ) (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1) :
    3 * ∑ x, ∑ y, F x y * w x * w y ≤
      ∑ x, w x * ∑ y, F x y + (∑ x, w x) ^ 2
        + ∑ x, w x * ((∑ y, ∑ z, F x y * F x z * F y z) / ∑ y, F x y) := by
  obtain ⟨s, hsd⟩ : ∃ s : ℝ, s = ∑ x, w x := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ : ∃ α : V → ℝ, ∀ x, α x = ∑ y, F x y * w y := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : V → ℝ, ∀ x, f x = ∑ y, F x y := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : V → ℝ, ∀ x, T x = ∑ y, ∑ z, F x y * F x z * F y z := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨Tw, hTw⟩ : ∃ Tw : V → ℝ, ∀ x, Tw x = ∑ y, ∑ z, F x y * F x z * F y z * w y * w z :=
    ⟨_, fun _ ↦ rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : V → ℝ, ∀ x, P x = ∑ y, F x y * w y * α y := ⟨_, fun _ ↦ rfl⟩
  have hs0 : 0 ≤ s := by rw [hsd]; exact sum_nonneg fun x _ ↦ hw0 x
  have hα0 : ∀ x, 0 ≤ α x := fun x ↦ by
    rw [hα]; exact sum_nonneg fun y _ ↦ mul_nonneg (h0 x y) (hw0 y)
  have hf0 : ∀ x, 0 ≤ f x := fun x ↦ by rw [hf]; exact sum_nonneg fun y _ ↦ h0 x y
  have hαf : ∀ x, α x ≤ f x := fun x ↦ by
    rw [hα, hf]
    exact sum_le_sum fun y _ ↦ by nlinarith [h0 x y, hw1 y]
  have hFFF : ∀ x y z, 0 ≤ F x y * F x z * F y z := fun x y z ↦
    mul_nonneg (mul_nonneg (h0 x y) (h0 x z)) (h0 y z)
  have hT0 : ∀ x, 0 ≤ T x := fun x ↦ by
    rw [hT]; exact sum_nonneg fun y _ ↦ sum_nonneg fun z _ ↦ hFFF x y z
  have hTw0 : ∀ x, 0 ≤ Tw x := fun x ↦ by
    rw [hTw]
    exact sum_nonneg fun y _ ↦ sum_nonneg fun z _ ↦
      mul_nonneg (mul_nonneg (hFFF x y z) (hw0 y)) (hw0 z)
  have hTwT : ∀ x, Tw x ≤ T x := fun x ↦ by
    rw [hTw, hT]
    refine sum_le_sum fun y _ ↦ sum_le_sum fun z _ ↦ ?_
    have hwz : w y * w z ≤ 1 := by nlinarith [hw0 y, hw0 z, hw1 y, hw1 z]
    have := mul_le_mul_of_nonneg_left hwz (hFFF x y z)
    nlinarith
  have hTwα : ∀ x, Tw x ≤ α x ^ 2 := fun x ↦ by
    rw [hTw, sq, hα, sum_mul_sum]
    refine sum_le_sum fun y _ ↦ sum_le_sum fun z _ ↦ ?_
    have hc : 0 ≤ F x y * w y * (F x z * w z) :=
      mul_nonneg (mul_nonneg (h0 x y) (hw0 y)) (mul_nonneg (h0 x z) (hw0 z))
    have := mul_le_mul_of_nonneg_left (h1 y z) hc
    nlinarith
  -- step (ii): Tw_x ≥ α_x² − sα_x + P_x
  have hstep2 : ∀ x, α x ^ 2 - s * α x + P x ≤ Tw x := fun x ↦ by
    have key : ∀ y z, F x y * w y * (F x z * w z) + F x y * w y * (F y z * w z) - F x y * w y * w z
        ≤ F x y * F x z * F y z * w y * w z := fun y z ↦ by
      have hp : F x z + F y z - 1 ≤ F x z * F y z := by
        nlinarith [mul_nonneg (sub_nonneg.2 (h1 x z)) (sub_nonneg.2 (h1 y z))]
      have hc : 0 ≤ F x y * w y * w z := mul_nonneg (mul_nonneg (h0 x y) (hw0 y)) (hw0 z)
      nlinarith [mul_le_mul_of_nonneg_left hp hc]
    have hsum := sum_le_sum fun y (_ : y ∈ (univ : Finset V)) ↦
      sum_le_sum fun z (_ : z ∈ (univ : Finset V)) ↦ key y z
    rw [← hTw x] at hsum
    have ea : ∑ y, ∑ z, F x y * w y * (F x z * w z) = α x ^ 2 := by
      rw [sq, hα x, sum_mul_sum]
    have eb : ∑ y, ∑ z, F x y * w y * (F y z * w z) = P x := by
      rw [hP x]
      refine sum_congr rfl fun y _ ↦ ?_
      rw [hα y, mul_sum]
    have ec0 : s * α x = (∑ y, F x y * w y) * ∑ z, w z := by
      rw [hsd, hα x, mul_comm]
    have ec : ∑ y, ∑ z, F x y * w y * w z = s * α x := by
      rw [ec0, sum_mul_sum]
    have e : ∑ y, ∑ z, (F x y * w y * (F x z * w z) + F x y * w y * (F y z * w z)
        - F x y * w y * w z) = α x ^ 2 - s * α x + P x := by
      simp only [sum_add_distrib, sum_sub_distrib]
      rw [ea, eb, ec]
      ring
    linarith
  -- pointwise bound
  have hpt : ∀ x, w x * (2 * α x - (f x - α x) - T x / f x) ≤ w x * (α x + s - P x / α x) := by
    intro x
    by_cases hαx : α x = 0
    · rw [hαx, div_zero]
      have hq : 0 ≤ T x / f x := div_nonneg (hT0 x) (hf0 x)
      nlinarith [hw0 x, hf0 x, mul_nonneg (hw0 x) hq, mul_nonneg (hw0 x) (hf0 x),
        mul_nonneg (hw0 x) hs0]
    · have hαpos : 0 < α x := lt_of_le_of_ne (hα0 x) (Ne.symm hαx)
      have hne : α x ≠ 0 := hαx
      have i1 := ps_step1 (α x) (f x) (T x) (Tw x) hαpos (hαf x) (hTw0 x) (hTwT x) (hTwα x)
      have i2 : α x - s + P x / α x ≤ Tw x / α x := by
        have h := div_le_div_of_nonneg_right (hstep2 x) hαpos.le
        have e : (α x ^ 2 - s * α x + P x) / α x = α x - s + P x / α x := by
          field_simp
        linarith
      have h3 : 2 * α x - (f x - α x) - T x / f x ≤ α x + s - P x / α x := by linarith
      exact mul_le_mul_of_nonneg_left h3 (hw0 x)
  -- step (iv): symmetrisation
  have hL : ∑ x, ∑ y, F x y * w x * w y = ∑ x, w x * α x := by
    refine sum_congr rfl fun x _ ↦ ?_
    rw [hα x, mul_sum]
    exact sum_congr rfl fun y _ ↦ by ring
  have hQ : ∑ x, w x * (P x / α x) = ∑ x, ∑ y, F x y * w x * w y * (α y / α x) := by
    refine sum_congr rfl fun x _ ↦ ?_
    rw [hP x, sum_div, mul_sum]
    exact sum_congr rfl fun y _ ↦ by ring
  have hsym : ∑ x, w x * α x ≤ ∑ x, w x * (P x / α x) := by
    have hpair : ∀ x y, 2 * (F x y * w x * w y) ≤
        F x y * w x * w y * (α y / α x) + F x y * w x * w y * (α x / α y) := by
      intro x y
      have hg : 0 ≤ F x y * w x * w y := mul_nonneg (mul_nonneg (h0 x y) (hw0 x)) (hw0 y)
      have hxy : F x y * w y ≤ α x := by
        rw [hα x]
        exact single_le_sum (f := fun z ↦ F x z * w z)
          (fun z _ ↦ mul_nonneg (h0 x z) (hw0 z)) (mem_univ y)
      have hyx : F y x * w x ≤ α y := by
        rw [hα y]
        exact single_le_sum (f := fun z ↦ F y z * w z)
          (fun z _ ↦ mul_nonneg (h0 y z) (hw0 z)) (mem_univ x)
      refine pair_ineq _ _ _ hg (hα0 x) (hα0 y) (fun hax ↦ ?_) (fun hay ↦ ?_)
      · have : F x y * w y = 0 :=
          le_antisymm (by linarith) (mul_nonneg (h0 x y) (hw0 y))
        calc F x y * w x * w y = w x * (F x y * w y) := by ring
          _ = 0 := by rw [this, mul_zero]
      · have : F y x * w x = 0 :=
          le_antisymm (by linarith) (mul_nonneg (h0 y x) (hw0 x))
        calc F x y * w x * w y = (F y x * w x) * w y := by rw [hs x y]
          _ = 0 := by rw [this, zero_mul]
    have hs1 := sum_le_sum fun x (_ : x ∈ (univ : Finset V)) ↦
      sum_le_sum fun y (_ : y ∈ (univ : Finset V)) ↦ hpair x y
    have hswap : ∑ x, ∑ y, F x y * w x * w y * (α x / α y) =
        ∑ x, ∑ y, F x y * w x * w y * (α y / α x) := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
      rw [hs y x]
      ring
    simp only [sum_add_distrib, ← mul_sum] at hs1
    rw [hswap, hL] at hs1
    rw [hQ]
    linarith
  -- assemble
  have hsum := sum_le_sum fun x (_ : x ∈ (univ : Finset V)) ↦ hpt x
  have e1 : ∑ x, w x * (2 * α x - (f x - α x) - T x / f x) =
      3 * ∑ x, w x * α x - ∑ x, w x * f x - ∑ x, w x * (T x / f x) := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ ↦ by ring
  have e2 : ∑ x, w x * (α x + s - P x / α x) =
      ∑ x, w x * α x + s * s - ∑ x, w x * (P x / α x) := by
    have es : s * s = ∑ x, w x * s := by rw [← sum_mul, ← hsd]
    rw [es, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ ↦ by ring
  have gL : ∑ x, ∑ y, F x y * w x * w y = ∑ x, w x * α x := hL
  have gf : ∑ x, w x * ∑ y, F x y = ∑ x, w x * f x := sum_congr rfl fun x _ ↦ by rw [hf x]
  have gT : ∑ x, w x * ((∑ y, ∑ z, F x y * F x z * F y z) / ∑ y, F x y) =
      ∑ x, w x * (T x / f x) := sum_congr rfl fun x _ ↦ by rw [hT x, hf x]
  rw [gL, gf, gT, ← hsd]
  linarith [hsum, e1, e2, hsym]

/-- step 2 (fractional PS with the extra + Σ_x (w_x − w_x²) ≥ 0). -/
theorem fracPS_lead (F : V → V → ℝ) (hs : ∀ x y, F x y = F y x) (h0 : ∀ x y, 0 ≤ F x y)
    (h1 : ∀ x y, F x y ≤ 1) (w : V → ℝ) (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1) :
    3 * ∑ x, ∑ y, F x y * w x * w y ≤
      ∑ x, w x * ∑ y, F x y + (∑ x, w x) ^ 2
        + ∑ x, w x * ((∑ y, ∑ z, F x y * F x z * F y z) / ∑ y, F x y)
        + ∑ x, (w x - w x ^ 2) := by
  have h := fracPS F hs h0 h1 w hw0 hw1
  have hd : 0 ≤ ∑ x, (w x - w x ^ 2) :=
    sum_nonneg fun x _ ↦ by nlinarith [hw0 x, hw1 x]
  linarith

/-- Σ_x [x ∈ A]·g x = Σ_{x∈A} g x. -/
theorem sum_ind [DecidableEq V] (A : Finset V) (g : V → ℝ) :
    ∑ x, (if x ∈ A then (1 : ℝ) else 0) * g x = ∑ x ∈ A, g x := by
  simp only [ite_mul, one_mul, zero_mul]
  rw [sum_ite_mem, univ_inter]

/-- **Lemma PS** (§2.1, unnormalised; step 1, literally):
3Σ_{x,y∈A}F_xy ≤ Σ_{x∈A} f̂_x + |A|² + Σ_{x∈A, f̂_x>0} T̂_x/f̂_x. -/
theorem PS (F : V → V → ℝ) (hs : ∀ x y, F x y = F y x) (h0 : ∀ x y, 0 ≤ F x y)
    (h1 : ∀ x y, F x y ≤ 1) (A : Finset V) :
    3 * ∑ x ∈ A, ∑ y ∈ A, F x y ≤
      ∑ x ∈ A, ∑ y, F x y + (A.card : ℝ) ^ 2
        + ∑ x ∈ A.filter (fun x ↦ 0 < ∑ y, F x y),
            (∑ y, ∑ z, F x y * F x z * F y z) / ∑ y, F x y := by
  classical
  have h := fracPS F hs h0 h1 (fun x ↦ if x ∈ A then (1 : ℝ) else 0)
    (fun x ↦ by beta_reduce; split_ifs <;> norm_num) (fun x ↦ by beta_reduce; split_ifs <;> norm_num)
  beta_reduce at h
  have a1 : ∑ x, ∑ y, F x y * (if x ∈ A then (1 : ℝ) else 0) * (if y ∈ A then (1 : ℝ) else 0) =
      ∑ x ∈ A, ∑ y ∈ A, F x y := by
    have : ∀ x, ∑ y, F x y * (if x ∈ A then (1 : ℝ) else 0) * (if y ∈ A then (1 : ℝ) else 0) =
        (if x ∈ A then (1 : ℝ) else 0) * ∑ y ∈ A, F x y := fun x ↦ by
      rw [← sum_ind A (fun y ↦ F x y), mul_sum]
      exact sum_congr rfl fun y _ ↦ by ring
    rw [sum_congr rfl fun x _ ↦ this x]
    exact sum_ind A (fun x ↦ ∑ y ∈ A, F x y)
  have a2 : ∑ x, (if x ∈ A then (1 : ℝ) else 0) * ∑ y, F x y = ∑ x ∈ A, ∑ y, F x y :=
    sum_ind A (fun x ↦ ∑ y, F x y)
  have a3 : ∑ x, (if x ∈ A then (1 : ℝ) else 0) = (A.card : ℝ) := by
    have := sum_ind A (fun _ ↦ (1 : ℝ))
    simp only [mul_one] at this
    rw [this, sum_const, nsmul_eq_mul, mul_one]
  have a4 : ∑ x, (if x ∈ A then (1 : ℝ) else 0) * ((∑ y, ∑ z, F x y * F x z * F y z) / ∑ y, F x y) =
      ∑ x ∈ A.filter (fun x ↦ 0 < ∑ y, F x y), (∑ y, ∑ z, F x y * F x z * F y z) / ∑ y, F x y := by
    rw [sum_ind A (fun x ↦ (∑ y, ∑ z, F x y * F x z * F y z) / ∑ y, F x y), sum_filter_of_ne]
    intro x _ hx
    have hf0 : 0 ≤ ∑ y, F x y := sum_nonneg fun y _ ↦ h0 x y
    rcases eq_or_lt_of_le hf0 with he | he
    · exact absurd (by rw [← he, div_zero]) hx
    · exact he
  rw [a1, a2, a3, a4] at h
  exact h

/-- **K1ₙ** (§2.2, unnormalised, fractional ν ∈ [0,1], any finite colour type Z; stronger than the
step 3: no −n²/4):
Σ_{x,y,z}F_xyF_xzF_yz + 3Σ_{x,y,c}F_xyν_xc(1−ν_yc) + Σ_c(Σ_xν_xc)² ≥ 2Σ_x f̂_x² − 3|V|Σ_x|f̂_x − ĝ_x|. -/
theorem K1n {Z : Type*} [Fintype Z] (F : V → V → ℝ) (hs : ∀ x y, F x y = F y x)
    (h0 : ∀ x y, 0 ≤ F x y) (h1 : ∀ x y, F x y ≤ 1) (ν : V → Z → ℝ) (hν0 : ∀ x c, 0 ≤ ν x c)
    (hν1 : ∀ x c, ν x c ≤ 1) :
    2 * ∑ x, (∑ y, F x y) ^ 2 - 3 * (Fintype.card V : ℝ) * ∑ x, |∑ y, F x y - ∑ c, ν x c| ≤
      ∑ x, ∑ y, ∑ z, F x y * F x z * F y z + 3 * ∑ x, ∑ y, ∑ c, F x y * ν x c * (1 - ν y c)
        + ∑ c, (∑ x, ν x c) ^ 2 := by
  obtain ⟨f, hf⟩ : ∃ f : V → ℝ, ∀ x, f x = ∑ y, F x y := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : V → ℝ, ∀ x, T x = ∑ y, ∑ z, F x y * F x z * F y z := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : V → ℝ, ∀ x, g x = ∑ c, ν x c := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = (Fintype.card V : ℝ) := ⟨_, rfl⟩
  have hf0 : ∀ x, 0 ≤ f x := fun x ↦ by rw [hf]; exact sum_nonneg fun y _ ↦ h0 x y
  have hfn : ∀ x, f x ≤ n := fun x ↦ by
    rw [hf, hn]
    calc ∑ y, F x y ≤ ∑ _y : V, (1 : ℝ) := sum_le_sum fun y _ ↦ h1 x y
      _ = (Fintype.card V : ℝ) := by rw [sum_const, card_univ, nsmul_eq_mul, mul_one]
  have hT0 : ∀ x, 0 ≤ T x := fun x ↦ by
    rw [hT]
    exact sum_nonneg fun y _ ↦ sum_nonneg fun z _ ↦
      mul_nonneg (mul_nonneg (h0 x y) (h0 x z)) (h0 y z)
  have hTf : ∀ x, T x ≤ f x ^ 2 := fun x ↦ by
    rw [hT, sq, hf, sum_mul_sum]
    refine sum_le_sum fun y _ ↦ sum_le_sum fun z _ ↦ ?_
    have := mul_le_mul_of_nonneg_left (h1 y z) (mul_nonneg (h0 x y) (h0 x z))
    linarith
  -- for each colour, summed
  have hPS : ∀ c, 3 * ∑ x, ∑ y, F x y * ν x c * ν y c ≤
      ∑ x, ν x c * f x + (∑ x, ν x c) ^ 2 + ∑ x, ν x c * (T x / f x) := fun c ↦ by
    have h := fracPS F hs h0 h1 (fun x ↦ ν x c) (fun x ↦ hν0 x c) (fun x ↦ hν1 x c)
    simp only [← hf, ← hT] at h
    exact h
  have hPSs := sum_le_sum fun c (_ : c ∈ (univ : Finset Z)) ↦ hPS c
  rw [← mul_sum, sum_add_distrib, sum_add_distrib] at hPSs
  have i1 : ∑ c, ∑ x, ν x c * f x = ∑ x, f x * g x := by
    rw [sum_comm]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [hg x, mul_sum]
    exact sum_congr rfl fun c _ ↦ by ring
  have i2 : ∑ c, ∑ x, ν x c * (T x / f x) = ∑ x, g x * (T x / f x) := by
    rw [sum_comm]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [hg x, sum_mul]
  have i3 : ∑ x, ∑ y, ∑ c, F x y * ν x c * (1 - ν y c) =
      ∑ x, f x * g x - ∑ c, ∑ x, ∑ y, F x y * ν x c * ν y c := by
    have a : ∑ x, ∑ y, ∑ c, F x y * ν x c * (1 - ν y c) =
        ∑ x, ∑ y, ∑ c, F x y * ν x c - ∑ x, ∑ y, ∑ c, F x y * ν x c * ν y c := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun y _ ↦ ?_
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun c _ ↦ by ring
    have b : ∑ x, ∑ y, ∑ c, F x y * ν x c = ∑ x, f x * g x := by
      refine sum_congr rfl fun x _ ↦ ?_
      rw [hf x, hg x, sum_mul_sum]
    have d : ∑ x, ∑ y, ∑ c, F x y * ν x c * ν y c = ∑ c, ∑ x, ∑ y, F x y * ν x c * ν y c := by
      calc ∑ x, ∑ y, ∑ c, F x y * ν x c * ν y c = ∑ x, ∑ c, ∑ y, F x y * ν x c * ν y c :=
            sum_congr rfl fun x _ ↦ sum_comm
        _ = ∑ c, ∑ x, ∑ y, F x y * ν x c * ν y c := sum_comm
    rw [a, b, d]
  have i4 : ∑ x, ∑ y, ∑ z, F x y * F x z * F y z = ∑ x, T x :=
    sum_congr rfl fun x _ ↦ (hT x).symm
  -- pointwise
  have hpt : ∀ x, 2 * f x ^ 2 - 3 * n * |f x - g x| ≤ 2 * (f x * g x) + T x - g x * (T x / f x) := by
    intro x
    rcases eq_or_lt_of_le (hf0 x) with he | he
    · have hf2 : f x ^ 2 = 0 := by rw [← he]; ring
      have hTx : T x = 0 := le_antisymm (by linarith [hTf x]) (hT0 x)
      rw [← he, hTx, div_zero]
      have : 0 ≤ n * |0 - g x| := mul_nonneg (by rw [hn]; positivity) (abs_nonneg _)
      nlinarith
    · obtain ⟨q, hq⟩ : ∃ q, q = T x / f x := ⟨_, rfl⟩
      rw [← hq]
      have hqT : T x = q * f x := by rw [hq, div_mul_cancel₀ _ he.ne']
      have hq0 : 0 ≤ q := by rw [hq]; exact div_nonneg (hT0 x) he.le
      have hqf : q ≤ f x := by
        rw [hq, div_le_iff₀ he]; nlinarith [hTf x]
      rw [hqT]
      rcases abs_cases (f x - g x) with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [ha]
        have k : 2 * f x - q ≤ 3 * n := by linarith [hfn x]
        nlinarith [mul_le_mul_of_nonneg_left k hb]
      · rw [ha]
        have k : q - 2 * f x ≤ 3 * n := by linarith [hfn x, hf0 x]
        nlinarith [mul_le_mul_of_nonneg_left k (by linarith : (0 : ℝ) ≤ g x - f x)]
  have hpts := sum_le_sum fun x (_ : x ∈ (univ : Finset V)) ↦ hpt x
  have s1 : ∑ x, (2 * f x ^ 2 - 3 * n * |f x - g x|) = 2 * ∑ x, f x ^ 2 - 3 * n * ∑ x, |f x - g x| := by
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum]
  have s2 : ∑ x, (2 * (f x * g x) + T x - g x * (T x / f x)) =
      2 * ∑ x, f x * g x + ∑ x, T x - ∑ x, g x * (T x / f x) := by
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum]
  rw [s1, s2] at hpts
  -- rewrite the goal
  have gf : ∑ x, (∑ y, F x y) ^ 2 = ∑ x, f x ^ 2 := sum_congr rfl fun x _ ↦ by rw [hf x]
  have ga : ∑ x, |∑ y, F x y - ∑ c, ν x c| = ∑ x, |f x - g x| :=
    sum_congr rfl fun x _ ↦ by rw [hf x, hg x]
  rw [gf, ga, ← hn, i4, i3]
  rw [i1, i2] at hPSs
  linarith

/-- step 3 (|V| = |Z| = n, with the extra −n²/4). -/
theorem K1n_lead {Z : Type*} [Fintype Z] (n : ℕ) (hV : Fintype.card V = n) (hZ : Fintype.card Z = n)
    (F : V → V → ℝ) (hs : ∀ x y, F x y = F y x)
    (h0 : ∀ x y, 0 ≤ F x y) (h1 : ∀ x y, F x y ≤ 1) (ν : V → Z → ℝ) (hν0 : ∀ x c, 0 ≤ ν x c)
    (hν1 : ∀ x c, ν x c ≤ 1) :
    2 * ∑ x, (∑ y, F x y) ^ 2 - 3 * (n : ℝ) * ∑ x, |∑ y, F x y - ∑ c, ν x c| - (n : ℝ) ^ 2 / 4 ≤
      ∑ x, ∑ y, ∑ z, F x y * F x z * F y z + 3 * ∑ x, ∑ y, ∑ c, F x y * ν x c * (1 - ν y c)
        + ∑ c, (∑ x, ν x c) ^ 2 := by
  have _hZ := hZ
  have h := K1n F hs h0 h1 ν hν0 hν1
  rw [hV] at h
  have : (0 : ℝ) ≤ (n : ℝ) ^ 2 / 4 := by positivity
  linarith

end Erdos810.F9
