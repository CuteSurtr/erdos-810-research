import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The Fourier side of the crossed operator

For a finite field `F`, a primitive additive character `ψ`, a finite set `E ⊆ F × F` and a finite
family of crossed involutions `τ_a(x, y) = ((y - b a) / a, a x + b a)`, `a ∈ A`, the number of
pairs `(a, u)` with `u, τ_a u ∈ E` is bounded below by its main term minus `λ` times the energy
of the nonconstant Fourier coefficients, where `λ ^ 4` bounds a fourth moment of every block.
-/

set_option autoImplicit false

open Finset
open scoped ComplexConjugate

namespace PolySupp

theorem le_of_sq_le {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra hlt
  push_neg at hlt
  nlinarith

/-- Two applications of the Cauchy-Schwarz inequality: a bilinear form is bounded by the fourth
root of the sum of the squared entries of the Gram matrix of the columns. -/
theorem quartic_bound {I J : Type*} [Fintype I] [Fintype J] (M : I → J → ℂ) (u : I → ℂ)
    (v : J → ℂ) {L : ℝ} (hL : 0 ≤ L)
    (hM : ∑ j, ∑ k, ‖∑ i, M i j * conj (M i k)‖ ^ 2 ≤ L ^ 4) :
    ‖∑ i, ∑ j, conj (u i) * M i j * v j‖ ≤ L * ((∑ i, ‖u i‖ ^ 2) + ∑ j, ‖v j‖ ^ 2) / 2 := by
  set U : ℝ := ∑ i, ‖u i‖ ^ 2 with hU
  set V : ℝ := ∑ j, ‖v j‖ ^ 2 with hV
  set w : I → ℂ := fun i => ∑ j, M i j * v j with hw
  set G : J → J → ℂ := fun j k => ∑ i, M i j * conj (M i k) with hG
  have hU0 : 0 ≤ U := sum_nonneg fun i _ => by positivity
  have hV0 : 0 ≤ V := sum_nonneg fun i _ => by positivity
  set S : ℝ := ∑ i, ‖w i‖ ^ 2 with hSdef
  have hS0 : 0 ≤ S := sum_nonneg fun i _ => by positivity
  have h1 : (S : ℂ) = ∑ j, ∑ k, v j * conj (v k) * G j k := by
    calc (S : ℂ) = ∑ i, w i * conj (w i) := by
          rw [hSdef]
          push_cast
          exact sum_congr rfl fun i _ => (Complex.mul_conj' (w i)).symm
      _ = ∑ i, ∑ j, ∑ k, v j * conj (v k) * (M i j * conj (M i k)) := by
          refine sum_congr rfl fun i _ => ?_
          simp only [hw, map_sum, map_mul, sum_mul_sum]
          refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
          ring
      _ = ∑ j, ∑ i, ∑ k, v j * conj (v k) * (M i j * conj (M i k)) := sum_comm
      _ = ∑ j, ∑ k, ∑ i, v j * conj (v k) * (M i j * conj (M i k)) :=
          sum_congr rfl fun j _ => sum_comm
      _ = ∑ j, ∑ k, v j * conj (v k) * G j k := by
          refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
          rw [hG, mul_sum]
  have h2 : S ≤ ∑ j, ∑ k, (‖v j‖ * ‖v k‖) * ‖G j k‖ := by
    have h3 : S = ‖(S : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hS0]
    rw [h3, h1]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => (norm_sum_le _ _).trans
      (sum_le_sum fun k _ => ?_))
    rw [norm_mul, norm_mul, RCLike.norm_conj]
  have h4 : (∑ j, ∑ k, (‖v j‖ * ‖v k‖) * ‖G j k‖) ^ 2 ≤ V ^ 2 * L ^ 4 := by
    have e1 : ∑ j, ∑ k, (‖v j‖ * ‖v k‖) * ‖G j k‖
        = ∑ x : J × J, (‖v x.1‖ * ‖v x.2‖) * ‖G x.1 x.2‖ :=
      (Fintype.sum_prod_type' (fun j k => (‖v j‖ * ‖v k‖) * ‖G j k‖)).symm
    have e2 : ∑ x : J × J, (‖v x.1‖ * ‖v x.2‖) ^ 2 = V ^ 2 := by
      rw [Fintype.sum_prod_type' (fun j k => (‖v j‖ * ‖v k‖) ^ 2), sq V, hV, sum_mul_sum]
      exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => mul_pow _ _ _
    have e3 : ∑ x : J × J, ‖G x.1 x.2‖ ^ 2 = ∑ j, ∑ k, ‖G j k‖ ^ 2 :=
      Fintype.sum_prod_type' (fun j k => ‖G j k‖ ^ 2)
    rw [e1]
    refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    rw [e2, e3]
    exact mul_le_mul_of_nonneg_left hM (by positivity)
  have h5 : S ≤ V * L ^ 2 := by
    refine le_of_sq_le (by positivity) ?_
    calc S ^ 2 ≤ (∑ j, ∑ k, (‖v j‖ * ‖v k‖) * ‖G j k‖) ^ 2 :=
          pow_le_pow_left₀ hS0 h2 2
      _ ≤ V ^ 2 * L ^ 4 := h4
      _ = (V * L ^ 2) ^ 2 := by ring
  have h6 : ‖∑ i, ∑ j, conj (u i) * M i j * v j‖ ≤ ∑ i, ‖u i‖ * ‖w i‖ := by
    have e : ∑ i, ∑ j, conj (u i) * M i j * v j = ∑ i, conj (u i) * w i := by
      refine sum_congr rfl fun i _ => ?_
      rw [hw, mul_sum]
      exact sum_congr rfl fun j _ => by ring
    rw [e]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    rw [norm_mul, RCLike.norm_conj]
  have h7 : (∑ i, ‖u i‖ * ‖w i‖) ^ 2 ≤ U * S := sum_mul_sq_le_sq_mul_sq _ _ _
  refine h6.trans (le_of_sq_le (by positivity) ?_)
  have h8 : U * S ≤ U * (V * L ^ 2) := mul_le_mul_of_nonneg_left h5 hU0
  have h9 : U * (V * L ^ 2) ≤ (L * (U + V) / 2) ^ 2 := by
    have : 0 ≤ L ^ 2 * (U - V) ^ 2 := by positivity
    nlinarith
  exact h7.trans (h8.trans h9)

section Field

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem sum_eq_zero_add_units {R : Type*} [AddCommMonoid R] (f : F → R) :
    ∑ x, f x = f 0 + ∑ u : Fˣ, f (u : F) := by
  rw [← add_sum_erase univ f (mem_univ 0)]
  congr 1
  symm
  refine sum_bij (fun u _ => (u : F)) ?_ ?_ ?_ ?_
  · intro u _
    exact mem_erase.mpr ⟨u.ne_zero, mem_univ _⟩
  · intro a _ c _ h
    exact Units.ext h
  · intro x hx
    exact ⟨Units.mk0 x (mem_erase.mp hx).1, mem_univ _, rfl⟩
  · intros
    rfl

/-- Orthogonality of additive characters. -/
theorem sum_char {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) (c : F) :
    ∑ x : F, ψ (x * c) = if c = 0 then (Fintype.card F : ℂ) else 0 := by
  have h := AddChar.sum_mulShift c hψ
  rw [h]
  split_ifs <;> simp

/-- The sum of an additive character over the nonzero elements. -/
theorem sum_char_units {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) (c : F) :
    ∑ x : Fˣ, ψ ((x : F) * c) = (if c = 0 then (Fintype.card F : ℂ) else 0) - 1 := by
  have h := sum_eq_zero_add_units (fun x : F => ψ (x * c))
  rw [sum_char hψ c] at h
  rw [h]
  simp

variable (ψ : AddChar F ℂ)

/-- The (unnormalized) Fourier transform of the indicator function of `E`. -/
noncomputable def ft (E : Finset (F × F)) (x y : F) : ℂ := ∑ u ∈ E, ψ (x * u.1 + y * u.2)

omit [Fintype F] [DecidableEq F] in
theorem ft_zero (E : Finset (F × F)) : ft ψ E 0 0 = (E.card : ℂ) := by
  simp [ft]

omit [DecidableEq F] in
theorem conj_ft (E : Finset (F × F)) (x y : F) :
    conj (ft ψ E x y) = ∑ u ∈ E, ψ (-(x * u.1 + y * u.2)) := by
  rw [ft, map_sum]
  exact sum_congr rfl fun u _ => (AddChar.map_neg_eq_conj ψ _).symm

variable {ψ}

/-- The Fourier expansion of the pair count of one crossed involution. -/
theorem ft_transition (hψ : ψ.IsPrimitive) (E : Finset (F × F)) (a : Fˣ) (c : F) :
    ∑ x : F, ∑ y : F, conj (ft ψ E ((a : F) * y) (((a⁻¹ : Fˣ) : F) * x)) * ft ψ E x y *
      ψ (c * (((a⁻¹ : Fˣ) : F) * x - y)) =
    (Fintype.card F : ℂ) ^ 2 *
      ((E.filter fun u => (((a⁻¹ : Fˣ) : F) * (u.2 - c), (a : F) * u.1 + c) ∈ E).card : ℂ) := by
  set X : F × F → F × F → F := fun u w => w.1 - ((a⁻¹ : Fˣ) : F) * (u.2 - c) with hX
  set Y : F × F → F × F → F := fun u w => w.2 - ((a : F) * u.1 + c) with hY
  have h1 : ∀ x y : F, conj (ft ψ E ((a : F) * y) (((a⁻¹ : Fˣ) : F) * x)) * ft ψ E x y *
      ψ (c * (((a⁻¹ : Fˣ) : F) * x - y)) =
      ∑ u ∈ E, ∑ w ∈ E, ψ (x * X u w) * ψ (y * Y u w) := by
    intro x y
    rw [conj_ft, ft, sum_mul_sum, sum_mul]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun w _ => ?_
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    simp only [hX, hY]
    ring
  have h2 : ∀ u w : F × F, (∑ x : F, ψ (x * X u w)) * (∑ y : F, ψ (y * Y u w)) =
      if w = (((a⁻¹ : Fˣ) : F) * (u.2 - c), (a : F) * u.1 + c)
        then (Fintype.card F : ℂ) ^ 2 else 0 := by
    intro u w
    rw [sum_char hψ, sum_char hψ]
    have hiff : w = (((a⁻¹ : Fˣ) : F) * (u.2 - c), (a : F) * u.1 + c) ↔
        X u w = 0 ∧ Y u w = 0 := by
      simp only [hX, hY, sub_eq_zero, Prod.ext_iff]
    by_cases hx : X u w = 0
    · by_cases hy : Y u w = 0
      · rw [if_pos hx, if_pos hy, if_pos (hiff.mpr ⟨hx, hy⟩), sq]
      · rw [if_neg hy, if_neg (fun h => hy (hiff.mp h).2), mul_zero]
    · rw [if_neg hx, if_neg (fun h => hx (hiff.mp h).1), zero_mul]
  calc _ = ∑ x : F, ∑ y : F, ∑ u ∈ E, ∑ w ∈ E, ψ (x * X u w) * ψ (y * Y u w) :=
        sum_congr rfl fun x _ => sum_congr rfl fun y _ => h1 x y
    _ = ∑ x : F, ∑ u ∈ E, ∑ y : F, ∑ w ∈ E, ψ (x * X u w) * ψ (y * Y u w) :=
        sum_congr rfl fun x _ => sum_comm
    _ = ∑ u ∈ E, ∑ x : F, ∑ y : F, ∑ w ∈ E, ψ (x * X u w) * ψ (y * Y u w) := sum_comm
    _ = ∑ u ∈ E, ∑ x : F, ∑ w ∈ E, ∑ y : F, ψ (x * X u w) * ψ (y * Y u w) :=
        sum_congr rfl fun u _ => sum_congr rfl fun x _ => sum_comm
    _ = ∑ u ∈ E, ∑ w ∈ E, ∑ x : F, ∑ y : F, ψ (x * X u w) * ψ (y * Y u w) :=
        sum_congr rfl fun u _ => sum_comm
    _ = ∑ u ∈ E, ∑ w ∈ E, if w = (((a⁻¹ : Fˣ) : F) * (u.2 - c), (a : F) * u.1 + c)
        then (Fintype.card F : ℂ) ^ 2 else 0 := by
        refine sum_congr rfl fun u _ => sum_congr rfl fun w _ => ?_
        rw [← h2 u w, sum_mul_sum]
    _ = ∑ u ∈ E, if (((a⁻¹ : Fˣ) : F) * (u.2 - c), (a : F) * u.1 + c) ∈ E
        then (Fintype.card F : ℂ) ^ 2 else 0 := by
        refine sum_congr rfl fun u _ => ?_
        rw [sum_ite_eq']
    _ = _ := by
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

/-- Plancherel's identity. -/
theorem ft_plancherel (hψ : ψ.IsPrimitive) (E : Finset (F × F)) :
    ∑ x : F, ∑ y : F, ‖ft ψ E x y‖ ^ 2 = (Fintype.card F : ℝ) ^ 2 * (E.card : ℝ) := by
  have h1 : ∀ x y : F, ((‖ft ψ E x y‖ ^ 2 : ℝ) : ℂ) =
      ∑ u ∈ E, ∑ w ∈ E, ψ (x * (w.1 - u.1)) * ψ (y * (w.2 - u.2)) := by
    intro x y
    push_cast
    rw [← Complex.conj_mul', conj_ft, ft, sum_mul_sum]
    refine sum_congr rfl fun u _ => sum_congr rfl fun w _ => ?_
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  have h2 : ∀ u w : F × F, (∑ x : F, ψ (x * (w.1 - u.1))) * (∑ y : F, ψ (y * (w.2 - u.2))) =
      if w = u then (Fintype.card F : ℂ) ^ 2 else 0 := by
    intro u w
    rw [sum_char hψ, sum_char hψ]
    have hiff : w = u ↔ w.1 - u.1 = 0 ∧ w.2 - u.2 = 0 := by
      simp only [sub_eq_zero, Prod.ext_iff]
    by_cases hx : w.1 - u.1 = 0
    · by_cases hy : w.2 - u.2 = 0
      · rw [if_pos hx, if_pos hy, if_pos (hiff.mpr ⟨hx, hy⟩), sq]
      · rw [if_neg hy, if_neg (fun h => hy (hiff.mp h).2), mul_zero]
    · rw [if_neg hx, if_neg (fun h => hx (hiff.mp h).1), zero_mul]
  have h3 : ((∑ x : F, ∑ y : F, ‖ft ψ E x y‖ ^ 2 : ℝ) : ℂ) =
      (Fintype.card F : ℂ) ^ 2 * (E.card : ℂ) := by
    push_cast
    calc ∑ x : F, ∑ y : F, (‖ft ψ E x y‖ : ℂ) ^ 2
        = ∑ x : F, ∑ y : F, ∑ u ∈ E, ∑ w ∈ E, ψ (x * (w.1 - u.1)) * ψ (y * (w.2 - u.2)) := by
          refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
          rw [← h1 x y]
          push_cast
          rfl
      _ = ∑ x : F, ∑ u ∈ E, ∑ y : F, ∑ w ∈ E, ψ (x * (w.1 - u.1)) * ψ (y * (w.2 - u.2)) :=
          sum_congr rfl fun x _ => sum_comm
      _ = ∑ u ∈ E, ∑ x : F, ∑ y : F, ∑ w ∈ E, ψ (x * (w.1 - u.1)) * ψ (y * (w.2 - u.2)) :=
          sum_comm
      _ = ∑ u ∈ E, ∑ x : F, ∑ w ∈ E, ∑ y : F, ψ (x * (w.1 - u.1)) * ψ (y * (w.2 - u.2)) :=
          sum_congr rfl fun u _ => sum_congr rfl fun x _ => sum_comm
      _ = ∑ u ∈ E, ∑ w ∈ E, ∑ x : F, ∑ y : F, ψ (x * (w.1 - u.1)) * ψ (y * (w.2 - u.2)) :=
          sum_congr rfl fun u _ => sum_comm
      _ = ∑ u ∈ E, ∑ w ∈ E, if w = u then (Fintype.card F : ℂ) ^ 2 else 0 := by
          refine sum_congr rfl fun u _ => sum_congr rfl fun w _ => ?_
          rw [← h2 u w, sum_mul_sum]
      _ = ∑ u ∈ E, (Fintype.card F : ℂ) ^ 2 := by
          refine sum_congr rfl fun u hu => ?_
          rw [sum_ite_eq', if_pos hu]
      _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]
  exact_mod_cast h3

end Field

end PolySupp
