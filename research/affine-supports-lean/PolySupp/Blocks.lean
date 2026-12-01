import PolySupp.Fourier

/-!
# Block decomposition of the crossed operator

The blocks are indexed by the product `t = x y` of the two frequencies; the two coordinate axes
form one further (off-diagonal) block.  The main result is `spectral_inequality`.
-/

set_option autoImplicit false

open Finset
open scoped ComplexConjugate

namespace PolySupp

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] (ψ : AddChar F ℂ)

/-- The matrix of the crossed operator on the Fourier block of frequency product `t ≠ 0`;
row `r` stands for the frequency `(r, t / r)`. -/
noncomputable def blockM (A : Finset Fˣ) (b : Fˣ → F) (t r s : Fˣ) : ℂ :=
  if r * s * t⁻¹ ∈ A then
    ψ (b (r * s * t⁻¹) * (((t * r⁻¹ : Fˣ) : F) - ((t * s⁻¹ : Fˣ) : F))) else 0

/-- The matrix of the off-diagonal block between the two coordinate axes. -/
noncomputable def axisN (A : Finset Fˣ) (b : Fˣ → F) (r s : Fˣ) : ℂ :=
  if r * s⁻¹ ∈ A then ψ (-(b (r * s⁻¹) * (s : F))) else 0

theorem sum_mem_eq {R : Type*} [AddCommMonoid R] (A : Finset Fˣ) (f : Fˣ → R) :
    ∑ a ∈ A, f a = ∑ a : Fˣ, if a ∈ A then f a else 0 := by
  rw [sum_ite_mem, univ_inter]

/-- One term of the Fourier expansion. -/
noncomputable def term (E : Finset (F × F)) (b : Fˣ → F) (a : Fˣ) (x y : F) : ℂ :=
  conj (ft ψ E ((a : F) * y) (((a⁻¹ : Fˣ) : F) * x)) * ft ψ E x y *
    ψ (b a * (((a⁻¹ : Fˣ) : F) * x - y))

theorem sum_term_split (E : Finset (F × F)) (b : Fˣ → F) (a : Fˣ) :
    ∑ x : F, ∑ y : F, term ψ E b a x y = (E.card : ℂ) ^ 2 + ∑ y : Fˣ, term ψ E b a 0 y +
      ∑ x : Fˣ, term ψ E b a x 0 + ∑ x : Fˣ, ∑ y : Fˣ, term ψ E b a x y := by
  rw [sum_eq_zero_add_units (fun x : F => ∑ y : F, term ψ E b a x y),
    sum_eq_zero_add_units (fun y : F => term ψ E b a 0 y)]
  have h0 : term ψ E b a 0 0 = (E.card : ℂ) ^ 2 := by
    simp only [term, mul_zero, ft_zero, sub_zero, AddChar.map_zero_eq_one, mul_one]
    rw [Complex.conj_natCast, sq]
  have h1 : ∀ x : Fˣ, ∑ y : F, term ψ E b a x y =
      term ψ E b a x 0 + ∑ y : Fˣ, term ψ E b a x y := fun x =>
    sum_eq_zero_add_units (fun y : F => term ψ E b a x y)
  rw [sum_congr rfl fun x _ => h1 x, sum_add_distrib, h0]
  ring

/-- The first axis. -/
theorem axis_one (E : Finset (F × F)) (A : Finset Fˣ) (b : Fˣ → F) :
    ∑ a ∈ A, ∑ y : Fˣ, term ψ E b a 0 y =
      ∑ r : Fˣ, ∑ s : Fˣ, conj (ft ψ E r 0) * axisN ψ A b r s * ft ψ E 0 s := by
  rw [sum_mem_eq A]
  calc ∑ a : Fˣ, (if a ∈ A then ∑ y : Fˣ, term ψ E b a 0 y else 0)
      = ∑ a : Fˣ, ∑ y : Fˣ, (if a ∈ A then term ψ E b a 0 y else 0) := by
        refine sum_congr rfl fun a _ => ?_
        split_ifs
        · rfl
        · rw [sum_const_zero]
    _ = ∑ y : Fˣ, ∑ a : Fˣ, (if a ∈ A then term ψ E b a 0 y else 0) := sum_comm
    _ = ∑ y : Fˣ, ∑ r : Fˣ, (if r * y⁻¹ ∈ A then term ψ E b (r * y⁻¹) 0 y else 0) := by
        refine sum_congr rfl fun y _ => ?_
        exact (Equiv.sum_comp (Equiv.mulRight y⁻¹)
          (fun a : Fˣ => if a ∈ A then term ψ E b a 0 y else 0)).symm
    _ = ∑ y : Fˣ, ∑ r : Fˣ, conj (ft ψ E r 0) * axisN ψ A b r y * ft ψ E 0 y := by
        refine sum_congr rfl fun y _ => sum_congr rfl fun r _ => ?_
        unfold axisN
        split_ifs with h
        · have h1 : ((r * y⁻¹ : Fˣ) : F) * (y : F) = r := by
            rw [← Units.val_mul, inv_mul_cancel_right]
          simp only [term, mul_zero, zero_sub, h1, mul_neg]
          ring
        · ring
    _ = _ := sum_comm

/-- The second axis is the complex conjugate of the first. -/
theorem axis_two (E : Finset (F × F)) (A : Finset Fˣ) (b : Fˣ → F) :
    ∑ a ∈ A, ∑ x : Fˣ, term ψ E b a x 0 =
      conj (∑ r : Fˣ, ∑ s : Fˣ, conj (ft ψ E r 0) * axisN ψ A b r s * ft ψ E 0 s) := by
  rw [sum_mem_eq A]
  calc ∑ a : Fˣ, (if a ∈ A then ∑ x : Fˣ, term ψ E b a x 0 else 0)
      = ∑ a : Fˣ, ∑ s : Fˣ, (if a ∈ A then term ψ E b a ((a * s : Fˣ) : F) 0 else 0) := by
        refine sum_congr rfl fun a _ => ?_
        split_ifs
        · exact (Equiv.sum_comp (Equiv.mulLeft a)
            (fun x : Fˣ => term ψ E b a (x : F) 0)).symm
        · rw [sum_const_zero]
    _ = ∑ s : Fˣ, ∑ a : Fˣ, (if a ∈ A then term ψ E b a ((a * s : Fˣ) : F) 0 else 0) := sum_comm
    _ = ∑ s : Fˣ, ∑ r : Fˣ, (if r * s⁻¹ ∈ A then
          term ψ E b (r * s⁻¹) ((r * s⁻¹ * s : Fˣ) : F) 0 else 0) := by
        refine sum_congr rfl fun s _ => ?_
        exact (Equiv.sum_comp (Equiv.mulRight s⁻¹)
          (fun a : Fˣ => if a ∈ A then term ψ E b a ((a * s : Fˣ) : F) 0 else 0)).symm
    _ = ∑ s : Fˣ, ∑ r : Fˣ,
          conj (conj (ft ψ E r 0) * axisN ψ A b r s * ft ψ E 0 s) := by
        refine sum_congr rfl fun s _ => sum_congr rfl fun r _ => ?_
        unfold axisN
        split_ifs with h
        · have h1 : (((r * s⁻¹)⁻¹ : Fˣ) : F) * (r : F) = s := by
            rw [← Units.val_mul]
            congr 1
            rw [mul_inv_rev, inv_inv, inv_mul_cancel_right]
          have h2 : ((r * s⁻¹ * s : Fˣ) : F) = r := by rw [inv_mul_cancel_right]
          simp only [term, mul_zero, sub_zero, h2, h1, map_mul, Complex.conj_conj]
          rw [← AddChar.map_neg_eq_conj, neg_neg]
          ring
        · simp
    _ = ∑ r : Fˣ, ∑ s : Fˣ,
          conj (conj (ft ψ E r 0) * axisN ψ A b r s * ft ψ E 0 s) := sum_comm
    _ = _ := by simp only [map_sum]

/-- The nonzero product blocks. -/
theorem blocks_eq (E : Finset (F × F)) (A : Finset Fˣ) (b : Fˣ → F) :
    ∑ a ∈ A, ∑ x : Fˣ, ∑ y : Fˣ, term ψ E b a x y =
      ∑ t : Fˣ, ∑ r : Fˣ, ∑ s : Fˣ, conj (ft ψ E r ((t * r⁻¹ : Fˣ) : F)) *
        blockM ψ A b t r s * ft ψ E s ((t * s⁻¹ : Fˣ) : F) := by
  rw [sum_mem_eq A]
  calc ∑ a : Fˣ, (if a ∈ A then ∑ x : Fˣ, ∑ y : Fˣ, term ψ E b a x y else 0)
      = ∑ a : Fˣ, ∑ x : Fˣ, ∑ y : Fˣ, (if a ∈ A then term ψ E b a x y else 0) := by
        refine sum_congr rfl fun a _ => ?_
        split_ifs
        · rfl
        · simp
    _ = ∑ x : Fˣ, ∑ a : Fˣ, ∑ y : Fˣ, (if a ∈ A then term ψ E b a x y else 0) := sum_comm
    _ = ∑ x : Fˣ, ∑ y : Fˣ, ∑ a : Fˣ, (if a ∈ A then term ψ E b a x y else 0) :=
        sum_congr rfl fun x _ => sum_comm
    _ = ∑ x : Fˣ, ∑ t : Fˣ, ∑ a : Fˣ,
          (if a ∈ A then term ψ E b a x ((t * x⁻¹ : Fˣ) : F) else 0) := by
        refine sum_congr rfl fun x _ => ?_
        exact (Equiv.sum_comp (Equiv.mulRight x⁻¹)
          (fun y : Fˣ => ∑ a : Fˣ, (if a ∈ A then term ψ E b a x (y : F) else 0))).symm
    _ = ∑ x : Fˣ, ∑ t : Fˣ, ∑ r : Fˣ, (if r * (x * t⁻¹) ∈ A then
          term ψ E b (r * (x * t⁻¹)) x ((t * x⁻¹ : Fˣ) : F) else 0) := by
        refine sum_congr rfl fun x _ => sum_congr rfl fun t _ => ?_
        exact (Equiv.sum_comp (Equiv.mulRight (x * t⁻¹))
          (fun a : Fˣ => if a ∈ A then term ψ E b a x ((t * x⁻¹ : Fˣ) : F) else 0)).symm
    _ = ∑ x : Fˣ, ∑ t : Fˣ, ∑ r : Fˣ, conj (ft ψ E r ((t * r⁻¹ : Fˣ) : F)) *
          blockM ψ A b t r x * ft ψ E x ((t * x⁻¹ : Fˣ) : F) := by
        refine sum_congr rfl fun x _ => sum_congr rfl fun t _ => sum_congr rfl fun r _ => ?_
        unfold blockM
        rw [← mul_assoc r x t⁻¹]
        split_ifs with h
        · have h1 : ((r * x * t⁻¹ : Fˣ) : F) * ((t * x⁻¹ : Fˣ) : F) = r := by
            rw [← Units.val_mul]
            congr 1
            rw [mul_assoc, inv_mul_cancel_left, mul_inv_cancel_right]
          have h2 : (((r * x * t⁻¹)⁻¹ : Fˣ) : F) * (x : F) = ((t * r⁻¹ : Fˣ) : F) := by
            rw [← Units.val_mul]
            congr 1
            rw [mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc, mul_assoc, mul_comm r⁻¹ x,
              inv_mul_cancel_left]
          simp only [term, h1, h2]
          ring
        · ring
    _ = ∑ t : Fˣ, ∑ x : Fˣ, ∑ r : Fˣ, conj (ft ψ E r ((t * r⁻¹ : Fˣ) : F)) *
          blockM ψ A b t r x * ft ψ E x ((t * x⁻¹ : Fˣ) : F) := sum_comm
    _ = _ := sum_congr rfl fun t _ => sum_comm

/-- The energy of the blocks. -/
theorem block_energy (E : Finset (F × F)) :
    ∑ t : Fˣ, ∑ r : Fˣ, ‖ft ψ E r ((t * r⁻¹ : Fˣ) : F)‖ ^ 2 =
      ∑ r : Fˣ, ∑ y : Fˣ, ‖ft ψ E r y‖ ^ 2 := by
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  exact Equiv.sum_comp (Equiv.mulRight r⁻¹) (fun y : Fˣ => ‖ft ψ E r (y : F)‖ ^ 2)

variable {ψ}

theorem energy_split (hψ : ψ.IsPrimitive) (E : Finset (F × F)) :
    (∑ r : Fˣ, ‖ft ψ E r 0‖ ^ 2) + (∑ s : Fˣ, ‖ft ψ E 0 s‖ ^ 2) +
      ∑ r : Fˣ, ∑ y : Fˣ, ‖ft ψ E r y‖ ^ 2 =
    (Fintype.card F : ℝ) ^ 2 * (E.card : ℝ) - (E.card : ℝ) ^ 2 := by
  have h := ft_plancherel hψ E
  rw [sum_eq_zero_add_units (fun x : F => ∑ y : F, ‖ft ψ E x y‖ ^ 2),
    sum_eq_zero_add_units (fun y : F => ‖ft ψ E 0 y‖ ^ 2)] at h
  have h1 : ∀ x : Fˣ, ∑ y : F, ‖ft ψ E x y‖ ^ 2 =
      ‖ft ψ E x 0‖ ^ 2 + ∑ y : Fˣ, ‖ft ψ E x y‖ ^ 2 := fun x =>
    sum_eq_zero_add_units (fun y : F => ‖ft ψ E x y‖ ^ 2)
  rw [sum_congr rfl fun x _ => h1 x, sum_add_distrib, ft_zero, Complex.norm_natCast] at h
  linarith

/-- **The spectral inequality.**  If `L ^ 4` bounds the fourth moment of every nonconstant Fourier
block of the crossed operator `S_A`, then
`d m² ≤ q² ⟨1_E, S_A 1_E⟩ + L (q² m - m²)`, where `m = |E|`, `d = |A|`, `q = |F|`. -/
theorem spectral_inequality (hψ : ψ.IsPrimitive) (E : Finset (F × F)) (A : Finset Fˣ)
    (b : Fˣ → F) {L : ℝ} (hL : 0 ≤ L)
    (hN : ∑ j, ∑ k, ‖∑ i, axisN ψ A b i j * conj (axisN ψ A b i k)‖ ^ 2 ≤ L ^ 4)
    (hM : ∀ t, ∑ j, ∑ k, ‖∑ i, blockM ψ A b t i j * conj (blockM ψ A b t i k)‖ ^ 2 ≤ L ^ 4) :
    (A.card : ℝ) * (E.card : ℝ) ^ 2 ≤
      (Fintype.card F : ℝ) ^ 2 * ((∑ a ∈ A, (E.filter fun u =>
        (((a⁻¹ : Fˣ) : F) * (u.2 - b a), (a : F) * u.1 + b a) ∈ E).card : ℕ) : ℝ) +
      L * ((Fintype.card F : ℝ) ^ 2 * (E.card : ℝ) - (E.card : ℝ) ^ 2) := by
  set T : ℕ := ∑ a ∈ A, (E.filter fun u =>
    (((a⁻¹ : Fˣ) : F) * (u.2 - b a), (a : F) * u.1 + b a) ∈ E).card with hT
  set Q1 : ℂ := ∑ r : Fˣ, ∑ s : Fˣ, conj (ft ψ E r 0) * axisN ψ A b r s * ft ψ E 0 s with hQ1
  set Q : Fˣ → ℂ := fun t => ∑ r : Fˣ, ∑ s : Fˣ, conj (ft ψ E r ((t * r⁻¹ : Fˣ) : F)) *
        blockM ψ A b t r s * ft ψ E s ((t * s⁻¹ : Fˣ) : F) with hQ
  have key : (Fintype.card F : ℂ) ^ 2 * (T : ℂ) =
      (A.card : ℂ) * (E.card : ℂ) ^ 2 + Q1 + conj Q1 + ∑ t : Fˣ, Q t := by
    have h1 : ∑ a ∈ A, ∑ x : F, ∑ y : F, term ψ E b a x y =
        (Fintype.card F : ℂ) ^ 2 * (T : ℂ) := by
      rw [hT, Nat.cast_sum, mul_sum]
      exact sum_congr rfl fun a _ => ft_transition hψ E a (b a)
    rw [← h1, sum_congr rfl fun a _ => sum_term_split ψ E b a, sum_add_distrib, sum_add_distrib,
      sum_add_distrib, axis_one, axis_two, blocks_eq, sum_const, nsmul_eq_mul]
  have hb1 : ‖Q1‖ ≤ L * ((∑ r : Fˣ, ‖ft ψ E r 0‖ ^ 2) + ∑ s : Fˣ, ‖ft ψ E 0 s‖ ^ 2) / 2 :=
    quartic_bound (axisN ψ A b) (fun r : Fˣ => ft ψ E r 0) (fun s : Fˣ => ft ψ E 0 s) hL hN
  have hb2 : ∀ t, ‖Q t‖ ≤ L * ∑ r : Fˣ, ‖ft ψ E r ((t * r⁻¹ : Fˣ) : F)‖ ^ 2 := by
    intro t
    have h := quartic_bound (blockM ψ A b t) (fun r : Fˣ => ft ψ E r ((t * r⁻¹ : Fˣ) : F))
      (fun s : Fˣ => ft ψ E s ((t * s⁻¹ : Fˣ) : F)) hL (hM t)
    refine h.trans (le_of_eq ?_)
    ring
  have hb3 : ‖∑ t : Fˣ, Q t‖ ≤ L * ∑ r : Fˣ, ∑ y : Fˣ, ‖ft ψ E r y‖ ^ 2 := by
    rw [← block_energy, mul_sum]
    exact (norm_sum_le _ _).trans (sum_le_sum fun t _ => hb2 t)
  have hre : (Fintype.card F : ℝ) ^ 2 * (T : ℝ) =
      (A.card : ℝ) * (E.card : ℝ) ^ 2 + 2 * Q1.re + (∑ t : Fˣ, Q t).re := by
    have h := congrArg Complex.re key
    have e1 : ((Fintype.card F : ℂ) ^ 2 * (T : ℂ)).re = (Fintype.card F : ℝ) ^ 2 * (T : ℝ) := by
      have : (Fintype.card F : ℂ) ^ 2 * (T : ℂ) = (((Fintype.card F : ℝ) ^ 2 * (T : ℝ) : ℝ) : ℂ) := by
        push_cast
        rfl
      rw [this, Complex.ofReal_re]
    have e2 : ((A.card : ℂ) * (E.card : ℂ) ^ 2).re = (A.card : ℝ) * (E.card : ℝ) ^ 2 := by
      have : (A.card : ℂ) * (E.card : ℂ) ^ 2 = (((A.card : ℝ) * (E.card : ℝ) ^ 2 : ℝ) : ℂ) := by
        push_cast
        rfl
      rw [this, Complex.ofReal_re]
    rw [Complex.add_re, Complex.add_re, Complex.add_re, e1, e2, Complex.conj_re] at h
    linarith
  have hr1 : -‖Q1‖ ≤ Q1.re := by
    have := Complex.abs_re_le_norm Q1
    exact (abs_le.mp this).1
  have hr2 : -‖∑ t : Fˣ, Q t‖ ≤ (∑ t : Fˣ, Q t).re := by
    have := Complex.abs_re_le_norm (∑ t : Fˣ, Q t)
    exact (abs_le.mp this).1
  have hen := energy_split hψ E
  rw [← hen]
  nlinarith
end PolySupp
