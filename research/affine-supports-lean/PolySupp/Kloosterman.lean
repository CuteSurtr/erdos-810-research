import PolySupp.Moments

/-!
# An elementary bound for Kloosterman sums

The classical fourth-moment argument: `‖K(α, γ)‖ ^ 4 ≤ 3 q ^ 3` whenever `α ≠ 0`.  This is weaker
than Weil's bound `2 √q`, but it is proved here completely, so it gives an unconditional (weaker)
form of the main theorem.
-/

set_option autoImplicit false

open Finset
open scoped ComplexConjugate

namespace PolySupp

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Plancherel's identity for the exponential sums attached to a finite list of points. -/
theorem plancherel_map {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) {ι : Type*} [Fintype ι]
    (Z : ι → F × F) :
    ∑ x : F, ∑ y : F, ‖∑ w : ι, ψ (x * (Z w).1 + y * (Z w).2)‖ ^ 2 =
      (Fintype.card F : ℝ) ^ 2 *
        (((univ : Finset (ι × ι)).filter fun w => Z w.1 = Z w.2).card : ℝ) := by
  have h1 : ∀ x y : F, ((‖∑ w : ι, ψ (x * (Z w).1 + y * (Z w).2)‖ ^ 2 : ℝ) : ℂ) =
      ∑ u : ι, ∑ w : ι, ψ (x * ((Z u).1 - (Z w).1)) * ψ (y * ((Z u).2 - (Z w).2)) := by
    intro x y
    push_cast
    rw [← Complex.mul_conj', map_sum, sum_mul_sum]
    refine sum_congr rfl fun u _ => sum_congr rfl fun w _ => ?_
    rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  have h2 : ∀ u w : ι, (∑ x : F, ψ (x * ((Z u).1 - (Z w).1))) *
      (∑ y : F, ψ (y * ((Z u).2 - (Z w).2))) =
      if Z u = Z w then (Fintype.card F : ℂ) ^ 2 else 0 := by
    intro u w
    rw [sum_char hψ, sum_char hψ]
    have hiff : Z u = Z w ↔ (Z u).1 - (Z w).1 = 0 ∧ (Z u).2 - (Z w).2 = 0 := by
      simp only [sub_eq_zero, Prod.ext_iff]
    by_cases hx : (Z u).1 - (Z w).1 = 0
    · by_cases hy : (Z u).2 - (Z w).2 = 0
      · rw [if_pos hx, if_pos hy, if_pos (hiff.mpr ⟨hx, hy⟩), sq]
      · rw [if_neg hy, if_neg (fun h => hy (hiff.mp h).2), mul_zero]
    · rw [if_neg hx, if_neg (fun h => hx (hiff.mp h).1), zero_mul]
  have h3 : ((∑ x : F, ∑ y : F, ‖∑ w : ι, ψ (x * (Z w).1 + y * (Z w).2)‖ ^ 2 : ℝ) : ℂ) =
      (Fintype.card F : ℂ) ^ 2 *
        (((univ : Finset (ι × ι)).filter fun w => Z w.1 = Z w.2).card : ℂ) := by
    push_cast
    calc ∑ x : F, ∑ y : F, (‖∑ w : ι, ψ (x * (Z w).1 + y * (Z w).2)‖ : ℂ) ^ 2
        = ∑ x : F, ∑ y : F, ∑ u : ι, ∑ w : ι,
            ψ (x * ((Z u).1 - (Z w).1)) * ψ (y * ((Z u).2 - (Z w).2)) := by
          refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
          rw [← h1 x y]
          push_cast
          rfl
      _ = ∑ x : F, ∑ u : ι, ∑ y : F, ∑ w : ι,
            ψ (x * ((Z u).1 - (Z w).1)) * ψ (y * ((Z u).2 - (Z w).2)) :=
          sum_congr rfl fun x _ => sum_comm
      _ = ∑ u : ι, ∑ x : F, ∑ y : F, ∑ w : ι,
            ψ (x * ((Z u).1 - (Z w).1)) * ψ (y * ((Z u).2 - (Z w).2)) := sum_comm
      _ = ∑ u : ι, ∑ x : F, ∑ w : ι, ∑ y : F,
            ψ (x * ((Z u).1 - (Z w).1)) * ψ (y * ((Z u).2 - (Z w).2)) :=
          sum_congr rfl fun u _ => sum_congr rfl fun x _ => sum_comm
      _ = ∑ u : ι, ∑ w : ι, ∑ x : F, ∑ y : F,
            ψ (x * ((Z u).1 - (Z w).1)) * ψ (y * ((Z u).2 - (Z w).2)) :=
          sum_congr rfl fun u _ => sum_comm
      _ = ∑ u : ι, ∑ w : ι, if Z u = Z w then (Fintype.card F : ℂ) ^ 2 else 0 := by
          refine sum_congr rfl fun u _ => sum_congr rfl fun w _ => ?_
          rw [← h2 u w, sum_mul_sum]
      _ = ∑ w : ι × ι, if Z w.1 = Z w.2 then (Fintype.card F : ℂ) ^ 2 else 0 :=
          (Fintype.sum_prod_type'
            (fun u w => if Z u = Z w then (Fintype.card F : ℂ) ^ 2 else 0)).symm
      _ = _ := by rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  exact_mod_cast h3

/-- The point attached to a pair of nonzero elements. -/
def pairPt (w : Fˣ × Fˣ) : F × F :=
  ((w.1 : F) + (w.2 : F), ((w.1⁻¹ : Fˣ) : F) + ((w.2⁻¹ : Fˣ) : F))

theorem kl_sq (ψ : AddChar F ℂ) (α γ : F) :
    kl ψ α γ ^ 2 = ∑ w : Fˣ × Fˣ, ψ (α * (pairPt w).1 + γ * (pairPt w).2) := by
  rw [sq, kl, sum_mul_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
  rw [← AddChar.map_add_eq_mul]
  congr 1
  simp only [pairPt]
  ring

omit [Fintype F] [DecidableEq F] in
/-- Two pairs of nonzero elements with the same sum and the same sum of inverses are equal up to
order, or both have sum zero. -/
theorem pairPt_eq {w z : Fˣ × Fˣ} (h : pairPt w = pairPt z) :
    (w.1 = z.1 ∧ w.2 = z.2) ∨ (w.1 = z.2 ∧ w.2 = z.1) ∨ (w.2 = -w.1 ∧ z.2 = -z.1) := by
  obtain ⟨a, c⟩ := w
  obtain ⟨x, y⟩ := z
  simp only [pairPt, Prod.mk.injEq] at h ⊢
  obtain ⟨h1, h2⟩ := h
  have ha := a.ne_zero
  have hc := c.ne_zero
  have hx := x.ne_zero
  have hy := y.ne_zero
  push_cast at h2
  have h3 : ((a : F) + c) * ((x : F) * y) = ((x : F) + y) * ((a : F) * c) := by
    have e1 : ((a : F) + c) * ((x : F) * y) =
        ((a : F) * c * (x * y)) * ((a : F)⁻¹ + (c : F)⁻¹) := by field_eq
    have e2 : ((a : F) * c * (x * y)) * ((x : F)⁻¹ + (y : F)⁻¹) =
        ((x : F) + y) * ((a : F) * c) := by field_eq
    rw [e1, h2, e2]
  by_cases h0 : (a : F) + c = 0
  · right; right
    refine ⟨Units.ext ?_, Units.ext ?_⟩
    · push_cast
      linear_combination h0
    · push_cast
      linear_combination h0 - h1
  · have h4 : (x : F) * y = (a : F) * c := by
      have : ((a : F) + c) * ((x : F) * y - (a : F) * c) = 0 := by
        linear_combination h3 - (a : F) * c * h1
      have := (mul_eq_zero.mp this).resolve_left h0
      exact sub_eq_zero.mp this
    have h5 : ((x : F) - a) * ((x : F) - c) = 0 := by
      linear_combination -(x : F) * h1 - h4
    rcases mul_eq_zero.mp h5 with h6 | h6
    · left
      have hxa : (x : F) = a := sub_eq_zero.mp h6
      refine ⟨Units.ext hxa.symm, Units.ext ?_⟩
      linear_combination h1 + hxa
    · right; left
      have hxc : (x : F) = c := sub_eq_zero.mp h6
      refine ⟨Units.ext ?_, Units.ext hxc.symm⟩
      linear_combination h1 + hxc

theorem card_pairPt_le :
    ((univ : Finset ((Fˣ × Fˣ) × (Fˣ × Fˣ))).filter fun w => pairPt w.1 = pairPt w.2).card ≤
      3 * (Fintype.card Fˣ) ^ 2 := by
  classical
  set f1 : Fˣ × Fˣ → (Fˣ × Fˣ) × (Fˣ × Fˣ) := fun w => ((w.1, w.2), (w.1, w.2)) with hf1
  set f2 : Fˣ × Fˣ → (Fˣ × Fˣ) × (Fˣ × Fˣ) := fun w => ((w.1, w.2), (w.2, w.1)) with hf2
  set f3 : Fˣ × Fˣ → (Fˣ × Fˣ) × (Fˣ × Fˣ) := fun w => ((w.1, -w.1), (w.2, -w.2)) with hf3
  have hsub : ((univ : Finset ((Fˣ × Fˣ) × (Fˣ × Fˣ))).filter
      fun w => pairPt w.1 = pairPt w.2) ⊆
      univ.image f1 ∪ (univ.image f2 ∪ univ.image f3) := by
    rintro ⟨⟨a, c⟩, ⟨x, y⟩⟩ hw
    have h := (mem_filter.mp hw).2
    rcases pairPt_eq h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only at h1 h2
      subst h1 h2
      exact mem_union_left _ (mem_image.mpr ⟨(a, c), mem_univ _, rfl⟩)
    · simp only at h1 h2
      subst h1 h2
      exact mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨(a, c), mem_univ _, rfl⟩))
    · simp only at h1 h2
      subst h1 h2
      exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨(a, x), mem_univ _, rfl⟩))
  have hc : (univ : Finset (Fˣ × Fˣ)).card = (Fintype.card Fˣ) ^ 2 := by
    rw [card_univ, Fintype.card_prod, sq]
  have h1 : (univ.image f1).card ≤ (Fintype.card Fˣ) ^ 2 := card_image_le.trans hc.le
  have h2 : (univ.image f2).card ≤ (Fintype.card Fˣ) ^ 2 := card_image_le.trans hc.le
  have h3 : (univ.image f3).card ≤ (Fintype.card Fˣ) ^ 2 := card_image_le.trans hc.le
  have h4 := card_le_card hsub
  have h5 := card_union_le (univ.image f1) (univ.image f2 ∪ univ.image f3)
  have h6 := card_union_le (univ.image f2) (univ.image f3)
  omega

/-- Kloosterman sums are invariant under `(α, γ) ↦ (α u, γ / u)`. -/
theorem kl_smul (ψ : AddChar F ℂ) (α γ : F) (u : Fˣ) :
    kl ψ (α * (u : F)) (γ * ((u⁻¹ : Fˣ) : F)) = kl ψ α γ := by
  unfold kl
  rw [← Equiv.sum_comp (Equiv.mulLeft u)
    (fun r : Fˣ => ψ (α * (r : F) + γ * ((r⁻¹ : Fˣ) : F)))]
  refine sum_congr rfl fun r _ => ?_
  show ψ (α * (u : F) * (r : F) + γ * ((u⁻¹ : Fˣ) : F) * ((r⁻¹ : Fˣ) : F)) =
    ψ (α * ((u * r : Fˣ) : F) + γ * (((u * r)⁻¹ : Fˣ) : F))
  congr 1
  rw [mul_inv, Units.val_mul, Units.val_mul]
  ring

/-- **Kloosterman's fourth-moment bound.** -/
theorem kl_pow_four_le {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) {α : F} (γ : F) (hα : α ≠ 0) :
    ‖kl ψ α γ‖ ^ 4 ≤ 3 * (Fintype.card F : ℝ) ^ 3 := by
  set n : ℝ := (Fintype.card Fˣ : ℝ) with hn
  set q : ℝ := (Fintype.card F : ℝ) with hq
  have hn0 : 0 < n := by
    rw [hn]
    exact_mod_cast Fintype.card_pos
  have hnq : n ≤ q := by
    rw [hn, hq]
    exact_mod_cast Fintype.card_le_of_injective (fun u : Fˣ => (u : F)) fun _ _ h => Units.ext h
  have h1 : ∑ x : F, ∑ y : F, ‖kl ψ x y‖ ^ 4 ≤ q ^ 2 * (3 * n ^ 2) := by
    have e : ∀ x y : F, ‖kl ψ x y‖ ^ 4 =
        ‖∑ w : Fˣ × Fˣ, ψ (x * (pairPt w).1 + y * (pairPt w).2)‖ ^ 2 := by
      intro x y
      rw [← kl_sq, norm_pow]
      ring
    rw [sum_congr rfl fun x _ => sum_congr rfl fun y _ => e x y, plancherel_map hψ pairPt]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := card_pairPt_le (F := F)
    rw [hn]
    exact_mod_cast this
  have h2 : n * ‖kl ψ α γ‖ ^ 4 ≤ ∑ x : F, ∑ y : F, ‖kl ψ x y‖ ^ 4 := by
    rw [← Fintype.sum_prod_type' (fun x y => ‖kl ψ x y‖ ^ 4)]
    set g : Fˣ → F × F := fun u => (α * (u : F), γ * ((u⁻¹ : Fˣ) : F)) with hg
    have hginj : Function.Injective g := by
      intro u v h
      have := (Prod.mk.inj h).1
      exact Units.ext (mul_left_cancel₀ hα this)
    have e1 : n * ‖kl ψ α γ‖ ^ 4 = ∑ u : Fˣ, ‖kl ψ (g u).1 (g u).2‖ ^ 4 := by
      have : ∀ u : Fˣ, ‖kl ψ (g u).1 (g u).2‖ ^ 4 = ‖kl ψ α γ‖ ^ 4 := by
        intro u
        show ‖kl ψ (α * (u : F)) (γ * ((u⁻¹ : Fˣ) : F))‖ ^ 4 = ‖kl ψ α γ‖ ^ 4
        rw [kl_smul]
      rw [sum_congr rfl fun u _ => this u, sum_const, nsmul_eq_mul, card_univ, hn]
    have e2 : ∑ z ∈ univ.image g, ‖kl ψ z.1 z.2‖ ^ 4 =
        ∑ u : Fˣ, ‖kl ψ (g u).1 (g u).2‖ ^ 4 := sum_image (fun u _ v _ h => hginj h)
    rw [e1, ← e2]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ => by positivity
  have h3 : n * ‖kl ψ α γ‖ ^ 4 ≤ n * (3 * q ^ 2 * n) := by
    refine (h2.trans h1).trans (le_of_eq ?_)
    ring
  have h4 : ‖kl ψ α γ‖ ^ 4 ≤ 3 * q ^ 2 * n := le_of_mul_le_mul_left h3 hn0
  calc ‖kl ψ α γ‖ ^ 4 ≤ 3 * q ^ 2 * n := h4
    _ ≤ 3 * q ^ 2 * q := mul_le_mul_of_nonneg_left hnq (by positivity)
    _ = 3 * q ^ 3 := by ring

end PolySupp
