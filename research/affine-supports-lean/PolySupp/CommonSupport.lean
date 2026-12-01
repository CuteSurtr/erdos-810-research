import PolySupp.Core
import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.RingTheory.IntegralDomain

/-!
# Common support: concurrent colours and three-term progressions

The finite combinatorial step of Section 8 of the companion note on common affine supports
(inequality (20) there).  If all colours have the same support `X`, the slopes of the palette points
on one line of the coefficient plane, shifted by any factor into the support, contain no nontrivial
three-term geometric progression.  Hence `L (|X| - 1) ≤ (q - 1) r₃(q - 1)`.

This part is independent of the Fourier argument.
-/

set_option autoImplicit false

open Finset

namespace PolySupp

/-- In a finite cyclic group of order `n` a set without nontrivial three-term progressions has at
most `r₃(n)` elements, where `r₃(n)` is the largest size of a subset of `{0, …, n - 1}` without
three-term arithmetic progressions. -/
theorem mulRothNumber_univ_le {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] [IsCyclic G] :
    mulRothNumber (univ : Finset G) ≤ rothNumberNat (Fintype.card G) := by
  obtain ⟨t, -, hcard, ht⟩ := mulRothNumber_spec (univ : Finset G)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have hord : orderOf g = Fintype.card G := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card]
  set S := (range (Fintype.card G)).filter fun i => g ^ i ∈ t with hS
  have hinj : ∀ i ∈ S, ∀ j ∈ S, g ^ i = g ^ j → i = j := by
    intro i hi j hj h
    have hi' : i < orderOf g := by rw [hord]; exact mem_range.mp (mem_filter.mp hi).1
    have hj' : j < orderOf g := by rw [hord]; exact mem_range.mp (mem_filter.mp hj).1
    have hmod := pow_inj_mod.mp h
    rwa [Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] at hmod
  have hsub : t ⊆ S.image fun i => g ^ i := by
    intro x hx
    have hx' : x ∈ (range (Nat.card G)).image fun i => g ^ i := by
      rw [IsCyclic.image_range_card hg]
      exact mem_univ x
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx'
    rw [Nat.card_eq_fintype_card] at hi
    exact mem_image.mpr ⟨i, mem_filter.mpr ⟨hi, hx⟩, rfl⟩
  have hfree : ThreeAPFree (S : Set ℕ) := by
    intro i hi j hj k hk h
    have hi' := mem_coe.mp hi
    have hj' := mem_coe.mp hj
    have hk' := mem_coe.mp hk
    refine hinj i hi' j hj' (ht (mem_coe.mpr (mem_filter.mp hi').2)
      (mem_coe.mpr (mem_filter.mp hj').2) (mem_coe.mpr (mem_filter.mp hk').2) ?_)
    rw [← pow_add, ← pow_add, h]
  have h1 : t.card ≤ S.card := (card_le_card hsub).trans card_image_le
  have h2 : S.card ≤ rothNumberNat (Fintype.card G) :=
    hfree.le_rothNumberNat S (fun x hx => mem_range.mp (mem_filter.mp hx).1) rfl
  rw [← hcard]
  exact h1.trans h2

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Colours whose palette points lie on one nonvertical line of the coefficient plane, with common
support `X`. -/
theorem pencil_le_mulRothNumber {P : Palette F} (hB : P.CondB) {X : Finset F}
    (hX : ∀ a ∈ P.A, P.dom a = X) (u v : F) :
    (P.A.filter fun a : Fˣ => P.b a = u * (a : F) + v).card * (X.card - 1) ≤
      Fintype.card Fˣ * mulRothNumber (univ : Finset Fˣ) := by
  set T := P.A.filter fun a : Fˣ => P.b a = u * (a : F) + v with hT
  set Y : Finset Fˣ := univ.filter fun y : Fˣ => (y : F) - u ∈ X with hY
  -- at most one row is lost
  have hYcard : X.card - 1 ≤ Y.card := by
    have hsub : X.erase (-u) ⊆ Y.image fun y : Fˣ => (y : F) - u := by
      intro x hx
      obtain ⟨hne, hxX⟩ := mem_erase.mp hx
      have h0 : x + u ≠ 0 := fun h => hne (eq_neg_of_add_eq_zero_left h)
      refine mem_image.mpr ⟨Units.mk0 (x + u) h0, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · rw [Units.val_mk0, add_sub_cancel_right]
        exact hxX
      · rw [Units.val_mk0, add_sub_cancel_right]
    exact pred_card_le_card_erase.trans ((card_le_card hsub).trans card_image_le)
  set H : Fˣ → Finset Fˣ := fun s => T.filter fun h => s * h ∈ Y with hH
  have hmemY : ∀ y : Fˣ, y ∈ Y → (y : F) - u ∈ X := fun y hy => (mem_filter.mp hy).2
  have hfree : ∀ s, ThreeGPFree ((H s : Finset Fˣ) : Set Fˣ) := by
    intro s a ha h hh c hc hac
    obtain ⟨haT, haY⟩ := mem_filter.mp (mem_coe.mp ha)
    obtain ⟨hhT, hhY⟩ := mem_filter.mp (mem_coe.mp hh)
    obtain ⟨hcT, -⟩ := mem_filter.mp (mem_coe.mp hc)
    obtain ⟨haA, hab⟩ := mem_filter.mp haT
    obtain ⟨hhA, hhb⟩ := mem_filter.mp hhT
    obtain ⟨hcA, hcb⟩ := mem_filter.mp hcT
    have hx := hmemY _ haY
    have hz := hmemY _ hhY
    have hac' : (a : F) * c = (h : F) * h := by
      rw [← Units.val_mul, ← Units.val_mul, hac]
    have key : ((s * a : Fˣ) : F) - u = ((s * h : Fˣ) : F) - u := by
      refine hB.opposite (a := h) (c := c) (e := a) hhA ?_ ?_ ⟨hcA, ?_, ?_⟩ ⟨haA, ?_, ?_⟩
      · rw [hX h hhA]; exact hx
      · rw [hX h hhA]; exact hz
      · rw [hX c hcA]; exact hx
      · simp only [Palette.line, hcb, hhb, Units.val_mul]
        linear_combination (s : F) * hac'
      · rw [hX a haA]; exact hz
      · simp only [Palette.line, hab, hhb, Units.val_mul]
        ring
    have h1 : s * a = s * h := Units.ext (sub_left_injective key)
    exact mul_left_cancel h1
  have hsum : ∑ s : Fˣ, (H s).card = T.card * Y.card := by
    calc ∑ s : Fˣ, (H s).card = ∑ s : Fˣ, ∑ h ∈ T, if s * h ∈ Y then 1 else 0 :=
          sum_congr rfl fun s _ => card_filter _ _
      _ = ∑ h ∈ T, ∑ s : Fˣ, if s * h ∈ Y then 1 else 0 := sum_comm
      _ = ∑ _h ∈ T, Y.card := by
          refine sum_congr rfl fun h _ => ?_
          have e : ∑ s : Fˣ, (if s * h ∈ Y then 1 else 0) = ∑ s : Fˣ, if s ∈ Y then 1 else 0 :=
            Equiv.sum_comp (Equiv.mulRight h) (fun s : Fˣ => if s ∈ Y then 1 else 0)
          rw [e, sum_ite_mem, univ_inter, sum_const, smul_eq_mul, mul_one]
      _ = T.card * Y.card := by rw [sum_const, smul_eq_mul]
  calc T.card * (X.card - 1) ≤ T.card * Y.card := Nat.mul_le_mul_left _ hYcard
    _ = ∑ s : Fˣ, (H s).card := hsum.symm
    _ ≤ ∑ _s : Fˣ, mulRothNumber (univ : Finset Fˣ) :=
        sum_le_sum fun s _ => (hfree s).le_mulRothNumber (subset_univ _)
    _ = Fintype.card Fˣ * mulRothNumber (univ : Finset Fˣ) := by
        rw [sum_const, card_univ, smul_eq_mul]

/-- **Inequality (20) of the companion note** for exact common support: at most
`(q - 1) r₃(q - 1) / (|X| - 1)` palette points lie on a nonvertical line of the coefficient plane. -/
theorem pencil_le_rothNumberNat {P : Palette F} (hB : P.CondB) {X : Finset F}
    (hX : ∀ a ∈ P.A, P.dom a = X) (u v : F) :
    (P.A.filter fun a : Fˣ => P.b a = u * (a : F) + v).card * (X.card - 1) ≤
      (Fintype.card F - 1) * rothNumberNat (Fintype.card F - 1) := by
  have h := pencil_le_mulRothNumber hB hX u v
  have hr := mulRothNumber_univ_le (G := Fˣ)
  rw [Fintype.card_units] at h hr
  exact h.trans (Nat.mul_le_mul_left _ hr)

end PolySupp
