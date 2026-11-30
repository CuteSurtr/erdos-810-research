import LinearDegreePacking

/-! # The degree sequence in the 21-point census branch with triple degree sums at most 14 -/

set_option autoImplicit false

namespace Erdos810.TripleIncidence

variable {H : Finset (Finset (Fin 21))}

/-- Three-point uniformity and the edge cap force all degrees into 3 through 6.
Each occurrence of degree 3 or 6 spends two of the four available defect units. -/
theorem degree_defect_21_32_fourteen (uniform : ∀ t ∈ H, t.card = 3) (size : H.card = 32)
    (cap : ∀ t ∈ H, (∑ x ∈ t, degree H x) ≤ 14) :
    (∀ x, 3 ≤ degree H x ∧ degree H x ≤ 6) ∧
      (degreeClass H 3).card + (degreeClass H 6).card ≤ 2 := by
  classical
  have defect := sum_degreeDefect 4 uniform
  have square := sum_squared_degrees_le_of_cap cap
  rw [size] at defect square
  have budget : (∑ x, degreeDefect 4 (degree H x)) ≤ 4 := by omega
  have bounds (x : Fin 21) : 3 ≤ degree H x ∧ degree H x ≤ 6 := by
    have small := (Finset.single_le_sum (fun y _ ↦ Nat.zero_le (degreeDefect 4 (degree H y)))
      (Finset.mem_univ x)).trans budget
    have eq := degreeDefect_add 4 (degree H x)
    have lo := degree_square_lower 2 (degree H x)
    have hi := degree_square_lower 6 (degree H x)
    omega
  refine ⟨bounds,?_⟩
  have range (x : Fin 21) : degree H x = 3 ∨ degree H x = 4 ∨ degree H x = 5 ∨ degree H x = 6 :=
    by have := bounds x; omega
  rw [sum_four_degree_classes (k := 3) range (degreeDefect 4)] at budget
  norm_num [degreeDefect] at budget
  omega

/-- An edge of degree sum at most fourteen contains a point of degree at most four. -/
private theorem low_incidence (uniform : ∀ t ∈ H, t.card = 3) (size : H.card = 32)
    (cap : ∀ t ∈ H, (∑ x ∈ t, degree H x) ≤ 14) (minimum : ∀ x, 3 ≤ degree H x) :
    32 ≤ (degreeClass H 3).card*3 + (degreeClass H 4).card*4 := by
  classical
  let L := degreeClass H 3 ∪ degreeClass H 4
  have hit (t) (ht : t ∈ H) : ((L ∩ t).Nonempty) := by
    by_contra absent
    have lower (x) (hx : x ∈ t) : 5 ≤ degree H x := by
      have no : x ∉ L := fun h ↦ absent ⟨x,Finset.mem_inter.mpr ⟨h,hx⟩⟩
      simp only [L, Finset.mem_union, mem_degreeClass, not_or] at no
      have := minimum x
      omega
    have lo := Finset.sum_le_sum lower
    have hi := cap t ht
    simp only [Finset.sum_const, smul_eq_mul, uniform t ht] at lo
    omega
  have cnt : H.card ≤ ∑ t ∈ H, (L ∩ t).card := by
    simpa using (Finset.sum_le_sum (s := H) (f := fun _ ↦ (1 : ℕ))
      (g := fun t ↦ (L ∩ t).card) (fun t ht ↦ Finset.card_pos.mpr (hit t ht)))
  have sep : Disjoint (degreeClass H 3) (degreeClass H 4) := Finset.disjoint_left.mpr
    (fun _ a b ↦ by rw [mem_degreeClass] at a b; omega)
  rw [← sum_degrees L, Finset.sum_union sep,
    Finset.sum_const_nat (m := 3) (fun _ h ↦ mem_degreeClass.mp h),
    Finset.sum_const_nat (m := 4) (fun _ h ↦ mem_degreeClass.mp h),size] at cnt
  exact cnt

/-- A family with 32 triples, all of degree sum at most fourteen, has twelve
degree-five points and nine degree-four points. The conclusion and linearity are
proved directly from the four-triple restriction. -/
theorem degree_sequence_21_32_fourteen (uniform : ∀ t ∈ H, t.card = 3)
    (hf : SevenFourFree H) (size : H.card = 32)
    (cap : ∀ t ∈ H, (∑ x ∈ t, degree H x) ≤ 14) :
    (∀ t ∈ H, IsLinearMember H t) ∧ (∀ x, degree H x = 4 ∨ degree H x = 5) ∧
      (degreeClass H 4).card = 9 ∧ (degreeClass H 5).card = 12 := by
  classical
  obtain ⟨bounds,defect⟩ := degree_defect_21_32_fourteen uniform size cap
  have range (x : Fin 21) : degree H x = 3 ∨ degree H x = 4 ∨ degree H x = 5 ∨ degree H x = 6 :=
    by have := bounds x; omega
  have points := sum_four_degree_classes (k := 3) range (fun _ ↦ 1)
  have incidences := sum_four_degree_classes (k := 3) range id
  norm_num only [Nat.reduceAdd] at points incidences
  simp only [Nat.mul_one] at points
  simp only [id_eq, sum_degrees_eq_three_mul uniform, size] at incidences
  have low := low_incidence uniform size cap (fun x ↦ (bounds x).1)
  have few : (degreeClass H 3).card ≤ 1 := by omega
  have linear := linear_of_degree_supports (n := 21) (by decide) hf uniform (by omega)
    (fun U hu ↦ by
      have h := Finset.sum_le_sum (s := U) (fun x _ ↦ (bounds x).1)
      simp only [Finset.sum_const,smul_eq_mul,hu] at h
      omega) (fun U hu ↦ by
      have point (x : Fin 21) : 4 ≤ degree H x + (if degree H x = 3 then 1 else 0) := by
        split <;> have := (bounds x).1 <;> omega
      have h := Finset.sum_le_sum (s := U) (fun x _ ↦ point x)
      have sub : U.filter (fun x ↦ degree H x = 3) ⊆ degreeClass H 3 :=
        fun _ ht ↦ mem_degreeClass.mpr (Finset.mem_filter.mp ht).2
      have count := Finset.card_le_card sub
      simp only [Finset.sum_const,smul_eq_mul,hu,Finset.sum_add_distrib,← Finset.sum_filter,
        Nat.mul_one] at h
      omega)
  have noSix : (degreeClass H 6).card = 0 := by
    by_contra! many
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0 < (degreeClass H 6).card)
    have dx := mem_degreeClass.mp hx
    have cover (t) (tH : t ∈ H) (xt : x ∈ t) (disj : Disjoint (t.erase x) (degreeClass H 3)) :
        t.erase x ⊆ degreeClass H 4 := by
      have lower (y) (hy : y ∈ t.erase x) : 4 ≤ degree H y := by
        have outside := Finset.disjoint_left.mp disj hy
        rw [mem_degreeClass] at outside
        have := (bounds y).1
        omega
      intro y hy
      apply mem_degreeClass.mpr
      let R := (t.erase x).erase y
      have rcard : R.card = 1 := by simp [R,Finset.card_erase_of_mem hy,Finset.card_erase_of_mem xt,uniform t tH]
      have lo := Finset.sum_le_sum (s := R) (fun z hz ↦ lower z (Finset.mem_erase.mp hz).2)
      have hi := cap t tH
      rw [← Finset.sum_erase_add _ _ xt, ← Finset.sum_erase_add (t.erase x) _ hy, dx] at hi
      change (∑ z ∈ R, degree H z) + degree H y + 6 ≤ 14 at hi
      simp only [Finset.sum_const,smul_eq_mul,rcard] at lo
      have := lower y hy
      omega
    have packed := star_degree_packing uniform linear x _ _ cover
    rw [dx] at packed
    omega
  have noThree : (degreeClass H 3).card = 0 := by omega
  refine ⟨linear,?_,by omega,by omega⟩
  intro x
  have n3 : degree H x ≠ 3 := fun h ↦ (Finset.card_ne_zero_of_mem (mem_degreeClass.mpr h)) noThree
  have n6 : degree H x ≠ 6 := fun h ↦ (Finset.card_ne_zero_of_mem (mem_degreeClass.mpr h)) noSix
  rcases range x with h|h|h|h <;> omega

end Erdos810.TripleIncidence

#assert_no_sorry Erdos810.TripleIncidence.degree_defect_21_32_fourteen
  Erdos810.TripleIncidence.degree_sequence_21_32_fourteen
