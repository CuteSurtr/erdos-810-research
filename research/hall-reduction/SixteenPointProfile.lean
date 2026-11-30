import CensusDegreeFourteen

/-! # Structure of a hypothetical nineteen-triple system on sixteen points -/

set_option autoImplicit false

namespace Erdos810.TripleIncidence

variable {H : Finset (Finset (Fin 16))}

private theorem profile_inputs (hf : SevenFourFree H) (uniform : ∀ t ∈ H, t.card = 3)
    (size : H.card = 19) :
    (∀ x, 3 ≤ degree H x ∧ degree H x ≤ 5) ∧
      (degreeClass H 5).card ≤ 1 := by
  have cap (t) (ht : t ∈ H) : (∑ x ∈ t, degree H x) ≤ 11 := degree_sum_on_triple (by decide) uniform hf ht
  have squares := sum_squared_degrees_le_of_cap cap
  have eq := sum_degreeDefect 3 uniform
  rw [size] at squares eq
  have budget : (∑ x, degreeDefect 3 (degree H x)) ≤ 2 := by omega
  have bounds (x : Fin 16) : 2 ≤ degree H x ∧ degree H x ≤ 5 := by
    have small := (Finset.single_le_sum (fun y _ ↦ Nat.zero_le (degreeDefect 3 (degree H y)))
      (Finset.mem_univ x)).trans budget
    have abs := degreeDefect_add 3 (degree H x)
    have lower := degree_square_lower 1 (degree H x)
    have upper := degree_square_lower 5 (degree H x)
    omega
  have range (x : Fin 16) : degree H x = 2 ∨ degree H x = 3 ∨ degree H x = 4 ∨ degree H x = 5 :=
    by have := bounds x; omega
  have points := sum_four_degree_classes (k := 2) range (fun _ ↦ 1)
  have total := sum_four_degree_classes (k := 2) range id
  norm_num only [Nat.reduceAdd] at points total
  simp only [Nat.mul_one] at points
  simp only [id_eq, sum_degrees_eq_three_mul uniform, size] at total
  rw [sum_four_degree_classes (k := 2) range (degreeDefect 3)] at budget
  norm_num [degreeDefect] at budget
  let L := degreeClass H 2 ∪ degreeClass H 3
  have hit (t) (ht : t ∈ H) : (L ∩ t).Nonempty := by
    by_contra out
    have low (x) (hx : x ∈ t) : 4 ≤ degree H x := by
      have h : x ∉ L := fun m ↦ out ⟨x,Finset.mem_inter.mpr ⟨m,hx⟩⟩
      simp only [L,Finset.mem_union,mem_degreeClass,not_or] at h
      have := bounds x
      omega
    have h := Finset.sum_le_sum low
    simp only [Finset.sum_const, smul_eq_mul, uniform t ht] at h
    have := cap t ht
    omega
  have cover : H.card ≤ ∑ t ∈ H, (L ∩ t).card := by
    simpa using (Finset.sum_le_sum (s := H) (f := fun _ ↦ (1 : ℕ))
      (g := fun t ↦ (L ∩ t).card) (fun t ht ↦ Finset.card_pos.mpr (hit t ht)))
  have sep : Disjoint (degreeClass H 2) (degreeClass H 3) := Finset.disjoint_left.mpr
    (fun _ a b ↦ by rw [mem_degreeClass] at a b; omega)
  rw [← sum_degrees L, Finset.sum_union sep,
    Finset.sum_const_nat (m := 2) (fun _ h ↦ mem_degreeClass.mp h),
    Finset.sum_const_nat (m := 3) (fun _ h ↦ mem_degreeClass.mp h),size] at cover
  have no2 : (degreeClass H 2).card = 0 := by omega
  refine ⟨fun x ↦ ⟨?_,(bounds x).2⟩,by omega⟩
  have ne : degree H x ≠ 2 := fun h ↦ (Finset.card_ne_zero_of_mem (mem_degreeClass.mpr h)) no2
  have := bounds x
  omega

/-- Nineteen triples on sixteen points would force seven degree-three points,
nine degree-four points, and linearity. -/
theorem degree_sequence_16_19 (hf : SevenFourFree H) (uniform : ∀ t ∈ H, t.card = 3)
    (size : H.card = 19) :
    (∀ t ∈ H, IsLinearMember H t) ∧ (∀ x, degree H x = 3 ∨ degree H x = 4) ∧
      (degreeClass H 3).card = 7 ∧ (degreeClass H 4).card = 9 := by
  classical
  obtain ⟨bounds,few⟩ := profile_inputs hf uniform size
  have range (x : Fin 16) : degree H x = 2 ∨ degree H x = 3 ∨ degree H x = 4 ∨ degree H x = 5 :=
    by have := bounds x; omega
  have no2 : (degreeClass H 2).card = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr
    (fun x hx ↦ by have := (bounds x).1; rw [mem_degreeClass] at hx; omega))
  have points := sum_four_degree_classes (k := 2) range (fun _ ↦ 1)
  have total := sum_four_degree_classes (k := 2) range id
  norm_num only [Nat.reduceAdd] at points total
  simp only [Nat.mul_one,no2] at points
  simp only [id_eq,sum_degrees_eq_three_mul uniform,size,no2] at total
  have cap (t) (ht : t ∈ H) : (∑ x ∈ t, degree H x) ≤ 11 := degree_sum_on_triple (by decide) uniform hf ht
  have highLinear (t) (ht : t ∈ H) (y) (yt : y ∈ t) (high : 4 ≤ degree H y) : IsLinearMember H t := by
    apply linear_member_of_degree_supports (by decide) hf uniform (by omega) ht
    · intro U hu
      have h := Finset.sum_le_sum (s := U) (fun x _ ↦ (bounds x).1)
      simp only [Finset.sum_const,smul_eq_mul,hu] at h
      omega
    · intro U sub sz
      have yu := sub yt
      have h := Finset.sum_le_sum (s := U.erase y) (fun x _ ↦ (bounds x).1)
      rw [Finset.sum_const,Finset.card_erase_of_mem yu,sz,smul_eq_mul] at h
      have e := Finset.sum_erase_add U (degree H) yu
      omega
  have no5 : (degreeClass H 5).card = 0 := by
    by_contra! many
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0 < (degreeClass H 5).card)
    have dx := mem_degreeClass.mp hx
    have disj := disjoint_star_arms_of_members x (fun t ht xt ↦ highLinear t ht x xt (by omega))
    have cover (t) (h : t ∈ H) (xt : x ∈ t) (_ : Disjoint (t.erase x) ∅) :
        t.erase x ⊆ degreeClass H 3 := by
      intro y hy
      apply mem_degreeClass.mpr
      let R := (t.erase x).erase y
      have rcard : R.card = 1 := by simp [R,Finset.card_erase_of_mem hy,Finset.card_erase_of_mem xt,uniform t h]
      have lo := Finset.sum_le_sum (s := R) (fun z _ ↦ (bounds z).1)
      have hi := cap t h
      rw [← Finset.sum_erase_add _ _ xt,← Finset.sum_erase_add (t.erase x) _ hy,dx] at hi
      change (∑ z ∈ R, degree H z) + degree H y + 5 ≤ 11 at hi
      simp only [Finset.sum_const,smul_eq_mul,rcard] at lo
      have := (bounds y).1
      omega
    have packed := star_degree_packing_of_disjoint uniform x disj ∅ _ cover
    rw [dx,Finset.card_empty] at packed
    omega
  have degree34 (x : Fin 16) : degree H x = 3 ∨ degree H x = 4 := by
    have ne : degree H x ≠ 5 := fun h ↦ (Finset.card_ne_zero_of_mem (mem_degreeClass.mpr h)) no5
    have := bounds x
    omega
  have threes : (degreeClass H 3).card = 7 := by omega
  have fours : (degreeClass H 4).card = 9 := by omega
  let L := degreeClass H 3
  have hit (t) (ht : t ∈ H) : 1 ≤ (L ∩ t).card := by
    apply Finset.card_pos.mpr
    by_contra no
    have all (x) (hx : x ∈ t) : degree H x = 4 := (degree34 x).resolve_left
      (fun d ↦ no ⟨x,Finset.mem_inter.mpr ⟨mem_degreeClass.mpr d,hx⟩⟩)
    have hi := cap t ht
    rw [Finset.sum_const_nat all,uniform t ht] at hi
    omega
  have exactCount : (∑ t ∈ H, (L ∩ t).card) = 21 := by
    rw [← sum_degrees L,Finset.sum_const_nat (m := 3) (fun _ h ↦ mem_degreeClass.mp h)]
    rw [threes]
  refine ⟨?_,degree34,threes,fours⟩
  intro t ht s hs ne
  by_contra! overlap
  have allLow (a b : Finset (Fin 16)) (aH : a ∈ H) (bH : b ∈ H) (ba : b ≠ a)
      (many : 1 < (a ∩ b).card) : a ⊆ L := by
    intro x hx
    rcases degree34 x with d|d
    · exact mem_degreeClass.mpr d
    · exact (not_lt_of_ge (highLinear a aH x hx (by omega) b bH ba) many).elim
  have st := allLow t s ht hs ne overlap
  have ss := allLow s t hs ht ne.symm (by simpa only [Finset.inter_comm] using overlap)
  have weight (a) (ha : a ∈ H) :
      1 + (if a = t then 2 else 0) + (if a = s then 2 else 0) ≤ (L ∩ a).card := by
    by_cases at' : a = t
    · subst a
      simp [ne.symm,Finset.inter_eq_right.mpr st,uniform t ht]
    by_cases as' : a = s
    · subst a
      simp [ne,Finset.inter_eq_right.mpr ss,uniform s hs]
    simpa [at',as'] using hit a ha
  have bad := Finset.sum_le_sum weight
  simp [Finset.sum_add_distrib,size,ht,hs] at bad
  omega

end Erdos810.TripleIncidence

#assert_no_sorry Erdos810.TripleIncidence.degree_sequence_16_19
