import SixteenPointNumbers

/-! # The possible 25-triple degree profile on eighteen points -/

set_option autoImplicit false
namespace Erdos810.TripleIncidence

/-- Vertex deletion from the exact seventeen-point bound leaves three possible values. -/
theorem sevenFourNumber_eighteen_range : 23 ≤ sevenFourNumber 18 ∧ sevenFourNumber 18 ≤ 25 := by
  have h := sevenFourNumber_deletion 17
  change sevenFourNumber 18 * 15 ≤ 18 * sevenFourNumber 17 at h
  rw [sevenFourNumber_seventeen] at h
  exact ⟨triple_lower_bound_18, by omega⟩

/-- In the upper case, the three points of degree five lie in fifteen distinct
triples. The other fifteen points all have degree four. -/
theorem degree_sequence_18_25 {H : Finset (Finset (Fin 18))} (free : SevenFourFree H)
    (uniform : ∀ t ∈ H, t.card = 3) (size : H.card = 25) :
    (∀ t ∈ H, IsLinearMember H t) ∧
    (∀ x, degree H x = 4 ∨ degree H x = 5) ∧
    (degreeClass H 4).card = 15 ∧ (degreeClass H 5).card = 3 ∧
    (∀ t ∈ H, (degreeClass H 5 ∩ t).card ≤ 1) ∧
    (H.filter (fun t ↦ (degreeClass H 5 ∩ t).Nonempty)).card = 15 := by
  classical
  have linear : ∀ t ∈ H, IsLinearMember H t := by
    apply linear_of_above_packing_threshold (by decide) free uniform
    · change 3 + sevenFourNumber 13 < H.card
      rw [sevenFourNumber_thirteen, size]
      decide
    · change sevenFourNumber 14 + 2 + 7 < H.card
      rw [sevenFourNumber_fourteen, size]
      decide
  have minimum (x : Fin 18) : 4 ≤ degree H x := by
    have outside := free.card_restriction_le uniform (Finset.univ.erase x)
      (show (Finset.univ.erase x).card = 17 by simp)
    rw [sevenFourNumber_seventeen] at outside
    have complement : H.filter (fun t ↦ t ⊆ Finset.univ.erase x) = H.filter (fun t ↦ x ∉ t) := by
      ext t
      simp [Finset.subset_erase]
    rw [complement] at outside
    have total := Finset.filter_card_add_filter_neg_card_eq_card (s := H) (fun t ↦ x ∈ t)
    change degree H x + _ = H.card at total
    omega
  have cap (t) (ht : t ∈ H) : (∑ x ∈ t, degree H x) ≤ 13 :=
    degree_sum_on_triple (by decide) uniform free ht
  have bounds (x : Fin 18) : degree H x = 4 ∨ degree H x = 5 := by
    have positive : 0 < (H.filter (fun t ↦ x ∈ t)).card := by
      change 0 < degree H x
      have := minimum x
      omega
    obtain ⟨t, ht⟩ := Finset.card_pos.mp positive
    obtain ⟨ht, hx⟩ := Finset.mem_filter.mp ht
    have rest := Finset.sum_le_sum (s := t.erase x) (fun y _ ↦ minimum y)
    rw [Finset.sum_const, Finset.card_erase_of_mem hx, uniform t ht, smul_eq_mul] at rest
    have sum := Finset.sum_erase_add t (degree H) hx
    have := cap t ht
    have := minimum x
    omega
  have classified (x : Fin 18) : degree H x ∈ ({4,5} : Finset ℕ) := by
    simpa using bounds x
  have points := sum_degree_classes {4,5} classified (fun _ ↦ 1)
  have total := sum_degree_classes {4,5} classified id
  norm_num [sum_degrees_eq_three_mul uniform, size] at points total
  have fours : (degreeClass H 4).card = 15 := by omega
  have fives : (degreeClass H 5).card = 3 := by omega
  let high := degreeClass H 5
  have weight (x : Fin 18) : degree H x = 4 + (if x ∈ high then 1 else 0) := by
    rcases bounds x with h|h <;> simp [high, mem_degreeClass, h]
  have one (t) (ht : t ∈ H) : (high ∩ t).card ≤ 1 := by
    have sum := cap t ht
    simp_rw [weight, Finset.sum_add_distrib] at sum
    have h : 12 + (high ∩ t).card ≤ 13 := by
      simpa [Finset.sum_boole, uniform t ht, Finset.filter_mem_eq_inter, Finset.inter_comm] using sum
    omega
  have count := sum_degrees (H := H) high
  rw [Finset.sum_const_nat (m := 5) (fun _ hx ↦ mem_degreeClass.mp hx)] at count
  change (degreeClass H 5).card * 5 = _ at count
  rw [fives] at count
  have hit (t) (ht : t ∈ H) : (high ∩ t).card = if (high ∩ t).Nonempty then 1 else 0 := by
    split
    · have := Finset.card_pos.mpr ‹(high ∩ t).Nonempty›
      have := one t ht
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp ‹¬(high ∩ t).Nonempty›]
  rw [Finset.sum_congr rfl hit, Finset.sum_boole] at count
  exact ⟨linear, bounds, fours, fives, one, by simpa [high] using count.symm⟩

end Erdos810.TripleIncidence

#assert_no_sorry Erdos810.TripleIncidence.sevenFourNumber_eighteen_range
  Erdos810.TripleIncidence.degree_sequence_18_25
