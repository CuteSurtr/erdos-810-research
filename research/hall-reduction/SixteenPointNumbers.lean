import SixteenPointSoundness

/-! # Exact extremal numbers on sixteen and seventeen points -/

set_option autoImplicit false
namespace Erdos810.TripleIncidence

/-- At most eighteen admissible triples can be placed on sixteen points, and
an explicit family attains this bound. -/
theorem sevenFourNumber_sixteen : sevenFourNumber 16 = 18 := by
  have lower := triple_lower_bound_16
  have upper := sevenFourNumber_incidence_bound 16 (by decide)
  obtain ⟨H,card,uniform,free⟩ := exists_extremal_sevenFourNumber 16
  by_contra! diff
  have size : H.card = 19 := by omega
  obtain ⟨G,normal⟩ := exists_sixteen_normal free uniform size
  exact SixteenSearch.no_sixteen_normal normal

/-- The sixteen-point maximum and the vertex deletion inequality give the
matching upper bound for the archived twenty-one-triple witness on seventeen. -/
theorem sevenFourNumber_seventeen : sevenFourNumber 17 = 21 := by
  have upper := sevenFourNumber_deletion 16
  change sevenFourNumber 17 * 14 ≤ 17 * sevenFourNumber 16 at upper
  rw [sevenFourNumber_sixteen] at upper
  have lower := triple_lower_bound_17
  omega

/-- Any 32-triple free family on 21 points is linear, including families with
a triple attaining the maximum point-degree sum of fifteen. -/
theorem linear_21_of_32 {H : Finset (Finset (Fin 21))} (free : SevenFourFree H)
    (uniform : ∀ t ∈ H, t.card = 3) (size : H.card = 32) : ∀ t ∈ H, IsLinearMember H t := by
  apply linear_of_above_packing_threshold (by decide) free uniform
  · change 3 + sevenFourNumber 16 < H.card
    rw [sevenFourNumber_sixteen,size]
    decide
  · change sevenFourNumber 17 + 2 + 8 < H.card
    rw [sevenFourNumber_seventeen,size]
    decide

end Erdos810.TripleIncidence

#assert_no_sorry Erdos810.TripleIncidence.sevenFourNumber_sixteen
  Erdos810.TripleIncidence.sevenFourNumber_seventeen Erdos810.TripleIncidence.linear_21_of_32
