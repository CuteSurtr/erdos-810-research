import TripleIncidence

/-! # Degree sums in a 32-triple family on 21 points -/

set_option autoImplicit false

namespace Erdos810.TripleIncidence

/-- Count a weight attached to each point once for each triple containing it. -/
theorem sum_incidence_weights {n : ℕ} (H : Finset (Finset (Fin n))) (w : Fin n → ℕ) :
    (∑ x, degree H x * w x) = ∑ t ∈ H, ∑ x ∈ t, w x := by
  classical
  have count := Finset.sum_sum_bipartiteAbove_eq_sum_sum_bipartiteBelow
    (s := Finset.univ) (t := H) (fun (x : Fin n) (t : Finset (Fin n)) ↦ x ∈ t)
    (fun x _ ↦ w x)
  simpa [Finset.bipartiteAbove, Finset.bipartiteBelow, degree] using count

/-- In a (7,4)-free family of 32 triples on 21 points, the largest sum of
the three point degrees on a member triple is either 14 or 15. -/
theorem max_degree_sum_21_32 {H : Finset (Finset (Fin 21))}
    (uniform : ∀ t ∈ H, t.card = 3) (hf : SevenFourFree H) (size : H.card = 32) :
    let S := H.sup (fun t ↦ ∑ x ∈ t, degree H x)
    S = 14 ∨ S = 15 := by
  classical
  let S := H.sup (fun t ↦ ∑ x ∈ t, degree H x)
  change S = 14 ∨ S = 15
  have upper : S ≤ 15 := Finset.sup_le fun _ ht ↦
    degree_sum_on_triple (by decide) uniform hf ht
  have total : ∑ x, degree H x = 96 := calc
    _ = ∑ t ∈ H, t.card := by simpa using sum_incidence_weights H (fun _ ↦ 1)
    _ = H.card * 3 := Finset.sum_const_nat uniform
    _ = 96 := by rw [size]
  have squares : (∑ x, degree H x ^ 2) ≤ 32 * S := calc
    _ = ∑ t ∈ H, ∑ x ∈ t, degree H x := by
      simpa only [pow_two] using sum_incidence_weights H (degree H)
    _ ≤ ∑ _t ∈ H, S := Finset.sum_le_sum fun _ ht ↦
      Finset.le_sup (f := fun t ↦ ∑ x ∈ t, degree H x) ht
    _ = 32 * S := by simp [size]
  have cauchy := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := degree H)
  rw [total, Finset.card_univ, Fintype.card_fin] at cauchy
  omega

end Erdos810.TripleIncidence

#assert_no_sorry Erdos810.TripleIncidence.max_degree_sum_21_32
