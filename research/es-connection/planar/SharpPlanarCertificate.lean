import PlanarTenWitness
import PlanarTransversals

namespace SharpPlanarCertificate

open ErdosSzekeres TwoDeletions PlanarOmissionBound PlanarTripleSystems TripleSystems Std.Sat

def Refutations := ∀ n, 11 ≤ n → n ≤ 18 → CNF.Unsat (formula n)

theorem bound_of_refutations (checked : Refutations) : MinimalBound 10 := by
  intro W gp none minimal
  by_contra! tooBig
  have limit := plane_eighteen gp (by omega) none minimal
  exact excludes (checked W.card tooBig limit) (model_of_obstruction gp (by omega) none minimal)

def BoundsAll (k : Nat) : Prop := ∀ W : Finset Point, GeneralPosition W → ¬ Repairable W →
  ∃ C ⊆ W, C.card ≤ k ∧ ¬ Repairable C

/-- Least bound for the size of an obstruction to making a real set convex with two deletions. -/
theorem sharp_of_refutations (checked : Refutations) : IsLeast {k | BoundsAll k} 10 := by
  have upper := bound_of_refutations checked
  refine ⟨fun _ gp no => contains_small_of_bound upper gp no,?_⟩
  intro k cond
  obtain ⟨gp,sz,fail,proper⟩ := PlanarTenWitness.minimal_witness
  obtain ⟨C,sub,small,unrepairable⟩ := cond PlanarTenWitness.W gp fail
  have eq : C = PlanarTenWitness.W := by
    by_contra ne
    exact unrepairable (proper C (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩))
  rwa [eq,sz] at small

end SharpPlanarCertificate

assert_no_sorry SharpPlanarCertificate.bound_of_refutations
assert_no_sorry SharpPlanarCertificate.sharp_of_refutations
#print axioms SharpPlanarCertificate.bound_of_refutations
#print axioms SharpPlanarCertificate.sharp_of_refutations
