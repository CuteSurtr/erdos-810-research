import SharpPlanarCertificate
import TripleSize11
import TripleSize12
import TripleSize13
import TripleSize14
import TripleSize15
import TripleSize16
import TripleSize17
import TripleSize18

namespace SharpPlanarObstruction

open ErdosSzekeres TwoDeletions SharpPlanarCertificate

theorem checked : Refutations := by
  intro n lo hi
  have cases : n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact TripleSize11.no_model
  · exact TripleSize12.no_model
  · exact TripleSize13.no_model
  · exact TripleSize14.no_model
  · exact TripleSize15.no_model
  · exact TripleSize16.no_model
  · exact TripleSize17.no_model
  · exact TripleSize18.no_model

theorem minimal_bound : MinimalBound 10 := bound_of_refutations checked

/-- Every finite real set in general position needing at least three deletions has a subset
of at most ten points with the same property. The least possible universal bound is ten. -/
theorem sharp : IsLeast {k | BoundsAll k} 10 := sharp_of_refutations checked

theorem small_obstruction {W : Finset Point} (gp : GeneralPosition W) (bad : ¬ Repairable W) :
    ∃ C ⊆ W, C.card ≤ 10 ∧ ¬ Repairable C := sharp.1 W gp bad

theorem ten_point_test {W : Finset Point} (gp : GeneralPosition W) (large : 10 ≤ W.card) :
    (∀ S ⊆ W, S.card=10 → HasConvexNGon 8 S) ↔ Repairable W :=
  tests_of_bound minimal_bound gp large

theorem common_vertices {W : Finset Point} {n : Nat} (gp : GeneralPosition W)
    (hn : 9 ≤ n) (size : W.card=n+2) (none : ¬ HasConvexNGon n W) :
    ∃ B ⊆ W, W.card-10 ≤ B.card ∧ ∀ Q ⊆ W, Q.card=n-1 → ConvexPosition Q → B ⊆ Q :=
  PlanarTransversals.common_of_bound minimal_bound gp hn size none

theorem transversal {W : Finset Point} {n : Nat} (gp : GeneralPosition W)
    (hn : 9 ≤ n) (large : n+2 ≤ W.card) (none : ¬ HasConvexNGon n W) :
    ∃ D ⊆ W, D.card=W.card-n-1 ∧ ¬ HasConvexNGon (n-1) (W \ D) :=
  PlanarTransversals.stronger_of_bound minimal_bound gp hn large none

end SharpPlanarObstruction

assert_no_sorry SharpPlanarObstruction.checked
#print axioms SharpPlanarObstruction.checked
assert_no_sorry SharpPlanarObstruction.minimal_bound
#print axioms SharpPlanarObstruction.minimal_bound
assert_no_sorry SharpPlanarObstruction.sharp
#print axioms SharpPlanarObstruction.sharp
assert_no_sorry SharpPlanarObstruction.small_obstruction
#print axioms SharpPlanarObstruction.small_obstruction
assert_no_sorry SharpPlanarObstruction.ten_point_test
#print axioms SharpPlanarObstruction.ten_point_test
assert_no_sorry SharpPlanarObstruction.common_vertices
#print axioms SharpPlanarObstruction.common_vertices
assert_no_sorry SharpPlanarObstruction.transversal
#print axioms SharpPlanarObstruction.transversal
