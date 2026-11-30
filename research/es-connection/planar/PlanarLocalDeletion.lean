import DeletionSystemPlane
import SmallDeletionProofs
import DeletionSize9
import DeletionSize10
import DeletionSize11
import DeletionSize12
import DeletionSize13
import DeletionSize14
import DeletionSize15
import DeletionSize16

namespace PlanarLocalDeletion

open ErdosSzekeres PolygonTransversals SmallDeletion DeletionSystems TenPointReduction

theorem indexed {n : Nat} (large : 7 ≤ n) : IndexedDeletion n := by
  by_cases big : 17 ≤ n
  · exact indexed_above_sixteen big
  have size : n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 := by omega
  rcases size with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact deletion (by decide) seven
  · exact deletion (by decide) eight
  · exact indexed_of_refutation (by decide) DeletionSize9.no_model
  · exact indexed_of_refutation (by decide) DeletionSize10.no_model
  · exact indexed_of_refutation (by decide) DeletionSize11.no_model
  · exact indexed_of_refutation (by decide) DeletionSize12.no_model
  · exact indexed_of_refutation (by decide) DeletionSize13.no_model
  · exact indexed_of_refutation (by decide) DeletionSize14.no_model
  · exact indexed_of_refutation (by decide) DeletionSize15.no_model
  · exact indexed_of_refutation (by decide) DeletionSize16.no_model

/-- Every set of N ≥ 7 real points in general position without a convex (N-1)-gon
has a point whose deletion leaves no convex (N-2)-gon. -/
theorem plane_local_deletion (W : Finset Point) (gp : GeneralPosition W) (large : 7 ≤ W.card)
    (none : ¬ HasConvexNGon (W.card-1) W) :
    ∃ v ∈ W, ¬ HasConvexNGon (W.card-2) (W.erase v) :=
  deletion_of_indexed W (by omega) (indexed large) gp none

/-- Every one-deletion obstruction contains a six-point set with no convex pentagon. -/
theorem six_point_core {W : Finset Point} (gp : GeneralPosition W) (large : 6 ≤ W.card)
    (none : ¬ HasConvexNGon (W.card-1) W) :
    ∃ C ⊆ W, C.card = 6 ∧ ¬ HasConvexNGon 5 C := by
  classical
  let t := W.card-6
  have size : W.card = 6+t := by dsimp [t]; omega
  clear_value t
  induction t generalizing W with
  | zero =>
    exact ⟨W,Finset.Subset.rfl,by omega,by simpa [size] using none⟩
  | succ t ih =>
    obtain ⟨v,hw,avoid⟩ := plane_local_deletion W gp (by omega) none
    have erased := Finset.card_erase_of_mem hw
    have avoid' : ¬ HasConvexNGon ((W.erase v).card-1) (W.erase v) := by
      rwa [show (W.erase v).card-1 = W.card-2 by omega]
    obtain ⟨C,sub,card,bad⟩ := ih (gp.mono (Finset.erase_subset v W)) (by omega) avoid' (by omega)
    exact ⟨C,sub.trans (Finset.erase_subset v W),card,bad⟩

/-- For each point all the other members of all repairing triple deletions
containing that point lie in a single set of size six. -/
theorem six_neighbours {W : Finset Point} (gp : GeneralPosition W) (large : 7 ≤ W.card)
    (none : ¬ HasConvexNGon (W.card-2) W) {v : Point} (hv : v ∈ W) :
    ∃ C ⊆ W.erase v, C.card = 6 ∧
      ∀ T, omission ConvexPosition W T → v ∈ T → T.erase v ⊆ C := by
  classical
  have hs := Finset.card_erase_of_mem hv
  have sub := Finset.erase_subset v W
  have hn : ¬ HasConvexNGon ((W.erase v).card-1) (W.erase v) := by
    rw [show (W.erase v).card-1 = W.card-2 by omega]
    exact fun h => none (has_mono (P := ConvexPosition) sub h)
  obtain ⟨C,hC,h6,core⟩ := six_point_core (gp.mono sub) (by omega) hn
  refine ⟨C,hC,h6,?_⟩
  intro T om vT
  have nv : v ∉ C := fun h => (Finset.mem_erase.mp (hC h)).1 rfl
  have inc : C ∩ T ⊆ T.erase v := by
    intro x hx
    obtain ⟨a,b⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_erase.mpr ⟨fun e => nv (e ▸ a),b⟩
  have lower := two_core_vertices (P := ConvexPosition) (fun h hc => hc.mono h) (hC.trans sub) h6 core om
  have total : (T.erase v).card = 2 := by rw [Finset.card_erase_of_mem vT,om.2.1]
  have eq := Finset.eq_of_subset_of_card_le inc (show (T.erase v).card ≤ (C ∩ T).card by omega)
  rw [← eq]
  exact Finset.inter_subset_left

end PlanarLocalDeletion

assert_no_sorry PlanarLocalDeletion.indexed
#print axioms PlanarLocalDeletion.indexed
assert_no_sorry PlanarLocalDeletion.plane_local_deletion
#print axioms PlanarLocalDeletion.plane_local_deletion
assert_no_sorry PlanarLocalDeletion.six_point_core
#print axioms PlanarLocalDeletion.six_point_core
assert_no_sorry PlanarLocalDeletion.six_neighbours
#print axioms PlanarLocalDeletion.six_neighbours
