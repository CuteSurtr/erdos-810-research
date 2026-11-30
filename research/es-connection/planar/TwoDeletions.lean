import PlanarTripleSystems
import Mathlib.Data.Finset.Max

namespace TwoDeletions

open ErdosSzekeres

/-- Some convex subset omits at most two members of the given set. -/
def Repairable (W : Finset Point) : Prop := ∃ Q ⊆ W, ConvexPosition Q ∧ (W \ Q).card ≤ 2

theorem repair_iff (W : Finset Point) : Repairable W ↔ HasConvexNGon (W.card-2) W := by
  classical
  constructor
  · rintro ⟨Q,sub,convex,bound⟩
    rw [Finset.card_sdiff_of_subset sub] at bound
    obtain ⟨A,inc,size⟩ := Finset.exists_subset_card_eq (show W.card-2 ≤ Q.card by omega)
    exact ⟨A,inc.trans sub,size,convex.mono inc⟩
  · rintro ⟨Q,sub,card,convex⟩
    exact ⟨Q,sub,convex,by rw [Finset.card_sdiff_of_subset sub,card];omega⟩

theorem hereditary {S W : Finset Point} (inside : S ⊆ W) (repaired : Repairable W) : Repairable S := by
  classical
  obtain ⟨Q,qw,yes,bound⟩ := repaired
  refine ⟨S ∩ Q,Finset.inter_subset_left,yes.mono Finset.inter_subset_right,?_⟩
  apply (Finset.card_le_card (t := W \ Q) ?_).trans bound
  intro x hx
  obtain ⟨xs,notBoth⟩ := Finset.mem_sdiff.mp hx
  exact Finset.mem_sdiff.mpr ⟨inside xs,fun xq => notBoth (Finset.mem_inter.mpr ⟨xs,xq⟩)⟩

def MinimalBound (n : Nat) : Prop := ∀ W : Finset Point, GeneralPosition W →
  ¬ HasConvexNGon (W.card-2) W → (∀ v ∈ W, HasConvexNGon (W.card-3) (W.erase v)) → W.card ≤ n

theorem contains_small_of_bound {n : Nat} (bound : MinimalBound n) {W : Finset Point}
    (gp : GeneralPosition W) (bad : ¬ Repairable W) : ∃ C ⊆ W, C.card ≤ n ∧ ¬ Repairable C := by
  classical
  let candidates := W.powerset.filter (fun C => ¬ Repairable C)
  have full : W ∈ candidates := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl,bad⟩
  obtain ⟨C,member,small⟩ := candidates.exists_min_image Finset.card ⟨W,full⟩
  obtain ⟨cp,fail⟩ := Finset.mem_filter.mp member
  have sub := Finset.mem_powerset.mp cp
  refine ⟨C,sub,bound C (gp.mono sub) (fun yes => fail ((repair_iff C).mpr yes)) ?_,fail⟩
  intro v hv
  have size := Finset.card_erase_of_mem hv
  have positive := Finset.card_pos.mpr ⟨v,hv⟩
  have repaired : Repairable (C.erase v) := by
    by_contra no
    have h := small _ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset v C).trans sub),no⟩)
    omega
  have good := (repair_iff _).mp repaired
  rwa [show (C.erase v).card-2 = C.card-3 by omega] at good

theorem tests_of_bound (bound : MinimalBound 10) {W : Finset Point} (gp : GeneralPosition W) (large : 10 ≤ W.card) :
    (∀ S ⊆ W, S.card = 10 → HasConvexNGon 8 S) ↔ Repairable W := by
  classical
  constructor
  · intro every
    by_contra no
    obtain ⟨C,cw,c10,bad⟩ := contains_small_of_bound bound gp no
    obtain ⟨S,cs,sw,ss⟩ := Finset.exists_subsuperset_card_eq cw c10 large
    apply bad (hereditary cs ((repair_iff S).mpr ?_))
    simpa [ss] using every S sw ss
  · intro yes S sub size
    simpa [size] using (repair_iff S).mp (hereditary sub yes)

end TwoDeletions

assert_no_sorry TwoDeletions.repair_iff
assert_no_sorry TwoDeletions.hereditary
assert_no_sorry TwoDeletions.contains_small_of_bound
assert_no_sorry TwoDeletions.tests_of_bound
#print axioms TwoDeletions.repair_iff
#print axioms TwoDeletions.hereditary
#print axioms TwoDeletions.contains_small_of_bound
#print axioms TwoDeletions.tests_of_bound
