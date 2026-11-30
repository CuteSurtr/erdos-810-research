import TwoDeletions

namespace PlanarTransversals

open ErdosSzekeres PolygonTransversals PlanarLocalDeletion TwoDeletions

/-- For N=n+2 with no convex n-gon, N-10 common points belong to all convex (n-1)-gons. -/
theorem common_of_bound (bound : MinimalBound 10) {W : Finset Point} {n : Nat}
    (gp : GeneralPosition W) (hn : 9 ≤ n) (size : W.card=n+2) (none : ¬ HasConvexNGon n W) :
    ∃ B ⊆ W, W.card-10 ≤ B.card ∧ ∀ Q ⊆ W, Q.card=n-1 → ConvexPosition Q → B ⊆ Q := by
  classical
  have fail : ¬ Repairable W := by
    intro yes
    exact none (by simpa [size] using (repair_iff W).mp yes)
  obtain ⟨C,cw,c10,bad⟩ := contains_small_of_bound bound gp fail
  refine ⟨W \ C,Finset.sdiff_subset,by rw [Finset.card_sdiff_of_subset cw];omega,?_⟩
  intro Q qw qn cvx
  have outsideSize : (W \ Q).card = 3 := by rw [Finset.card_sdiff_of_subset qw,qn,size];omega
  have omitted : 3 ≤ (C \ Q).card := by
    by_contra! small
    have eq : C \ (C ∩ Q) = C \ Q := by ext x;simp
    exact bad ⟨C ∩ Q,Finset.inter_subset_left,cvx.mono Finset.inter_subset_right,by rw [eq];omega⟩
  have equal := Finset.eq_of_subset_of_card_le (Finset.sdiff_subset_sdiff cw (Finset.Subset.rfl (s := Q)))
    (show (W \ Q).card ≤ (C \ Q).card by omega)
  intro x hx
  obtain ⟨xw,xc⟩ := Finset.mem_sdiff.mp hx
  by_contra xq
  have member : x ∈ W \ Q := Finset.mem_sdiff.mpr ⟨xw,xq⟩
  rw [← equal] at member
  exact xc (Finset.mem_sdiff.mp member).1

/-- A transversal can retain an arbitrary (n+1)-subset as the place to use the deletion lemma. -/
theorem first_bound {W : Finset Point} {n : Nat} (gp : GeneralPosition W) (hn : 6 ≤ n)
    (large : n+1 ≤ W.card) (none : ¬ HasConvexNGon n W) :
    ∃ D ⊆ W, D.card = W.card-n ∧ ¬ HasConvexNGon (n-1) (W \ D) := by
  classical
  obtain ⟨S,sw,ss⟩ := Finset.exists_subset_card_eq large
  have avoid : ¬ HasConvexNGon (S.card-1) S := by
    intro yes;rw [ss] at yes
    exact none (has_mono (P := ConvexPosition) sw (by simpa using yes))
  obtain ⟨v,inside,bad⟩ := plane_local_deletion S (gp.mono sw) (by omega) avoid
  let A := S.erase v
  have sub : A ⊆ W := (Finset.erase_subset _ _).trans sw
  have card : A.card = n := by rw [Finset.card_erase_of_mem inside,ss];omega
  refine ⟨W \ A,Finset.sdiff_subset,by rw [Finset.card_sdiff_of_subset sub,card],?_⟩
  rw [Finset.sdiff_sdiff_eq_self sub]
  rwa [show n-1=S.card-2 by omega]

/-- For n ≥ 9 and N ≥ n+2, N-n-1 points suffice to meet all convex (n-1)-gons. -/
theorem stronger_of_bound (bound : MinimalBound 10) {W : Finset Point} {n : Nat}
    (gp : GeneralPosition W) (hn : 9 ≤ n) (large : n+2 ≤ W.card) (none : ¬ HasConvexNGon n W) :
    ∃ D ⊆ W, D.card=W.card-n-1 ∧ ¬ HasConvexNGon (n-1) (W \ D) := by
  classical
  obtain ⟨S,sw,ss⟩ := Finset.exists_subset_card_eq large
  have avoid : ¬ HasConvexNGon n S := fun yes => none (has_mono (P := ConvexPosition) sw yes)
  obtain ⟨B,bs,num,common⟩ := common_of_bound bound (gp.mono sw) hn ss avoid
  obtain ⟨a,ab⟩ := Finset.card_pos.mp (show 0<B.card by omega)
  have as := bs ab
  let A := S.erase a
  have aw : A ⊆ W := (Finset.erase_subset _ _).trans sw
  have ac : A.card=n+1 := by rw [Finset.card_erase_of_mem as,ss];omega
  refine ⟨W \ A,Finset.sdiff_subset,by rw [Finset.card_sdiff_of_subset aw,ac];omega,?_⟩
  rw [Finset.sdiff_sdiff_eq_self aw]
  rintro ⟨Q,qa,qs,cvx⟩
  have inside := common Q (qa.trans (Finset.erase_subset a S)) qs cvx ab
  exact (Finset.mem_erase.mp (qa inside)).1 rfl

end PlanarTransversals

assert_no_sorry PlanarTransversals.common_of_bound
assert_no_sorry PlanarTransversals.first_bound
assert_no_sorry PlanarTransversals.stronger_of_bound
#print axioms PlanarTransversals.common_of_bound
#print axioms PlanarTransversals.first_bound
#print axioms PlanarTransversals.stronger_of_bound
