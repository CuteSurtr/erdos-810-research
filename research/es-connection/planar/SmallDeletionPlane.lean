import SmallDeletion
import ErdosSzekeres.Omission.ProjectiveTransfer

namespace SmallDeletion

open ErdosSzekeres Std.Sat

def IndexedDeletion (n : Nat) : Prop :=
  ∀ p : Fin n → Point, StrictMono (fun i => p i 0) → GeneralPosition (Finset.univ.image p) →
    (∀ v, ¬ ConvexPosition ((without v).image p)) →
    ∃ v, ∀ w ≠ v, ¬ ConvexPosition ((withoutPair v w).image p)

theorem deletion_of_image {n : Nat} (large : 5 ≤ n) (rule : IndexedDeletion n)
    (p : Fin n → Point) (hx : StrictMono (fun i => p i 0)) (gp : GeneralPosition (Finset.univ.image p))
    (avoid : ¬ HasConvexNGon (n-1) (Finset.univ.image p)) :
    ∃ v ∈ Finset.univ.image p, ¬ HasConvexNGon (n-2) ((Finset.univ.image p).erase v) := by
  classical
  let S := Finset.univ.image p
  have inj : Function.Injective p := fun _ _ e => hx.injective (congrArg (fun z : Point => z 0) e)
  have size : S.card = n := by simp [S,Finset.card_image_of_injective _ inj]
  have one (v : Fin n) : ¬ ConvexPosition ((without v).image p) := by
    intro cvx
    exact avoid ⟨_,Finset.image_subset_image (Finset.erase_subset _ _),
      by simp [Finset.card_image_of_injective _ inj],cvx⟩
  obtain ⟨v,term⟩ := rule p hx gp one
  have pv : p v ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  refine ⟨p v,pv,?_⟩
  rintro ⟨Q,sub,qcard,cvx⟩
  change Q ⊆ S.erase (p v) at sub
  have n1 : (S.erase (p v)).card = n-1 := by rw [Finset.card_erase_of_mem pv,size]
  have only : ((S.erase (p v)) \ Q).card = 1 := by rw [Finset.card_sdiff_of_subset sub,n1,qcard]; omega
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp only
  have member : z ∈ (S.erase (p v)) \ Q := by simp [hz]
  obtain ⟨different,zin⟩ := Finset.mem_erase.mp (Finset.mem_sdiff.mp member).1
  obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp zin
  have eq : (S.erase (p v)).erase (p w) = Q := by
    have t := Finset.sdiff_sdiff_eq_self sub
    rwa [hz,Finset.sdiff_singleton_eq_erase] at t
  apply term w (fun e => different (congrArg p e))
  simpa [withoutPair,without,Finset.image_erase inj,S] using
    (show ConvexPosition ((S.erase (p v)).erase (p w)) from eq ▸ cvx)

/-- Transfer a checked formula to an arbitrary unordered real set, including repeated x-coordinates. -/
theorem deletion_of_indexed (S : Finset Point) (large : 5 ≤ S.card)
    (rule : IndexedDeletion S.card) (gp : GeneralPosition S)
    (avoid : ¬ HasConvexNGon (S.card-1) S) :
    ∃ v ∈ S, ¬ HasConvexNGon (S.card-2) (S.erase v) := by
  classical
  obtain ⟨e,gpW,order⟩ := Suk.exists_horizontal_image S gp
  let W := S.image e
  have card : W.card = S.card := Finset.card_image_of_injective _ e.injective
  obtain ⟨c,full⟩ := Omission.exists_configuration W gpW order
  have restored : W.image e.symm = S := by
    ext x
    simp [W]
  have noW : ¬ HasConvexNGon (W.card-1) (Finset.univ.image c.point) := by
    rw [full,card]
    intro yes
    have h := yes.linearEquiv e.symm
    exact avoid (restored ▸ h)
  obtain ⟨v,hw,exclude⟩ := deletion_of_image (n := W.card) (by omega) (card.symm ▸ rule)
    c.point c.xOrder (by rwa [full]) noW
  rw [full] at hw exclude
  obtain ⟨x,xs,rfl⟩ := Finset.mem_image.mp hw
  refine ⟨x,xs,?_⟩
  intro yes
  apply exclude
  rw [card]
  have h := yes.linearEquiv e
  rwa [Finset.image_erase e.injective] at h

theorem deletion_of_set (S : Finset Point) (large : 5 ≤ S.card)
    (no : CNF.Unsat (numbered (constraints S.card))) (gp : GeneralPosition S)
    (avoid : ¬ HasConvexNGon (S.card-1) S) :
    ∃ v ∈ S, ¬ HasConvexNGon (S.card-2) (S.erase v) :=
  deletion_of_indexed S large (deletion large no) gp avoid

end SmallDeletion

assert_no_sorry SmallDeletion.deletion_of_image
assert_no_sorry SmallDeletion.deletion_of_set
#print axioms SmallDeletion.deletion_of_image
#print axioms SmallDeletion.deletion_of_set


assert_no_sorry SmallDeletion.deletion_of_indexed
#print axioms SmallDeletion.deletion_of_indexed
