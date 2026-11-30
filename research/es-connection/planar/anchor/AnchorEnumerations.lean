import AnchorCheckedFamilies

namespace OctagonAnchor

open ErdosSzekeres

def anchor : Finset I := anchorIndices
def exterior := Finset.univ \ anchor
def repair : Finset I := repairIndices

def HasChain (up : Bool) (k : Nat) (P : Finset Point) : Prop :=
  ∃ Q ⊆ P, Q.card = k ∧ Turns up Q

theorem gon_in_image {k : Nat} {R : Finset I} (hk : 4 ≤ k) :
    HasConvexNGon k (R.image point) ↔ ∃ s ∈ gons k, s ⊆ R := by
  classical
  constructor
  · rintro ⟨Q,sub,card,cvx⟩
    obtain ⟨s,sR,eq⟩ := Finset.subset_image_iff.mp sub
    rw [← eq,Finset.card_image_of_injective _ injective] at card
    exact ⟨s,(mem_gons hk).2 ⟨card,eq ▸ cvx⟩,sR⟩
  · rintro ⟨s,mem,sub⟩
    obtain ⟨card,cvx⟩ := (mem_gons hk).1 mem
    exact ⟨s.image point,Finset.image_subset_image sub,(Finset.card_image_of_injective _ injective).trans card,cvx⟩

theorem chain_in_image {u : Bool} {k : Nat} {R : Finset I} :
    HasChain u k (R.image point) ↔ ∃ s ∈ chains u k, s ⊆ R := by
  classical
  constructor
  · rintro ⟨Q,sub,card,turn⟩
    obtain ⟨s,sR,eq⟩ := Finset.subset_image_iff.mp sub
    rw [← eq,Finset.card_image_of_injective _ injective] at card
    exact ⟨s,mem_chains.2 ⟨card,eq ▸ turn⟩,sR⟩
  · rintro ⟨s,mem,sub⟩
    obtain ⟨card,turn⟩ := mem_chains.1 mem
    exact ⟨s.image point,Finset.image_subset_image sub,(Finset.card_image_of_injective _ injective).trans card,turn⟩

def allowed (s : Finset I) : Prop :=
  (∀ q ∈ chains false 4, ¬ q ⊆ s) ∧ ∀ q ∈ gons 7, ¬ q ⊆ Finset.univ \ s
instance (s : Finset I) : Decidable (allowed s) := by unfold allowed; infer_instance

def repairs (k : Nat) := (exterior.powersetCard k).filter (fun s => allowed (anchor ∪ s))
def hitters (k : Nat) := (exterior.powersetCard k).filter
  (fun s => ∀ q ∈ gons 7, ¬ q ⊆ Finset.univ \ (anchor ∪ s))

/-- A weak octagon extension has no four-cap and its complement has no convex heptagon. -/
def Weak (D : Finset Point) : Prop := D ⊆ W ∧ ¬ HasChain false 4 D ∧ ¬ HasConvexNGon 7 (W \ D)

theorem difference_image (s : Finset I) : W \ (s.image point) = (Finset.univ \ s).image point := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨hx,out⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    apply Finset.mem_image_of_mem
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun v => out (Finset.mem_image_of_mem _ v)⟩
  · intro hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),?_⟩
    rintro hm
    obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp hm
    exact (Finset.mem_sdiff.mp hi).2 (injective eq ▸ hj)

theorem weak_iff (s : Finset I) : Weak (s.image point) ↔ allowed s := by
  classical
  have all : s.image point ⊆ W := Finset.image_subset_image (Finset.subset_univ _)
  simp only [Weak,all,true_and,difference_image,chain_in_image,gon_in_image (by decide : 4 ≤ 7),allowed]
  push_neg
  rfl

theorem shape_counts : gons 8 = ∅ ∧ chains false 5 = ∅ ∧ (gons 7).card = 55 ∧
    ((gons 7).filter (· ⊆ exterior)).card = 10 ∧
    ((chains true 7).filter (fun s => (16 : I) ∈ s)) = {anchor} ∧
    (∃ q ∈ chains false 4, (16 : I) ∈ q) := by
  simp only [gons_eight,caps_five,gons_seven,cups_seven,caps_four]
  native_decide

private def avoidsListed (family : Finset (Finset I)) (s : Finset I) : Bool :=
  decide ((family.filter (· ⊆ s)).card = 0)

private theorem avoidsListed_iff {family : Finset (Finset I)} {s : Finset I} :
    avoidsListed family s = true ↔ ∀ q ∈ family, ¬ q ⊆ s := by
  rw [avoidsListed, decide_eq_true_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]

private def allowedBool (s : Finset I) :=
  avoidsListed cap4 s && avoidsListed gon7 (Finset.univ \ s)

private theorem allowedBool_iff (s : Finset I) : allowedBool s = true ↔ allowed s := by
  rw [allowedBool, Bool.and_eq_true, allowed, caps_four, gons_seven, avoidsListed_iff, avoidsListed_iff]

private def listedRepairs (k : Nat) :=
  (exterior.powersetCard k).filter (fun s => allowedBool (anchor ∪ s) = true)

private def listedHitters (k : Nat) :=
  (exterior.powersetCard k).filter (fun s => avoidsListed gon7 (Finset.univ \ (anchor ∪ s)) = true)

private theorem repairs_eq (k : Nat) : repairs k = listedRepairs k := by
  apply Finset.filter_congr
  intro s _
  exact (allowedBool_iff _).symm

private theorem hitters_eq (k : Nat) : hitters k = listedHitters k := by
  apply Finset.filter_congr
  intro s _
  rw [gons_seven]
  exact avoidsListed_iff.symm

private theorem counts_checked : (listedHitters 2).card = 25 ∧ (listedRepairs 2).card = 17 ∧
    (listedRepairs 3).card = 34 ∧ (listedRepairs 4).card = 16 ∧ (listedRepairs 5).card = 3 ∧
    (exterior.powerset.filter (fun s => allowedBool (anchor ∪ s) = true ∧ (s.card ≤ 1 ∨ 6 ≤ s.card))).card = 0 ∧
    allowedBool (anchor ∪ repair) = true := by native_decide

theorem repair_counts : (hitters 2).card = 25 ∧ (repairs 2).card = 17 ∧
    (repairs 3).card = 34 ∧ (repairs 4).card = 16 ∧ (repairs 5).card = 3 ∧
    (∀ s ∈ exterior.powerset, s.card ≤ 1 → ¬ allowed (anchor ∪ s)) ∧
    (∀ s ∈ exterior.powerset, 6 ≤ s.card → ¬ allowed (anchor ∪ s)) ∧
    allowed (anchor ∪ repair) := by
  obtain ⟨two,r2,r3,r4,r5,empty,one⟩ := counts_checked
  have boundary {s : Finset I} (hs : s ∈ exterior.powerset) (outside : s.card ≤ 1 ∨ 6 ≤ s.card) :
      ¬ allowed (anchor ∪ s) := by
    intro yes
    exact Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp empty) hs ⟨(allowedBool_iff _).2 yes,outside⟩
  rw [hitters_eq,repairs_eq,repairs_eq,repairs_eq,repairs_eq]
  exact ⟨two,r2,r3,r4,r5,fun _ hs h => boundary hs (Or.inl h),
    fun _ hs h => boundary hs (Or.inr h),(allowedBool_iff _).1 one⟩


end OctagonAnchor

assert_no_sorry OctagonAnchor.shape_counts
#print axioms OctagonAnchor.shape_counts
assert_no_sorry OctagonAnchor.repair_counts
#print axioms OctagonAnchor.repair_counts
