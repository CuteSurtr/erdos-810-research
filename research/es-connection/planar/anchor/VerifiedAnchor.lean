import AnchorEnumerations
namespace OctagonAnchor
open ErdosSzekeres

theorem avoids : (¬ HasConvexNGon 8 W) ∧ ¬ HasChain false 5 W := by
  constructor
  · rintro h
    obtain ⟨_,mem,_⟩ := (gon_in_image (by decide : 4 ≤ 8)).1 h
    simp [shape_counts.1] at mem
  · rintro h
    obtain ⟨_,mem,_⟩ := chain_in_image.1 h
    simp [shape_counts.2.1] at mem

theorem right_ending_cup {Q : Finset Point} (sub : Q ⊆ W) (sz : Q.card = 7)
    (cup : Turns true Q) (last : point 16 ∈ Q) : Q = anchor.image point := by
  classical
  obtain ⟨s,_,eq⟩ := Finset.subset_image_iff.mp sub
  rw [← eq,Finset.card_image_of_injective _ injective] at sz
  rw [← eq] at last
  obtain ⟨j,hj,e⟩ := Finset.mem_image.mp last
  have mem := mem_chains.2 ⟨sz,eq ▸ cup⟩
  have hit : s ∈ (chains true 7).filter (fun z => (16 : I) ∈ z) :=
    Finset.mem_filter.mpr ⟨mem,injective e ▸ hj⟩
  rw [shape_counts.2.2.2.2.1,Finset.mem_singleton] at hit
  simp [← eq,hit]

theorem anchor_cup : (anchor.image point).card = 7 ∧ Turns true (anchor.image point) := by
  classical
  have hit : anchor ∈ (chains true 7).filter (fun z => (16 : I) ∈ z) := by
    rw [shape_counts.2.2.2.2.1]; simp
  obtain ⟨sz,up⟩ := mem_chains.1 (Finset.mem_filter.mp hit).1
  exact ⟨(Finset.card_image_of_injective _ injective).trans sz,up⟩

theorem right_ending_cap : ∃ Q ⊆ W, Q.card = 4 ∧ Turns false Q ∧ point 16 ∈ Q := by
  classical
  obtain ⟨q,hq,last⟩ := shape_counts.2.2.2.2.2
  obtain ⟨sz,turn⟩ := mem_chains.1 hq
  exact ⟨q.image point,Finset.image_subset_image (Finset.subset_univ _),
    (Finset.card_image_of_injective _ injective).trans sz,turn,Finset.mem_image_of_mem _ last⟩

theorem weak_repair : Weak ((anchor ∪ repair).image point) :=
  (weak_iff _).2 repair_counts.2.2.2.2.2.2.2

theorem no_single_repair {D : Finset Point} (within : D ⊆ W) (extendsCup : anchor.image point ⊆ D)
    (size : (D \ anchor.image point).card ≤ 1) : ¬ Weak D := by
  classical
  obtain ⟨s,_,eq⟩ := Finset.subset_image_iff.mp within
  subst D
  have sub : anchor ⊆ s := by
    intro i hi
    obtain ⟨j,hj,e⟩ := Finset.mem_image.mp (extendsCup (Finset.mem_image_of_mem _ hi))
    exact injective e ▸ hj
  let added := s \ anchor
  have out : added ⊆ exterior := fun _ h => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(Finset.mem_sdiff.mp h).2⟩
  have count : added.card ≤ 1 := by
    rw [← Finset.card_image_of_injective added injective]
    have diff : added.image point = s.image point \ anchor.image point := by
      ext x
      constructor
      · rintro hx
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨ins,away⟩ := Finset.mem_sdiff.mp hi
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ ins,?_⟩
        rintro hx
        obtain ⟨j,hj,e⟩ := Finset.mem_image.mp hx
        exact away (injective e ▸ hj)
      · intro hx
        obtain ⟨ins,away⟩ := Finset.mem_sdiff.mp hx
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ins
        exact Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hi,fun h => away (Finset.mem_image_of_mem _ h)⟩)
    rwa [diff]
  have eq : anchor ∪ added = s := by
    ext x
    simp only [added,Finset.mem_union,Finset.mem_sdiff]
    constructor
    · exact fun h => h.elim (fun ha => sub ha) And.left
    · intro hs
      by_cases ha : x ∈ anchor
      · exact Or.inl ha
      · exact Or.inr ⟨hs,ha⟩
  intro yes
  exact (repair_counts.2.2.2.2.2.1 added (Finset.mem_powerset.mpr out) count) (eq ▸ (weak_iff s).1 yes)

theorem heptagon_counts : (gons 7).card = 55 ∧ ((gons 7).filter (· ⊆ exterior)).card = 10 :=
  ⟨shape_counts.2.2.1,shape_counts.2.2.2.1⟩

theorem extension_counts : (hitters 2).card = 25 ∧ (repairs 2).card = 17 ∧ (repairs 3).card = 34 ∧
    (repairs 4).card = 16 ∧ (repairs 5).card = 3 ∧ ∀ s ∈ exterior.powerset,
    6 ≤ s.card → ¬ allowed (anchor ∪ s) :=
  ⟨repair_counts.1,repair_counts.2.1,repair_counts.2.2.1,repair_counts.2.2.2.1,
   repair_counts.2.2.2.2.1,repair_counts.2.2.2.2.2.2.1⟩

end OctagonAnchor

assert_no_sorry OctagonAnchor.avoids
#print axioms OctagonAnchor.avoids

assert_no_sorry OctagonAnchor.right_ending_cup
#print axioms OctagonAnchor.right_ending_cup

assert_no_sorry OctagonAnchor.anchor_cup
#print axioms OctagonAnchor.anchor_cup

assert_no_sorry OctagonAnchor.right_ending_cap
#print axioms OctagonAnchor.right_ending_cap

assert_no_sorry OctagonAnchor.weak_repair
#print axioms OctagonAnchor.weak_repair

assert_no_sorry OctagonAnchor.no_single_repair
#print axioms OctagonAnchor.no_single_repair

assert_no_sorry OctagonAnchor.heptagon_counts
#print axioms OctagonAnchor.heptagon_counts

assert_no_sorry OctagonAnchor.extension_counts
#print axioms OctagonAnchor.extension_counts
