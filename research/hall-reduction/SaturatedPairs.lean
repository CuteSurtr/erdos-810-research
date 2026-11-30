import TripleIncidence

/-! # Equality in the packing bound for pairs with no dense three-edge subfamily -/

set_option autoImplicit false

namespace Erdos810.TripleIncidence

variable {ι α : Type*} [DecidableEq ι] [DecidableEq α]

/-- At equality, the pairs form disjoint paths of length two covering V.
If half the pairs are prescribed disjoint edges, every other pair meets
one of those edges and every point outside them belongs to a unique pair. -/
theorem saturated_pair_extension (I : Finset ι) (V : Finset α) (f : ι → Finset α)
    (inside : ∀ i ∈ I, f i ⊆ V) (size : ∀ i ∈ I, (f i).card = 2)
    (two : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → 3 ≤ (f i ∪ f j).card)
    (three : ∀ i ∈ I, ∀ j ∈ I, ∀ k ∈ I, i ≠ j → i ≠ k → j ≠ k →
      5 ≤ (f i ∪ f j ∪ f k).card)
    (saturated : 3 * I.card = 2 * V.card) (A : Finset ι) (sub : A ⊆ I)
    (independent : (A : Set ι).PairwiseDisjoint f) (half : I.card = 2*A.card) :
    (∀ i ∈ I, i ∉ A → ∃ a ∈ A, (f i ∩ f a).Nonempty) ∧
    (∀ z ∈ V, (∀ a ∈ A, z ∉ f a) → ∃! i, i ∈ I ∧ z ∈ f i) := by
  classical
  have partner (i : ι) (hi : i ∈ I) : ∃ j ∈ I, i ≠ j ∧ (f i ∩ f j).Nonempty := by
    by_contra! isolated
    have restricted (j) (hj : j ∈ I.erase i) : f j ⊆ V \ f i := by
      obtain ⟨ji,jI⟩ := Finset.mem_erase.mp hj
      intro z hz
      exact Finset.mem_sdiff.mpr ⟨inside j jI hz, fun zi ↦
        isolated j jI ji.symm ⟨z, Finset.mem_inter.mpr ⟨zi,hz⟩⟩⟩
    have h := pair_packing (I.erase i) (V \ f i) f restricted
      (fun j hj ↦ size j (Finset.mem_erase.mp hj).2)
      (fun j hj k hk ↦ two j (Finset.mem_erase.mp hj).2 k (Finset.mem_erase.mp hk).2)
      (fun j hj k hk l hl ↦ three j (Finset.mem_erase.mp hj).2 k
        (Finset.mem_erase.mp hk).2 l (Finset.mem_erase.mp hl).2)
    rw [Finset.card_erase_of_mem hi, Finset.card_sdiff_of_subset (inside i hi), size i hi] at h
    have pos := Finset.card_pos.mpr ⟨i,hi⟩
    have room := Finset.card_le_card (inside i hi)
    rw [size i hi] at room
    omega
  have unique (i) (hi : i ∈ I) (a) (ha : a ∈ I) (b) (hb : b ∈ I)
      (ia : i ≠ a) (ib : i ≠ b) (hitA : (f i ∩ f a).Nonempty) (hitB : (f i ∩ f b).Nonempty) :
      a = b := by
    by_contra ab
    obtain ⟨z,hz⟩ := hitB
    obtain ⟨zi,zb⟩ := Finset.mem_inter.mp hz
    have first := Finset.card_union_add_card_inter (f i) (f a)
    have second := Finset.card_union_add_card_inter (f i ∪ f a) (f b)
    have pos := Finset.card_pos.mpr hitA
    have both : 0 < ((f i ∪ f a) ∩ f b).card := Finset.card_pos.mpr
      ⟨z,Finset.mem_inter.mpr ⟨Finset.mem_union_left _ zi,zb⟩⟩
    have large := three i hi a ha b hb ia ib ab
    rw [size i hi,size a ha] at first
    rw [size b hb] at second
    omega
  let mate := fun i ↦ if hi : i ∈ I then (partner i hi).choose else i
  have edge (i) (hi : i ∈ I) : mate i ∈ I ∧ i ≠ mate i ∧ (f i ∩ f (mate i)).Nonempty := by
    simpa [mate,hi] using (partner i hi).choose_spec
  have inj : Set.InjOn mate (↑A : Set ι) := by
    intro a aA b bA equal
    have am := edge a (sub aA)
    have bm := edge b (sub bA)
    rw [← equal] at bm
    exact unique (mate a) am.1 a (sub aA) b (sub bA) am.2.1.symm bm.2.1.symm
      (by simpa only [Finset.inter_comm] using am.2.2)
      (by simpa only [Finset.inter_comm] using bm.2.2)
  have imageSub : A.image mate ⊆ I \ A := by
    intro j hj
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hj
    have ae := edge a (sub ha)
    refine Finset.mem_sdiff.mpr ⟨ae.1,fun hm ↦ ?_⟩
    exact ae.2.2.ne_empty (Finset.disjoint_iff_inter_eq_empty.mp (independent ha hm ae.2.1))
  have all : A.image mate = I \ A := Finset.eq_of_subset_of_card_le imageSub (by
    rw [Finset.card_image_of_injOn inj, Finset.card_sdiff_of_subset sub]
    omega)
  have other (i) (hi : i ∈ I) (out : i ∉ A) : ∃ a ∈ A, (f i ∩ f a).Nonempty := by
    have mem : i ∈ A.image mate := all ▸ Finset.mem_sdiff.mpr ⟨hi,out⟩
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp mem
    exact ⟨a,ha,by simpa only [Finset.inter_comm] using (edge a (sub ha)).2.2⟩
  refine ⟨other,?_⟩
  intro z hz outside
  have covered : ∃ i ∈ I, z ∈ f i := by
    by_contra! hole
    have small := pair_packing I (V.erase z) f (fun i hi y hy ↦ Finset.mem_erase.mpr
      ⟨fun e ↦ hole i hi (e ▸ hy),inside i hi hy⟩) size two three
    rw [Finset.card_erase_of_mem hz] at small
    have pos := Finset.card_pos.mpr ⟨z,hz⟩
    omega
  obtain ⟨i,hi,zi⟩ := covered
  refine ⟨i,⟨hi,zi⟩,?_⟩
  rintro j ⟨hj,zj⟩
  by_contra ji
  obtain ⟨a,ha,hit⟩ := other i hi (fun h ↦ outside i h zi)
  have ia : i ≠ a := fun e ↦ outside a ha (e ▸ zi)
  have ja := unique i hi j hj a (sub ha) (Ne.symm ji) ia ⟨z,Finset.mem_inter.mpr ⟨zi,zj⟩⟩ hit
  exact outside a ha (ja ▸ zj)

end Erdos810.TripleIncidence

#assert_no_sorry Erdos810.TripleIncidence.saturated_pair_extension
