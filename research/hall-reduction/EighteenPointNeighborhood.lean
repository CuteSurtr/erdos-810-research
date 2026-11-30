import EighteenPointProfile
import SaturatedTripleStar

/-! # The neighborhood of a triple meeting a degree-five point on eighteen vertices -/

set_option autoImplicit false

namespace Erdos810.TripleIncidence

private theorem saturated_pair_structure {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (I : Finset ι) (V : Finset α) (f : ι → Finset α)
    (inside : ∀ i ∈ I, f i ⊆ V) (size : ∀ i ∈ I, (f i).card = 2)
    (two : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → 3 ≤ (f i ∪ f j).card)
    (three : ∀ i ∈ I, ∀ j ∈ I, ∀ k ∈ I, i ≠ j → i ≠ k → j ≠ k →
      5 ≤ (f i ∪ f j ∪ f k).card)
    (saturated : 3 * I.card = 2 * V.card) :
    (∀ z ∈ V, ∃ i ∈ I, z ∈ f i) ∧
    (∀ i ∈ I, ∃! j, j ∈ I ∧ i ≠ j ∧ (f i ∩ f j).Nonempty) := by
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
  constructor
  · intro z hz
    by_contra! hole
    have small := pair_packing I (V.erase z) f (fun i hi y hy ↦ Finset.mem_erase.mpr
      ⟨fun e ↦ hole i hi (e ▸ hy),inside i hi hy⟩) size two three
    rw [Finset.card_erase_of_mem hz] at small
    have pos := Finset.card_pos.mpr ⟨z,hz⟩
    omega
  · intro i hi
    obtain ⟨j,hj,ij,hit⟩ := partner i hi
    exact ⟨j,⟨hj,ij,hit⟩,fun k hk ↦ unique i hi k hk.1 j hj hk.2.1 ij hk.2.2 hit⟩

/-- Outside a root containing a high point, the ten neighboring triples give pairs
that cover the fifteen remaining points. Each pair meets exactly one other pair. -/
theorem high_triple_neighborhood {H : Finset (Finset (Fin 18))} (free : SevenFourFree H)
    (uniform : ∀ t ∈ H, t.card = 3) (size : H.card = 25)
    {e : Finset (Fin 18)} (he : e ∈ H) {x : Fin 18} (xe : x ∈ e) (high : degree H x = 5) :
    (touchingTriples H e).card = 10 ∧
    (∀ t ∈ touchingTriples H e, (t \ e).card = 2) ∧
    (∀ z ∉ e, ∃ t ∈ touchingTriples H e, z ∈ t \ e) ∧
    (∀ t ∈ touchingTriples H e, ∃! u, u ∈ touchingTriples H e ∧ t ≠ u ∧
      ((t \ e) ∩ (u \ e)).Nonempty) := by
  classical
  let I := touchingTriples H e
  let V := (Finset.univ : Finset (Fin 18)) \ e
  let f := fun t : Finset (Fin 18) ↦ t \ e
  have profile := degree_sequence_18_25 free uniform size
  have linear := profile.1
  have ec := uniform e he
  have vc : V.card = 15 := by simp [V, Finset.card_sdiff_of_subset, ec]
  have memI {t} (ht : t ∈ I) := mem_touchingTriples.mp ht
  have sum := Finset.sum_erase_add e (degree H) xe
  have lower := Finset.sum_le_sum (s := e.erase x) (f := fun _ ↦ 4) (g := degree H)
    (fun y _ ↦ by change 4 ≤ degree H y; rcases profile.2.1 y with h|h <;> omega)
  rw [Finset.sum_const, Finset.card_erase_of_mem xe,ec,smul_eq_mul] at lower
  have upper := degree_sum_on_triple (by decide) uniform free he
  have count := degree_sum_eq_touching uniform linear he
  have ten : I.card = 10 := by change (touchingTriples H e).card = 10; omega
  have inside (t) (_ : t ∈ I) : f t ⊆ V := fun z hz ↦
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(Finset.mem_sdiff.mp hz).2⟩
  have sz (t) (ht : t ∈ I) : (f t).card = 2 := by
    obtain ⟨ne,tH,meet⟩ := memI ht
    have exactly : (e ∩ t).card = 1 :=
      le_antisymm (linear e he t tH ne) (Finset.card_pos.mpr meet)
    have complete := Finset.card_sdiff_add_card_inter t e
    rw [Finset.inter_comm t e, exactly, uniform t tH] at complete
    change (t \ e).card = 2
    omega
  have two (t) (ht : t ∈ I) (u) (hu : u ∈ I) (ne : t ≠ u) : 3 ≤ (f t ∪ f u).card := by
    have bound := linear t (memI ht).2.1 u (memI hu).2.1 ne.symm
    have smaller : f t ∩ f u ⊆ t ∩ u := Finset.inter_subset_inter Finset.sdiff_subset Finset.sdiff_subset
    have small := (Finset.card_le_card smaller).trans bound
    have both := Finset.card_union_add_card_inter (f t) (f u)
    rw [sz t ht, sz u hu] at both
    omega
  have three (a) (ha : a ∈ I) (b) (hb : b ∈ I) (c) (hc : c ∈ I)
      (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : 5 ≤ (f a ∪ f b ∪ f c).card :=
    three_outside_points (by decide) free he ec (memI ha).2.1 (memI hb).2.1 (memI hc).2.1
      (memI ha).1 (memI hb).1 (memI hc).1 ab ac bc
  obtain ⟨covers,mates⟩ := saturated_pair_structure I V f inside sz two three (by omega)
  exact ⟨ten,sz,fun z hz ↦ covers z (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hz⟩),mates⟩

end Erdos810.TripleIncidence

#assert_no_sorry Erdos810.TripleIncidence.high_triple_neighborhood
#print axioms Erdos810.TripleIncidence.high_triple_neighborhood
