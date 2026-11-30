import SaturatedPairs
import LinearDegreePacking

/-! # The neighborhoods of the arms of a saturated star -/

set_option autoImplicit false

namespace Erdos810.TripleIncidence

variable {n : ℕ} {H : Finset (Finset (Fin n))}

/-- The other triples that meet a given member. -/
def touchingTriples (H : Finset (Finset (Fin n))) (e : Finset (Fin n)) :
    Finset (Finset (Fin n)) :=
  (H.erase e).filter (fun t ↦ (e ∩ t).Nonempty)

@[simp] theorem mem_touchingTriples {e t : Finset (Fin n)} :
    t ∈ touchingTriples H e ↔ t ≠ e ∧ t ∈ H ∧ (e ∩ t).Nonempty := by
  simp [touchingTriples, and_assoc]

/-- In a linear family the sum of the three point degrees counts the three
incidences of the member itself and one for each other member it meets. -/
theorem degree_sum_eq_touching (uniform : ∀ t ∈ H, t.card = 3)
    (linear : ∀ t ∈ H, IsLinearMember H t) {e : Finset (Fin n)} (he : e ∈ H) :
    (∑ x ∈ e, degree H x) = (touchingTriples H e).card + 3 := by
  classical
  have restrict : (∑ t ∈ touchingTriples H e, (e ∩ t).card) =
      ∑ t ∈ H.erase e, (e ∩ t).card := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro t ht out
    have empty : ¬(e ∩ t).Nonempty := fun meet ↦ out (Finset.mem_filter.mpr ⟨ht,meet⟩)
    exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp empty)
  rw [sum_degrees, ← Finset.sum_erase_add _ _ he, Finset.inter_self, uniform e he, ← restrict]
  rw [Finset.sum_const_nat (m := 1) (fun t ht ↦ ?_), Nat.mul_one]
  obtain ⟨ne,hm,meet⟩ := mem_touchingTriples.mp ht
  exact le_antisymm (linear e he t hm ne) (Finset.card_pos.mpr meet)

/-- If n is three times the center degree and the root degree sum reaches twice
that degree plus one, each point outside the whole star occurs in a unique
triple meeting the root. Each such triple also touches a different arm. -/
theorem saturated_star_neighborhood (hn : 7 ≤ n) (hf : SevenFourFree H)
    (uniform : ∀ t ∈ H, t.card = 3) (linear : ∀ t ∈ H, IsLinearMember H t)
    (x : Fin n) (order : n = 3*degree H x) {e : Finset (Fin n)} (he : e ∈ H) (xe : x ∈ e)
    (full : (∑ y ∈ e, degree H y) = 2*degree H x+1) :
    (∀ t ∈ touchingTriples H e, x ∉ t →
      ∃ a ∈ H, x ∈ a ∧ a ≠ e ∧ (t ∩ a).Nonempty) ∧
    (∀ z : Fin n, (∀ a ∈ H, x ∈ a → z ∉ a) →
      ∃! t, t ∈ H ∧ z ∈ t ∧ (e ∩ t).Nonempty) := by
  classical
  let I := touchingTriples H e
  let V := Finset.univ \ e
  let f := fun t : Finset (Fin n) ↦ t \ e
  let A := (H.filter (fun t ↦ x ∈ t)).erase e
  have ec := uniform e he
  have vc : V.card = n-3 := by simp [V,Finset.card_sdiff_of_subset,ec]
  have memI {t} (ht : t ∈ I) := mem_touchingTriples.mp ht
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
    three_outside_points hn hf he ec (memI ha).2.1 (memI hb).2.1 (memI hc).2.1
      (memI ha).1 (memI hb).1 (memI hc).1 ab ac bc
  have acard : A.card = degree H x - 1 := Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨he,xe⟩)
  have icard : I.card + 3 = 2*degree H x + 1 := (degree_sum_eq_touching uniform linear he).symm.trans full
  have subset : A ⊆ I := by
    intro a ha
    obtain ⟨ne,ast⟩ := Finset.mem_erase.mp ha
    obtain ⟨aH,xa⟩ := Finset.mem_filter.mp ast
    exact mem_touchingTriples.mpr ⟨ne,aH,x,Finset.mem_inter.mpr ⟨xe,xa⟩⟩
  have independent : (A : Set _).PairwiseDisjoint f := by
    have incl (a : Finset (Fin n)) : f a ⊆ a.erase x := fun y hy ↦
      Finset.mem_erase.mpr ⟨fun eq ↦ (Finset.mem_sdiff.mp hy).2 (eq ▸ xe),(Finset.mem_sdiff.mp hy).1⟩
    intro a ha b hb ne
    exact (disjoint_star_arms linear x (Finset.mem_erase.mp ha).2 (Finset.mem_erase.mp hb).2 ne).mono
      (incl a) (incl b)
  obtain ⟨other,unique⟩ := saturated_pair_extension I V f inside sz two three (by omega)
    A subset independent (by omega)
  constructor
  · intro t ht xt
    obtain ⟨a,ha,hit⟩ := other t ht (fun h ↦ xt (Finset.mem_filter.mp (Finset.mem_erase.mp h).2).2)
    obtain ⟨ae,ast⟩ := Finset.mem_erase.mp ha
    obtain ⟨aH,xa⟩ := Finset.mem_filter.mp ast
    obtain ⟨y,hy⟩ := hit
    obtain ⟨yt,ya⟩ := Finset.mem_inter.mp hy
    exact ⟨a,aH,xa,ae,y,Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp yt).1,(Finset.mem_sdiff.mp ya).1⟩⟩
  · intro z outside
    have ze := outside e he xe
    have outA (a) (ha : a ∈ A) : z ∉ f a := by
      obtain ⟨aH,xa⟩ := Finset.mem_filter.mp (Finset.mem_erase.mp ha).2
      exact fun h ↦ outside a aH xa (Finset.mem_sdiff.mp h).1
    obtain ⟨t,⟨ht,zt⟩,only⟩ := unique z (Finset.mem_sdiff.mpr ⟨Finset.mem_univ z,ze⟩) outA
    obtain ⟨_,tH,meet⟩ := memI ht
    refine ⟨t, ⟨tH,(Finset.mem_sdiff.mp zt).1,meet⟩,?_⟩
    rintro u ⟨uH,zu,umeet⟩
    exact only u ⟨mem_touchingTriples.mpr ⟨fun eq ↦ ze (eq ▸ zu),uH,umeet⟩,
      Finset.mem_sdiff.mpr ⟨zu,ze⟩⟩

end Erdos810.TripleIncidence

#assert_no_sorry Erdos810.TripleIncidence.degree_sum_eq_touching
  Erdos810.TripleIncidence.saturated_star_neighborhood
