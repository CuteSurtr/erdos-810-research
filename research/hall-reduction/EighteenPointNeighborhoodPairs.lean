import EighteenPointNeighborhood

/-! # The five paths outside a triple containing a degree-five point -/

set_option autoImplicit false

namespace Erdos810.TripleIncidence

variable {n : ℕ}

/-- Ordered neighbors of a root triple that meet outside the root. The first
neighbor contains the root point x, and the second contains the root point y. -/
def neighborhoodPairs (H : Finset (Finset (Fin n))) (e : Finset (Fin n)) (x y : Fin n) :
    Finset (Finset (Fin n) × Finset (Fin n)) :=
  ((touchingTriples H e) ×ˢ (touchingTriples H e)).filter fun p ↦
    x ∈ p.1 ∧ y ∈ p.2 ∧ p.1 ≠ p.2 ∧ ((p.1 \ e) ∩ (p.2 \ e)).Nonempty

theorem mem_neighborhoodPairs {H : Finset (Finset (Fin n))} {e t u : Finset (Fin n)}
    {x y : Fin n} : (t,u) ∈ neighborhoodPairs H e x y ↔
    t ∈ touchingTriples H e ∧ u ∈ touchingTriples H e ∧ x ∈ t ∧ y ∈ u ∧
    t ≠ u ∧ ((t \ e) ∩ (u \ e)).Nonempty := by
  simp [neighborhoodPairs, and_assoc]

private theorem neighborhoodPairs_reverse {H : Finset (Finset (Fin n))} {e t u : Finset (Fin n)}
    {x y : Fin n} (h : (t,u) ∈ neighborhoodPairs H e x y) :
    (u,t) ∈ neighborhoodPairs H e y x := by
  obtain ⟨ht,hu,xt,yu,tu,j⟩ := mem_neighborhoodPairs.mp h
  exact mem_neighborhoodPairs.mpr ⟨hu,ht,yu,xt,tu.symm,by simpa only [Finset.inter_comm] using j⟩

theorem card_neighborhoodPairs_comm (H : Finset (Finset (Fin n))) (e : Finset (Fin n)) (x y : Fin n) :
    (neighborhoodPairs H e x y).card = (neighborhoodPairs H e y x).card := by
  classical
  have eq : (neighborhoodPairs H e x y).image Prod.swap = neighborhoodPairs H e y x := by
    ext ⟨t,u⟩
    constructor
    · rintro h
      obtain ⟨⟨a,b⟩,hp,h⟩ := Finset.mem_image.mp h
      cases h
      exact neighborhoodPairs_reverse hp
    · intro h
      exact Finset.mem_image.mpr ⟨(u,t),neighborhoodPairs_reverse h,rfl⟩
  exact (Finset.card_image_of_injective _ Prod.swap_injective).symm.trans (congrArg Finset.card eq)

private theorem card_neighborhoodPairs_sum {H : Finset (Finset (Fin n))} {e : Finset (Fin n)}
    (he : e ∈ H) (linear : ∀ t ∈ H, IsLinearMember H t) {a b c : Fin n}
    (root : e = {a,b,c}) (bc : b ≠ c)
    (mate : ∀ t ∈ touchingTriples H e, ∃! u, u ∈ touchingTriples H e ∧ t ≠ u ∧
      ((t \ e) ∩ (u \ e)).Nonempty) :
    (neighborhoodPairs H e a b).card + (neighborhoodPairs H e a c).card = degree H a - 1 := by
  classical
  have ae : a ∈ e := by simp [root]
  have be : b ∈ e := by simp [root]
  have ce : c ∈ e := by simp [root]
  have common {t u : Finset (Fin n)} (ht : t ∈ H) (hu : u ∈ H) (tu : t ≠ u)
      {x y : Fin n} (xt : x ∈ t) (xu : x ∈ u) (yt : y ∈ t) (yu : y ∈ u) : x=y :=
    Finset.card_le_one.mp (linear t ht u hu tu.symm) x (Finset.mem_inter.mpr ⟨xt,xu⟩)
      y (Finset.mem_inter.mpr ⟨yt,yu⟩)
  let S := neighborhoodPairs H e a b ∪ neighborhoodPairs H e a c
  have data {t u : Finset (Fin n)} (h : (t,u) ∈ S) :
      t ∈ touchingTriples H e ∧ u ∈ touchingTriples H e ∧ a ∈ t ∧ t ≠ u ∧
      ((t \ e) ∩ (u \ e)).Nonempty := by
    rcases Finset.mem_union.mp h with h|h <;>
      obtain ⟨ht,hu,at',_,ne,j⟩ := mem_neighborhoodPairs.mp h <;> exact ⟨ht,hu,at',ne,j⟩
  have dis : Disjoint (neighborhoodPairs H e a b) (neighborhoodPairs H e a c) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨t,u⟩ first second
    obtain ⟨_,hu,_,bu,_,_⟩ := mem_neighborhoodPairs.mp first
    have cu := (mem_neighborhoodPairs.mp second).2.2.2.1
    obtain ⟨ue,uH,_⟩ := mem_touchingTriples.mp hu
    exact bc (common he uH ue.symm be bu ce cu)
  have projection : S.image Prod.fst = (H.filter (fun t ↦ a ∈ t)).erase e := by
    ext t
    constructor
    · intro h
      obtain ⟨⟨v,u⟩,hp,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hv,_,av,_,_⟩ := data hp
      obtain ⟨ne,mem,_⟩ := mem_touchingTriples.mp hv
      exact Finset.mem_erase.mpr ⟨ne,Finset.mem_filter.mpr ⟨mem,av⟩⟩
    · intro h
      obtain ⟨te,hm⟩ := Finset.mem_erase.mp h
      obtain ⟨tH,at'⟩ := Finset.mem_filter.mp hm
      have ht : t ∈ touchingTriples H e := mem_touchingTriples.mpr ⟨te,tH,a,Finset.mem_inter.mpr ⟨ae,at'⟩⟩
      obtain ⟨u,⟨hu,tu,j⟩,_⟩ := mate t ht
      obtain ⟨_,uH,w,hwe⟩ := mem_touchingTriples.mp hu
      obtain ⟨we,wu⟩ := Finset.mem_inter.mp hwe
      have joined := j
      obtain ⟨z,hz⟩ := j
      obtain ⟨zt,zu⟩ := Finset.mem_inter.mp hz
      obtain ⟨zt',ze⟩ := Finset.mem_sdiff.mp zt
      have za : a ∉ u := fun au ↦ ze ((common tH uH tu zt' (Finset.mem_sdiff.mp zu).1 at' au).symm ▸ ae)
      have cases : w=a ∨ w=b ∨ w=c := by simpa [root] using we
      refine Finset.mem_image.mpr ⟨(t,u),?_,rfl⟩
      rcases cases with rfl|rfl|rfl
      · exact (za wu).elim
      · exact Finset.mem_union_left _ (mem_neighborhoodPairs.mpr ⟨ht,hu,at',wu,tu,joined⟩)
      · exact Finset.mem_union_right _ (mem_neighborhoodPairs.mpr ⟨ht,hu,at',wu,tu,joined⟩)
  have inj : Set.InjOn (Prod.fst : Finset (Fin n) × Finset (Fin n) → Finset (Fin n)) (S : Set _) := by
    rintro ⟨t,u⟩ hu ⟨t',v⟩ hv (same : t=t')
    subst t'
    obtain ⟨ht,ut,_,tu,j⟩ := data hu
    obtain ⟨_,vt,_,tv,k⟩ := data hv
    obtain ⟨_,_,only⟩ := mate t ht
    exact Prod.ext rfl ((only u ⟨ut,tu,j⟩).trans (only v ⟨vt,tv,k⟩).symm)
  calc
    _ = S.card := (Finset.card_union_of_disjoint dis).symm
    _ = (S.image Prod.fst).card := (Finset.card_image_of_injOn inj).symm
    _ = degree H a - 1 := by rw [projection, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨he,ae⟩)]; rfl

/-- At a root with its degree-five point x and other points y and z, two of the
five exterior paths join x to y, two join x to z, and one joins y to z. -/
theorem high_edge_path_counts {H : Finset (Finset (Fin 18))} (free : SevenFourFree H)
    (uniform : ∀ t ∈ H, t.card = 3) (size : H.card = 25)
    {e : Finset (Fin 18)} (he : e ∈ H) {x y z : Fin 18} (root : e = {x,y,z})
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (high : degree H x = 5) :
    (neighborhoodPairs H e x y).card = 2 ∧ (neighborhoodPairs H e x z).card = 2 ∧
    (neighborhoodPairs H e y z).card = 1 := by
  classical
  have profile := degree_sequence_18_25 free uniform size
  have mate := (high_triple_neighborhood free uniform size he (show x ∈ e by simp [root]) high).2.2.2
  have total := degree_sum_on_triple (by decide) uniform free he
  simp [root,xy,xz,yz,high] at total
  have ys := profile.2.1 y
  have zs := profile.2.1 z
  have ly : degree H y = 4 := by omega
  have lz : degree H z = 4 := by omega
  have ey : e = {y,x,z} := by ext v; simp [root]; tauto
  have ez : e = {z,x,y} := by ext v; simp [root]; tauto
  have h₁ := card_neighborhoodPairs_sum he profile.1 root yz mate
  have h₂ := card_neighborhoodPairs_sum he profile.1 ey xz mate
  have h₃ := card_neighborhoodPairs_sum he profile.1 ez xy mate
  rw [card_neighborhoodPairs_comm H e y x, ly] at h₂
  rw [card_neighborhoodPairs_comm H e z x, card_neighborhoodPairs_comm H e z y, lz] at h₃
  omega

end Erdos810.TripleIncidence

#assert_no_sorry Erdos810.TripleIncidence.high_edge_path_counts
#print axioms Erdos810.TripleIncidence.high_edge_path_counts
