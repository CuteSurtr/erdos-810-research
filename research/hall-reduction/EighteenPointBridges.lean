import EighteenPointNeighborhood

/-! # Bridges between two arms at a degree-five point -/

set_option autoImplicit false

namespace Erdos810.TripleIncidence

/-- Every pair of arms of a degree-five point is met by exactly one triple away
from that point in a putative eighteen-point family of size twenty-five. -/
theorem unique_star_bridge {H : Finset (Finset (Fin 18))} (free : SevenFourFree H)
    (uniform : ∀ t ∈ H, t.card = 3) (size : H.card = 25) {x : Fin 18}
    (high : degree H x = 5) {e a : Finset (Fin 18)} (he : e ∈ H) (ha : a ∈ H)
    (xe : x ∈ e) (xa : x ∈ a) (diff : e ≠ a) :
    ∃! t, t ∈ H ∧ x ∉ t ∧ (e ∩ t).Nonempty ∧ (a ∩ t).Nonempty := by
  classical
  have linear := (degree_sequence_18_25 free uniform size).1
  have bound {u v : Finset (Fin 18)} (hu : u ∈ H) (hv : v ∈ H) (uv : u ≠ v)
      {y z : Fin 18} (yu : y ∈ u) (yv : y ∈ v) (zu : z ∈ u) (zv : z ∈ v) : y=z :=
    Finset.card_le_one.mp (linear u hu v hv uv.symm)
      y (Finset.mem_inter.mpr ⟨yu,yv⟩) z (Finset.mem_inter.mpr ⟨zu,zv⟩)
  have touch : a ∈ touchingTriples H e :=
    mem_touchingTriples.mpr ⟨diff.symm,ha,x,Finset.mem_inter.mpr ⟨xe,xa⟩⟩
  obtain ⟨t,⟨ht,at',outside⟩,unique⟩ :=
    (high_triple_neighborhood free uniform size he xe high).2.2.2 a touch
  obtain ⟨z,hz⟩ := outside
  obtain ⟨za,zt⟩ := Finset.mem_inter.mp hz
  obtain ⟨za',ze⟩ := Finset.mem_sdiff.mp za
  have zt' := (Finset.mem_sdiff.mp zt).1
  have tH := (mem_touchingTriples.mp ht).2.1
  have xt : x ∉ t := fun xmem ↦ ze ((bound ha tH at' za' zt' xa xmem).symm ▸ xe)
  refine ⟨t,⟨tH,xt,(mem_touchingTriples.mp ht).2.2,z,Finset.mem_inter.mpr ⟨za',zt'⟩⟩,?_⟩
  rintro u ⟨hu,xu,ue,ua⟩
  obtain ⟨y,hy⟩ := ua
  obtain ⟨ya,yu⟩ := Finset.mem_inter.mp hy
  have ye : y ∉ e := fun inc ↦ xu ((bound he ha diff inc ya xe xa) ▸ yu)
  exact unique u ⟨mem_touchingTriples.mpr ⟨fun eq ↦ xu (eq ▸ xe),hu,ue⟩,
    fun eq ↦ xu (eq ▸ xa),y,Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨ya,ye⟩,Finset.mem_sdiff.mpr ⟨yu,ye⟩⟩⟩

/-- A triple away from a high point can meet at most two of its five arms. -/
theorem star_bridge_meets_at_most_two {H : Finset (Finset (Fin 18))} (free : SevenFourFree H)
    (uniform : ∀ t ∈ H, t.card = 3) (size : H.card = 25) {x : Fin 18}
    (high : degree H x = 5) {t : Finset (Fin 18)} (ht : t ∈ H) (xt : x ∉ t) :
    (H.filter (fun a ↦ x ∈ a ∧ (a ∩ t).Nonempty)).card ≤ 2 := by
  classical
  by_contra! many
  obtain ⟨e,a,b,hem,ham,hbm,ea,eb,ab⟩ := Finset.two_lt_card_iff.mp many
  obtain ⟨he,xe,ehit⟩ := Finset.mem_filter.mp hem
  obtain ⟨ha,xa,ahit⟩ := Finset.mem_filter.mp ham
  obtain ⟨hb,xb,bhit⟩ := Finset.mem_filter.mp hbm
  have te : t ∈ touchingTriples H e :=
    mem_touchingTriples.mpr ⟨fun eq ↦ xt (eq ▸ xe),ht,ehit⟩
  obtain ⟨_,_,unique⟩ := (high_triple_neighborhood free uniform size he xe high).2.2.2 t te
  have partner {u : Finset (Fin 18)} (hu : u ∈ H) (xu : x ∈ u) (eu : e ≠ u)
      (hit : (u ∩ t).Nonempty) :
      u ∈ touchingTriples H e ∧ t ≠ u ∧ ((t \ e) ∩ (u \ e)).Nonempty := by
    obtain ⟨y,hy⟩ := hit
    obtain ⟨yu,yt⟩ := Finset.mem_inter.mp hy
    have eq := Finset.card_le_one.mp ((degree_sequence_18_25 free uniform size).1 e he u hu eu.symm)
    have ye : y ∉ e := fun v ↦ xt ((eq y (Finset.mem_inter.mpr ⟨v,yu⟩) x (Finset.mem_inter.mpr ⟨xe,xu⟩)) ▸ yt)
    exact ⟨mem_touchingTriples.mpr ⟨eu.symm,hu,x,Finset.mem_inter.mpr ⟨xe,xu⟩⟩,
      fun v ↦ xt (v ▸ xu),y,Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨yt,ye⟩,Finset.mem_sdiff.mpr ⟨yu,ye⟩⟩⟩
  exact ab ((unique a (partner ha xa ea ahit)).trans (unique b (partner hb xb eb bhit)).symm)

end Erdos810.TripleIncidence

#assert_no_sorry Erdos810.TripleIncidence.unique_star_bridge
#print axioms Erdos810.TripleIncidence.unique_star_bridge
#assert_no_sorry Erdos810.TripleIncidence.star_bridge_meets_at_most_two
#print axioms Erdos810.TripleIncidence.star_bridge_meets_at_most_two
