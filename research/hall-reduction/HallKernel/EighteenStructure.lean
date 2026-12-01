import EighteenPointLabels
import EighteenPointBridges

/-! # The steps of the eighteen-point bound that use the value on seventeen points

The theorems of `EighteenPointProfile`, `EighteenPointNeighborhood`, `EighteenPointBridges`,
`EighteenPointNeighborhoodPairs`, `EighteenPointNormalForm` and `EighteenPointLabels` that
use the value 21 of `sevenFourNumber 17`. Here that value is the explicit hypothesis `h17`,
so that these proofs do not depend on native evaluation; the statements and the proofs are
otherwise those of the files named above, and the definitions are the ones made there.

The nine theorems from `degree_sequence_18_25` to `exists_eighteen_normal` speak about families
of 25 triples on eighteen points. They belong to the proof of `sevenFourNumber 18 ≤ 24`, by
which no such family exists, and are not separate structural results. Seven of them are steps
of that proof; `unique_star_bridge` and `star_bridge_meets_at_most_two` are not used in it. -/

set_option autoImplicit false
namespace Erdos810.HallKernel.Eighteen

open TripleIncidence

/-- Vertex deletion from the exact seventeen-point bound leaves three possible values. -/
theorem sevenFourNumber_eighteen_range (h17 : sevenFourNumber 17 = 21) : 23 ≤ sevenFourNumber 18 ∧ sevenFourNumber 18 ≤ 25 := by
  have h := sevenFourNumber_deletion 17
  change sevenFourNumber 18 * 15 ≤ 18 * sevenFourNumber 17 at h
  rw [h17] at h
  exact ⟨triple_lower_bound_18, by omega⟩

/-- In the upper case, the three points of degree five lie in fifteen distinct
triples. The other fifteen points all have degree four. -/
theorem degree_sequence_18_25 (h17 : sevenFourNumber 17 = 21) {H : Finset (Finset (Fin 18))} (free : SevenFourFree H)
    (uniform : ∀ t ∈ H, t.card = 3) (size : H.card = 25) :
    (∀ t ∈ H, IsLinearMember H t) ∧
    (∀ x, degree H x = 4 ∨ degree H x = 5) ∧
    (degreeClass H 4).card = 15 ∧ (degreeClass H 5).card = 3 ∧
    (∀ t ∈ H, (degreeClass H 5 ∩ t).card ≤ 1) ∧
    (H.filter (fun t ↦ (degreeClass H 5 ∩ t).Nonempty)).card = 15 := by
  classical
  have linear : ∀ t ∈ H, IsLinearMember H t := by
    apply linear_of_above_packing_threshold (by decide) free uniform
    · change 3 + sevenFourNumber 13 < H.card
      rw [sevenFourNumber_thirteen, size]
      decide
    · change sevenFourNumber 14 + 2 + 7 < H.card
      rw [sevenFourNumber_fourteen, size]
      decide
  have minimum (x : Fin 18) : 4 ≤ degree H x := by
    have outside := free.card_restriction_le uniform (Finset.univ.erase x)
      (show (Finset.univ.erase x).card = 17 by simp)
    rw [h17] at outside
    have complement : H.filter (fun t ↦ t ⊆ Finset.univ.erase x) = H.filter (fun t ↦ x ∉ t) := by
      ext t
      simp [Finset.subset_erase]
    rw [complement] at outside
    have total := Finset.filter_card_add_filter_neg_card_eq_card (s := H) (fun t ↦ x ∈ t)
    change degree H x + _ = H.card at total
    omega
  have cap (t) (ht : t ∈ H) : (∑ x ∈ t, degree H x) ≤ 13 :=
    degree_sum_on_triple (by decide) uniform free ht
  have bounds (x : Fin 18) : degree H x = 4 ∨ degree H x = 5 := by
    have positive : 0 < (H.filter (fun t ↦ x ∈ t)).card := by
      change 0 < degree H x
      have := minimum x
      omega
    obtain ⟨t, ht⟩ := Finset.card_pos.mp positive
    obtain ⟨ht, hx⟩ := Finset.mem_filter.mp ht
    have rest := Finset.sum_le_sum (s := t.erase x) (fun y _ ↦ minimum y)
    rw [Finset.sum_const, Finset.card_erase_of_mem hx, uniform t ht, smul_eq_mul] at rest
    have sum := Finset.sum_erase_add t (degree H) hx
    have := cap t ht
    have := minimum x
    omega
  have classified (x : Fin 18) : degree H x ∈ ({4,5} : Finset ℕ) := by
    simpa using bounds x
  have points := sum_degree_classes {4,5} classified (fun _ ↦ 1)
  have total := sum_degree_classes {4,5} classified id
  norm_num [sum_degrees_eq_three_mul uniform, size] at points total
  have fours : (degreeClass H 4).card = 15 := by omega
  have fives : (degreeClass H 5).card = 3 := by omega
  let high := degreeClass H 5
  have weight (x : Fin 18) : degree H x = 4 + (if x ∈ high then 1 else 0) := by
    rcases bounds x with h|h <;> simp [high, mem_degreeClass, h]
  have one (t) (ht : t ∈ H) : (high ∩ t).card ≤ 1 := by
    have sum := cap t ht
    simp_rw [weight, Finset.sum_add_distrib] at sum
    have h : 12 + (high ∩ t).card ≤ 13 := by
      simpa [Finset.sum_boole, uniform t ht, Finset.filter_mem_eq_inter, Finset.inter_comm] using sum
    omega
  have count := sum_degrees (H := H) high
  rw [Finset.sum_const_nat (m := 5) (fun _ hx ↦ mem_degreeClass.mp hx)] at count
  change (degreeClass H 5).card * 5 = _ at count
  rw [fives] at count
  have hit (t) (ht : t ∈ H) : (high ∩ t).card = if (high ∩ t).Nonempty then 1 else 0 := by
    split
    · have := Finset.card_pos.mpr ‹(high ∩ t).Nonempty›
      have := one t ht
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp ‹¬(high ∩ t).Nonempty›]
  rw [Finset.sum_congr rfl hit, Finset.sum_boole] at count
  exact ⟨linear, bounds, fours, fives, one, by simpa [high] using count.symm⟩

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
theorem high_triple_neighborhood (h17 : sevenFourNumber 17 = 21) {H : Finset (Finset (Fin 18))} (free : SevenFourFree H)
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
  have profile := degree_sequence_18_25 h17 free uniform size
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

/-- Every pair of arms of a degree-five point is met by exactly one triple away
from that point in a putative eighteen-point family of size twenty-five. -/
theorem unique_star_bridge (h17 : sevenFourNumber 17 = 21) {H : Finset (Finset (Fin 18))} (free : SevenFourFree H)
    (uniform : ∀ t ∈ H, t.card = 3) (size : H.card = 25) {x : Fin 18}
    (high : degree H x = 5) {e a : Finset (Fin 18)} (he : e ∈ H) (ha : a ∈ H)
    (xe : x ∈ e) (xa : x ∈ a) (diff : e ≠ a) :
    ∃! t, t ∈ H ∧ x ∉ t ∧ (e ∩ t).Nonempty ∧ (a ∩ t).Nonempty := by
  classical
  have linear := (degree_sequence_18_25 h17 free uniform size).1
  have bound {u v : Finset (Fin 18)} (hu : u ∈ H) (hv : v ∈ H) (uv : u ≠ v)
      {y z : Fin 18} (yu : y ∈ u) (yv : y ∈ v) (zu : z ∈ u) (zv : z ∈ v) : y=z :=
    Finset.card_le_one.mp (linear u hu v hv uv.symm)
      y (Finset.mem_inter.mpr ⟨yu,yv⟩) z (Finset.mem_inter.mpr ⟨zu,zv⟩)
  have touch : a ∈ touchingTriples H e :=
    mem_touchingTriples.mpr ⟨diff.symm,ha,x,Finset.mem_inter.mpr ⟨xe,xa⟩⟩
  obtain ⟨t,⟨ht,at',outside⟩,unique⟩ :=
    (high_triple_neighborhood h17 free uniform size he xe high).2.2.2 a touch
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
theorem star_bridge_meets_at_most_two (h17 : sevenFourNumber 17 = 21) {H : Finset (Finset (Fin 18))} (free : SevenFourFree H)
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
  obtain ⟨_,_,unique⟩ := (high_triple_neighborhood h17 free uniform size he xe high).2.2.2 t te
  have partner {u : Finset (Fin 18)} (hu : u ∈ H) (xu : x ∈ u) (eu : e ≠ u)
      (hit : (u ∩ t).Nonempty) :
      u ∈ touchingTriples H e ∧ t ≠ u ∧ ((t \ e) ∩ (u \ e)).Nonempty := by
    obtain ⟨y,hy⟩ := hit
    obtain ⟨yu,yt⟩ := Finset.mem_inter.mp hy
    have eq := Finset.card_le_one.mp ((degree_sequence_18_25 h17 free uniform size).1 e he u hu eu.symm)
    have ye : y ∉ e := fun v ↦ xt ((eq y (Finset.mem_inter.mpr ⟨v,yu⟩) x (Finset.mem_inter.mpr ⟨xe,xu⟩)) ▸ yt)
    exact ⟨mem_touchingTriples.mpr ⟨eu.symm,hu,x,Finset.mem_inter.mpr ⟨xe,xu⟩⟩,
      fun v ↦ xt (v ▸ xu),y,Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨yt,ye⟩,Finset.mem_sdiff.mpr ⟨yu,ye⟩⟩⟩
  exact ab ((unique a (partner ha xa ea ahit)).trans (unique b (partner hb xb eb bhit)).symm)

private theorem card_neighborhoodPairs_sum {n : ℕ} {H : Finset (Finset (Fin n))} {e : Finset (Fin n)}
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
theorem high_edge_path_counts (h17 : sevenFourNumber 17 = 21) {H : Finset (Finset (Fin 18))} (free : SevenFourFree H)
    (uniform : ∀ t ∈ H, t.card = 3) (size : H.card = 25)
    {e : Finset (Fin 18)} (he : e ∈ H) {x y z : Fin 18} (root : e = {x,y,z})
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (high : degree H x = 5) :
    (neighborhoodPairs H e x y).card = 2 ∧ (neighborhoodPairs H e x z).card = 2 ∧
    (neighborhoodPairs H e y z).card = 1 := by
  classical
  have profile := degree_sequence_18_25 h17 free uniform size
  have mate := (high_triple_neighborhood h17 free uniform size he (show x ∈ e by simp [root]) high).2.2.2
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

private theorem common_point {n : ℕ} {H : Finset (Finset (Fin n))}
    (linear : ∀ t ∈ H, IsLinearMember H t) {a b : Finset (Fin n)} (ha : a ∈ H) (hb : b ∈ H)
    (ab : a ≠ b) {x y : Fin n} (xa : x ∈ a) (xb : x ∈ b) (ya : y ∈ a) (yb : y ∈ b) : x = y :=
  Finset.card_le_one.mp (linear a ha b hb ab.symm) x (Finset.mem_inter.mpr ⟨xa,xb⟩) y (Finset.mem_inter.mpr ⟨ya,yb⟩)

private def Sticks {n : ℕ} (e t u : Finset (Fin n)) :=
  t ≠ u ∧ ((t \ e) ∩ (u \ e)).Nonempty

private theorem sticks_symm {n : ℕ} {e t u : Finset (Fin n)} (rel : Sticks e t u) : Sticks e u t :=
  ⟨rel.1.symm,by simpa only [Finset.inter_comm] using rel.2⟩

/-- At a saturated root, intersecting exterior paths have the same unordered
pair of neighbors. -/
private theorem touching_paths_equal {n : ℕ} {H : Finset (Finset (Fin n))} {e : Finset (Fin n)}
    (mate : ∀ t ∈ touchingTriples H e, ∃! u, u ∈ touchingTriples H e ∧ Sticks e t u)
    {a b c d : Finset (Fin n)} (ha : a ∈ touchingTriples H e) (hb : b ∈ touchingTriples H e)
    (hc : c ∈ touchingTriples H e) (hd : d ∈ touchingTriples H e)
    (ab : Sticks e a b) (cd : Sticks e c d)
    {v : Fin n} (va : v ∈ a) (vc : v ∈ c) (ve : v ∉ e) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have unique {t u w} (ht : t ∈ touchingTriples H e) (hu : u ∈ touchingTriples H e)
      (hw : w ∈ touchingTriples H e) (tu : Sticks e t u) (tw : Sticks e t w) : u=w := by
    obtain ⟨_,_,only⟩ := mate t ht
    exact (only u ⟨hu,tu⟩).trans (only w ⟨hw,tw⟩).symm
  by_cases eq : a=c
  · subst c
    exact Or.inl ⟨rfl,unique ha hb hd ab cd⟩
  · have ac : Sticks e a c := ⟨eq,v,Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨va,ve⟩,Finset.mem_sdiff.mpr ⟨vc,ve⟩⟩⟩
    have eq' := unique ha hb hc ab ac
    subst c
    exact Or.inr ⟨unique hb ha hd (sticks_symm ab) cd,rfl⟩

private def rootRank {n : ℕ} (x y : Fin n) (t : Finset (Fin n)) : ℕ :=
  if x ∈ t then 0 else if y ∈ t then 1 else 2

private theorem oriented_data {n : ℕ} {H : Finset (Finset (Fin n))} {e t u : Finset (Fin n)}
    (linear : ∀ t ∈ H, IsLinearMember H t) (he : e ∈ H) {x y z : Fin n}
    (xe : x ∈ e) (ye : y ∈ e) (ze : z ∈ e) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (pair : (t,u) ∈ orientedNeighborhoodPairs H e x y z) :
    t ∈ touchingTriples H e ∧ u ∈ touchingTriples H e ∧ Sticks e t u ∧ rootRank x y t < rootRank x y u := by
  have other {v : Finset (Fin n)} (hv : v ∈ touchingTriples H e) {a b : Fin n}
      (ae : a ∈ e) (be : b ∈ e) (ab : a ≠ b) (inb : b ∈ v) : a ∉ v := by
    obtain ⟨ve,vH,_⟩ := mem_touchingTriples.mp hv
    exact fun ina ↦ ab (common_point linear he vH ve.symm ae ina be inb)
  rcases Finset.mem_union.mp pair with h|h
  · rcases Finset.mem_union.mp h with h|h
    · obtain ⟨ht,hu,xt,yu,ne,j⟩ := mem_neighborhoodPairs.mp h
      exact ⟨ht,hu,⟨ne,j⟩,by simp [rootRank,xt,yu,other hu xe ye xy yu]⟩
    · obtain ⟨ht,hu,xt,zu,ne,j⟩ := mem_neighborhoodPairs.mp h
      exact ⟨ht,hu,⟨ne,j⟩,by simp [rootRank,xt,other hu xe ze xz zu,other hu ye ze yz zu]⟩
  · obtain ⟨ht,hu,yt,zu,ne,j⟩ := mem_neighborhoodPairs.mp h
    exact ⟨ht,hu,⟨ne,j⟩,by simp [rootRank,yt,other ht xe ye xy yt,other hu xe ze xz zu,other hu ye ze yz zu]⟩

/-- The five exterior paths use disjoint triples of points. -/
theorem high_root_paths_disjoint (h17 : sevenFourNumber 17 = 21) {H : Finset (Finset (Fin 18))} (free : SevenFourFree H)
    (uniform : ∀ t ∈ H, t.card = 3) (size : H.card = 25) {e : Finset (Fin 18)} (he : e ∈ H)
    {x y z : Fin 18} (xe : x ∈ e) (ye : y ∈ e) (ze : z ∈ e)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (high : degree H x = 5) :
    ((orientedNeighborhoodPairs H e x y z : Finset _) : Set _).PairwiseDisjoint (neighborhoodExterior e) := by
  classical
  have linear := (degree_sequence_18_25 h17 free uniform size).1
  have mate : ∀ t ∈ touchingTriples H e, ∃! u, u ∈ touchingTriples H e ∧ Sticks e t u :=
    (high_triple_neighborhood h17 free uniform size he xe high).2.2.2
  rintro ⟨a,b⟩ hp ⟨c,d⟩ hq ne
  apply Finset.disjoint_left.mpr
  intro v vp vq
  obtain ⟨ha,hb,ab,ord1⟩ := oriented_data linear he xe ye ze xy xz yz hp
  obtain ⟨hc,hd,cd,ord2⟩ := oriented_data linear he xe ye ze xy xz yz hq
  obtain ⟨vab,ve⟩ := Finset.mem_sdiff.mp vp
  obtain ⟨vcd,_⟩ := Finset.mem_sdiff.mp vq
  have result : (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
    rcases Finset.mem_union.mp vab with va|vb <;> rcases Finset.mem_union.mp vcd with vc|vd
    · exact touching_paths_equal mate ha hb hc hd ab cd va vc ve
    · exact Or.symm (touching_paths_equal mate ha hb hd hc ab (sticks_symm cd) va vd ve)
    · rcases touching_paths_equal mate hb ha hc hd (sticks_symm ab) cd vb vc ve with ⟨m,n⟩|⟨m,n⟩
      · exact Or.inr ⟨n,m⟩
      · exact Or.inl ⟨n,m⟩
    · rcases touching_paths_equal mate hb ha hd hc (sticks_symm ab) (sticks_symm cd) vb vd ve with ⟨m,n⟩|⟨m,n⟩
      · exact Or.inl ⟨n,m⟩
      · exact Or.inr ⟨n,m⟩
  rcases result with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ne rfl
  · exact (Nat.lt_asymm ord1 ord2)

theorem five_oriented_neighborhood_paths (h17 : sevenFourNumber 17 = 21) {H : Finset (Finset (Fin 18))} (free : SevenFourFree H)
    (uniform : ∀ t ∈ H, t.card = 3) (size : H.card = 25) {e : Finset (Fin 18)} (he : e ∈ H)
    {x y z : Fin 18} (root : e={x,y,z}) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (high : degree H x=5) :
    (orientedNeighborhoodPairs H e x y z).card=5 := by
  classical
  obtain ⟨c1,c2,c3⟩ := high_edge_path_counts h17 free uniform size he root xy xz yz high
  have linear := (degree_sequence_18_25 h17 free uniform size).1
  have same {t : Finset (Fin 18)} (ht : t ∈ touchingTriples H e) {a b : Fin 18}
      (ae : a ∈ e) (be : b ∈ e) (at' : a ∈ t) (bt : b ∈ t) : a=b :=
    common_point linear he (mem_touchingTriples.mp ht).2.1 (mem_touchingTriples.mp ht).1.symm ae at' be bt
  have dis1 : Disjoint (neighborhoodPairs H e x y) (neighborhoodPairs H e x z) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨t,u⟩ first second
    obtain ⟨_,hu,_,yu,_,_⟩ := mem_neighborhoodPairs.mp first
    exact yz (same hu (by simp [root]) (by simp [root]) yu (mem_neighborhoodPairs.mp second).2.2.2.1)
  have dis2 : Disjoint (neighborhoodPairs H e x y ∪ neighborhoodPairs H e x z) (neighborhoodPairs H e y z) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨t,u⟩ first second
    obtain ⟨ht,_,yt,_,_,_⟩ := mem_neighborhoodPairs.mp second
    rcases Finset.mem_union.mp first with a|a <;>
      exact xy (same ht (by simp [root]) (by simp [root]) (mem_neighborhoodPairs.mp a).2.2.1 yt)
  rw [orientedNeighborhoodPairs,Finset.card_union_of_disjoint dis2,Finset.card_union_of_disjoint dis1,c1,c2,c3]

/-- The five disjoint paths partition all fifteen points outside the root. -/
theorem high_root_paths_cover (h17 : sevenFourNumber 17 = 21) {H : Finset (Finset (Fin 18))} (free : SevenFourFree H)
    (uniform : ∀ t ∈ H, t.card = 3) (size : H.card = 25) {e : Finset (Fin 18)} (he : e ∈ H)
    {x y z : Fin 18} (root : e={x,y,z}) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (high : degree H x=5) :
    (orientedNeighborhoodPairs H e x y z).biUnion (neighborhoodExterior e) = Finset.univ \ e := by
  classical
  have xe : x ∈ e := by simp [root]
  have ye : y ∈ e := by simp [root]
  have ze : z ∈ e := by simp [root]
  have linear := (degree_sequence_18_25 h17 free uniform size).1
  have three {t u : Finset (Fin 18)} {a b : Fin 18} (ae : a ∈ e) (be : b ∈ e)
      (h : (t,u) ∈ neighborhoodPairs H e a b) : (neighborhoodExterior e (t,u)).card=3 := by
    obtain ⟨l,m,r,lm,mr,lr,h,_,_⟩ := neighborhoodExterior_eq uniform linear he ae be h
    simp [h,lm,mr,lr]
  have three' : ∀ p ∈ orientedNeighborhoodPairs H e x y z, (neighborhoodExterior e p).card=3 := by
    rintro ⟨t,u⟩ h
    rcases Finset.mem_union.mp h with h|h
    · rcases Finset.mem_union.mp h with h|h
      · exact three xe ye h
      · exact three xe ze h
    · exact three ye ze h
  apply Finset.eq_of_subset_of_card_le
  · intro v hv
    obtain ⟨p,_,hv⟩ := Finset.mem_biUnion.mp hv
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(Finset.mem_sdiff.mp hv).2⟩
  · rw [Finset.card_biUnion (high_root_paths_disjoint h17 free uniform size he xe ye ze xy xz yz high),
        Finset.sum_congr rfl three',Finset.card_sdiff_of_subset (Finset.subset_univ e)]
    simp [five_oriented_neighborhood_paths h17 free uniform size he root xy xz yz high,uniform e he]

private theorem ordered_root (h17 : sevenFourNumber 17 = 21) {H : EighteenFamily} (free : SevenFourFree H) (unif : ∀ t ∈ H, t.card=3)
    (size : H.card=25) : ∃ (e : Finset (Fin 18)) (x y z : Fin 18), e ∈ H ∧
      e={x,y,z} ∧ x≠y ∧ x≠z ∧ y≠z ∧ degree H x=5 := by
  classical
  have profile := degree_sequence_18_25 h17 free unif size
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (degreeClass H 5).card by rw [profile.2.2.2.1]; decide)
  have high := mem_degreeClass.mp hx
  have inc : 0 < (H.filter fun t ↦ x ∈ t).card := by change 0 < degree H x; omega
  obtain ⟨e,he,xe⟩ := Finset.filter_nonempty_iff.mp (Finset.card_pos.mp inc)
  obtain ⟨y,z,yz,rest⟩ := Finset.card_eq_two.mp
    (show (e.erase x).card=2 by rw [Finset.card_erase_of_mem xe,unif e he])
  have ym : y ∈ e.erase x := by simp [rest]
  have zm : z ∈ e.erase x := by simp [rest]
  exact ⟨e,x,y,z,he,by rw [← Finset.insert_erase xe,rest],(Finset.mem_erase.mp ym).1.symm,
    (Finset.mem_erase.mp zm).1.symm,yz,high⟩

/-- The proof relabels a hypothetical 25-triple family with no four triples on seven points so
that the high root is at 0,1,2 and the five paths are in consecutive blocks. The statement says
only that some family in normal form exists. -/
theorem exists_eighteen_normal (h17 : sevenFourNumber 17 = 21) {H : EighteenFamily} (free : SevenFourFree H)
    (unif : ∀ t ∈ H, t.card=3) (size : H.card=25) : ∃ G, EighteenNormal G := by
  classical
  obtain ⟨e,x,y,z,he,root,xy,xz,yz,high⟩ := ordered_root h17 free unif size
  have xe : x∈e := by simp [root]
  have ye : y∈e := by simp [root]
  have ze : z∈e := by simp [root]
  obtain ⟨c1,c2,c3⟩ := high_edge_path_counts h17 free unif size he root xy xz yz high
  obtain ⟨p0,p1,_,hxy⟩ := Finset.card_eq_two.mp c1
  obtain ⟨p2,p3,_,hxz⟩ := Finset.card_eq_two.mp c2
  obtain ⟨p4,hyz⟩ := Finset.card_eq_one.mp c3
  let paths := ![p0,p1,p2,p3,p4]
  let a := ![x,x,x,x,y]
  let b := ![y,y,z,z,z]
  have pair (i : Fin 5) : paths i ∈ neighborhoodPairs H e (a i) (b i) := by
    fin_cases i <;> simp [paths,a,b,hxy,hxz,hyz]
  have insideA (i : Fin 5) : a i ∈ e := by fin_cases i <;> simp [a,xe,ye]
  have insideB (i : Fin 5) : b i ∈ e := by fin_cases i <;> simp [b,ye,ze]
  have all (u) (hu : u ∈ orientedNeighborhoodPairs H e x y z) : ∃ i, paths i = u := by
    rcases Finset.mem_union.mp hu with h|h
    · rcases Finset.mem_union.mp h with h|h
      · rw [hxy] at h
        rcases Finset.mem_insert.mp h with rfl|h
        · exact ⟨0,rfl⟩
        · obtain rfl := Finset.mem_singleton.mp h; exact ⟨1,rfl⟩
      · rw [hxz] at h
        rcases Finset.mem_insert.mp h with rfl|h
        · exact ⟨2,rfl⟩
        · obtain rfl := Finset.mem_singleton.mp h; exact ⟨3,rfl⟩
    · rw [hyz] at h
      obtain rfl := Finset.mem_singleton.mp h; exact ⟨4,rfl⟩
  have linear := (degree_sequence_18_25 h17 free unif size).1
  have shape (i : Fin 5) := neighborhoodExterior_eq unif linear he (insideA i) (insideB i) (pair i)
  choose l m r _ _ _ exterior ht hu using shape
  let pts (i : Fin 5) := ![l i,m i,r i]
  let roots := ![x,y,z]
  let put (v : Fin 18) := if h : v.val<3 then roots ⟨v.val,h⟩
    else pts ⟨(v.val-3)/3,by omega⟩ ⟨(v.val-3)%3,Nat.mod_lt _ (by decide)⟩
  have po (i : Fin 5) (j : Fin 3) : put (pathPoint i j) = pts i j := by
    have h : ¬ (pathPoint i j).val<3 := by dsimp [pathPoint]; omega
    have hi : ((pathPoint i j).val-3)/3=i.val := by dsimp [pathPoint]; omega
    have hj : ((pathPoint i j).val-3)%3=j.val := by dsimp [pathPoint]; omega
    simp only [put,dif_neg h,hi,hj]
  have onto : Function.Surjective put := by
    intro v
    by_cases ve : v∈e
    · rw [root] at ve
      simp only [Finset.mem_insert,Finset.mem_singleton] at ve
      rcases ve with rfl|rfl|rfl
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
    · have vv : v ∈ (Finset.univ : Finset (Fin 18)) \ e := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,ve⟩
      rw [← high_root_paths_cover h17 free unif size he root xy xz yz high] at vv
      obtain ⟨s,hs,vs⟩ := Finset.mem_biUnion.mp vv
      obtain ⟨i,rfl⟩ := all s hs
      have extEq : neighborhoodExterior e (paths i) = {l i,m i,r i} := exterior i
      rw [extEq] at vs
      simp only [Finset.mem_insert,Finset.mem_singleton] at vs
      rcases vs with eq|eq|eq
      · exact ⟨pathPoint i 0,(po i 0).trans eq.symm⟩
      · exact ⟨pathPoint i 1,(po i 1).trans eq.symm⟩
      · exact ⟨pathPoint i 2,(po i 2).trans eq.symm⟩
  let p := Equiv.ofBijective put onto.bijective_of_finite
  let G := relabel p.symm H
  have p0 : p 0=x := rfl
  have p1 : p 1=y := rfl
  have p2 : p 2=z := rfl
  have pf (i : Fin 5) : p (firstAnchor i)=a i := by fin_cases i <;> rfl
  have ps (i : Fin 5) : p (secondAnchor i)=b i := by fin_cases i <;> rfl
  have path (i : Fin 5) (j : Fin 3) : p (pathPoint i j)=pts i j := po i j
  have member {u : Finset (Fin 18)} (mem : u∈H) {v w z : Fin 18} (eq : u={p v,p w,p z}) :
      ({v,w,z} : Finset (Fin 18))∈G := by
    refine Finset.mem_map.mpr ⟨u,mem,?_⟩
    change u.map p.symm.toEmbedding = _
    rw [eq]; simp
  refine ⟨G,free_relabel _ free,?_,by simpa [G,relabel] using size,?_,member he (by rw [root,p0,p1,p2]),?_,?_⟩
  · intro u h
    obtain ⟨s,hs,rfl⟩ := Finset.mem_map.mp h
    change (s.map p.symm.toEmbedding).card=3
    simpa using unif s hs
  · have q := degree_relabel p.symm H (p 0)
    rw [Equiv.symm_apply_apply] at q
    exact q.trans high
  · intro i
    apply member (mem_touchingTriples.mp (mem_neighborhoodPairs.mp (pair i)).1).2.1
    rw [ht i,pf,path,path]; rfl
  · intro i
    apply member (mem_touchingTriples.mp (mem_neighborhoodPairs.mp (pair i)).2.1).2.1
    rw [hu i,ps,path,path]; rfl

end Erdos810.HallKernel.Eighteen

#print axioms Erdos810.HallKernel.Eighteen.sevenFourNumber_eighteen_range
#print axioms Erdos810.HallKernel.Eighteen.degree_sequence_18_25
#print axioms Erdos810.HallKernel.Eighteen.high_triple_neighborhood
#print axioms Erdos810.HallKernel.Eighteen.unique_star_bridge
#print axioms Erdos810.HallKernel.Eighteen.star_bridge_meets_at_most_two
#print axioms Erdos810.HallKernel.Eighteen.high_edge_path_counts
#print axioms Erdos810.HallKernel.Eighteen.high_root_paths_disjoint
#print axioms Erdos810.HallKernel.Eighteen.five_oriented_neighborhood_paths
#print axioms Erdos810.HallKernel.Eighteen.high_root_paths_cover
#print axioms Erdos810.HallKernel.Eighteen.exists_eighteen_normal
