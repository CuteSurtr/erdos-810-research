import SixteenPointProfile

/-! # A normalized star in the hypothetical nineteen-triple family -/

set_option autoImplicit false

namespace Erdos810.TripleIncidence

variable {H : Finset (Finset (Fin 16))}

/-- A degree-four center with four distinct high partners and four distinct low
partners. Each pair of corresponding partners forms a triple with the center. -/
structure SixteenStar (H : Finset (Finset (Fin 16))) where
  center : Fin 16
  high : Fin 4 ↪ Fin 16
  low : Fin 4 ↪ Fin 16
  center_degree : degree H center = 4
  high_degree : ∀ i, degree H (high i) = 4
  low_degree : ∀ i, degree H (low i) = 3
  high_ne_center : ∀ i, high i ≠ center
  members : ∀ i, {center,high i,low i} ∈ H

theorem exists_sixteen_star (hf : SevenFourFree H) (uniform : ∀ t ∈ H, t.card = 3)
    (size : H.card = 19) : Nonempty (SixteenStar H) := by
  classical
  obtain ⟨linear,degrees,threes,fours⟩ := degree_sequence_16_19 hf uniform size
  let L := degreeClass H 3
  let bad := H.filter (fun t ↦ 2 ≤ (L ∩ t).card)
  have hit (t) (ht : t ∈ H) : 1 ≤ (L ∩ t).card := by
    apply Finset.card_pos.mpr
    by_contra none
    have all (y) (hy : y ∈ t) : degree H y = 4 := (degrees y).resolve_left
      (fun h ↦ none ⟨y,Finset.mem_inter.mpr ⟨mem_degreeClass.mpr h,hy⟩⟩)
    have cap := degree_sum_on_triple (by decide : 12 ≤ 16) uniform hf ht
    rw [Finset.sum_const_nat all,uniform t ht] at cap
    omega
  have exactCount : (∑ t ∈ H, (L ∩ t).card) = 21 := by
    rw [← sum_degrees L,Finset.sum_const_nat (m := 3) (fun _ h ↦ mem_degreeClass.mp h),threes]
  have cardbad : bad.card ≤ 2 := by
    have incl : bad ⊆ H := Finset.filter_subset _ _
    rw [← Finset.sum_sdiff incl] at exactCount
    have twos := Finset.sum_le_sum (s := bad) (f := fun _ ↦ (2:ℕ)) (g := fun t ↦ (L ∩ t).card)
      (fun _ h ↦ (Finset.mem_filter.mp h).2)
    have ones := Finset.sum_le_sum (s := H \ bad) (f := fun _ ↦ (1:ℕ)) (g := fun t ↦ (L ∩ t).card)
      (fun t h ↦ hit t (Finset.mem_sdiff.mp h).1)
    rw [Finset.sum_const,smul_eq_mul] at twos
    simp only [Finset.sum_const,smul_eq_mul,Nat.mul_one,Finset.card_sdiff_of_subset incl,size] at ones
    change bad.card * 2 ≤ ∑ t ∈ bad, (L ∩ t).card at twos
    change 19-bad.card ≤ ∑ t ∈ H \ bad, (L ∩ t).card at ones
    have bounded := Finset.card_le_card incl
    rw [size] at bounded
    omega
  have blocked : (bad.biUnion id).card ≤ 6 := by
    have h := Finset.card_biUnion_le_card_mul bad id 3 (fun t ht ↦ (uniform t (Finset.mem_filter.mp ht).1).le)
    omega
  have notall : ¬degreeClass H 4 ⊆ bad.biUnion id := fun sub ↦ by
    have h := Finset.card_le_card sub
    omega
  obtain ⟨x,hx,outside⟩ := Finset.not_subset.mp notall
  have dx := mem_degreeClass.mp hx
  let arms := H.filter (fun t ↦ x ∈ t)
  have armcard : arms.card = 4 := dx
  let enum := (Finset.equivFinOfCardEq armcard).symm
  let order := enum.toEmbedding.trans (Function.Embedding.subtype (· ∈ arms))
  have armed (i : Fin 4) : order i ∈ arms := (enum i).property
  have shape (i : Fin 4) : ∃ a b : Fin 16, a ≠ x ∧ degree H a = 4 ∧ degree H b = 3 ∧ order i = {x,a,b} := by
    let t := order i
    obtain ⟨tH,xt⟩ := Finset.mem_filter.mp (armed i)
    have clean : t ∉ bad := fun h ↦ outside (Finset.mem_biUnion.mpr ⟨t,h,xt⟩)
    have one : (L ∩ t).card = 1 := by
      have pos := hit t tH
      by_contra! no
      exact clean (Finset.mem_filter.mpr ⟨tH,by omega⟩)
    obtain ⟨b,bl,bt⟩ := (show ∃ b, b ∈ L ∧ b ∈ t from by
      obtain ⟨b,hb⟩ := Finset.card_pos.mp (by omega : 0 < (L ∩ t).card)
      exact ⟨b,Finset.mem_inter.mp hb⟩)
    have db := mem_degreeClass.mp bl
    have bx : b ≠ x := fun eq ↦ by subst b; omega
    have rem : ((t.erase x).erase b).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨bx,bt⟩),Finset.card_erase_of_mem xt,uniform t tH]
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (by omega : 0 < ((t.erase x).erase b).card)
    obtain ⟨ab,ha⟩ := Finset.mem_erase.mp ha
    obtain ⟨ax,at'⟩ := Finset.mem_erase.mp ha
    have da : degree H a = 4 := (degrees a).resolve_left (fun low ↦ by
      have many := Finset.one_lt_card.mpr ⟨a,Finset.mem_inter.mpr ⟨mem_degreeClass.mpr low,at'⟩,
        b,Finset.mem_inter.mpr ⟨bl,bt⟩,ab⟩
      change 1 < (L ∩ t).card at many
      omega)
    have sub : ({x,a,b} : Finset (Fin 16)) ⊆ t := by
      simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
      exact ⟨xt,at',bt⟩
    have eq := Finset.eq_of_subset_of_card_le sub (by
      rw [uniform t tH]
      simp [ax.symm,bx.symm,ab])
    exact ⟨a,b,ax,da,db,eq.symm⟩
  choose a b ax da db arm using shape
  have disj := disjoint_star_arms linear x
  have separate (f : Fin 4 → Fin 16) (member : ∀ i, f i ∈ (order i).erase x) : Function.Injective f := by
    intro i j eq
    by_contra ne
    apply Finset.disjoint_left.mp (disj (armed i) (armed j) (fun h ↦ ne (order.injective h))) (member i)
    exact eq ▸ member j
  have aInj := separate a (fun i ↦ Finset.mem_erase.mpr ⟨ax i,by rw [arm i]; simp⟩)
  have bInj := separate b (fun i ↦ Finset.mem_erase.mpr ⟨fun eq ↦ by have h := db i; rw [eq,dx] at h; omega,
    by rw [arm i]; simp⟩)
  exact ⟨⟨x,⟨a,aInj⟩,⟨b,bInj⟩,dx,da,db,ax,fun i ↦ arm i ▸ (Finset.mem_filter.mp (armed i)).1⟩⟩

end Erdos810.TripleIncidence

#assert_no_sorry Erdos810.TripleIncidence.exists_sixteen_star
