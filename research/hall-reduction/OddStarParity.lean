import SaturatedTripleStar

/-! # The parity obstruction at an odd saturated star -/

set_option autoImplicit false

namespace Erdos810.TripleIncidence

variable {n : ℕ} {H : Finset (Finset (Fin n))}

/-- If all arms of a star on three times its degree attain the full edge
degree sum, an outside point pairs the arms. In particular the degree is even. -/
theorem even_degree_of_saturated_star (hn : 7 ≤ n) (hf : SevenFourFree H)
    (uniform : ∀ t ∈ H, t.card = 3) (linear : ∀ t ∈ H, IsLinearMember H t)
    (x : Fin n) (order : n = 3*degree H x)
    (sums : ∀ e ∈ H, x ∈ e → (∑ y ∈ e, degree H y) = 2*degree H x+1) :
    Even (degree H x) := by
  classical
  let arms := H.filter (fun t ↦ x ∈ t)
  have unionBound : (arms.biUnion id).card ≤ 1 + 2*degree H x := by
    have incl : arms.biUnion id ⊆ insert x (arms.biUnion (fun t ↦ t.erase x)) := by
      intro y hy
      obtain ⟨e,he,ye⟩ := Finset.mem_biUnion.mp hy
      by_cases eq : y = x
      · exact Finset.mem_insert.mpr (Or.inl eq)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨e,he,Finset.mem_erase.mpr ⟨eq,ye⟩⟩))
    have bound := (Finset.card_le_card incl).trans (Finset.card_insert_le ..)
    have distinct := disjoint_star_arms linear x
    rw [Finset.card_biUnion distinct, Finset.sum_const_nat (m := 2) (fun t ht ↦ by
      rcases Finset.mem_filter.mp ht with ⟨tH,xt⟩
      rw [Finset.card_erase_of_mem xt,uniform t tH])] at bound
    change _ ≤ degree H x * 2 + 1 at bound
    omega
  obtain ⟨z,outside⟩ : ∃ z : Fin n, ∀ a ∈ H, x ∈ a → z ∉ a := by
    by_contra! uncovered
    have incl : Finset.univ ⊆ arms.biUnion id := by
      intro z _
      obtain ⟨a,aH,xa,za⟩ := uncovered z
      exact Finset.mem_biUnion.mpr ⟨a,Finset.mem_filter.mpr ⟨aH,xa⟩,za⟩
    have bound := (Finset.card_le_card incl).trans unionBound
    rw [Finset.card_univ,Fintype.card_fin] at bound
    omega
  let R := fun e t : Finset (Fin n) ↦ (e ∩ t).Nonempty
  let F := H.filter (fun t ↦ z ∈ t ∧ ∃ e ∈ arms, R e t)
  have localRule (e : Finset (Fin n)) (he : e ∈ arms) :=
    saturated_star_neighborhood hn hf uniform linear x order (Finset.mem_filter.mp he).1
      (Finset.mem_filter.mp he).2 (sums e (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he).2)
  have armDegree (e : Finset (Fin n)) (he : e ∈ arms) : (F.bipartiteAbove R e).card = 1 := by
    obtain ⟨t,⟨tH,zt,et⟩,unique⟩ := (localRule e he).2 z outside
    have eq : F.bipartiteAbove R e = {t} := by
      ext u
      simp only [Finset.mem_bipartiteAbove, Finset.mem_singleton]
      constructor
      · rintro ⟨uF,eu⟩
        obtain ⟨uH,zu,_⟩ := Finset.mem_filter.mp uF
        exact unique u ⟨uH,zu,eu⟩
      · rintro rfl
        exact ⟨Finset.mem_filter.mpr ⟨tH,zt,e,he,et⟩,et⟩
    rw [eq,Finset.card_singleton]
  have pairDegree (t : Finset (Fin n)) (ht : t ∈ F) : (arms.bipartiteBelow R t).card = 2 := by
    obtain ⟨tH,zt,e,eA,et⟩ := Finset.mem_filter.mp ht
    obtain ⟨eH,xe⟩ := Finset.mem_filter.mp eA
    have xt : x ∉ t := fun mem ↦ outside t tH mem zt
    have te : t ≠ e := fun eq ↦ outside e eH xe (eq ▸ zt)
    obtain ⟨a,aH,xa,ae,ta⟩ := (localRule e eA).1 t (mem_touchingTriples.mpr ⟨te,tH,et⟩) xt
    have eBelow : e ∈ arms.bipartiteBelow R t := (Finset.mem_bipartiteBelow _).mpr ⟨eA,et⟩
    have aBelow : a ∈ arms.bipartiteBelow R t := (Finset.mem_bipartiteBelow _).mpr
      ⟨Finset.mem_filter.mpr ⟨aH,xa⟩,by simpa only [R,Finset.inter_comm] using ta⟩
    have lower := Finset.one_lt_card.mpr ⟨a,aBelow,e,eBelow,ae⟩
    let I := arms.bipartiteBelow R t
    let f := fun u : Finset (Fin n) ↦ u ∩ t
    have nonempty (u) (hu : u ∈ I) : 1 ≤ (f u).card :=
      Finset.card_pos.mpr ((Finset.mem_bipartiteBelow _).mp hu).2
    have inB (u) (hu : u ∈ I) : f u ⊆ t.erase z := by
      obtain ⟨uA,_⟩ := (Finset.mem_bipartiteBelow _).mp hu
      obtain ⟨uH,xu⟩ := Finset.mem_filter.mp uA
      intro y hy
      obtain ⟨yu,yt⟩ := Finset.mem_inter.mp hy
      exact Finset.mem_erase.mpr ⟨fun ez ↦ outside u uH xu (ez ▸ yu),yt⟩
    have er (u : Finset (Fin n)) : f u ⊆ u.erase x := fun _ h ↦ Finset.mem_erase.mpr
      ⟨fun eq ↦ xt (eq ▸ (Finset.mem_inter.mp h).2),(Finset.mem_inter.mp h).1⟩
    have disj : (I : Set _).PairwiseDisjoint f := by
      intro i hi j hj ne
      exact (disjoint_star_arms linear x ((Finset.mem_bipartiteBelow _).mp hi).1
        ((Finset.mem_bipartiteBelow _).mp hj).1 ne).mono (er i) (er j)
    have upper : I.card ≤ (t.erase z).card := calc
      _ = ∑ _i ∈ I, 1 := by simp
      _ ≤ ∑ i ∈ I, (f i).card := Finset.sum_le_sum nonempty
      _ = (I.biUnion f).card := (Finset.card_biUnion disj).symm
      _ ≤ _ := Finset.card_le_card (Finset.biUnion_subset_iff_forall_subset.mpr inB)
    rw [Finset.card_erase_of_mem zt,uniform t tH] at upper
    change I.card = 2
    change 1 < I.card at lower
    omega
  have eq := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := arms) (t := F) R
  rw [Finset.sum_const_nat armDegree,Finset.sum_const_nat pairDegree,Nat.mul_one] at eq
  refine ⟨F.card,?_⟩
  change arms.card = F.card + F.card
  omega

/-- On 3d points, if d is odd and at least five, minimum degree at least
(d+1)/2 precludes a point of degree d. -/
theorem no_odd_degree_at_threshold {d m : ℕ} (order : n = 3*d) (large : 5 ≤ d)
    (odd : 2*m = d+1) (hf : SevenFourFree H) (uniform : ∀ t ∈ H, t.card = 3)
    (minimum : ∀ y, m ≤ degree H y) (x : Fin n) : degree H x ≠ d := by
  intro dx
  have four : 4 ≤ H.card := by
    have bound := Finset.card_le_card (Finset.filter_subset (fun t ↦ x ∈ t) H)
    change degree H x ≤ H.card at bound
    omega
  have linear := linear_of_minimum_degree (by omega : 7 ≤ n) hf uniform four minimum (by omega) (by omega)
  have sums (e) (he : e ∈ H) (xe : x ∈ e) : (∑ y ∈ e, degree H y) = 2*degree H x+1 := by
    have upper := degree_sum_on_triple (by omega : 12 ≤ n) uniform hf he
    have low := Finset.sum_le_sum (s := e.erase x) (fun y _ ↦ minimum y)
    rw [Finset.sum_const,Finset.card_erase_of_mem xe,uniform e he,smul_eq_mul] at low
    have split := Finset.sum_erase_add e (degree H) xe
    omega
  obtain ⟨k,hk⟩ := even_degree_of_saturated_star (by omega) hf uniform linear x (by omega) sums
  omega

/-- In the 21-point branch with minimum degree four, every point has degree at most six.
The statement covers all family sizes. -/
theorem degree_le_six_21_of_min_four {H : Finset (Finset (Fin 21))}
    (hf : SevenFourFree H) (uniform : ∀ t ∈ H, t.card = 3)
    (minimum : ∀ y, 4 ≤ degree H y) (x : Fin 21) : degree H x ≤ 6 := by
  have ne := no_odd_degree_at_threshold (d := 7) (m := 4) (by decide) (by decide)
    (by decide) hf uniform minimum x
  obtain ⟨e,he⟩ := Finset.card_pos.mp (show 0 < (H.filter fun t ↦ x ∈ t).card by
    change 0 < degree H x
    have := minimum x
    omega)
  obtain ⟨eH,xe⟩ := Finset.mem_filter.mp he
  have cap := degree_sum_on_triple (by decide : 12 ≤ 21) uniform hf eH
  have low := Finset.sum_le_sum (s := e.erase x) (fun y _ ↦ minimum y)
  rw [Finset.sum_const,Finset.card_erase_of_mem xe,uniform e eH,smul_eq_mul] at low
  have split := Finset.sum_erase_add e (degree H) xe
  omega

end Erdos810.TripleIncidence

#assert_no_sorry Erdos810.TripleIncidence.even_degree_of_saturated_star
  Erdos810.TripleIncidence.no_odd_degree_at_threshold Erdos810.TripleIncidence.degree_le_six_21_of_min_four
