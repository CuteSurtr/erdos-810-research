import DegreeDefect
import DiamondPacking

/-! # Point-degree tests for nonlinear configurations and for linear stars -/

set_option autoImplicit false

namespace Erdos810

open TripleIncidence

variable {n : ℕ} {H : Finset (Finset (Fin n))}

/-- The five points of an isolated three-triple block have nine incidences in the full family. -/
theorem IsolatedBlock.support_degree_sum (B : IsolatedBlock H) (uniform : ∀ t ∈ H, t.card = 3) :
    (∑ x ∈ B.support, degree H x) = 9 := by
  classical
  rw [sum_degrees]
  have restrict : (∑ t ∈ B.triples, (B.support ∩ t).card) =
      ∑ t ∈ H, (B.support ∩ t).card := by
    apply Finset.sum_subset B.subset
    intro t ht out
    exact Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp
      (B.isolated t (Finset.mem_sdiff.mpr ⟨ht,out⟩)).symm)
  rw [← restrict, Finset.sum_const_nat (m := 3) (fun t ht ↦ ?_), B.three]
  have sub : t ⊆ B.support := by
    rw [← B.union_eq]
    exact fun x hx ↦ Finset.mem_biUnion.mpr ⟨t,ht,hx⟩
  rw [Finset.inter_eq_right.mpr sub, uniform t (B.subset ht)]

/-- Excess incidence on each possible diamond containing the specified triple
and on all isolated-block supports forces this member to be linear. -/
theorem linear_member_of_degree_supports (hn : 7 ≤ n) (hf : SevenFourFree H)
    (uniform : ∀ t ∈ H, t.card = 3) (four : 4 ≤ H.card)
    {t : Finset (Fin n)} (ht : t ∈ H)
    (block : ∀ U : Finset (Fin n), U.card = 5 → 9 < ∑ x ∈ U, degree H x)
    (diamond : ∀ U : Finset (Fin n), t ⊆ U → U.card = 4 → 6 + (n-4)/2 < ∑ x ∈ U, degree H x) :
    IsLinearMember H t := by
  intro s hs ne
  by_contra! overlap
  by_cases free : ThreeOnFiveFree H
  · obtain ⟨D,tD,_⟩ := ordinary_of_overlap uniform free ht hs ne.symm overlap
    have high := diamond D.support tD D.card_support
    have low := D.support_incidence_bound hn hf uniform
    rw [sum_degrees] at high
    simp_rw [Finset.inter_comm D.support] at high
    exact (not_lt_of_ge low) high
  · obtain ⟨B⟩ := exists_isolated_block hn hf uniform (threeOnFourFree_of_four_members hn hf uniform four) free
    have high := block B.support B.five
    rw [B.support_degree_sum uniform] at high
    omega

/-- If every possible four- or five-point support has more incidences than the
corresponding nonlinear configuration can carry, the whole family is linear. -/
theorem linear_of_degree_supports (hn : 7 ≤ n) (hf : SevenFourFree H)
    (uniform : ∀ t ∈ H, t.card = 3) (four : 4 ≤ H.card)
    (block : ∀ U : Finset (Fin n), U.card = 5 → 9 < ∑ x ∈ U, degree H x)
    (diamond : ∀ U : Finset (Fin n), U.card = 4 → 6 + (n-4)/2 < ∑ x ∈ U, degree H x) :
    ∀ t ∈ H, IsLinearMember H t :=
  fun _ ht ↦ linear_member_of_degree_supports hn hf uniform four ht block (fun U _ ↦ diamond U)

/-- A lower bound on every degree can eliminate both kinds of nonlinear support. -/
theorem linear_of_minimum_degree (hn : 7 ≤ n) (hf : SevenFourFree H)
    (uniform : ∀ t ∈ H, t.card = 3) (four : 4 ≤ H.card) {d : ℕ}
    (minimum : ∀ x, d ≤ degree H x) (block : 9 < 5*d) (diamond : 6+(n-4)/2 < 4*d) :
    ∀ t ∈ H, IsLinearMember H t := by
  apply linear_of_degree_supports hn hf uniform four
  · intro U hU
    exact block.trans_le (by simpa [hU] using
      (Finset.sum_le_sum (s := U) (fun x _ ↦ minimum x)))
  · intro U hU
    exact diamond.trans_le (by simpa [hU] using
      (Finset.sum_le_sum (s := U) (fun x _ ↦ minimum x)))

namespace TripleIncidence

/-- After the center is deleted, distinct arms of a linear star have disjoint point sets. -/
theorem disjoint_star_arms_of_members (x : Fin n) (linear : ∀ t ∈ H, x ∈ t → IsLinearMember H t) :
    ((H.filter (fun t ↦ x ∈ t) : Finset _) : Set _).PairwiseDisjoint
      (fun t : Finset (Fin n) ↦ t.erase x) := by
  intro a ha b hb ne
  obtain ⟨aH,xa⟩ := Finset.mem_filter.mp ha
  obtain ⟨bH,xb⟩ := Finset.mem_filter.mp hb
  apply Finset.disjoint_left.mpr
  intro y ya yb
  have small := linear a aH xa b bH ne.symm
  have big := Finset.one_lt_card.mpr ⟨y,Finset.mem_inter.mpr
    ⟨(Finset.mem_erase.mp ya).2,(Finset.mem_erase.mp yb).2⟩,x,Finset.mem_inter.mpr ⟨xa,xb⟩,
    (Finset.mem_erase.mp ya).1⟩
  omega

theorem disjoint_star_arms (linear : ∀ t ∈ H, IsLinearMember H t) (x : Fin n) :
    ((H.filter (fun t ↦ x ∈ t) : Finset _) : Set _).PairwiseDisjoint
      (fun t : Finset (Fin n) ↦ t.erase x) :=
  disjoint_star_arms_of_members x (fun t ht _ ↦ linear t ht)

/-- If every arm avoiding A has its other two points in B, the disjoint
arms through one point give the stated packing bound. -/
theorem star_degree_packing_of_disjoint (uniform : ∀ t ∈ H, t.card = 3) (x : Fin n)
    (disj : ((H.filter (fun t ↦ x ∈ t) : Finset _) : Set _).PairwiseDisjoint (fun t : Finset (Fin n) ↦ t.erase x))
    (A B : Finset (Fin n))
    (cover : ∀ t ∈ H, x ∈ t → Disjoint (t.erase x) A → t.erase x ⊆ B) :
    2*degree H x ≤ 2*A.card + B.card := by
  classical
  let star := H.filter (fun t ↦ x ∈ t)
  let bad := star.filter (fun t ↦ ¬Disjoint (t.erase x) A)
  let good := star \ bad
  have badsub : bad ⊆ star := Finset.filter_subset _ _
  have small : bad.card ≤ A.card := calc
    _ = ∑ _t ∈ bad, 1 := by simp
    _ ≤ ∑ t ∈ bad, ((t.erase x) ∩ A).card := by
      apply Finset.sum_le_sum
      intro t ht
      exact Finset.card_pos.mpr
        (Finset.not_disjoint_iff_nonempty_inter.mp (Finset.mem_filter.mp ht).2)
    _ = (bad.biUnion (fun t ↦ t.erase x ∩ A)).card := by
      symm
      exact Finset.card_biUnion (fun a ha b hb ne ↦
        (disj (badsub ha) (badsub hb) ne).mono Finset.inter_subset_left Finset.inter_subset_left)
    _ ≤ A.card := Finset.card_le_card (Finset.biUnion_subset_iff_forall_subset.mpr
      (fun _ _ ↦ Finset.inter_subset_right))
  have goodsub : good ⊆ star := Finset.sdiff_subset
  have packed : good.biUnion (fun t ↦ t.erase x) ⊆ B := by
    apply Finset.biUnion_subset_iff_forall_subset.mpr
    intro t ht
    obtain ⟨mem,out⟩ := Finset.mem_sdiff.mp ht
    obtain ⟨tH,xt⟩ := Finset.mem_filter.mp mem
    apply cover t tH xt
    by_contra badarm
    exact out (Finset.mem_filter.mpr ⟨mem,badarm⟩)
  have bound := Finset.card_le_card packed
  rw [Finset.card_biUnion (fun a ha b hb ne ↦ disj (goodsub ha) (goodsub hb) ne),
    Finset.sum_const_nat (m := 2) (fun t ht ↦ by
      rcases Finset.mem_filter.mp (goodsub ht) with ⟨tH,xt⟩
      rw [Finset.card_erase_of_mem xt, uniform t tH])] at bound
  have split : good.card + bad.card = degree H x := Finset.card_sdiff_add_card_eq_card badsub
  omega

theorem star_degree_packing (uniform : ∀ t ∈ H, t.card = 3)
    (linear : ∀ t ∈ H, IsLinearMember H t) (x : Fin n) (A B : Finset (Fin n))
    (cover : ∀ t ∈ H, x ∈ t → Disjoint (t.erase x) A → t.erase x ⊆ B) :
    2*degree H x ≤ 2*A.card + B.card :=
  star_degree_packing_of_disjoint uniform x (disjoint_star_arms linear x) A B cover

end TripleIncidence
end Erdos810

#assert_no_sorry Erdos810.linear_of_degree_supports Erdos810.linear_of_minimum_degree
  Erdos810.TripleIncidence.star_degree_packing
