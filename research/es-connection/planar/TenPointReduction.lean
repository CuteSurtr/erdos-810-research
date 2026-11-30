import PolygonTransversals
import Mathlib.Util.AssertNoSorry

namespace TenPointReduction

open PolygonTransversals

variable {α : Type*} [DecidableEq α]

def omission (P : Finset α → Prop) (W T : Finset α) : Prop :=
  T ⊆ W ∧ T.card = 3 ∧ P (W \ T)

/-- Minimality provides an omission containing each point. -/
theorem omission_at_every_vertex {P : Finset α → Prop} {W : Finset α}
    (hw : 3 ≤ W.card) (minimal : ∀ v ∈ W, Has P (W.card-3) (W.erase v)) :
    ∀ v ∈ W, ∃ T, omission P W T ∧ v ∈ T := by
  intro v hv
  obtain ⟨Q,hQ,card,convex⟩ := minimal v hv
  have sub := hQ.trans (Finset.erase_subset v W)
  refine ⟨W \ Q,⟨Finset.sdiff_subset,?_,?_⟩,?_⟩
  · rw [Finset.card_sdiff_of_subset sub,card]
    omega
  · rwa [Finset.sdiff_sdiff_eq_self sub]
  · exact Finset.mem_sdiff.mpr ⟨hv,fun h => (Finset.mem_erase.mp (hQ h)).1 rfl⟩

/-- Every omission meets a pentagon-free six-point core in at least two vertices. -/
theorem two_core_vertices {P : Finset α → Prop}
    (hered : ∀ {A B : Finset α}, A ⊆ B → P B → P A) {C W T : Finset α}
    (sub : C ⊆ W) (card : C.card = 6) (core : ¬ Has P 5 C) (om : omission P W T) :
    2 ≤ (C ∩ T).card := by
  by_contra! small
  have partition := Finset.card_sdiff_add_card_inter C T
  obtain ⟨Q,hQ,eq⟩ := Finset.exists_subset_card_eq (show 5 ≤ (C \ T).card by omega)
  have inc : C \ T ⊆ W \ T := Finset.sdiff_subset_sdiff sub Finset.Subset.rfl
  exact core ⟨Q,hQ.trans Finset.sdiff_subset,eq,hered (hQ.trans inc) om.2.2⟩

/-- All omission neighbours of a given vertex belong to the same six-point set. -/
theorem six_omission_neighbours {P : Finset α → Prop} (step : LocalDeletion P)
    (hered : ∀ {A B : Finset α}, A ⊆ B → P B → P A) {W : Finset α}
    (large : 7 ≤ W.card) (none : ¬ Has P (W.card-2) W) {v : α} (hv : v ∈ W) :
    ∃ C ⊆ W.erase v, C.card = 6 ∧ ∀ T, omission P W T → v ∈ T → T.erase v ⊆ C := by
  have hs := Finset.card_erase_of_mem hv
  have hn : ¬ Has P (5+(W.card-7)) (W.erase v) := by
    rw [show 5+(W.card-7) = W.card-2 by omega]
    exact fun h => none (has_mono (Finset.erase_subset v W) h)
  obtain ⟨C,hC,h6,core⟩ := six_core step (W.card-7) (S := W.erase v) (by omega) hn
  refine ⟨C,hC,h6,?_⟩
  intro T hT hvT
  have nv : v ∉ C := fun h => (Finset.mem_erase.mp (hC h)).1 rfl
  have inside : C ∩ T ⊆ T.erase v := by
    intro x hx
    obtain ⟨a,b⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_erase.mpr ⟨fun eq => nv (eq ▸ a),b⟩
  have lower := two_core_vertices hered (hC.trans (Finset.erase_subset v W)) h6 core hT
  have total : (T.erase v).card = 2 := by rw [Finset.card_erase_of_mem hvT,hT.2.1]
  have eq := Finset.eq_of_subset_of_card_le inside (show (T.erase v).card ≤ (C ∩ T).card by omega)
  rw [← eq]
  exact Finset.inter_subset_left

def hasBadFour (P : Finset α → Prop) (W : Finset α) : Prop :=
  ∀ S ⊆ W, 4 ≤ S.card → ¬ P S → ∃ Q ⊆ S, Q.card = 4 ∧ ¬ P Q

def fiveCompanion (P : Finset α → Prop) (W : Finset α) : Prop :=
  ∀ F ⊆ W, F.card = 5 → ∀ Q ⊆ F, Q.card = 4 → ¬ P Q →
    ∃ R ⊆ F, R.card = 4 ∧ R ≠ Q ∧ ¬ P R

private theorem hit {P : Finset α → Prop} (hered : ∀ {A B : Finset α}, A ⊆ B → P B → P A)
    {W T Q : Finset α} (convex : P (W \ T)) (sub : Q ⊆ W) (bad : ¬ P Q) :
    ∃ z ∈ Q, z ∈ T := by
  by_contra! disjoint
  apply bad (hered (B := W \ T) ?_ convex)
  exact fun z hz => Finset.mem_sdiff.mpr ⟨sub hz,disjoint z hz⟩

/-- With at least five other points available, at most three of them can complete
a fixed non-repairing deletion set by a single additional deletion. -/
theorem few_completions {P : Finset α → Prop}
    (hered : ∀ {A B : Finset α}, A ⊆ B → P B → P A) {W A : Finset α}
    (four : hasBadFour P W) (five : fiveCompanion P W)
    (large : 5 ≤ (W \ A).card) (bad : ¬ P (W \ A)) :
    ∃ D ⊆ W \ A, D.card ≤ 3 ∧ ∀ T, A ⊆ T → T.card = A.card+1 → P (W \ T) → T \ A ⊆ D := by
  obtain ⟨Q,hQ,q4,bq⟩ := four (W \ A) Finset.sdiff_subset (by omega) bad
  obtain ⟨x,hx,out⟩ := Finset.exists_mem_notMem_of_card_lt_card (show Q.card < (W \ A).card by omega)
  have hF : insert x Q ⊆ W \ A := Finset.insert_subset hx hQ
  have f5 : (insert x Q).card = 5 := by rw [Finset.card_insert_of_notMem out,q4]
  obtain ⟨R,hR,r4,different,br⟩ := five (insert x Q) (hF.trans Finset.sdiff_subset)
    f5 Q (Finset.subset_insert _ _) q4 bq
  have rsub := hR.trans hF
  have small : (Q ∩ R).card ≤ 3 := by
    by_contra! more
    have full : Q ∩ R = Q := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have qr : Q ⊆ R := by rw [← full]; exact Finset.inter_subset_right
    exact different (Finset.eq_of_subset_of_card_le qr (by omega)).symm
  refine ⟨Q ∩ R,Finset.inter_subset_left.trans hQ,small,?_⟩
  intro T aT hT convex
  have one : (T \ A).card = 1 := by rw [Finset.card_sdiff_of_subset aT,hT]; omega
  have inBad : ∀ B ⊆ W \ A, ¬ P B → T \ A ⊆ B := by
    intro B inc nonconvex
    obtain ⟨z,hz,zt⟩ := hit hered convex (inc.trans Finset.sdiff_subset) nonconvex
    have zd : z ∈ T \ A := Finset.mem_sdiff.mpr ⟨zt,(Finset.mem_sdiff.mp (inc hz)).2⟩
    intro y hy
    have eq := Finset.card_le_one.mp (show (T \ A).card ≤ 1 by omega) y hy z zd
    exact eq ▸ hz
  exact Finset.subset_inter (inBad Q hQ bq) (inBad R rsub br)

/-- At most three distinct points can complete a fixed pair to an omission. -/
theorem three_partners_per_pair {P : Finset α → Prop}
    (hered : ∀ {A B : Finset α}, A ⊆ B → P B → P A) {W : Finset α}
    (four : hasBadFour P W) (five : fiveCompanion P W)
    (large : 7 ≤ W.card) (none : ¬ Has P (W.card-2) W)
    {A : Finset α} (inW : A ⊆ W) (two : A.card = 2) :
    ∃ D ⊆ W \ A, D.card ≤ 3 ∧ ∀ T, omission P W T → A ⊆ T → T \ A ⊆ D := by
  have n : (W \ A).card = W.card-2 := by rw [Finset.card_sdiff_of_subset inW,two]
  have bad : ¬ P (W \ A) := fun p => none ⟨W \ A,Finset.sdiff_subset,n,p⟩
  obtain ⟨D,sub,card,all⟩ := few_completions hered four five (by omega : 5 ≤ (W \ A).card) bad
  exact ⟨D,sub,card,fun T h aT => all T aT (by rw [h.2.1,two]) h.2.2⟩

/-- Every successful two-point deletion through v has its other point in a set of size at most three. -/
theorem three_partners_per_vertex {P : Finset α → Prop}
    (hered : ∀ {A B : Finset α}, A ⊆ B → P B → P A) {W : Finset α}
    (four : hasBadFour P W) (five : fiveCompanion P W)
    (large : 6 ≤ W.card) (none : ¬ Has P (W.card-1) W) {v : α} (hv : v ∈ W) :
    ∃ D ⊆ W.erase v, D.card ≤ 3 ∧ ∀ w ≠ v, P ((W.erase v).erase w) → w ∈ D := by
  have n : (W \ {v}).card = W.card-1 := by rw [Finset.sdiff_singleton_eq_erase,Finset.card_erase_of_mem hv]
  have bad : ¬ P (W \ {v}) := fun yes => none ⟨_,Finset.sdiff_subset,n,yes⟩
  obtain ⟨D,sub,card,all⟩ := few_completions hered four five (by omega : 5 ≤ (W \ {v}).card) bad
  refine ⟨D,by simpa only [Finset.sdiff_singleton_eq_erase] using sub,card,?_⟩
  intro w ne yes
  have eq : W \ {v,w} = (W.erase v).erase w := by ext z; simp; tauto
  exact all {v,w} (by simp) (by simp [ne.symm]) (eq ▸ yes) (by simp [ne])

/-- A bad quadruple meets every repairing pair. If each vertex belongs to one,
its four vertices together can reach at most twelve points outside it. -/
theorem covered_by_pairs_card_le {P : Finset α → Prop}
    (hered : ∀ {A B : Finset α}, A ⊆ B → P B → P A) {W : Finset α}
    (four : hasBadFour P W) (five : fiveCompanion P W)
    (large : 6 ≤ W.card) (none : ¬ Has P (W.card-1) W)
    (cover : ∀ v ∈ W, ∃ w ∈ W, w ≠ v ∧ P ((W.erase v).erase w)) : W.card ≤ 16 := by
  classical
  have bad : ¬ P W := by
    intro yes
    obtain ⟨S,sw,sz⟩ := Finset.exists_subset_card_eq (Nat.sub_le W.card 1)
    exact none ⟨S,sw,sz,hered sw yes⟩
  obtain ⟨Q,qw,q4,bq⟩ := four W Finset.Subset.rfl (by omega) bad
  let r := fun x a : α => x ≠ a ∧ P ((W.erase x).erase a)
  have hout (x : α) (hx : x ∈ W \ Q) : 1 ≤ (Q.bipartiteAbove r x).card := by
    obtain ⟨a,_,ne,ok⟩ := cover x (Finset.mem_sdiff.mp hx).1
    have aq : a ∈ Q := by
      by_contra outside
      apply bq (hered ?_ ok)
      intro y hy
      exact Finset.mem_erase.mpr ⟨fun e => outside (e ▸ hy),Finset.mem_erase.mpr
        ⟨fun e => (Finset.mem_sdiff.mp hx).2 (e ▸ hy),qw hy⟩⟩
    exact Finset.card_pos.mpr ⟨a,(Finset.mem_bipartiteAbove r).mpr ⟨aq,ne.symm,ok⟩⟩
  have hin (a : α) (ha : a ∈ Q) : ((W \ Q).bipartiteBelow r a).card ≤ 3 := by
    obtain ⟨D,_,bound,all⟩ := three_partners_per_vertex hered four five large none (qw ha)
    apply (Finset.card_le_card (t := D) ?_).trans bound
    intro x hx
    obtain ⟨_,ne,yes⟩ := (Finset.mem_bipartiteBelow r).mp hx
    exact all x ne (by rw [Finset.erase_right_comm]; exact yes)
  have count : (W \ Q).card • (1 : ℕ) ≤ Q.card • (3 : ℕ) := Finset.card_nsmul_le_card_nsmul r hout hin
  have bound : (W \ Q).card ≤ 12 := by simpa [nsmul_eq_mul,q4] using count
  rw [Finset.card_sdiff_of_subset qw,q4] at bound
  omega

end TenPointReduction

assert_no_sorry TenPointReduction.omission_at_every_vertex
assert_no_sorry TenPointReduction.two_core_vertices
assert_no_sorry TenPointReduction.six_omission_neighbours
assert_no_sorry TenPointReduction.three_partners_per_pair
#print axioms TenPointReduction.omission_at_every_vertex
#print axioms TenPointReduction.two_core_vertices
#print axioms TenPointReduction.six_omission_neighbours
#print axioms TenPointReduction.three_partners_per_pair


assert_no_sorry TenPointReduction.few_completions
assert_no_sorry TenPointReduction.three_partners_per_vertex
assert_no_sorry TenPointReduction.covered_by_pairs_card_le
#print axioms TenPointReduction.few_completions
#print axioms TenPointReduction.three_partners_per_vertex
#print axioms TenPointReduction.covered_by_pairs_card_le
