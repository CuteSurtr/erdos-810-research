import PlanarLocalDeletion

namespace PlanarOmissionBound

open PolygonTransversals TenPointReduction ErdosSzekeres PlanarLocalDeletion

variable {α : Type*} [DecidableEq α]

def adjacent (P : Finset α → Prop) (W : Finset α) (x a : α) : Prop :=
  ∃ T, omission P W T ∧ x ∈ T ∧ a ∈ T

/-- Bound the size of a minimal two-deletion obstruction by counting its incidences with the core. -/
theorem eighteen_of_incidence {P : Finset α → Prop} {W C : Finset α}
    (coreSub : C ⊆ W) (six : C.card = 6)
    (meet : ∀ T, omission P W T → 2 ≤ (C ∩ T).card)
    (cover : ∀ v ∈ W, ∃ T, omission P W T ∧ v ∈ T)
    (neighbours : ∀ a ∈ C, ∃ N ⊆ W.erase a, N.card = 6 ∧
      ∀ T, omission P W T → a ∈ T → T.erase a ⊆ N)
    (pairs : ∀ A ⊆ W, A.card = 2 → ∃ D ⊆ W \ A, D.card ≤ 3 ∧
      ∀ T, omission P W T → A ⊆ T → T \ A ⊆ D) : W.card ≤ 18 := by
  classical
  let X := W \ C
  let r := adjacent P W
  have above (x) (hx : x ∈ X) : 2 ≤ (C.bipartiteAbove r x).card := by
    obtain ⟨T,om,inT⟩ := cover x (Finset.mem_sdiff.mp hx).1
    apply (meet T om).trans (Finset.card_le_card ?_)
    intro a ha
    obtain ⟨ac,aT⟩ := Finset.mem_inter.mp ha
    exact (Finset.mem_bipartiteAbove r).mpr ⟨ac,T,om,inT,aT⟩
  have below (a) (ha : a ∈ C) : (X.bipartiteBelow r a).card ≤ 4 := by
    obtain ⟨N,_,n6,neigh⟩ := neighbours a ha
    let B := X.bipartiteBelow r a
    have inc : B ⊆ N \ C := by
      intro x hx
      obtain ⟨inside,T,om,xT,aT⟩ := (Finset.mem_bipartiteBelow r).mp hx
      have outside := (Finset.mem_sdiff.mp inside).2
      have ne : x ≠ a := fun e => outside (e ▸ ha)
      exact Finset.mem_sdiff.mpr ⟨neigh T om aT (Finset.mem_erase.mpr ⟨ne,xT⟩),outside⟩
    by_cases two : 2 ≤ (N ∩ C).card
    · have h := Finset.card_le_card inc
      have h' := Finset.card_sdiff_add_card_inter N C
      change B.card ≤ 4
      omega
    · have unique := Finset.card_le_one.mp (show (N ∩ C).card ≤ 1 by omega)
      have other (T : Finset α) (om : omission P W T) (aT : a ∈ T) :
          ∃ b ∈ N ∩ C, b ≠ a ∧ b ∈ T := by
        obtain ⟨b,inBoth,out⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (show ({a} : Finset α).card < (C ∩ T).card by have h := meet T om; simpa using h)
        obtain ⟨bc,bt⟩ := Finset.mem_inter.mp inBoth
        have ne : b ≠ a := by simpa using out
        exact ⟨b,Finset.mem_inter.mpr ⟨neigh T om aT (Finset.mem_erase.mpr ⟨ne,bt⟩),bc⟩,ne,bt⟩
      rcases B.eq_empty_or_nonempty with empty | ⟨x,hx⟩
      · change B.card ≤ 4
        simp [empty]
      · obtain ⟨_,T,om,_,aT⟩ := (Finset.mem_bipartiteBelow r).mp hx
        obtain ⟨b,bBoth,ne,_⟩ := other T om aT
        have pairSub : ({a,b} : Finset α) ⊆ W := by
          simp [Finset.insert_subset_iff,coreSub ha,coreSub (Finset.mem_inter.mp bBoth).2]
        obtain ⟨D,_,d3,includes⟩ := pairs {a,b} pairSub (by simp [ne.symm])
        have bd : B ⊆ D := by
          intro y hy
          obtain ⟨inside,U,del,yU,aU⟩ := (Finset.mem_bipartiteBelow r).mp hy
          have yc := (Finset.mem_sdiff.mp inside).2
          obtain ⟨j,jBoth,_,jU⟩ := other U del aU
          have bU : b ∈ U := unique j jBoth b bBoth ▸ jU
          apply includes U del (by simp [Finset.insert_subset_iff,aU,bU])
          exact Finset.mem_sdiff.mpr ⟨yU,by
            simp only [Finset.mem_insert,Finset.mem_singleton]
            rintro (rfl | rfl)
            · exact yc ha
            · exact yc (Finset.mem_inter.mp bBoth).2⟩
        exact (Finset.card_le_card bd).trans (by omega)
  have bound := outside_bound r six above below
  change (W \ C).card ≤ 12 at bound
  rw [Finset.card_sdiff_of_subset coreSub,six] at bound
  omega

/-- Any minimal two-deletion obstruction of size at least seven in the real plane has at most 18 points. -/
theorem plane_eighteen {W : Finset Point} (gp : GeneralPosition W) (large : 7 ≤ W.card)
    (none : ¬ HasConvexNGon (W.card-2) W)
    (minimal : ∀ v ∈ W, HasConvexNGon (W.card-3) (W.erase v)) : W.card ≤ 18 := by
  classical
  have noOne : ¬ HasConvexNGon (W.card-1) W := by
    rintro ⟨Q,qW,qSize,cvx⟩
    obtain ⟨A,aq,size⟩ := Finset.exists_subset_card_eq (show W.card-2 ≤ Q.card by omega)
    exact none ⟨A,aq.trans qW,size,cvx.mono aq⟩
  obtain ⟨C,sub,six,core⟩ := six_point_core gp (by omega) noOne
  exact eighteen_of_incidence (P := ConvexPosition) sub six
    (fun T om => two_core_vertices (fun h hc => hc.mono h) sub six core om)
    (omission_at_every_vertex (by omega) minimal) (fun a ha => six_neighbours gp large none (sub ha))
    (fun A inside two => TenPointPlane.plane_pair_bound gp large none inside two)

end PlanarOmissionBound

assert_no_sorry PlanarOmissionBound.eighteen_of_incidence
assert_no_sorry PlanarOmissionBound.plane_eighteen
#print axioms PlanarOmissionBound.eighteen_of_incidence
#print axioms PlanarOmissionBound.plane_eighteen
