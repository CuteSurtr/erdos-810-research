import ErdosSzekeres.OrientationConvexity
import ErdosSzekeres.OrientationPackets
import ErdosSzekeres.LowerBound.Defs
import Mathlib.Util.AssertNoSorry

namespace ConvexBoundaryChains

open ErdosSzekeres ErdosSzekeres.LowerBound

noncomputable def turn (p q r : Point) : Bool := decide (0 < orient p q r)

private theorem middle_signs : ∀ a b c d v : Bool,
    PacketValid a b c d → QuadConvexSigns a b c d → b=v → c=v → a=v ∧ d=v := by decide

private theorem first_signs : ∀ a b c d v : Bool,
    QuadConvexSigns a b c d → a=v → b=v → c=v → d=v := by decide

private theorem ne_of_xlt {p q : Point} (h : p 0 < q 0) : p ≠ q :=
  fun eq => h.ne (congrArg (· 0) eq)

theorem orient_ordered {W : Finset Point} (gp : GeneralPosition W) {a b c : Point}
    (ha : a ∈ W) (hb : b ∈ W) (hc : c ∈ W) (ab : a 0 < b 0) (bc : b 0 < c 0) :
    orient a b c ≠ 0 :=
  (generalPosition_iff_orient_ne_zero W).1 gp a ha b hb c hc (ne_of_xlt ab)
    (ne_of_xlt (ab.trans bc)) (ne_of_xlt bc)

private theorem convex_signs {W : Finset Point} (gp : GeneralPosition W) (cvx : ConvexPosition W)
    {a b c d : Point} (ha : a ∈ W) (hb : b ∈ W) (hc : c ∈ W) (hd : d ∈ W)
    (ab : a 0 < b 0) (bc : b 0 < c 0) (cd : c 0 < d 0) :
    QuadConvexSigns (turn a b c) (turn a b d) (turn a c d) (turn b c d) := by
  classical
  apply (convexPosition_four_iff_signs a b c d (orient_ordered gp ha hb hc ab bc)
    (orient_ordered gp ha hb hd ab (bc.trans cd)) (orient_ordered gp ha hc hd (ab.trans bc) cd)
    (orient_ordered gp hb hc hd bc cd)).1
  exact cvx.mono (by simp [Finset.insert_subset_iff,ha,hb,hc,hd])

/-- The two endpoints belong to both chains. An interior point is classified
by the turn made with the two endpoints. -/
noncomputable def side (H : Finset Point) (h e : Point) (v : Bool) :=
  H.filter fun p => p=h ∨ p=e ∨ turn h p e=v

theorem on_side {H h e v p} : p ∈ side H h e v ↔ p ∈ H ∧ (p=h ∨ p=e ∨ turn h p e=v) :=
  Finset.mem_filter

theorem side_subset (H h e v) : side H h e v ⊆ H := Finset.filter_subset _ _

theorem chain_turns {H : Finset Point} (gp : GeneralPosition H) (dx : DistinctX H)
    (cvx : ConvexPosition H) {h e : Point} (hh : h ∈ H) (he : e ∈ H)
    (left : ∀ p ∈ H, h 0 ≤ p 0) (right : ∀ p ∈ H, p 0 ≤ e 0) (v : Bool) :
    ∀ p ∈ side H h e v, ∀ q ∈ side H h e v, ∀ r ∈ side H h e v,
      p 0 < q 0 → q 0 < r 0 → turn p q r = v := by
  intro p ps q qs r rs pq qr
  have lh {u : Point} (hu : u ∈ H) (neq : u ≠ h) : h 0 < u 0 :=
    lt_of_le_of_ne (left u hu) (fun z => neq (dx hu hh z.symm))
  have rh {u : Point} (hu : u ∈ H) (neq : u ≠ e) : u 0 < e 0 :=
    lt_of_le_of_ne (right u hu) (fun z => neq (dx hu he z))
  have mid {u : Point} (hs : u ∈ side H h e v) (lo : h 0 < u 0) (hi : u 0 < e 0) :
      turn h u e = v := ((on_side.mp hs).2.resolve_left (ne_of_xlt lo).symm).resolve_left (ne_of_xlt hi)
  have pair {u z : Point} (us : u ∈ side H h e v) (zs : z ∈ side H h e v)
      (lo : h 0 < u 0) (uz : u 0 < z 0) (hi : z 0 < e 0) : turn h u z = v ∧ turn u z e = v :=
    middle_signs _ _ _ _ _ (packetValid_of_xordered _ _ _ _ lo uz hi)
      (convex_signs gp cvx hh (on_side.mp us).1 (on_side.mp zs).1 he lo uz hi)
      (mid us lo (uz.trans hi)) (mid zs (lo.trans uz) hi)
  have pm := (on_side.mp ps).1
  have qm := (on_side.mp qs).1
  have rm := (on_side.mp rs).1
  have hq := (left p pm).trans_lt pq
  have qe := qr.trans_le (right r rm)
  by_cases ph : p=h
  · subst p
    by_cases re : r=e
    · subst r; exact mid qs pq qr
    · exact (pair qs rs pq qr (rh rm re)).1
  · have hp := lh pm ph
    by_cases re : r=e
    · subst r; exact (pair ps qs hp pq qr).2
    · have re' := rh rm re
      exact first_signs _ _ _ _ _ (convex_signs gp cvx hh pm qm rm hp pq qr)
        (pair ps qs hp pq qe).1 (pair ps rs hp (pq.trans qr) re').1 (pair qs rs hq qr re').1

theorem split_chains {H : Finset Point} (gp : GeneralPosition H) (dx : DistinctX H)
    (cvx : ConvexPosition H) {h e : Point} (hh : h ∈ H) (he : e ∈ H) (ne : h ≠ e)
    (left : ∀ p ∈ H, h 0 ≤ p 0) (right : ∀ p ∈ H, p 0 ≤ e 0) :
    IsChain 1 (side H h e true) ∧ IsChain (-1) (side H h e false) ∧
    H.card + 2 ≤ (side H h e true).card + (side H h e false).card := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro p hp q hq r hr pq qr
    have s := chain_turns gp dx cvx hh he left right true p hp q hq r hr pq qr
    simpa [turn] using s
  · intro p hp q hq r hr pq qr
    have s := chain_turns gp dx cvx hh he left right false p hp q hq r hr pq qr
    have no : ¬0 < orient p q r := by simpa [turn] using s
    have nonzero := orient_ordered gp (on_side.mp hp).1 (on_side.mp hq).1 (on_side.mp hr).1 pq qr
    simpa only [neg_one_mul,Left.neg_pos_iff] using lt_of_le_of_ne (le_of_not_gt no) nonzero
  · let L := side H h e true
    let U := side H h e false
    have cover : L ∪ U = H := by
      ext p
      constructor
      · intro mem; exact (Finset.mem_union.mp mem).elim (fun a => (on_side.mp a).1) (fun b => (on_side.mp b).1)
      · intro mem
        cases sign : turn h p e with
        | false => exact Finset.mem_union_right _ (on_side.mpr ⟨mem,Or.inr (Or.inr sign)⟩)
        | true => exact Finset.mem_union_left _ (on_side.mpr ⟨mem,Or.inr (Or.inr sign)⟩)
    have hside (b : Bool) : h ∈ side H h e b := on_side.mpr ⟨hh,Or.inl rfl⟩
    have eside (b : Bool) : e ∈ side H h e b := on_side.mpr ⟨he,Or.inr (Or.inl rfl)⟩
    have sub : ({h,e} : Finset Point) ⊆ L ∩ U := by
      simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
      exact ⟨Finset.mem_inter.mpr ⟨hside _,hside _⟩,Finset.mem_inter.mpr ⟨eside _,eside _⟩⟩
    have size := Finset.card_le_card sub
    rw [Finset.card_pair ne] at size
    have counts := Finset.card_union_add_card_inter L U
    rw [cover] at counts
    change H.card+2 ≤ L.card+U.card
    omega

end ConvexBoundaryChains

assert_no_sorry ConvexBoundaryChains.split_chains
#print axioms ConvexBoundaryChains.split_chains
