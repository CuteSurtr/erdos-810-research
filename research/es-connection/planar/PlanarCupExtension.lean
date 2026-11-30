import PlanarTransversals

namespace PlanarCupExtension

open ErdosSzekeres TwoDeletions PolygonTransversals PlanarTransversals PlanarLocalDeletion

def Cup (K : Finset Point) : Prop := ∀ a ∈ K, ∀ b ∈ K, ∀ c ∈ K,
  a 0 < b 0 → b 0 < c 0 → 0 < orient a b c

def HasFourCap (D : Finset Point) : Prop := ∃ a ∈ D, ∃ b ∈ D, ∃ c ∈ D, ∃ d ∈ D,
  a 0 < b 0 ∧ b 0 < c 0 ∧ c 0 < d 0 ∧
  orient a b c < 0 ∧ orient a b d < 0 ∧ orient a c d < 0 ∧ orient b c d < 0

def WeakDelta (n : Nat) (W D : Finset Point) : Prop :=
  D ⊆ W ∧ ¬ HasFourCap D ∧ ¬ HasConvexNGon (n-1) (W \ D)

/-- Three of any four points in a one-point extension of a cup already belong to the cup. -/
theorem cap_free_insert {K : Finset Point} (cup : Cup K) (x : Point) : ¬ HasFourCap (insert x K) := by
  classical
  rintro ⟨a,ha,b,hb,c,hc,d,hd,ab,bc,cd,abc,abd,acd,bcd⟩
  have neq {u v : Point} (lt : u 0 < v 0) : u ≠ v := fun h => (ne_of_lt lt) (congrArg (fun p : Point => p 0) h)
  simp only [Finset.mem_insert] at ha hb hc hd
  rcases ha with rfl | aK
  · exact (not_lt_of_ge (cup b (hb.resolve_left (neq ab).symm) c (hc.resolve_left (neq (ab.trans bc)).symm)
      d (hd.resolve_left (neq ((ab.trans bc).trans cd)).symm) bc cd).le) bcd
  rcases hb with rfl | bK
  · exact (not_lt_of_ge (cup a aK c (hc.resolve_left (neq bc).symm)
      d (hd.resolve_left (neq (bc.trans cd)).symm) (ab.trans bc) cd).le) acd
  rcases hc with rfl | cK
  · exact (not_lt_of_ge (cup a aK b bK d (hd.resolve_left (neq cd).symm) ab (bc.trans cd)).le) abd
  exact (not_lt_of_ge (cup a aK b bK c cK ab bc).le) abc

theorem cap_free {K : Finset Point} (cup : Cup K) : ¬ HasFourCap K := by
  rintro ⟨a,ha,b,hb,c,hc,_,_,ab,bc,_,neg,_⟩
  exact (not_lt_of_ge (cup a ha b hb c hc ab bc).le) neg

theorem hits_one (bound : MinimalBound 10) {R : Finset Point} {n : Nat}
    (gp : GeneralPosition R) (hn : 9 ≤ n) (limit : R.card ≤ n+2)
    (none : ¬ HasConvexNGon n R) (gon : HasConvexNGon (n-1) R) :
    ∃ v ∈ R, ¬ HasConvexNGon (n-1) (R.erase v) := by
  classical
  obtain ⟨G,gr,gn,_⟩ := gon
  have atLeast := Finset.card_le_card gr
  by_cases high : R.card=n+2
  · obtain ⟨B,br,count,common⟩ := common_of_bound bound gp hn high none
    obtain ⟨v,vB⟩ := Finset.card_pos.mp (show 0 < B.card by omega)
    refine ⟨v,br vB,?_⟩
    rintro ⟨Q,qs,sz,cvx⟩
    have mem := common Q (qs.trans (Finset.erase_subset v R)) sz cvx vB
    exact (Finset.mem_erase.mp (qs mem)).1 rfl
  by_cases next : R.card=n+1
  · obtain ⟨v,vr,bad⟩ := plane_local_deletion R gp (by omega) (by simpa [next] using none)
    exact ⟨v,vr,by rwa [show n-1=R.card-2 by omega]⟩
  by_cases size : R.card=n
  · have no : ¬ ConvexPosition R := fun yes => none ⟨_,Finset.Subset.rfl,size,yes⟩
    obtain ⟨A,ar,a4,fail⟩ := TenPointPlane.plane_has_bad_four R R Finset.Subset.rfl (by omega) no
    obtain ⟨v,vr,out⟩ := Finset.exists_mem_notMem_of_card_lt_card (show A.card < R.card by omega)
    refine ⟨v,vr,?_⟩
    rintro ⟨Q,qr,qSize,cvx⟩
    have erased := Finset.card_erase_of_mem vr
    have eq := Finset.eq_of_subset_of_card_le qr (show (R.erase v).card ≤ Q.card by omega)
    apply fail (cvx.mono ?_)
    rw [eq]
    intro x hx
    exact Finset.mem_erase.mpr ⟨fun e => out (e ▸ hx),ar hx⟩
  · obtain ⟨v,vr⟩ := Finset.card_pos.mp (show 0 < R.card by omega)
    refine ⟨v,vr,?_⟩
    rintro ⟨Q,sub,qn,_⟩
    have hs := Finset.card_erase_of_mem vr
    have h := Finset.card_le_card sub
    omega

/-- Any cup with at most n+2 exterior points extends to a weak delta by at most one point. -/
theorem extend_of_bound (bound : MinimalBound 10) {W K : Finset Point} {n : Nat}
    (gp : GeneralPosition W) (hn : 9 ≤ n) (none : ¬ HasConvexNGon n W)
    (kw : K ⊆ W) (cup : Cup K) (outside : (W \ K).card ≤ n+2) :
    ∃ D, K ⊆ D ∧ (D \ K).card ≤ 1 ∧ WeakDelta n W D := by
  classical
  let R := W \ K
  have rw' : R ⊆ W := Finset.sdiff_subset
  by_cases gon : HasConvexNGon (n-1) R
  · obtain ⟨v,vr,bad⟩ := hits_one bound (gp.mono rw') hn outside
      (fun yes => none (has_mono (P := ConvexPosition) rw' yes)) gon
    have nk := (Finset.mem_sdiff.mp vr).2
    have eq : W \ insert v K = R.erase v := by ext x;simp [R];tauto
    have one : (insert v K \ K) ⊆ ({v} : Finset Point) := by
      intro x hx
      obtain ⟨inSet,away⟩ := Finset.mem_sdiff.mp hx
      exact Finset.mem_singleton.mpr ((Finset.mem_insert.mp inSet).resolve_right away)
    refine ⟨insert v K,Finset.subset_insert _ _,(Finset.card_le_card one).trans (by simp),?_,cap_free_insert cup v,?_⟩
    · exact Finset.insert_subset (rw' vr) kw
    · rwa [eq]
  · exact ⟨K,Finset.Subset.rfl,by simp,kw,cap_free cup,gon⟩

end PlanarCupExtension

assert_no_sorry PlanarCupExtension.cap_free_insert
assert_no_sorry PlanarCupExtension.hits_one
assert_no_sorry PlanarCupExtension.extend_of_bound
#print axioms PlanarCupExtension.cap_free_insert
#print axioms PlanarCupExtension.hits_one
#print axioms PlanarCupExtension.extend_of_bound
