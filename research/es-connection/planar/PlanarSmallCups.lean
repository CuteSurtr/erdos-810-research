import PlanarBoundaryChains
import PlanarCupExtension
import ErdosSzekeres.Omission.PlanarChains
import Mathlib.Data.Fin.VecNotation

namespace PlanarSmallCups

open ErdosSzekeres ErdosSzekeres.LowerBound ErdosSzekeres.Omission.PlanarChains
open PlanarCupExtension ConvexBoundaryChains

/-- The last point of four horizontally increasing points of a cap. -/
def EndsCap (W : Finset Point) (h : Point) : Prop :=
  ∃ a ∈ W, ∃ b ∈ W, ∃ c ∈ W, a 0 < b 0 ∧ b 0 < c 0 ∧ c 0 < h 0 ∧
    orient a b c < 0 ∧ orient b c h < 0

noncomputable def safeEnds (W : Finset Point) : Finset Point := by
  classical exact W.filter (fun p => ¬ EndsCap W p)

theorem safe_mem {W p} : p ∈ safeEnds W ↔ p ∈ W ∧ ¬ EndsCap W p := by
  classical exact Finset.mem_filter

theorem safe_cap_free (W : Finset Point) : ¬ HasFourCap (safeEnds W) := by
  rintro ⟨a,ha,b,hb,c,hc,d,hd,ab,bc,cd,abc,_,_,bcd⟩
  exact (safe_mem.mp hd).2 ⟨a,(safe_mem.mp ha).1,b,(safe_mem.mp hb).1,c,(safe_mem.mp hc).1,
    ab,bc,cd,abc,bcd⟩

private theorem no_five_consecutive {W : Finset Point} (bound : ChainBound (-1) 4 W)
    {a b c d e : Point} (ha : a ∈ W) (hb : b ∈ W) (hc : c ∈ W) (hd : d ∈ W) (he : e ∈ W)
    (ab : a 0 < b 0) (bc : b 0 < c 0) (cd : c 0 < d 0) (de : d 0 < e 0)
    (abc : orient a b c < 0) (bcd : orient b c d < 0) (cde : orient c d e < 0) : False := by
  classical
  let f : Fin 5 → Point := ![a,b,c,d,e]
  have increasing : StrictMono (fun i => f i 0) := by
    apply Fin.strictMono_iff_lt_succ.2
    intro i
    fin_cases i <;> first | exact ab | exact bc | exact cd | exact de
  let R := fun i j k : Fin 5 => orient (f i) (f j) (f k) < 0
  let L : List (Fin 5) := [0,1,2,3,4]
  have chain : L.Chain3' R := by
    simp only [L,List.chain3'_cons,List.chain3'_pair,and_true]
    exact ⟨abc,bcd,cde⟩
  have complete := chain3_all R Set.univ (fun _ _ _ _ _ _ _ _ ij jk kl u v =>
    negative_four _ _ _ _ (increasing ij) (increasing jk) (increasing kl) u v)
    L (by simp) (by decide) chain
  have member : ∀ i : Fin 5, i ∈ L := by decide
  have sub : Finset.univ.image f ⊆ W := by
    rintro _ hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    fin_cases i <;> first | exact ha | exact hb | exact hc | exact hd | exact he
  have cap : LowerBound.IsChain (-1) (Finset.univ.image f) := by
    rintro _ hi _ hj _ hk ij jk
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hk
    simpa only [neg_one_mul,Left.neg_pos_iff] using
      complete i (member i) j (member j) k (member k) (increasing.lt_iff_lt.mp ij) (increasing.lt_iff_lt.mp jk)
  have inj : Function.Injective f := fun _ _ eq => increasing.injective (congrArg (· 0) eq)
  have small := bound _ sub cap
  simp [Finset.card_image_of_injective _ inj] at small

/-- A point ending a four-cap forces the predecessor of that point to extend
the entire lower chain. -/
theorem prepend_cup {W L : Finset Point} {h : Point} (gp : GeneralPosition W)
    (bound : ChainBound (-1) 4 W) (ends : EndsCap W h) (sub : L ⊆ W) (hh : h ∈ L)
    (left : ∀ y ∈ L, h 0 ≤ y 0) (dx : DistinctX W) (cup : LowerBound.IsChain 1 L) :
    ∃ c ∈ W, c ∉ L ∧ LowerBound.IsChain 1 (insert c L) := by
  classical
  obtain ⟨a,ha,b,hb,c,hc,ab,bc,ch,abc,bch⟩ := ends
  have hz (q) (hq : q ∈ L) (hq' : h 0 < q 0) : 0 < orient c h q := by
    have nz := orient_ordered gp hc (sub hh) (sub hq) ch hq'
    by_contra deny
    exact no_five_consecutive bound ha hb hc (sub hh) (sub hq) ab bc ch hq' abc bch (lt_of_le_of_ne (le_of_not_gt deny) nz)
  refine ⟨c,hc,fun hcL => (not_lt_of_ge (left c hcL)) ch,?_⟩
  intro p hp q hq r hr pq qr
  have qmem : q ∈ L := (Finset.mem_insert.mp hq).resolve_left (by
    rintro rfl
    rcases Finset.mem_insert.mp hp with eq|mem
    · exact pq.ne (congrArg (· 0) eq)
    · exact (not_lt_of_ge (ch.le.trans (left p mem))) pq)
  have rmem : r ∈ L := (Finset.mem_insert.mp hr).resolve_left (by
    rintro rfl
    exact (not_lt_of_ge (ch.le.trans (left q qmem))) qr)
  rcases Finset.mem_insert.mp hp with rfl|pmem
  · by_cases eq : q=h
    · subst q; simpa using hz r rmem qr
    · have hq' := lt_of_le_of_ne (left q qmem) (fun same => eq (dx (sub qmem) (sub hh) same.symm))
      have hqr : 0 < orient h q r := by simpa using cup h hh q qmem r rmem hq' qr
      simpa using (positive_four _ h q r ch hq' qr (hz q qmem hq') hqr).2
  · exact cup p pmem q qmem r rmem pq qr

/-- Corollary SD. When every cup has size at most n−3 and every cap has size
at most four, the points ending no four-cap meet every convex (n−1)-gon. -/
theorem small_cup_delta {W : Finset Point} {n : Nat} (nlarge : 6 ≤ n)
    (gp : GeneralPosition W) (dx : DistinctX W) (caps : ChainBound (-1) 4 W)
    (cups : ChainBound 1 (n-3) W) : WeakDelta n W (safeEnds W) := by
  classical
  refine ⟨fun _ hm => (safe_mem.mp hm).1,safe_cap_free W,?_⟩
  rintro ⟨H,sub,sz,cvx⟩
  have hw : H ⊆ W := sub.trans Finset.sdiff_subset
  have gpH : GeneralPosition H := gp.mono hw
  have dxH : DistinctX H := fun _ hx _ hy eq => dx (hw hx) (hw hy) eq
  have nonempty : H.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨h,hh,left⟩ := H.exists_min_image (fun p => p 0) nonempty
  obtain ⟨e,he,right⟩ := H.exists_max_image (fun p => p 0) nonempty
  have ne : h ≠ e := by
    rintro rfl
    have one : H.card ≤ 1 := Finset.card_le_one.mpr (fun x hx y hy => dxH hx hy (by
      have := left x hx; have := right x hx; have := left y hy; have := right y hy; dsimp at *; linarith))
    omega
  obtain ⟨cup,cap,cover⟩ := split_chains gpH dxH cvx hh he ne left right
  have upper := caps _ ((side_subset _ _ _ _).trans hw) cap
  have ends : EndsCap W h := by
    by_contra no
    exact (Finset.mem_sdiff.mp (sub hh)).2 (safe_mem.mpr ⟨hw hh,no⟩)
  have inlow : h ∈ side H h e true := on_side.mpr ⟨hh,Or.inl rfl⟩
  obtain ⟨c,hc,out,larger⟩ := prepend_cup gp caps ends ((side_subset _ _ _ _).trans hw) inlow
    (fun y mem => left y (on_side.mp mem).1) dx cup
  have size' := cups _ (Finset.insert_subset hc ((side_subset H h e true).trans hw)) larger
  rw [Finset.card_insert_of_notMem out] at size'
  omega

end PlanarSmallCups

assert_no_sorry PlanarSmallCups.small_cup_delta
#print axioms PlanarSmallCups.small_cup_delta
