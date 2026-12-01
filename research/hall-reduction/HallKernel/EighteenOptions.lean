import HallKernel.Bits
import HallKernel.Chunks
import HallKernel.EighteenStructure
import EighteenPointOptions

/-! # The eighteen-point option list, checked by the kernel

`EighteenPointOptions.checked_options` is proved there by native evaluation. Here the kernel
checks on bit masks that every triple compatible with the eleven prescribed triples is one
of the 222 listed options. The definition `baseEdge` and the theorem `base_mem` are those of
`EighteenPointOptions`. -/

set_option autoImplicit false
namespace Erdos810.HallKernel.Eighteen

open TripleIncidence TripleCertificate

/-- The masks of the eleven prescribed triples: the root and the two arms of each path. -/
def base : List Nat := [7, 25, 50, 193, 386, 1537, 3076, 12289, 24580, 98306, 196612]

/-- The masks of the unions of three prescribed triples. -/
def unions : List Nat := [
  63, 223, 247, 251, 415, 439, 443, 455, 475, 499, 1567, 1591, 1595, 1735, 1753, 1779, 1927,
  1947, 1971, 1987, 3103, 3127, 3135, 3271, 3293, 3319, 3463, 3487, 3510, 3527, 3591, 3613,
  3639, 3781, 3975, 12319, 12343, 12347, 12487, 12505, 12531, 12679, 12699, 12723, 12739, 13831,
  13849, 13875, 14017, 14211, 15367, 15389, 15415, 15557, 15751, 15877, 24607, 24631, 24639,
  24775, 24797, 24823, 24967, 24991, 25014, 25031, 26119, 26141, 26167, 26309, 26503, 27655,
  27677, 27702, 27845, 28038, 28165, 28679, 28701, 28727, 28869, 29063, 30213, 31749, 98335,
  98359, 98363, 98503, 98523, 98547, 98695, 98715, 98738, 98755, 99847, 99867, 99891, 100035,
  100227, 101383, 101407, 101430, 101575, 101766, 101895, 110599, 110619, 110643, 110787,
  110979, 112131, 113671, 122887, 122911, 122934, 123079, 123270, 124423, 125958, 126983,
  196639, 196663, 196671, 196807, 196829, 196855, 196999, 197023, 197046, 197063, 198151,
  198173, 198199, 198341, 198535, 199687, 199709, 199734, 199877, 200070, 200197, 208903,
  208925, 208951, 209093, 209287, 210437, 211973, 221191, 221213, 221238, 221381, 221574,
  222725, 224260, 225285, 229383, 229407, 229430, 229575, 229766, 230919, 232454, 241671, 253958]

/-- The masks of the 222 options, in the order of `eighteen/options.txt`. -/
noncomputable def optTab : Lrat.Tree :=
  tree_of% (((include_str "../eighteen/options.txt").trim.splitOn " ").filterMap String.toNat?).toArray

/-- The number of points of a mask below `2^20`. -/
noncomputable def size (m : Nat) : Nat := pop 5 m

private theorem base_points : ∀ i : Fin 11, points 18 (base.getD i.val 0) = EighteenSearch.baseEdge i.val := by
  decide +kernel

private theorem base_small : ∀ i : Fin 11, base.getD i.val 0 < 2^18 := by decide

theorem base_mem {G : EighteenFamily} (norm : EighteenNormal G) {i : Nat} (hi : i < 11) :
    points 18 (base.getD i 0) ∈ G ∧ base.getD i 0 < 2^18 := by
  refine ⟨?_, base_small ⟨i, hi⟩⟩
  rw [base_points ⟨i, hi⟩]
  exact EighteenSearch.base_mem norm i

private theorem base_getD {i : Nat} (hi : i < base.length) : base.getD i 0 = base[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

theorem base_mem_of {G : EighteenFamily} (norm : EighteenNormal G) {a : Nat} (ha : a ∈ base) :
    points 18 a ∈ G ∧ a < 2^18 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  have h := base_mem norm (i := i) hi
  rwa [base_getD hi] at h

theorem card_size {m : Nat} (hm : m < 2^18) : (points 18 m).card = size m := by
  have twenty := card_points_four 5 m
  change (points 18 m).card = pop 5 m
  rw [← twenty]
  apply Finset.card_bij (fun (i : Fin 18) _ => (⟨i.val, by omega⟩ : Fin (4*5)))
  · intro i hi
    rw [mem_points] at hi ⊢
    exact hi
  · intro i _ j _ h
    exact Fin.ext (by simpa using h)
  · intro j hj
    rw [mem_points] at hj
    have bound : j.val < 18 := by
      by_contra! large
      rw [Nat.testBit_lt_two_pow (hm.trans_le (Nat.pow_le_pow_right (by decide) large))] at hj
      cases hj
    exact ⟨⟨j.val, bound⟩, mem_points.mpr hj, rfl⟩

/-- The conditions that the prescribed triples put on a further triple, on masks. -/
noncomputable def compatible (m : Nat) : Bool :=
  both (allList (fun a => Nat.ble (size (Nat.land a m)) 1) base)
    (allList (fun u => Nat.ble 8 (size (Nat.lor m u))) unions)

/-- Some index below `n` passes the test. -/
noncomputable def anyBelow (f : Nat → Bool) (n : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) false (fun i ih => Bool.rec ih true (f i)) n

theorem anyBelow_sound {f : Nat → Bool} {n : Nat} (h : anyBelow f n = true) : ∃ i, i < n ∧ f i = true := by
  induction n with
  | zero => cases h
  | succ n ih =>
    change Bool.rec (motive := fun _ => Bool) (anyBelow f n) true (f n) = true at h
    cases t : f n with
    | true => exact ⟨n, Nat.lt_succ_self n, t⟩
    | false =>
      rw [t] at h
      obtain ⟨i, hi, hf⟩ := ih h
      exact ⟨i, hi.trans (Nat.lt_succ_self n), hf⟩

/-- A compatible triple is listed. -/
noncomputable def listed (m : Nat) : Bool :=
  Bool.rec true (anyBelow (fun i => Nat.beq (Lrat.Tree.get optTab i) m) 222) (compatible m)

/-- All triples `x < y < z` with a given first point. -/
noncomputable def listedFrom (x : Nat) : Bool :=
  allNext (fun y => allNext (fun z =>
      listed (Nat.lor (Nat.pow 2 x) (Nat.lor (Nat.pow 2 y) (Nat.pow 2 z))))
    (Nat.sub 17 y) (Nat.add y 1)) (Nat.sub 17 x) (Nat.add x 1)

check_upto options_checked : listedFrom below 18 chunk 3

private theorem unions_from : ∀ u ∈ unions, ∃ a ∈ base, ∃ b ∈ base, ∃ c ∈ base,
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ (a ||| (b ||| c)) = u := by decide +kernel

private theorem unions_small : ∀ u ∈ unions, u < 2^18 := by decide +kernel

theorem sorted_triple {t : Finset (Fin 18)} (h : t.card = 3) :
    ∃ x y z : Fin 18, x < y ∧ y < z ∧ t = {x, y, z} := by
  obtain ⟨x, y, z, xy, xz, yz, rfl⟩ := Finset.card_eq_three.mp h
  rcases lt_or_gt_of_ne xy with h1 | h1 <;> rcases lt_or_gt_of_ne xz with h2 | h2 <;>
    rcases lt_or_gt_of_ne yz with h3 | h3
  · exact ⟨x, y, z, h1, h3, rfl⟩
  · exact ⟨x, z, y, h2, h3, by ext v; simp; tauto⟩
  · exact absurd (h1.trans h3) (lt_asymm h2)
  · exact ⟨z, x, y, h2, h1, by ext v; simp; tauto⟩
  · exact ⟨y, x, z, h1, h2, by ext v; simp; tauto⟩
  · exact absurd (h3.trans h1) (lt_asymm h2)
  · exact ⟨y, z, x, h3, h2, by ext v; simp; tauto⟩
  · exact ⟨z, y, x, h3, h1, by ext v; simp; tauto⟩

private theorem points_three (x y z : Fin 18) :
    points 18 (Nat.lor (Nat.pow 2 x.val) (Nat.lor (Nat.pow 2 y.val) (Nat.pow 2 z.val))) = {x, y, z} := by
  have one (w : Fin 18) : points 18 (Nat.pow 2 w.val) = {w} := by
    ext v
    rw [mem_points]
    change (2 ^ w.val).testBit v.val = true ↔ _
    rw [Nat.testBit_two_pow, decide_eq_true_eq, Finset.mem_singleton, Fin.ext_iff]
    exact eq_comm
  rw [points_lor, points_lor, one, one, one]
  ext v
  simp
  tauto

private theorem lor_small {a b : Nat} (ha : a < 2^18) (hb : b < 2^18) : Nat.lor a b < 2^18 :=
  Nat.or_lt_two_pow ha hb

/-- The eleven prescribed triples and the options contain every triple of a normal family.
Compare `EighteenSearch.covered`. -/
theorem covered (h17 : sevenFourNumber 17 = 21) {G : EighteenFamily} (norm : EighteenNormal G)
    {t : Finset (Fin 18)} (ht : t ∈ G) :
    (∃ i, i < 11 ∧ t = points 18 (base.getD i 0)) ∨ (∃ i, i < 222 ∧ t = points 18 (optTab.get i)) := by
  classical
  by_cases old : ∃ i, i < 11 ∧ t = points 18 (base.getD i 0)
  · exact Or.inl old
  refine Or.inr ?_
  have notBase : ∀ a ∈ base, points 18 a ≠ t := by
    intro a ha eq
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    exact old ⟨i, hi, by rw [base_getD hi]; exact eq.symm⟩
  obtain ⟨x, y, z, xy, yz, rfl⟩ := sorted_triple (norm.uniform t ht)
  obtain ⟨m, hm⟩ : ∃ m, m = Nat.lor (Nat.pow 2 x.val) (Nat.lor (Nat.pow 2 y.val) (Nat.pow 2 z.val)) :=
    ⟨_, rfl⟩
  have mt : points 18 m = {x, y, z} := by rw [hm]; exact points_three x y z
  have pw (w : Fin 18) : Nat.pow 2 w.val < 2^18 := Nat.pow_lt_pow_right (by decide) w.isLt
  have small : m < 2^18 := by rw [hm]; exact lor_small (pw x) (lor_small (pw y) (pw z))
  have good : compatible m = true := by
    apply both_iff.mpr
    constructor
    · apply allList_iff.mpr
      intro a ha
      obtain ⟨am, as⟩ := base_mem_of norm ha
      have lin := (degree_sequence_18_25 h17 norm.free norm.uniform norm.size).1 _ am _ ht
        (fun e => notBase a ha e.symm)
      have inter : Nat.land a m < 2^18 := Nat.and_lt_two_pow _ small
      rw [← mt, ← points_and, card_size inter] at lin
      exact Nat.ble_eq_true_of_le lin
    · apply allList_iff.mpr
      intro u hu
      obtain ⟨a, ha, b, hb, c, hc, ab, ac, bc, rfl⟩ := unions_from u hu
      obtain ⟨am, as⟩ := base_mem_of norm ha
      obtain ⟨bm, bs⟩ := base_mem_of norm hb
      obtain ⟨cm, cs⟩ := base_mem_of norm hc
      have dab : points 18 a ≠ points 18 b := fun e => ab (points_injective as bs e)
      have dac : points 18 a ≠ points 18 c := fun e => ac (points_injective as cs e)
      have dbc : points 18 b ≠ points 18 c := fun e => bc (points_injective bs cs e)
      let A : EighteenFamily := {points 18 m, points 18 a, points 18 b, points 18 c}
      have sub : A ⊆ G := by
        intro s hs
        simp only [A, Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl | rfl
        · rw [mt]; exact ht
        · exact am
        · exact bm
        · exact cm
      have card : A.card = 4 := by
        simp only [A]
        rw [mt]
        rw [Finset.card_insert_of_notMem (by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨(notBase a ha).symm, (notBase b hb).symm, (notBase c hc).symm⟩),
          Finset.card_insert_of_notMem (by simp [dab, dac]),
          Finset.card_insert_of_notMem (by simp [dbc]), Finset.card_singleton]
      have large := EighteenSearch.eight_points norm.free sub card
      have union : A.biUnion id = points 18 (Nat.lor m (a ||| (b ||| c))) := by
        simp only [A, Finset.biUnion_insert, Finset.singleton_biUnion, id]
        rw [points_lor, points_or, points_or]
      have bound : Nat.lor m (a ||| (b ||| c)) < 2^18 := lor_small small (lor_small as (lor_small bs cs))
      rw [union, card_size bound] at large
      exact Nat.ble_eq_true_of_le large
  have h1 := options_checked x.val x.isLt
  unfold listedFrom at h1
  have hx : x.val < y.val := xy
  have hy : y.val < z.val := yz
  have hz := z.isLt
  have h2 := allNext_sound _ _ h1 y.val hx (by change y.val < x.val + 1 + (17 - x.val); omega)
  have h3 := allNext_sound _ _ h2 z.val hy (by change z.val < y.val + 1 + (17 - y.val); omega)
  change listed (Nat.lor (Nat.pow 2 x.val) (Nat.lor (Nat.pow 2 y.val) (Nat.pow 2 z.val))) = true at h3
  rw [← hm] at h3
  unfold listed at h3
  rw [good] at h3
  obtain ⟨i, hi, eq⟩ := anyBelow_sound h3
  exact ⟨i, hi, by rw [← mt, Nat.eq_of_beq_eq_true eq]⟩

end Erdos810.HallKernel.Eighteen

#print axioms Erdos810.HallKernel.Eighteen.covered
