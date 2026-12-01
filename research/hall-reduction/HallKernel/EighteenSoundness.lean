import HallKernel.EighteenCore
import HallKernel.EighteenOptions

/-! # A refuted core excludes the normal form on eighteen points

Each clause of the core has a reason (`eighteen/annotations.txt`): a point that would keep
fewer than four triples, or a set of triples that cannot occur together. The kernel checks
all 14,653 reasons on bit masks. If the core formula is unsatisfiable, there is no normal
family of twenty-five triples on eighteen points. -/

set_option autoImplicit false
namespace Erdos810.HallKernel.Eighteen

open TripleIncidence TripleCertificate Std.Sat

/-! ## Tables -/

def popCount (m : Nat) : Nat := ((List.range 18).filter (fun i => m.testBit i)).length

/-- The reasons in `annotations.txt`, packed into one number each. The witness labels 0 to 10
are the prescribed triples, the label `i + 11` is the option `i`. -/
def ruleCodes (annotations options cnf : String) : Array Nat :=
  let opts := ((options.trim.splitOn " ").filterMap String.toNat?).toArray
  let clauses := match Lrat.clausesOf cnf with | .ok c => c | .error _ => #[]
  let mask (j : Nat) : Nat := if j < 11 then base.getD j 0 else opts.getD (j - 11) 0
  (Lrat.numberLines annotations).zipWith (fun note clause =>
    match note with
    | [0, v] => 4 * v
    | 1 :: fixedLabels =>
      match fixedLabels ++ clause.map (fun l => l.natAbs - 1 + 11) with
      | [a, b] => 4 * (a + 512 * b) + 1
      | [a, b, c, d] =>
        if popCount (mask a ||| mask b ||| mask c ||| mask d) ≤ 7 then
          4 * (a + 512 * (b + 512 * (c + 512 * d))) + 2
        else 3
      | _ => 3
    | _ => 3) clauses

noncomputable def ruleTab : Lrat.Tree :=
  tree_of% (ruleCodes (include_str "../eighteen/annotations.txt") (include_str "../eighteen/options.txt")
    (include_str "../eighteen/core.cnf"))

/-- The set of options through each point, as a mask with 222 bits. -/
noncomputable def incTab : Lrat.Tree := tree_of%
  ((Array.range 18).map fun v =>
    let opts := (((include_str "../eighteen/options.txt").trim.splitOn " ").filterMap String.toNat?)
    opts.zipIdx.foldl (fun acc (m, i) => if m.testBit v then acc ||| (1 <<< i) else acc) 0)

/-- The number of prescribed triples through each point. -/
def baseDegree : List Nat := [5, 4, 4, 1, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 1]

private theorem baseDegree_checked : ∀ v : Fin 18,
    ((Finset.univ : Finset (Fin 11)).filter (fun i => v ∈ points 18 (base.getD i.val 0))).card =
      baseDegree.getD v.val 0 := by decide +kernel

/-- The option `i` contains the point `v` exactly if bit `i` of entry `v` is set. -/
noncomputable def incidenceOK (v : Nat) : Bool :=
  allNext (fun i => Nat.beq (Nat.mod (Nat.shiftRight (Lrat.Tree.get incTab v) i) 2)
    (Nat.mod (Nat.shiftRight (Lrat.Tree.get optTab i) v) 2)) 222 0

check_upto incidence_checked : incidenceOK below 18 chunk 6

theorem incidence {v i : Nat} (hv : v < 18) (hi : i < 222) :
    (incTab.get v).testBit i = (optTab.get i).testBit v := by
  have h := allNext_sound 222 0 (incidence_checked v hv) i (Nat.zero_le _) (by omega)
  have eq : (incTab.get v) >>> i % 2 = (optTab.get i) >>> v % 2 := Nat.eq_of_beq_eq_true h
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow] at eq
  rw [eq]

private theorem options_small :
    allNext (fun i => Nat.ble (Lrat.Tree.get optTab i) 262143) 222 0 = true := by decide +kernel

theorem optTab_small {i : Nat} (hi : i < 222) : optTab.get i < 2^18 := by
  have := allNext_sound 222 0 options_small i (Nat.zero_le _) (by omega)
  exact Nat.lt_succ_of_le (Nat.le_of_ble_eq_true this)

/-! ## The assignment of a family -/

/-- The variable `i` says that the option `i` belongs to the family. -/
noncomputable def assignment (G : EighteenFamily) (i : Nat) : Bool := decide (points 18 (optTab.get i) ∈ G)

/-! ## Points with too few triples -/

/-- The mask of the variables of a packed clause with fewer than `fuel` literals, if all of
them are positive; an out-of-range value otherwise. -/
noncomputable def positives (fuel : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun _ ih c => Bool.rec (Nat.lor
      (Bool.rec 0 (Nat.pow 2 (Nat.div (Nat.sub (Nat.mod c 65536) 1) 2))
        (Nat.beq (Nat.mod (Nat.sub (Nat.mod c 65536) 1) 2) 0))
      (ih (Nat.div c 65536))) 0 (Nat.beq c 0)) fuel

/-- If the clause fails, no variable with a positive literal is true. -/
theorem positives_sound (σ : Nat → Bool) (fuel : Nat) : ∀ c F, fuel ≤ F →
    (Lrat.unpack F c).eval σ = false → ∀ u, (positives fuel c).testBit u = true → σ u = false := by
  induction fuel with
  | zero =>
    intro c F _ _ u hu
    change (0 : Nat).testBit u = true at hu
    rw [Nat.zero_testBit] at hu
    cases hu
  | succ fuel ih =>
    intro c F hF fails u hu
    change (Bool.rec (motive := fun _ => Nat) (
      (Bool.rec (motive := fun _ => Nat) 0 (2 ^ ((c % 65536 - 1) / 2)) (Nat.beq ((c % 65536 - 1) % 2) 0)) |||
        positives fuel (c / 65536)) 0 (Nat.beq c 0)).testBit u = true at hu
    cases zero : Nat.beq c 0 with
    | true =>
      rw [zero] at hu
      change (0 : Nat).testBit u = true at hu
      rw [Nat.zero_testBit] at hu
      cases hu
    | false =>
      rw [zero] at hu
      have nz : c ≠ 0 := fun h0 => by rw [h0] at zero; cases zero
      cases F with
      | zero => omega
      | succ F =>
        unfold Lrat.unpack at fails
        rw [if_neg nz, CNF.Clause.eval_cons, Bool.or_eq_false_iff] at fails
        change (_ ||| positives fuel (c / 65536)).testBit u = true at hu
        rw [Nat.testBit_or, Bool.or_eq_true] at hu
        rcases hu with hu | hu
        · cases sign : Nat.beq ((c % 65536 - 1) % 2) 0 with
          | false =>
            rw [sign] at hu
            change (0 : Nat).testBit u = true at hu
            rw [Nat.zero_testBit] at hu
            cases hu
          | true =>
            rw [sign] at hu
            change (2 ^ ((c % 65536 - 1) / 2)).testBit u = true at hu
            rw [Nat.testBit_two_pow] at hu
            have same := of_decide_eq_true hu
            have even : (c % 65536 - 1) % 2 = 0 := Nat.eq_of_beq_eq_true sign
            have first := fails.1
            simp only [even, same] at first
            simpa using first
        · exact ih (c / 65536) F (by omega) fails.2 u hu

/-- The options through `v` that are not in the clause, together with the prescribed triples
through `v`, are at most three. -/
noncomputable def incidentOK (c v : Nat) : Bool :=
  both (Nat.ble v 17) ((fun I => Nat.ble (Nat.add (pop 56 (Nat.xor I (Nat.land I (positives 64 c))))
    (baseDegree.getD v 0)) 3) (Lrat.Tree.get incTab v))

theorem incidentOK_sound (h17 : sevenFourNumber 17 = 21) {G : EighteenFamily} (norm : EighteenNormal G)
    {c v : Nat} (h : incidentOK c v = true) : (Lrat.unpack 256 c).eval (assignment G) = true := by
  classical
  cases value : (Lrat.unpack 256 c).eval (assignment G) with
  | true => rfl
  | false =>
    exfalso
    obtain ⟨hv, few⟩ := both_iff.mp h
    have v18 : v < 18 := Nat.lt_succ_of_le (Nat.le_of_ble_eq_true hv)
    have out := positives_sound (assignment G) 64 c 256 (by decide) value
    let I := incTab.get v
    let P := positives 64 c
    let R := I ^^^ (I &&& P)
    have bound : pop 56 R + baseDegree.getD v 0 ≤ 3 := Nat.le_of_ble_eq_true few
    let w : Fin 18 := ⟨v, v18⟩
    let old := ((Finset.univ : Finset (Fin 11)).filter (fun i => w ∈ points 18 (base.getD i.val 0))).image
      (fun i => points 18 (base.getD i.val 0))
    let new := (points (4*56) R).image (fun i => points 18 (optTab.get i.val))
    have sub : G.filter (fun t => w ∈ t) ⊆ old ∪ new := by
      intro t ht
      obtain ⟨tG, wt⟩ := Finset.mem_filter.mp ht
      rcases covered h17 norm tG with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, wt⟩, rfl⟩)
      · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨i, by omega⟩, ?_, rfl⟩)
        rw [mem_points]
        change (I ^^^ (I &&& P)).testBit i = true
        have inI : I.testBit i = true := by
          change (incTab.get v).testBit i = true
          rw [incidence v18 hi]
          exact mem_points.mp wt
        have chosen : assignment G i = true := decide_eq_true tG
        have notP : P.testBit i = false := by
          cases t : P.testBit i with
          | false => rfl
          | true => rw [out i t] at chosen; cases chosen
        rw [Nat.testBit_xor, Nat.testBit_and, inI, notP]
        rfl
    have cOld : old.card ≤ baseDegree.getD v 0 := by
      rw [← baseDegree_checked w]
      exact Finset.card_image_le
    have cNew : new.card ≤ pop 56 R := by
      rw [← card_points_four 56 R]
      exact Finset.card_image_le
    have total := (Finset.card_le_card sub).trans (Finset.card_union_le old new)
    change degree G w ≤ _ at total
    have deg := (degree_sequence_18_25 h17 norm.free norm.uniform norm.size).2.1 w
    omega

/-! ## Conflicting triples -/

/-- The variables of a packed clause. -/
noncomputable def idsOf (fuel : Nat) : Nat → List Nat :=
  Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun _ ih c => Bool.rec (Nat.div (Nat.sub (Nat.mod c 65536) 1) 2 :: ih (Nat.div c 65536)) []
      (Nat.beq c 0)) fuel

/-- The packed clause has fewer than `fuel` literals, all of them negated options. -/
noncomputable def allNeg (fuel : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun _ => false)
    (fun _ ih c => Bool.rec (both (Nat.beq (Nat.mod (Nat.sub (Nat.mod c 65536) 1) 2) 1)
      (both (Nat.ble (Nat.div (Nat.sub (Nat.mod c 65536) 1) 2) 221) (ih (Nat.div c 65536)))) true
      (Nat.beq c 0)) fuel

theorem allNeg_sound (G : EighteenFamily) (fuel : Nat) : ∀ c F, fuel ≤ F → allNeg fuel c = true →
    (Lrat.unpack F c).eval (assignment G) = false →
    ∀ u ∈ idsOf fuel c, u < 222 ∧ points 18 (optTab.get u) ∈ G := by
  induction fuel with
  | zero => intro c F _ h; cases h
  | succ fuel ih =>
    intro c F hF h fails u hu
    change Bool.rec (motive := fun _ => Bool) (both (Nat.beq ((c % 65536 - 1) % 2) 1)
      (both (Nat.ble ((c % 65536 - 1) / 2) 221) (allNeg fuel (c / 65536)))) true (Nat.beq c 0) = true at h
    change u ∈ (Bool.rec (motive := fun _ => List Nat) ((c % 65536 - 1) / 2 :: idsOf fuel (c / 65536)) []
      (Nat.beq c 0)) at hu
    cases zero : Nat.beq c 0 with
    | true => rw [zero] at hu; cases hu
    | false =>
      rw [zero] at h hu
      obtain ⟨odd, h⟩ := both_iff.mp h
      obtain ⟨small, rest⟩ := both_iff.mp h
      have nz : c ≠ 0 := fun h0 => by rw [h0] at zero; cases zero
      cases F with
      | zero => omega
      | succ F =>
        unfold Lrat.unpack at fails
        rw [if_neg nz, CNF.Clause.eval_cons, Bool.or_eq_false_iff] at fails
        have sign : (c % 65536 - 1) % 2 = 1 := Nat.eq_of_beq_eq_true odd
        have bound : (c % 65536 - 1) / 2 < 222 := Nat.lt_succ_of_le (Nat.le_of_ble_eq_true small)
        rcases List.mem_cons.mp hu with rfl | hu
        · refine ⟨bound, ?_⟩
          have first := fails.1
          simp only [sign] at first
          have on : assignment G ((c % 65536 - 1) / 2) = true := by simpa using first
          exact of_decide_eq_true on
        · exact ih (c / 65536) F (by omega) rest fails.2 u hu

/-- The mask of a witness label. -/
noncomputable def witness (j : Nat) : Nat :=
  Bool.rec (Lrat.Tree.get optTab (Nat.sub j 11)) (base.getD j 0) (Nat.ble j 10)

/-- The witness is a prescribed triple or one of the listed options. -/
noncomputable def linked (ids : List Nat) (j : Nat) : Bool :=
  either (Nat.ble j 10) (anyList (Nat.beq (Nat.sub j 11)) ids)

theorem witness_mem {G : EighteenFamily} (norm : EighteenNormal G) {ids : List Nat}
    (all : ∀ u ∈ ids, u < 222 ∧ points 18 (optTab.get u) ∈ G) {j : Nat} (link : linked ids j = true) :
    points 18 (witness j) ∈ G ∧ witness j < 2^18 := by
  unfold witness
  cases side : Nat.ble j 10 with
  | true => exact base_mem norm (Nat.lt_succ_of_le (Nat.le_of_ble_eq_true side))
  | false =>
    unfold linked at link
    rw [side] at link
    rcases either_iff.mp link with bad | listed
    · cases bad
    · obtain ⟨u, hu, eq⟩ := anyList_sound listed
      have same : j - 11 = u := Nat.eq_of_beq_eq_true eq
      obtain ⟨bound, on⟩ := all u hu
      change points 18 (optTab.get (j - 11)) ∈ G ∧ optTab.get (j - 11) < 2^18
      rw [same]
      exact ⟨on, optTab_small bound⟩

private theorem differ {x y : Nat} (hx : x < 2^18) (hy : y < 2^18) (hn : neg (Nat.beq x y) = true) :
    points 18 x ≠ points 18 y := by
  intro e
  have eq := points_injective hx hy e
  have := neg_iff.mp hn
  rw [eq, Nat.beq_refl] at this
  cases this

/-- Two different triples with two common points. -/
noncomputable def pairOK (c q : Nat) : Bool :=
  both (allNeg 8 c) ((fun ids => both (linked ids (Nat.mod q 512)) (both (linked ids (Nat.div q 512))
    ((fun a b => both (neg (Nat.beq a b)) (Nat.ble 2 (size (Nat.land a b))))
      (witness (Nat.mod q 512)) (witness (Nat.div q 512))))) (idsOf 8 c))

theorem pairOK_sound (h17 : sevenFourNumber 17 = 21) {G : EighteenFamily} (norm : EighteenNormal G)
    {c q : Nat} (h : pairOK c q = true) : (Lrat.unpack 256 c).eval (assignment G) = true := by
  cases value : (Lrat.unpack 256 c).eval (assignment G) with
  | true => rfl
  | false =>
    exfalso
    obtain ⟨h0, h⟩ := both_iff.mp h
    have all := allNeg_sound G 8 c 256 (by decide) h0 value
    obtain ⟨la, h⟩ := both_iff.mp h
    obtain ⟨lb, h⟩ := both_iff.mp h
    obtain ⟨ne, many⟩ := both_iff.mp h
    obtain ⟨ma, sa⟩ := witness_mem norm all la
    obtain ⟨mb, sb⟩ := witness_mem norm all lb
    have lin := (degree_sequence_18_25 h17 norm.free norm.uniform norm.size).1 _ ma _ mb
      (fun e => differ sa sb ne e.symm)
    have inter : Nat.land (witness (Nat.mod q 512)) (witness (Nat.div q 512)) < 2^18 :=
      Nat.and_lt_two_pow _ sb
    rw [← points_and, card_size inter] at lin
    have := Nat.le_of_ble_eq_true many
    omega

/-- Four different triples on at most seven points. -/
noncomputable def quadOK (c q : Nat) : Bool :=
  both (allNeg 8 c) ((fun ids => both (linked ids (Nat.mod q 512))
    (both (linked ids (Nat.mod (Nat.div q 512) 512))
    (both (linked ids (Nat.mod (Nat.div q 262144) 512))
    (both (linked ids (Nat.div q 134217728))
    ((fun x y z w => both (neg (Nat.beq x y)) (both (neg (Nat.beq x z)) (both (neg (Nat.beq x w))
        (both (neg (Nat.beq y z)) (both (neg (Nat.beq y w)) (both (neg (Nat.beq z w))
        (Nat.ble (size (Nat.lor x (Nat.lor y (Nat.lor z w)))) 7))))))) (witness (Nat.mod q 512))
      (witness (Nat.mod (Nat.div q 512) 512)) (witness (Nat.mod (Nat.div q 262144) 512))
      (witness (Nat.div q 134217728))))))) (idsOf 8 c))

private theorem four_points (a b c d : Nat) :
    (({points 18 a, points 18 b, points 18 c, points 18 d} : EighteenFamily).biUnion id) =
      points 18 (Nat.lor a (Nat.lor b (Nat.lor c d))) := by
  simp only [Finset.biUnion_insert, Finset.singleton_biUnion, id, points_lor]

theorem quadOK_sound {G : EighteenFamily} (norm : EighteenNormal G) {c q : Nat}
    (h : quadOK c q = true) : (Lrat.unpack 256 c).eval (assignment G) = true := by
  cases value : (Lrat.unpack 256 c).eval (assignment G) with
  | true => rfl
  | false =>
    exfalso
    obtain ⟨h0, h⟩ := both_iff.mp h
    have all := allNeg_sound G 8 c 256 (by decide) h0 value
    obtain ⟨l1, h⟩ := both_iff.mp h
    obtain ⟨l2, h⟩ := both_iff.mp h
    obtain ⟨l3, h⟩ := both_iff.mp h
    obtain ⟨l4, h⟩ := both_iff.mp h
    obtain ⟨d12, h⟩ := both_iff.mp h
    obtain ⟨d13, h⟩ := both_iff.mp h
    obtain ⟨d14, h⟩ := both_iff.mp h
    obtain ⟨d23, h⟩ := both_iff.mp h
    obtain ⟨d24, h⟩ := both_iff.mp h
    obtain ⟨d34, few⟩ := both_iff.mp h
    obtain ⟨m1, s1⟩ := witness_mem norm all l1
    obtain ⟨m2, s2⟩ := witness_mem norm all l2
    obtain ⟨m3, s3⟩ := witness_mem norm all l3
    obtain ⟨m4, s4⟩ := witness_mem norm all l4
    have n12 := differ s1 s2 d12
    have n13 := differ s1 s3 d13
    have n14 := differ s1 s4 d14
    have n23 := differ s2 s3 d23
    have n24 := differ s2 s4 d24
    have n34 := differ s3 s4 d34
    let A : EighteenFamily := {points 18 (witness (Nat.mod q 512)),
      points 18 (witness (Nat.mod (Nat.div q 512) 512)),
      points 18 (witness (Nat.mod (Nat.div q 262144) 512)), points 18 (witness (Nat.div q 134217728))}
    have sub : A ⊆ G := by
      intro t ht
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl <;> assumption
    have card : A.card = 4 := by
      simp only [A]
      rw [Finset.card_insert_of_notMem (by simp [n12, n13, n14]),
        Finset.card_insert_of_notMem (by simp [n23, n24]),
        Finset.card_insert_of_notMem (by simp [n34]), Finset.card_singleton]
    have large := EighteenSearch.eight_points norm.free sub card
    have bound : Nat.lor (witness (Nat.mod q 512)) (Nat.lor (witness (Nat.mod (Nat.div q 512) 512))
        (Nat.lor (witness (Nat.mod (Nat.div q 262144) 512)) (witness (Nat.div q 134217728)))) < 2^18 :=
      Nat.or_lt_two_pow s1 (Nat.or_lt_two_pow s2 (Nat.or_lt_two_pow s3 s4))
    rw [four_points, card_size bound] at large
    have := Nat.le_of_ble_eq_true few
    omega

/-! ## All reasons -/

/-- The packed reason `r` proves the packed clause `c`. -/
noncomputable def ruleOK (c r : Nat) : Bool :=
  (fun tag q => Bool.rec (Bool.rec (Bool.rec false
    (incidentOK c q) (Nat.beq tag 0))
    (pairOK c q) (Nat.beq tag 1))
    (quadOK c q) (Nat.beq tag 2)) (Nat.mod r 4) (Nat.div r 4)

theorem ruleOK_sound (h17 : sevenFourNumber 17 = 21) {G : EighteenFamily} (norm : EighteenNormal G)
    {c r : Nat} (h : ruleOK c r = true) : (Lrat.unpack 256 c).eval (assignment G) = true := by
  unfold ruleOK at h
  simp only at h
  cases t2 : Nat.beq (Nat.mod r 4) 2 with
  | true => rw [t2] at h; exact quadOK_sound norm h
  | false =>
    rw [t2] at h
    cases t1 : Nat.beq (Nat.mod r 4) 1 with
    | true => rw [t1] at h; exact pairOK_sound h17 norm h
    | false =>
      rw [t1] at h
      cases t0 : Nat.beq (Nat.mod r 4) 0 with
      | true => rw [t0] at h; exact incidentOK_sound h17 norm h
      | false => rw [t0] at h; cases h

/-- The reason of clause number `i`. -/
noncomputable def ruleAt (i : Nat) : Bool :=
  ruleOK (Lrat.Tree.get EighteenCore.packed i) (Lrat.Tree.get ruleTab i)

check_upto rules_checked : ruleAt below 14653 chunk 1000

/-- Every normal family satisfies the core formula. -/
theorem satisfies (h17 : sevenFourNumber 17 = 21) {G : EighteenFamily} (norm : EighteenNormal G) :
    CNF.eval (assignment G) EighteenCore.formula = true := by
  apply List.all_eq_true.mpr
  intro c hc
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
  rw [Lrat.Tree.find_eq_get]
  exact ruleOK_sound h17 norm (rules_checked i (List.mem_range.mp hi))

/-- If the eighteen-point core is refuted and the maximum on seventeen points is 21, there is
no normal family of twenty-five triples. -/
theorem no_eighteen_normal (h17 : sevenFourNumber 17 = 21) (refuted : EighteenCore.Refuted)
    {G : EighteenFamily} (norm : EighteenNormal G) : False :=
  Bool.false_ne_true ((refuted (assignment G)).symm.trans (satisfies h17 norm))

end Erdos810.HallKernel.Eighteen

#print axioms Erdos810.HallKernel.Eighteen.no_eighteen_normal
