import HallKernel.SixteenRules

/-! # A refuted core excludes the normal form on sixteen points

The remaining two kinds of reasons (lexicographic comparisons and conflicting triples), the
kernel check of all 21,430 reasons, and the conclusion: if the core formula is
unsatisfiable, there is no normal family of nineteen triples on sixteen points. -/

set_option autoImplicit false
namespace Erdos810.HallKernel.Sixteen

open TripleIncidence TripleCertificate SixteenSearch Std.Sat

/-! ## Lexicographic comparisons -/

/-- The options from `a` up to `i` (excluded) are fixed by the permutation `k`. -/
noncomputable def skip (k a i : Nat) : Bool := allNext (fun j => Nat.beq (move k j) j) (Nat.sub i a) a

noncomputable def lexLits (k a i mode : Nat) : List Nat :=
  (fun rest => Bool.rec (negLit (pre k a) :: rest) rest (Nat.beq a 0))
    (Bool.rec (Bool.rec
      [negLit (sel i), negLit (sel (move k i)), posLit (pre k (Nat.add i 1))]
      [posLit (sel i), posLit (sel (move k i)), posLit (pre k (Nat.add i 1))]
      (Nat.beq mode 1))
      [posLit (sel i), negLit (sel (move k i))]
      (Nat.beq mode 0))

/-- The reason with payload `q = k + 16 mode + 64 a + 32768 i`. -/
noncomputable def lexOK (c q : Nat) : Bool :=
  both (Nat.ble (Nat.mod q 16) 14) (both (Nat.ble (Nat.div q 32768) 318)
    (both (skip (Nat.mod q 16) (Nat.mod (Nat.div q 64) 512) (Nat.div q 32768))
      (matchLits (lexLits (Nat.mod q 16) (Nat.mod (Nat.div q 64) 512) (Nat.div q 32768)
        (Nat.mod (Nat.div q 16) 4)) c)))

theorem lexLits_true {G : Family} (maximal : MaximalFamily G) {k a i : Nat} (mode : Nat)
    (hk : k < 15) (hi : i < 319) (skipped : ∀ j, a ≤ j → j < i → move k j = j) :
    (lexLits k a i mode).any (litValue G) = true := by
  classical
  have pa := value_pre G a (show k < 16 by omega)
  have pn := value_pre G (i + 1) (show k < 16 by omega)
  have pn' : value G (pre k (Nat.add i 1)) = decide (samePrefix G k (i + 1)) := pn
  have x := value_sel G i
  have y := value_sel G (move k i)
  by_cases before : samePrefix G k a
  · have atI : samePrefix G k i := by
      intro j hj
      by_cases early : j < a
      · exact before j early
      · rw [skipped j (by omega) hj]
    have order (on : chosen G (move k i) = true) : chosen G i = true :=
      maximal_bit_move maximal ⟨k, hk⟩ hi atI on
    have next (same : chosen G i = chosen G (move k i)) : samePrefix G k (i + 1) := by
      intro j hj
      rcases Nat.lt_or_ge j i with lt | ge
      · exact atI j lt
      · have : j = i := by omega
        rw [this]; exact same
    have tail : ((Bool.rec (Bool.rec
        [negLit (sel i), negLit (sel (move k i)), posLit (pre k (Nat.add i 1))]
        [posLit (sel i), posLit (sel (move k i)), posLit (pre k (Nat.add i 1))]
        (Nat.beq mode 1))
        [posLit (sel i), negLit (sel (move k i))]
        (Nat.beq mode 0) : List Nat)).any (litValue G) = true := by
      cases Nat.beq mode 0 with
      | true =>
        simp only [List.any_cons, List.any_nil, litValue_posLit, litValue_negLit, x, y]
        cases hy : chosen G (move k i) with
        | false => simp
        | true => simp [order hy]
      | false =>
        cases Nat.beq mode 1 with
        | true =>
          simp only [List.any_cons, List.any_nil, litValue_posLit, x, y, pn']
          cases hx : chosen G i with
          | true => simp
          | false =>
            cases hy : chosen G (move k i) with
            | true => simp
            | false => simp [next (hx.trans hy.symm)]
        | false =>
          simp only [List.any_cons, List.any_nil, litValue_posLit, litValue_negLit, x, y, pn']
          cases hx : chosen G i with
          | false => simp
          | true =>
            cases hy : chosen G (move k i) with
            | false => simp
            | true => simp [next (hx.trans hy.symm)]
    unfold lexLits
    cases Nat.beq a 0 with
    | true => exact tail
    | false =>
      change (negLit (pre k a) :: _).any (litValue G) = true
      rw [List.any_cons, tail, Bool.or_true]
  · have nz : Nat.beq a 0 = false := by
      cases t : Nat.beq a 0 with
      | false => rfl
      | true =>
        have : a = 0 := Nat.eq_of_beq_eq_true t
        subst this
        exact (before (fun j hj => absurd hj (Nat.not_lt_zero j))).elim
    unfold lexLits
    rw [nz]
    change (negLit (pre k a) :: _).any (litValue G) = true
    rw [List.any_cons, litValue_negLit, pa]
    simp [before]

theorem lexOK_sound {G : Family} (maximal : MaximalFamily G) {c q : Nat} (h : lexOK c q = true) :
    (Lrat.unpack 256 c).eval (assignment G) = true := by
  obtain ⟨h1, h⟩ := both_iff.mp h
  obtain ⟨h2, h⟩ := both_iff.mp h
  obtain ⟨h3, h4⟩ := both_iff.mp h
  have len : ∀ k a i mode, (lexLits k a i mode).length < 256 := by
    intro k a i mode
    unfold lexLits
    cases Nat.beq a 0 <;> cases Nat.beq mode 0 <;> cases Nat.beq mode 1 <;> simp
  rw [matchLits_sound G _ 256 c (len _ _ _ _) h4]
  refine lexLits_true maximal _ (Nat.lt_succ_of_le (Nat.le_of_ble_eq_true h1))
    (Nat.lt_succ_of_le (Nat.le_of_ble_eq_true h2)) ?_
  intro j lo hi
  have := allNext_sound _ _ h3 j lo (by change j < _ + (_ - _); omega)
  exact Nat.eq_of_beq_eq_true this

/-! ## Conflicting triples -/

private theorem atoms_checked :
    allNext (fun u => Nat.beq (Lrat.Tree.get atomTab u) (sel u)) 319 0 = true := by decide +kernel

theorem assignment_option (G : Family) {u : Nat} (hu : u < 319) : assignment G u = chosen G u := by
  have := allNext_sound 319 0 atoms_checked u (Nat.zero_le _) (by omega)
  unfold assignment
  rw [Nat.eq_of_beq_eq_true this, value_sel]

private theorem options_small :
    allNext (fun i => Nat.ble (Lrat.Tree.get optTab i) 65535) 319 0 = true := by decide +kernel

theorem optTab_small {i : Nat} (hi : i < 319) : optTab.get i < 2^16 := by
  have := allNext_sound 319 0 options_small i (Nat.zero_le _) (by omega)
  exact Nat.lt_succ_of_le (Nat.le_of_ble_eq_true this)

/-- The variables of a packed clause. -/
noncomputable def idsOf (fuel : Nat) : Nat → List Nat :=
  Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun _ ih c => Bool.rec (Nat.div (Nat.sub (Nat.mod c 65536) 1) 2 :: ih (Nat.div c 65536)) []
      (Nat.beq c 0)) fuel

/-- The packed clause has fewer than `fuel` literals, all of them negated options. -/
noncomputable def allNeg (fuel : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun _ => false)
    (fun _ ih c => Bool.rec (both (Nat.beq (Nat.mod (Nat.sub (Nat.mod c 65536) 1) 2) 1)
      (both (Nat.ble (Nat.div (Nat.sub (Nat.mod c 65536) 1) 2) 318) (ih (Nat.div c 65536)))) true
      (Nat.beq c 0)) fuel

theorem allNeg_sound (G : Family) (fuel : Nat) : ∀ c F, fuel ≤ F → allNeg fuel c = true →
    (Lrat.unpack F c).eval (assignment G) = false →
    ∀ u ∈ idsOf fuel c, u < 319 ∧ chosen G u = true := by
  induction fuel with
  | zero => intro c F _ h; cases h
  | succ fuel ih =>
    intro c F hF h fails u hu
    change Bool.rec (motive := fun _ => Bool) (both (Nat.beq ((c % 65536 - 1) % 2) 1)
      (both (Nat.ble ((c % 65536 - 1) / 2) 318) (allNeg fuel (c / 65536)))) true (Nat.beq c 0) = true at h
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
        have bound : (c % 65536 - 1) / 2 < 319 := Nat.lt_succ_of_le (Nat.le_of_ble_eq_true small)
        rcases List.mem_cons.mp hu with rfl | hu
        · refine ⟨bound, ?_⟩
          have first := fails.1
          simp only [sign, assignment_option G bound] at first
          simpa using first
        · exact ih (c / 65536) F (by omega) rest fails.2 u hu

/-- The mask of a witness label: the labels 0 to 3 are the arms, `i + 4` is the option `i`. -/
noncomputable def witness (j : Nat) : Nat :=
  Bool.rec (Lrat.Tree.get optTab (Nat.sub j 4))
    (Nat.add 1 (Nat.add (Nat.pow 2 (Nat.add j 1)) (Nat.pow 2 (Nat.add j 9)))) (Nat.ble j 3)

/-- The witness is an arm or one of the listed options. -/
noncomputable def linked (ids : List Nat) (j : Nat) : Bool :=
  either (Nat.ble j 3) (anyList (Nat.beq (Nat.sub j 4)) ids)

private theorem arm_points : ∀ j : Fin 4, points 16 (1 + (2^(j.val+1) + 2^(j.val+9))) =
    ({0,⟨j.val+1,by omega⟩,⟨9+j.val,by omega⟩} : Edge) := by decide +kernel

private theorem arm_small : ∀ j : Fin 4, 1 + (2^(j.val+1) + 2^(j.val+9)) < 2^16 := by decide

theorem witness_mem {G : Family} (normal : SixteenNormal G) {ids : List Nat}
    (all : ∀ u ∈ ids, u < 319 ∧ chosen G u = true) {j : Nat} (link : linked ids j = true) :
    points 16 (witness j) ∈ G ∧ witness j < 2^16 := by
  unfold witness
  cases side : Nat.ble j 3 with
  | true =>
    have small : j < 4 := Nat.lt_succ_of_le (Nat.le_of_ble_eq_true side)
    have eq := arm_points ⟨j, small⟩
    refine ⟨?_, arm_small ⟨j, small⟩⟩
    change points 16 (1 + (2^(j+1) + 2^(j+9))) ∈ G
    rw [eq]
    exact normal.arms ⟨j, small⟩
  | false =>
    unfold linked at link
    rw [side] at link
    rcases either_iff.mp link with bad | listed
    · cases bad
    · obtain ⟨u, hu, eq⟩ := anyList_sound listed
      have same : j - 4 = u := Nat.eq_of_beq_eq_true eq
      obtain ⟨bound, on⟩ := all u hu
      change points 16 (optTab.get (j - 4)) ∈ G ∧ optTab.get (j - 4) < 2^16
      rw [same]
      refine ⟨?_, optTab_small bound⟩
      rw [← edge_eq bound]
      exact of_decide_eq_true on

private theorem card_pop (m : Nat) : (points 16 m).card = pop 4 m := card_points_four 4 m

/-- Two different triples with two common points. -/
noncomputable def pairOK (c q : Nat) : Bool :=
  both (allNeg 8 c) ((fun ids => both (linked ids (Nat.mod q 512)) (both (linked ids (Nat.div q 512))
    ((fun a b => both (neg (Nat.beq a b)) (Nat.ble 2 (pop 4 (Nat.land a b))))
      (witness (Nat.mod q 512)) (witness (Nat.div q 512))))) (idsOf 8 c))

theorem pairOK_sound {G : Family} (normal : SixteenNormal G) {c q : Nat} (h : pairOK c q = true) :
    (Lrat.unpack 256 c).eval (assignment G) = true := by
  cases value : (Lrat.unpack 256 c).eval (assignment G) with
  | true => rfl
  | false =>
    exfalso
    obtain ⟨h0, h⟩ := both_iff.mp h
    have all := allNeg_sound G 8 c 256 (by decide) h0 value
    obtain ⟨la, h⟩ := both_iff.mp h
    obtain ⟨lb, h⟩ := both_iff.mp h
    obtain ⟨ne, many⟩ := both_iff.mp h
    obtain ⟨ma, sa⟩ := witness_mem normal all la
    obtain ⟨mb, sb⟩ := witness_mem normal all lb
    have diff : witness (Nat.mod q 512) ≠ witness (Nat.div q 512) := by
      intro eq
      have := neg_iff.mp ne
      rw [eq, Nat.beq_refl] at this
      cases this
    have lin := (degree_sequence_16_19 normal.free normal.uniform normal.size).1 _ ma _ mb
      (fun e => diff (points_injective sa sb e.symm))
    rw [← points_and, card_pop] at lin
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
        (Nat.ble (pop 4 (Nat.lor x (Nat.lor y (Nat.lor z w)))) 7))))))) (witness (Nat.mod q 512))
      (witness (Nat.mod (Nat.div q 512) 512)) (witness (Nat.mod (Nat.div q 262144) 512))
      (witness (Nat.div q 134217728))))))) (idsOf 8 c))

private theorem four_points (a b c d : Nat) :
    (({points 16 a, points 16 b, points 16 c, points 16 d} : Family).biUnion id) =
      points 16 (Nat.lor a (Nat.lor b (Nat.lor c d))) := by
  simp only [Finset.biUnion_insert, Finset.singleton_biUnion, id, points_lor]

theorem quadOK_sound {G : Family} (normal : SixteenNormal G) {c q : Nat} (h : quadOK c q = true) :
    (Lrat.unpack 256 c).eval (assignment G) = true := by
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
    obtain ⟨m1, s1⟩ := witness_mem normal all l1
    obtain ⟨m2, s2⟩ := witness_mem normal all l2
    obtain ⟨m3, s3⟩ := witness_mem normal all l3
    obtain ⟨m4, s4⟩ := witness_mem normal all l4
    have differ {x y : Nat} (hx : x < 2^16) (hy : y < 2^16) (hn : neg (Nat.beq x y) = true) :
        points 16 x ≠ points 16 y := by
      intro e
      have eq := points_injective hx hy e
      have := neg_iff.mp hn
      rw [eq, Nat.beq_refl] at this
      cases this
    have n12 := differ s1 s2 d12
    have n13 := differ s1 s3 d13
    have n14 := differ s1 s4 d14
    have n23 := differ s2 s3 d23
    have n24 := differ s2 s4 d24
    have n34 := differ s3 s4 d34
    let A : Family := {points 16 (witness (Nat.mod q 512)), points 16 (witness (Nat.mod (Nat.div q 512) 512)),
      points 16 (witness (Nat.mod (Nat.div q 262144) 512)), points 16 (witness (Nat.div q 134217728))}
    have sub : A ⊆ G := by
      intro t ht
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl <;> assumption
    have card : A.card = 4 := by
      simp only [A]
      rw [Finset.card_insert_of_notMem (by simp [n12, n13, n14]),
        Finset.card_insert_of_notMem (by simp [n23, n24]),
        Finset.card_insert_of_notMem (by simp [n34]), Finset.card_singleton]
    have large := eight_points normal.free sub card
    rw [four_points, card_pop] at large
    have := Nat.le_of_ble_eq_true few
    omega

/-! ## All reasons -/

/-- The packed reason `r` proves the packed clause `c`. -/
noncomputable def ruleOK (c r : Nat) : Bool :=
  (fun tag q => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec false
    (constantOK c q) (Nat.beq tag 0))
    (finishOK c q) (Nat.beq tag 2))
    (lexOK c q) (Nat.beq tag 3))
    (pairOK c q) (Nat.beq tag 4))
    (stepOK c q) (Nat.beq tag 1))
    (quadOK c q) (Nat.beq tag 5)) (Nat.mod r 8) (Nat.div r 8)

theorem ruleOK_sound {G : Family} (maximal : MaximalFamily G) {c r : Nat} (h : ruleOK c r = true) :
    (Lrat.unpack 256 c).eval (assignment G) = true := by
  unfold ruleOK at h
  simp only at h
  cases t5 : Nat.beq (Nat.mod r 8) 5 with
  | true => rw [t5] at h; exact quadOK_sound maximal.1 h
  | false =>
    rw [t5] at h
    cases t1 : Nat.beq (Nat.mod r 8) 1 with
    | true => rw [t1] at h; exact stepOK_sound G h
    | false =>
      rw [t1] at h
      cases t4 : Nat.beq (Nat.mod r 8) 4 with
      | true => rw [t4] at h; exact pairOK_sound maximal.1 h
      | false =>
        rw [t4] at h
        cases t3 : Nat.beq (Nat.mod r 8) 3 with
        | true => rw [t3] at h; exact lexOK_sound maximal h
        | false =>
          rw [t3] at h
          cases t2 : Nat.beq (Nat.mod r 8) 2 with
          | true => rw [t2] at h; exact finishOK_sound maximal.1 h
          | false =>
            rw [t2] at h
            cases t0 : Nat.beq (Nat.mod r 8) 0 with
            | true => rw [t0] at h; exact constantOK_sound G h
            | false => rw [t0] at h; cases h

/-- The reason of clause number `i`. -/
noncomputable def ruleAt (i : Nat) : Bool :=
  ruleOK (Lrat.Tree.get SixteenCore.packed i) (Lrat.Tree.get ruleTab i)

check_upto rules_checked : ruleAt below 21430 chunk 1000

/-- Every maximal normal family satisfies the core formula. -/
theorem satisfies {G : Family} (maximal : MaximalFamily G) :
    CNF.eval (assignment G) SixteenCore.formula = true := by
  apply List.all_eq_true.mpr
  intro c hc
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
  rw [Lrat.Tree.find_eq_get]
  exact ruleOK_sound maximal (rules_checked i (List.mem_range.mp hi))

/-- If the sixteen-point core is refuted, there is no normal family of nineteen triples. -/
theorem no_sixteen_normal (refuted : SixteenCore.Refuted) {G : Family} (normal : SixteenNormal G) :
    False := by
  obtain ⟨H, maximal⟩ := exists_maximal normal
  exact Bool.false_ne_true ((refuted (assignment H)).symm.trans (satisfies maximal))

end Erdos810.HallKernel.Sixteen

#print axioms Erdos810.HallKernel.Sixteen.no_sixteen_normal
