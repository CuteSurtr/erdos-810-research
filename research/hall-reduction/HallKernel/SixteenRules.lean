import HallKernel.Chunks
import HallKernel.SixteenCore
import HallKernel.SixteenSymmetry

/-! # Every clause of the sixteen-point core holds in a maximal normal family

Each DIMACS variable stands for a statement about a family `G` (`sixteen/atoms.txt`) and
each clause has a reason (`sixteen/rules.txt`): a cardinality step, a row total, a
lexicographic comparison under one of the fifteen permutations, or a set of triples that
cannot occur together. The kernel checks all 21,430 reasons on bit masks. -/

set_option autoImplicit false
namespace Erdos810.HallKernel.Sixteen

open TripleIncidence TripleCertificate SixteenSearch Std.Sat

/-! ## Tables -/

/-- The codes of the statements in `atoms.txt`: `4 b` is the constant `b`, `4 i + 1` says that
the option `i` is chosen, `4 (v + 16 (k + 8 n)) + 2` says that at least `k` of the first `n`
options at the point `v` are chosen, `4 (k + 16 n) + 3` says that the first `n` options agree
with their images under the permutation `k`. -/
def atomCodes (text : String) : Array Nat := (Lrat.numberLines text).map fun
  | [0] => 0
  | [1] => 4
  | [2, i] => 4 * i + 1
  | [3, v, n, k] => 4 * (v + 16 * (k + 8 * n)) + 2
  | [4, k, n] => 4 * (k + 16 * n) + 3
  | _ => 0

/-- The reasons in `rules.txt`, packed into one number each. -/
def ruleCodes (text : String) : Array Nat := (Lrat.numberLines text).map fun
  | [0, b] => 8 * b
  | [1, v, i, k, m] => 8 * (v + 16 * m + 64 * k + 512 * i) + 1
  | [2, v, b] => 8 * (v + 16 * b) + 2
  | [3, k, a, i, m] => 8 * (k + 16 * m + 64 * a + 32768 * i) + 3
  | 4 :: n :: xs => match xs.drop n with
    | [a, b] => 8 * (a + 512 * b) + 4
    | [a, b, c, d] => 8 * (a + 512 * (b + 512 * (c + 512 * d))) + 5
    | _ => 7
  | _ => 7

noncomputable def atomTab : Lrat.Tree := tree_of% (atomCodes (include_str "../sixteen/atoms.txt"))

noncomputable def ruleTab : Lrat.Tree := tree_of% (ruleCodes (include_str "../sixteen/rules.txt"))

/-- The number of options at each point. -/
def rowLengths : List Nat := [0, 45, 45, 45, 45, 66, 66, 66, 66, 63, 63, 63, 63, 87, 87, 87]

/-- The number of chosen options at each point. -/
def targets : List Nat := [0, 3, 3, 3, 3, 4, 4, 4, 4, 2, 2, 2, 2, 3, 3, 3]

noncomputable def rowTab : Lrat.Tree :=
  tree_of% ((Array.range 2048).map fun n => (row (n / 128))[n % 128]?.getD 0)

/-- The option number `i` at the point `v`. -/
noncomputable def rowAt (v i : Nat) : Nat := Lrat.Tree.get rowTab (Nat.add (Nat.mul 128 v) i)

private theorem rows_checked : ∀ v : Fin 16,
    (List.range 319).filter (fun i => (optTab.get i).testBit v.val) =
      (List.range (rowLengths.getD v.val 0)).map (rowAt v.val) := by decide +kernel

private theorem targets_checked : ∀ v : Fin 16, target v.val = targets.getD v.val 0 := by
  decide +kernel

private theorem masks_size : masks.size = 319 := by decide +kernel

theorem row_eq {v : Nat} (hv : v < 16) :
    row v = (List.range (rowLengths.getD v 0)).map (rowAt v) := by
  rw [← rows_checked ⟨v, hv⟩]
  unfold row
  rw [masks_size]
  apply List.filter_congr
  intro i hi
  rw [optTab_eq (List.mem_range.mp hi)]

theorem row_length {v : Nat} (hv : v < 16) : (row v).length = rowLengths.getD v 0 := by
  rw [row_eq hv, List.length_map, List.length_range]

theorem row_get {v i : Nat} (hv : v < 16) (hi : i < rowLengths.getD v 0) :
    (row v)[i]? = some (rowAt v i) := by
  rw [row_eq hv, List.getElem?_map, List.getElem?_range hi]
  rfl

/-! ## Statements -/

/-- The number of chosen options among the first `n` at the point `v`. -/
def tally (G : Family) (v n : Nat) : Nat := (((row v).take n).filter (chosen G)).length

/-- The truth value of a statement code. -/
noncomputable def value (G : Family) (c : Nat) : Bool :=
  open Classical in
  if c % 4 = 0 then decide (c / 4 = 1)
  else if c % 4 = 1 then chosen G (c / 4)
  else if c % 4 = 2 then decide (c / 4 / 16 % 8 ≤ tally G (c / 4 % 16) (c / 4 / 128))
  else decide (samePrefix G (c / 4 % 16) (c / 4 / 16))

noncomputable def sel (i : Nat) : Nat := Nat.add (Nat.mul 4 i) 1

noncomputable def thr (v n k : Nat) : Nat :=
  Bool.rec (Bool.rec
    (Nat.add (Nat.mul 4 (Nat.add v (Nat.mul 16 (Nat.add k (Nat.mul 8 n))))) 2)
    0 (Nat.beq n 0)) 4 (Nat.beq k 0)

noncomputable def pre (k n : Nat) : Nat := Nat.add (Nat.mul 4 (Nat.add k (Nat.mul 16 n))) 3

theorem value_sel (G : Family) (i : Nat) : value G (sel i) = chosen G i := by
  change value G (4 * i + 1) = _
  unfold value
  rw [if_neg (by omega), if_pos (by omega), show (4 * i + 1) / 4 = i by omega]

theorem value_thr (G : Family) {v n k : Nat} (hv : v < 16) (hk : k < 8) :
    value G (thr v n k) = decide (k ≤ tally G v n) := by
  unfold thr
  cases zk : Nat.beq k 0 with
  | true =>
    have : k = 0 := Nat.eq_of_beq_eq_true zk
    subst this
    simp [value]
  | false =>
    have hk0 : k ≠ 0 := fun h => by rw [h] at zk; cases zk
    cases zn : Nat.beq n 0 with
    | true =>
      have : n = 0 := Nat.eq_of_beq_eq_true zn
      subst this
      simp [value, tally, hk0]
    | false =>
      change value G (4 * (v + 16 * (k + 8 * n)) + 2) = _
      unfold value
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      rw [show (4 * (v + 16 * (k + 8 * n)) + 2) / 4 / 16 % 8 = k by omega,
        show (4 * (v + 16 * (k + 8 * n)) + 2) / 4 % 16 = v by omega,
        show (4 * (v + 16 * (k + 8 * n)) + 2) / 4 / 128 = n by omega]

open Classical in
theorem value_pre (G : Family) {k : Nat} (n : Nat) (hk : k < 16) :
    value G (pre k n) = decide (samePrefix G k n) := by
  change value G (4 * (k + 16 * n) + 3) = _
  unfold value
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  rw [show (4 * (k + 16 * n) + 3) / 4 % 16 = k by omega,
    show (4 * (k + 16 * n) + 3) / 4 / 16 = n by omega]

/-! ## Literals and clauses -/

noncomputable def posLit (c : Nat) : Nat := Nat.mul 2 c
noncomputable def negLit (c : Nat) : Nat := Nat.add (Nat.mul 2 c) 1

/-- The truth value of a literal `2 c` or `2 c + 1` over the statement code `c`. -/
noncomputable def litValue (G : Family) (e : Nat) : Bool := value G (e / 2) == (e % 2 == 0)

theorem litValue_posLit (G : Family) (c : Nat) : litValue G (posLit c) = value G c := by
  change (value G (2 * c / 2) == (2 * c % 2 == 0)) = _
  rw [show 2 * c / 2 = c by omega, show 2 * c % 2 = 0 by omega]
  simp

theorem litValue_negLit (G : Family) (c : Nat) : litValue G (negLit c) = !value G c := by
  change (value G ((2 * c + 1) / 2) == ((2 * c + 1) % 2 == 0)) = _
  rw [show (2 * c + 1) / 2 = c by omega, show (2 * c + 1) % 2 = 1 by omega]
  simp

/-- The assignment that a family gives to the DIMACS variables. -/
noncomputable def assignment (G : Family) (v : Nat) : Bool := value G (atomTab.get v)

/-- The literal over statement codes of a digit of a packed clause. -/
noncomputable def litOf (d : Nat) : Nat :=
  (fun l => Nat.add (Nat.mul 2 (Lrat.Tree.get atomTab (Nat.div l 2))) (Nat.mod l 2)) (Nat.sub d 1)

/-- The packed clause consists of the given literals, in this order. -/
noncomputable def matchLits (E : List Nat) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun c => Nat.beq c 0)
    (fun e _ ih c => Bool.rec (both (Nat.beq (litOf (Nat.mod c 65536)) e) (ih (Nat.div c 65536)))
      false (Nat.beq c 0)) E

theorem matchLits_sound (G : Family) (E : List Nat) : ∀ fuel c, E.length < fuel →
    matchLits E c = true → (Lrat.unpack fuel c).eval (assignment G) = E.any (litValue G) := by
  induction E with
  | nil =>
    intro fuel c hf h
    have zero : c = 0 := Nat.eq_of_beq_eq_true h
    cases fuel with
    | zero => omega
    | succ fuel => rw [zero]; rfl
  | cons e E ih =>
    intro fuel c hf h
    cases fuel with
    | zero => omega
    | succ fuel =>
      change Bool.rec (motive := fun _ => Bool) (both (Nat.beq (litOf (c % 65536)) e) (matchLits E (c / 65536)))
        false (Nat.beq c 0) = true at h
      cases zero : Nat.beq c 0 with
      | true => rw [zero] at h; cases h
      | false =>
        rw [zero] at h
        obtain ⟨head, tail⟩ := both_iff.mp h
        have nz : c ≠ 0 := fun h0 => by rw [h0] at zero; cases zero
        have he : litOf (c % 65536) = e := Nat.eq_of_beq_eq_true head
        have step := ih fuel (c / 65536) (by simpa using hf) tail
        unfold Lrat.unpack
        rw [if_neg nz, CNF.Clause.eval_cons, step, List.any_cons, ← he]
        congr 1
        change (assignment G ((c % 65536 - 1) / 2) == ((c % 65536 - 1) % 2 == 0)) =
          (value G ((2 * atomTab.get ((c % 65536 - 1) / 2) + (c % 65536 - 1) % 2) / 2) ==
            ((2 * atomTab.get ((c % 65536 - 1) / 2) + (c % 65536 - 1) % 2) % 2 == 0))
        have small : (c % 65536 - 1) % 2 < 2 := Nat.mod_lt _ (by decide)
        rw [show (2 * atomTab.get ((c % 65536 - 1) / 2) + (c % 65536 - 1) % 2) / 2 =
            atomTab.get ((c % 65536 - 1) / 2) by omega,
          show (2 * atomTab.get ((c % 65536 - 1) / 2) + (c % 65536 - 1) % 2) % 2 =
            (c % 65536 - 1) % 2 by omega]
        rfl

/-! ## Cardinality steps and row totals -/

theorem tally_succ (G : Family) {v i : Nat} (hv : v < 16) (hi : i < rowLengths.getD v 0) :
    tally G v (i + 1) = tally G v i + if chosen G (rowAt v i) = true then 1 else 0 := by
  have bound : i < (row v).length := by rw [row_length hv]; exact hi
  have at_i : (row v)[i] = rowAt v i := by
    have := row_get hv hi
    rw [List.getElem?_eq_getElem bound] at this
    exact Option.some.inj this
  have single (x : Nat) : ([x].filter (chosen G)).length = if chosen G x = true then 1 else 0 := by
    by_cases h : chosen G x = true
    · rw [List.filter_cons_of_pos h, if_pos h]; rfl
    · rw [List.filter_cons_of_neg h, if_neg h]; rfl
  unfold tally
  rw [List.take_succ_eq_append_getElem bound, List.filter_append, List.length_append, at_i, single]

noncomputable def stepLits (v mode k i : Nat) : List Nat :=
  Bool.rec (Bool.rec (Bool.rec
    [negLit (thr v (Nat.add i 1) (Nat.add k 1)), posLit (thr v i (Nat.add k 1)), posLit (thr v i k)]
    [negLit (thr v (Nat.add i 1) (Nat.add k 1)), posLit (thr v i (Nat.add k 1)), posLit (sel (rowAt v i))]
    (Nat.beq mode 2))
    [negLit (sel (rowAt v i)), negLit (thr v i k), posLit (thr v (Nat.add i 1) (Nat.add k 1))]
    (Nat.beq mode 1))
    [negLit (thr v i (Nat.add k 1)), posLit (thr v (Nat.add i 1) (Nat.add k 1))]
    (Nat.beq mode 0)

/-- The reason with payload `q = v + 16 mode + 64 k + 512 i`. -/
noncomputable def stepOK (c q : Nat) : Bool :=
  both (Nat.ble (Nat.add (Nat.div q 512) 1) (rowLengths.getD (Nat.mod q 16) 0))
    (both (Nat.ble (Nat.mod (Nat.div q 64) 8) 6)
      (matchLits (stepLits (Nat.mod q 16) (Nat.mod (Nat.div q 16) 4) (Nat.mod (Nat.div q 64) 8)
        (Nat.div q 512)) c))

theorem stepLits_true (G : Family) {v k i : Nat} (mode : Nat) (hv : v < 16) (hk : k ≤ 6)
    (hi : i < rowLengths.getD v 0) : (stepLits v mode k i).any (litValue G) = true := by
  have a := value_thr G (n := i) hv (show k + 1 < 8 by omega)
  have b := value_thr G (n := i) hv (show k < 8 by omega)
  have c := value_thr G (n := i + 1) hv (show k + 1 < 8 by omega)
  have x := value_sel G (rowAt v i)
  have succ := tally_succ G hv hi
  have a' : value G (thr v i (Nat.add k 1)) = decide (k + 1 ≤ tally G v i) := a
  have c' : value G (thr v (Nat.add i 1) (Nat.add k 1)) = decide (k + 1 ≤ tally G v (i + 1)) := c
  unfold stepLits
  rw [succ] at c'
  cases m0 : Nat.beq mode 0 with
  | true =>
    simp only [List.any_cons, List.any_nil, litValue_posLit, litValue_negLit, a', c']
    by_cases h : k + 1 ≤ tally G v i
    · simp [h, Nat.le_add_right_of_le h]
    · simp [h]
  | false =>
    cases m1 : Nat.beq mode 1 with
    | true =>
      simp only [List.any_cons, List.any_nil, litValue_posLit, litValue_negLit, b, c', x]
      by_cases hx : chosen G (rowAt v i) = true
      · by_cases h : k ≤ tally G v i
        · simp [hx, h]
        · simp [h]
      · simp [hx]
    | false =>
      cases m2 : Nat.beq mode 2 with
      | true =>
        simp only [List.any_cons, List.any_nil, litValue_posLit, litValue_negLit, a', c', x]
        by_cases hx : chosen G (rowAt v i) = true
        · simp [hx]
        · by_cases h : k + 1 ≤ tally G v i
          · simp [h]
          · simp [hx, h]
      | false =>
        simp only [List.any_cons, List.any_nil, litValue_posLit, litValue_negLit, a', b, c']
        by_cases h : k + 1 ≤ tally G v i
        · simp [h]
        · by_cases h' : k ≤ tally G v i
          · simp [h']
          · have : ¬ (k + 1 ≤ tally G v i + if chosen G (rowAt v i) = true then 1 else 0) := by
              split <;> omega
            simp [this]

theorem stepOK_sound (G : Family) {c q : Nat} (h : stepOK c q = true) :
    (Lrat.unpack 256 c).eval (assignment G) = true := by
  obtain ⟨h1, h⟩ := both_iff.mp h
  obtain ⟨h2, h3⟩ := both_iff.mp h
  have len : ∀ mode k i v, (stepLits v mode k i).length < 256 := by
    intro mode k i v
    unfold stepLits
    cases Nat.beq mode 0 <;> cases Nat.beq mode 1 <;> cases Nat.beq mode 2 <;> simp
  rw [matchLits_sound G _ 256 c (len _ _ _ _) h3]
  exact stepLits_true G _ (Nat.mod_lt _ (by decide)) (Nat.le_of_ble_eq_true h2)
    (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true h1))

noncomputable def finishLits (v upper : Nat) : List Nat :=
  Bool.rec [posLit (thr v (rowLengths.getD v 0) (targets.getD v 0))]
    [negLit (thr v (rowLengths.getD v 0) (Nat.add (targets.getD v 0) 1))] (Nat.beq upper 1)

/-- The reason with payload `q = v + 16 upper`. -/
noncomputable def finishOK (c q : Nat) : Bool :=
  matchLits (finishLits (Nat.mod q 16) (Nat.div q 16)) c

private theorem targets_small : ∀ v : Fin 16, targets.getD v.val 0 ≤ 4 := by decide

theorem finishLits_true {G : Family} (normal : SixteenNormal G) {v : Nat} (upper : Nat) (hv : v < 16) :
    (finishLits v upper).any (litValue G) = true := by
  have count := row_count normal ⟨v, hv⟩
  change ((row v).filter (chosen G)).length = target v at count
  rw [targets_checked ⟨v, hv⟩] at count
  have full : tally G v (rowLengths.getD v 0) = targets.getD v 0 := by
    unfold tally
    rw [← row_length hv, List.take_length]
    exact count
  have small := targets_small ⟨v, hv⟩
  simp only at small
  unfold finishLits
  cases Nat.beq upper 1 with
  | true =>
    have t := value_thr G (n := rowLengths.getD v 0) hv (show targets.getD v 0 + 1 < 8 by omega)
    have t' : value G (thr v (rowLengths.getD v 0) (Nat.add (targets.getD v 0) 1)) =
      decide (targets.getD v 0 + 1 ≤ tally G v (rowLengths.getD v 0)) := t
    simp only [List.any_cons, List.any_nil, litValue_negLit, t', full]
    simp
  | false =>
    have t := value_thr G (n := rowLengths.getD v 0) hv (show targets.getD v 0 < 8 by omega)
    simp only [List.any_cons, List.any_nil, litValue_posLit, t, full]
    simp

theorem finishOK_sound {G : Family} (normal : SixteenNormal G) {c q : Nat} (h : finishOK c q = true) :
    (Lrat.unpack 256 c).eval (assignment G) = true := by
  have len : (finishLits (Nat.mod q 16) (Nat.div q 16)).length < 256 := by
    unfold finishLits
    cases Nat.beq (Nat.div q 16) 1 <;> simp
  rw [matchLits_sound G _ 256 c len h]
  exact finishLits_true normal _ (Nat.mod_lt _ (by decide))

/-- A constant: the literal "true" or the negated literal "false". -/
noncomputable def constantOK (c q : Nat) : Bool :=
  Bool.rec (matchLits [negLit 0] c) (matchLits [posLit 4] c) (Nat.beq q 1)

theorem constantOK_sound (G : Family) {c q : Nat} (h : constantOK c q = true) :
    (Lrat.unpack 256 c).eval (assignment G) = true := by
  unfold constantOK at h
  cases t : Nat.beq q 1 with
  | true =>
    rw [t] at h
    rw [matchLits_sound G _ 256 c (by simp) h]
    simp [litValue_posLit, value]
  | false =>
    rw [t] at h
    rw [matchLits_sound G _ 256 c (by simp) h]
    simp [litValue_negLit, value]

end Erdos810.HallKernel.Sixteen
