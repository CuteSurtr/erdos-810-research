import Std.Sat.CNF.Basic

/-! # An LRAT checker that the kernel can run

A literal is coded by one number: `2 v` for the variable `v` and `2 v + 1` for its
negation. A clause is the number whose set bits are the codes of its literals, and a set of
falsified literals is a number of the same kind. One unit propagation is then a constant
number of operations on natural numbers, which the kernel does with its own integer
arithmetic.

The clauses and the hints are read from binary search trees (`Tree`). The recursion is
written with recursors so that the kernel needs few reduction steps. No native evaluation
is used: every run of the checker in this library is a proof by `Eq.refl true`. -/

set_option autoImplicit false
namespace Erdos810.HallKernel.Lrat

open Std.Sat

/-- A binary search tree with one number in each leaf. -/
inductive Tree
  | leaf (value : Nat)
  | node (pivot : Nat) (low high : Tree)

/-- Look up an index: indices below the pivot are in the low part. -/
noncomputable def Tree.get (t : Tree) (i : Nat) : Nat :=
  Tree.rec (motive := fun _ => Nat) (fun v => v)
    (fun p _ _ l h => Bool.rec l h (Nat.ble p i)) t

/-- The same function by pattern matching, for programs that print the formula. -/
def Tree.find : Tree → Nat → Nat
  | .leaf v, _ => v
  | .node p l h, i => if p ≤ i then h.find i else l.find i

theorem Tree.find_eq_get (t : Tree) (i : Nat) : t.find i = t.get i := by
  induction t with
  | leaf v => rfl
  | node p l h il ih =>
    unfold Tree.find
    change _ = Bool.rec (motive := fun _ => Nat) (l.get i) (h.get i) (Nat.ble p i)
    by_cases side : p ≤ i
    · rw [if_pos side, Nat.ble_eq_true_of_le side, ih]
    · rw [if_neg side, il]
      cases t : Nat.ble p i with
      | false => rfl
      | true => exact (side (Nat.le_of_ble_eq_true t)).elim

/-- The truth value of a literal code. -/
def litTrue (σ : Nat → Bool) (l : Nat) : Bool := σ (l / 2) == (l % 2 == 0)

/-- Some literal of the clause with this mask is true. -/
def Holds (σ : Nat → Bool) (mask : Nat) : Prop := ∃ l, mask.testBit l = true ∧ litTrue σ l = true

/-- The negated literal of a mask with one bit: bit `2 v` becomes bit `2 v + 1` and back.
Powers of two with an even exponent are one modulo three, the others are two. -/
noncomputable def flip (R : Nat) : Nat :=
  Bool.rec (Nat.div R 2) (Nat.mul R 2) (Nat.beq (Nat.mod R 3) 1)

/-- The chain of unit propagations given by the packed hints `h` (base `2^16`, the first
hint is the lowest digit). `F` is the mask of the literals known to be false. Every hint
must be smaller than `j`. The result is `true` if some hinted clause has no literal left.

Hints after a conflict are not read. A hint that is not a unit clause under `F` (and has a
literal left) and a hint `≥ j` make the result `false`. When the digits of `h` are used up,
the next hint is clause 0; this is harmless, since the checker is sound for every `h`. -/
noncomputable def run (db : Tree) (j : Nat) (fuel : Nat) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => false)
    (fun _ ih h F =>
      (fun k => Bool.rec
        ((fun M => (fun R => Bool.rec false
            (Bool.rec (ih (Nat.div h 65536) (Nat.lor F (flip R))) true (Nat.beq R 0))
            (Nat.beq (Nat.land R (Nat.sub R 1)) 0)) (Nat.xor M (Nat.land M F))) (Tree.get db k))
        false (Nat.ble j k)) (Nat.mod h 65536)) fuel

/-- One derived clause: its mask is `db.get j`, its hints are `hints.get j`. -/
noncomputable def step (db hints : Tree) (j : Nat) : Bool :=
  run db j 4096 (Tree.get hints j) (Tree.get db j)

/-- The derived clauses `j, j+1, ..., j+n-1`. -/
noncomputable def steps (db hints : Tree) (n : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun _ ih j => Bool.rec false (ih (Nat.add j 1)) (step db hints j)) n

theorem litTrue_flip (σ : Nat → Bool) (l : Nat) : litTrue σ (l ^^^ 1) = !litTrue σ l := by
  have half : (l ^^^ 1) / 2 = l / 2 := by
    have := Nat.xor_div_two (a := l) (b := 1)
    simpa using this
  have parity : (l ^^^ 1) % 2 = 1 - l % 2 := by
    have := Nat.xor_mod_two_eq_one (a := l) (b := 1)
    omega
  unfold litTrue
  rw [half, parity]
  have small : l % 2 = 0 ∨ l % 2 = 1 := by omega
  rcases small with h | h <;> rw [h] <;> cases σ (l / 2) <;> rfl

private theorem one_bit : ∀ R : Nat, R ≠ 0 → R &&& (R - 1) = 0 → ∃ l, R = 2 ^ l := by
  intro R
  induction R using Nat.strongRecOn with
  | _ R ih =>
    intro nz clear
    have even_or_odd : R % 2 = 0 ∨ R % 2 = 1 := by omega
    rcases even_or_odd with even | odd
    · have less : R / 2 < R := by omega
      have pos : R / 2 ≠ 0 := by omega
      have half : (R - 1) / 2 = R / 2 - 1 := by omega
      have step : R / 2 &&& (R / 2 - 1) = 0 := by
        have := congrArg (· / 2) clear
        simp only [Nat.and_div_two, Nat.zero_div] at this
        rw [half] at this
        exact this
      obtain ⟨l, hl⟩ := ih (R / 2) less pos step
      exact ⟨l + 1, by rw [Nat.pow_succ]; omega⟩
    · refine ⟨0, ?_⟩
      have small : R / 2 = 0 := by
        have half : (R - 1) / 2 = R / 2 := by omega
        have := congrArg (· / 2) clear
        simp only [Nat.and_div_two, Nat.zero_div, half, Nat.and_self] at this
        exact this
      simp
      omega

private theorem pow_mod_three (l : Nat) : 2 ^ (2 * l) % 3 = 1 ∧ 2 ^ (2 * l + 1) % 3 = 2 := by
  induction l with
  | zero => exact ⟨rfl, rfl⟩
  | succ l ih =>
    rw [show 2 * (l + 1) = 2 * l + 1 + 1 by omega, Nat.pow_succ, Nat.pow_succ]
    omega

private theorem flip_pow (l : Nat) : flip (2 ^ l) = 2 ^ (l ^^^ 1) := by
  have half : (l ^^^ 1) / 2 = l / 2 := by
    have := Nat.xor_div_two (a := l) (b := 1)
    simpa using this
  have parity : (l ^^^ 1) % 2 = 1 ↔ ¬ (l % 2 = 1 ↔ 1 % 2 = 1) := Nat.xor_mod_two_eq_one
  have cases_l : l = 2 * (l / 2) ∨ l = 2 * (l / 2) + 1 := by omega
  change Bool.rec (motive := fun _ => Nat) (2 ^ l / 2) (2 ^ l * 2) (Nat.beq (2 ^ l % 3) 1) = _
  rcases cases_l with even | odd
  · have target : l ^^^ 1 = l + 1 := by omega
    have one : 2 ^ l % 3 = 1 := by rw [even]; exact (pow_mod_three _).1
    rw [one, target, Nat.pow_succ]
    rfl
  · have target : l ^^^ 1 = l - 1 := by omega
    have two : 2 ^ l % 3 = 2 := by rw [odd]; exact (pow_mod_three _).2
    rw [two, target]
    change 2 ^ l / 2 = _
    have : 2 ^ l = 2 ^ (l - 1) * 2 := by
      rw [← Nat.pow_succ]; congr 1; omega
    omega

/-- Soundness of the propagation loop. -/
theorem run_sound {σ : Nat → Bool} {db : Tree} {j : Nat}
    (known : ∀ i, i < j → Holds σ (db.get i)) (fuel : Nat) :
    ∀ h F, (∀ l, F.testBit l = true → litTrue σ l = false) → run db j fuel h F = true → False := by
  induction fuel with
  | zero => intro h F _ bad; cases bad
  | succ fuel ih =>
    intro h F falsified test
    let k := Nat.mod h 65536
    let M := db.get k
    let R := M ^^^ (M &&& F)
    change Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) false
        (Bool.rec (motive := fun _ => Bool) (run db j fuel (h / 65536) (F ||| flip R)) true (Nat.beq R 0))
        (Nat.beq (R &&& (R - 1)) 0)) false (Nat.ble j k) = true at test
    cases early : Nat.ble j k with
    | true => rw [early] at test; cases test
    | false =>
      rw [early] at test
      have below : k < j := by
        rcases Nat.lt_or_ge k j with lt | ge
        · exact lt
        · rw [Nat.ble_eq_true_of_le ge] at early; cases early
      obtain ⟨x, inM, isTrue⟩ := known k below
      have notF : F.testBit x = false := by
        cases hF : F.testBit x with
        | false => rfl
        | true => rw [falsified x hF] at isTrue; cases isTrue
      have inR : R.testBit x = true := by
        show (M ^^^ (M &&& F)).testBit x = true
        rw [Nat.testBit_xor, Nat.testBit_and, show M.testBit x = true from inM, notF]
        rfl
      have nz : R ≠ 0 := by
        intro zero
        rw [zero, Nat.zero_testBit] at inR
        cases inR
      cases unit : Nat.beq (R &&& (R - 1)) 0 with
      | false => rw [unit] at test; cases test
      | true =>
        rw [unit] at test
        cases empty : Nat.beq R 0 with
        | true => exact nz (Nat.eq_of_beq_eq_true empty)
        | false =>
          rw [empty] at test
          obtain ⟨l, pow⟩ := one_bit R nz (Nat.eq_of_beq_eq_true unit)
          have same : l = x := by
            rw [pow, Nat.testBit_two_pow] at inR
            exact of_decide_eq_true inR
          refine ih (h / 65536) (F ||| flip R) ?_ test
          intro y hy
          rw [Nat.testBit_or, Bool.or_eq_true] at hy
          rcases hy with hy | hy
          · exact falsified y hy
          · rw [pow, flip_pow, Nat.testBit_two_pow] at hy
            have eq : l ^^^ 1 = y := of_decide_eq_true hy
            rw [← eq, litTrue_flip, same, isTrue]
            rfl

theorem step_sound {σ : Nat → Bool} {db hints : Tree} {j : Nat}
    (known : ∀ i, i < j → Holds σ (db.get i)) (test : step db hints j = true) :
    Holds σ (db.get j) := by
  refine Classical.byContradiction fun fails => ?_
  refine run_sound known 4096 (hints.get j) (db.get j) ?_ test
  intro l hl
  cases value : litTrue σ l with
  | false => rfl
  | true => exact (fails ⟨l, hl, value⟩).elim

theorem steps_sound {db hints : Tree} (n : Nat) : ∀ j, steps db hints n j = true →
    ∀ i, j ≤ i → i < j + n → step db hints i = true := by
  induction n with
  | zero => intro j _ i lo hi; omega
  | succ n ih =>
    intro j test i lo hi
    change Bool.rec (motive := fun _ => Bool) false (steps db hints n (j + 1)) (step db hints j) = true at test
    cases first : step db hints j with
    | false => rw [first] at test; cases test
    | true =>
      rw [first] at test
      rcases Nat.eq_or_lt_of_le lo with rfl | lt
      · exact first
      · exact ih (j + 1) test i lt (by omega)

/-- All derived clauses from `a` up to `b` (excluded) pass. -/
def Passed (db hints : Tree) (a b : Nat) : Prop := ∀ i, a ≤ i → i < b → step db hints i = true

theorem Passed.start (db hints : Tree) (a : Nat) : Passed db hints a a := by
  intro i lo hi; omega

theorem Passed.extend {db hints : Tree} {a b : Nat} (before : Passed db hints a b) (n : Nat)
    (more : steps db hints n b = true) : Passed db hints a (b + n) := by
  intro i lo hi
  rcases Nat.lt_or_ge i b with lt | ge
  · exact before i lo lt
  · exact steps_sound n b more i ge hi

/-- If the first `a` clauses hold, so do all clauses below `b`. -/
theorem Passed.sound {db hints : Tree} {a b : Nat} (passed : Passed db hints a b)
    {σ : Nat → Bool} (base : ∀ i, i < a → Holds σ (db.get i)) : ∀ i, i < b → Holds σ (db.get i) := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro hi
    rcases Nat.lt_or_ge i a with lt | ge
    · exact base i lt
    · exact step_sound (fun k hk => ih k hk (by omega)) (passed i ge hi)

theorem not_holds_zero (σ : Nat → Bool) : ¬ Holds σ 0 := by
  rintro ⟨l, hl, _⟩
  rw [Nat.zero_testBit] at hl
  cases hl

/-! ## Packed clauses and the formula -/

/-- A clause is stored as a number in base `2^16`; the digits are literal codes plus one,
in the order of the DIMACS line, and zero ends the clause. -/
def unpack : Nat → Nat → CNF.Clause Nat
  | 0, _ => []
  | fuel+1, c => if c = 0 then [] else
      ((c % 65536 - 1) / 2, (c % 65536 - 1) % 2 == 0) :: unpack fuel (c / 65536)

/-- The formula of the first `n` packed clauses. -/
def formula (packed : Tree) (n : Nat) : CNF Nat :=
  (List.range n).map (fun i => unpack 256 (packed.find i))

/-- The mask of a packed clause. -/
noncomputable def maskOf (fuel : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun _ ih c => Bool.rec (Nat.lor (Nat.pow 2 (Nat.sub (Nat.mod c 65536) 1)) (ih (Nat.div c 65536)))
      0 (Nat.beq c 0)) fuel

theorem holds_maskOf (σ : Nat → Bool) (fuel : Nat) : ∀ c,
    (unpack fuel c).eval σ = true → Holds σ (maskOf fuel c) := by
  induction fuel with
  | zero => intro c h; cases h
  | succ fuel ih =>
    intro c h
    unfold unpack at h
    change Holds σ (Bool.rec (motive := fun _ => Nat) (2 ^ (c % 65536 - 1) ||| maskOf fuel (c / 65536)) 0 (Nat.beq c 0))
    by_cases zero : c = 0
    · rw [if_pos zero] at h; cases h
    · rw [if_neg zero] at h
      have nz : Nat.beq c 0 = false := by
        cases t : Nat.beq c 0 with
        | false => rfl
        | true => exact (zero (Nat.eq_of_beq_eq_true t)).elim
      rw [nz]
      rw [CNF.Clause.eval_cons, Bool.or_eq_true] at h
      rcases h with h | h
      · refine ⟨c % 65536 - 1, ?_, ?_⟩
        · show (2 ^ (c % 65536 - 1) ||| maskOf fuel (c / 65536)).testBit _ = true
          rw [Nat.testBit_or, Nat.testBit_two_pow]
          simp
        · exact h
      · obtain ⟨l, hl, value⟩ := ih (c / 65536) h
        refine ⟨l, ?_, value⟩
        show (2 ^ (c % 65536 - 1) ||| maskOf fuel (c / 65536)).testBit l = true
        rw [Nat.testBit_or, hl, Bool.or_true]

/-- The stored masks are the masks of the packed clauses `j, ..., j+n-1`. -/
noncomputable def masksAgree (packed db : Tree) (n : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun _ ih j => Bool.rec false (ih (Nat.add j 1))
      (Nat.beq (maskOf 256 (Tree.get packed j)) (Tree.get db j))) n

theorem masksAgree_sound {packed db : Tree} (n : Nat) : ∀ j, masksAgree packed db n j = true →
    ∀ i, j ≤ i → i < j + n → maskOf 256 (packed.get i) = db.get i := by
  induction n with
  | zero => intro j _ i lo hi; omega
  | succ n ih =>
    intro j test i lo hi
    change Bool.rec (motive := fun _ => Bool) false (masksAgree packed db n (j + 1))
      (Nat.beq (maskOf 256 (packed.get j)) (db.get j)) = true at test
    cases first : Nat.beq (maskOf 256 (packed.get j)) (db.get j) with
    | false => rw [first] at test; cases test
    | true =>
      rw [first] at test
      rcases Nat.eq_or_lt_of_le lo with rfl | lt
      · exact Nat.eq_of_beq_eq_true first
      · exact ih (j + 1) test i lt (by omega)

/-- The masks of the clauses from `0` up to `b` agree. -/
def Agree (packed db : Tree) (b : Nat) : Prop := ∀ i, i < b → maskOf 256 (packed.get i) = db.get i

theorem Agree.start (packed db : Tree) : Agree packed db 0 := fun i hi => by omega

theorem Agree.extend {packed db : Tree} {b : Nat} (before : Agree packed db b) (n : Nat)
    (more : masksAgree packed db n b = true) : Agree packed db (b + n) := by
  intro i hi
  rcases Nat.lt_or_ge i b with lt | ge
  · exact before i lt
  · exact masksAgree_sound n b more i ge hi

/-- The refutation: the first `a` masks are the formula, every later clause passes, and the
clause `b` is empty. -/
theorem unsat {packed db hints : Tree} {a b : Nat} (agree : Agree packed db a)
    (passed : Passed db hints a (b + 1)) (empty : db.get b = 0) : (formula packed a).Unsat := by
  intro σ
  cases value : CNF.eval σ (formula packed a) with
  | false => rfl
  | true =>
    have base : ∀ i, i < a → Holds σ (db.get i) := by
      intro i hi
      rw [← agree i hi]
      apply holds_maskOf
      rw [← Tree.find_eq_get]
      exact List.all_eq_true.mp value _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
    have bad := passed.sound base b (Nat.lt_succ_self b)
    rw [empty] at bad
    exact (not_holds_zero σ bad).elim

end Erdos810.HallKernel.Lrat
