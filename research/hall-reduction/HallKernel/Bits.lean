import TripleCertificate

/-! # Bit mask arithmetic that the kernel evaluates quickly

Points of a block are the set bits of a natural number, as in `TripleCertificate.points`.
The functions below call `Nat.land`, `Nat.lor`, `Nat.shiftRight`, ... directly, because the
kernel reduces these on literals with its own integer arithmetic. The recursions are
written with `Nat.rec` and `Bool.rec`, so that each step is one iota reduction. Nothing in
this file uses native evaluation. -/

set_option autoImplicit false
namespace Erdos810.HallKernel

open TripleCertificate

/-! ## Bounded quantifiers -/

/-- `f` holds on `[b, b + 2^k)`. Halving keeps the recursion shallow. -/
noncomputable def allFrom (f : Nat → Bool) (k : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) f
    (fun j ih b => Bool.rec false (ih (Nat.add b (Nat.pow 2 j))) (ih b)) k

theorem allFrom_sound (f : Nat → Bool) (k : Nat) : ∀ b, allFrom f k b = true →
    ∀ i, b ≤ i → i < b + 2^k → f i = true := by
  induction k with
  | zero =>
    intro b h i lo hi
    have : i = b := by omega
    subst this
    exact h
  | succ k ih =>
    intro b h i lo hi
    change Bool.rec (motive := fun _ => Bool) false (allFrom f k (b + 2^k)) (allFrom f k b) = true at h
    cases first : allFrom f k b with
    | false => rw [first] at h; cases h
    | true =>
      rw [first] at h
      by_cases side : i < b + 2^k
      · exact ih b first i lo side
      · exact ih (b + 2^k) h i (by omega) (by rw [pow_succ] at hi; omega)

theorem allFrom_below {f : Nat → Bool} {k : Nat} (h : allFrom f k 0 = true) {i : Nat}
    (hi : i < 2^k) : f i = true :=
  allFrom_sound f k 0 h i (Nat.zero_le _) (by simpa using hi)

/-- `f` holds on every member of a list. -/
noncomputable def allList {α : Type} (f : α → Bool) (l : List α) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun a _ ih => Bool.rec false ih (f a)) l

theorem allList_sound {α : Type} {f : α → Bool} {l : List α} (h : allList f l = true) :
    ∀ a ∈ l, f a = true := by
  induction l with
  | nil => intro a ha; cases ha
  | cons x xs ih =>
    change Bool.rec (motive := fun _ => Bool) false (allList f xs) (f x) = true at h
    cases first : f x with
    | false => rw [first] at h; cases h
    | true =>
      rw [first] at h
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact first
      · exact ih h a ha

theorem allList_iff {α : Type} {f : α → Bool} {l : List α} :
    allList f l = true ↔ ∀ a ∈ l, f a = true := by
  refine ⟨allList_sound, fun h => ?_⟩
  induction l with
  | nil => rfl
  | cons x xs ih =>
    change Bool.rec (motive := fun _ => Bool) false (allList f xs) (f x) = true
    rw [h x (List.mem_cons_self ..)]
    exact ih (fun a ha => h a (List.mem_cons_of_mem _ ha))

/-- `f` holds on some member of a list. -/
noncomputable def anyList {α : Type} (f : α → Bool) (l : List α) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun a _ ih => Bool.rec ih true (f a)) l

theorem anyList_sound {α : Type} {f : α → Bool} {l : List α} (h : anyList f l = true) :
    ∃ a ∈ l, f a = true := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    change Bool.rec (motive := fun _ => Bool) (anyList f xs) true (f x) = true at h
    cases first : f x with
    | true => exact ⟨x, List.mem_cons_self .., first⟩
    | false =>
      rw [first] at h
      obtain ⟨a, ha, hf⟩ := ih h
      exact ⟨a, List.mem_cons_of_mem _ ha, hf⟩

/-- Conjunction as one recursor step. -/
noncomputable def both (a b : Bool) : Bool := Bool.rec false b a

theorem both_iff {a b : Bool} : both a b = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> simp [both]

noncomputable def either (a b : Bool) : Bool := Bool.rec b true a

theorem either_iff {a b : Bool} : either a b = true ↔ a = true ∨ b = true := by
  cases a <;> cases b <;> simp [either]

noncomputable def neg (a : Bool) : Bool := Bool.rec true false a

theorem neg_iff {a : Bool} : neg a = true ↔ a = false := by cases a <;> simp [neg]

/-! ## Counting bits -/

/-- The hexadecimal digit in position `i` of the constant is the number of set bits of `i`. -/
def nibble (m : Nat) : Nat :=
  Nat.mod (Nat.shiftRight 0x4332322132212110 (Nat.mul 4 (Nat.mod m 16))) 16

/-- The number of set bits among the lowest `4 k` bits. -/
noncomputable def pop (k : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun _ ih m => Nat.add (nibble m) (ih (Nat.div m 16))) k

theorem pop_zero (m : Nat) : pop 0 m = 0 := rfl
theorem pop_succ (k m : Nat) : pop (k+1) m = nibble m + pop k (m / 16) := rfl

private theorem bitCount_zero (m : Nat) : bitCount 0 m = 0 := rfl

private theorem bitCount_succ (n m : Nat) :
    bitCount (n + 1) m = (if m.testBit 0 then 1 else 0) + bitCount n (m / 2) := by
  unfold bitCount
  rw [List.finRange_succ]
  simp only [List.filter_cons, List.filter_map, Function.comp_def, Fin.val_zero, Fin.val_succ,
    Nat.testBit_succ]
  split <;> simp_all [Nat.add_comm]

private theorem bitCount_four_more (n m : Nat) :
    bitCount (n + 4) m = bitCount 4 m + bitCount n (m / 16) := by
  change bitCount (n + 1 + 1 + 1 + 1) m = bitCount (0 + 1 + 1 + 1 + 1) m + _
  simp only [bitCount_succ, Nat.div_div_eq_div_mul, Nat.reduceMul, bitCount_zero,
    Nat.zero_add, Nat.add_assoc]

private theorem bitCount_four (m : Nat) : bitCount 4 m = nibble m := by
  have table : ∀ i : Fin 16, nibble i.val = bitCount 4 i.val := by decide +kernel
  have eq : points 4 (m % 2 ^ 4) = points 4 m := by
    ext i
    simp only [points, Finset.mem_filter, Finset.mem_univ, true_and, Nat.testBit_mod_two_pow,
      decide_eq_true i.isLt, Bool.true_and]
  have low : nibble (m % 16) = nibble m := by
    show Nat.mod (Nat.shiftRight _ (Nat.mul 4 (Nat.mod (m % 16) 16))) 16 = _
    rw [show Nat.mod (m % 16) 16 = Nat.mod m 16 from Nat.mod_mod m 16]
    rfl
  calc
    bitCount 4 m = bitCount 4 (m % 16) := by simpa only [bitCount_eq] using (congrArg Finset.card eq).symm
    _ = nibble (m % 16) := (table ⟨_, Nat.mod_lt _ (by decide)⟩).symm
    _ = nibble m := low

theorem pop_eq (k : Nat) : ∀ m, pop k m = bitCount (4*k) m := by
  induction k with
  | zero => intro m; rfl
  | succ k ih =>
    intro m
    rw [pop_succ, ih, show 4*(k+1) = 4*k+4 by omega, bitCount_four_more, bitCount_four]

/-! ## Masks and point sets -/

theorem mem_points {n m : Nat} {i : Fin n} : i ∈ points n m ↔ m.testBit i.val = true := by
  simp [points]

theorem points_and (n a b : Nat) : points n (Nat.land a b) = points n a ∩ points n b := by
  ext i
  change _ ∈ points n (a &&& b) ↔ _
  simp [points, Nat.testBit_and]

theorem points_lor (n a b : Nat) : points n (Nat.lor a b) = points n a ∪ points n b :=
  points_or n a b

theorem card_points_four (k m : Nat) : (points (4*k) m).card = pop k m := by
  rw [pop_eq, bitCount_eq]

/-- On masks below `2^n` the point set determines the mask. -/
theorem points_injective {n a b : Nat} (ha : a < 2^n) (hb : b < 2^n)
    (h : points n a = points n b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases small : i < n
  · have := Finset.ext_iff.mp h ⟨i, small⟩
    rw [mem_points, mem_points] at this
    exact Bool.eq_iff_iff.mpr this
  · rw [Nat.testBit_lt_two_pow (ha.trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.testBit_lt_two_pow (hb.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]

/-- Every set of points has a mask. -/
theorem exists_mask {n : Nat} (t : Finset (Fin n)) : ∃ m, m < 2^n ∧ points n m = t := by
  let f : Fin (2^n) → Finset (Fin n) := fun m => points n m.val
  have inj : Function.Injective f := fun a b h => Fin.ext (points_injective a.isLt b.isLt h)
  have card : Fintype.card (Fin (2^n)) = Fintype.card (Finset (Fin n)) := by
    rw [Fintype.card_fin, Fintype.card_finset, Fintype.card_fin]
  obtain ⟨m, hm⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj, card⟩).2 t
  exact ⟨m.val, m.isLt, hm⟩

end Erdos810.HallKernel
