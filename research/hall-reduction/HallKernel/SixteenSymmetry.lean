import SixteenPointSymmetry
import HallKernel.SixteenOptions

/-! # The sixteen-point symmetries, checked by the kernel

The theorems `checked_moves` (private there) and `maximal_bit` of `SixteenPointSymmetry` use
native evaluation. Here they are proved by kernel evaluation of bit masks. The definitions
`permutation`, `moved`, `score`, `MaximalFamily`, `prefixEqual` and the theorem
`exists_maximal` are those of `SixteenPointSymmetry`. Most steps use the search tree `move`
in place of the array `moved`; `moved_eq` says that the entries are the same numbers. -/

set_option autoImplicit false
namespace Erdos810.HallKernel.Sixteen

open TripleIncidence TripleCertificate SixteenSearch

/-! ## Moving the bits of a mask -/

/-- Move bit `j` of the mask to the position `images[j]`. -/
noncomputable def moveMask (images : List Nat) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun a _ ih m => Nat.lor (Nat.mul (Nat.mod m 2) (Nat.pow 2 a)) (ih (Nat.div m 2))) images

theorem testBit_moveMask (images : List Nat) (i : Nat) : ∀ m,
    (moveMask images m).testBit i = true ↔ ∃ j, m.testBit j = true ∧ images[j]? = some i := by
  induction images with
  | nil =>
    intro m
    change (0 : Nat).testBit i = true ↔ _
    simp
  | cons a rest ih =>
    intro m
    change ((m % 2 * 2^a) ||| moveMask rest (m / 2)).testBit i = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih]
    have first : ((m % 2 * 2^a).testBit i = true) ↔ (m.testBit 0 = true ∧ a = i) := by
      rw [Nat.testBit_zero, decide_eq_true_eq]
      rcases Nat.mod_two_eq_zero_or_one m with h | h
      · simp [h]
      · simp [h, Nat.testBit_two_pow]
    rw [first]
    constructor
    · rintro (⟨bit, rfl⟩ | ⟨j, bit, at_j⟩)
      · exact ⟨0, bit, rfl⟩
      · exact ⟨j + 1, by rw [Nat.testBit_add_one]; exact bit, by simpa using at_j⟩
    · rintro ⟨j, bit, at_j⟩
      cases j with
      | zero => exact Or.inl ⟨bit, by simpa using at_j⟩
      | succ j => exact Or.inr ⟨j, by rw [← Nat.testBit_add_one]; exact bit, by simpa using at_j⟩

/-- The images of the sixteen points under a permutation. -/
def imagesOf (p : Equiv.Perm Point) : List Nat := (List.finRange 16).map (fun j => (p j).val)

theorem points_moveMask (p : Equiv.Perm Point) (m : Nat) :
    points 16 (moveMask (imagesOf p) m) = (points 16 m).map p.toEmbedding := by
  ext x
  rw [mem_points, testBit_moveMask, Finset.mem_map]
  constructor
  · rintro ⟨j, bit, at_j⟩
    unfold imagesOf at at_j
    rw [List.getElem?_map, Option.map_eq_some_iff] at at_j
    obtain ⟨y, hy, value⟩ := at_j
    obtain ⟨small, eq⟩ := List.getElem?_eq_some_iff.mp hy
    have yj : y.val = j := by
      rw [← eq]; simp
    refine ⟨y, ?_, Fin.ext value⟩
    rw [mem_points, yj]
    exact bit
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y.val, mem_points.mp hy, ?_⟩
    unfold imagesOf
    rw [List.getElem?_map, Option.map_eq_some_iff]
    refine ⟨y, ?_, rfl⟩
    rw [List.getElem?_eq_some_iff]
    exact ⟨by simp, by simp⟩

/-! ## The checked facts -/

/-- The images of the fifteen permutations, as numbers. -/
def images : List (List Nat) := [
  [0, 2, 1, 3, 4, 5, 6, 7, 8, 10, 9, 11, 12, 13, 14, 15],
  [0, 3, 2, 1, 4, 5, 6, 7, 8, 11, 10, 9, 12, 13, 14, 15],
  [0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 11, 10, 12, 13, 14, 15],
  [0, 4, 2, 3, 1, 5, 6, 7, 8, 12, 10, 11, 9, 13, 14, 15],
  [0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 12, 11, 10, 13, 14, 15],
  [0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 12, 11, 13, 14, 15],
  [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15],
  [0, 1, 2, 3, 4, 7, 6, 5, 8, 9, 10, 11, 12, 13, 14, 15],
  [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11, 12, 13, 14, 15],
  [0, 1, 2, 3, 4, 8, 6, 7, 5, 9, 10, 11, 12, 13, 14, 15],
  [0, 1, 2, 3, 4, 5, 8, 7, 6, 9, 10, 11, 12, 13, 14, 15],
  [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11, 12, 13, 14, 15],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 13, 15],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 14, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 14]]

private theorem images_eq : ∀ k : Fin 15, imagesOf (permutation k) = images.getD k.val [] := by
  decide +kernel

private theorem grades : ∀ k : Fin 15, ∀ v : Point, ((permutation k).symm v).val < 9 ↔ v.val < 9 := by
  decide +kernel

private theorem arms_move : ∀ k : Fin 15, ∀ a ∈ arms, moveMask (images.getD k.val []) a ∈ arms := by
  decide +kernel

/-- Entry `319 k + i` is the number of the option to which the permutation `k` moves the
option `i`. -/
noncomputable def moveTab : Lrat.Tree := tree_of% ((Array.range 4785).map fun n => moved (n / 319) (n % 319))

/-- The option to which the permutation `k` moves the option `i`. -/
noncomputable def move (k i : Nat) : Nat := Lrat.Tree.get moveTab (Nat.add (Nat.mul 319 k) i)

/-- The option `i` is moved to the option recorded in the table. -/
noncomputable def moveOK (img : List Nat) (k i : Nat) : Bool :=
  Bool.rec ((fun n => both (Nat.ble n 318)
      (Nat.beq (moveMask img (Lrat.Tree.get optTab i)) (Lrat.Tree.get optTab n))) (move k i))
    true (Nat.ble 319 i)

private theorem moves_checked :
    ∀ k : Fin 15, allFrom (moveOK (images.getD k.val []) k.val) 9 0 = true := by decide +kernel

theorem move_spec (k : Fin 15) {i : Nat} (hi : i < 319) :
    move k i < 319 ∧ moveMask (images.getD k.val []) (optTab.get i) = optTab.get (move k i) := by
  have one := allFrom_below (moves_checked k) (i := i) (by omega)
  have below : Nat.ble 319 i = false := by
    cases t : Nat.ble 319 i with
    | false => rfl
    | true => exact absurd (Nat.le_of_ble_eq_true t) (by omega)
  unfold moveOK at one
  simp only [below] at one
  have two := both_iff.mp one
  exact ⟨Nat.lt_succ_of_le (Nat.le_of_ble_eq_true two.1), Nat.eq_of_beq_eq_true two.2⟩

private theorem stable (k : Fin 15) : relabel (permutation k) fixed = fixed := by
  apply Finset.eq_of_subset_of_card_le
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp ht
    rw [fixed_eq] at hs
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
    change (points 16 a).map (permutation k).toEmbedding ∈ fixed
    rw [← points_moveMask, images_eq, fixed_eq]
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, arms_move k a ha, rfl⟩)
  · simp [relabel]

private theorem stable_symm (k : Fin 15) : relabel (permutation k).symm fixed = fixed := by
  have h := congrArg (relabel (permutation k).symm) (stable k)
  have back : relabel (permutation k).symm (relabel (permutation k) fixed) = fixed := by
    ext t
    simp only [relabel, Finset.mem_map, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply]
    constructor
    · rintro ⟨s, ⟨u, hu, rfl⟩, rfl⟩
      rw [Finset.map_map]
      simpa using hu
    · intro ht
      refine ⟨_, ⟨t, ht, rfl⟩, ?_⟩
      rw [Finset.map_map]
      simp
  exact h.symm.trans back

/-- Every permutation keeps the two degree classes and the prescribed arms, and moves the
options as recorded in `move`. -/
theorem checked_move : ∀ k : Fin 15,
    (∀ v : Point, ((permutation k).symm v).val < 9 ↔ v.val < 9) ∧
    relabel (permutation k).symm fixed = fixed ∧
    ∀ i : Fin 319, (edge i).map (permutation k).toEmbedding = edge (move k i) := by
  intro k
  refine ⟨grades k, stable_symm k, fun i => ?_⟩
  obtain ⟨small, eq⟩ := move_spec k i.isLt
  rw [edge_eq i.isLt, edge_eq small, ← points_moveMask, images_eq, eq]

theorem turn {G : Family} (normal : SixteenNormal G) (k : Fin 15) :
    SixteenNormal (relabel (permutation k).symm G) := by
  let p := (permutation k).symm
  obtain ⟨grades,stable,_⟩ := checked_move k
  refine ⟨free_relabel p normal.free,?_,by simpa [relabel] using normal.size,?_,?_⟩
  · intro t ht
    obtain ⟨s,hs,rfl⟩ := Finset.mem_map.mp ht
    change (s.map p.toEmbedding).card = 3
    simpa using normal.uniform s hs
  · intro v
    obtain ⟨x,rfl⟩ := p.surjective v
    rw [degree_relabel,normal.degrees]
    exact if_congr (grades x).symm rfl rfl
  · intro i
    have sub : relabel p fixed ⊆ relabel p G := Finset.map_subset_map.mpr (cover normal).1
    rw [show relabel p fixed = fixed from stable] at sub
    exact sub (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)

theorem chosen_turn (G : Family) (k : Fin 15) (i : Nat) (bound : i < 319) :
    chosen (relabel (permutation k).symm G) i = chosen G (move k i) := by
  let p := permutation k
  have movedEq := (checked_move k).2.2 ⟨i,bound⟩
  change (edge i).map p.toEmbedding = edge (move k i) at movedEq
  unfold chosen
  apply decide_eq_decide.mpr
  constructor
  · intro h
    obtain ⟨t,ht,eq⟩ := Finset.mem_map.mp h
    change t.map p.symm.toEmbedding = edge i at eq
    rw [← movedEq,← eq,Finset.map_map]
    simpa using ht
  · intro h
    refine Finset.mem_map.mpr ⟨_,h,?_⟩
    change (edge (move k i)).map p.symm.toEmbedding = edge i
    rw [← movedEq,Finset.map_map]
    simp

private theorem score_congr (n : Nat) (f g : Nat → Bool) (agree : ∀ j < n, f j = g j) :
    score n f = score n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [score,ih (fun j h ↦ agree j (by omega)),agree n (by omega)]

private theorem score_lt {n i : Nat} {f g : Nat → Bool} (hi : i < n)
    (agree : ∀ j < i, f j = g j) (f0 : f i = false) (g1 : g i = true) : score n f < score n g := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases last : i = n
    · subst i
      simp [score,score_congr n f g agree,f0,g1]
    · have strict := ih (by omega)
      simp only [score]
      split <;> split <;> omega

private theorem masks_size : masks.size = 319 := by decide +kernel

/-- The first `n` options agree with their images under the permutation `k`. -/
def samePrefix (G : Family) (k n : Nat) : Prop := ∀ i < n, chosen G i = chosen G (move k i)

/-- The first difference under a permutation is in favour of a maximal family. -/
theorem maximal_bit_move {G : Family} (maximal : MaximalFamily G) (k : Fin 15) {i : Nat}
    (hi : i < 319) (equal : samePrefix G k i) (on : chosen G (move k i) = true) :
    chosen G i = true := by
  by_contra! off
  have off' : chosen G i = false := by simpa using off
  let H := relabel (permutation k).symm G
  have agree (j) (hj : j < i) : chosen G j = chosen H j := by
    rw [chosen_turn G k j (by omega)]
    exact equal j hj
  have lit : chosen H i = true := (chosen_turn G k i hi).trans on
  have strict := score_lt (n := masks.size) (i := i) (by rw [masks_size]; exact hi) agree off' lit
  exact (not_lt_of_ge (maximal.2 H (turn maximal.1 k))) strict

/-! ## The statements of `SixteenPointSymmetry` -/

private theorem moved_table : ∀ k : Fin 15, ∃ A : Array Nat,
    (∀ i, moved k.val i = (A[i]?).getD i) ∧ A.toList = (List.range 319).map (move k.val) := by
  intro k
  refine ⟨_, fun i => rfl, ?_⟩
  revert k
  decide +kernel

/-- The search tree has the entries of the array. -/
theorem moved_eq (k : Fin 15) {i : Nat} (hi : i < 319) : moved k.val i = move k.val i := by
  obtain ⟨A, eq, list⟩ := moved_table k
  rw [eq]
  have : A[i]? = some (move k.val i) := by
    rw [← Array.getElem?_toList, list, List.getElem?_map, List.getElem?_range hi]
    rfl
  rw [this]
  rfl

theorem prefixEqual_iff (G : Family) (k : Fin 15) {n : Nat} (hn : n ≤ 319) :
    prefixEqual G k n = true ↔ samePrefix G k n := by
  unfold prefixEqual samePrefix
  rw [List.all_eq_true]
  constructor
  · intro h i hi
    have := beq_iff_eq.mp (h i (List.mem_range.mpr hi))
    rwa [moved_eq k (by omega)] at this
  · intro h i hi
    have hi := List.mem_range.mp hi
    rw [moved_eq k (by omega)]
    exact beq_iff_eq.mpr (h i hi)

/-- Same statement as the private theorem `SixteenSearch.checked_moves`. -/
theorem checked_moves : ∀ k : Fin 15,
    (∀ v : Point, ((permutation k).symm v).val < 9 ↔ v.val < 9) ∧
    relabel (permutation k).symm fixed = fixed ∧
    ∀ i : Fin 319, (edge i).map (permutation k).toEmbedding = edge (moved k i) := by
  intro k
  obtain ⟨first, second, third⟩ := checked_move k
  refine ⟨first, second, fun i => ?_⟩
  rw [third i, moved_eq k i.isLt]

/-- Same statement as `SixteenSearch.maximal_bit`. -/
theorem maximal_bit {G : Family} (maximal : MaximalFamily G) (k : Fin 15) {i : Nat}
    (hi : i < 319) (equal : prefixEqual G k i = true) (on : chosen G (moved k i) = true) :
    chosen G i = true := by
  rw [moved_eq k hi] at on
  exact maximal_bit_move maximal k hi ((prefixEqual_iff G k hi.le).mp equal) on

end Erdos810.HallKernel.Sixteen

#print axioms Erdos810.HallKernel.Sixteen.checked_moves
#print axioms Erdos810.HallKernel.Sixteen.maximal_bit
