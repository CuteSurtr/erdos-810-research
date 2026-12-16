/-
# Affine Rainbow-C4 Colorings: Algebraic Characterization, Encoder Soundness,
# Symmetry Group, Torus Square Equivalence, and Counting Bound

Pure Lean 4.24.0 formalization (zero external dependencies, zero `sorry`,
zero `native_decide`, standard axioms only).

Proves:
1. `BipartiteColoring.allC4Rainbow_iff_opposite`: For proper bipartite colorings,
   every C4 is rainbow iff opposite edges of every C4 have distinct colors.
2. `BipartiteColoring.pair_inequality`: For any proper rainbow-C4 bipartite graph
   and distinct rows x₁ ≠ x₂,
     sharedColors x₁ x₂ + 2 * commonCols x₁ x₂ ≤ rowDeg x₁ + rowDeg x₂.
3. `BipartiteColoring.global_counting_bound`: Summing the pair inequality over all
   ordered pairs x₁ ≠ x₂ gives
     ∑_a |E_a| * (|E_a| - 1) + 2 * ∑_y deg(y) * (deg(y) - 1) ≤ 2 * (m - 1) * |E|.
4. `AffineConfig.toBipartite_isProper`: Over a prime field F_p, every simple
   affine partial-map coloring (x ↦ a*x + β(a)) is automatically proper.
5. `AffineConfig.rainbow_iff_four_clause`: Exact soundness and completeness of
   the 4-literal SAT/CP-SAT encoding (for every slope a ≠ 0 and x₁ ≠ x₂,
   not all four of (a, x₁), (a, x₂), W(x₂, a*x₁+β(a)), W(x₁, a*x₂+β(a)) hold).
6. `AffineConfig.symmetry_preserves_valid`: Exact soundness of the affine
   symmetry action (x, y) ↦ (u*x + v, s*y + t), a ↦ (s/u)*a, preserving
   simplicity, rainbow-C4 validity, and exact edge count.
7. `betaZero_origin_isolated` and `betaZero_iff_torusSquareFree`:
   Exact equivalence between β ≡ 0 affine rainbow-C4 colorings on nonzero
   rows/columns and axis-parallel square-free subsets of the torus (Z/(p-1)Z)²,
   plus isolation of the origin edge (0, 0).
-/

namespace Erdos810Affine

/-! ## Section 1: Pure Lean 4 List & Finite Counting Helpers -/

theorem mem_finRange {n : Nat} (i : Fin n) : i ∈ List.finRange n := by
  rw [List.mem_iff_getElem]
  exact ⟨i.val, by simp [List.length_finRange], by simp⟩

theorem nodup_map_of_injOn {α β : Type} {f : α → β} {l : List α}
    (hnd : l.Nodup) (hinj : ∀ a₁ ∈ l, ∀ a₂ ∈ l, f a₁ = f a₂ → a₁ = a₂) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2 (fun x hx y hy h => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) h)⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨b, hb, hfb⟩
    have hab : b = a := hinj b (List.mem_cons_of_mem a hb) a (List.mem_cons_self ..) hfb
    exact hnd.1 (hab ▸ hb)

theorem nodup_finRange (n : Nat) : (List.finRange n).Nodup := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ, List.nodup_cons]
    refine ⟨?_, nodup_map_of_injOn ih (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; simp [Fin.succ] at this; exact this))⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨k, _, hk⟩
    exact Fin.succ_ne_zero k hk

/-- Count elements of `Fin n` satisfying a boolean predicate. -/
def countFin (n : Nat) (P : Fin n → Bool) : Nat :=
  (List.finRange n).countP P

/-- Sum of a `Nat`-valued function over `Fin n`. -/
def sumFin (n : Nat) (f : Fin n → Nat) : Nat :=
  ((List.finRange n).map f).sum

theorem sumFin_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    sumFin n f = sumFin n g := by
  unfold sumFin
  congr 1
  exact List.map_congr_left (fun i _ => h i)

theorem list_countP_and_add_and_not {α : Type} (l : List α) (p q : α → Bool) :
    l.countP (fun x => p x && q x) + l.countP (fun x => p x && !q x) = l.countP p := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.countP_cons]
    cases p a <;> cases q a <;> simp <;> omega

theorem list_sum_map_le {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

theorem list_sum_map_add {α : Type} (l : List α) (f g : α → Nat) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

theorem list_sum_map_mul_left {α : Type} (l : List α) (c : Nat) (f : α → Nat) :
    (l.map (fun x => c * f x)).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

theorem list_sum_map_swap {α β : Type} (la : List α) (lb : List β) (f : α → β → Nat) :
    (la.map (fun a => (lb.map (fun b => f a b)).sum)).sum =
    (lb.map (fun b => (la.map (fun a => f a b)).sum)).sum := by
  induction la with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    induction lb with
    | nil => simp
    | cons b tb ihb =>
      simp only [List.map_cons, List.sum_cons]
      rw [← ihb]; simp
  | cons a ta iha =>
    simp only [List.map_cons, List.sum_cons, iha]
    rw [← list_sum_map_add]

theorem list_countP_eq_sum_ite {α : Type} (l : List α) (p : α → Bool) :
    l.countP p = (l.map (fun x => if p x then 1 else 0)).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.countP_cons, List.map_cons, List.sum_cons, ih]
    cases p a <;> simp <;> omega

/-- Pigeonhole / injection inequality for `countP` on nodup lists. -/
theorem countP_le_of_inj {α β : Type} [DecidableEq β]
    (la : List α) (lb : List β)
    (pa : α → Bool) (pb : β → Bool)
    (hnodup_a : la.Nodup)
    (f : α → β)
    (hmem : ∀ a ∈ la, pa a = true → f a ∈ lb)
    (hpb : ∀ a ∈ la, pa a = true → pb (f a) = true)
    (hinj : ∀ a₁ ∈ la, ∀ a₂ ∈ la, pa a₁ = true → pa a₂ = true → f a₁ = f a₂ → a₁ = a₂) :
    la.countP pa ≤ lb.countP pb := by
  have hsub : ∀ b ∈ (la.filter pa).map f, b ∈ lb.filter pb := by
    intro b hb
    rw [List.mem_map] at hb
    rcases hb with ⟨a, ha, rfl⟩
    rw [List.mem_filter] at ha ⊢
    exact ⟨hmem a ha.1 ha.2, hpb a ha.1 ha.2⟩
  have hnd_img : ((la.filter pa).map f).Nodup := by
    apply nodup_map_of_injOn (hnodup_a.filter pa)
    intro a₁ ha₁ a₂ ha₂ heq
    rw [List.mem_filter] at ha₁ ha₂
    exact hinj a₁ ha₁.1 a₂ ha₂.1 ha₁.2 ha₂.2 heq
  have hle : ((la.filter pa).map f).length ≤ (lb.filter pb).length := by
    generalize hm : (la.filter pa).map f = xs at hsub hnd_img
    generalize hys : lb.filter pb = ys at hsub
    clear hm hys la lb f pa pb hnodup_a hmem hpb hinj
    induction xs generalizing ys with
    | nil => simp
    | cons x xs ih =>
      rw [List.nodup_cons] at hnd_img
      have hx_in : x ∈ ys := hsub x (List.mem_cons_self ..)
      have hxs_sub : ∀ b ∈ xs, b ∈ ys.erase x := by
        intro b hb
        have hby : b ∈ ys := hsub b (List.mem_cons_of_mem x hb)
        have hne : b ≠ x := fun h => hnd_img.1 (h ▸ hb)
        exact (List.mem_erase_of_ne hne).mpr hby
      have hrec := ih hnd_img.2 (ys.erase x) hxs_sub
      have herase : (ys.erase x).length + 1 = ys.length := by
        have h := List.length_erase_of_mem hx_in
        have hpos : 0 < ys.length := List.length_pos_of_mem hx_in
        omega
      simp only [List.length_cons]
      omega
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
  simpa [List.length_map] using hle

theorem countFin_eq_sumFin (n : Nat) (P : Fin n → Bool) :
    countFin n P = sumFin n (fun i => if P i then 1 else 0) :=
  list_countP_eq_sum_ite (List.finRange n) P

theorem sumFin_add (n : Nat) (f g : Fin n → Nat) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g :=
  list_sum_map_add (List.finRange n) f g

theorem sumFin_le (n : Nat) (f g : Fin n → Nat) (h : ∀ i, f i ≤ g i) :
    sumFin n f ≤ sumFin n g :=
  list_sum_map_le (List.finRange n) f g (fun i _ => h i)

theorem sumFin_mul_left (n : Nat) (c : Nat) (f : Fin n → Nat) :
    sumFin n (fun i => c * f i) = c * sumFin n f :=
  list_sum_map_mul_left (List.finRange n) c f

theorem sumFin_swap (m n : Nat) (f : Fin m → Fin n → Nat) :
    sumFin m (fun i => sumFin n (fun j => f i j)) =
    sumFin n (fun j => sumFin m (fun i => f i j)) :=
  list_sum_map_swap (List.finRange m) (List.finRange n) f

theorem sumFin_const (n : Nat) (c : Nat) :
    sumFin n (fun _ => c) = n * c := by
  unfold sumFin
  have : ∀ (l : List (Fin n)), (l.map (fun _ => c)).sum = l.length * c := by
    intro l
    induction l with
    | nil => simp
    | cons _ tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.add_mul, Nat.one_mul]
      omega
  rw [this, List.length_finRange]

/-- Sum of a Kronecker delta over `Fin n`. -/
theorem sumFin_single (n : Nat) (i : Fin n) (val : Nat) :
    sumFin n (fun j => if i = j then val else 0) = val := by
  unfold sumFin
  have h1 : ∀ (l : List (Fin n)), l.Nodup → i ∈ l →
      (l.map (fun j => if i = j then val else 0)).sum = val := by
    intro l hnd hmem
    induction l with
    | nil => contradiction
    | cons a tl ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.sum_cons]
      by_cases hia : i = a
      · subst hia
        have hzero : (tl.map (fun j => if i = j then val else 0)).sum = 0 := by
          have hz : ∀ x ∈ tl, (if i = x then val else 0) = 0 := by
            intro x hx; simp [show i ≠ x from fun h => hnd.1 (h ▸ hx)]
          clear ih hmem hnd
          induction tl with
          | nil => simp
          | cons b tb iht =>
            simp only [List.map_cons, List.sum_cons]
            rw [hz b (List.mem_cons_self ..), iht (fun x hx => hz x (List.mem_cons_of_mem b hx))]
        rw [hzero]; simp
      · have hmem' : i ∈ tl := by
          rcases List.mem_cons.mp hmem with rfl | h
          · exact absurd rfl hia
          · exact h
        simp [hia, ih hnd.2 hmem']
  exact h1 (List.finRange n) (nodup_finRange n) (mem_finRange i)

/-- For a boolean predicate `P` on `Fin n`, the number of ordered distinct pairs `(i, j)`
with `i ≠ j` and `P i = true ∧ P j = true` is `k * (k - 1)` where `k = countFin n P`. -/
theorem sum_ordered_pairs_bool (n : Nat) (P : Fin n → Bool) :
    sumFin n (fun i => sumFin n (fun j => if i ≠ j ∧ P i = true ∧ P j = true then 1 else 0)) =
    countFin n P * (countFin n P - 1) := by
  have hdiag :
      sumFin n (fun i => sumFin n (fun j => if P i = true ∧ P j = true then 1 else 0)) =
      sumFin n (fun i => sumFin n (fun j => if i ≠ j ∧ P i = true ∧ P j = true then 1 else 0)) +
      countFin n P := by
    have hsplit : ∀ i : Fin n,
        sumFin n (fun j => if P i = true ∧ P j = true then 1 else 0) =
        sumFin n (fun j => if i ≠ j ∧ P i = true ∧ P j = true then 1 else 0) +
        (if P i = true then 1 else 0) := by
      intro i
      have hpoint :
          sumFin n (fun j => if P i = true ∧ P j = true then 1 else 0) =
          sumFin n (fun j =>
            (if i ≠ j ∧ P i = true ∧ P j = true then 1 else 0) +
            (if i = j then (if P i = true then 1 else 0) else 0)) := by
        apply sumFin_congr; intro j
        by_cases hij : i = j
        · subst hij; cases P i <;> simp
        · cases P i <;> cases P j <;> simp [hij]
      rw [hpoint, sumFin_add, sumFin_single]
    have hsum :
        sumFin n (fun i => sumFin n (fun j => if P i = true ∧ P j = true then 1 else 0)) =
        sumFin n (fun i =>
          sumFin n (fun j => if i ≠ j ∧ P i = true ∧ P j = true then 1 else 0) +
          (if P i = true then 1 else 0)) :=
      sumFin_congr hsplit
    rw [hsum, sumFin_add, ← countFin_eq_sumFin]
  have hprod :
      sumFin n (fun i => sumFin n (fun j => if P i = true ∧ P j = true then 1 else 0)) =
      countFin n P * countFin n P := by
    have hinner : ∀ i : Fin n,
        sumFin n (fun j => if P i = true ∧ P j = true then 1 else 0) =
        countFin n P * (if P i = true then 1 else 0) := by
      intro i
      cases hpi : P i
      · simp [sumFin_const]
      · simp [countFin_eq_sumFin]
    rw [sumFin_congr hinner, sumFin_mul_left, ← countFin_eq_sumFin]
  have hmul : countFin n P * (countFin n P - 1) + countFin n P = countFin n P * countFin n P := by
    cases hk : countFin n P with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_sub_one, Nat.mul_succ]
  omega

/-! ## Section 2: Bipartite Properly Colored Rainbow-C4 Graphs and Counting Bound -/

/-- A simple bipartite edge coloring on `Fin m × Fin n` with colors in `Fin k`.
Simplicity is built into the representation: each cell `(x, y)` has at most one edge/color. -/
structure BipartiteColoring (m n k : Nat) where
  color : Fin m → Fin n → Option (Fin k)

namespace BipartiteColoring

variable {m n k : Nat} (G : BipartiteColoring m n k)

/-- An edge `(x, y)` is present iff `G.color x y` is `some _`. -/
def hasEdge (x : Fin m) (y : Fin n) : Bool :=
  (G.color x y).isSome

/-- Proper edge coloring: no two incident edges share a color. -/
def IsProper : Prop :=
  (∀ x y₁ y₂ c, G.color x y₁ = some c → G.color x y₂ = some c → y₁ = y₂) ∧
  (∀ x₁ x₂ y c, G.color x₁ y = some c → G.color x₂ y = some c → x₁ = x₂)

/-- Every 4-cycle `(x₁, y₁) - (x₁, y₂) - (x₂, y₂) - (x₂, y₁)` receives 4 pairwise distinct colors. -/
def AllC4Rainbow : Prop :=
  ∀ x₁ x₂ : Fin m, ∀ y₁ y₂ : Fin n, ∀ c₁₁ c₁₂ c₂₁ c₂₂ : Fin k,
    x₁ ≠ x₂ → y₁ ≠ y₂ →
    G.color x₁ y₁ = some c₁₁ →
    G.color x₁ y₂ = some c₁₂ →
    G.color x₂ y₁ = some c₂₁ →
    G.color x₂ y₂ = some c₂₂ →
    c₁₁ ≠ c₁₂ ∧ c₁₁ ≠ c₂₁ ∧ c₁₁ ≠ c₂₂ ∧ c₁₂ ≠ c₂₁ ∧ c₁₂ ≠ c₂₂ ∧ c₂₁ ≠ c₂₂

/-- Theorem 1: For a proper bipartite coloring, every C4 is rainbow iff opposite edges
of every C4 receive distinct colors. -/
theorem allC4Rainbow_iff_opposite (hprop : G.IsProper) :
    G.AllC4Rainbow ↔
      ∀ x₁ x₂ : Fin m, ∀ y₁ y₂ : Fin n, ∀ c₁₁ c₂₂ : Fin k,
        x₁ ≠ x₂ → y₁ ≠ y₂ →
        G.color x₁ y₁ = some c₁₁ →
        G.color x₂ y₂ = some c₂₂ →
        G.hasEdge x₁ y₂ = true →
        G.hasEdge x₂ y₁ = true →
        c₁₁ ≠ c₂₂ := by
  constructor
  · intro hrb x₁ x₂ y₁ y₂ c₁₁ c₂₂ hx hy h11 h22 h12 h21
    cases hc12 : G.color x₁ y₂ with
    | none => simp [hasEdge, hc12] at h12
    | some c12 =>
      cases hc21 : G.color x₂ y₁ with
      | none => simp [hasEdge, hc21] at h21
      | some c21 =>
        exact (hrb x₁ x₂ y₁ y₂ c₁₁ c12 c21 c₂₂ hx hy h11 hc12 hc21 h22).2.2.1
  · intro hopp x₁ x₂ y₁ y₂ c₁₁ c₁₂ c₂₁ c₂₂ hx hy h11 h12 h21 h22
    have h11_12 : c₁₁ ≠ c₁₂ := fun h => hy (hprop.1 x₁ y₁ y₂ c₁₁ h11 (h ▸ h12))
    have h11_21 : c₁₁ ≠ c₂₁ := fun h => hx (hprop.2 x₁ x₂ y₁ c₁₁ h11 (h ▸ h21))
    have h12_22 : c₁₂ ≠ c₂₂ := fun h => hx (hprop.2 x₁ x₂ y₂ c₁₂ h12 (h ▸ h22))
    have h21_22 : c₂₁ ≠ c₂₂ := fun h => hy (hprop.1 x₂ y₁ y₂ c₂₁ h21 (h ▸ h22))
    have h11_22 : c₁₁ ≠ c₂₂ :=
      hopp x₁ x₂ y₁ y₂ c₁₁ c₂₂ hx hy h11 h22 (by simp [hasEdge, h12]) (by simp [hasEdge, h21])
    have h12_21 : c₁₂ ≠ c₂₁ :=
      hopp x₁ x₂ y₂ y₁ c₁₂ c₂₁ hx hy.symm h12 h21 (by simp [hasEdge, h11]) (by simp [hasEdge, h22])
    exact ⟨h11_12, h11_21, h11_22, h12_21, h12_22, h21_22⟩

/-- Row degree of row `x`. -/
def rowDeg (x : Fin m) : Nat :=
  countFin n (fun y => G.hasEdge x y)

/-- Column degree of column `y`. -/
def colDeg (y : Fin n) : Nat :=
  countFin m (fun x => G.hasEdge x y)

/-- Total number of edges in `G`. -/
def edgeCount : Nat :=
  sumFin m (fun x => G.rowDeg x)

/-- Whether color `c` appears on row `x`. -/
def hasColorAtRow (x : Fin m) (c : Fin k) : Bool :=
  (List.finRange n).any (fun y => G.color x y == some c)

theorem hasColorAtRow_iff (x : Fin m) (c : Fin k) :
    G.hasColorAtRow x c = true ↔ ∃ y : Fin n, G.color x y = some c := by
  unfold hasColorAtRow
  rw [List.any_eq_true]
  constructor
  · rintro ⟨y, _, hy⟩
    exact ⟨y, by simpa using hy⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, mem_finRange y, by simp [hy]⟩

/-- Number of rows containing color `c` (equals `|E_c|` when proper). -/
def colorRowCount (c : Fin k) : Nat :=
  countFin m (fun x => G.hasColorAtRow x c)

/-- Number of common column neighbors of rows `x₁` and `x₂`. -/
def commonCols (x₁ x₂ : Fin m) : Nat :=
  countFin n (fun y => G.hasEdge x₁ y && G.hasEdge x₂ y)

/-- Number of colors present at both row `x₁` and row `x₂`. -/
def sharedColors (x₁ x₂ : Fin m) : Nat :=
  countFin k (fun c => G.hasColorAtRow x₁ c && G.hasColorAtRow x₂ c)

/-- Theorem 2 (AFFARB §4.4 Pair Inequality):
For any proper rainbow-C4 bipartite graph and distinct rows `x₁ ≠ x₂`,
  `sharedColors x₁ x₂ + 2 * commonCols x₁ x₂ ≤ rowDeg x₁ + rowDeg x₂`. -/
theorem pair_inequality (hprop : G.IsProper) (hrb : G.AllC4Rainbow)
    {x₁ x₂ : Fin m} (hne : x₁ ≠ x₂) :
    G.sharedColors x₁ x₂ + 2 * G.commonCols x₁ x₂ ≤ G.rowDeg x₁ + G.rowDeg x₂ := by
  let findCol (x : Fin m) (c : Fin k) : Option (Fin n) :=
    (List.finRange n).find? (fun y => G.color x y == some c)
  have hfind_some : ∀ x c, G.hasColorAtRow x c = true →
      ∃ y, findCol x c = some y ∧ G.color x y = some c := by
    intro x c hc
    obtain ⟨y₀, hy₀⟩ := (G.hasColorAtRow_iff x c).mp hc
    cases hf : findCol x c with
    | none =>
      have hall := List.find?_eq_none.mp hf y₀ (mem_finRange y₀)
      simp [hy₀] at hall
    | some y =>
      have hy := List.find?_some hf
      exact ⟨y, rfl, by simpa using hy⟩
  by_cases hn : n = 0
  · have hc0 : G.sharedColors x₁ x₂ = 0 := by
      unfold sharedColors countFin
      have hall : ∀ c ∈ List.finRange k, (G.hasColorAtRow x₁ c && G.hasColorAtRow x₂ c) = false := by
        intro c _
        cases h1 : G.hasColorAtRow x₁ c
        · rfl
        · obtain ⟨y, _⟩ := (G.hasColorAtRow_iff x₁ c).mp h1
          exact absurd y.isLt (by omega)
      rw [List.countP_eq_length_filter]
      have hnil : (List.finRange k).filter (fun c => G.hasColorAtRow x₁ c && G.hasColorAtRow x₂ c) = [] := by
        rw [List.filter_eq_nil_iff]
        intro c hc; simp [hall c hc]
      simp [hnil]
    have hcomm0 : G.commonCols x₁ x₂ = 0 := by
      unfold commonCols countFin; subst hn; simp
    omega
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    let targetList : List (Sum (Fin n) (Fin n)) :=
      (List.finRange n).map Sum.inl ++ (List.finRange n).map Sum.inr
    let targetPred : Sum (Fin n) (Fin n) → Bool
      | Sum.inl y => G.hasEdge x₁ y && !G.hasEdge x₂ y
      | Sum.inr y => !G.hasEdge x₁ y && G.hasEdge x₂ y
    let dflt : Sum (Fin n) (Fin n) := Sum.inl ⟨0, hn_pos⟩
    let mapCol (c : Fin k) : Sum (Fin n) (Fin n) :=
      match findCol x₁ c, findCol x₂ c with
      | some y₁, some y₂ =>
        if !G.hasEdge x₂ y₁ then Sum.inl y₁ else Sum.inr y₂
      | _, _ => dflt
    have hcount_le :
        (List.finRange k).countP (fun c => G.hasColorAtRow x₁ c && G.hasColorAtRow x₂ c) ≤
        targetList.countP targetPred := by
      apply countP_le_of_inj (List.finRange k) targetList
        (fun c => G.hasColorAtRow x₁ c && G.hasColorAtRow x₂ c)
        targetPred (nodup_finRange k) mapCol
      · intro c _ hc
        simp only [Bool.and_eq_true] at hc
        obtain ⟨y₁, hf1, _⟩ := hfind_some x₁ c hc.1
        obtain ⟨y₂, hf2, _⟩ := hfind_some x₂ c hc.2
        dsimp only [mapCol]
        rw [hf1, hf2]
        dsimp only
        cases h2 : G.hasEdge x₂ y₁
        · simp only [Bool.not_false, ↓reduceIte, targetList, List.mem_append, List.mem_map]
          exact Or.inl ⟨y₁, mem_finRange y₁, rfl⟩
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, targetList, List.mem_append, List.mem_map]
          exact Or.inr ⟨y₂, mem_finRange y₂, rfl⟩
      · intro c _ hc
        simp only [Bool.and_eq_true] at hc
        obtain ⟨y₁, hf1, hcol1⟩ := hfind_some x₁ c hc.1
        obtain ⟨y₂, hf2, hcol2⟩ := hfind_some x₂ c hc.2
        dsimp only [mapCol]
        rw [hf1, hf2]
        dsimp only
        have he1 : G.hasEdge x₁ y₁ = true := by simp [hasEdge, hcol1]
        have he2 : G.hasEdge x₂ y₂ = true := by simp [hasEdge, hcol2]
        cases h2 : G.hasEdge x₂ y₁
        · simp [targetPred, he1, h2]
        · have hyne : y₁ ≠ y₂ := fun heq => hne (hprop.2 x₁ x₂ y₁ c hcol1 (heq ▸ hcol2))
          have hnot_x1y2 : G.hasEdge x₁ y₂ = false := by
            cases hv : G.hasEdge x₁ y₂ with
            | false => rfl
            | true =>
              have hopp := (G.allC4Rainbow_iff_opposite hprop).mp hrb
              exact absurd rfl (hopp x₁ x₂ y₁ y₂ c c hne hyne hcol1 hcol2 hv h2)
          simp [targetPred, hnot_x1y2, he2]
      · intro c₁ _ c₂ _ hc₁ hc₂ heq
        simp only [Bool.and_eq_true] at hc₁ hc₂
        obtain ⟨y₁₁, hf11, hcol11⟩ := hfind_some x₁ c₁ hc₁.1
        obtain ⟨y₁₂, hf12, hcol12⟩ := hfind_some x₂ c₁ hc₁.2
        obtain ⟨y₂₁, hf21, hcol21⟩ := hfind_some x₁ c₂ hc₂.1
        obtain ⟨y₂₂, hf22, hcol22⟩ := hfind_some x₂ c₂ hc₂.2
        dsimp only [mapCol] at heq
        rw [hf11, hf12, hf21, hf22] at heq
        cases ha : G.hasEdge x₂ y₁₁ <;> cases hb : G.hasEdge x₂ y₂₁ <;> simp [ha, hb] at heq
        · rw [heq] at hcol11
          rw [hcol11] at hcol21
          exact Option.some.inj hcol21
        · rw [heq] at hcol12
          rw [hcol12] at hcol22
          exact Option.some.inj hcol22
    have htarget :
        targetList.countP targetPred + 2 * G.commonCols x₁ x₂ = G.rowDeg x₁ + G.rowDeg x₂ := by
      have h1 : targetList.countP targetPred =
          (List.finRange n).countP (fun y => G.hasEdge x₁ y && !G.hasEdge x₂ y) +
          (List.finRange n).countP (fun y => !G.hasEdge x₁ y && G.hasEdge x₂ y) := by
        dsimp only [targetList]
        rw [List.countP_append, List.countP_map, List.countP_map]
        rfl
      have h2 := list_countP_and_add_and_not (List.finRange n) (fun y => G.hasEdge x₁ y) (fun y => G.hasEdge x₂ y)
      have h3 := list_countP_and_add_and_not (List.finRange n) (fun y => G.hasEdge x₂ y) (fun y => G.hasEdge x₁ y)
      have hcomm1 : (List.finRange n).countP (fun y => G.hasEdge x₂ y && G.hasEdge x₁ y) =
          (List.finRange n).countP (fun y => G.hasEdge x₁ y && G.hasEdge x₂ y) := by
        congr 1; funext y; exact Bool.and_comm _ _
      have hcomm2 : (List.finRange n).countP (fun y => G.hasEdge x₂ y && !G.hasEdge x₁ y) =
          (List.finRange n).countP (fun y => !G.hasEdge x₁ y && G.hasEdge x₂ y) := by
        congr 1; funext y; exact Bool.and_comm _ _
      rw [hcomm1, hcomm2] at h3
      unfold commonCols rowDeg countFin
      rw [h1]
      omega
    unfold sharedColors countFin
    omega

/-- Theorem 3 (Global Counting Bound, AFFARB §4.4):
Summing the pair inequality over all ordered pairs `x₁ ≠ x₂` gives
  `∑_c |E_c| (|E_c| - 1) + 2 ∑_y deg(y) (deg(y) - 1) ≤ 2 (m - 1) |E|`. -/
theorem global_counting_bound (hprop : G.IsProper) (hrb : G.AllC4Rainbow) :
    sumFin k (fun c => G.colorRowCount c * (G.colorRowCount c - 1)) +
    2 * sumFin n (fun y => G.colDeg y * (G.colDeg y - 1)) ≤
    2 * (m - 1) * G.edgeCount := by
  have hsum_le :
      sumFin m (fun x₁ => sumFin m (fun x₂ =>
        if x₁ ≠ x₂ then G.sharedColors x₁ x₂ + 2 * G.commonCols x₁ x₂ else 0)) ≤
      sumFin m (fun x₁ => sumFin m (fun x₂ =>
        if x₁ ≠ x₂ then G.rowDeg x₁ + G.rowDeg x₂ else 0)) := by
    apply sumFin_le; intro x₁
    apply sumFin_le; intro x₂
    by_cases hne : x₁ ≠ x₂
    · rw [if_pos hne, if_pos hne]; exact G.pair_inequality hprop hrb hne
    · rw [if_neg hne, if_neg hne]; exact Nat.le_refl 0
  have hlhs_split :
      sumFin m (fun x₁ => sumFin m (fun x₂ =>
        if x₁ ≠ x₂ then G.sharedColors x₁ x₂ + 2 * G.commonCols x₁ x₂ else 0)) =
      sumFin m (fun x₁ => sumFin m (fun x₂ => if x₁ ≠ x₂ then G.sharedColors x₁ x₂ else 0)) +
      2 * sumFin m (fun x₁ => sumFin m (fun x₂ => if x₁ ≠ x₂ then G.commonCols x₁ x₂ else 0)) := by
    have h1 : ∀ x₁,
        sumFin m (fun x₂ => if x₁ ≠ x₂ then G.sharedColors x₁ x₂ + 2 * G.commonCols x₁ x₂ else 0) =
        sumFin m (fun x₂ => if x₁ ≠ x₂ then G.sharedColors x₁ x₂ else 0) +
        2 * sumFin m (fun x₂ => if x₁ ≠ x₂ then G.commonCols x₁ x₂ else 0) := by
      intro x₁
      rw [← sumFin_mul_left, ← sumFin_add]
      apply sumFin_congr; intro x₂
      by_cases hne : x₁ ≠ x₂ <;> simp [hne]
    rw [sumFin_congr h1, sumFin_add, sumFin_mul_left]
  have hshared_eq :
      sumFin m (fun x₁ => sumFin m (fun x₂ => if x₁ ≠ x₂ then G.sharedColors x₁ x₂ else 0)) =
      sumFin k (fun c => G.colorRowCount c * (G.colorRowCount c - 1)) := by
    have hexp :
        sumFin m (fun x₁ => sumFin m (fun x₂ => if x₁ ≠ x₂ then G.sharedColors x₁ x₂ else 0)) =
        sumFin m (fun x₁ => sumFin m (fun x₂ =>
          sumFin k (fun c =>
            if x₁ ≠ x₂ ∧ G.hasColorAtRow x₁ c = true ∧ G.hasColorAtRow x₂ c = true then 1 else 0))) := by
      apply sumFin_congr; intro x₁
      apply sumFin_congr; intro x₂
      by_cases hne : x₁ ≠ x₂
      · rw [if_pos hne]
        unfold sharedColors
        rw [countFin_eq_sumFin]
        apply sumFin_congr; intro c
        cases G.hasColorAtRow x₁ c <;> cases G.hasColorAtRow x₂ c <;> simp [hne]
      · rw [if_neg hne]
        symm
        calc
          sumFin k (fun c => if x₁ ≠ x₂ ∧ G.hasColorAtRow x₁ c = true ∧ G.hasColorAtRow x₂ c = true then 1 else 0)
            = sumFin k (fun _ => 0) := sumFin_congr (fun c => by simp [hne])
          _ = 0 := by rw [sumFin_const, Nat.mul_zero]
    rw [hexp]
    have hswap1 :
        sumFin m (fun x₁ => sumFin m (fun x₂ =>
          sumFin k (fun c =>
            if x₁ ≠ x₂ ∧ G.hasColorAtRow x₁ c = true ∧ G.hasColorAtRow x₂ c = true then 1 else 0))) =
        sumFin m (fun x₁ => sumFin k (fun c => sumFin m (fun x₂ =>
            if x₁ ≠ x₂ ∧ G.hasColorAtRow x₁ c = true ∧ G.hasColorAtRow x₂ c = true then 1 else 0))) := by
      apply sumFin_congr; intro x₁; exact sumFin_swap m k _
    rw [hswap1, sumFin_swap]
    apply sumFin_congr; intro c
    exact sum_ordered_pairs_bool m (fun x => G.hasColorAtRow x c)
  have hcommon_eq :
      sumFin m (fun x₁ => sumFin m (fun x₂ => if x₁ ≠ x₂ then G.commonCols x₁ x₂ else 0)) =
      sumFin n (fun y => G.colDeg y * (G.colDeg y - 1)) := by
    have hexp :
        sumFin m (fun x₁ => sumFin m (fun x₂ => if x₁ ≠ x₂ then G.commonCols x₁ x₂ else 0)) =
        sumFin m (fun x₁ => sumFin m (fun x₂ =>
          sumFin n (fun y =>
            if x₁ ≠ x₂ ∧ G.hasEdge x₁ y = true ∧ G.hasEdge x₂ y = true then 1 else 0))) := by
      apply sumFin_congr; intro x₁
      apply sumFin_congr; intro x₂
      by_cases hne : x₁ ≠ x₂
      · rw [if_pos hne]
        unfold commonCols
        rw [countFin_eq_sumFin]
        apply sumFin_congr; intro y
        cases G.hasEdge x₁ y <;> cases G.hasEdge x₂ y <;> simp [hne]
      · rw [if_neg hne]
        symm
        calc
          sumFin n (fun y => if x₁ ≠ x₂ ∧ G.hasEdge x₁ y = true ∧ G.hasEdge x₂ y = true then 1 else 0)
            = sumFin n (fun _ => 0) := sumFin_congr (fun y => by simp [hne])
          _ = 0 := by rw [sumFin_const, Nat.mul_zero]
    rw [hexp]
    have hswap1 :
        sumFin m (fun x₁ => sumFin m (fun x₂ =>
          sumFin n (fun y =>
            if x₁ ≠ x₂ ∧ G.hasEdge x₁ y = true ∧ G.hasEdge x₂ y = true then 1 else 0))) =
        sumFin m (fun x₁ => sumFin n (fun y => sumFin m (fun x₂ =>
            if x₁ ≠ x₂ ∧ G.hasEdge x₁ y = true ∧ G.hasEdge x₂ y = true then 1 else 0))) := by
      apply sumFin_congr; intro x₁; exact sumFin_swap m n _
    rw [hswap1, sumFin_swap]
    apply sumFin_congr; intro y
    exact sum_ordered_pairs_bool m (fun x => G.hasEdge x y)
  have hrhs_eq :
      sumFin m (fun x₁ => sumFin m (fun x₂ =>
        if x₁ ≠ x₂ then G.rowDeg x₁ + G.rowDeg x₂ else 0)) =
      2 * (m - 1) * G.edgeCount := by
    have hsplit :
        sumFin m (fun x₁ => sumFin m (fun x₂ =>
          if x₁ ≠ x₂ then G.rowDeg x₁ + G.rowDeg x₂ else 0)) =
        sumFin m (fun x₁ => sumFin m (fun x₂ => if x₁ ≠ x₂ then G.rowDeg x₁ else 0)) +
        sumFin m (fun x₁ => sumFin m (fun x₂ => if x₁ ≠ x₂ then G.rowDeg x₂ else 0)) := by
      rw [← sumFin_add]
      apply sumFin_congr; intro x₁
      rw [← sumFin_add]
      apply sumFin_congr; intro x₂
      by_cases hne : x₁ ≠ x₂ <;> simp [hne]
    have hone : ∀ f : Fin m → Nat,
        sumFin m (fun x₁ => sumFin m (fun x₂ => if x₁ ≠ x₂ then f x₁ else 0)) =
        (m - 1) * sumFin m f := by
      intro f
      have hinner : ∀ x₁ : Fin m,
          sumFin m (fun x₂ => if x₁ ≠ x₂ then f x₁ else 0) = (m - 1) * f x₁ := by
        intro x₁
        have hdiag : sumFin m (fun _ => f x₁) =
            sumFin m (fun x₂ => if x₁ ≠ x₂ then f x₁ else 0) + f x₁ := by
          have hp : sumFin m (fun _ => f x₁) =
              sumFin m (fun x₂ => (if x₁ ≠ x₂ then f x₁ else 0) + (if x₁ = x₂ then f x₁ else 0)) := by
            apply sumFin_congr; intro x₂
            by_cases h : x₁ = x₂ <;> simp [h]
          rw [hp, sumFin_add, sumFin_single]
        rw [sumFin_const] at hdiag
        have hpos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) x₁.isLt
        have hm1 : (m - 1) * f x₁ + f x₁ = m * f x₁ := by
          cases hm : m with
          | zero => omega
          | succ m' => simp only [Nat.succ_sub_one, Nat.succ_mul]
        omega
      rw [sumFin_congr hinner, sumFin_mul_left]
    rw [hsplit]
    have hsym :
        sumFin m (fun x₁ => sumFin m (fun x₂ => if x₁ ≠ x₂ then G.rowDeg x₂ else 0)) =
        sumFin m (fun x₂ => sumFin m (fun x₁ => if x₂ ≠ x₁ then G.rowDeg x₂ else 0)) := by
      rw [sumFin_swap]
      apply sumFin_congr; intro x₂
      apply sumFin_congr; intro x₁
      by_cases h : x₁ = x₂ <;> simp [h, Ne.symm]
    rw [hsym, hone G.rowDeg]
    unfold edgeCount
    have h2 : (m - 1) * sumFin m G.rowDeg + (m - 1) * sumFin m G.rowDeg =
        2 * (m - 1) * sumFin m G.rowDeg := by
      rw [Nat.two_mul, Nat.add_mul]
    exact h2
  rw [hlhs_split, hshared_eq, hcommon_eq, hrhs_eq] at hsum_le
  exact hsum_le

end BipartiteColoring

/-! ## Section 3: Prime-Field Arithmetic Structure (Self-Contained, Zero Mathlib) -/

/-- Minimal modular field interface on `Fin p` (`p ≥ 2` with multiplicative inverses for `a ≠ 0`). -/
structure PrimeField (p : Nat) where
  hp : 2 ≤ p
  inv : Fin p → Fin p
  mul_inv : ∀ a : Fin p, a.val ≠ 0 → (a.val * (inv a).val) % p = 1

namespace PrimeField

variable {p : Nat} (F : PrimeField p)

def zero : Fin p := ⟨0, by have := F.hp; omega⟩
def one : Fin p := ⟨1, by have := F.hp; omega⟩

def add (a b : Fin p) : Fin p := ⟨(a.val + b.val) % p, Nat.mod_lt _ (by have := F.hp; omega)⟩
def sub (a b : Fin p) : Fin p := ⟨(a.val + (p - b.val % p)) % p, Nat.mod_lt _ (by have := F.hp; omega)⟩
def mul (a b : Fin p) : Fin p := ⟨(a.val * b.val) % p, Nat.mod_lt _ (by have := F.hp; omega)⟩
def neg (a : Fin p) : Fin p := ⟨(p - a.val % p) % p, Nat.mod_lt _ (by have := F.hp; omega)⟩

theorem add_comm (a b : Fin p) : F.add a b = F.add b a := by
  apply Fin.ext; simp [add, Nat.add_comm]

theorem add_assoc (a b c : Fin p) : F.add (F.add a b) c = F.add a (F.add b c) := by
  apply Fin.ext; simp [add, Nat.add_assoc]

theorem add_zero (a : Fin p) : F.add a F.zero = a := by
  apply Fin.ext; simp [add, zero, Nat.mod_eq_of_lt a.isLt]

theorem zero_add (a : Fin p) : F.add F.zero a = a := by
  rw [F.add_comm, F.add_zero]

theorem mul_comm (a b : Fin p) : F.mul a b = F.mul b a := by
  apply Fin.ext; simp [mul, Nat.mul_comm]

theorem mul_assoc (a b c : Fin p) : F.mul (F.mul a b) c = F.mul a (F.mul b c) := by
  apply Fin.ext; simp [mul, Nat.mul_assoc]

theorem mul_one (a : Fin p) : F.mul a F.one = a := by
  apply Fin.ext; simp [mul, one, Nat.mod_eq_of_lt a.isLt]

theorem one_mul (a : Fin p) : F.mul F.one a = a := by
  rw [F.mul_comm, F.mul_one]

theorem mul_zero (a : Fin p) : F.mul a F.zero = F.zero := by
  apply Fin.ext; simp [mul, zero]

theorem zero_mul (a : Fin p) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, F.mul_zero]

theorem left_distrib (a b c : Fin p) : F.mul a (F.add b c) = F.add (F.mul a b) (F.mul a c) := by
  apply Fin.ext; simp [mul, add, Nat.mul_add]

theorem right_distrib (a b c : Fin p) : F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

theorem add_neg (a : Fin p) : F.add a (F.neg a) = F.zero := by
  apply Fin.ext
  have ha : a.val < p := a.isLt
  have hmod : a.val % p = a.val := Nat.mod_eq_of_lt ha
  simp only [add, neg, zero, hmod, Nat.add_mod_mod]
  have hsum : a.val + (p - a.val) = p := by omega
  rw [hsum, Nat.mod_self]

theorem sub_eq_add_neg (a b : Fin p) : F.sub a b = F.add a (F.neg b) := by
  apply Fin.ext; simp [sub, add, neg, Nat.add_mod_mod]

theorem add_sub_cancel (a b : Fin p) : F.sub (F.add a b) b = a := by
  rw [F.sub_eq_add_neg, F.add_assoc, F.add_neg, F.add_zero]

theorem sub_add_cancel (a b : Fin p) : F.add (F.sub a b) b = a := by
  rw [F.sub_eq_add_neg, F.add_assoc, F.add_comm (F.neg b) b, F.add_neg, F.add_zero]

theorem add_left_cancel {a b c : Fin p} (h : F.add a b = F.add a c) : b = c := by
  have h1 := congrArg (fun z => F.sub z a) h
  dsimp only at h1
  rw [F.add_comm a b, F.add_comm a c, F.add_sub_cancel, F.add_sub_cancel] at h1
  exact h1

theorem add_right_cancel {a b c : Fin p} (h : F.add b a = F.add c a) : b = c := by
  rw [F.add_comm b a, F.add_comm c a] at h
  exact F.add_left_cancel h

theorem mul_inv_cancel {a : Fin p} (ha : a ≠ F.zero) : F.mul a (F.inv a) = F.one := by
  apply Fin.ext
  have hval : a.val ≠ 0 := fun h => ha (Fin.ext h)
  exact F.mul_inv a hval

theorem inv_mul_cancel {a : Fin p} (ha : a ≠ F.zero) : F.mul (F.inv a) a = F.one := by
  rw [F.mul_comm]; exact F.mul_inv_cancel ha

theorem inv_ne_zero {a : Fin p} (ha : a ≠ F.zero) : F.inv a ≠ F.zero := by
  intro h0
  have h1 := F.mul_inv_cancel ha
  rw [h0, F.mul_zero] at h1
  have h01 : (0 : Nat) = 1 := congrArg Fin.val h1
  omega

theorem mul_left_cancel {a b c : Fin p} (ha : a ≠ F.zero) (h : F.mul a b = F.mul a c) : b = c := by
  have := congrArg (F.mul (F.inv a)) h
  rw [← F.mul_assoc, ← F.mul_assoc, F.inv_mul_cancel ha, F.one_mul, F.one_mul] at this
  exact this

theorem mul_right_cancel {a b c : Fin p} (ha : a ≠ F.zero) (h : F.mul b a = F.mul c a) : b = c := by
  rw [F.mul_comm b a, F.mul_comm c a] at h
  exact F.mul_left_cancel ha h

theorem mul_ne_zero {a b : Fin p} (ha : a ≠ F.zero) (hb : b ≠ F.zero) : F.mul a b ≠ F.zero := by
  intro h0
  rw [← F.mul_zero a] at h0
  exact hb (F.mul_left_cancel ha h0)

theorem mul_neg (a b : Fin p) : F.mul a (F.neg b) = F.neg (F.mul a b) := by
  apply F.add_left_cancel (a := F.mul a b)
  rw [← F.left_distrib, F.add_neg, F.mul_zero, F.add_neg]

theorem mul_sub (a b c : Fin p) : F.mul a (F.sub b c) = F.sub (F.mul a b) (F.mul a c) := by
  rw [F.sub_eq_add_neg, F.left_distrib, F.mul_neg, ← F.sub_eq_add_neg]

end PrimeField

/-! ## Section 4: The Affine Rainbow-C4 Model, Encoder Soundness, and Symmetries -/

/-- An affine partial-map configuration over `F : PrimeField p`:
each nonzero slope `a ≠ 0` defines partial edges `(x, a*x + β(a))` for `x` with `D a x = true`. -/
structure AffineConfig (p : Nat) where
  beta : Fin p → Fin p
  D : Fin p → Fin p → Bool

namespace AffineConfig

variable {p : Nat} (F : PrimeField p) (cfg : AffineConfig p)

/-- Active incidence `(a, x)`: slope `a` is nonzero and `x ∈ D_a`. -/
def active (a x : Fin p) : Bool :=
  decide (a ≠ F.zero) && cfg.D a x

/-- Image column of row `x` under slope `a`: `y = a * x + β(a)`. -/
def lineY (a x : Fin p) : Fin p :=
  F.add (F.mul a x) (cfg.beta a)

/-- Simplicity: no two distinct active slopes pass through the same point `(x, y)`. -/
def IsSimple : Prop :=
  ∀ a₁ a₂ x : Fin p,
    cfg.active F a₁ x = true →
    cfg.active F a₂ x = true →
    cfg.lineY F a₁ x = cfg.lineY F a₂ x →
    a₁ = a₂

/-- Occupied point indicator `W[x, y]`: some active slope passes through `(x, y)`. -/
def occupied (x y : Fin p) : Bool :=
  (List.finRange p).any (fun a => cfg.active F a x && decide (cfg.lineY F a x = y))

theorem occupied_iff (x y : Fin p) :
    cfg.occupied F x y = true ↔ ∃ a : Fin p, cfg.active F a x = true ∧ cfg.lineY F a x = y := by
  unfold occupied
  rw [List.any_eq_true]
  constructor
  · rintro ⟨a, _, ha⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
    exact ⟨a, ha⟩
  · rintro ⟨a, ha, hy⟩
    exact ⟨a, mem_finRange a, by simp [ha, hy]⟩

/-- Construct the bipartite coloring `BipartiteColoring p p p` from an `AffineConfig`.
When `cfg.IsSimple F`, the lookup returns the unique active slope through `(x, y)`. -/
def toBipartite : BipartiteColoring p p p where
  color x y := (List.finRange p).find? (fun a => cfg.active F a x && decide (cfg.lineY F a x = y))

theorem toBipartite_color_eq_some_iff (hsimp : cfg.IsSimple F) (x y a : Fin p) :
    (cfg.toBipartite F).color x y = some a ↔
    cfg.active F a x = true ∧ cfg.lineY F a x = y := by
  unfold toBipartite
  constructor
  · intro h
    have hs := List.find?_some h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
    exact hs
  · rintro ⟨ha, hy⟩
    cases hf : (List.finRange p).find? (fun a' => cfg.active F a' x && decide (cfg.lineY F a' x = y)) with
    | none =>
      have hnone := List.find?_eq_none.mp hf a (mem_finRange a)
      simp [ha, hy] at hnone
    | some a' =>
      have hs := List.find?_some hf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
      have heq := hsimp a' a x hs.1 ha (hs.2.trans hy.symm)
      subst heq; exact hf

theorem toBipartite_hasEdge_eq_occupied (x y : Fin p) :
    (cfg.toBipartite F).hasEdge x y = cfg.occupied F x y := by
  unfold BipartiteColoring.hasEdge toBipartite occupied
  dsimp only
  cases hf : (List.finRange p).find? (fun a => cfg.active F a x && decide (cfg.lineY F a x = y)) with
  | none =>
    simp only [Option.isSome_none]
    symm
    rw [Bool.eq_false_iff]
    intro hany
    rw [List.any_eq_true] at hany
    rcases hany with ⟨a, ha, hp⟩
    exact absurd hp (by simpa using List.find?_eq_none.mp hf a ha)
  | some a =>
    simp only [Option.isSome_some]
    symm
    rw [List.any_eq_true]
    exact ⟨a, mem_finRange a, List.find?_some (p := fun a => cfg.active F a x && decide (cfg.lineY F a x = y)) hf⟩

/-- Theorem 4: Every simple affine partial-map coloring over `F_p` is automatically proper. -/
theorem toBipartite_isProper (hsimp : cfg.IsSimple F) :
    (cfg.toBipartite F).IsProper := by
  constructor
  · intro x y₁ y₂ a h1 h2
    rw [cfg.toBipartite_color_eq_some_iff F hsimp] at h1 h2
    exact h1.2.symm.trans h2.2
  · intro x₁ x₂ y a h1 h2
    rw [cfg.toBipartite_color_eq_some_iff F hsimp] at h1 h2
    have ha0 : a ≠ F.zero := by
      have := h1.1
      simp only [active, Bool.and_eq_true, decide_eq_true_eq] at this
      exact this.1
    have hline : F.add (F.mul a x₁) (cfg.beta a) = F.add (F.mul a x₂) (cfg.beta a) :=
      h1.2.trans h2.2.symm
    exact F.mul_left_cancel ha0 (F.add_right_cancel hline)

/-- The 4-literal clause condition used by AFFQ/AFFARB and our point-variable SAT encoder:
for every slope `a` and distinct rows `x₁ ≠ x₂`, it is never the case that `(a, x₁)` and `(a, x₂)`
are both active while both cross-cells `(x₂, a*x₁+β(a))` and `(x₁, a*x₂+β(a))` are occupied. -/
def FourClauseValid : Prop :=
  ∀ a x₁ x₂ : Fin p, x₁ ≠ x₂ →
    cfg.active F a x₁ = true →
    cfg.active F a x₂ = true →
    cfg.occupied F x₂ (cfg.lineY F a x₁) = true →
    cfg.occupied F x₁ (cfg.lineY F a x₂) = true →
    False

/-- Theorem 5 (Exact SAT/CP-SAT Encoder Soundness & Completeness):
A simple affine configuration has every C4 rainbow iff it satisfies `FourClauseValid`. -/
theorem rainbow_iff_four_clause (hsimp : cfg.IsSimple F) :
    (cfg.toBipartite F).AllC4Rainbow ↔ cfg.FourClauseValid F := by
  have hprop := cfg.toBipartite_isProper F hsimp
  rw [BipartiteColoring.allC4Rainbow_iff_opposite _ hprop]
  constructor
  · intro hopp a x₁ x₂ hx ha1 ha2 hocc21 hocc12
    have ha0 : a ≠ F.zero := by
      simp only [active, Bool.and_eq_true, decide_eq_true_eq] at ha1; exact ha1.1
    let y₁ := cfg.lineY F a x₁
    let y₂ := cfg.lineY F a x₂
    have hyne : y₁ ≠ y₂ := fun hy =>
      hx (F.mul_left_cancel ha0 (F.add_right_cancel hy))
    have hc11 : (cfg.toBipartite F).color x₁ y₁ = some a :=
      (cfg.toBipartite_color_eq_some_iff F hsimp x₁ y₁ a).mpr ⟨ha1, rfl⟩
    have hc22 : (cfg.toBipartite F).color x₂ y₂ = some a :=
      (cfg.toBipartite_color_eq_some_iff F hsimp x₂ y₂ a).mpr ⟨ha2, rfl⟩
    have he12 : (cfg.toBipartite F).hasEdge x₁ y₂ = true := by
      rw [cfg.toBipartite_hasEdge_eq_occupied]; exact hocc12
    have he21 : (cfg.toBipartite F).hasEdge x₂ y₁ = true := by
      rw [cfg.toBipartite_hasEdge_eq_occupied]; exact hocc21
    exact hopp x₁ x₂ y₁ y₂ a a hx hyne hc11 hc22 he12 he21 rfl
  · intro hfc x₁ x₂ y₁ y₂ c₁₁ c₂₂ hx hy h11 h22 h12 h21 heq
    subst heq
    rw [cfg.toBipartite_color_eq_some_iff F hsimp] at h11 h22
    rw [cfg.toBipartite_hasEdge_eq_occupied] at h12 h21
    rw [← h11.2] at h21
    rw [← h22.2] at h12
    exact hfc c₁₁ x₁ x₂ hx h11.1 h22.1 h21 h12

/-- Total number of active incidences `m = ∑_{a≠0} |D_a|`. -/
def incidenceCount : Nat :=
  sumFin p (fun a => countFin p (fun x => cfg.active F a x))

/-- Affine symmetry transform (`AFFARB` §4.2):
Row map `x' = u*x + v`, column map `y' = s*y + t` (`u, s ≠ 0`).
Slope `a` maps to `a' = (s/u)*a`, so inverse slope map is `a = (u/s)*a'`.
New intercept: `β'(a') = s*β((u/s)*a') + t - a'*v`.
New support: `D'(a', x') = D((u/s)*a', u⁻¹*(x' - v))`. -/
def transform (u s v t : Fin p) : AffineConfig p where
  beta a' :=
    let a := F.mul (F.mul u (F.inv s)) a'
    F.sub (F.add (F.mul s (cfg.beta a)) t) (F.mul a' v)
  D a' x' :=
    let a := F.mul (F.mul u (F.inv s)) a'
    let x := F.mul (F.inv u) (F.sub x' v)
    cfg.D a x

/-- Algebraic line-preservation identity for `transform`:
`y' = a'*x' + β'(a')` equals `s * (a*x + β(a)) + t` where `a = (u/s)*a'` and `x = u⁻¹*(x' - v)`. -/
theorem transform_lineY {u s v t : Fin p} (hu : u ≠ F.zero) (hs : s ≠ F.zero) (a' x' : Fin p) :
    (cfg.transform F u s v t).lineY F a' x' =
    F.add (F.mul s (cfg.lineY F (F.mul (F.mul u (F.inv s)) a') (F.mul (F.inv u) (F.sub x' v)))) t := by
  let a := F.mul (F.mul u (F.inv s)) a'
  let x := F.mul (F.inv u) (F.sub x' v)
  have hax : F.mul s (F.mul a x) = F.mul a' (F.sub x' v) := by
    have h1 : F.mul s a = F.mul u a' := by
      show F.mul s (F.mul (F.mul u (F.inv s)) a') = F.mul u a'
      rw [← F.mul_assoc, F.mul_comm s (F.mul u (F.inv s)), F.mul_assoc u (F.inv s) s,
          F.inv_mul_cancel hs, F.mul_one]
    rw [← F.mul_assoc, h1]
    show F.mul (F.mul u a') (F.mul (F.inv u) (F.sub x' v)) = F.mul a' (F.sub x' v)
    rw [F.mul_comm u a', F.mul_assoc, ← F.mul_assoc u (F.inv u), F.mul_inv_cancel hu, F.one_mul]
  change F.add (F.mul a' x') (F.sub (F.add (F.mul s (cfg.beta a)) t) (F.mul a' v)) =
         F.add (F.mul s (F.add (F.mul a x) (cfg.beta a))) t
  rw [F.left_distrib, hax, F.mul_sub]
  rw [F.sub_eq_add_neg, F.sub_eq_add_neg]
  calc
    F.add (F.mul a' x') (F.add (F.add (F.mul s (cfg.beta a)) t) (F.neg (F.mul a' v)))
      = F.add (F.mul a' x') (F.add (F.neg (F.mul a' v)) (F.add (F.mul s (cfg.beta a)) t)) := by
          rw [F.add_comm (F.add (F.mul s (cfg.beta a)) t)]
    _ = F.add (F.add (F.mul a' x') (F.neg (F.mul a' v))) (F.add (F.mul s (cfg.beta a)) t) := by
          rw [F.add_assoc]
    _ = F.add (F.add (F.add (F.mul a' x') (F.neg (F.mul a' v))) (F.mul s (cfg.beta a))) t := by
          rw [← F.add_assoc]

theorem transform_active_iff {u s v t : Fin p} (hu : u ≠ F.zero) (hs : s ≠ F.zero) (a' x' : Fin p) :
    (cfg.transform F u s v t).active F a' x' =
    cfg.active F (F.mul (F.mul u (F.inv s)) a') (F.mul (F.inv u) (F.sub x' v)) := by
  unfold active transform
  dsimp only
  have hus : F.mul u (F.inv s) ≠ F.zero := F.mul_ne_zero hu (F.inv_ne_zero hs)
  by_cases ha' : a' = F.zero
  · simp [ha', F.mul_zero]
  · have h2 : F.mul (F.mul u (F.inv s)) a' ≠ F.zero := F.mul_ne_zero hus ha'
    simp [ha', h2]

theorem transform_occupied_iff {u s v t : Fin p} (hu : u ≠ F.zero) (hs : s ≠ F.zero) (x' y' : Fin p) :
    (cfg.transform F u s v t).occupied F x' y' = true ↔
    cfg.occupied F (F.mul (F.inv u) (F.sub x' v)) (F.mul (F.inv s) (F.sub y' t)) = true := by
  rw [occupied_iff, occupied_iff]
  constructor
  · rintro ⟨a', ha', hy'⟩
    rw [cfg.transform_active_iff F hu hs] at ha'
    rw [cfg.transform_lineY F hu hs] at hy'
    refine ⟨F.mul (F.mul u (F.inv s)) a', ha', ?_⟩
    have h1 := congrArg (fun z => F.mul (F.inv s) (F.sub z t)) hy'
    dsimp only at h1
    rw [F.add_sub_cancel, ← F.mul_assoc, F.inv_mul_cancel hs, F.one_mul] at h1
    exact h1
  · rintro ⟨a, ha, hy⟩
    let a' := F.mul (F.mul s (F.inv u)) a
    have ha_back : F.mul (F.mul u (F.inv s)) a' = a := by
      dsimp only [a']
      rw [← F.mul_assoc, F.mul_assoc u (F.inv s), ← F.mul_assoc (F.inv s) s,
          F.inv_mul_cancel hs, F.one_mul, F.mul_inv_cancel hu, F.one_mul]
    refine ⟨a', ?_, ?_⟩
    · rw [cfg.transform_active_iff F hu hs, ha_back]; exact ha
    · rw [cfg.transform_lineY F hu hs, ha_back, hy]
      rw [← F.mul_assoc, F.mul_inv_cancel hs, F.one_mul, F.sub_add_cancel]

/-- Theorem 6 (Affine Symmetry Soundness):
The affine group action `(x, y) ↦ (u*x + v, s*y + t)` (`u, s ≠ 0`) preserves simplicity,
rainbow-C4 validity, and exact incidence count. -/
theorem symmetry_preserves_valid {u s v t : Fin p} (hu : u ≠ F.zero) (hs : s ≠ F.zero)
    (hsimp : cfg.IsSimple F) (hrb : (cfg.toBipartite F).AllC4Rainbow) :
    (cfg.transform F u s v t).IsSimple F ∧
    ((cfg.transform F u s v t).toBipartite F).AllC4Rainbow ∧
    (cfg.transform F u s v t).incidenceCount F = cfg.incidenceCount F := by
  have hus : F.mul u (F.inv s) ≠ F.zero := F.mul_ne_zero hu (F.inv_ne_zero hs)
  have hsimp' : (cfg.transform F u s v t).IsSimple F := by
    intro a₁' a₂' x' h1 h2 hy
    rw [cfg.transform_active_iff F hu hs] at h1 h2
    rw [cfg.transform_lineY F hu hs, cfg.transform_lineY F hu hs] at hy
    have hline := F.mul_left_cancel hs (F.add_right_cancel hy)
    have haeq := hsimp _ _ _ h1 h2 hline
    exact F.mul_left_cancel hus haeq
  have hrb' : ((cfg.transform F u s v t).toBipartite F).AllC4Rainbow := by
    rw [rainbow_iff_four_clause F _ hsimp']
    have hfc := (cfg.rainbow_iff_four_clause F hsimp).mp hrb
    intro a' x₁' x₂' hx' ha1' ha2' hocc21' hocc12'
    rw [cfg.transform_active_iff F hu hs] at ha1' ha2'
    rw [cfg.transform_occupied_iff F hu hs] at hocc21' hocc12'
    rw [cfg.transform_lineY F hu hs] at hocc21' hocc12'
    have hsimp_y : ∀ z, F.mul (F.inv s) (F.sub (F.add (F.mul s z) t) t) = z := by
      intro z; rw [F.add_sub_cancel, ← F.mul_assoc, F.inv_mul_cancel hs, F.one_mul]
    rw [hsimp_y] at hocc21' hocc12'
    have hx_ne : F.mul (F.inv u) (F.sub x₁' v) ≠ F.mul (F.inv u) (F.sub x₂' v) := by
      intro heq
      have hsub := F.mul_left_cancel (F.inv_ne_zero hu) heq
      have h1 := congrArg (fun z => F.add z v) hsub
      dsimp only at h1
      rw [F.sub_add_cancel, F.sub_add_cancel] at h1
      exact hx' h1
    exact hfc _ _ _ hx_ne ha1' ha2' hocc21' hocc12'
  have hcnt : (cfg.transform F u s v t).incidenceCount F = cfg.incidenceCount F := by
    let phiA (a' : Fin p) : Fin p := F.mul (F.mul u (F.inv s)) a'
    let psiA (a : Fin p) : Fin p := F.mul (F.mul s (F.inv u)) a
    have hA_inv : ∀ a', psiA (phiA a') = a' := by
      intro a'; dsimp only [phiA, psiA]
      rw [← F.mul_assoc, F.mul_assoc s (F.inv u), ← F.mul_assoc (F.inv u) u,
          F.inv_mul_cancel hu, F.one_mul, F.mul_inv_cancel hs, F.one_mul]
    have hA_inv' : ∀ a, phiA (psiA a) = a := by
      intro a; dsimp only [phiA, psiA]
      rw [← F.mul_assoc, F.mul_assoc u (F.inv s), ← F.mul_assoc (F.inv s) s,
          F.inv_mul_cancel hs, F.one_mul, F.mul_inv_cancel hu, F.one_mul]
    let phiX (x' : Fin p) : Fin p := F.mul (F.inv u) (F.sub x' v)
    let psiX (x : Fin p) : Fin p := F.add (F.mul u x) v
    have hX_inv : ∀ x', psiX (phiX x') = x' := by
      intro x'; dsimp only [phiX, psiX]
      rw [← F.mul_assoc, F.mul_inv_cancel hu, F.one_mul, F.sub_add_cancel]
    have hX_inv' : ∀ x, phiX (psiX x) = x := by
      intro x; dsimp only [phiX, psiX]
      rw [F.add_sub_cancel, ← F.mul_assoc, F.inv_mul_cancel hu, F.one_mul]
    have hflat : ∀ (P : Fin p → Fin p → Bool),
        sumFin p (fun a => countFin p (fun x => P a x)) =
        ((List.finRange p).flatMap (fun a => (List.finRange p).map (fun x => (a, x)))).countP
          (fun q => P q.1 q.2) := by
      intro P
      unfold sumFin countFin
      have hl : ∀ (l : List (Fin p)),
          (l.map (fun a => (List.finRange p).countP (P a))).sum =
          (l.flatMap (fun a => (List.finRange p).map (fun x => (a, x)))).countP (fun q => P q.1 q.2) := by
        intro l
        induction l with
        | nil => simp
        | cons a tl ih =>
          simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.countP_append,
                     List.countP_map, ih]
          rfl
      exact hl (List.finRange p)
    unfold incidenceCount
    rw [hflat, hflat]
    let allPairs := (List.finRange p).flatMap (fun a => (List.finRange p).map (fun x => (a, x)))
    have hmem_all : ∀ q : Fin p × Fin p, q ∈ allPairs := by
      intro ⟨a, x⟩
      exact List.mem_flatMap.mpr ⟨a, mem_finRange a, List.mem_map.mpr ⟨x, mem_finRange x, rfl⟩⟩
    have hnd_all : allPairs.Nodup := by
      have hgen : ∀ (l : List (Fin p)), l.Nodup →
          (l.flatMap (fun a => (List.finRange p).map (fun x => (a, x)))).Nodup := by
        intro l hnd
        induction l with
        | nil => simp
        | cons a tl ih =>
          rw [List.nodup_cons] at hnd
          simp only [List.flatMap_cons, List.nodup_append]
          refine ⟨?_, ih hnd.2, ?_⟩
          · apply nodup_map_of_injOn (nodup_finRange p)
            intro x₁ _ x₂ _ h; exact (Prod.mk.inj h).2
          · intro q₁ hq₁ q₂ hq₂ heq
            subst heq
            rw [List.mem_map] at hq₁
            rw [List.mem_flatMap] at hq₂
            rcases hq₁ with ⟨x₁, _, rfl⟩
            rcases hq₂ with ⟨a₂, ha₂, hq₂'⟩
            rw [List.mem_map] at hq₂'
            rcases hq₂' with ⟨x₂, _, hEq⟩
            have : a = a₂ := (Prod.mk.inj hEq).1.symm
            exact hnd.1 (this ▸ ha₂)
      exact hgen (List.finRange p) (nodup_finRange p)
    apply Nat.le_antisymm
    · apply countP_le_of_inj allPairs allPairs _ _ hnd_all (fun q => (phiA q.1, phiX q.2))
      · intro q _ _; exact hmem_all _
      · intro q _ hq; rwa [cfg.transform_active_iff F hu hs] at hq
      · intro q₁ _ q₂ _ _ _ heq
        have h1 := congrArg psiA (Prod.mk.inj heq).1
        have h2 := congrArg psiX (Prod.mk.inj heq).2
        rw [hA_inv, hA_inv] at h1; rw [hX_inv, hX_inv] at h2
        exact Prod.ext h1 h2
    · apply countP_le_of_inj allPairs allPairs _ _ hnd_all (fun q => (psiA q.1, psiX q.2))
      · intro q _ _; exact hmem_all _
      · intro q _ hq
        change (cfg.transform F u s v t).active F (psiA q.1) (psiX q.2) = true
        rw [cfg.transform_active_iff F hu hs]
        change cfg.active F (phiA (psiA q.1)) (phiX (psiX q.2)) = true
        rw [hA_inv', hX_inv']; exact hq
      · intro q₁ _ q₂ _ _ _ heq
        have h1 := congrArg phiA (Prod.mk.inj heq).1
        have h2 := congrArg phiX (Prod.mk.inj heq).2
        rw [hA_inv', hA_inv'] at h1; rw [hX_inv', hX_inv'] at h2
        exact Prod.ext h1 h2
  exact ⟨hsimp', hrb', hcnt⟩

end AffineConfig

/-! ## Section 5: Exact Equivalence between β ≡ 0 and Torus Square-Free Subsets -/

/-- A primitive root / discrete-log isomorphism between `(Z/(p-1)Z, +)` and `(F_p^×, *)`. -/
structure PrimitiveRoot (p : Nat) (F : PrimeField p) where
  pow : Fin (p - 1) → Fin p
  dlog : Fin p → Fin (p - 1)
  pow_ne_zero : ∀ i, pow i ≠ F.zero
  dlog_pow : ∀ i, dlog (pow i) = i
  pow_dlog : ∀ x, x ≠ F.zero → pow (dlog x) = x
  pow_add : ∀ i j : Fin (p - 1),
    pow ⟨(i.val + j.val) % (p - 1), Nat.mod_lt _ (by have := F.hp; omega)⟩ =
    F.mul (pow i) (pow j)

/-- A subset `S` of the torus `Z_n²` is axis-parallel square-free iff no four corners
`(i, j), (i+d, j), (i, j+d), (i+d, j+d)` with `d ≠ 0` all lie in `S`. -/
def TorusSquareFree (n : Nat) (hn : 0 < n) (S : Fin n → Fin n → Bool) : Prop :=
  ∀ i j d : Fin n, d.val ≠ 0 →
    ¬(S i j = true ∧
      S ⟨(i.val + d.val) % n, Nat.mod_lt _ hn⟩ j = true ∧
      S i ⟨(j.val + d.val) % n, Nat.mod_lt _ hn⟩ = true ∧
      S ⟨(i.val + d.val) % n, Nat.mod_lt _ hn⟩ ⟨(j.val + d.val) % n, Nat.mod_lt _ hn⟩ = true)

/-- Given a `β ≡ 0` affine configuration `cfg`, extract the torus subset `S(i, j)`
indicating whether the edge `(g^i, g^j)` (of unique slope `g^{j-i}`) is present. -/
def betaZeroTorusSet {p : Nat} (F : PrimeField p) (G : PrimitiveRoot p F)
    (cfg : AffineConfig p) : Fin (p - 1) → Fin (p - 1) → Bool :=
  fun i j =>
    let a := F.mul (G.pow j) (F.inv (G.pow i))
    cfg.active F a (G.pow i)

/-- Theorem 7a (Origin Isolation for β ≡ 0):
When `β ≡ 0`, row 0 and column 0 can only contain the single edge `(0, 0)` (no edge
`(0, y)` with `y ≠ 0` or `(x, 0)` with `x ≠ 0` exists), and `(0, 0)` never lies on any C4. -/
theorem betaZero_origin_isolated {p : Nat} (F : PrimeField p) (cfg : AffineConfig p)
    (hbeta : ∀ a, cfg.beta a = F.zero) :
    (∀ y, y ≠ F.zero → (cfg.toBipartite F).hasEdge F.zero y = false) ∧
    (∀ x, x ≠ F.zero → (cfg.toBipartite F).hasEdge x F.zero = false) ∧
    (∀ x₂ y₂, x₂ ≠ F.zero → y₂ ≠ F.zero →
      ¬((cfg.toBipartite F).hasEdge F.zero F.zero = true ∧
        (cfg.toBipartite F).hasEdge F.zero y₂ = true ∧
        (cfg.toBipartite F).hasEdge x₂ F.zero = true ∧
        (cfg.toBipartite F).hasEdge x₂ y₂ = true)) := by
  have hrow0 : ∀ y, y ≠ F.zero → (cfg.toBipartite F).hasEdge F.zero y = false := by
    intro y hy
    rw [cfg.toBipartite_hasEdge_eq_occupied]
    cases ho : cfg.occupied F F.zero y with
    | false => rfl
    | true =>
      obtain ⟨a, _, hline⟩ := (cfg.occupied_iff F F.zero y).mp ho
      unfold AffineConfig.lineY at hline
      rw [F.mul_zero, hbeta a, F.add_zero] at hline
      exact absurd hline.symm hy
  have hcol0 : ∀ x, x ≠ F.zero → (cfg.toBipartite F).hasEdge x F.zero = false := by
    intro x hx
    rw [cfg.toBipartite_hasEdge_eq_occupied]
    cases ho : cfg.occupied F x F.zero with
    | false => rfl
    | true =>
      obtain ⟨a, ha, hline⟩ := (cfg.occupied_iff F x F.zero).mp ho
      have ha0 : a ≠ F.zero := by
        simp only [AffineConfig.active, Bool.and_eq_true, decide_eq_true_eq] at ha; exact ha.1
      unfold AffineConfig.lineY at hline
      rw [hbeta a, F.add_zero] at hline
      exact absurd hline (F.mul_ne_zero ha0 hx)
  refine ⟨hrow0, hcol0, ?_⟩
  intro x₂ y₂ _ hy₂ ⟨_, h02, _, _⟩
  rw [hrow0 y₂ hy₂] at h02
  contradiction

/-- Theorem 7b (Exact Equivalence: β ≡ 0 Affine Rainbow-C4 ↔ Torus Square-Free):
For a simple `β ≡ 0` affine configuration over `F_p` with primitive root `G`,
every C4 is rainbow **if and only if** the extracted torus subset `betaZeroTorusSet F G cfg`
on `Z_{p-1}²` contains no axis-parallel square. -/
theorem betaZero_iff_torusSquareFree {p : Nat} (F : PrimeField p) (G : PrimitiveRoot p F)
    (cfg : AffineConfig p) (hbeta : ∀ a, cfg.beta a = F.zero) (hsimp : cfg.IsSimple F) :
    (cfg.toBipartite F).AllC4Rainbow ↔
    TorusSquareFree (p - 1) (by have := F.hp; omega) (betaZeroTorusSet F G cfg) := by
  have hpos : 0 < p - 1 := by have := F.hp; omega
  have hocc_nz : ∀ i j : Fin (p - 1),
      cfg.occupied F (G.pow i) (G.pow j) = true ↔
      betaZeroTorusSet F G cfg i j = true := by
    intro i j
    rw [cfg.occupied_iff]
    unfold betaZeroTorusSet
    dsimp only
    constructor
    · rintro ⟨a, ha, hline⟩
      unfold AffineConfig.lineY at hline
      rw [hbeta a, F.add_zero] at hline
      have ha_eq : a = F.mul (G.pow j) (F.inv (G.pow i)) := by
        rw [← hline, F.mul_assoc, F.mul_inv_cancel (G.pow_ne_zero i), F.mul_one]
      rwa [← ha_eq]
    · intro hact
      refine ⟨F.mul (G.pow j) (F.inv (G.pow i)), hact, ?_⟩
      unfold AffineConfig.lineY
      rw [hbeta, F.add_zero, F.mul_assoc, F.inv_mul_cancel (G.pow_ne_zero i), F.mul_one]
  rw [cfg.rainbow_iff_four_clause F hsimp]
  constructor
  · intro hfc i j d hd
    let i' : Fin (p - 1) := ⟨(i.val + d.val) % (p - 1), Nat.mod_lt _ hpos⟩
    let j' : Fin (p - 1) := ⟨(j.val + d.val) % (p - 1), Nat.mod_lt _ hpos⟩
    rintro ⟨hij, hi'j, hij', hi'j'⟩
    have hi_ne : i ≠ i' := by
      intro heq
      have hval : i.val = (i.val + d.val) % (p - 1) := congrArg Fin.val heq
      have hdlt : d.val < p - 1 := d.isLt
      have hilt : i.val < p - 1 := i.isLt
      by_cases hsum : i.val + d.val < p - 1
      · rw [Nat.mod_eq_of_lt hsum] at hval; omega
      · have hsub : (i.val + d.val) % (p - 1) = i.val + d.val - (p - 1) := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hsub] at hval; omega
    have hx_ne : G.pow i ≠ G.pow i' := fun heq => hi_ne (by
      have := congrArg G.dlog heq; rwa [G.dlog_pow, G.dlog_pow] at this)
    let a := F.mul (G.pow j) (F.inv (G.pow i))
    have ha_same : F.mul (G.pow j') (F.inv (G.pow i')) = a := by
      have hgj' : G.pow j' = F.mul (G.pow j) (G.pow d) := G.pow_add j d
      have hgi' : G.pow i' = F.mul (G.pow i) (G.pow d) := G.pow_add i d
      apply F.mul_right_cancel (G.pow_ne_zero i')
      rw [F.mul_assoc, F.inv_mul_cancel (G.pow_ne_zero i'), F.mul_one, hgj', hgi']
      dsimp only [a]
      rw [← F.mul_assoc, F.mul_assoc (G.pow j), F.inv_mul_cancel (G.pow_ne_zero i), F.mul_one]
    have hact1 : cfg.active F a (G.pow i) = true := hij
    have hact2 : cfg.active F a (G.pow i') = true := by
      unfold betaZeroTorusSet at hi'j'; dsimp only at hi'j'; rwa [ha_same] at hi'j'
    have hline1 : cfg.lineY F a (G.pow i) = G.pow j := by
      unfold AffineConfig.lineY; rw [hbeta, F.add_zero]
      dsimp only [a]; rw [F.mul_assoc, F.inv_mul_cancel (G.pow_ne_zero i), F.mul_one]
    have hline2 : cfg.lineY F a (G.pow i') = G.pow j' := by
      unfold AffineConfig.lineY; rw [hbeta, F.add_zero, ← ha_same]
      rw [F.mul_assoc, F.inv_mul_cancel (G.pow_ne_zero i'), F.mul_one]
    have hocc21 : cfg.occupied F (G.pow i') (cfg.lineY F a (G.pow i)) = true := by
      rw [hline1]; exact (hocc_nz i' j).mpr hi'j
    have hocc12 : cfg.occupied F (G.pow i) (cfg.lineY F a (G.pow i')) = true := by
      rw [hline2]; exact (hocc_nz i j').mpr hij'
    exact hfc a (G.pow i) (G.pow i') hx_ne hact1 hact2 hocc21 hocc12
  · intro hsq a x₁ x₂ hx ha1 ha2 hocc21 hocc12
    have ha0 : a ≠ F.zero := by
      simp only [AffineConfig.active, Bool.and_eq_true, decide_eq_true_eq] at ha1; exact ha1.1
    have hx1_nz : x₁ ≠ F.zero := by
      intro h0; subst h0
      have hy1 : cfg.lineY F a F.zero = F.zero := by
        unfold AffineConfig.lineY; rw [F.mul_zero, hbeta, F.add_zero]
      rw [hy1] at hocc21
      have := (betaZero_origin_isolated F cfg hbeta).2.1 x₂ hx.symm
      rw [cfg.toBipartite_hasEdge_eq_occupied] at this
      rw [this] at hocc21; contradiction
    have hx2_nz : x₂ ≠ F.zero := by
      intro h0; subst h0
      have hy2 : cfg.lineY F a F.zero = F.zero := by
        unfold AffineConfig.lineY; rw [F.mul_zero, hbeta, F.add_zero]
      rw [hy2] at hocc12
      have := (betaZero_origin_isolated F cfg hbeta).2.1 x₁ hx
      rw [cfg.toBipartite_hasEdge_eq_occupied] at this
      rw [this] at hocc12; contradiction
    let i := G.dlog x₁
    let i' := G.dlog x₂
    have hpi : G.pow i = x₁ := G.pow_dlog x₁ hx1_nz
    have hpi' : G.pow i' = x₂ := G.pow_dlog x₂ hx2_nz
    have hy1_nz : cfg.lineY F a x₁ ≠ F.zero := by
      unfold AffineConfig.lineY; rw [hbeta, F.add_zero]; exact F.mul_ne_zero ha0 hx1_nz
    have hy2_nz : cfg.lineY F a x₂ ≠ F.zero := by
      unfold AffineConfig.lineY; rw [hbeta, F.add_zero]; exact F.mul_ne_zero ha0 hx2_nz
    let j := G.dlog (cfg.lineY F a x₁)
    let j' := G.dlog (cfg.lineY F a x₂)
    have hpj : G.pow j = cfg.lineY F a x₁ := G.pow_dlog _ hy1_nz
    have hpj' : G.pow j' = cfg.lineY F a x₂ := G.pow_dlog _ hy2_nz
    let d : Fin (p - 1) := ⟨(i'.val + (p - 1 - i.val)) % (p - 1), Nat.mod_lt _ hpos⟩
    have hi_ne : i ≠ i' := fun heq => hx (by rw [← hpi, ← hpi', heq])
    have hd_nz : d.val ≠ 0 := by
      intro h0
      have hi1 : i.val < p - 1 := i.isLt
      have hi2 : i'.val < p - 1 := i'.isLt
      have hval : (i'.val + (p - 1 - i.val)) % (p - 1) = 0 := h0
      by_cases hle : i.val ≤ i'.val
      · have heq : i'.val + (p - 1 - i.val) = (i'.val - i.val) + (p - 1) := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval
        exact hi_ne (Fin.ext (by omega))
      · rw [Nat.mod_eq_of_lt (by omega)] at hval
        omega
    have hi'_eq : (⟨(i.val + d.val) % (p - 1), Nat.mod_lt _ hpos⟩ : Fin (p - 1)) = i' := by
      apply Fin.ext
      dsimp only [d]
      rw [Nat.add_mod_mod]
      have hi1 : i.val < p - 1 := i.isLt
      have hi2 : i'.val < p - 1 := i'.isLt
      have hsum : i.val + (i'.val + (p - 1 - i.val)) = i'.val + (p - 1) := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hi2]
    have hj'_eq : (⟨(j.val + d.val) % (p - 1), Nat.mod_lt _ hpos⟩ : Fin (p - 1)) = j' := by
      have hpow_eq :
          G.pow ⟨(j.val + d.val) % (p - 1), Nat.mod_lt _ hpos⟩ = G.pow j' := by
        rw [G.pow_add, hpj, hpj']
        unfold AffineConfig.lineY
        rw [hbeta, F.add_zero, F.add_zero]
        have hx2_eq : x₂ = F.mul x₁ (G.pow d) := by
          rw [← hpi', ← hi'_eq, G.pow_add, hpi]
        rw [hx2_eq, F.mul_assoc]
      have := congrArg G.dlog hpow_eq
      rwa [G.dlog_pow, G.dlog_pow] at this
    have hij : betaZeroTorusSet F G cfg i j = true := by
      rw [← hocc_nz, hpi, hpj]; exact (cfg.occupied_iff F x₁ _).mpr ⟨a, ha1, rfl⟩
    have hi'j : betaZeroTorusSet F G cfg i' j = true := by
      rw [← hocc_nz, hpi', hpj]; exact hocc21
    have hij' : betaZeroTorusSet F G cfg i j' = true := by
      rw [← hocc_nz, hpi, hpj']; exact hocc12
    have hi'j' : betaZeroTorusSet F G cfg i' j' = true := by
      rw [← hocc_nz, hpi', hpj']; exact (cfg.occupied_iff F x₂ _).mpr ⟨a, ha2, rfl⟩
    have hcontra := hsq i j d hd_nz
    rw [hi'_eq, hj'_eq] at hcontra
    exact hcontra ⟨hij, hi'j, hij', hi'j'⟩

/-! ## Axiom Audit -/

#print axioms BipartiteColoring.allC4Rainbow_iff_opposite
#print axioms BipartiteColoring.pair_inequality
#print axioms BipartiteColoring.global_counting_bound
#print axioms AffineConfig.toBipartite_isProper
#print axioms AffineConfig.rainbow_iff_four_clause
#print axioms AffineConfig.symmetry_preserves_valid
#print axioms betaZero_origin_isolated
#print axioms betaZero_iff_torusSquareFree

end Erdos810Affine
