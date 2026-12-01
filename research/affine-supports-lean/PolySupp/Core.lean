import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Affine coloured graphs, condition B and the crossed-involution count

This file is purely finite and combinatorial.  It uses no analytic input.
-/

set_option autoImplicit false

open Finset

namespace PolySupp

/-- Condition B for a simple graph `G` with colour function `C` on unordered pairs (only the
values on edges of `G` matter): the colouring is proper and every 4-cycle is rainbow, that is,
the four edges of every 4-cycle have four different colours. -/
structure PropertyB {V K : Type*} (G : SimpleGraph V) (C : Sym2 V → K) : Prop where
  proper : ∀ u v w : V, G.Adj u v → G.Adj u w → C s(u, v) = C s(u, w) → v = w
  rainbow : ∀ v : Fin 4 → V, Function.Injective v → (∀ i, G.Adj (v i) (v (i + 1))) →
    Function.Injective fun i => C s(v i, v (i + 1))

/-- The data of a partial affine colouring over a field `F`: a finite set `A` of nonzero slopes
(one colour for each slope), an intercept `b a` and a finite set `dom a` of rows for each slope.
Colour `a` selects the edges from row `x` to column `a * x + b a` with `x ∈ dom a`. -/
structure Palette (F : Type*) [Field F] where
  A : Finset Fˣ
  b : Fˣ → F
  dom : Fˣ → Finset F

namespace Palette

variable {F : Type*} [Field F] (P : Palette F)

/-- The affine map `σ_a(x) = a x + b(a)`. -/
def line (a : Fˣ) (x : F) : F := (a : F) * x + P.b a

/-- Colour `a` joins row `x` to column `y`. -/
def Edge (a : Fˣ) (x y : F) : Prop := a ∈ P.A ∧ x ∈ P.dom a ∧ P.line a x = y

/-- The bipartite graph of the selected edges; rows are `Sum.inl x`, columns are `Sum.inr y`. -/
def graph : SimpleGraph (F ⊕ F) where
  Adj u v := (∃ a x y, P.Edge a x y ∧ u = Sum.inl x ∧ v = Sum.inr y) ∨
    (∃ a x y, P.Edge a x y ∧ v = Sum.inl x ∧ u = Sum.inr y)
  symm := by
    rintro u v (h | h)
    · exact Or.inr h
    · exact Or.inl h
  loopless := by
    rintro u (⟨a, x, y, -, h1, h2⟩ | ⟨a, x, y, -, h1, h2⟩) <;> simp [h1] at h2

/-- The selected coloured graph satisfies condition B: there is a colour function which gives
every selected edge its slope (so no two colours share an edge: the graph is simple), which is
proper, and for which every 4-cycle is rainbow. -/
def CondB : Prop :=
  ∃ C : Sym2 (F ⊕ F) → Fˣ, (∀ a x y, P.Edge a x y → C s(Sum.inl x, Sum.inr y) = a) ∧
    PropertyB P.graph C

/-- `m`, the number of selected coloured edges. -/
def m : ℕ := ∑ a ∈ P.A, (P.dom a).card

/-- `d`, the number of colours. -/
def d : ℕ := P.A.card

variable {P}

theorem line_injective (a : Fˣ) : Function.Injective (P.line a) := by
  intro x z h
  have h1 : (a : F) * x = (a : F) * z := by
    have := h
    simp only [line] at this
    exact add_right_cancel this
  exact mul_left_cancel₀ a.ne_zero h1

theorem Edge.adj {a : Fˣ} {x y : F} (h : P.Edge a x y) :
    P.graph.Adj (Sum.inl x) (Sum.inr y) := Or.inl ⟨a, x, y, h, rfl, rfl⟩

/-- Simplicity: an edge has only one colour. -/
theorem CondB.simple (hB : P.CondB) {a c : Fˣ} {x y : F} (h : P.Edge a x y) (h' : P.Edge c x y) :
    a = c := by
  obtain ⟨C, hC, -⟩ := hB
  rw [← hC a x y h, hC c x y h']

/-- The only consequence of condition B needed below: a 4-cycle has no two opposite edges of
the same colour. -/
theorem CondB.opposite (hB : P.CondB) {a c e : Fˣ} {x z : F} (ha : a ∈ P.A)
    (hx : x ∈ P.dom a) (hz : z ∈ P.dom a) (hc : P.Edge c x (P.line a z))
    (he : P.Edge e z (P.line a x)) : x = z := by
  by_contra hne
  obtain ⟨C, hC, hP⟩ := hB
  have h0 : P.Edge a x (P.line a x) := ⟨ha, hx, rfl⟩
  have h2 : P.Edge a z (P.line a z) := ⟨ha, hz, rfl⟩
  have hline : P.line a x ≠ P.line a z := fun h => hne (line_injective a h)
  let v : Fin 4 → F ⊕ F := ![Sum.inl x, Sum.inr (P.line a x), Sum.inl z, Sum.inr (P.line a z)]
  have hv : Function.Injective v := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [v, Ne.symm hne, Ne.symm hline]
  have hadj : ∀ i, P.graph.Adj (v i) (v (i + 1)) := by
    intro i
    fin_cases i
    · exact h0.adj
    · exact he.adj.symm
    · exact h2.adj
    · exact hc.adj.symm
  have hinj := hP.rainbow v hv hadj
  have hcol : C s(v 0, v (0 + 1)) = C s(v 2, v (2 + 1)) := by
    have e0 : C s(v 0, v (0 + 1)) = a := hC a x _ h0
    have e2 : C s(v 2, v (2 + 1)) = a := hC a z _ h2
    rw [e0, e2]
  have := hinj hcol
  exact absurd this (by decide)

variable (P) [DecidableEq F]

/-- The set of selected edges in the plane `F × F`. -/
def E : Finset (F × F) := P.A.biUnion fun a => (P.dom a).image fun x => (x, P.line a x)

/-- The crossed involution `τ_a(x, y) = ((y - b(a)) / a, a x + b(a))`. -/
def tau (a : Fˣ) (u : F × F) : F × F :=
  (((a⁻¹ : Fˣ) : F) * (u.2 - P.b a), (a : F) * u.1 + P.b a)

/-- `⟨1_E, S_A 1_E⟩`: the number of pairs `(a, u)` with `a ∈ A`, `u ∈ E` and `τ_a u ∈ E`. -/
def T : ℕ := ∑ a ∈ P.A, (P.E.filter fun u => P.tau a u ∈ P.E).card

variable {P}

theorem mem_E {x y : F} : (x, y) ∈ P.E ↔ ∃ a, P.Edge a x y := by
  simp only [E, mem_biUnion, mem_image, Prod.mk.injEq, Edge]
  constructor
  · rintro ⟨a, ha, x', hx', rfl, rfl⟩
    exact ⟨a, ha, hx', rfl⟩
  · rintro ⟨a, ha, hx, rfl⟩
    exact ⟨a, ha, x, hx, rfl, rfl⟩

omit [DecidableEq F] in
theorem tau_tau (a : Fˣ) (u : F × F) : P.tau a (P.tau a u) = u := by
  ext
  · simp [tau]
  · simp [tau]

omit [DecidableEq F] in
theorem tau_line (a : Fˣ) (x z : F) : P.tau a (x, P.line a z) = (z, P.line a x) := by
  simp [tau, line]

omit [DecidableEq F] in
theorem tau_injective (a : Fˣ) : Function.Injective (P.tau a) :=
  Function.LeftInverse.injective (tau_tau a)

/-- The size of the edge set is `m = ∑ |D_a|` when the graph is simple. -/
theorem card_E (hB : P.CondB) : P.E.card = P.m := by
  unfold E m
  rw [card_biUnion]
  · refine sum_congr rfl fun a _ => card_image_of_injective _ fun x z h => (Prod.mk.inj h).1
  · intro a ha c hc hne
    rw [Function.onFun, disjoint_left]
    intro u hu hu'
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    obtain ⟨z, hz, h⟩ := mem_image.mp hu'
    obtain ⟨rfl, h2⟩ := Prod.mk.inj h
    exact hne (hB.simple ⟨ha, hx, rfl⟩ ⟨hc, hz, h2⟩)

/-- A row meets at most `d` selected edges. -/
theorem card_row_le (x : F) : (P.E.filter fun u => u.1 = x).card ≤ P.d := by
  have hsub : (P.E.filter fun u => u.1 = x) ⊆ P.A.image fun a => (x, P.line a x) := by
    rintro ⟨x', y⟩ hu
    obtain ⟨huE, hx⟩ := mem_filter.mp hu
    obtain ⟨a, ha, -, hy⟩ := mem_E.mp huE
    simp only at hx
    subst hx hy
    exact mem_image.mpr ⟨a, ha, rfl⟩
  exact (card_le_card hsub).trans card_image_le

theorem card_rows_le (S : Finset F) : (P.E.filter fun u => u.1 ∈ S).card ≤ S.card * P.d := by
  have hsub : (P.E.filter fun u => u.1 ∈ S) ⊆ S.biUnion fun x => P.E.filter fun u => u.1 = x := by
    intro u hu
    obtain ⟨hu, hS⟩ := mem_filter.mp hu
    exact mem_biUnion.mpr ⟨u.1, hS, mem_filter.mpr ⟨hu, rfl⟩⟩
  calc _ ≤ _ := card_le_card hsub
    _ ≤ ∑ x ∈ S, (P.E.filter fun u => u.1 = x).card := card_biUnion_le
    _ ≤ ∑ _x ∈ S, P.d := sum_le_sum fun x _ => card_row_le x
    _ = S.card * P.d := by rw [sum_const, smul_eq_mul]

theorem fst_mem_of_mem_E {X : Finset F} (hX : ∀ a ∈ P.A, P.dom a ⊆ X) {u : F × F}
    (hu : u ∈ P.E) : u.1 ∈ X := by
  obtain ⟨x, y⟩ := u
  obtain ⟨a, ha, hx, -⟩ := mem_E.mp hu
  exact hX a ha hx

/-- The transitions of one colour. -/
theorem card_transitions_le (hB : P.CondB) {X : Finset F} (hX : ∀ a ∈ P.A, P.dom a ⊆ X)
    {a : Fˣ} (ha : a ∈ P.A) :
    (P.E.filter fun u => P.tau a u ∈ P.E).card ≤
      (P.dom a).card + 2 * (P.d * (X \ P.dom a).card) := by
  set S := P.E.filter fun u => P.tau a u ∈ P.E with hS
  set M := X \ P.dom a with hM
  set L := (P.dom a).image fun x => (x, P.line a x) with hL
  set B1 := P.E.filter fun u => u.1 ∈ M with hB1
  set B2 := S.filter fun u => (P.tau a u).1 ∈ M with hB2
  have hcover : S ⊆ L ∪ (B1 ∪ B2) := by
    intro u hu
    obtain ⟨huE, htE⟩ := mem_filter.mp hu
    obtain ⟨x, y⟩ := u
    -- write the column as `σ_a(z)`
    obtain ⟨z, rfl⟩ : ∃ z, P.line a z = y :=
      ⟨((a⁻¹ : Fˣ) : F) * (y - P.b a), by simp [line]⟩
    have htE' : (z, P.line a x) ∈ P.E := by rw [← tau_line]; exact htE
    have hxX : x ∈ X := fst_mem_of_mem_E hX huE
    have hzX : z ∈ X := fst_mem_of_mem_E hX htE'
    by_cases hx : x ∈ P.dom a
    · by_cases hz : z ∈ P.dom a
      · obtain ⟨c, hc⟩ := mem_E.mp huE
        obtain ⟨e, he⟩ := mem_E.mp htE'
        have hxz : x = z := hB.opposite ha hx hz hc he
        subst hxz
        exact mem_union_left _ (mem_image.mpr ⟨x, hx, rfl⟩)
      · refine mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hu, ?_⟩))
        rw [tau_line]
        exact mem_sdiff.mpr ⟨hzX, hz⟩
    · refine mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨huE, ?_⟩))
      exact mem_sdiff.mpr ⟨hxX, hx⟩
  have h1 : L.card ≤ (P.dom a).card := card_image_le
  have h2 : B1.card ≤ M.card * P.d := card_rows_le M
  have h3 : B2.card ≤ M.card * P.d := by
    refine le_trans ?_ (card_rows_le (P := P) M)
    refine card_le_card_of_injOn (P.tau a) ?_ (tau_injective a).injOn
    intro u hu
    obtain ⟨hu, hM'⟩ := mem_filter.mp (mem_coe.mp hu)
    exact mem_coe.mpr (mem_filter.mpr ⟨(mem_filter.mp hu).2, hM'⟩)
  have h4 := card_le_card hcover
  have h5 := card_union_le L (B1 ∪ B2)
  have h6 := card_union_le B1 B2
  have h7 : M.card * P.d = P.d * M.card := mul_comm _ _
  omega

/-- **The crossed-involution estimate** (equation (2) of the note):
`⟨1_E, S_A 1_E⟩ ≤ m + 2 d R`, where `R = ∑ |X \ D_a|` counts the missing incidences. -/
theorem T_le (hB : P.CondB) {X : Finset F} (hX : ∀ a ∈ P.A, P.dom a ⊆ X) :
    P.T ≤ P.m + 2 * (P.d * ∑ a ∈ P.A, (X \ P.dom a).card) := by
  calc P.T ≤ ∑ a ∈ P.A, ((P.dom a).card + 2 * (P.d * (X \ P.dom a).card)) :=
        sum_le_sum fun a ha => card_transitions_le hB hX ha
    _ = P.m + 2 * (P.d * ∑ a ∈ P.A, (X \ P.dom a).card) := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, m]

/-- The actual loops: every selected edge is fixed by the involution of its own colour. -/
theorem m_le_T : P.m ≤ P.T := by
  unfold m T
  refine sum_le_sum fun a ha => ?_
  refine card_le_card_of_injOn (fun x => (x, P.line a x)) ?_ ?_
  · intro x hx
    have hE : (x, P.line a x) ∈ P.E := mem_E.mpr ⟨a, ha, hx, rfl⟩
    refine mem_coe.mpr (mem_filter.mpr ⟨hE, ?_⟩)
    rw [tau_line]
    exact hE
  · intro x _ z _ h
    exact (Prod.mk.inj h).1

/-- For a common support, equality holds in (2). -/
theorem T_eq_of_common (hB : P.CondB) {X : Finset F} (hX : ∀ a ∈ P.A, P.dom a = X) :
    P.T = P.m := by
  refine le_antisymm ?_ m_le_T
  have h := T_le hB (X := X) fun a ha => (hX a ha).le
  have h0 : ∑ a ∈ P.A, (X \ P.dom a).card = 0 := by
    refine sum_eq_zero fun a ha => ?_
    simp [hX a ha]
  simpa [h0] using h

end Palette

end PolySupp
