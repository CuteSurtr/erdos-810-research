/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-!
# Structural lemmas around Erdős Problem 810

This file imports nothing. It contains three groups of elementary lemmas about edge colorings of a
graph. No novelty is claimed for any of them.

1. `cycleTripleSpan_le_seven_of_not_nodupFour` and `isRainbowForC4_of_seven_four_free`. A coloring
   `C` sends each edge `u v` to the triple `{inl u, inl v, inr (C u v)}` in `V ⊕ K`. The four triples
   of a four-cycle that is not rainbow span at most `4 + 3 = 7` points. So if the four triples of
   every *four-cycle* span at least eight points, the coloring is rainbow for `C₄`. This hypothesis
   is only about four-cycles; it is equivalent to the conclusion for symmetric colorings
   (`SemanticAudit.lean`) and it is weaker than `(7, 4)`-freeness of the triple system, which speaks
   about any four triples (`BipartiteHypergraphExtraction.lean` has the implication from the
   global condition, `ProperBipartiteLift.lean` has a separating example). The name
   `isRainbowForC4_of_seven_four_free` is kept for compatibility.
2. `isRainbowForC4_of_bipartite_op`. For a bipartite graph whose edge `u v` gets the color
   `op (val u) (val v)`, where `op` is commutative and left cancellative and `val` is injective on
   each side, adjacent edges of a four-cycle have different colors, so the coloring is rainbow for
   `C₄` as soon as opposite edges of four-cycles have different colors.
3. `sumFiberLengths_le_mul` and `seven_color_alpha_two_obstruction`. If there are at most `r` color
   classes and each has at most `α` edges, there are at most `α * r` edges; with `r = 7` and `α = 2`
   at most `14`. The file contains no statement about independence numbers and no certificate for
   any list of graphs.
-/

universe u v

namespace Erdos810Structural

/-! ### Basic Graph and Rainbow-$C_4$ Definitions -/

/-- A simple graph on vertex type `V`, equipped with a symmetric, irreflexive adjacency relation. -/
structure Graph (V : Type u) where
  Adj : V → V → Prop
  symm : ∀ {u v : V}, Adj u v → Adj v u
  loopless : ∀ (u : V), ¬ Adj u u

/-- Four elements `k₁, k₂, k₃, k₄` are pairwise distinct (`NodupFour k₁ k₂ k₃ k₄`). -/
def NodupFour {K : Type v} (k₁ k₂ k₃ k₄ : K) : Prop :=
  k₁ ≠ k₂ ∧ k₁ ≠ k₃ ∧ k₁ ≠ k₄ ∧ k₂ ≠ k₃ ∧ k₂ ≠ k₄ ∧ k₃ ≠ k₄

instance {K : Type v} [DecidableEq K] (k₁ k₂ k₃ k₄ : K) : Decidable (NodupFour k₁ k₂ k₃ k₄) :=
  inferInstanceAs (Decidable (k₁ ≠ k₂ ∧ k₁ ≠ k₃ ∧ k₁ ≠ k₄ ∧ k₂ ≠ k₃ ∧ k₂ ≠ k₄ ∧ k₃ ≠ k₄))

/-- An edge coloring `C : V → V → K` of a graph `G` is symmetric and rainbow for $C_4$ if
`C u v = C v u` for all `u, v` and every $4$-cycle `a - b - c - d - a` (with `a ≠ c` and `b ≠ d`)
receives four pairwise distinct colors. -/
def IsRainbowForC4 {V : Type u} {K : Type v} (G : Graph V) (C : V → V → K) : Prop :=
  (∀ u v, C u v = C v u) ∧
  ∀ a b c d, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a →
    a ≠ c → b ≠ d → NodupFour (C a b) (C b c) (C c d) (C d a)

/-! ### 1. Triples of a four-cycle -/

/-- Exact cardinality of the set `{x₁, x₂, x₃, x₄}` of distinct elements among 4 elements. -/
def numDistinctFour {α : Type u} [DecidableEq α] (x₁ x₂ x₃ x₄ : α) : Nat :=
  (if x₁ = x₂ ∨ x₁ = x₃ ∨ x₁ = x₄ then 0 else 1) +
  (if x₂ = x₃ ∨ x₂ = x₄ then 0 else 1) +
  (if x₃ = x₄ then 0 else 1) + 1

private theorem ite_zero_one_le (P : Prop) [Decidable P] : (if P then 0 else 1) ≤ 1 := by
  split
  · exact Nat.zero_le 1
  · exact Nat.le_refl 1

/-- Any 4 elements span at most 4 distinct points (`numDistinctFour x₁ x₂ x₃ x₄ ≤ 4`). -/
theorem numDistinctFour_le_four {α : Type u} [DecidableEq α] (x₁ x₂ x₃ x₄ : α) :
    numDistinctFour x₁ x₂ x₃ x₄ ≤ 4 := by
  unfold numDistinctFour
  have h1 := ite_zero_one_le (x₁ = x₂ ∨ x₁ = x₃ ∨ x₁ = x₄)
  have h2 := ite_zero_one_le (x₂ = x₃ ∨ x₂ = x₄)
  have h3 := ite_zero_one_le (x₃ = x₄)
  exact Nat.succ_le_succ (Nat.add_le_add (Nat.add_le_add h1 h2) h3)

private theorem sum3_le_three_1 {a b c : Nat} (ha : a = 0) (hb : b ≤ 1) (hc : c ≤ 1) :
    a + b + c + 1 ≤ 3 := by
  subst ha
  rw [Nat.zero_add]
  exact Nat.succ_le_succ (Nat.add_le_add hb hc)

private theorem sum3_le_three_2 {a b c : Nat} (ha : a ≤ 1) (hb : b = 0) (hc : c ≤ 1) :
    a + b + c + 1 ≤ 3 := by
  subst hb
  rw [Nat.add_zero]
  exact Nat.succ_le_succ (Nat.add_le_add ha hc)

private theorem sum3_le_three_3 {a b c : Nat} (ha : a ≤ 1) (hb : b ≤ 1) (hc : c = 0) :
    a + b + c + 1 ≤ 3 := by
  subst hc
  rw [Nat.add_zero]
  exact Nat.succ_le_succ (Nat.add_le_add ha hb)

/-- If 4 colors `k₁, k₂, k₃, k₄` are NOT pairwise distinct
(`¬ NodupFour k₁ k₂ k₃ k₄`), then they span at most 3 distinct colors
(`numDistinctFour k₁ k₂ k₃ k₄ ≤ 3`). -/
theorem numDistinctFour_le_three_of_not_nodupFour {K : Type v} [DecidableEq K]
    {k₁ k₂ k₃ k₄ : K} (h : ¬ NodupFour k₁ k₂ k₃ k₄) :
    numDistinctFour k₁ k₂ k₃ k₄ ≤ 3 := by
  unfold numDistinctFour
  have i1 := ite_zero_one_le (k₁ = k₂ ∨ k₁ = k₃ ∨ k₁ = k₄)
  have i2 := ite_zero_one_le (k₂ = k₃ ∨ k₂ = k₄)
  have i3 := ite_zero_one_le (k₃ = k₄)
  by_cases h1 : k₁ = k₂ ∨ k₁ = k₃ ∨ k₁ = k₄
  · exact sum3_le_three_1 (if_pos h1) i2 i3
  by_cases h2 : k₂ = k₃ ∨ k₂ = k₄
  · exact sum3_le_three_2 i1 (if_pos h2) i3
  by_cases h3 : k₃ = k₄
  · exact sum3_le_three_3 i1 i2 (if_pos h3)
  exact False.elim (h ⟨fun e => h1 (Or.inl e),
    fun e => h1 (Or.inr (Or.inl e)),
    fun e => h1 (Or.inr (Or.inr e)),
    fun e => h2 (Or.inl e),
    fun e => h2 (Or.inr e),
    h3⟩)

/-- The number of distinct elements in `V ⊕ K` spanned by the 4 lifted edge-color triples
`{inl a, inl b, inr c₁}`, `{inl b, inl c, inr c₂}`, `{inl c, inl d, inr c₃}`,
`{inl d, inl a, inr c₄}` of a 4-cycle `(a, b, c, d)`. -/
def cycleTripleSpan {V : Type u} {K : Type v} [DecidableEq V] [DecidableEq K]
    (C : V → V → K) (a b c d : V) : Nat :=
  numDistinctFour a b c d + numDistinctFour (C a b) (C b c) (C c d) (C d a)

/-- In any non-rainbow $4$-cycle `(a, b, c, d)`, the 4 lifted edge-color triples span at most 7
points (`cycleTripleSpan C a b c d ≤ 7`). -/
theorem cycleTripleSpan_le_seven_of_not_nodupFour {V : Type u} {K : Type v}
    [DecidableEq V] [DecidableEq K] (C : V → V → K) {a b c d : V}
    (h : ¬ NodupFour (C a b) (C b c) (C c d) (C d a)) :
    cycleTripleSpan C a b c d ≤ 7 :=
  Nat.add_le_add (numDistinctFour_le_four a b c d)
    (numDistinctFour_le_three_of_not_nodupFour h)

/-- If `C` is a symmetric edge coloring of `G` such that the 4 lifted edge-color triples of every
$4$-cycle `(a, b, c, d)` span strictly more than 7 points, then `C` is rainbow for $C_4$. The
hypothesis is about four-cycles only, not about arbitrary four triples. -/
theorem isRainbowForC4_of_seven_four_free {V : Type u} {K : Type v}
    [DecidableEq V] [DecidableEq K] (G : Graph V) (C : V → V → K)
    (hsym : ∀ u v, C u v = C v u)
    (h74 : ∀ a b c d, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a →
      a ≠ c → b ≠ d → 7 < cycleTripleSpan C a b c d) :
    IsRainbowForC4 G C := by
  refine ⟨hsym, fun a b c d hab hbc hcd hda hac hbd => ?_⟩
  by_cases hnd : NodupFour (C a b) (C b c) (C c d) (C d a)
  · exact hnd
  · exact False.elim (Nat.not_lt_of_ge
      (cycleTripleSpan_le_seven_of_not_nodupFour C hnd)
      (h74 a b c d hab hbc hcd hda hac hbd))

/-! ### 2. Bipartite colorings by an operation -/

private theorem bool_eq_of_ne_ne : ∀ {x y z : Bool}, x ≠ y → y ≠ z → x = z
  | false, true, false, _, _ => rfl
  | true, false, true, _, _ => rfl
  | false, false, _, h1, _ => False.elim (h1 rfl)
  | true, true, _, h1, _ => False.elim (h1 rfl)
  | _, false, false, _, h2 => False.elim (h2 rfl)
  | _, true, true, _, h2 => False.elim (h2 rfl)

/-- **Bipartite coloring by a commutative cancellative operation.** Let `G` be a bipartite graph with
bipartition `part : V → Bool`, vertex weights `val : V → K` injective on each part, and a commutative
left-cancellative binary operation `op : K → K → K` (such as `+` in any abelian group). Color each
edge `{u, v}` by `op (val u) (val v)`. Then the coloring is symmetric and adjacent edges of a
four-cycle have different colors. So the coloring is rainbow for $C_4$ if in every $4$-cycle
`(a, b, c, d)` the **opposite** edges have different colors. (The converse is immediate from the
definition and is not stated here.) -/
theorem isRainbowForC4_of_bipartite_op {V : Type u} {K : Type v}
    (G : Graph V) (part : V → Bool) (val : V → K) (op : K → K → K)
    (hop_comm : ∀ x y, op x y = op y x)
    (hop_cancel : ∀ x y z, op x y = op x z → y = z)
    (hbip : ∀ {u v}, G.Adj u v → part u ≠ part v)
    (hinj : ∀ {u v}, part u = part v → val u = val v → u = v)
    (hopp : ∀ a b c d, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a →
      a ≠ c → b ≠ d →
      op (val a) (val b) ≠ op (val c) (val d) ∧ op (val b) (val c) ≠ op (val d) (val a)) :
    IsRainbowForC4 G (fun u v => op (val u) (val v)) := by
  refine ⟨fun u v => hop_comm (val u) (val v), fun a b c d hab hbc hcd hda hac hbd => ?_⟩
  have hpac : part a = part c := bool_eq_of_ne_ne (hbip hab) (hbip hbc)
  have hpbd : part b = part d := bool_eq_of_ne_ne (hbip hbc) (hbip hcd)
  obtain ⟨hab_cd, hbc_da⟩ := hopp a b c d hab hbc hcd hda hac hbd
  refine ⟨?_, hab_cd, ?_, ?_, hbc_da, ?_⟩
  · intro heq
    exact hac (hinj hpac (hop_cancel (val b) (val a) (val c) (Eq.trans (hop_comm (val b) (val a)) heq)))
  · intro heq
    exact hbd (hinj hpbd (hop_cancel (val a) (val b) (val d) (Eq.trans heq (hop_comm (val d) (val a)))))
  · intro heq
    exact hbd (hinj hpbd (hop_cancel (val c) (val b) (val d) (Eq.trans (hop_comm (val c) (val b)) heq)))
  · intro heq
    exact hac.symm (hinj hpac.symm (hop_cancel (val d) (val c) (val a) (Eq.trans (hop_comm (val d) (val c)) heq)))

/-! ### 3. Sizes of color classes -/

/-- Sum of the lengths of a list of color fibers (color classes). -/
def sumFiberLengths {α : Type u} : List (List α) → Nat
  | [] => 0
  | f :: fs => sumFiberLengths fs + f.length

/-- If every color class in a list has size at most `alpha`, then the total number of edges in all
color classes is at most `alpha` times the number of classes. -/
theorem sumFiberLengths_le_mul {α : Type u} (fibers : List (List α)) (alpha : Nat)
    (h : ∀ f ∈ fibers, f.length ≤ alpha) :
    sumFiberLengths fibers ≤ alpha * fibers.length := by
  induction fibers with
  | nil => exact Nat.le_refl 0
  | cons f fs ih =>
    have hf : f.length ≤ alpha := h f (List.Mem.head fs)
    have hfs : sumFiberLengths fs ≤ alpha * fs.length :=
      ih (fun g hg => h g (List.Mem.tail f hg))
    exact Nat.add_le_add hfs hf

/-- At most `7` color classes with at most `2` edges each contain at most `14` edges. -/
theorem seven_color_alpha_two_obstruction (fibers : List (List (Nat × Nat)))
    (hlen : fibers.length ≤ 7) (halpha : ∀ f ∈ fibers, f.length ≤ 2) :
    sumFiberLengths fibers ≤ 14 :=
  Nat.le_trans (sumFiberLengths_le_mul fibers 2 halpha) (Nat.mul_le_mul_left 2 hlen)

end Erdos810Structural

#print axioms Erdos810Structural.cycleTripleSpan_le_seven_of_not_nodupFour
#print axioms Erdos810Structural.isRainbowForC4_of_seven_four_free
#print axioms Erdos810Structural.isRainbowForC4_of_bipartite_op
#print axioms Erdos810Structural.sumFiberLengths_le_mul
#print axioms Erdos810Structural.seven_color_alpha_two_obstruction
