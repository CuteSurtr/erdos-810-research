import F1Incidence

/-! # Step 2: links between F1's notions and the package / erdos-lean notions

* `properAtVertices_iff_isProper`: the package's `Erdos810.ProperAtVertices` (Properification.lean:22,
  "two edges a–b, b–c with a ≠ c have different colours") is equivalent to erdos-lean's
  `SimpleGraph.EdgeLabeling.IsProper` (AntiRamsey.lean:126, "two edges u–v, u–w with v ≠ w have different
  labels").
* `isStar_iff`: F1's `IsStar` restated with `IsProper`.
* `incLabel_ncard_range_le`: the incidence labelling `incLabel C` (labels in `V`) uses at most `|V| = n`
  colours; `card_incVertices`: the incidence graph has `|V| + |K|` vertices.
* `incidence_isProper`: Lemma 2.3 (properness part) with `IsProper` in place of `ProperAtVertices`.
-/

set_option autoImplicit false

open SimpleGraph

namespace Erdos810.F3

open Erdos810.F1

variable {V K : Type*} {G : SimpleGraph V}

theorem properAtVertices_iff_isProper (C : G.EdgeLabeling K) :
    ProperAtVertices C ↔ C.IsProper := by
  constructor
  · intro hp u v w huv huw hvw
    rw [get_swap C huv]
    exact hp huv.symm huw hvw
  · intro hp a b c hab hbc hac
    rw [get_swap C hab]
    exact hp hab.symm hbc hac

theorem isStar_iff (C : G.EdgeLabeling K) :
    IsStar C ↔ C.IsProper ∧ (∀ y₀ y₁ y₂ y₃ y₄ : V, ¬ TwoColouredP5 C y₀ y₁ y₂ y₃ y₄) ∧
      (∀ y₀ y₁ y₂ y₃ : V, ¬ TwoColouredC4 C y₀ y₁ y₂ y₃) := by
  unfold IsStar
  rw [properAtVertices_iff_isProper]

theorem incidence_isProper {C : G.EdgeLabeling K} (hp : C.IsProper) : (incLabel C).IsProper :=
  (properAtVertices_iff_isProper _).1 (incidence_proper ((properAtVertices_iff_isProper C).2 hp))

/-- The incidence labelling uses at most `n = |V|` colours (its label type is `V`). -/
theorem incLabel_ncard_range_le [Fintype V] (C : G.EdgeLabeling K) :
    (Set.range (incLabel C)).ncard ≤ Fintype.card V := by
  rw [← Nat.card_eq_fintype_card]
  exact Set.ncard_le_card _

/-- The incidence graph lives on `V ⊕ K`, with `|V| + |K|` vertices. -/
theorem card_incVertices [Fintype V] [Fintype K] :
    Fintype.card (V ⊕ K) = Fintype.card V + Fintype.card K :=
  Fintype.card_sum

end Erdos810.F3
