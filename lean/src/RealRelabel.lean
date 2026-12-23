import LinearPalette

/-! Relabel the colours actually used by a labelling onto `Fin (number of colours used)`, keeping
`C₄`-rainbowness. Proof: corestrict, then compRight along Finite.equivFinOfCardEq. -/

set_option autoImplicit false

open SimpleGraph

namespace Erdos810.RealPalette

theorem exists_fin_relabel {V K : Type*} [Fintype V] {G : SimpleGraph V} (c : G.EdgeLabeling K)
    (hc : c.IsRainbowFor (cycleGraph 4)) :
    ∃ c' : G.EdgeLabeling (Fin (Set.range c).ncard), c'.IsRainbowFor (cycleGraph 4) := by
  classical
  -- `EdgeLabeling` is a `def` (an `abbrev` in 4.24.0), so instance search cannot see `c` as a function
  have : Finite (Set.range c) := (Set.finite_range (c : G.edgeSet → K)).to_subtype

  -- corestrict `c` to its range; rainbowness is preserved (`Subtype.val` is injective)
  let c₀ : G.EdgeLabeling (Set.range c) := fun x ↦ ⟨c x, x, rfl⟩
  have h₀ : c₀.IsRainbowFor (cycleGraph 4) := by
    intro f a b h
    apply hc f
    exact congrArg Subtype.val h
  let e : Set.range c ≃ Fin (Set.range c).ncard :=
    Finite.equivFinOfCardEq (Nat.card_coe_set_eq (Set.range c))
  exact ⟨c₀.compRight e, h₀.compRight e.injective⟩

end Erdos810.RealPalette

assert_no_sorry Erdos810.RealPalette.exists_fin_relabel
