import F4Abelian

/-! # the target statement and the strict form for `V ≠ ∅` -/

set_option autoImplicit false

open SimpleGraph

namespace Erdos810.F4

/-- **Theorem.** A finite group `Γ` acting freely on the vertices of `G` by automorphisms that
preserve every colour of a C4-rainbow edge colouring (any colour type, not necessarily proper) forces
`e(G) ≤ δ n² / 2` once `#Γ ≥ N₀(δ)`; `N₀` depends on `δ` only. -/
theorem free_colour_preserving (δ : ℝ) (hδ : 0 < δ) : ∃ N₀ : ℕ, ∀ (Γ : Type) [Group Γ] [Fintype Γ], N₀ ≤ Fintype.card Γ →
    ∀ (V : Type) [Fintype V] [DecidableEq V] [MulAction Γ V] (G : SimpleGraph V) [DecidableRel G.Adj] (K : Type)
      (C : G.EdgeLabeling K),
      (∀ (g : Γ) (v : V), g • v = v → g = 1) →                        -- free
      (∀ (g : Γ) (u v : V), G.Adj u v → G.Adj (g • u) (g • v)) →        -- automorphisms
      (∀ (g : Γ) (u v : V) (h : G.Adj u v) (h' : G.Adj (g • u) (g • v)), C.get (g • u) (g • v) h' = C.get u v h) →
      C.IsRainbowFor (cycleGraph 4) →
      (G.edgeFinset.card : ℝ) ≤ δ * (Fintype.card V : ℝ) ^ 2 / 2 :=
  free_colour_preserving_of_largeComm largeCommSubgroups δ hδ

/-- The strict form of the theorem (`e(G) < δ n² / 2`), which needs `V ≠ ∅` (for `V = ∅` it reads `0 < 0`). -/
theorem free_colour_preserving_strict (δ : ℝ) (hδ : 0 < δ) : ∃ N₀ : ℕ, ∀ (Γ : Type) [Group Γ] [Fintype Γ],
    N₀ ≤ Fintype.card Γ →
    ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] [MulAction Γ V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (K : Type) (C : G.EdgeLabeling K),
      (∀ (g : Γ) (v : V), g • v = v → g = 1) →
      (∀ (g : Γ) (u v : V), G.Adj u v → G.Adj (g • u) (g • v)) →
      (∀ (g : Γ) (u v : V) (h : G.Adj u v) (h' : G.Adj (g • u) (g • v)), C.get (g • u) (g • v) h' = C.get u v h) →
      C.IsRainbowFor (cycleGraph 4) →
      (G.edgeFinset.card : ℝ) < δ * (Fintype.card V : ℝ) ^ 2 / 2 := by
  obtain ⟨N₀, hN⟩ := free_colour_preserving (δ / 2) (by positivity)
  refine ⟨N₀, fun Γ _ _ hΓ V _ _ _ _ G _ K C hfree haut hcol hrb => ?_⟩
  have h := hN Γ hΓ V G K C hfree haut hcol hrb
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hpos : 0 < δ * (Fintype.card V : ℝ) ^ 2 := by positivity
  linarith

end Erdos810.F4
