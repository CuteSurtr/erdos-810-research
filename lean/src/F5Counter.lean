import F5Cyc
import Mathlib.Data.ZMod.Defs

/-! # the properness hypothesis of (T1) cannot be dropped

`G = ZMod 3`, `D = {0, 1}`, `α = 0`. The graph is a 6-cycle (no 4-cycle at all), so the colouring is
valid; but `d₁ = 0, d₂ = 1` is a bad pair (and `α` is not injective on `D`). So "valid ⟺ criterion"
is false without the hypothesis that `α`, `β` are injective on `D` (the convention warning).
-/

set_option autoImplicit false

open SimpleGraph

namespace Erdos810.F5

theorem no_c4_zmod3 : ∀ x₁ x₂ y₁ y₂ : ZMod 3,
    (x₁ - y₁ = 0 ∨ x₁ - y₁ = 1) → (x₂ - y₁ = 0 ∨ x₂ - y₁ = 1) →
    (x₂ - y₂ = 0 ∨ x₂ - y₂ = 1) → (x₁ - y₂ = 0 ∨ x₁ - y₂ = 1) → x₁ ≠ x₂ → y₁ ≠ y₂ → False := by
  decide

theorem mem01 {z : ZMod 3} : z ∈ ({0, 1} : Finset (ZMod 3)) ↔ z = 0 ∨ z = 1 := by
  simp

/-- A valid (every 4-cycle rainbow) base violating the criterion: (T1) needs properness. -/
theorem valid_without_criterion :
    (cycLabeling ({0, 1} : Finset (ZMod 3)) (fun _ => 0)).IsRainbowFor (cycleGraph 4) ∧
      ∃ d₁ ∈ ({0, 1} : Finset (ZMod 3)), ∃ d₂ ∈ ({0, 1} : Finset (ZMod 3)), d₁ ≠ d₂ ∧
        (fun _ => (0 : ZMod 3)) d₁ - ((fun _ => (0 : ZMod 3)) d₂ - d₂) ∈ ({0, 1} : Finset (ZMod 3)) ∧
        (fun _ => (0 : ZMod 3)) d₂ - ((fun _ => (0 : ZMod 3)) d₁ - d₁) ∈ ({0, 1} : Finset (ZMod 3)) := by
  refine ⟨?_, 0, by decide, 1, by decide, by decide, by decide, by decide⟩
  rw [EdgeLabeling.isRainbowFor_cycleGraph_four_iff]
  intro a b c d hab hbc hcd hda hac hbd
  exfalso
  rcases a with x₁ | y₁
  · rcases b with x₂ | y₂
    · exact not_adj_inl_inl hab
    · rcases c with x₃ | y₃
      · rcases d with x₄ | y₄
        · exact not_adj_inl_inl hcd
        · exact no_c4_zmod3 x₁ x₃ y₂ y₄ (mem01.1 (adj_inl_inr.1 hab)) (mem01.1 (adj_inr_inl.1 hbc))
            (mem01.1 (adj_inl_inr.1 hcd)) (mem01.1 (adj_inr_inl.1 hda))
            (fun h => hac (congrArg Sum.inl h)) (fun h => hbd (congrArg Sum.inr h))
      · exact not_adj_inr_inr hbc
  · rcases b with x₂ | y₂
    · rcases c with x₃ | y₃
      · exact not_adj_inl_inl hbc
      · rcases d with x₄ | y₄
        · exact no_c4_zmod3 x₂ x₄ y₁ y₃ (mem01.1 (adj_inr_inl.1 hab)) (mem01.1 (adj_inl_inr.1 hda))
            (mem01.1 (adj_inr_inl.1 hcd)) (mem01.1 (adj_inl_inr.1 hbc))
            (fun h => hbd (congrArg Sum.inl h)) (fun h => hac (congrArg Sum.inr h))
        · exact not_adj_inr_inr hcd
    · exact not_adj_inr_inr hab

end Erdos810.F5
