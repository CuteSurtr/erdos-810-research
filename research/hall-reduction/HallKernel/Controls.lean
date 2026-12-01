import HallKernel.SixteenSoundness
import HallKernel.EighteenSoundness

/-! # Controls: the checkers reject damaged input

Small positive and negative tests of the checkers, all evaluated by the kernel. -/

set_option autoImplicit false
namespace Erdos810.HallKernel.Controls

open Lrat

/-! ## The LRAT checker on the four clauses over two variables -/

/-- The clauses `x ∨ y`, `x ∨ ¬y`, `¬x ∨ y`, `¬x ∨ ¬y`, then `x` and the empty clause. -/
def db : Tree := .node 3 (.node 1 (.leaf 5) (.node 2 (.leaf 9) (.leaf 6)))
  (.node 4 (.leaf 10) (.node 5 (.leaf 1) (.leaf 0)))

/-- Hints: clause 4 by 0, 1 and clause 5 by 4, 2, 3. -/
def hints : Tree := .node 5 (.leaf (0 + 65536 * 1)) (.leaf (4 + 65536 * (2 + 65536 * 3)))

theorem accepts_four : step db hints 4 = true := by decide +kernel
theorem accepts_five : step db hints 5 = true := by decide +kernel

/-- The last hint is missing. -/
theorem rejects_short : run db 5 4096 (4 + 65536 * 2) 0 = false := by decide +kernel
/-- The hints are in an order in which the second one is not a unit clause. -/
theorem rejects_order : run db 5 4096 (2 + 65536 * (4 + 65536 * 3)) 0 = false := by decide +kernel
/-- A clause may not be used for itself. -/
theorem rejects_circle : run db 5 4096 (5 + 65536 * 2) 0 = false := by decide +kernel
/-- A clause may not be used before its turn. -/
theorem rejects_later : run db 4 4096 5 1 = false := by decide +kernel
/-- The unit clause `x` does not follow from `x ∨ y` alone. -/
theorem rejects_weak : run db 4 4096 0 1 = false := by decide +kernel

/-- The same data with the last original clause replaced by `x ∨ y`: satisfiable. -/
def weak : Tree := .node 3 (.node 1 (.leaf 5) (.node 2 (.leaf 9) (.leaf 6)))
  (.node 4 (.leaf 5) (.node 5 (.leaf 1) (.leaf 0)))

theorem rejects_weakened : step weak hints 5 = false := by decide +kernel

/-! ## The option lists -/

/-- The triple 1, 2, 3 contains no point of degree three. -/
theorem no_low_point : Sixteen.good 14 = false := by decide +kernel
/-- The triple 1, 9, 13 shares two points with an arm. -/
theorem meets_arm : Sixteen.good 8706 = false := by decide +kernel
/-- The first option is accepted. -/
theorem first_option : Sixteen.good 8198 = true := by decide +kernel
/-- Two points are not a triple. -/
theorem no_triple : Sixteen.good 8196 = false := by decide +kernel

/-- The triple 0, 3, 5 shares two points with a prescribed triple. -/
theorem meets_prescribed : Eighteen.compatible 41 = false := by decide +kernel

/-! ## The reasons of the clauses -/

/-- The reason of clause 0 does not prove clause 1, and so on. -/
theorem swapped_constant : Sixteen.ruleOK (SixteenCore.packed.get 0) (Sixteen.ruleTab.get 1) = false := by
  decide +kernel
theorem swapped_step : Sixteen.ruleOK (SixteenCore.packed.get 100) (Sixteen.ruleTab.get 101) = false := by
  decide +kernel
/-- The last clause of the core with its own reason and with the reason of the first clause. -/
theorem last_clause : Sixteen.ruleOK (SixteenCore.packed.get 21429) (Sixteen.ruleTab.get 21429) = true := by
  decide +kernel
theorem last_swapped : Sixteen.ruleOK (SixteenCore.packed.get 21429) (Sixteen.ruleTab.get 0) = false := by
  decide +kernel
/-- The last clause with the sign of its first literal changed. -/
theorem last_flipped : Sixteen.ruleOK (Nat.sub (SixteenCore.packed.get 21429) 1) (Sixteen.ruleTab.get 21429) = false := by
  decide +kernel

theorem incident_reason : Eighteen.ruleOK (EighteenCore.packed.get 14652) (Eighteen.ruleTab.get 14652) = true := by
  decide +kernel
theorem incident_swapped : Eighteen.ruleOK (EighteenCore.packed.get 14652) (Eighteen.ruleTab.get 0) = false := by
  decide +kernel
/-- The last clause without its first literal. -/
theorem incident_short : Eighteen.ruleOK (Nat.div (EighteenCore.packed.get 14652) 65536) (Eighteen.ruleTab.get 14652) = false := by
  decide +kernel

end Erdos810.HallKernel.Controls
