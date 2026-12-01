import HallKernel.LratLoad

/-! # The eighteen-point core formula

`packed` holds the clauses of `eighteen/core.cnf` in the order of the file. The program
`binding/CheckBinding.lean` of the record folder prints `formula` from the compiled file; its
output is the file `eighteen/core.cnf`, byte for byte. That comparison is a program check, not
a kernel theorem. -/

set_option autoImplicit false
namespace Erdos810.HallKernel.EighteenCore

/-- The packed clauses of `eighteen/core.cnf` (SHA-256
`ce73683f3415a7e24a9be023fd3293bf9acbebe626f09f5b1b9d166b44200124`). -/
noncomputable def packed : Lrat.Tree :=
  tree_of% (Lrat.packedClauses (include_str "../eighteen/core.cnf"))

/-- The core formula: 14,653 clauses. DIMACS variable `v` is the variable `v - 1`, which says
that the option with the number `v - 1` is chosen. -/
noncomputable def formula : Std.Sat.CNF Nat := Lrat.formula packed 14653

/-- The verdict for the eighteen-point core: the formula has no satisfying assignment. -/
def Refuted : Prop := formula.Unsat

end Erdos810.HallKernel.EighteenCore
