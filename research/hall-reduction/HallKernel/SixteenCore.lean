import HallKernel.LratLoad

/-! # The sixteen-point core formula

`packed` holds the clauses of `sixteen/core.cnf` in the order of the file. The program
`binding/CheckBinding.lean` of the record folder prints `formula` from the compiled file; its
output is the file `sixteen/core.cnf`, byte for byte. That comparison is a program check, not
a kernel theorem. -/

set_option autoImplicit false
namespace Erdos810.HallKernel.SixteenCore

/-- The packed clauses of `sixteen/core.cnf` (SHA-256
`456ce5f87c70128f2513e4430b16b03529624ea2ef49cdf6a30e7ea50e421b07`). -/
noncomputable def packed : Lrat.Tree :=
  tree_of% (Lrat.packedClauses (include_str "../sixteen/core.cnf"))

/-- The core formula: 21,430 clauses. DIMACS variable `v` is the variable `v - 1`. -/
noncomputable def formula : Std.Sat.CNF Nat := Lrat.formula packed 21430

/-- The verdict for the sixteen-point core: the formula has no satisfying assignment. -/
def Refuted : Prop := formula.Unsat

end Erdos810.HallKernel.SixteenCore
