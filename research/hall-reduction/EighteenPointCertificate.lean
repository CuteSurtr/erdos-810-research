import SixteenPointCertificate

/-! # LRAT verification for the eighteen-point extension clauses -/

set_option autoImplicit false
set_option maxRecDepth 65536
namespace Erdos810.EighteenCertificate
open Std.Sat Std.Tactic.BVDecide

def clauses : CNF Nat := SixteenCertificate.readDimacs (include_str "eighteen/core.cnf")

private def proofSteps : Array LRAT.IntAction :=
  (LRAT.parseLRATProof (include_str "eighteen/core.lrat").toUTF8).toOption.getD #[]

theorem unsat : clauses.Unsat := by
  apply LRAT.check_sound proofSteps
  native_decide

end Erdos810.EighteenCertificate

assert_no_sorry Erdos810.EighteenCertificate.unsat
