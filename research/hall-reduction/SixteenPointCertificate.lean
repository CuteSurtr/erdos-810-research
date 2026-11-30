import Std.Tactic.BVDecide.LRAT.Checker
import Std.Tactic.BVDecide.LRAT.Parser
import Mathlib.Util.AssertNoSorry

/-! # A replayable LRAT refutation of the sixteen-point incidence constraints -/

set_option autoImplicit false
namespace Erdos810.SixteenCertificate

open Std.Sat Std.Tactic.BVDecide

/-- DIMACS uses positive one-based variable names and a terminating zero. -/
def decodeLit (i : Int) : Option (Literal Nat) :=
  if i = 0 then none else some (i.natAbs-1,decide (0 < i))

def readDimacs (input : String) : CNF Nat :=
  ((input.splitOn "\n").filter (fun row ↦ !row.isEmpty && !row.startsWith "p" && !row.startsWith "c")).map
    (fun row ↦ (row.splitOn " ").filterMap (fun token ↦ token.toInt?.bind decodeLit))

def clauses : CNF Nat := readDimacs (include_str "sixteen/core.cnf")

private def certificate : Array LRAT.IntAction :=
  (LRAT.parseLRATProof (include_str "sixteen/core.lrat").toUTF8).toOption.getD #[]

/-- The standard library's verified LRAT checker rejects every assignment to the core. -/
theorem core_unsat : clauses.Unsat := by
  apply LRAT.check_sound certificate
  native_decide

end Erdos810.SixteenCertificate

assert_no_sorry Erdos810.SixteenCertificate.core_unsat
