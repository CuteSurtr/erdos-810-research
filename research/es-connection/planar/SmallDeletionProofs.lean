import SmallDeletionPlane
import Std.Tactic.BVDecide.LRAT.Checker
import Std.Tactic.BVDecide.LRAT.Parser

namespace SmallDeletion

open Std.Sat Std.Tactic.BVDecide ErdosSzekeres
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def refutation (s : String) := (LRAT.parseLRATProof s.toUTF8).toOption.getD #[]

theorem seven : CNF.Unsat (numbered (constraints 7)) := by
  apply LRAT.check_sound (refutation (include_str "case7.lrat"))
  native_decide

theorem eight : CNF.Unsat (numbered (constraints 8)) := by
  apply LRAT.check_sound (refutation (include_str "case8.lrat"))
  native_decide

/-- The deletion lemma for seven and eight arbitrary real points in general position. -/
theorem seven_or_eight {S : Finset Point} (size : S.card = 7 ∨ S.card = 8)
    (gp : GeneralPosition S) (avoid : ¬ HasConvexNGon (S.card-1) S) :
    ∃ v ∈ S, ¬ HasConvexNGon (S.card-2) (S.erase v) := by
  apply deletion_of_set S (by omega) _ gp avoid
  rcases size with h | h
  · exact h.symm ▸ seven
  · exact h.symm ▸ eight

end SmallDeletion

assert_no_sorry SmallDeletion.seven
assert_no_sorry SmallDeletion.eight
assert_no_sorry SmallDeletion.seven_or_eight
#print axioms SmallDeletion.seven
#print axioms SmallDeletion.eight
#print axioms SmallDeletion.seven_or_eight

