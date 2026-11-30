import DeletionSystems
import Std.Tactic.BVDecide.LRAT.Checker
import Std.Tactic.BVDecide.LRAT.Parser

namespace DeletionSystems

open Std.Sat Std.Tactic.BVDecide

def positions (s : String) := (s.splitOn " ").filterMap String.toNat?
def derivation (s : String) := (LRAT.parseLRATProof s.toUTF8).toOption.getD #[]
def selected (F : CNF Nat) (indices : List Nat) : CNF Nat :=
  let rows := F.toArray
  indices.filterMap fun j => rows[j]?

theorem checked (n : Nat) (ps : List Nat) (proof : Array LRAT.IntAction)
    (ok : LRAT.check proof (selected (formula n) ps) = true) : CNF.Unsat (formula n) := by
  have refuted := LRAT.check_sound _ _ ok
  intro a
  cases h : CNF.eval a (formula n) with
  | false => rfl
  | true =>
    have yes : CNF.eval a (selected (formula n) ps) = true := by
      apply List.all_eq_true.mpr
      intro c hc
      obtain ⟨j,_,atIndex⟩ := List.mem_filterMap.mp hc
      have member : c ∈ formula n := by
        apply List.mem_iff_getElem?.mpr
        exact ⟨j,by simpa using atIndex⟩
      exact List.all_eq_true.mp h c member
    have no := refuted a
    simp [yes] at no

end DeletionSystems

assert_no_sorry DeletionSystems.checked
#print axioms DeletionSystems.checked

