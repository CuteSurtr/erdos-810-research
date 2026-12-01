import Lean
import LargerTripleBounds
import CensusImprovements
import TripleBoundsLowMemory

/-! The thirteen statements are those of `LargerTripleBounds` and `CensusImprovements`. -/

open Lean Meta

run_meta do
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  for s in ["21", "22", "23", "24", "25", "26", "27", "28", "29", "30", "24_40", "25_42", "29_54"] do
    let old := Name.mkStr `Erdos810 s!"triple_lower_bound_{s}"
    let new := Name.mkStr `Erdos810.LowMemory s!"triple_lower_bound_{s}"
    unless (← getConstInfo old).type == (← getConstInfo new).type do throwError "{s}: different statements"
    unless (← collectAxioms new).all (standard.contains ·) do throwError "{s}: other axioms"
    logInfo m!"same statement: {old} and {new}: {(← getConstInfo new).type}"
