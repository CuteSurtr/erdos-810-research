import Lean
import HypergraphReduction

/-! Prints name, number of universe parameters, type and (for definitions) value of every constant of the
module `HypergraphReduction`. Compile either version of `HypergraphReduction.lean` to an `.olean`, put its
folder on `LEAN_PATH`, run `lean DumpTypes.lean`, and compare the two outputs. -/

open Lean Elab Command
run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `HypergraphReduction | throwError "missing"
  let names := env.header.moduleData[idx.toNat]!.constNames
  let mut out : Array String := #[]
  for n in names do
    if let some ci := env.find? n then
      let v := match ci with | .defnInfo d => toString d.value | _ => ""
      out := out.push s!"{n} {ci.levelParams.length} : {ci.type} := {v}"
  IO.println ("\n".intercalate (out.qsort (· < ·)).toList)
