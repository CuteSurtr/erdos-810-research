import Lean.Replay

/-!
Re-checks every declaration of the modules named on the command line with the Lean kernel, starting
from the compiled object files and their imports.

    LEAN_PATH=<Mathlib and its dependencies>:build lean --run check/replay.lean PolySupp.Core
-/

open Lean

unsafe def replayModule (module : Name) : IO Nat := do
  let mFile ← findOLean module
  unless (← mFile.pathExists) do
    throw <| IO.userError s!"object file of module {module} does not exist"
  let (mod, _) ← readModuleData mFile
  let env ← importModules mod.imports {} (trustLevel := 0)
  let mut newConstants : Std.HashMap Name ConstantInfo := {}
  for name in mod.constNames, ci in mod.constants do
    newConstants := newConstants.insert name ci
  let _ ← env.replay newConstants
  return newConstants.size

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  for a in args do
    let n ← replayModule a.toName
    IO.println s!"{a}: {n} declarations accepted by the kernel"
  return 0
