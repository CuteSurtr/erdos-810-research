import Lean.Replay

/-!
Second look at compiled modules: every declaration of the given modules is sent through the Lean kernel again, on top
of the modules that they import.  Also lists axioms that are declared in the modules themselves (there must be none).

  lake env lean --run Replay.lean CycEnc.Generator CycEnc.Dimacs ...
-/

open Lean

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let mut total := 0
  for a in args do
    let module := a.toName
    let (mod, _) ← readModuleData (← findOLean module)
    let env ← importModules mod.imports {}
    let mut new : Std.HashMap Name ConstantInfo := {}
    let mut axioms : List Name := []
    for name in mod.constNames, ci in mod.constants do
      new := new.insert name ci
      if ci matches .axiomInfo _ then axioms := name :: axioms
    discard <| env.replay new
    total := total + new.size
    IO.println s!"{module}: {new.size} constants accepted by the kernel, axioms declared in the module: {axioms}"
  IO.println s!"total {total}"
  return 0
