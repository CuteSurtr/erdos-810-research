import Lean
import Lean.Replay

/-!
# A second kernel pass over compiled modules

Usage:  lean -s 65536 --run Recheck.lean MODULE...

(The option `-s` sets the stack of the thread that runs the kernel, in KB.)

For each module the compiled file is read, an environment with its imports is made, and every
constant of the module is sent to the kernel again (`Lean.Environment.replay`, as the program
lean4checker does). Options used during elaboration, such as `debug.skipKernelTC`, have no
effect on this pass.
-/

open Lean

def recheck (module : Name) : IO Nat := do
  let file ← findOLean module
  let (data, _) ← readModuleData file
  let env ← importModules data.imports {} (trustLevel := 0)
  let mut new : Std.HashMap Name ConstantInfo := {}
  for name in data.constNames, ci in data.constants do new := new.insert name ci
  discard <| env.replay new
  return new.size

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← getBuildDir)
  for a in args do
    let t0 ← IO.monoMsNow
    let task ← IO.asTask (prio := .dedicated) (recheck a.toName)
    let n ← IO.ofExcept task.get
    let t1 ← IO.monoMsNow
    IO.println s!"{a}: {n} constants accepted by the kernel ({(t1-t0)/1000} s)"
    (← IO.getStdout).flush
  return 0
