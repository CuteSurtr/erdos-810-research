import CycEnc.Cubes
import CycEnc.TreesSmall
import CycEnc.Tree48
import CycEnc.Tree52

/-!
`leaves n` (n = 43, 44, 47, 48, 52) prints the pieces of the texts `CycEnc.textWith n k 3 (unitsOf c)` for all leaf cubes:
the clause lines of the formula once (`BODY`), then the head and the additional clause lines of every text.  By
`textWith_data` the text is head + body + additional lines.  For 43 also the cover text.
-/

open CycEnc Std.Sat

def body (f : Formula) : String := f.clauses.foldl (fun s c => s ++ clauseLine c) ""

def leavesOf (n : Nat) : Option (Nat × List Cube) :=
  match n with
  | 43 => some (11, cubes43)
  | 44 => some (11, treeCubes 44 12 tree44)
  | 47 => some (12, treeCubes 47 12 tree47)
  | 48 => some (12, treeCubes 48 12 tree48)
  | 52 => some (13, treeCubes 52 12 tree52)
  | _ => none

def piece (n : Nat) (f : Formula) (tag : String) (extra : CNF Nat) : IO Unit := do
  let out ← IO.getStdout
  let head := String.mk (header n (f.extend extra))
  let tail := String.mk (showCNF extra)
  out.putStr s!"{tag} {head.utf8ByteSize} {tail.utf8ByteSize}\n"
  out.putStr head
  out.putStr tail

def main (args : List String) : IO UInt32 := do
  let some n := args.head?.bind String.toNat? | IO.eprintln "usage: leaves n"; return 1
  let some (k, cubes) := leavesOf n | IO.eprintln "n = 43, 44, 47, 48, 52"; return 1
  let out ← IO.getStdout
  let f := build n k 3
  let b := body f
  out.putStr s!"BODY {b.utf8ByteSize} {cubes.length}\n"
  out.putStr b
  for c in cubes do piece n f "LEAF" (unitsOf c)
  if n = 43 then piece n f "COVER" (cubes.map blocker)
  return 0
