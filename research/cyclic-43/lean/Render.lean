import Cyc43.Base
import Cyc43.GenText

/-!
Writes the texts that occur in the Lean statements (used only to compare their SHA-256 with the certified files).

  lean --run Render.lean KIND base          the base formula
  lean --run Render.lean KIND cover         the cover formula
  lean --run Render.lean KIND leaves A B    the leaf formulas number A .. B-1, each after a line "LEAF number bytes"
  lean --run Render.lean KIND cubes         the cubes, one clause line per cube

KIND is `included` (the texts of `Base.lean`, put together from the included pieces) or `generated` (the texts of
`Generator.lean`, printed from the Lean definition of the formula).
-/

open Cyc43

def main (args : List String) : IO UInt32 := do
  let out ← IO.getStdout
  let (kind, args) ← match args with
    | "included" :: r => pure (true, r)
    | "generated" :: r => pure (false, r)
    | _ => do IO.eprintln "see the head of the file"; return 1
  match args with
  | ["base"] => out.putStr (if kind then baseText else genText); return 0
  | ["cover"] => out.putStr (if kind then coverText else genCoverText); return 0
  | ["cubes"] => out.putStr (String.mk (showCNF cubes)); return 0
  | ["leaves", a, b] =>
    let some a := a.toNat? | return 1
    let some b := b.toNat? | return 1
    let mut i := 0
    for cube in cubes do
      if a ≤ i ∧ i < b then
        let t := if kind then leafText cube else genLeafText cube
        out.putStr s!"LEAF {i} {t.utf8ByteSize}\n"
        out.putStr t
      i := i + 1
    return 0
  | _ => IO.eprintln "see the head of the file"; return 1
