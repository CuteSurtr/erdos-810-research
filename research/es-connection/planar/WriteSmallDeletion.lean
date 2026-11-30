import SmallDeletion
open SmallDeletion Std.Sat

def writeCNF (n : Nat) (out : System.FilePath) : IO Unit := do
  let F := constraints n
  let data := numbered F
  let dest ← IO.FS.Handle.mk out .write
  dest.putStrLn s!"p cnf {data.numLiterals} {data.length}"
  for c in data do
    let lits := c.map fun (k,b) => (if b then "" else "-") ++ toString (k+1)
    dest.putStrLn (String.intercalate " " (lits ++ ["0"]))

def main (xs : List String) : IO Unit := do
  match xs with
  | [n,out] =>
    let some count := n.toNat? | throw (IO.userError "Expected a natural number")
    writeCNF count out
  | _ => throw (IO.userError "Supply the number of points and the output CNF")

