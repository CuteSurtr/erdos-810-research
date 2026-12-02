import CycEnc.Text

/-!
`cycenc n k sym out.cnf` writes the DIMACS text `CycEnc.text n k sym` to the file `out.cnf`, byte for byte.
-/

def main (args : List String) : IO UInt32 := do
  match args with
  | [a, b, c, out] =>
    match a.toNat?, b.toNat?, c.toNat? with
    | some n, some k, some sym => IO.FS.writeFile out (CycEnc.text n k sym); return 0
    | _, _, _ => IO.eprintln "usage: cycenc n k sym out.cnf"; return 1
  | _ => IO.eprintln "usage: cycenc n k sym out.cnf"; return 1
