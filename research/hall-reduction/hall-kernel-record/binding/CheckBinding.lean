import Lean
import SixteenPointCertificate
import EighteenPointCertificate
import HallKernel.SixteenCore
import HallKernel.EighteenCore

/-!
# How the Lean formulas are bound to the two DIMACS files

Run with `lean CheckBinding.lean`; the folder named by the environment variable BINDING_OUT
receives, for each of the two cores,

* `NAME.literal`  the string literal inside the compiled definition `clauses` of
                  `SixteenPointCertificate` / `EighteenPointCertificate` (made by
                  `include_str`),
* `NAME.parsed`   the value of `clauses` (what `readDimacs` makes of that string), printed
                  as DIMACS,
* `NAME.kernel`   the value of `HallKernel.SixteenCore.formula` /
                  `HallKernel.EighteenCore.formula`, printed as DIMACS from the compiled
                  constant `packed`.

All three must be the file `core.cnf`, byte for byte; the script `check_binding.sh` compares
the SHA-256 values. The program also tests that the two formulas are equal lists.
-/

open Lean Meta Std.Sat Erdos810.HallKernel

/-- The string literals inside an expression. -/
partial def stringLits (e : Expr) : List String :=
  match e with
  | .lit (.strVal s) => [s]
  | .app f a => stringLits f ++ stringLits a
  | .lam _ _ b _ => stringLits b
  | .letE _ _ v b _ => stringLits v ++ stringLits b
  | .mdata _ b => stringLits b
  | .proj _ _ b => stringLits b
  | _ => []

partial def toTree (e : Expr) : Except String Lrat.Tree :=
  match e.getAppFnArgs with
  | (``Lrat.Tree.leaf, #[.lit (.natVal v)]) => .ok (.leaf v)
  | (``Lrat.Tree.node, #[.lit (.natVal p), l, h]) => do
    return .node p (← toTree l) (← toTree h)
  | _ => .error "not a tree"

def dimacs (vars : Nat) (f : CNF Nat) : String :=
  let line (c : CNF.Clause Nat) : String :=
    " ".intercalate (c.map (fun (v, b) => (if b then "" else "-") ++ toString (v+1)) ++ ["0"])
  "\n".intercalate (s!"p cnf {vars} {f.length}" :: f.map line) ++ "\n"

def checkCore (name : String) (vars size : Nat) (old packed : Name) (clauses : CNF Nat) : MetaM Unit := do
  let some out ← IO.getEnv "BINDING_OUT" | throwError "set BINDING_OUT"
  let dir := System.FilePath.mk out
  let some info := (← getEnv).find? old | throwError "no constant {old}"
  let [text] := stringLits info.value! | throwError "expected one string literal in {old}"
  IO.FS.writeFile (dir / s!"{name}.literal") text
  IO.FS.writeFile (dir / s!"{name}.parsed") (dimacs vars clauses)
  let some info := (← getEnv).find? packed | throwError "no constant {packed}"
  let tree ← match toTree info.value! with
    | .ok t => pure t
    | .error e => throwError e
  let formula := Lrat.formula tree size
  IO.FS.writeFile (dir / s!"{name}.kernel") (dimacs vars formula)
  unless formula == clauses do throwError "{name}: the two formulas differ"
  let top := clauses.foldl (fun m c => c.foldl (fun m l => max m (l.1+1)) m) 0
  let used := (clauses.foldl (fun (s : Std.HashSet Nat) c => c.foldl (fun s l => s.insert l.1) s) {}).size
  IO.println s!"{name}: {clauses.length} clauses, {used} variables occur, largest index {top}; the string literal has {text.utf8ByteSize} bytes; both formulas are equal lists"

run_meta do
  checkCore "sixteen" 6433 21430 ``Erdos810.SixteenCertificate.clauses ``SixteenCore.packed
    Erdos810.SixteenCertificate.clauses
  checkCore "eighteen" 222 14653 ``Erdos810.EighteenCertificate.clauses ``EighteenCore.packed
    Erdos810.EighteenCertificate.clauses

/- The statements of the verdicts, unfolded. -/
#print Erdos810.HallKernel.SixteenCore.Refuted
#print Erdos810.HallKernel.SixteenCore.formula
#print Erdos810.HallKernel.EighteenCore.Refuted
#print Erdos810.HallKernel.EighteenCore.formula
#print Erdos810.HallKernel.Lrat.formula
