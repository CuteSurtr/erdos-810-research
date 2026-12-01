"""Write TripleBoundsLowMemory.lean from the witness lists in LargerTripleBounds.lean and
CensusImprovements.lean.  Usage: python3 make_low_memory.py PACKAGE > TripleBoundsLowMemory.lean"""
import re
import sys
import textwrap
from pathlib import Path

package = Path(sys.argv[1])
cases = []
for name in ('LargerTripleBounds', 'CensusImprovements'):
    text = (package / f'{name}.lean').read_text()
    lists = {m.group(1): [int(x) for x in re.findall(r'\d+', m.group(2))]
             for m in re.finditer(r'private def (triples\w+) : List ℕ :=\s*\[([^\]]*)\]', text)}
    for m in re.finditer(r'theorem (triple_lower_bound_\w+) : (\d+) ≤ sevenFourNumber (\d+) := by\s+'
                         r'apply TripleCertificate.lower_bound (\d+) (\d+) (\w+)', text):
        thm, bound, n, n2, b2, rows = m.groups()
        assert n == n2 and bound == b2 and len(lists[rows]) == int(bound)
        cases.append((name, thm, int(bound), int(n), lists[rows]))
assert len(cases) == 13
print('''import Lean
import TripleCertificate

/-! # The thirteen larger lower bounds, checked by the kernel in small pieces

The statements of `LargerTripleBounds` and `CensusImprovements`, with the same witnesses. There
each witness is one kernel computation; a compile of `LargerTripleBounds` was stopped above
22 GB without finishing. Here the test of all four-triple unions is split by its first triple,
and the kernel frees its memory after each piece. No native evaluation is used. -/

set_option autoImplicit false
set_option maxRecDepth 20000
namespace Erdos810.LowMemory

open TripleCertificate

theorem check_nil (n k mask : ℕ) : check n (k+1) mask [] = true := rfl

/-- The test of a list follows from the test of the unions with its first member and the test
of the rest. -/
theorem check_cons {n k mask x : ℕ} {xs : List ℕ} (take : check n k (mask ||| x) xs = true)
    (skip : check n (k+1) mask xs = true) : check n (k+1) mask (x::xs) = true := by
  simp only [check, take, skip, Bool.and_self, Bool.or_true]

open Lean Elab Command in
/-- `triple_check name : n rows` proves `name : check n 4 0 rows = true`, with one kernel
computation for each member of the list `rows`. -/
elab "triple_check " id:ident " : " n:num rows:ident : command => do
  let name := (← getCurrNamespace) ++ id.getId
  let rowsName ← liftCoreM <| realizeGlobalConstNoOverload rows
  let some info := (← getEnv).find? rowsName | throwError "unknown list"
  let nat := mkConst ``Nat
  let cons (x xs : Expr) : Expr := mkApp3 (mkConst ``List.cons [0]) nat x xs
  let nil : Expr := mkApp (mkConst ``List.nil [0]) nat
  let values ← liftTermElabM <| unsafe Term.evalTerm (List Nat) (mkApp (mkConst ``List [0]) nat) rows
  let lit := mkRawNatLit
  let yes := mkConst ``Bool.true
  let refl := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) yes
  let checkE (k mask xs : Expr) : Expr := mkApp4 (mkConst ``check) (lit n.getNat) k mask xs
  let eq (e : Expr) : Expr := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) e yes
  let mut tail := nil
  let mut proof := mkApp3 (mkConst ``check_nil) (lit n.getNat) (lit 3) (lit 0)
  let mut part : Nat := 0
  for x in values.reverse do
    let thm := name ++ Name.mkSimple s!"part_{part}"
    liftCoreM <| addDecl (.thmDecl {
      name := thm, levelParams := [], type := eq (checkE (lit 3) (lit x) tail), value := refl })
    proof := mkAppN (mkConst ``check_cons) #[lit n.getNat, lit 3, lit 0, lit x, tail, mkConst thm, proof]
    tail := cons (lit x) tail
    part := part + 1
  liftCoreM <| addDecl (.thmDecl {
    name, levelParams := [], type := eq (checkE (lit 4) (lit 0) (mkConst rowsName)), value := proof })
  logInfo m!"{name}: {part} pieces ({info.name})"
''')
for module, thm, bound, n, rows in cases:
    tag = thm.replace('triple_lower_bound_', '')
    body = textwrap.fill(', '.join(map(str, rows)), 96, initial_indent='  [', subsequent_indent='   ')
    print(f'''/-- The witness of `{module}.{thm}`. -/
def rows{tag} : List ℕ :=
{body}]

triple_check check{tag} : {n} rows{tag}

/-- Same statement as `Erdos810.{thm}`. -/
theorem {thm} : {bound} ≤ sevenFourNumber {n} :=
  lower_bound {n} {bound} rows{tag} (by decide +kernel) (by decide +kernel) check{tag}
''')
print('''end Erdos810.LowMemory
''')
for module, thm, *_ in cases:
    print(f'#print axioms Erdos810.LowMemory.{thm}')
