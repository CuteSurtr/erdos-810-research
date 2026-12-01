import Lean
import HallKernel.Lrat

/-! # Commands that turn a DIMACS file and an LRAT file into kernel-checked constants

The commands below only build terms; the kernel checks every constant that they declare, so
nothing here has to be trusted.

* `tree_of% a` turns an array of numbers into a search tree. With `packedClauses` this makes
  the tree `name.packed` of the packed clauses of a DIMACS text.
* `load_lrat name "file.cnf" "file.lrat" chunk h` (after `name.packed` is defined) declares
  `name.db` (the masks of all original and derived clauses) and `name.hints` (the packed
  hints of the derived clauses), proves in chunks of about `h` hints that every derived
  clause passes the checker, and proves `name.unsat : (formula name.packed n).Unsat`.

Paths are relative to the folder of the source file. -/

set_option autoImplicit false
namespace Erdos810.HallKernel.Lrat

open Lean Elab Command

/-- A balanced search tree as a term. -/
partial def treeExpr (values : Array Nat) (lo hi : Nat) : Expr :=
  if hi ≤ lo + 1 then mkApp (mkConst ``Tree.leaf) (mkRawNatLit (values.getD lo 0))
  else
    let mid := (lo + hi) / 2
    mkApp3 (mkConst ``Tree.node) (mkRawNatLit mid) (treeExpr values lo mid) (treeExpr values mid hi)

/-- The words of a line. -/
def words (line : String) : List String := (line.split Char.isWhitespace).filter (· ≠ "")

def parseInts (line : String) : CommandElabM (List Int) :=
  (words line).mapM fun w => match w.toInt? with
    | some i => pure i
    | none => throwError "not a number: {w}"

/-- The code of a DIMACS literal. -/
def litCode (i : Int) : Nat := 2 * (i.natAbs - 1) + (if 0 < i then 0 else 1)

def packDigits (digits : List Nat) : Nat := digits.foldr (fun d acc => d + 65536 * acc) 0

def readRelative (file : String) : CommandElabM String := do
  let here := System.FilePath.mk (← getFileName)
  let path := match here.parent with
    | some dir => dir / file
    | none => System.FilePath.mk file
  IO.FS.readFile path

def declareTree (name : Name) (values : Array Nat) : CommandElabM Unit := liftCoreM do
  addDecl (.defnDecl {
    name, levelParams := [], type := mkConst ``Tree
    value := treeExpr values 0 values.size, hints := .regular 1, safety := .safe })

def declareTheorem (name : Name) (type value : Expr) : CommandElabM Unit := liftCoreM do
  addDecl (.thmDecl { name, levelParams := [], type, value })

/-- The clauses of a DIMACS text, as lists of literals. -/
def clausesOf (text : String) : Except String (Array (List Int)) := do
  let mut out := #[]
  for line in text.splitOn "\n" do
    if line.isEmpty || line.startsWith "p" || line.startsWith "c" then continue
    let nums ← (words line).mapM fun w => match w.toInt? with
      | some i => pure i
      | none => throw s!"not a number: {w}"
    unless nums.getLast? = some 0 do throw s!"clause without a final zero: {line}"
    let lits := nums.dropLast
    if lits.any (· == 0) then throw s!"zero inside a clause: {line}"
    out := out.push lits
  return out

/-- The packed clauses of a DIMACS text, in order (see `unpack`). -/
def packedClauses (text : String) : Array Nat :=
  match clausesOf text with
  | .ok clauses => clauses.map fun c => packDigits (c.map fun l => litCode l + 1)
  | .error e => panic! e

/-- The lines of a text, as lists of numbers. -/
def numberLines (text : String) : Array (List Nat) :=
  (((text.splitOn "\n").filter (fun l => !l.isEmpty)).map
    (fun l => (words l).filterMap String.toNat?)).toArray

/-- `tree_of% a` is the search tree of the numbers in the array `a : Array Nat`, which is
evaluated when the term is elaborated. -/
elab "tree_of% " t:term : term => do
  let type := mkApp (mkConst ``Array [0]) (mkConst ``Nat)
  let values ← unsafe Term.evalTerm (Array Nat) type t
  return treeExpr values 0 values.size

def maskOfLits (lits : List Int) : Nat := lits.foldl (fun acc l => acc ||| (1 <<< litCode l)) 0

/-- Progress lines go to the file named by the environment variable LRAT_PROGRESS, if any. -/
def progress (line : String) : CommandElabM Unit := do
  if let some file ← IO.getEnv "LRAT_PROGRESS" then
    let h ← IO.FS.Handle.mk file .append
    h.putStrLn line
    h.flush

/-- Equality of two Booleans, the second one `true`, by computation. -/
def reflTrue : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)

def isTrue (e : Expr) : Expr := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) e (mkConst ``Bool.true)

elab "load_lrat " id:ident cnf:str lrat:str " chunk " size:num : command => do
  let ns ← getCurrNamespace
  let name := ns ++ id.getId
  let clauses ← match clausesOf (← readRelative cnf.getString) with
    | .ok c => pure c
    | .error e => throwError e
  let n := clauses.size
  let mut masks : Array Nat := clauses.map maskOfLits
  let mut hints : Array Nat := Array.replicate n 0
  let mut counts : Array Nat := Array.replicate n 0
  let mut index : Std.HashMap Nat Nat := {}
  for i in [0:n] do index := index.insert (i+1) i
  let mut last : Option Nat := none
  for line in (← readRelative lrat.getString).splitOn "\n" do
    let w := words line
    if w.isEmpty then continue
    if w.getD 1 "" = "d" then continue
    if last.isSome then continue
    let nums ← parseInts line
    let id := nums.head!.natAbs
    let lits := nums.tail.takeWhile (· ≠ 0)
    let hs := (nums.tail.drop (lits.length+1)).dropLast
    let mut packedHints : List Nat := []
    for h in hs do
      if h ≤ 0 then throwError "clause {id}: only unit propagation hints are supported"
      match index[h.natAbs]? with
      | some k => packedHints := k :: packedHints
      | none => throwError "clause {id}: unknown hint {h}"
    let j := masks.size
    index := index.insert id j
    masks := masks.push (maskOfLits lits)
    hints := hints.push (packDigits packedHints.reverse)
    counts := counts.push hs.length
    if lits.isEmpty then last := some j
  let some b := last | throwError "no empty clause"
  if b ≥ 65536 then throwError "too many clauses for 16-bit hints"
  declareTree (name ++ `db) masks
  declareTree (name ++ `hints) hints
  let packed := mkConst (name ++ `packed)
  let db := mkConst (name ++ `db)
  let hintTree := mkConst (name ++ `hints)
  let t0 ← IO.monoMsNow
  progress s!"{n} clauses, {b+1-n} derived clauses loaded"
  -- the masks agree with the packed clauses
  let mut agree : Expr := mkApp2 (mkConst ``Agree.start) packed db
  let mut lo := 0
  let mut part := 0
  while lo < n do
    let m := min 1000 (n - lo)
    let thm := name ++ Name.mkSimple s!"agree_{part}"
    declareTheorem thm (isTrue (mkApp4 (mkConst ``masksAgree) packed db (mkRawNatLit m) (mkRawNatLit lo))) reflTrue
    agree := mkAppN (mkConst ``Agree.extend) #[packed, db, mkRawNatLit lo, agree, mkRawNatLit m, mkConst thm]
    lo := lo + m
    part := part + 1
  declareTheorem (name ++ `agree) (mkApp3 (mkConst ``Agree) packed db (mkRawNatLit n)) agree
  let t1 ← IO.monoMsNow
  progress s!"masks agree: {part} chunks, {t1-t0} ms"
  -- the derived clauses
  let start := mkRawNatLit n
  let mut passed : Expr := mkApp3 (mkConst ``Passed.start) db hintTree start
  lo := n
  part := 0
  while lo < b + 1 do
    let mut m := 0
    let mut work := 0
    while lo + m < b + 1 && work < size.getNat && m < 2000 do
      work := work + counts[lo+m]! + 1
      m := m + 1
    let thm := name ++ Name.mkSimple s!"chunk_{part}"
    let s0 ← IO.monoMsNow
    declareTheorem thm (isTrue (mkApp4 (mkConst ``steps) db hintTree (mkRawNatLit m) (mkRawNatLit lo))) reflTrue
    let s1 ← IO.monoMsNow
    progress s!"chunk {part}: clauses {lo}..{lo+m-1}, {work} hints, {s1-s0} ms"
    passed := mkAppN (mkConst ``Passed.extend) #[db, hintTree, start, mkRawNatLit lo, passed, mkRawNatLit m, mkConst thm]
    lo := lo + m
    part := part + 1
  declareTheorem (name ++ `passed) (mkApp4 (mkConst ``Passed) db hintTree start (mkRawNatLit (b+1))) passed
  -- the conclusion
  let emptyType := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (mkApp2 (mkConst ``Tree.get) db (mkRawNatLit b)) (mkRawNatLit 0)
  let emptyProof := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkRawNatLit 0)
  declareTheorem (name ++ `empty) emptyType emptyProof
  let unsatType := mkApp2 (mkConst ``Std.Sat.CNF.Unsat [0]) (mkConst ``Nat) (mkApp2 (mkConst ``formula) packed start)
  declareTheorem (name ++ `unsat) unsatType
    (mkAppN (mkConst ``Lrat.unsat) #[packed, db, hintTree, start, mkRawNatLit b,
      mkConst (name ++ `agree), mkConst (name ++ `passed), mkConst (name ++ `empty)])
  let t2 ← IO.monoMsNow
  logInfo m!"{n} clauses, {b+1-n} derived clauses in {part} chunks"
  progress s!"derived clauses: {part} chunks, {t2-t1} ms"

end Erdos810.HallKernel.Lrat
