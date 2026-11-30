import Cyc43.Base
import Cyc43.KeyData

/-!
# The base formula as a Lean definition

`gen` is the list of clauses that the encoder `cycenc 43 11 3` writes, in the same order, as a Lean definition.  The
only data are the 17,115 forbidden differences in `KeyData.lean`; the order of the encoder is the order of its hash
table, therefore they are listed and not computed here.  `src/check_texts.py` evaluates `genText` and compares its
SHA-256 with the SHA-256 of the base formula (`67c8465b...`).

Variables (DIMACS numbers)
* `xVar d g` (1 .. 903): orbit `d` has offset `g`,
* `pVar d` (904 .. 924): orbit `d` is present,
* `amoVar d g` (925 .. 1806): orbit `d` has an offset at most `g`,
* `yVar i` (1807 .. 10836): for the `i`-th triple `(da, db, dl)`: both orbits are present and their offsets differ by
  `dl`,
* `cntVar i j` (10837 .. 11046): at least `j` of the orbits `1 .. i` are absent,
* `lexVar b e` (11047 .. 11446): for the `b`-th multiplier: the presence vector and its image agree up to `e`.
-/

set_option autoImplicit false

namespace Cyc43

open Std.Sat

/-- A forbidden difference with its four-cycle (see `KeyData.lean`). -/
structure Key where
  da : Nat
  db : Nat
  dl : Nat
  o1 : Nat
  o2 : Nat
  new : Nat
  idx : Nat
  v1 : Nat
  v2 : Nat
  v3 : Nat
  ea : Nat
  eb : Nat

def unpack (n : Nat) : Key where
  da := n % 32
  db := n / 2 ^ 5 % 32
  dl := n / 2 ^ 10 % 64
  o1 := n / 2 ^ 16 % 32
  o2 := n / 2 ^ 21 % 32
  new := n / 2 ^ 26 % 2
  idx := n / 2 ^ 27 % 16384
  v1 := n / 2 ^ 41 % 64
  v2 := n / 2 ^ 47 % 64
  v3 := n / 2 ^ 53 % 64
  ea := n / 2 ^ 59 % 4
  eb := n / 2 ^ 61 % 4

def amoVar (d g : Nat) : Nat := 925 + (d - 1) * 42 + g
def yVar (i : Nat) : Nat := 1807 + i
def cntVar (i j : Nat) : Nat := 10837 + (i - 1) * 10 + (j - 1)
def lexVar (b e : Nat) : Nat := 11047 + b * 20 + (e - 1)

def pos (v : Nat) : Literal Nat := (v, true)
def neg (v : Nat) : Literal Nat := (v, false)

/-! ## The parts of the formula -/

/-- At most one offset for the orbit `d`: the clauses at offset `g`. -/
def amoClauses (d g : Nat) : CNF Nat :=
  if g = 0 then [[neg (xVar d 0), pos (amoVar d 0)]]
  else if g < 42 then
    [[neg (xVar d g), pos (amoVar d g)], [neg (amoVar d (g - 1)), pos (amoVar d g)],
      [neg (amoVar d (g - 1)), neg (xVar d g)]]
  else [[neg (amoVar d (g - 1)), neg (xVar d g)]]

/-- The orbit `d` is present exactly when it has an offset, and it has at most one. -/
def orbitClauses (d : Nat) : CNF Nat :=
  presence d :: ((List.range 43).map (fun g => [neg (xVar d g), pos (pVar d)]) ++
    (List.range 43).flatMap (amoClauses d))

/-- Definition of the auxiliary variable of a triple. -/
def defClauses (k : Key) : CNF Nat :=
  (List.range 43).map fun g => [neg (xVar k.da g), neg (xVar k.db ((g + 43 - k.dl) % 43)), pos (yVar k.idx)]

/-- The clause that forbids a difference. -/
def forbid (k : Key) : CNF.Clause Nat :=
  neg (yVar k.idx) :: ((if k.o1 = 0 then [] else [neg (pVar k.o1)]) ++ (if k.o2 = 0 then [] else [neg (pVar k.o2)]))

def keyClauses (k : Key) : CNF Nat := (if k.new = 1 then defClauses k else []) ++ [forbid k]

/-- At most ten of the 21 orbits are absent: the clauses of the orbit `i`. -/
def countClauses (i : Nat) : CNF Nat :=
  [pos (pVar i), pos (cntVar i 1)] ::
    if i = 1 then [] else
      (List.range 10).map (fun j => [neg (cntVar (i - 1) (j + 1)), pos (cntVar i (j + 1))]) ++
      ((List.range 9).map (fun j => [pos (pVar i), neg (cntVar (i - 1) (j + 1)), pos (cntVar i (j + 2))]) ++
        [[pos (pVar i), neg (cntVar (i - 1) 10)]])

/-- The smallest present orbit has offset 0. -/
def firstClause (d : Nat) : CNF.Clause Nat :=
  neg (pVar d) :: ((List.range (d - 1)).map (fun e => pos (pVar (e + 1))) ++ [pos (xVar d 0)])

/-- The orbit (1 .. 21) of a difference (1 .. 42). -/
def orbitOf (t : Nat) : Nat := if t ≤ 21 then t else 43 - t

/-- The multiplier of the `b`-th lex-leader block: the inverse of `b + 2` modulo 43. -/
def multiplier (b : Nat) : Nat := (b + 2) ^ 41 % 43

/-- The presence vector is lexicographically at least its image under the `b`-th multiplier: the clauses at `e`. -/
def lexClauses (b e : Nat) : CNF Nat :=
  let f := orbitOf (multiplier b * e % 43)
  let pre : CNF.Clause Nat := if e = 1 then [] else [neg (lexVar b (e - 1))]
  (pre ++ [pos (pVar e), neg (pVar f)]) ::
    if e = 21 then [] else
      [pre ++ [neg (pVar e), neg (pVar f), pos (lexVar b e)], pre ++ [pos (pVar e), pos (pVar f), pos (lexVar b e)]]

/-- The clauses of the base formula. -/
def gen : CNF Nat :=
  (List.range 21).flatMap (fun i => orbitClauses (i + 1)) ++
  (keys.flatMap (fun n => keyClauses (unpack n)) ++
  ((List.range 21).flatMap (fun i => countClauses (i + 1)) ++
  ((List.range 21).map (fun i => firstClause (i + 1)) ++
  (List.range 20).flatMap (fun b => (List.range 21).flatMap fun i => lexClauses b (i + 1)))))

/-! ## Texts -/

/-- The clause lines of the generated base formula. -/
def genBody : String := String.mk (showCNF gen)

/-- The DIMACS text of the generated base formula. -/
def genText : String := headText 410616 ++ genBody

/-- The DIMACS text of a leaf of the generated base formula. -/
def genLeafText (cube : List (Literal Nat)) : String :=
  headText (410616 + cube.length) ++ genBody ++ String.mk (showCNF (units cube))

/-- The DIMACS text of the cover formula for the generated base formula. -/
def genCoverText : String :=
  headText (410616 + cubes.length) ++ genBody ++ String.mk (showCNF (blockers cubes))

end Cyc43
