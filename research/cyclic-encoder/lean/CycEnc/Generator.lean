import Std.Sat.CNF
import Std.Data.HashMap

/-!
# The encoder of the cyclic formulas as a Lean definition

`build n k sym` is the formula that the C program `cycenc n k sym` writes (vertices `Z_n`, at least `k` orbits of edges;
`sym` is the sum of 1 for the colour translation and 2 for the lex-leader clauses), in the same order and with the
same variable numbers, for every `n` and `k`.  Nothing is stored as data: the forbidden differences are enumerated from
the four-cycles through the vertex 0 and put into the order of the hash table of the C program, which is imitated here
(64 bit hash value, `2 ^ 26` cells, linear probing).

Variables (DIMACS numbers), with `H = orbs n`:
* `X n d g = 1 + (d - 1) n + g`: the orbit `d` (`1 ≤ d ≤ H`) is present and has the offset `g`,
* `P n d = H n + d`: the orbit `d` is present,
* then auxiliary variables in the order in which the C program takes them.

The file uses only the Lean core library and `Std`.
-/

set_option autoImplicit false

namespace CycEnc

open Std.Sat

/-- A clause with DIMACS variable numbers. -/
abbrev Cls := CNF.Clause Nat

def pos (v : Nat) : Literal Nat := (v, true)
def neg (v : Nat) : Literal Nat := (v, false)

/-- The number of orbits: the differences `1 .. orbs n`; the diameter `n / 2` of an even `n` is not among them. -/
def orbs (n : Nat) : Nat := (n + 1) / 2 - 1

/-- The orbit `d` is present and has the offset `g` (taken modulo `n`). -/
def X (n d g : Nat) : Nat := 1 + (d - 1) * n + g % n

/-- The orbit `d` is present. -/
def P (n d : Nat) : Nat := orbs n * n + d

/-! ## Orbits: presence and at most one offset -/

/-- At most one offset for the orbit `d`: the clauses at `g`.  The variable `nv + 1 + g` says that there is an offset
at most `g`. -/
def amo (n d nv g : Nat) : List Cls :=
  if g < n - 1 then
    [neg (X n d g), pos (nv + 1 + g)] ::
      (if 0 < g then [[neg (nv + g), pos (nv + 1 + g)], [neg (nv + g), neg (X n d g)]] else [])
  else if 0 < g then [[neg (nv + g), neg (X n d g)]] else []

/-- The clauses of the orbit `d`; the last variable in use is `nv`, and `n - 1` new ones are taken. -/
def orbitBlock (n d nv : Nat) : List Cls :=
  (neg (P n d) :: (List.range n).map fun g => pos (X n d g)) ::
    ((List.range n).map (fun g => [neg (X n d g), pos (P n d)]) ++ (List.range n).flatMap (amo n d nv))

def orbitPart (n : Nat) : List Nat → Nat → List Cls × Nat
  | [], nv => ([], nv)
  | d :: ds, nv =>
    let r := orbitPart n ds (nv + (n - 1))
    (orbitBlock n d nv ++ r.1, r.2)

/-! ## Forbidden differences -/

/-- A forbidden difference: not `g(da) - g(db) = dl` when the orbits `da`, `db` and the nonzero ones among `o1`, `o2`
are present. -/
structure Key where
  da : Nat
  db : Nat
  dl : Nat
  o1 : Nat
  o2 : Nat
deriving DecidableEq, Inhabited

/-- The pair `v, w` (below `n`) as an edge: its orbit and its base vertex, if the difference is neither 0 nor `n / 2`. -/
def step (n v w : Nat) : Option (Nat × Nat) :=
  let t := (w + n - v) % n
  if 1 ≤ t ∧ t ≤ orbs n then some (t, v)
  else if 1 ≤ n - t ∧ n - t ≤ orbs n then some (n - t, w)
  else none

/-- The orbits among `x`, `y` that differ from `da` and `db`, without repetition, in increasing order, filled up with 0
on the left. -/
def others (da db x y : Nat) : Nat × Nat :=
  let x' := if x = da ∨ x = db then 0 else x
  let y' := if y = da ∨ y = db ∨ y = x' then 0 else y
  (min x' y', max x' y')

/-- The key of two edges `s`, `t` (orbit and base vertex) of a four-cycle, `x` and `y` the orbits of the other two. -/
def mkKey (n : Nat) (s t : Nat × Nat) (x y : Nat) : Key :=
  ⟨s.1, t.1, (t.2 + n - s.2) % n, (others s.1 t.1 x y).1, (others s.1 t.1 x y).2⟩

/-- The same in increasing order of the orbits; nothing for two edges of the same orbit. -/
def pairKey (n : Nat) (s t : Nat × Nat) (x y : Nat) : List Key :=
  if s.1 < t.1 then [mkKey n s t x y] else if t.1 < s.1 then [mkKey n t s x y] else []

/-- The keys of a four-cycle, given by its four edges. -/
def walkKeys (n : Nat) (s0 s1 s2 s3 : Nat × Nat) : List Key :=
  pairKey n s0 s1 s2.1 s3.1 ++ (pairKey n s0 s2 s1.1 s3.1 ++ (pairKey n s0 s3 s1.1 s2.1 ++
    (pairKey n s1 s2 s0.1 s3.1 ++ (pairKey n s1 s3 s0.1 s2.1 ++ pairKey n s2 s3 s0.1 s1.1))))

/-- The keys of the closed walk `0, v1, v2, v3, 0`. -/
def closedKeys (n v1 v2 v3 : Nat) : List Key :=
  match step n 0 v1, step n v1 v2, step n v2 v3, step n v3 0 with
  | some s0, some s1, some s2, some s3 => walkKeys n s0 s1 s2 s3
  | _, _, _, _ => []

/-- All keys in the order in which the C program meets them. -/
def rawKeys (n : Nat) : List Key :=
  (List.range n).flatMap fun v1 =>
    if v1 = 0 ∨ step n 0 v1 = none then [] else
    (List.range n).flatMap fun v2 =>
      if v2 = 0 ∨ v2 = v1 ∨ step n v1 v2 = none then [] else
      (List.range n).flatMap fun v3 =>
        if v3 = 0 ∨ v3 = v1 ∨ v3 = v2 then [] else closedKeys n v1 v2 v3

/-! ### The hash table -/

/-- The hash value (64 bit arithmetic). -/
def hashKey (k : Key) : UInt64 :=
  let h := UInt64.ofNat k.da
  let h := h * 131 + UInt64.ofNat k.db
  let h := h * 131 + UInt64.ofNat k.dl
  let h := h * 131 + UInt64.ofNat k.o1
  let h := h * 131 + UInt64.ofNat k.o2
  let h := h ^^^ (h >>> 17)
  let h := h * 0x9E3779B97F4A7C15
  h ^^^ (h >>> 29)

/-- The number of cells, `1L << 26`. -/
def cells : Nat := 67108864

/-- The first cell that is tried for a key. -/
def home (k : Key) : Nat := (hashKey k).toNat % cells

/-- The occupied cells and the list of the entries, newest first. -/
structure Table where
  cell : Std.HashMap Nat Key
  log : List (Nat × Key)

/-- Linear probing from the cell `i`: the first free cell, or `none` if the key is found first. -/
def probe (cell : Std.HashMap Nat Key) (k : Key) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, i =>
    match cell[i]? with
    | none => some i
    | some k' => if k' = k then none else probe cell k fuel ((i + 1) % cells)

def Table.ins (t : Table) (k : Key) : Table :=
  match probe t.cell k cells (home k) with
  | none => t
  | some i => ⟨t.cell.insert i k, (i, k) :: t.log⟩

/-- Is the key in the table? -/
def Table.has (t : Table) (k : Key) : Bool := (probe t.cell k cells (home k)).isNone

def table (n : Nat) : Table := (rawKeys n).foldl Table.ins ⟨∅, []⟩

/-- The keys of the table in the order of the cells. -/
def Table.scan (t : Table) : List Key := (t.log.mergeSort fun a b => decide (a.1 ≤ b.1)).map fun e => e.2

/-- A key is left out when a key with the same difference and fewer other orbits is in the table. -/
def subsumed (t : Table) (k : Key) : Bool :=
  (k.o1 != 0 || k.o2 != 0) &&
    (t.has ⟨k.da, k.db, k.dl, 0, 0⟩ ||
      (k.o1 != 0 && k.o2 != 0 && (t.has ⟨k.da, k.db, k.dl, 0, k.o2⟩ || t.has ⟨k.da, k.db, k.dl, 0, k.o1⟩)))

/-! ### Clauses of the keys -/

/-- The definition of the auxiliary variable `y` of the triple of a key. -/
def defY (n y : Nat) (k : Key) : List Cls :=
  (List.range n).map fun g => [neg (X n k.da g), neg (X n k.db (g + n - k.dl)), pos y]

/-- The clause that forbids the difference. -/
def forbid (n y : Nat) (k : Key) : Cls :=
  neg y :: ((if k.o1 = 0 then [] else [neg (P n k.o1)]) ++ (if k.o2 = 0 then [] else [neg (P n k.o2)]))

structure KeyState where
  nv : Nat
  /-- the auxiliary variables of the triples -/
  yv : Std.HashMap (Nat × Nat × Nat) Nat
  /-- the blocks of clauses, newest first -/
  out : List (List Cls)

def keyStep (n : Nat) (st : KeyState) (k : Key) : KeyState :=
  match st.yv[(k.da, k.db, k.dl)]? with
  | some y => ⟨st.nv, st.yv, [forbid n y k] :: st.out⟩
  | none => ⟨st.nv + 1, st.yv.insert (k.da, k.db, k.dl) (st.nv + 1),
      (defY n (st.nv + 1) k ++ [forbid n (st.nv + 1) k]) :: st.out⟩

def keyPart (n : Nat) (ks : List Key) (nv : Nat) : KeyState := ks.foldl (keyStep n) ⟨nv, ∅, []⟩

/-! ## At least `k` orbits -/

/-- The row `i` of the counter for at most `m` absent orbits.  The variable `nv + j` says that at least `j` of the orbits
`1 .. i` are absent; `nv - m + j` is the one of the row before. -/
def cardRow (n m i nv : Nat) : List Cls :=
  [pos (P n i), pos (nv + 1)] ::
    if i = 1 then [] else
      (List.range m).map (fun j => [neg (nv - m + (j + 1)), pos (nv + (j + 1))]) ++
      ((List.range (m - 1)).map (fun j => [pos (P n i), neg (nv - m + (j + 1)), pos (nv + (j + 2))]) ++
        [[pos (P n i), neg (nv - m + m)]])

def cardRows (n m : Nat) : List Nat → Nat → List Cls × Nat
  | [], nv => ([], nv)
  | i :: is, nv =>
    let r := cardRows n m is (nv + m)
    (cardRow n m i nv ++ r.1, r.2)

/-- The orbits `1 .. H`. -/
def orbitList (n : Nat) : List Nat := List.range' 1 (orbs n)

def cardPart (n k nv : Nat) : List Cls × Nat :=
  if orbs n < k then ([[pos 1], [neg 1]], nv)
  else if orbs n - k = 0 then ((orbitList n).map (fun d => [pos (P n d)]), nv)
  else cardRows n (orbs n - k) (orbitList n) nv

/-! ## The smallest present orbit has the offset 0 -/

def firstClause (n d : Nat) : Cls :=
  neg (P n d) :: ((List.range (d - 1)).map (fun e => pos (P n (e + 1))) ++ [pos (X n d 0)])

/-! ## Lex-leader clauses -/

/-- The orbit of a difference. -/
def orbitOf (n t : Nat) : Nat := if t % n ≤ orbs n then t % n else n - t % n

/-- The inverse of `u` modulo `n`. -/
def inverse (n u : Nat) : Nat := ((List.range n).find? fun t => u * t % n == 1).getD 0

/-- The units in the order of the C program: one of every pair `u`, `n - u`, and also `n - 1`. -/
def units (n : Nat) : List Nat :=
  (List.range n).filter fun u => decide (2 ≤ u) && (Nat.gcd u n == 1 && (decide (2 * u < n) || u == n - 1))

/-- The presence vector is lexicographically at least its image under the multiplier `w`.  `prev` is the variable that
says that both agree so far (0: nothing has been compared yet). -/
def lexChain (n w : Nat) : List Nat → Nat → Nat → List Cls × Nat
  | [], _, nv => ([], nv)
  | e :: es, prev, nv =>
    let f := orbitOf n (w * e)
    let pre : Cls := if prev = 0 then [] else [neg prev]
    if f = e then lexChain n w es prev nv
    else if e < orbs n then
      let r := lexChain n w es (nv + 1) (nv + 1)
      ((pre ++ [pos (P n e), neg (P n f)]) :: (pre ++ [neg (P n e), neg (P n f), pos (nv + 1)]) ::
        (pre ++ [pos (P n e), pos (P n f), pos (nv + 1)]) :: r.1, r.2)
    else
      let r := lexChain n w es prev nv
      ((pre ++ [pos (P n e), neg (P n f)]) :: r.1, r.2)

def lexPart (n : Nat) : List Nat → Nat → List Cls × Nat
  | [], nv => ([], nv)
  | u :: us, nv =>
    let c := lexChain n (inverse n u) (orbitList n) 0 nv
    let r := lexPart n us c.2
    (c.1 ++ r.1, r.2)

/-! ## The formula -/

/-- The clauses with the numbers of the header. -/
structure Formula where
  clauses : CNF Nat
  vars : Nat
  keys : Nat
  subs : Nat
  lex : Nat

def build (n k sym : Nat) : Formula :=
  let t := table n
  let all := t.scan
  let kept := all.filter fun q => !subsumed t q
  let c1 := orbitPart n (orbitList n) (orbs n * n + orbs n)
  let c2 := keyPart n kept c1.2
  let c3 := cardPart n k c2.nv
  let c4 := if sym % 2 = 1 then (orbitList n).map (firstClause n) else []
  let us := if sym / 2 % 2 = 1 then units n else []
  let c5 := lexPart n us c3.2
  ⟨c1.1 ++ (c2.out.reverse.flatten ++ (c3.1 ++ (c4 ++ c5.1))), c5.2, kept.length, all.length - kept.length, us.length⟩

/-- **The formula that the C program `cycenc n k sym` writes.** -/
def formula (n k sym : Nat) : CNF Nat := (build n k sym).clauses

end CycEnc
