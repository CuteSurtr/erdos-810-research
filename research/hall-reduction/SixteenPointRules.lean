import SixteenPointSymmetry
import SixteenPointCertificate
import Std.Sat.CNF.Relabel

/-! # Checking the combinatorial meaning of each clause in the LRAT core -/

set_option autoImplicit false
namespace Erdos810.SixteenSearch

open TripleIncidence Std.Sat

inductive Atom
  | constant (b : Bool)
  | selected (i : Nat)
  | tally (v n k : Nat)
  | prefix (permutation size : Nat)
  deriving DecidableEq, Inhabited, Repr

/-- The threshold in an empty prefix and the zero threshold are constants. -/
def threshold (v n k : Nat) : Atom :=
  if k = 0 then .constant true else if n = 0 then .constant false else .tally v n k

def meaning (G : Family) : Atom → Bool
  | .constant b => b
  | .selected i => chosen G i
  | .tally v n k => decide (k ≤ (((row v).take n).filter (chosen G)).length)
  | .prefix k n => prefixEqual G k n

inductive Rule
  | constant (value : Bool)
  | step (vertex position cutoff mode : Nat)
  | finish (vertex : Nat) (upper : Bool)
  | lex (permutation start position mode : Nat)
  | geometry (indices witness : List Nat)
  deriving Inhabited, Repr

/-- The step clauses implement the usual prefix-cardinality recurrence. The lex
clauses propagate equality until the first difference under a permutation. -/
def Rule.clause : Rule → CNF.Clause Atom
  | .constant b => [(.constant b,b)]
  | .step v i k mode =>
    let a := threshold v i (k+1)
    let b := threshold v i k
    let x := Atom.selected ((row v)[i]?.getD 0)
    let c := threshold v (i+1) (k+1)
    match mode with
    | 0 => [(a,false),(c,true)]
    | 1 => [(x,false),(b,false),(c,true)]
    | 2 => [(c,false),(a,true),(x,true)]
    | _ => [(c,false),(a,true),(b,true)]
  | .finish v upper =>
    if upper then [(threshold v (row v).length (target v+1),false)]
    else [(threshold v (row v).length (target v),true)]
  | .lex k start i mode =>
    let pre := if start = 0 then [] else [(Atom.prefix k start,false)]
    let x := Atom.selected i
    let y := Atom.selected (moved k i)
    let next := Atom.prefix k (i+1)
    pre ++ match mode with
      | 0 => [(x,true),(y,false)]
      | 1 => [(x,true),(y,true),(next,true)]
      | _ => [(x,false),(y,false),(next,true)]
  | .geometry ids _ => ids.map (fun i ↦ (.selected i,false))

/-- Witness labels 0–3 refer to the prescribed arms. Later labels are option
indices offset by four. -/
def witnessEdge (j : Nat) : Edge :=
  if h : j < 4 then ({0,⟨j+1,by omega⟩,⟨9+j,by omega⟩} : Edge) else edge (j-4)

def geometryValid (ids witness : List Nat) : Prop :=
  let F := (witness.map witnessEdge).toFinset
  (∀ j ∈ witness, j < 4 ∨ j-4 ∈ ids) ∧
  ((∃ t ∈ F, ∃ s ∈ F, s ≠ t ∧ 1 < (t ∩ s).card) ∨ (F.card = 4 ∧ (F.biUnion id).card ≤ 7))

instance (ids witness : List Nat) : Decidable (geometryValid ids witness) := by
  unfold geometryValid
  infer_instance

/-- Positions skipped between two lex gates are fixed by their permutation. -/
def skips (k start i : Nat) : Bool :=
  (List.range i).all (fun j ↦ decide (j < start) || decide (moved k j = j))

def Rule.valid : Rule → Bool
  | .constant _ => true
  | .step v i _ _ => decide (i < (row v).length)
  | .finish v _ => decide (v < 16)
  | .lex k start i _ => decide (k < 15 ∧ i < 319 ∧ start ≤ i) && skips k start i
  | .geometry ids w => decide (geometryValid ids w)

private def natRows (s : String) : List (List Nat) :=
  ((s.splitOn "\n").filter (fun line ↦ !line.isEmpty)).map (fun line ↦ (line.splitOn " ").filterMap String.toNat?)

private def parseAtom : List Nat → Atom
  | [0] => .constant false
  | [1] => .constant true
  | [2,i] => .selected i
  | [3,v,n,k] => .tally v n k
  | [4,k,n] => .prefix k n
  | _ => .constant false

private def parseRule : List Nat → Rule
  | [0,b] => .constant (b != 0)
  | [1,v,i,k,m] => .step v i k m
  | [2,v,b] => .finish v (b != 0)
  | [3,k,a,i,m] => .lex k a i m
  | 4 :: n :: xs => .geometry (xs.take n) (xs.drop n)
  | _ => .geometry [] []

private def atoms := ((natRows (include_str "sixteen/atoms.txt")).map parseAtom).toArray

def label (i : Nat) : Atom := atoms[i]?.getD (.constant false)

def witnesses := (natRows (include_str "sixteen/rules.txt")).map parseRule

/-- Every literal in the certified input agrees with its supplied semantic
rule, and every geometric or positional witness satisfies its side conditions. -/
theorem checked_annotations : CNF.relabel label SixteenCertificate.clauses = witnesses.map Rule.clause ∧
    witnesses.all Rule.valid = true := by native_decide

end Erdos810.SixteenSearch

#assert_no_sorry Erdos810.SixteenSearch.checked_annotations
