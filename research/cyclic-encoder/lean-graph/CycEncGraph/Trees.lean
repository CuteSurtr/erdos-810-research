import CycEncGraph.Results
import CycEnc.TreesSmall
import CycEnc.Tree48
import CycEnc.Tree52

/-!
# 44, 47, 48 and 52 vertices

The public refutations for these numbers of vertices are trees of cubes; every leaf has its own verdict.  That the leaves
cover is proved here (`unsat_of_tree`, with the trees checked in the kernel); the verdicts are hypotheses about the exact
DIMACS texts of the leaves.
-/

set_option autoImplicit false

namespace CycEnc

open Std.Sat

/-- A refutation of all leaves of a well formed tree bounds the cyclic rainbow colourings. -/
theorem cyclic_of_tree (n k sym fuel : ℕ) [NeZero n] (tokens : List ℕ) (hok : treeOK n fuel tokens = true)
    (leaf : ∀ c ∈ treeCubes n fuel tokens, CNF.Unsat (readDimacs (textWith n k sym (unitsOf c)))) :
    ∀ (G : SimpleGraph (ZMod n)) (c : Sym2 (ZMod n) → ZMod n), IsCyclicRainbow G c → G.edgeSet.ncard ≤ (k - 1) * n :=
  cyclic_bound n k sym (unsat_of_tree hok leaf)

/-- 44 vertices: at most 440 edges, modulo the 24 leaf verdicts. -/
theorem cyclic_44_of_leaves
    (leaf : ∀ c ∈ treeCubes 44 12 tree44, CNF.Unsat (readDimacs (textWith 44 11 3 (unitsOf c)))) :
    ∀ (G : SimpleGraph (ZMod 44)) (c : Sym2 (ZMod 44) → ZMod 44), IsCyclicRainbow G c → G.edgeSet.ncard ≤ 440 :=
  fun G c h => le_of_le_of_eq (cyclic_of_tree 44 11 3 12 tree44 tree44_ok leaf G c h) (by decide)

/-- 47 vertices: at most 517 edges, modulo the 29 leaf verdicts. -/
theorem cyclic_47_of_leaves
    (leaf : ∀ c ∈ treeCubes 47 12 tree47, CNF.Unsat (readDimacs (textWith 47 12 3 (unitsOf c)))) :
    ∀ (G : SimpleGraph (ZMod 47)) (c : Sym2 (ZMod 47) → ZMod 47), IsCyclicRainbow G c → G.edgeSet.ncard ≤ 517 :=
  fun G c h => le_of_le_of_eq (cyclic_of_tree 47 12 3 12 tree47 tree47_ok leaf G c h) (by decide)

/-- 48 vertices: at most 528 edges, modulo the 7,811 leaf verdicts. -/
theorem cyclic_48_of_leaves
    (leaf : ∀ c ∈ treeCubes 48 12 tree48, CNF.Unsat (readDimacs (textWith 48 12 3 (unitsOf c)))) :
    ∀ (G : SimpleGraph (ZMod 48)) (c : Sym2 (ZMod 48) → ZMod 48), IsCyclicRainbow G c → G.edgeSet.ncard ≤ 528 :=
  fun G c h => le_of_le_of_eq (cyclic_of_tree 48 12 3 12 tree48 tree48_ok leaf G c h) (by decide)

/-- 52 vertices: at most 624 edges, modulo the 10,872 leaf verdicts. -/
theorem cyclic_52_of_leaves
    (leaf : ∀ c ∈ treeCubes 52 12 tree52, CNF.Unsat (readDimacs (textWith 52 13 3 (unitsOf c)))) :
    ∀ (G : SimpleGraph (ZMod 52)) (c : Sym2 (ZMod 52) → ZMod 52), IsCyclicRainbow G c → G.edgeSet.ncard ≤ 624 :=
  fun G c h => le_of_le_of_eq (cyclic_of_tree 52 13 3 12 tree52 tree52_ok leaf G c h) (by decide)

end CycEnc

#print axioms CycEnc.cyclic_of_tree
#print axioms CycEnc.cyclic_44_of_leaves
#print axioms CycEnc.cyclic_47_of_leaves
#print axioms CycEnc.cyclic_48_of_leaves
#print axioms CycEnc.cyclic_52_of_leaves
