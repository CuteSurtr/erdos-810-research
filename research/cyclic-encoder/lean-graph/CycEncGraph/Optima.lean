import CycEncGraph.Equivalence
import CycEncGraph.Trees
import CycEnc.Colourings
import CycEnc.ColouringsBig

/-!
# Exact values

A checked list of orbits gives the lower bound, an unsatisfiable text gives the upper bound.  The verdicts are hypotheses
about exact DIMACS texts.
-/

set_option autoImplicit false

namespace CycEnc

open Std.Sat

/-- The numbers of edges of the cyclic rainbow colourings on `n` vertices. -/
def CyclicEdges (n : ℕ) : Set ℕ :=
  {e : ℕ | ∃ (G : SimpleGraph (ZMod n)) (c : Sym2 (ZMod n) → ZMod n), IsCyclicRainbow G c ∧ G.edgeSet.ncard = e}

/-- **Lower bound** from a checked list of orbits with offsets. -/
theorem lower_of_witness (n k : ℕ) [NeZero n] {w : List (ℕ × ℕ)} (h : witnessOK n k w = true) :
    ∃ e ∈ CyclicEdges n, k * n ≤ e := by
  obtain ⟨M⟩ := model_of_witness (NeZero.pos n) h
  obtain ⟨c, hc⟩ := exists_orbitColour M.orbitColouring.1 fun d => (M.off d : ZMod n)
  refine ⟨_, ⟨_, c, M.orbitColouring.cyclic hc, rfl⟩, ?_⟩
  rw [M.orbitColouring.edges]
  exact Nat.mul_le_mul_right n M.card_orbitSet

/-- **Exact value**, modulo one verdict. -/
theorem optimum (n k sym : ℕ) [NeZero n] {w : List (ℕ × ℕ)} (h : witnessOK n k w = true)
    (hu : CNF.Unsat (readDimacs (text n (k + 1) sym))) : IsGreatest (CyclicEdges n) (k * n) := by
  have upper : ∀ e ∈ CyclicEdges n, e ≤ k * n := by
    rintro e ⟨G, c, hG, rfl⟩
    have := hG.edges_le hu
    rwa [Nat.add_sub_cancel] at this
  obtain ⟨e, he, hk⟩ := lower_of_witness n k h
  have : e = k * n := le_antisymm (upper e he) hk
  exact ⟨this ▸ he, upper⟩

/-- **`3 ≤ n ≤ 36`**: the largest number of edges is `kmax n * n`, modulo one verdict for each `n`. -/
theorem optimum_small (n : ℕ) (h3 : 3 ≤ n) (h36 : n ≤ 36) (hu : CNF.Unsat (readDimacs (text n (kmax n + 1) 3))) :
    IsGreatest (CyclicEdges n) (kmax n * n) := by
  haveI : NeZero n := ⟨by omega⟩
  exact optimum n (kmax n) 3 (colouring_ok n h3 h36) hu

theorem optimum_37 (hu : CNF.Unsat (readDimacs (text 37 10 3))) : IsGreatest (CyclicEdges 37) 333 :=
  optimum 37 9 3 colouring37_ok hu

theorem optimum_38 (hu : CNF.Unsat (readDimacs (text 38 10 3))) : IsGreatest (CyclicEdges 38) 342 :=
  optimum 38 9 3 colouring38_ok hu

theorem optimum_39 (hu : CNF.Unsat (readDimacs (text 39 10 3))) : IsGreatest (CyclicEdges 39) 351 :=
  optimum 39 9 3 colouring39_ok hu

theorem optimum_40 (hu : CNF.Unsat (readDimacs (text 40 11 3))) : IsGreatest (CyclicEdges 40) 400 :=
  optimum 40 10 3 colouring40_ok hu

theorem optimum_41 (hu : CNF.Unsat (readDimacs (text 41 11 3))) : IsGreatest (CyclicEdges 41) 410 :=
  optimum 41 10 3 colouring41_ok hu

theorem optimum_42 (hu : CNF.Unsat (readDimacs (text 42 11 3))) : IsGreatest (CyclicEdges 42) 420 :=
  optimum 42 10 3 colouring42_ok hu

/-- 43 vertices, modulo one verdict. -/
theorem optimum_43 (hu : CNF.Unsat (readDimacs (text 43 11 3))) : IsGreatest (CyclicEdges 43) 430 :=
  optimum 43 10 3 colouring43_ok hu

/-- 43 vertices, modulo the 3,705 leaf verdicts. -/
theorem optimum_43_of_leaves (leaf : ∀ c ∈ cubes43, CNF.Unsat (readDimacs (textWith 43 11 3 (unitsOf c)))) :
    IsGreatest (CyclicEdges 43) 430 :=
  optimum_43 (unsat_43_of_leaves leaf)

/-- 44 vertices, modulo the 24 leaf verdicts. -/
theorem optimum_44_of_leaves
    (leaf : ∀ c ∈ treeCubes 44 12 tree44, CNF.Unsat (readDimacs (textWith 44 11 3 (unitsOf c)))) :
    IsGreatest (CyclicEdges 44) 440 :=
  optimum 44 10 3 colouring44_ok (unsat_of_tree tree44_ok leaf)

/-- 47 vertices, modulo the 29 leaf verdicts. -/
theorem optimum_47_of_leaves
    (leaf : ∀ c ∈ treeCubes 47 12 tree47, CNF.Unsat (readDimacs (textWith 47 12 3 (unitsOf c)))) :
    IsGreatest (CyclicEdges 47) 517 :=
  optimum 47 11 3 colouring47_ok (unsat_of_tree tree47_ok leaf)

/-- 48 vertices, modulo the 7,811 leaf verdicts. -/
theorem optimum_48_of_leaves
    (leaf : ∀ c ∈ treeCubes 48 12 tree48, CNF.Unsat (readDimacs (textWith 48 12 3 (unitsOf c)))) :
    IsGreatest (CyclicEdges 48) 528 :=
  optimum 48 11 3 colouring48_ok (unsat_of_tree tree48_ok leaf)

/-- 52 vertices, modulo the 10,872 leaf verdicts. -/
theorem optimum_52_of_leaves
    (leaf : ∀ c ∈ treeCubes 52 12 tree52, CNF.Unsat (readDimacs (textWith 52 13 3 (unitsOf c)))) :
    IsGreatest (CyclicEdges 52) 624 :=
  optimum 52 12 3 colouring52_ok (unsat_of_tree tree52_ok leaf)

/-- 56 vertices: 728 edges are possible (no hypothesis). -/
theorem lower_56 : ∃ e ∈ CyclicEdges 56, 728 ≤ e := lower_of_witness 56 13 colouring56_ok

/-- 56 vertices: if the formula for `k = 14` is unsatisfiable (open), then 728 is the largest number of edges. -/
theorem optimum_56 (hu : CNF.Unsat (readDimacs (text 56 14 3))) : IsGreatest (CyclicEdges 56) 728 :=
  optimum 56 13 3 colouring56_ok hu

end CycEnc

#print axioms CycEnc.lower_of_witness
#print axioms CycEnc.optimum
#print axioms CycEnc.optimum_small
#print axioms CycEnc.optimum_43
#print axioms CycEnc.optimum_43_of_leaves
#print axioms CycEnc.optimum_44_of_leaves
#print axioms CycEnc.optimum_47_of_leaves
#print axioms CycEnc.optimum_48_of_leaves
#print axioms CycEnc.optimum_52_of_leaves
#print axioms CycEnc.lower_56
#print axioms CycEnc.optimum_56
