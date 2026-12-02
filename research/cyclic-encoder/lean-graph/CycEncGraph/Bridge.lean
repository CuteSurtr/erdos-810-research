import BruteForce
import CycEncGraph.Equivalence

/-!
# The same statements with the definitions of the finite model of problem 810

`BruteForce.lean` defines edge labelings, "rainbow for the four-cycle" (`IsRainbowFor (cycleGraph 4)`) and the extremal
function `M(n)` (`maxRainbowC4Edges`).  Here the bounds and the equivalence are stated with these definitions.
-/

set_option autoImplicit false

namespace CycEnc

open Std.Sat SimpleGraph

section
variable {n : ℕ} {G : SimpleGraph (ZMod n)}

open Classical in
/-- An edge labeling as a function on all pairs (0 outside the graph). -/
noncomputable def ofLabeling (C : G.EdgeLabeling (ZMod n)) (e : Sym2 (ZMod n)) : ZMod n :=
  if h : e ∈ G.edgeSet then C ⟨e, h⟩ else 0

theorem ofLabeling_mk (C : G.EdgeLabeling (ZMod n)) {u v : ZMod n} (h : G.Adj u v) :
    ofLabeling C s(u, v) = C.get u v h := by
  have h' : s(u, v) ∈ G.edgeSet := h
  rw [ofLabeling, dif_pos h']
  rfl

/-- A cyclic rainbow colouring is a rotation invariant graph with an edge labeling that is rainbow for the four-cycle and
that commutes with the rotation. -/
theorem isCyclicRainbow_iff (C : G.EdgeLabeling (ZMod n)) : IsCyclicRainbow G (ofLabeling C) ↔
    (∀ u v, G.Adj u v → G.Adj (u + 1) (v + 1)) ∧
    (∀ u v (h : G.Adj u v) (h' : G.Adj (u + 1) (v + 1)), C.get (u + 1) (v + 1) h' = C.get u v h + 1) ∧
    C.IsRainbowFor (cycleGraph 4) := by
  rw [EdgeLabeling.isRainbowFor_cycleGraph_four_iff]
  constructor
  · intro h
    refine ⟨h.rot, fun u v h1 h2 => ?_, fun a b c d hab hbc hcd hda hac hbd => ?_⟩
    · have := h.col u v h1
      rwa [ofLabeling_mk C h1, ofLabeling_mk C h2] at this
    · have := h.rainbow a b c d hab hbc hcd hda hac hbd
      rwa [ofLabeling_mk C hab, ofLabeling_mk C hbc, ofLabeling_mk C hcd, ofLabeling_mk C hda] at this
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun u v huv => ?_, fun a b c d hab hbc hcd hda hac hbd => ?_⟩
    · rw [ofLabeling_mk C huv, ofLabeling_mk C (h1 u v huv)]
      exact h2 u v huv _
    · rw [ofLabeling_mk C hab, ofLabeling_mk C hbc, ofLabeling_mk C hcd, ofLabeling_mk C hda]
      exact h3 a b c d hab hbc hcd hda hac hbd

/-- **The bound, with the definitions of the finite model, modulo one verdict.** -/
theorem labeling_bound [NeZero n] {k sym : ℕ} (hu : CNF.Unsat (readDimacs (text n k sym))) (C : G.EdgeLabeling (ZMod n))
    (rot : ∀ u v, G.Adj u v → G.Adj (u + 1) (v + 1))
    (col : ∀ u v (h : G.Adj u v) (h' : G.Adj (u + 1) (v + 1)), C.get (u + 1) (v + 1) h' = C.get u v h + 1)
    (rainbow : C.IsRainbowFor (cycleGraph 4)) : G.edgeSet.ncard ≤ (k - 1) * n :=
  ((isCyclicRainbow_iff C).mpr ⟨rot, col, rainbow⟩).edges_le hu

end

/-- A satisfying assignment of the formula gives the lower bound `k n ≤ M(n)`. -/
theorem lower_bound_of_sat (n k sym : ℕ) [NeZero n] (hn : n ≤ 223)
    (h : ∃ a, CNF.eval a (readDimacs (text n k sym)) = true) : k * n ≤ Erdos810.maxRainbowC4Edges n := by
  obtain ⟨G, c, hG, hk⟩ := (sat_iff_cyclic n k sym hn).mp h
  rw [Erdos810.le_maxRainbowC4Edges_iff]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := NeZero.pos n; omega⟩
  let C : G.EdgeLabeling (ZMod (m + 1)) := fun e => c e.val
  refine ⟨G, hk, C, ?_⟩
  have : C.IsRainbowFor (cycleGraph 4) := by
    rw [EdgeLabeling.isRainbowFor_cycleGraph_four_iff]
    exact fun a b x d hab hbc hcd hda hac hbd => hG.rainbow a b x d hab hbc hcd hda hac hbd
  exact this

/-- 43 vertices, with the definitions of the finite model, modulo one verdict. -/
theorem labeling_43 (hu : CNF.Unsat (readDimacs (text 43 11 3))) (G : SimpleGraph (ZMod 43))
    (C : G.EdgeLabeling (ZMod 43)) (rot : ∀ u v, G.Adj u v → G.Adj (u + 1) (v + 1))
    (col : ∀ u v (h : G.Adj u v) (h' : G.Adj (u + 1) (v + 1)), C.get (u + 1) (v + 1) h' = C.get u v h + 1)
    (rainbow : C.IsRainbowFor (cycleGraph 4)) : G.edgeSet.ncard ≤ 430 :=
  labeling_bound hu C rot col rainbow

/-- 56 vertices: a satisfying assignment of the formula (none is known) would give `784 ≤ M(56)`. -/
theorem lower_bound_56_of_sat (h : ∃ a, CNF.eval a (readDimacs (text 56 14 3)) = true) :
    784 ≤ Erdos810.maxRainbowC4Edges 56 :=
  lower_bound_of_sat 56 14 3 (by norm_num) h

end CycEnc

#print axioms CycEnc.isCyclicRainbow_iff
#print axioms CycEnc.labeling_bound
#print axioms CycEnc.lower_bound_of_sat
#print axioms CycEnc.labeling_43
#print axioms CycEnc.lower_bound_56_of_sat
