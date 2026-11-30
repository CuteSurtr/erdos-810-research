import Cyc43Graph.Colouring
import Cyc43.GenText

/-!
# At most 430 edges, given the 3,705 leaf verdicts
-/

set_option autoImplicit false

namespace Cyc43

open Std.Sat Finset

/-- The 3,705 verdicts about the exact DIMACS texts of the leaf formulas. -/
def LeafVerdicts : Prop := ∀ cube ∈ cubes, CNF.Unsat (readDimacs (genLeafText cube))

theorem no_model (leaf : LeafVerdicts) : ¬ Nonempty Model := by
  rintro ⟨M⟩
  have h := gen_unsat leaf M.val
  rw [readDimacs_genText, M.gen_sat] at h
  exact absurd h (by decide)

variable {G : SimpleGraph (ZMod 43)} {c : Sym2 (ZMod 43) → ZMod 43}

open Classical in
theorem IsCyclicRainbow.degree_zero_le (h : IsCyclicRainbow G c) (leaf : LeafVerdicts) :
    (Finset.univ.filter fun x : ZMod 43 => G.Adj 0 x).card ≤ 20 := by
  by_contra hlt
  have e := h.degree_eq (one_ne_zero : (1 : ZMod 43) ≠ 0)
  exact no_model leaf (h.exists_model (by omega))

open Classical in
theorem IsCyclicRainbow.degree_rot (h : IsCyclicRainbow G c) (v : ZMod 43) :
    G.degree v = (Finset.univ.filter fun x : ZMod 43 => G.Adj 0 x).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  symm
  apply Finset.card_bij (fun x _ => x + v)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [SimpleGraph.mem_neighborFinset]
    have := (h.rot_add v hx).1
    rwa [zero_add] at this
  · intro x _ y _ hxy
    exact add_right_cancel hxy
  · intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    refine ⟨y - v, ?_, by ring⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have := (h.rot_add (-v) hy).1
    rwa [add_neg_cancel, ← sub_eq_add_neg] at this

open Classical in
/-- The number of edges is 43 times half the degree. -/
theorem IsCyclicRainbow.edges (h : IsCyclicRainbow G c) :
    2 * G.edgeSet.ncard = 43 * (Finset.univ.filter fun x : ZMod 43 => G.Adj 0 x).card := by
  have hs := G.sum_degrees_eq_twice_card_edges
  rw [Finset.sum_congr rfl fun v _ => h.degree_rot v, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul] at hs
  rw [Set.ncard_eq_toFinset_card']
  exact hs.symm

/-- **Upper bound.**  Given the leaf verdicts, a cyclic rainbow colouring on 43 vertices has at most 430 edges. -/
theorem IsCyclicRainbow.edges_le (h : IsCyclicRainbow G c) (leaf : LeafVerdicts) : G.edgeSet.ncard ≤ 430 := by
  have h1 := h.edges
  have h2 := h.degree_zero_le leaf
  omega

end Cyc43

#print axioms Cyc43.IsCyclicRainbow.exists_model
#print axioms Cyc43.IsCyclicRainbow.edges_le
