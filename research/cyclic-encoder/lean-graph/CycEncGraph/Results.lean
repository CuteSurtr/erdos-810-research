import CycEncGraph.Orbits
import CycEnc.Cubes

/-!
# 43 and 56 vertices

Everything about the formulas enters as a hypothesis (a verdict about an exact DIMACS text).
-/

set_option autoImplicit false

namespace CycEnc

open Std.Sat

/-- **All `n` and `k`, modulo one verdict.**  If the text that `cycenc n k sym` writes is an unsatisfiable formula, then a
cyclic rainbow colouring on `n` vertices has at most `(k - 1) n` edges. -/
theorem cyclic_bound (n k sym : ℕ) [NeZero n] (hu : CNF.Unsat (readDimacs (text n k sym))) :
    ∀ (G : SimpleGraph (ZMod n)) (c : Sym2 (ZMod n) → ZMod n), IsCyclicRainbow G c → G.edgeSet.ncard ≤ (k - 1) * n :=
  fun _ _ h => h.edges_le hu

/-- **43 vertices, modulo one verdict**: the base formula (SHA-256 67c8465b...) is unsatisfiable. -/
theorem cyclic_43 (hu : CNF.Unsat (readDimacs (text 43 11 3))) :
    ∀ (G : SimpleGraph (ZMod 43)) (c : Sym2 (ZMod 43) → ZMod 43), IsCyclicRainbow G c → G.edgeSet.ncard ≤ 430 :=
  fun G c h => le_of_le_of_eq (cyclic_bound 43 11 3 hu G c h) (by decide)

/-- **43 vertices, modulo the 3,705 leaf verdicts.** -/
theorem cyclic_43_of_leaves (leaf : ∀ c ∈ cubes43, CNF.Unsat (readDimacs (textWith 43 11 3 (unitsOf c)))) :
    ∀ (G : SimpleGraph (ZMod 43)) (c : Sym2 (ZMod 43) → ZMod 43), IsCyclicRainbow G c → G.edgeSet.ncard ≤ 430 :=
  cyclic_43 (unsat_43_of_leaves leaf)

/-- 43 vertices in orbit form: at most ten orbits, modulo one verdict. -/
theorem orbits_43 (hu : CNF.Unsat (readDimacs (text 43 11 3))) (D : Finset ℕ) (g : ℕ → ZMod 43)
    (h : OrbitColouring 43 D g) : D.card ≤ 10 := by
  have := h.card_lt hu
  omega

/-- **56 vertices, a reduction only** (no verdict about the formula, SHA-256 7a96db2d..., is known): if the formula is
unsatisfiable, then a cyclic rainbow colouring on 56 vertices has at most 728 edges. -/
theorem cyclic_56 (hu : CNF.Unsat (readDimacs (text 56 14 3))) :
    ∀ (G : SimpleGraph (ZMod 56)) (c : Sym2 (ZMod 56) → ZMod 56), IsCyclicRainbow G c → G.edgeSet.ncard ≤ 728 :=
  fun G c h => le_of_le_of_eq (cyclic_bound 56 14 3 hu G c h) (by decide)

/-- The same reduction read the other way: a cyclic rainbow colouring on 56 vertices with at least 784 = 56²/4 edges
satisfies the formula. -/
theorem cyclic_56_sat (G : SimpleGraph (ZMod 56)) (c : Sym2 (ZMod 56) → ZMod 56) (h : IsCyclicRainbow G c)
    (he : 784 ≤ G.edgeSet.ncard) : ∃ a, CNF.eval a (readDimacs (text 56 14 3)) = true := by
  rw [readDimacs_text]
  exact h.sat 3 he

/-- 56 vertices in orbit form. -/
theorem orbits_56 (hu : CNF.Unsat (readDimacs (text 56 14 3))) (D : Finset ℕ) (g : ℕ → ZMod 56)
    (h : OrbitColouring 56 D g) : D.card ≤ 13 := by
  have := h.card_lt hu
  omega

end CycEnc

#print axioms CycEnc.cyclic_bound
#print axioms CycEnc.cyclic_43
#print axioms CycEnc.cyclic_43_of_leaves
#print axioms CycEnc.orbits_43
#print axioms CycEnc.cyclic_56
#print axioms CycEnc.cyclic_56_sat
#print axioms CycEnc.orbits_56
