import Std.Sat.CNF

/-!
# Composition of cube refutations

A CNF formula is unsatisfiable when
* for every cube of a list, the formula together with the unit clauses of the cube is unsatisfiable, and
* the formula together with the negations of all the cubes is unsatisfiable (the cubes cover every model).
-/

set_option autoImplicit false

namespace Cyc43

open Std.Sat

universe u
variable {α : Type u}

/-- The unit clauses of a cube. -/
def units (cube : List (Literal α)) : CNF α := cube.map fun l => [l]

/-- The clause that excludes a cube: the disjunction of the negated literals. -/
def blocker (cube : List (Literal α)) : CNF.Clause α := cube.map Literal.negate

/-- The clauses that exclude every cube of a list. -/
def blockers (cubes : List (List (Literal α))) : CNF α := cubes.map blocker

theorem eval_blocker (a : α → Bool) (cube : List (Literal α)) :
    CNF.Clause.eval a (blocker cube) = !CNF.eval a (units cube) := by
  induction cube with
  | nil => rfl
  | cons l tail ih =>
    obtain ⟨i, pol⟩ := l
    have head : CNF.Clause.eval a (blocker ((i, pol) :: tail))
        = ((a i == !pol) || CNF.Clause.eval a (blocker tail)) := rfl
    have unit : CNF.eval a (units ((i, pol) :: tail))
        = ((a i == pol || false) && CNF.eval a (units tail)) := rfl
    rw [head, unit, ih]
    cases a i <;> cases pol <;> simp

theorem eval_eq_true_iff (a : α → Bool) (f : CNF α) :
    CNF.eval a f = true ↔ ∀ c ∈ f, CNF.Clause.eval a c = true := by
  simp [CNF.eval, List.all_eq_true]

/-- **Composition.**  Refutations of `base` under every cube and a refutation of `base` together with all the
negated cubes give a refutation of `base`. -/
theorem unsat_of_leaves_of_cover (base : CNF α) (cubes : List (List (Literal α)))
    (leaf : ∀ c ∈ cubes, CNF.Unsat (base ++ units c))
    (cover : CNF.Unsat (base ++ blockers cubes)) : CNF.Unsat base := by
  intro a
  cases hbase : CNF.eval a base with
  | false => rfl
  | true =>
    exfalso
    have hblock : CNF.eval a (blockers cubes) = true := by
      rw [eval_eq_true_iff]
      intro c hc
      obtain ⟨cube, hcube, rfl⟩ := List.mem_map.mp hc
      rw [eval_blocker]
      have h := leaf cube hcube a
      rw [CNF.eval_append, hbase, Bool.true_and] at h
      rw [h]
      rfl
    have h := cover a
    rw [CNF.eval_append, hbase, hblock] at h
    exact absurd h (by decide)

end Cyc43

#print axioms Cyc43.unsat_of_leaves_of_cover
