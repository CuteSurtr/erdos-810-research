import SharpPlanarObstruction
import PlanarCupExtension

namespace SharpPlanarObstruction

open ErdosSzekeres PlanarCupExtension

/-- A cup with at most n+2 points outside it extends by at most one point to a weak delta. -/
theorem cup_extension {W K : Finset Point} {n : Nat} (gp : GeneralPosition W) (hn : 9 ≤ n)
    (none : ¬ HasConvexNGon n W) (kw : K ⊆ W) (cup : Cup K) (outside : (W \ K).card ≤ n+2) :
    ∃ D, K ⊆ D ∧ (D \ K).card ≤ 1 ∧ WeakDelta n W D :=
  extend_of_bound minimal_bound gp hn none kw cup outside

end SharpPlanarObstruction

assert_no_sorry SharpPlanarObstruction.cup_extension
#print axioms SharpPlanarObstruction.cup_extension
