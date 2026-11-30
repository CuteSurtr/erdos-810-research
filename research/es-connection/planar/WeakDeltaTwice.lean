import PlanarSmallCups
import SharpCupExtension

namespace PlanarSmallCups

open ErdosSzekeres ErdosSzekeres.LowerBound PlanarCupExtension

/-- On at most twice n points, an ordered real configuration with neither a
five-cap nor a convex n-gon has a four-cap-free set meeting every convex (n−1)-gon. -/
theorem weak_delta_through_twice {W : Finset Point} {n : Nat} (hn : 9 ≤ n)
    (gp : GeneralPosition W) (dx : DistinctX W) (caps : ChainBound (-1) 4 W)
    (none : ¬ HasConvexNGon n W) (size : W.card ≤ 2*n) : ∃ D, WeakDelta n W D := by
  classical
  by_cases small : ChainBound 1 (n-3) W
  · exact ⟨safeEnds W,small_cup_delta (by omega) gp dx caps small⟩
  · unfold ChainBound at small
    push_neg at small
    obtain ⟨K,sub,chain,long⟩ := small
    have cup : Cup K := fun a ha b hb c hc ab bc => by simpa using chain a ha b hb c hc ab bc
    have complement := Finset.card_sdiff_of_subset sub
    obtain ⟨D,_,_,result⟩ := SharpPlanarObstruction.cup_extension gp hn none sub cup (by omega)
    exact ⟨D,result⟩

end PlanarSmallCups

assert_no_sorry PlanarSmallCups.weak_delta_through_twice
#print axioms PlanarSmallCups.weak_delta_through_twice
