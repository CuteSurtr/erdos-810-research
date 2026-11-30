import Cyc43Graph.Lower
import Cyc43Native.All

/-!
# The cyclic optimum at 43 vertices, by native evaluation

No verdict of an external checker is a hypothesis here.  The leaf formulas were checked by the LRAT checker of the Lean
library through `native_decide`, so the axioms contain `Lean.ofReduceBool` and `Lean.trustCompiler`.  This is "Lean with
native evaluation" and not Lean-checked.
-/

set_option autoImplicit false

namespace Cyc43

theorem cyclic_optimum_native :
    IsGreatest {e : ℕ | ∃ (G : SimpleGraph (ZMod 43)) (c : Sym2 (ZMod 43) → ZMod 43),
      IsCyclicRainbow G c ∧ G.edgeSet.ncard = e} 430 :=
  cyclic_optimum leafVerdicts_native

end Cyc43

#print axioms Cyc43.cyclic_optimum_native
