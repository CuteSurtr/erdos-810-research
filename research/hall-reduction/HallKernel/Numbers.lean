import HallKernel.SixteenSoundness
import HallKernel.EighteenSoundness
import SixteenPointNumbers

/-! # The values on sixteen to eighteen points, from two refuted formulas

`SixteenCore.Refuted` and `EighteenCore.Refuted` say that the two core formulas are
unsatisfiable. Both are certified outside Lean: cake_lpr prints `s VERIFIED UNSAT` on

* `sixteen/core.cnf`, SHA-256 `456ce5f87c70128f2513e4430b16b03529624ea2ef49cdf6a30e7ea50e421b07`,
  with `sixteen/core.lrat`, SHA-256
  `da4f2cb108bc8b65c59ef66a337321af249fe197b9d63f41a0da4fea22085cf2`, and
* `eighteen/core.cnf`, SHA-256 `ce73683f3415a7e24a9be023fd3293bf9acbebe626f09f5b1b9d166b44200124`,
  with `eighteen/core.lrat`, SHA-256
  `4eb898f909ca4468e70d9db18f649d7352bba4dc38d447289987bfc6e7ba22f5`.

The theorems of this file assume them as hypotheses and use no native evaluation. The files
`SixteenReplay`, `EighteenReplay` and `Unconditional` prove them in the kernel and remove the
hypotheses. -/

set_option autoImplicit false
namespace Erdos810.HallKernel

open TripleIncidence

/-- Compare `TripleIncidence.sevenFourNumber_sixteen`. -/
theorem sevenFourNumber_sixteen_of (refuted : SixteenCore.Refuted) : sevenFourNumber 16 = 18 := by
  have lower := triple_lower_bound_16
  have upper := sevenFourNumber_incidence_bound 16 (by decide)
  obtain ⟨H,card,uniform,free⟩ := exists_extremal_sevenFourNumber 16
  by_contra! diff
  have size : H.card = 19 := by omega
  obtain ⟨G,normal⟩ := exists_sixteen_normal free uniform size
  exact Sixteen.no_sixteen_normal refuted normal

/-- Compare `TripleIncidence.sevenFourNumber_seventeen`. -/
theorem sevenFourNumber_seventeen_of (refuted : SixteenCore.Refuted) : sevenFourNumber 17 = 21 := by
  have upper := sevenFourNumber_deletion 16
  change sevenFourNumber 17 * 14 ≤ 17 * sevenFourNumber 16 at upper
  rw [sevenFourNumber_sixteen_of refuted] at upper
  have lower := triple_lower_bound_17
  omega

/-- Compare `TripleIncidence.linear_21_of_32`. The statement is conditional: no family of 32
triples on 21 points is known here. -/
theorem linear_21_of_32_of (refuted : SixteenCore.Refuted) {H : Finset (Finset (Fin 21))}
    (free : SevenFourFree H) (uniform : ∀ t ∈ H, t.card = 3) (size : H.card = 32) :
    ∀ t ∈ H, IsLinearMember H t := by
  apply linear_of_above_packing_threshold (by decide) free uniform
  · change 3 + sevenFourNumber 16 < H.card
    rw [sevenFourNumber_sixteen_of refuted,size]
    decide
  · change sevenFourNumber 17 + 2 + 8 < H.card
    rw [sevenFourNumber_seventeen_of refuted,size]
    decide

/-- Compare `TripleIncidence.sevenFourNumber_eighteen_range`. -/
theorem sevenFourNumber_eighteen_range_of (refuted : SixteenCore.Refuted) :
    23 ≤ sevenFourNumber 18 ∧ sevenFourNumber 18 ≤ 25 :=
  Eighteen.sevenFourNumber_eighteen_range (sevenFourNumber_seventeen_of refuted)

/-- Compare `TripleIncidence.sevenFourNumber_eighteen_upper`. -/
theorem sevenFourNumber_eighteen_upper_of (refuted16 : SixteenCore.Refuted)
    (refuted18 : EighteenCore.Refuted) : sevenFourNumber 18 ≤ 24 := by
  have h17 := sevenFourNumber_seventeen_of refuted16
  have upper := (sevenFourNumber_eighteen_range_of refuted16).2
  obtain ⟨H,card,uniform,free⟩ := exists_extremal_sevenFourNumber 18
  by_contra! large
  have size : H.card=25 := by omega
  obtain ⟨G,norm⟩ := Eighteen.exists_eighteen_normal h17 free uniform size
  exact Eighteen.no_eighteen_normal h17 refuted18 norm

/-- The two values that remain possible on eighteen points. -/
theorem sevenFourNumber_eighteen_interval_of (refuted16 : SixteenCore.Refuted)
    (refuted18 : EighteenCore.Refuted) : 23 ≤ sevenFourNumber 18 ∧ sevenFourNumber 18 ≤ 24 :=
  ⟨(sevenFourNumber_eighteen_range_of refuted16).1,
    sevenFourNumber_eighteen_upper_of refuted16 refuted18⟩

end Erdos810.HallKernel

#print axioms Erdos810.HallKernel.sevenFourNumber_sixteen_of
#print axioms Erdos810.HallKernel.sevenFourNumber_seventeen_of
#print axioms Erdos810.HallKernel.linear_21_of_32_of
#print axioms Erdos810.HallKernel.sevenFourNumber_eighteen_range_of
#print axioms Erdos810.HallKernel.sevenFourNumber_eighteen_upper_of
#print axioms Erdos810.HallKernel.sevenFourNumber_eighteen_interval_of
