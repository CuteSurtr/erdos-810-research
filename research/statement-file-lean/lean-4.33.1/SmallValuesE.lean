import SmallValuesA

/-! The value for `n = 6`. -/

open SimpleGraph

namespace Erdos810

theorem not_hasRainbowC4_six_twelve : ¬ HasRainbowC4 6 12 :=
  not_hasRainbowC4_of_checkCover (k := 3) (cycles := cycles6) (cliques := cliques6)
    (by decide) (by decide +kernel)

/-- Exact value $M(6) = 11$. -/
theorem maxRainbowC4Edges_six : maxRainbowC4Edges 6 = 11 :=
  maxRainbowC4Edges_eq_of_bounds hasRainbowC4_six_eleven not_hasRainbowC4_six_twelve

/-- In terms of $\chi_S$, $\chi_S(6, 12, C_4) > 6$. -/
theorem six_lt_maxAntiRamseyNumber_six_twelve :
    6 < maxAntiRamseyNumber 6 12 (cycleGraph 4) := by
  by_contra! h
  exact not_hasRainbowC4_six_twelve
    ((hasRainbowC4_iff_maxAntiRamseyNumber_le (by decide)).mpr h)

end Erdos810
