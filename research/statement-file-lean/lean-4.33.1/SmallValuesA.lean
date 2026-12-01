import SmallValuesCore

/-! Values for `n = 4, 5` and lower bounds for `n = 6, …, 9`. -/

open SimpleGraph

namespace Erdos810

theorem hasRainbowC4_four_five : HasRainbowC4 4 5 :=
  hasRainbowC4_of_checkCert (L := cert4) (by decide +kernel)

theorem hasRainbowC4_five_seven : HasRainbowC4 5 7 :=
  hasRainbowC4_of_checkCert (L := cert5) (by decide +kernel)

theorem hasRainbowC4_six_eleven : HasRainbowC4 6 11 :=
  hasRainbowC4_of_checkCert (L := cert6) (by decide +kernel)

theorem hasRainbowC4_seven_fourteen : HasRainbowC4 7 14 :=
  hasRainbowC4_of_checkCert (L := cert7) (by decide +kernel)

theorem hasRainbowC4_eight_seventeen : HasRainbowC4 8 17 :=
  hasRainbowC4_of_checkCert (L := cert8) (by decide +kernel)

theorem hasRainbowC4_nine_twentyThree : HasRainbowC4 9 23 :=
  hasRainbowC4_of_checkCert (L := cert9) (by decide +kernel)

theorem fourteen_le_maxRainbowC4Edges_seven : 14 ≤ maxRainbowC4Edges 7 :=
  le_maxRainbowC4Edges_iff.mpr hasRainbowC4_seven_fourteen

theorem seventeen_le_maxRainbowC4Edges_eight : 17 ≤ maxRainbowC4Edges 8 :=
  le_maxRainbowC4Edges_iff.mpr hasRainbowC4_eight_seventeen

theorem twentyThree_le_maxRainbowC4Edges_nine : 23 ≤ maxRainbowC4Edges 9 :=
  le_maxRainbowC4Edges_iff.mpr hasRainbowC4_nine_twentyThree

theorem not_hasRainbowC4_four_six : ¬ HasRainbowC4 4 6 :=
  not_hasRainbowC4_of_checkCover (k := 0) (cycles := cycles4) (cliques := cliques4)
    (by decide) (by decide +kernel)

theorem not_hasRainbowC4_five_eight : ¬ HasRainbowC4 5 8 :=
  not_hasRainbowC4_of_checkCover (k := 2) (cycles := cycles5) (cliques := cliques5)
    (by decide) (by decide +kernel)

/-- Exact value $M(4) = 5$. -/
theorem maxRainbowC4Edges_four : maxRainbowC4Edges 4 = 5 :=
  maxRainbowC4Edges_eq_of_bounds hasRainbowC4_four_five not_hasRainbowC4_four_six

/-- Exact value $M(5) = 7$. -/
theorem maxRainbowC4Edges_five : maxRainbowC4Edges 5 = 7 :=
  maxRainbowC4Edges_eq_of_bounds hasRainbowC4_five_seven not_hasRainbowC4_five_eight

/-- In terms of $\chi_S$, $\chi_S(4, 6, C_4) > 4$. -/
theorem four_lt_maxAntiRamseyNumber_four_six :
    4 < maxAntiRamseyNumber 4 6 (cycleGraph 4) := by
  by_contra! h
  exact not_hasRainbowC4_four_six
    ((hasRainbowC4_iff_maxAntiRamseyNumber_le (by decide)).mpr h)

/-- In terms of $\chi_S$, $\chi_S(5, 8, C_4) > 5$. -/
theorem five_lt_maxAntiRamseyNumber_five_eight :
    5 < maxAntiRamseyNumber 5 8 (cycleGraph 4) := by
  by_contra! h
  exact not_hasRainbowC4_five_eight
    ((hasRainbowC4_iff_maxAntiRamseyNumber_le (by decide)).mpr h)

end Erdos810
