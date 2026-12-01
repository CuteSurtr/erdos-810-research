import SmallValuesCore

/-! Lower bound for `n = 11`. -/

open SimpleGraph

namespace Erdos810

theorem hasRainbowC4_eleven_thirtyFour : HasRainbowC4 11 34 :=
  hasRainbowC4_of_checkCert (L := cert11) (by decide +kernel)

theorem thirtyFour_le_maxRainbowC4Edges_eleven : 34 ≤ maxRainbowC4Edges 11 :=
  le_maxRainbowC4Edges_iff.mpr hasRainbowC4_eleven_thirtyFour

end Erdos810
