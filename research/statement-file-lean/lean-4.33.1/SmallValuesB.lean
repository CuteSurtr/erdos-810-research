import SmallValuesCore

/-! Lower bound for `n = 10`. -/

open SimpleGraph

namespace Erdos810

theorem hasRainbowC4_ten_thirty : HasRainbowC4 10 30 :=
  hasRainbowC4_of_checkCert (L := cert10) (by decide +kernel)

theorem thirty_le_maxRainbowC4Edges_ten : 30 ≤ maxRainbowC4Edges 10 :=
  le_maxRainbowC4Edges_iff.mpr hasRainbowC4_ten_thirty

end Erdos810
