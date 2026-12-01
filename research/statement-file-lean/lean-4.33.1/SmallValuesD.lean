import SmallValuesCore

/-! Lower bound for `n = 12`. -/

open SimpleGraph

namespace Erdos810

theorem hasRainbowC4_twelve_forty : HasRainbowC4 12 40 :=
  hasRainbowC4_of_checkCert (L := cert12) (by decide +kernel)

theorem forty_le_maxRainbowC4Edges_twelve : 40 ≤ maxRainbowC4Edges 12 :=
  le_maxRainbowC4Edges_iff.mpr hasRainbowC4_twelve_forty

end Erdos810
