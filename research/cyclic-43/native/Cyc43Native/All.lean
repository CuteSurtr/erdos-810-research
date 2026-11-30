import Cyc43Native.Check
import Cyc43Native.Batch0000
import Cyc43Native.Batch0025
import Cyc43Native.Batch0050
import Cyc43Native.Batch0075
import Cyc43Native.Batch0100
import Cyc43Native.Batch0125
import Cyc43Native.Batch0150
import Cyc43Native.Batch0175
import Cyc43Native.Batch0200
import Cyc43Native.Batch0225
import Cyc43Native.Batch0250
import Cyc43Native.Batch0275
import Cyc43Native.Batch0300
import Cyc43Native.Batch0325
import Cyc43Native.Batch0350
import Cyc43Native.Batch0375
import Cyc43Native.Batch0400
import Cyc43Native.Batch0425
import Cyc43Native.Batch0450
import Cyc43Native.Batch0475
import Cyc43Native.Batch0500
import Cyc43Native.Batch0525
import Cyc43Native.Batch0550
import Cyc43Native.Batch0575
import Cyc43Native.Batch0600
import Cyc43Native.Batch0625
import Cyc43Native.Batch0650
import Cyc43Native.Batch0675
import Cyc43Native.Batch0700
import Cyc43Native.Batch0725
import Cyc43Native.Batch0750
import Cyc43Native.Batch0775
import Cyc43Native.Batch0800
import Cyc43Native.Batch0825
import Cyc43Native.Batch0850
import Cyc43Native.Batch0875
import Cyc43Native.Batch0900
import Cyc43Native.Batch0925
import Cyc43Native.Batch0950
import Cyc43Native.Batch0975
import Cyc43Native.Batch1000
import Cyc43Native.Batch1025
import Cyc43Native.Batch1050
import Cyc43Native.Batch1075
import Cyc43Native.Batch1100
import Cyc43Native.Batch1125
import Cyc43Native.Batch1150
import Cyc43Native.Batch1175
import Cyc43Native.Batch1200
import Cyc43Native.Batch1225
import Cyc43Native.Batch1250
import Cyc43Native.Batch1275
import Cyc43Native.Batch1300
import Cyc43Native.Batch1325
import Cyc43Native.Batch1350
import Cyc43Native.Batch1375
import Cyc43Native.Batch1400
import Cyc43Native.Batch1425
import Cyc43Native.Batch1450
import Cyc43Native.Batch1475
import Cyc43Native.Batch1500
import Cyc43Native.Batch1525
import Cyc43Native.Batch1550
import Cyc43Native.Batch1575
import Cyc43Native.Batch1600
import Cyc43Native.Batch1625
import Cyc43Native.Batch1650
import Cyc43Native.Batch1675
import Cyc43Native.Batch1700
import Cyc43Native.Batch1725
import Cyc43Native.Batch1750
import Cyc43Native.Batch1775
import Cyc43Native.Batch1800
import Cyc43Native.Batch1825
import Cyc43Native.Batch1850
import Cyc43Native.Batch1875
import Cyc43Native.Batch1900
import Cyc43Native.Batch1925
import Cyc43Native.Batch1950
import Cyc43Native.Batch1975
import Cyc43Native.Batch2000
import Cyc43Native.Batch2025
import Cyc43Native.Batch2050
import Cyc43Native.Batch2075
import Cyc43Native.Batch2100
import Cyc43Native.Batch2125
import Cyc43Native.Batch2150
import Cyc43Native.Batch2175
import Cyc43Native.Batch2200
import Cyc43Native.Batch2225
import Cyc43Native.Batch2250
import Cyc43Native.Batch2275
import Cyc43Native.Batch2300
import Cyc43Native.Batch2325
import Cyc43Native.Batch2350
import Cyc43Native.Batch2375
import Cyc43Native.Batch2400
import Cyc43Native.Batch2425
import Cyc43Native.Batch2450
import Cyc43Native.Batch2475
import Cyc43Native.Batch2500
import Cyc43Native.Batch2525
import Cyc43Native.Batch2550
import Cyc43Native.Batch2575
import Cyc43Native.Batch2600
import Cyc43Native.Batch2625
import Cyc43Native.Batch2650
import Cyc43Native.Batch2675
import Cyc43Native.Batch2700
import Cyc43Native.Batch2725
import Cyc43Native.Batch2750
import Cyc43Native.Batch2775
import Cyc43Native.Batch2800
import Cyc43Native.Batch2825
import Cyc43Native.Batch2850
import Cyc43Native.Batch2875
import Cyc43Native.Batch2900
import Cyc43Native.Batch2925
import Cyc43Native.Batch2950
import Cyc43Native.Batch2975
import Cyc43Native.Batch3000
import Cyc43Native.Batch3025
import Cyc43Native.Batch3050
import Cyc43Native.Batch3075
import Cyc43Native.Batch3100
import Cyc43Native.Batch3125
import Cyc43Native.Batch3150
import Cyc43Native.Batch3175
import Cyc43Native.Batch3200
import Cyc43Native.Batch3225
import Cyc43Native.Batch3250
import Cyc43Native.Batch3275
import Cyc43Native.Batch3300
import Cyc43Native.Batch3325
import Cyc43Native.Batch3350
import Cyc43Native.Batch3375
import Cyc43Native.Batch3400
import Cyc43Native.Batch3425
import Cyc43Native.Batch3450
import Cyc43Native.Batch3475
import Cyc43Native.Batch3500
import Cyc43Native.Batch3525
import Cyc43Native.Batch3550
import Cyc43Native.Batch3575
import Cyc43Native.Batch3600
import Cyc43Native.Batch3625
import Cyc43Native.Batch3650
import Cyc43Native.Batch3675
import Cyc43Native.Batch3700

set_option autoImplicit false

namespace Cyc43

theorem all_leaves_native (i : Nat) (hi : i < 3705) : Std.Sat.CNF.Unsat (gen ++ units (cubeAt i)) := by
  rcases Nat.lt_or_ge i 25 with h | h
  · exact Batch0000.unsat i (by omega) h
  rcases Nat.lt_or_ge i 50 with h | h
  · exact Batch0025.unsat i (by omega) h
  rcases Nat.lt_or_ge i 75 with h | h
  · exact Batch0050.unsat i (by omega) h
  rcases Nat.lt_or_ge i 100 with h | h
  · exact Batch0075.unsat i (by omega) h
  rcases Nat.lt_or_ge i 125 with h | h
  · exact Batch0100.unsat i (by omega) h
  rcases Nat.lt_or_ge i 150 with h | h
  · exact Batch0125.unsat i (by omega) h
  rcases Nat.lt_or_ge i 175 with h | h
  · exact Batch0150.unsat i (by omega) h
  rcases Nat.lt_or_ge i 200 with h | h
  · exact Batch0175.unsat i (by omega) h
  rcases Nat.lt_or_ge i 225 with h | h
  · exact Batch0200.unsat i (by omega) h
  rcases Nat.lt_or_ge i 250 with h | h
  · exact Batch0225.unsat i (by omega) h
  rcases Nat.lt_or_ge i 275 with h | h
  · exact Batch0250.unsat i (by omega) h
  rcases Nat.lt_or_ge i 300 with h | h
  · exact Batch0275.unsat i (by omega) h
  rcases Nat.lt_or_ge i 325 with h | h
  · exact Batch0300.unsat i (by omega) h
  rcases Nat.lt_or_ge i 350 with h | h
  · exact Batch0325.unsat i (by omega) h
  rcases Nat.lt_or_ge i 375 with h | h
  · exact Batch0350.unsat i (by omega) h
  rcases Nat.lt_or_ge i 400 with h | h
  · exact Batch0375.unsat i (by omega) h
  rcases Nat.lt_or_ge i 425 with h | h
  · exact Batch0400.unsat i (by omega) h
  rcases Nat.lt_or_ge i 450 with h | h
  · exact Batch0425.unsat i (by omega) h
  rcases Nat.lt_or_ge i 475 with h | h
  · exact Batch0450.unsat i (by omega) h
  rcases Nat.lt_or_ge i 500 with h | h
  · exact Batch0475.unsat i (by omega) h
  rcases Nat.lt_or_ge i 525 with h | h
  · exact Batch0500.unsat i (by omega) h
  rcases Nat.lt_or_ge i 550 with h | h
  · exact Batch0525.unsat i (by omega) h
  rcases Nat.lt_or_ge i 575 with h | h
  · exact Batch0550.unsat i (by omega) h
  rcases Nat.lt_or_ge i 600 with h | h
  · exact Batch0575.unsat i (by omega) h
  rcases Nat.lt_or_ge i 625 with h | h
  · exact Batch0600.unsat i (by omega) h
  rcases Nat.lt_or_ge i 650 with h | h
  · exact Batch0625.unsat i (by omega) h
  rcases Nat.lt_or_ge i 675 with h | h
  · exact Batch0650.unsat i (by omega) h
  rcases Nat.lt_or_ge i 700 with h | h
  · exact Batch0675.unsat i (by omega) h
  rcases Nat.lt_or_ge i 725 with h | h
  · exact Batch0700.unsat i (by omega) h
  rcases Nat.lt_or_ge i 750 with h | h
  · exact Batch0725.unsat i (by omega) h
  rcases Nat.lt_or_ge i 775 with h | h
  · exact Batch0750.unsat i (by omega) h
  rcases Nat.lt_or_ge i 800 with h | h
  · exact Batch0775.unsat i (by omega) h
  rcases Nat.lt_or_ge i 825 with h | h
  · exact Batch0800.unsat i (by omega) h
  rcases Nat.lt_or_ge i 850 with h | h
  · exact Batch0825.unsat i (by omega) h
  rcases Nat.lt_or_ge i 875 with h | h
  · exact Batch0850.unsat i (by omega) h
  rcases Nat.lt_or_ge i 900 with h | h
  · exact Batch0875.unsat i (by omega) h
  rcases Nat.lt_or_ge i 925 with h | h
  · exact Batch0900.unsat i (by omega) h
  rcases Nat.lt_or_ge i 950 with h | h
  · exact Batch0925.unsat i (by omega) h
  rcases Nat.lt_or_ge i 975 with h | h
  · exact Batch0950.unsat i (by omega) h
  rcases Nat.lt_or_ge i 1000 with h | h
  · exact Batch0975.unsat i (by omega) h
  rcases Nat.lt_or_ge i 1025 with h | h
  · exact Batch1000.unsat i (by omega) h
  rcases Nat.lt_or_ge i 1050 with h | h
  · exact Batch1025.unsat i (by omega) h
  rcases Nat.lt_or_ge i 1075 with h | h
  · exact Batch1050.unsat i (by omega) h
  rcases Nat.lt_or_ge i 1100 with h | h
  · exact Batch1075.unsat i (by omega) h
  rcases Nat.lt_or_ge i 1125 with h | h
  · exact Batch1100.unsat i (by omega) h
  rcases Nat.lt_or_ge i 1150 with h | h
  · exact Batch1125.unsat i (by omega) h
  rcases Nat.lt_or_ge i 1175 with h | h
  · exact Batch1150.unsat i (by omega) h
  rcases Nat.lt_or_ge i 1200 with h | h
  · exact Batch1175.unsat i (by omega) h
  rcases Nat.lt_or_ge i 1225 with h | h
  · exact Batch1200.unsat i (by omega) h
  rcases Nat.lt_or_ge i 1250 with h | h
  · exact Batch1225.unsat i (by omega) h
  rcases Nat.lt_or_ge i 1275 with h | h
  · exact Batch1250.unsat i (by omega) h
  rcases Nat.lt_or_ge i 1300 with h | h
  · exact Batch1275.unsat i (by omega) h
  rcases Nat.lt_or_ge i 1325 with h | h
  · exact Batch1300.unsat i (by omega) h
  rcases Nat.lt_or_ge i 1350 with h | h
  · exact Batch1325.unsat i (by omega) h
  rcases Nat.lt_or_ge i 1375 with h | h
  · exact Batch1350.unsat i (by omega) h
  rcases Nat.lt_or_ge i 1400 with h | h
  · exact Batch1375.unsat i (by omega) h
  rcases Nat.lt_or_ge i 1425 with h | h
  · exact Batch1400.unsat i (by omega) h
  rcases Nat.lt_or_ge i 1450 with h | h
  · exact Batch1425.unsat i (by omega) h
  rcases Nat.lt_or_ge i 1475 with h | h
  · exact Batch1450.unsat i (by omega) h
  rcases Nat.lt_or_ge i 1500 with h | h
  · exact Batch1475.unsat i (by omega) h
  rcases Nat.lt_or_ge i 1525 with h | h
  · exact Batch1500.unsat i (by omega) h
  rcases Nat.lt_or_ge i 1550 with h | h
  · exact Batch1525.unsat i (by omega) h
  rcases Nat.lt_or_ge i 1575 with h | h
  · exact Batch1550.unsat i (by omega) h
  rcases Nat.lt_or_ge i 1600 with h | h
  · exact Batch1575.unsat i (by omega) h
  rcases Nat.lt_or_ge i 1625 with h | h
  · exact Batch1600.unsat i (by omega) h
  rcases Nat.lt_or_ge i 1650 with h | h
  · exact Batch1625.unsat i (by omega) h
  rcases Nat.lt_or_ge i 1675 with h | h
  · exact Batch1650.unsat i (by omega) h
  rcases Nat.lt_or_ge i 1700 with h | h
  · exact Batch1675.unsat i (by omega) h
  rcases Nat.lt_or_ge i 1725 with h | h
  · exact Batch1700.unsat i (by omega) h
  rcases Nat.lt_or_ge i 1750 with h | h
  · exact Batch1725.unsat i (by omega) h
  rcases Nat.lt_or_ge i 1775 with h | h
  · exact Batch1750.unsat i (by omega) h
  rcases Nat.lt_or_ge i 1800 with h | h
  · exact Batch1775.unsat i (by omega) h
  rcases Nat.lt_or_ge i 1825 with h | h
  · exact Batch1800.unsat i (by omega) h
  rcases Nat.lt_or_ge i 1850 with h | h
  · exact Batch1825.unsat i (by omega) h
  rcases Nat.lt_or_ge i 1875 with h | h
  · exact Batch1850.unsat i (by omega) h
  rcases Nat.lt_or_ge i 1900 with h | h
  · exact Batch1875.unsat i (by omega) h
  rcases Nat.lt_or_ge i 1925 with h | h
  · exact Batch1900.unsat i (by omega) h
  rcases Nat.lt_or_ge i 1950 with h | h
  · exact Batch1925.unsat i (by omega) h
  rcases Nat.lt_or_ge i 1975 with h | h
  · exact Batch1950.unsat i (by omega) h
  rcases Nat.lt_or_ge i 2000 with h | h
  · exact Batch1975.unsat i (by omega) h
  rcases Nat.lt_or_ge i 2025 with h | h
  · exact Batch2000.unsat i (by omega) h
  rcases Nat.lt_or_ge i 2050 with h | h
  · exact Batch2025.unsat i (by omega) h
  rcases Nat.lt_or_ge i 2075 with h | h
  · exact Batch2050.unsat i (by omega) h
  rcases Nat.lt_or_ge i 2100 with h | h
  · exact Batch2075.unsat i (by omega) h
  rcases Nat.lt_or_ge i 2125 with h | h
  · exact Batch2100.unsat i (by omega) h
  rcases Nat.lt_or_ge i 2150 with h | h
  · exact Batch2125.unsat i (by omega) h
  rcases Nat.lt_or_ge i 2175 with h | h
  · exact Batch2150.unsat i (by omega) h
  rcases Nat.lt_or_ge i 2200 with h | h
  · exact Batch2175.unsat i (by omega) h
  rcases Nat.lt_or_ge i 2225 with h | h
  · exact Batch2200.unsat i (by omega) h
  rcases Nat.lt_or_ge i 2250 with h | h
  · exact Batch2225.unsat i (by omega) h
  rcases Nat.lt_or_ge i 2275 with h | h
  · exact Batch2250.unsat i (by omega) h
  rcases Nat.lt_or_ge i 2300 with h | h
  · exact Batch2275.unsat i (by omega) h
  rcases Nat.lt_or_ge i 2325 with h | h
  · exact Batch2300.unsat i (by omega) h
  rcases Nat.lt_or_ge i 2350 with h | h
  · exact Batch2325.unsat i (by omega) h
  rcases Nat.lt_or_ge i 2375 with h | h
  · exact Batch2350.unsat i (by omega) h
  rcases Nat.lt_or_ge i 2400 with h | h
  · exact Batch2375.unsat i (by omega) h
  rcases Nat.lt_or_ge i 2425 with h | h
  · exact Batch2400.unsat i (by omega) h
  rcases Nat.lt_or_ge i 2450 with h | h
  · exact Batch2425.unsat i (by omega) h
  rcases Nat.lt_or_ge i 2475 with h | h
  · exact Batch2450.unsat i (by omega) h
  rcases Nat.lt_or_ge i 2500 with h | h
  · exact Batch2475.unsat i (by omega) h
  rcases Nat.lt_or_ge i 2525 with h | h
  · exact Batch2500.unsat i (by omega) h
  rcases Nat.lt_or_ge i 2550 with h | h
  · exact Batch2525.unsat i (by omega) h
  rcases Nat.lt_or_ge i 2575 with h | h
  · exact Batch2550.unsat i (by omega) h
  rcases Nat.lt_or_ge i 2600 with h | h
  · exact Batch2575.unsat i (by omega) h
  rcases Nat.lt_or_ge i 2625 with h | h
  · exact Batch2600.unsat i (by omega) h
  rcases Nat.lt_or_ge i 2650 with h | h
  · exact Batch2625.unsat i (by omega) h
  rcases Nat.lt_or_ge i 2675 with h | h
  · exact Batch2650.unsat i (by omega) h
  rcases Nat.lt_or_ge i 2700 with h | h
  · exact Batch2675.unsat i (by omega) h
  rcases Nat.lt_or_ge i 2725 with h | h
  · exact Batch2700.unsat i (by omega) h
  rcases Nat.lt_or_ge i 2750 with h | h
  · exact Batch2725.unsat i (by omega) h
  rcases Nat.lt_or_ge i 2775 with h | h
  · exact Batch2750.unsat i (by omega) h
  rcases Nat.lt_or_ge i 2800 with h | h
  · exact Batch2775.unsat i (by omega) h
  rcases Nat.lt_or_ge i 2825 with h | h
  · exact Batch2800.unsat i (by omega) h
  rcases Nat.lt_or_ge i 2850 with h | h
  · exact Batch2825.unsat i (by omega) h
  rcases Nat.lt_or_ge i 2875 with h | h
  · exact Batch2850.unsat i (by omega) h
  rcases Nat.lt_or_ge i 2900 with h | h
  · exact Batch2875.unsat i (by omega) h
  rcases Nat.lt_or_ge i 2925 with h | h
  · exact Batch2900.unsat i (by omega) h
  rcases Nat.lt_or_ge i 2950 with h | h
  · exact Batch2925.unsat i (by omega) h
  rcases Nat.lt_or_ge i 2975 with h | h
  · exact Batch2950.unsat i (by omega) h
  rcases Nat.lt_or_ge i 3000 with h | h
  · exact Batch2975.unsat i (by omega) h
  rcases Nat.lt_or_ge i 3025 with h | h
  · exact Batch3000.unsat i (by omega) h
  rcases Nat.lt_or_ge i 3050 with h | h
  · exact Batch3025.unsat i (by omega) h
  rcases Nat.lt_or_ge i 3075 with h | h
  · exact Batch3050.unsat i (by omega) h
  rcases Nat.lt_or_ge i 3100 with h | h
  · exact Batch3075.unsat i (by omega) h
  rcases Nat.lt_or_ge i 3125 with h | h
  · exact Batch3100.unsat i (by omega) h
  rcases Nat.lt_or_ge i 3150 with h | h
  · exact Batch3125.unsat i (by omega) h
  rcases Nat.lt_or_ge i 3175 with h | h
  · exact Batch3150.unsat i (by omega) h
  rcases Nat.lt_or_ge i 3200 with h | h
  · exact Batch3175.unsat i (by omega) h
  rcases Nat.lt_or_ge i 3225 with h | h
  · exact Batch3200.unsat i (by omega) h
  rcases Nat.lt_or_ge i 3250 with h | h
  · exact Batch3225.unsat i (by omega) h
  rcases Nat.lt_or_ge i 3275 with h | h
  · exact Batch3250.unsat i (by omega) h
  rcases Nat.lt_or_ge i 3300 with h | h
  · exact Batch3275.unsat i (by omega) h
  rcases Nat.lt_or_ge i 3325 with h | h
  · exact Batch3300.unsat i (by omega) h
  rcases Nat.lt_or_ge i 3350 with h | h
  · exact Batch3325.unsat i (by omega) h
  rcases Nat.lt_or_ge i 3375 with h | h
  · exact Batch3350.unsat i (by omega) h
  rcases Nat.lt_or_ge i 3400 with h | h
  · exact Batch3375.unsat i (by omega) h
  rcases Nat.lt_or_ge i 3425 with h | h
  · exact Batch3400.unsat i (by omega) h
  rcases Nat.lt_or_ge i 3450 with h | h
  · exact Batch3425.unsat i (by omega) h
  rcases Nat.lt_or_ge i 3475 with h | h
  · exact Batch3450.unsat i (by omega) h
  rcases Nat.lt_or_ge i 3500 with h | h
  · exact Batch3475.unsat i (by omega) h
  rcases Nat.lt_or_ge i 3525 with h | h
  · exact Batch3500.unsat i (by omega) h
  rcases Nat.lt_or_ge i 3550 with h | h
  · exact Batch3525.unsat i (by omega) h
  rcases Nat.lt_or_ge i 3575 with h | h
  · exact Batch3550.unsat i (by omega) h
  rcases Nat.lt_or_ge i 3600 with h | h
  · exact Batch3575.unsat i (by omega) h
  rcases Nat.lt_or_ge i 3625 with h | h
  · exact Batch3600.unsat i (by omega) h
  rcases Nat.lt_or_ge i 3650 with h | h
  · exact Batch3625.unsat i (by omega) h
  rcases Nat.lt_or_ge i 3675 with h | h
  · exact Batch3650.unsat i (by omega) h
  rcases Nat.lt_or_ge i 3700 with h | h
  · exact Batch3675.unsat i (by omega) h
  exact Batch3700.unsat i (by omega) hi

/-- All leaf verdicts, by native evaluation. -/
theorem leafVerdicts_native : ∀ cube ∈ cubes, Std.Sat.CNF.Unsat (readDimacs (genLeafText cube)) :=
  verdicts_of_all all_leaves_native

/-- The base formula is unsatisfiable, by native evaluation. -/
theorem gen_unsat_native : Std.Sat.CNF.Unsat (readDimacs genText) := gen_unsat leafVerdicts_native

end Cyc43

#print axioms Cyc43.leafVerdicts_native
#print axioms Cyc43.gen_unsat_native
