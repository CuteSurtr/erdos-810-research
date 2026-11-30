import TripleCertificate

/-! # Larger witnesses in the November 20 triple census

These are the three entries in `bruteforce/results/2026-11-20/triple-constructions.json`
that improve the corresponding bounds in `LargerTripleBounds`. Bit `i` represents point `i`.
-/

namespace Erdos810

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def triples24_40 : List ℕ :=
  [112, 1044, 2057, 2114, 3584, 4108, 4384, 16401, 16520, 32836, 33025, 41472, 49154, 67840,
   82432, 131105, 131588, 263170, 327696, 393224, 524360, 524832, 786688, 1049216, 1054720,
   1343488, 2097536, 2101250, 2293760, 2629632, 4202497, 4214784, 4259904, 4719616, 5373952,
   8388868, 8398848, 8519682, 8929280, 9437200]

theorem triple_lower_bound_24_40 : 40 ≤ sevenFourNumber 24 := by
  apply TripleCertificate.lower_bound 24 40 triples24_40
  · decide +kernel
  · decide +kernel
  · decide +kernel

private def triples25_42 : List ℕ :=
  [50, 140, 578, 2058, 6400, 8452, 16900, 32912, 41984, 65541, 65824, 70656, 98368, 139272,
   163841, 262147, 262336, 278784, 524832, 573440, 589832, 1049616, 1179680, 1835008, 2099201,
   2101376, 3145732, 4194464, 4196864, 4341760, 4457472, 6299648, 8388632, 8388928, 8390144,
   8523776, 11010048, 16785410, 16793616, 17825856, 21037056, 25165825]

theorem triple_lower_bound_25_42 : 42 ≤ sevenFourNumber 25 := by
  apply TripleCertificate.lower_bound 25 42 triples25_42
  · decide +kernel
  · decide +kernel
  · decide +kernel

private def triples29_54 : List ℕ :=
  [2192, 4368, 8720, 17424, 18434, 32816, 36866, 65616, 73730, 132104, 262184, 524360,
   1048712, 1179649, 2097416, 2359297, 4194824, 4718593, 8388644, 8390720, 8658944, 8945664,
   9437696, 10489856, 16777284, 16781440, 17317888, 17891328, 18875392, 20979712, 33554564,
   33562880, 33701888, 34635776, 35653632, 37748768, 67109124, 67125760, 67240000, 67403776,
   69271552, 71307264, 134218244, 134251520, 134356992, 134480000, 134807552, 138414080,
   268436484, 268501024, 268570624, 268713984, 268960000, 269486080]

theorem triple_lower_bound_29_54 : 54 ≤ sevenFourNumber 29 := by
  apply TripleCertificate.lower_bound 29 54 triples29_54
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Erdos810

#assert_no_sorry Erdos810.triple_lower_bound_24_40
#assert_no_sorry Erdos810.triple_lower_bound_25_42
#assert_no_sorry Erdos810.triple_lower_bound_29_54
