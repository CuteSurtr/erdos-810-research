import Lean
import TripleCertificate

/-! # The thirteen larger lower bounds, checked by the kernel in small pieces

The statements of `LargerTripleBounds` and `CensusImprovements`, with the same witnesses. There
each witness is one kernel computation; a compile of `LargerTripleBounds` was stopped above
22 GB without finishing. Here the test of all four-triple unions is split by its first triple,
and the kernel frees its memory after each piece. No native evaluation is used. -/

set_option autoImplicit false
set_option maxRecDepth 20000
namespace Erdos810.LowMemory

open TripleCertificate

theorem check_nil (n k mask : ℕ) : check n (k+1) mask [] = true := rfl

/-- The test of a list follows from the test of the unions with its first member and the test
of the rest. -/
theorem check_cons {n k mask x : ℕ} {xs : List ℕ} (take : check n k (mask ||| x) xs = true)
    (skip : check n (k+1) mask xs = true) : check n (k+1) mask (x::xs) = true := by
  simp only [check, take, skip, Bool.and_self, Bool.or_true]

open Lean Elab Command in
/-- `triple_check name : n rows` proves `name : check n 4 0 rows = true`, with one kernel
computation for each member of the list `rows`. -/
elab "triple_check " id:ident " : " n:num rows:ident : command => do
  let name := (← getCurrNamespace) ++ id.getId
  let rowsName ← liftCoreM <| realizeGlobalConstNoOverload rows
  let some info := (← getEnv).find? rowsName | throwError "unknown list"
  let nat := mkConst ``Nat
  let cons (x xs : Expr) : Expr := mkApp3 (mkConst ``List.cons [0]) nat x xs
  let nil : Expr := mkApp (mkConst ``List.nil [0]) nat
  let values ← liftTermElabM <| unsafe Term.evalTerm (List Nat) (mkApp (mkConst ``List [0]) nat) rows
  let lit := mkRawNatLit
  let yes := mkConst ``Bool.true
  let refl := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) yes
  let checkE (k mask xs : Expr) : Expr := mkApp4 (mkConst ``check) (lit n.getNat) k mask xs
  let eq (e : Expr) : Expr := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) e yes
  let mut tail := nil
  let mut proof := mkApp3 (mkConst ``check_nil) (lit n.getNat) (lit 3) (lit 0)
  let mut part : Nat := 0
  for x in values.reverse do
    let thm := name ++ Name.mkSimple s!"part_{part}"
    liftCoreM <| addDecl (.thmDecl {
      name := thm, levelParams := [], type := eq (checkE (lit 3) (lit x) tail), value := refl })
    proof := mkAppN (mkConst ``check_cons) #[lit n.getNat, lit 3, lit 0, lit x, tail, mkConst thm, proof]
    tail := cons (lit x) tail
    part := part + 1
  liftCoreM <| addDecl (.thmDecl {
    name, levelParams := [], type := eq (checkE (lit 4) (lit 0) (mkConst rowsName)), value := proof })
  logInfo m!"{name}: {part} pieces ({info.name})"

/-- The witness of `LargerTripleBounds.triple_lower_bound_21`. -/
def rows21 : List ℕ :=
  [194, 8226, 11264, 16642, 20992, 32771, 33408, 34048, 34824, 36880, 65616, 65668, 66080,
   83968, 131112, 131332, 132160, 143360, 196609, 262192, 263296, 266244, 278536, 524360,
   524560, 526340, 532992, 786433, 1048712, 1056769]

triple_check check21 : 21 rows21

/-- Same statement as `Erdos810.triple_lower_bound_21`. -/
theorem triple_lower_bound_21 : 30 ≤ sevenFourNumber 21 :=
  lower_bound 21 30 rows21 (by decide +kernel) (by decide +kernel) check21

/-- The witness of `LargerTripleBounds.triple_lower_bound_22`. -/
def rows22 : List ℕ :=
  [259, 328, 1312, 2116, 4672, 5248, 6176, 8257, 9232, 16514, 17152, 32774, 65554, 65576, 67585,
   131096, 155648, 164096, 263169, 278532, 328192, 397312, 524300, 528386, 532512, 1049604,
   1114240, 1181696, 1573376, 2097288, 2097680, 2115584, 2130944, 2621441]

triple_check check22 : 22 rows22

/-- Same statement as `Erdos810.triple_lower_bound_22`. -/
theorem triple_lower_bound_22 : 34 ≤ sevenFourNumber 22 :=
  lower_bound 22 34 rows22 (by decide +kernel) (by decide +kernel) check22

/-- The witness of `LargerTripleBounds.triple_lower_bound_23`. -/
def rows23 : List ℕ :=
  [266, 580, 1296, 2177, 4480, 4624, 8452, 8705, 16480, 33282, 66624, 86016, 98432, 133152,
   135172, 147458, 164864, 262274, 265216, 278544, 524312, 598016, 655361, 786436, 1048864,
   1064961, 1081348, 1114120, 2097224, 2099204, 2121728, 2129936, 4194848, 4203520, 4325384,
   5505024, 6291584]

triple_check check23 : 23 rows23

/-- Same statement as `Erdos810.triple_lower_bound_23`. -/
theorem triple_lower_bound_23 : 37 ≤ sevenFourNumber 23 :=
  lower_bound 23 37 rows23 (by decide +kernel) (by decide +kernel) check23

/-- The witness of `LargerTripleBounds.triple_lower_bound_24`. -/
def rows24 : List ℕ :=
  [112, 1058, 1156, 2057, 2114, 2688, 4108, 4384, 16401, 17416, 32836, 33025, 41472, 49154,
   67840, 82432, 131105, 131588, 262274, 393224, 524360, 524832, 786688, 1060864, 1115136,
   1343488, 2097172, 2101250, 2105345, 2424832, 4194433, 4259904, 4726784, 5373952, 8388868,
   8398848, 8519682, 8929280, 9437200]

triple_check check24 : 24 rows24

/-- Same statement as `Erdos810.triple_lower_bound_24`. -/
theorem triple_lower_bound_24 : 39 ≤ sevenFourNumber 24 :=
  lower_bound 24 39 rows24 (by decide +kernel) (by decide +kernel) check24

/-- The witness of `LargerTripleBounds.triple_lower_bound_25`. -/
def rows25 : List ℕ :=
  [328, 1057, 2208, 4144, 9472, 33408, 49153, 65541, 98320, 137216, 163848, 197632, 262209,
   264448, 303104, 524328, 590080, 786944, 1048768, 1064992, 1114114, 1314816, 2097284, 2098688,
   2244608, 2621456, 3153920, 4194316, 4196354, 4198912, 4202512, 4210944, 8388738, 8393728,
   8650756, 8929280, 16777219, 16777296, 16777736, 18876416, 25174016]

triple_check check25 : 25 rows25

/-- Same statement as `Erdos810.triple_lower_bound_25`. -/
theorem triple_lower_bound_25 : 41 ≤ sevenFourNumber 25 :=
  lower_bound 25 41 rows25 (by decide +kernel) (by decide +kernel) check25

/-- The witness of `LargerTripleBounds.triple_lower_bound_26`. -/
def rows26 : List ℕ :=
  [67, 2178, 4192, 9218, 12296, 24592, 32816, 33026, 65542, 66080, 131144, 131712, 164864,
   262432, 263680, 524804, 541696, 1050656, 1056772, 1064961, 1081352, 2097161, 2097412,
   2101376, 2623488, 4199424, 4276224, 4325380, 4458496, 6291472, 8454272, 8658944, 8945664,
   12582976, 16778241, 16781568, 16842760, 16910336, 25165840, 33554960, 33571072, 33816584,
   34078784, 34603136]

triple_check check26 : 26 rows26

/-- Same statement as `Erdos810.triple_lower_bound_26`. -/
theorem triple_lower_bound_26 : 44 ≤ sevenFourNumber 26 :=
  lower_bound 26 44 rows26 (by decide +kernel) (by decide +kernel) check26

/-- The witness of `LargerTripleBounds.triple_lower_bound_27`. -/
def rows27 : List ℕ :=
  [104, 529, 1048, 2068, 4864, 16449, 36880, 73744, 98368, 131108, 131264, 136192, 262153,
   525344, 1048594, 1049120, 1057024, 1441792, 1605632, 2097218, 2105348, 2621568, 4196384,
   4202504, 4211200, 4460544, 8390912, 8392832, 8413184, 8454176, 8650754, 8912897, 16777360,
   16777536, 16793604, 17104896, 21495808, 33554696, 33571840, 33587204, 33620480, 35913728,
   67109890, 67110913, 67248128, 71335936, 100663424]

triple_check check27 : 27 rows27

/-- Same statement as `Erdos810.triple_lower_bound_27`. -/
theorem triple_lower_bound_27 : 47 ≤ sevenFourNumber 27 :=
  lower_bound 27 47 rows27 (by decide +kernel) (by decide +kernel) check27

/-- The witness of `LargerTripleBounds.triple_lower_bound_28`. -/
def rows28 : List ℕ :=
  [73, 138, 772, 1344, 10244, 12289, 16516, 20488, 37376, 65560, 133128, 139296, 262688, 327682,
   525314, 557060, 786433, 1048593, 1097728, 2097172, 2097248, 2102272, 2228226, 2375680,
   4194464, 4202752, 4227136, 4263936, 5242882, 8912960, 11534336, 16777264, 16777480, 17309696,
   25166336, 33560576, 33587216, 33816832, 41943168, 67108993, 67109904, 67272704, 67373056,
   75563008, 83902464, 134218241, 134283268, 135268352, 150994946, 167772224]

triple_check check28 : 28 rows28

/-- Same statement as `Erdos810.triple_lower_bound_28`. -/
theorem triple_lower_bound_28 : 50 ≤ sevenFourNumber 28 :=
  lower_bound 28 50 rows28 (by decide +kernel) (by decide +kernel) check28

/-- The witness of `LargerTripleBounds.triple_lower_bound_29`. -/
def rows29 : List ℕ :=
  [97, 262, 2068, 4176, 8197, 9218, 16424, 16704, 16900, 33808, 65696, 163841, 196624, 266244,
   557184, 590336, 1318912, 2098304, 2099456, 2105352, 2228736, 4194328, 4194688, 4194817,
   8388642, 8390144, 8421632, 8458240, 16779265, 16797696, 16908290, 17825800, 34078724,
   35651648, 41943048, 50331776, 67158016, 67371040, 67635200, 68157952, 69210112, 71303170,
   134365184, 134480000, 134742080, 135266320, 142608384, 268437536, 268452864, 268509184,
   269484288, 272633856, 302120960]

triple_check check29 : 29 rows29

/-- Same statement as `Erdos810.triple_lower_bound_29`. -/
theorem triple_lower_bound_29 : 53 ≤ sevenFourNumber 29 :=
  lower_bound 29 53 rows29 (by decide +kernel) (by decide +kernel) check29

/-- The witness of `LargerTripleBounds.triple_lower_bound_30`. -/
def rows30 : List ℕ :=
  [148, 2128, 2305, 5248, 8384, 16768, 24584, 33056, 33794, 65569, 69634, 266241, 294976,
   524294, 528640, 532512, 655376, 1048600, 1048736, 1051136, 2097666, 2105345, 2129936,
   4195332, 4203008, 4325632, 5308416, 8388674, 8392712, 8527872, 16777281, 16778248, 16973824,
   17302016, 33557504, 35655680, 37765120, 67110914, 67633160, 71565312, 134250504, 134299648,
   134350848, 142606340, 201326720, 268436512, 268451856, 310378496, 335544321, 402653696,
   536870917, 536887298, 537034752, 537133568, 546308096, 587202560]

triple_check check30 : 30 rows30

/-- Same statement as `Erdos810.triple_lower_bound_30`. -/
theorem triple_lower_bound_30 : 56 ≤ sevenFourNumber 30 :=
  lower_bound 30 56 rows30 (by decide +kernel) (by decide +kernel) check30

/-- The witness of `CensusImprovements.triple_lower_bound_24_40`. -/
def rows24_40 : List ℕ :=
  [112, 1044, 2057, 2114, 3584, 4108, 4384, 16401, 16520, 32836, 33025, 41472, 49154, 67840,
   82432, 131105, 131588, 263170, 327696, 393224, 524360, 524832, 786688, 1049216, 1054720,
   1343488, 2097536, 2101250, 2293760, 2629632, 4202497, 4214784, 4259904, 4719616, 5373952,
   8388868, 8398848, 8519682, 8929280, 9437200]

triple_check check24_40 : 24 rows24_40

/-- Same statement as `Erdos810.triple_lower_bound_24_40`. -/
theorem triple_lower_bound_24_40 : 40 ≤ sevenFourNumber 24 :=
  lower_bound 24 40 rows24_40 (by decide +kernel) (by decide +kernel) check24_40

/-- The witness of `CensusImprovements.triple_lower_bound_25_42`. -/
def rows25_42 : List ℕ :=
  [50, 140, 578, 2058, 6400, 8452, 16900, 32912, 41984, 65541, 65824, 70656, 98368, 139272,
   163841, 262147, 262336, 278784, 524832, 573440, 589832, 1049616, 1179680, 1835008, 2099201,
   2101376, 3145732, 4194464, 4196864, 4341760, 4457472, 6299648, 8388632, 8388928, 8390144,
   8523776, 11010048, 16785410, 16793616, 17825856, 21037056, 25165825]

triple_check check25_42 : 25 rows25_42

/-- Same statement as `Erdos810.triple_lower_bound_25_42`. -/
theorem triple_lower_bound_25_42 : 42 ≤ sevenFourNumber 25 :=
  lower_bound 25 42 rows25_42 (by decide +kernel) (by decide +kernel) check25_42

/-- The witness of `CensusImprovements.triple_lower_bound_29_54`. -/
def rows29_54 : List ℕ :=
  [2192, 4368, 8720, 17424, 18434, 32816, 36866, 65616, 73730, 132104, 262184, 524360, 1048712,
   1179649, 2097416, 2359297, 4194824, 4718593, 8388644, 8390720, 8658944, 8945664, 9437696,
   10489856, 16777284, 16781440, 17317888, 17891328, 18875392, 20979712, 33554564, 33562880,
   33701888, 34635776, 35653632, 37748768, 67109124, 67125760, 67240000, 67403776, 69271552,
   71307264, 134218244, 134251520, 134356992, 134480000, 134807552, 138414080, 268436484,
   268501024, 268570624, 268713984, 268960000, 269486080]

triple_check check29_54 : 29 rows29_54

/-- Same statement as `Erdos810.triple_lower_bound_29_54`. -/
theorem triple_lower_bound_29_54 : 54 ≤ sevenFourNumber 29 :=
  lower_bound 29 54 rows29_54 (by decide +kernel) (by decide +kernel) check29_54

end Erdos810.LowMemory

#print axioms Erdos810.LowMemory.triple_lower_bound_21
#print axioms Erdos810.LowMemory.triple_lower_bound_22
#print axioms Erdos810.LowMemory.triple_lower_bound_23
#print axioms Erdos810.LowMemory.triple_lower_bound_24
#print axioms Erdos810.LowMemory.triple_lower_bound_25
#print axioms Erdos810.LowMemory.triple_lower_bound_26
#print axioms Erdos810.LowMemory.triple_lower_bound_27
#print axioms Erdos810.LowMemory.triple_lower_bound_28
#print axioms Erdos810.LowMemory.triple_lower_bound_29
#print axioms Erdos810.LowMemory.triple_lower_bound_30
#print axioms Erdos810.LowMemory.triple_lower_bound_24_40
#print axioms Erdos810.LowMemory.triple_lower_bound_25_42
#print axioms Erdos810.LowMemory.triple_lower_bound_29_54
