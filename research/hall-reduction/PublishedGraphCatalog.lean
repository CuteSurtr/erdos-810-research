import PublishedGraphCatalog.Existing
import PublishedGraphCatalog.Order037
import PublishedGraphCatalog.Order038
import PublishedGraphCatalog.Order041
import PublishedGraphCatalog.Order043
import PublishedGraphCatalog.Order047
import PublishedGraphCatalog.Order048
import PublishedGraphCatalog.Order049
import PublishedGraphCatalog.Order055
import PublishedGraphCatalog.Order056
import PublishedGraphCatalog.Order064
import PublishedGraphCatalog.Order065
import PublishedGraphCatalog.Order066
import PublishedGraphCatalog.Order067
import PublishedGraphCatalog.Order068
import PublishedGraphCatalog.Order069
import PublishedGraphCatalog.Order070
import PublishedGraphCatalog.Order071
import PublishedGraphCatalog.Order072
import PublishedGraphCatalog.Order073
import PublishedGraphCatalog.Order074
import PublishedGraphCatalog.Order075
import PublishedGraphCatalog.Order076
import PublishedGraphCatalog.Order077
import PublishedGraphCatalog.Order078
import PublishedGraphCatalog.Order079
import PublishedGraphCatalog.Order080
import PublishedGraphCatalog.Order081
import PublishedGraphCatalog.Order082
import PublishedGraphCatalog.Order083
import PublishedGraphCatalog.Order084
import PublishedGraphCatalog.Order085
import PublishedGraphCatalog.Order086
import PublishedGraphCatalog.Order087
import PublishedGraphCatalog.Order088
import PublishedGraphCatalog.Order089
import PublishedGraphCatalog.Order090
import PublishedGraphCatalog.Order091
import PublishedGraphCatalog.Order092
import PublishedGraphCatalog.Order093
import PublishedGraphCatalog.Order094
import PublishedGraphCatalog.Order095
import PublishedGraphCatalog.Order096
import PublishedGraphCatalog.Order098
import PublishedGraphCatalog.Order099
import PublishedGraphCatalog.Order100
import PublishedGraphCatalog.Order101
import PublishedGraphCatalog.Order102
import PublishedGraphCatalog.Order103
import PublishedGraphCatalog.Order104
import PublishedGraphCatalog.Order105
import PublishedGraphCatalog.Order106
import PublishedGraphCatalog.Order107
import PublishedGraphCatalog.Order108
import PublishedGraphCatalog.Order109
import PublishedGraphCatalog.Order110
import PublishedGraphCatalog.Order111
import PublishedGraphCatalog.Order112
import PublishedGraphCatalog.Order113
import PublishedGraphCatalog.Order114
import PublishedGraphCatalog.Order115
import PublishedGraphCatalog.Order116
import PublishedGraphCatalog.Order117
import PublishedGraphCatalog.Order118
import PublishedGraphCatalog.Order119
import PublishedGraphCatalog.Order120
import PublishedGraphCatalog.Order121
import PublishedGraphCatalog.Order122
import PublishedGraphCatalog.Order123
import PublishedGraphCatalog.Order124
import PublishedGraphCatalog.Order125
import PublishedGraphCatalog.Order126
import PublishedGraphCatalog.Order127
import PublishedGraphCatalog.Order128

/-! # The strongest published November 20 graph construction at each of 83 orders -/

namespace Erdos810.PublishedGraphCatalog

/-- Vertex and edge counts in the midday release. -/
def middayBounds : List (ℕ × ℕ) :=
  [(23, 142), (24, 152), (25, 162), (26, 174), (28, 199), (29, 211),
   (33, 272), (34, 285), (37, 338), (38, 352), (41, 413), (42, 427),
   (43, 442), (48, 543), (49, 559), (55, 719), (56, 735), (63, 947),
   (64, 964), (65, 982), (66, 1001), (67, 1023), (68, 1043), (69, 1063),
   (70, 1083), (71, 1109), (72, 1131), (73, 1152), (74, 1175), (75, 1199),
   (76, 1223), (77, 1242), (78, 1267), (79, 1291), (80, 1313), (81, 1333),
   (85, 1460), (86, 1485), (87, 1512), (88, 1536), (89, 1562), (90, 1588),
   (92, 1664), (93, 1691), (94, 1717), (95, 1745), (98, 1869), (99, 1897),
   (100, 1924), (101, 1951), (102, 1978), (103, 2006), (104, 2035), (105, 2065),
   (106, 2095), (107, 2127), (108, 2157), (109, 2187), (110, 2219), (111, 2252),
   (112, 2284), (113, 2317), (114, 2350), (115, 2384), (116, 2418), (117, 2451),
   (118, 2484), (119, 2518), (120, 2552), (121, 2585), (122, 2620), (123, 2654),
   (124, 2675), (128, 2833)]

/-- Vertex and edge counts in the evening release. -/
def eveningBounds : List (ℕ × ℕ) :=
  [(47, 526), (56, 737), (66, 1002), (68, 1046), (69, 1067), (70, 1089),
   (71, 1111), (72, 1133), (73, 1157), (74, 1184), (75, 1210), (76, 1237),
   (77, 1263), (78, 1286), (79, 1314), (80, 1338), (81, 1366), (82, 1394),
   (83, 1422), (84, 1451), (85, 1478), (86, 1504), (87, 1538), (88, 1567),
   (89, 1599), (90, 1629), (91, 1661), (92, 1691), (93, 1721), (94, 1752),
   (95, 1783), (96, 1814), (98, 1877), (99, 1913), (100, 1944), (101, 1975),
   (102, 2007), (103, 2040), (104, 2072), (105, 2103), (106, 2135), (107, 2172),
   (108, 2204), (109, 2242), (110, 2277), (111, 2313), (112, 2351), (113, 2384),
   (114, 2421), (115, 2457), (116, 2492), (117, 2530), (118, 2566), (119, 2604),
   (120, 2643), (121, 2681), (122, 2717), (123, 2754), (124, 2792), (125, 2831),
   (126, 2872), (127, 2914), (128, 2952)]

private structure CheckedBound where
  order : ℕ
  edges : ℕ
  checked : edges ≤ maxRainbowC4Edges order

private def best : List CheckedBound :=
  [⟨23, 142, lower_bound_23⟩,
   ⟨24, 152, lower_bound_24⟩,
   ⟨25, 162, lower_bound_25⟩,
   ⟨26, 174, lower_bound_26⟩,
   ⟨28, 199, lower_bound_28⟩,
   ⟨29, 211, lower_bound_29⟩,
   ⟨33, 272, lower_bound_33⟩,
   ⟨34, 285, lower_bound_34⟩,
   ⟨37, 338, lower_bound_37⟩,
   ⟨38, 352, lower_bound_38⟩,
   ⟨41, 413, lower_bound_41⟩,
   ⟨42, 427, lower_bound_42⟩,
   ⟨43, 442, lower_bound_43⟩,
   ⟨47, 526, lower_bound_47⟩,
   ⟨48, 543, lower_bound_48⟩,
   ⟨49, 559, lower_bound_49⟩,
   ⟨55, 719, lower_bound_55⟩,
   ⟨56, 737, lower_bound_56⟩,
   ⟨63, 947, lower_bound_63⟩,
   ⟨64, 964, lower_bound_64⟩,
   ⟨65, 982, lower_bound_65⟩,
   ⟨66, 1002, lower_bound_66⟩,
   ⟨67, 1023, lower_bound_67⟩,
   ⟨68, 1046, lower_bound_68⟩,
   ⟨69, 1067, lower_bound_69⟩,
   ⟨70, 1089, lower_bound_70⟩,
   ⟨71, 1111, lower_bound_71⟩,
   ⟨72, 1133, lower_bound_72⟩,
   ⟨73, 1157, lower_bound_73⟩,
   ⟨74, 1184, lower_bound_74⟩,
   ⟨75, 1210, lower_bound_75⟩,
   ⟨76, 1237, lower_bound_76⟩,
   ⟨77, 1263, lower_bound_77⟩,
   ⟨78, 1286, lower_bound_78⟩,
   ⟨79, 1314, lower_bound_79⟩,
   ⟨80, 1338, lower_bound_80⟩,
   ⟨81, 1366, lower_bound_81⟩,
   ⟨82, 1394, lower_bound_82⟩,
   ⟨83, 1422, lower_bound_83⟩,
   ⟨84, 1451, lower_bound_84⟩,
   ⟨85, 1478, lower_bound_85⟩,
   ⟨86, 1504, lower_bound_86⟩,
   ⟨87, 1538, lower_bound_87⟩,
   ⟨88, 1567, lower_bound_88⟩,
   ⟨89, 1599, lower_bound_89⟩,
   ⟨90, 1629, lower_bound_90⟩,
   ⟨91, 1661, lower_bound_91⟩,
   ⟨92, 1691, lower_bound_92⟩,
   ⟨93, 1721, lower_bound_93⟩,
   ⟨94, 1752, lower_bound_94⟩,
   ⟨95, 1783, lower_bound_95⟩,
   ⟨96, 1814, lower_bound_96⟩,
   ⟨98, 1877, lower_bound_98⟩,
   ⟨99, 1913, lower_bound_99⟩,
   ⟨100, 1944, lower_bound_100⟩,
   ⟨101, 1975, lower_bound_101⟩,
   ⟨102, 2007, lower_bound_102⟩,
   ⟨103, 2040, lower_bound_103⟩,
   ⟨104, 2072, lower_bound_104⟩,
   ⟨105, 2103, lower_bound_105⟩,
   ⟨106, 2135, lower_bound_106⟩,
   ⟨107, 2172, lower_bound_107⟩,
   ⟨108, 2204, lower_bound_108⟩,
   ⟨109, 2242, lower_bound_109⟩,
   ⟨110, 2277, lower_bound_110⟩,
   ⟨111, 2313, lower_bound_111⟩,
   ⟨112, 2351, lower_bound_112⟩,
   ⟨113, 2384, lower_bound_113⟩,
   ⟨114, 2421, lower_bound_114⟩,
   ⟨115, 2457, lower_bound_115⟩,
   ⟨116, 2492, lower_bound_116⟩,
   ⟨117, 2530, lower_bound_117⟩,
   ⟨118, 2566, lower_bound_118⟩,
   ⟨119, 2604, lower_bound_119⟩,
   ⟨120, 2643, lower_bound_120⟩,
   ⟨121, 2681, lower_bound_121⟩,
   ⟨122, 2717, lower_bound_122⟩,
   ⟨123, 2754, lower_bound_123⟩,
   ⟨124, 2792, lower_bound_124⟩,
   ⟨125, 2831, lower_bound_125⟩,
   ⟨126, 2872, lower_bound_126⟩,
   ⟨127, 2914, lower_bound_127⟩,
   ⟨128, 2952, lower_bound_128⟩]

private theorem covers :
    ((middayBounds ++ eveningBounds).all fun p ↦
      best.any (fun w ↦ decide (p.1 = w.order ∧ p.2 ≤ w.edges))) = true := by decide +kernel

/-- Every numerical lower bound in either published graph release holds for its order. -/
theorem bound_of_mem_release {n m : ℕ} (h : (n, m) ∈ middayBounds ++ eveningBounds) :
    m ≤ maxRainbowC4Edges n := by
  have found := List.all_eq_true.mp covers (n, m) h
  obtain ⟨w, _, hw⟩ := List.any_eq_true.mp found
  obtain ⟨hn, hm⟩ := of_decide_eq_true hw
  change n = w.order at hn
  change m ≤ w.edges at hm
  rw [hn]
  exact hm.trans w.checked

#assert_no_sorry bound_of_mem_release

end Erdos810.PublishedGraphCatalog
