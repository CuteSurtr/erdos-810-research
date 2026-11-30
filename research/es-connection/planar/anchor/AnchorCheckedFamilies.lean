import AnchorPositive
import AnchorBitTables
namespace OctagonAnchor
set_option maxRecDepth 65536

private theorem gon7Positive : checkPositives smallTable gon7 7 4 51 = true := by native_decide
private theorem gon7Complete : allRows smallTable gon7Bits (gon7.image mask) 7 4 51 = true := by native_decide
theorem gons_seven : gons 7 = gon7 :=
  checked_gons gon7Positive gon7Complete

private theorem gon8Positive : checkPositives smallTable gon8 8 4 51 = true := by native_decide
private theorem gon8Complete : allRows smallTable gon8Bits (gon8.image mask) 8 4 51 = true := by native_decide
theorem gons_eight : gons 8 = gon8 :=
  checked_gons gon8Positive gon8Complete

private theorem cap4Positive : checkPositives smallTable cap4 4 3 50 = true := by native_decide
private theorem cap4Complete : allRows smallTable cap4Bits (cap4.image mask) 4 3 50 = true := by native_decide
theorem caps_four : chains false 4 = cap4 :=
  checked_chains (u := false) cap4Positive cap4Complete

private theorem cap5Positive : checkPositives smallTable cap5 5 3 50 = true := by native_decide
private theorem cap5Complete : allRows smallTable cap5Bits (cap5.image mask) 5 3 50 = true := by native_decide
theorem caps_five : chains false 5 = cap5 :=
  checked_chains (u := false) cap5Positive cap5Complete

private theorem cup7Positive : checkPositives smallTable cup7 7 3 49 = true := by native_decide
private theorem cup7Complete : allRows smallTable cup7Bits (cup7.image mask) 7 3 49 = true := by native_decide
theorem cups_seven : chains true 7 = cup7 :=
  checked_chains (u := true) cup7Positive cup7Complete

end OctagonAnchor
