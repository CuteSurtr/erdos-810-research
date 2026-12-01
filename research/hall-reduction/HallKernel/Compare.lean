import Lean
import HallKernel.Unconditional
import HallKernel.Controls
import EighteenPointUpper

/-! # The statements are the ones proved with native evaluation elsewhere

For each of the 21 pairs below the two theorems have the same type, as terms. The second
theorem of each pair must depend on standard axioms only; the first one uses native
evaluation. -/

set_option autoImplicit false
namespace Erdos810.HallKernel

open Lean Meta

def pairs : List (Name × Name) := [
  (``TripleIncidence.sevenFourNumber_sixteen, ``HallKernel.sevenFourNumber_sixteen),
  (``TripleIncidence.sevenFourNumber_seventeen, ``HallKernel.sevenFourNumber_seventeen),
  (``TripleIncidence.linear_21_of_32, ``HallKernel.linear_21_of_32),
  (``TripleIncidence.sevenFourNumber_eighteen_range, ``HallKernel.sevenFourNumber_eighteen_range),
  (``TripleIncidence.degree_sequence_18_25, ``HallKernel.degree_sequence_18_25),
  (``TripleIncidence.high_triple_neighborhood, ``HallKernel.high_triple_neighborhood),
  (``TripleIncidence.unique_star_bridge, ``HallKernel.unique_star_bridge),
  (``TripleIncidence.star_bridge_meets_at_most_two, ``HallKernel.star_bridge_meets_at_most_two),
  (``TripleIncidence.high_edge_path_counts, ``HallKernel.high_edge_path_counts),
  (``TripleIncidence.high_root_paths_disjoint, ``HallKernel.high_root_paths_disjoint),
  (``TripleIncidence.five_oriented_neighborhood_paths, ``HallKernel.five_oriented_neighborhood_paths),
  (``TripleIncidence.high_root_paths_cover, ``HallKernel.high_root_paths_cover),
  (``TripleIncidence.exists_eighteen_normal, ``HallKernel.exists_eighteen_normal),
  (``TripleIncidence.sevenFourNumber_eighteen_upper, ``HallKernel.sevenFourNumber_eighteen_upper),
  (``SixteenSearch.checked_options, ``HallKernel.Sixteen.checked_options),
  (``SixteenSearch.row_count, ``HallKernel.Sixteen.row_count),
  (mkPrivateNameCore `SixteenPointSymmetry `Erdos810.SixteenSearch.checked_moves,
    ``HallKernel.Sixteen.checked_moves),
  (mkPrivateNameCore `SixteenPointSymmetry `Erdos810.SixteenSearch.turn,
    ``HallKernel.Sixteen.turn),
  (``SixteenSearch.maximal_bit, ``HallKernel.Sixteen.maximal_bit),
  (``SixteenSearch.no_sixteen_normal, ``HallKernel.no_sixteen_normal),
  (``EighteenSearch.no_eighteen_normal, ``HallKernel.no_eighteen_normal)]

run_meta do
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  for (old, new) in pairs do
    let a ← getConstInfo old
    let b ← getConstInfo new
    unless a.type == b.type do throwError "{old} and {new} have different types"
    let before ← collectAxioms old
    let after ← collectAxioms new
    unless before.contains ``Lean.ofReduceBool do throwError "{old} does not use native evaluation"
    unless after.all (standard.contains ·) do throwError "{new} depends on {after}"
    logInfo m!"same statement: {old} [native] and {new} {after.qsort (fun x y => x.toString < y.toString)}"

end Erdos810.HallKernel

#print axioms Erdos810.HallKernel.no_sixteen_normal
#print axioms Erdos810.HallKernel.sevenFourNumber_sixteen
#print axioms Erdos810.HallKernel.sevenFourNumber_seventeen
#print axioms Erdos810.HallKernel.linear_21_of_32
#print axioms Erdos810.HallKernel.sevenFourNumber_eighteen_range
#print axioms Erdos810.HallKernel.degree_sequence_18_25
#print axioms Erdos810.HallKernel.high_triple_neighborhood
#print axioms Erdos810.HallKernel.unique_star_bridge
#print axioms Erdos810.HallKernel.star_bridge_meets_at_most_two
#print axioms Erdos810.HallKernel.high_edge_path_counts
#print axioms Erdos810.HallKernel.high_root_paths_disjoint
#print axioms Erdos810.HallKernel.five_oriented_neighborhood_paths
#print axioms Erdos810.HallKernel.high_root_paths_cover
#print axioms Erdos810.HallKernel.exists_eighteen_normal
#print axioms Erdos810.HallKernel.no_eighteen_normal
#print axioms Erdos810.HallKernel.sevenFourNumber_eighteen_upper
#print axioms Erdos810.HallKernel.sevenFourNumber_eighteen_interval
