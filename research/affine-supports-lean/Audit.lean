import PolySupp.Statement
import PolySupp.Sanity
import PolySupp.Collinear
import PolySupp.CommonSupport
import PolySupp.CommonQualitative
import PolySupp.NearCommon
import PolySupp.CommonRate

open PolySupp

-- the final statements
#check @PolySupp.polynomial_affine_supports
#check @PolySupp.polynomial_affine_supports_unconditional
#check @PolySupp.edges_le_of_weil
#check @PolySupp.exists_const_of_weil
#print PolySupp.WeilKloosterman
#print PolySupp.AffineEnergyBound
#print PolySupp.GroupTableTheorem
#check @PolySupp.common_support_of_affineEnergy
#check @PolySupp.near_common_support
#check @PolySupp.common_support_rate
#print PolySupp.Palette.CondB
#print PolySupp.PropertyB

-- combinatorial core (no hypothesis)
#print axioms PolySupp.Palette.T_le
#print axioms PolySupp.Palette.T_eq_of_common
#print axioms PolySupp.Palette.card_E
#print axioms PolySupp.Palette.tau_tau
#print axioms PolySupp.Palette.condB_iff
#print axioms PolySupp.Palette.ncard_edgeSet
-- Fourier side
#print axioms PolySupp.quartic_bound
#print axioms PolySupp.ft_transition
#print axioms PolySupp.ft_plancherel
#print axioms PolySupp.spectral_inequality
#print axioms PolySupp.block_moment_eq
#print axioms PolySupp.block_moment_le
#print axioms PolySupp.axis_moment_eq
#print axioms PolySupp.axis_moment_le'
-- counting
#print axioms PolySupp.card_on_line_le
#print axioms PolySupp.card_excSet_le
#print axioms PolySupp.card_excSet_le_poly
#print axioms PolySupp.card_affSet_le
#print axioms PolySupp.card_quotEnergy
#print axioms PolySupp.card_quotEnergy_le
-- Kloosterman's fourth-moment bound
#print axioms PolySupp.kl_pow_four_le
-- numerical part
#print axioms PolySupp.quadratic_bound
#print axioms PolySupp.final_numeric
#print axioms PolySupp.dense_numeric
-- main results
#print axioms PolySupp.master_inequality
#print axioms PolySupp.master_inequality_poly
#print axioms PolySupp.edges_le_of_kloosterman
#print axioms PolySupp.edges_le_of_weil
#print axioms PolySupp.exists_const_of_weil
#print axioms PolySupp.edges_le_common_of_weil
#print axioms PolySupp.edges_le_dense_of_weil
#print axioms PolySupp.edges_small_of_weil
#print axioms PolySupp.kloostermanBound_elementary
-- the elementary (unconditional) form
#print axioms PolySupp.card_prod_fiber_le
#print axioms PolySupp.sum_pow_four_le
#print axioms PolySupp.sum_kl_pow_four_le
#print axioms PolySupp.block_moment_elem
#print axioms PolySupp.final_numeric_elem
#print axioms PolySupp.dense_numeric_elem
#print axioms PolySupp.master_inequality_elem
#print axioms PolySupp.edges_le_elem
#print axioms PolySupp.edges_le_elem_prime
#print axioms PolySupp.edges_le_dense_elem
#print axioms PolySupp.polynomial_affine_supports
#print axioms PolySupp.polynomial_affine_supports_unconditional
#print axioms PolySupp.ncard_edges_le_of_weil
#print axioms PolySupp.ncard_edges_le_unconditional
#print axioms PolySupp.exists_const_unconditional
#print axioms PolySupp.edges_small_unconditional
#print axioms PolySupp.master_of_weil
#print axioms PolySupp.master_bound_of_weil
-- sanity checks
#print axioms PolySupp.weilKloosterman_of_le_five
#print axioms PolySupp.condB_of_single
-- Section 4 equivalence, and the finite step of Section 8 of the companion note
#print axioms PolySupp.exceptional_iff_collinear
#print axioms PolySupp.mulRothNumber_univ_le
#print axioms PolySupp.pencil_le_mulRothNumber
#print axioms PolySupp.pencil_le_rothNumberNat
#print axioms PolySupp.common_support_of_affineEnergy
#print axioms PolySupp.no_table_rectangle
#print axioms PolySupp.small_of_lines
#print axioms PolySupp.near_common_support
#print axioms PolySupp.rate_terms
#print axioms PolySupp.common_support_rate
