import CycEncGraph

/-! Statements and axioms of the main results. -/

open CycEnc

-- definitions
#print orbs
#print X
#print P
#print Key
#print rawKeys
#print hashKey
#print probe
#print build
#print formula
#print text
#print IsCyclicRainbow
#print orbitGraph
#print OrbitColouring
#print Model

-- the formula and its text
#check @formula_rng
#check @readDimacs_text
#check @readDimacs_textWith
-- a colouring satisfies the formula (all n, k, sym)
#check @IsCyclicRainbow.mul
#check @IsCyclicRainbow.translate
#check @IsCyclicRainbow.no_diam
#check @IsCyclicRainbow.no_key
#check @IsCyclicRainbow.edges
#check @IsCyclicRainbow.exists_model
#check @Model.sat
#check @IsCyclicRainbow.sat
#check @IsCyclicRainbow.edges_lt
#check @IsCyclicRainbow.edges_le
#check @OrbitColouring.sat
#check @OrbitColouring.card_lt
#check @cyclic_bound
-- a satisfying assignment gives a colouring (n ≤ 223)
#check @model_of_sat
#check @Model.orbitColouring
#check @sat_iff_orbits
#check @sat_iff_cyclic
#check @sat_sym
#check @unsat_iff
-- the mirror image (n ≤ 223)
#check @model_of_sat_sym
#check @Model.mirror
#check @mirror_sat
#check @mirror_unsat
-- 43 vertices
#check @unsat_43_of_leaves
#check @cyclic_43
#check @cyclic_43_of_leaves
#check @orbits_43
#check @cyclic_43_iff
#check @cyclic_43_optimum
#check @cyclic_43_optimum_of_leaves
#check @labeling_43
-- 44, 47, 48, 52 vertices (trees of cubes)
#check @unsat_of_tree
#check @cyclic_of_tree
#check @cyclic_44_of_leaves
#check @cyclic_47_of_leaves
#check @cyclic_48_of_leaves
#check @cyclic_52_of_leaves
-- exact values
#print CyclicEdges
#print kmax
#check @model_of_witness
#check @lower_of_witness
#check @optimum
#check @optimum_small
#check @optimum_37
#check @optimum_43
#check @optimum_43_of_leaves
#check @optimum_44_of_leaves
#check @optimum_47_of_leaves
#check @optimum_48_of_leaves
#check @optimum_52_of_leaves
#check @lower_56
#check @optimum_56
-- 56 vertices
#check @cyclic_56
#check @cyclic_56_sat
#check @orbits_56
#check @cyclic_56_iff
#check @lower_bound_56_of_sat
-- definitions of the finite model
#check @isCyclicRainbow_iff
#check @labeling_bound
#check @lower_bound_of_sat

#print axioms formula_rng
#print axioms readDimacs_text
#print axioms readDimacs_textWith
#print axioms textWith_data
#print axioms inverse_spec
#print axioms build_rng
#print axioms Model.sat
#print axioms Model.sat_text
#print axioms IsCyclicRainbow.mul
#print axioms IsCyclicRainbow.translate
#print axioms IsCyclicRainbow.no_diam
#print axioms IsCyclicRainbow.no_key
#print axioms IsCyclicRainbow.edges
#print axioms IsCyclicRainbow.exists_model
#print axioms IsCyclicRainbow.sat
#print axioms IsCyclicRainbow.edges_lt
#print axioms IsCyclicRainbow.edges_le
#print axioms exists_orbitColour
#print axioms OrbitColouring.cyclic
#print axioms OrbitColouring.edges
#print axioms OrbitColouring.sat
#print axioms OrbitColouring.card_lt
#print axioms cyclic_bound
#print axioms table_facts
#print axioms model_of_sat
#print axioms room
#print axioms Model.orbitColouring
#print axioms sat_iff_orbits
#print axioms sat_iff_cyclic
#print axioms sat_sym
#print axioms unsat_iff
#print axioms unsat_of_cubes
#print axioms unsat_of_cubes_cover
#print axioms cubes43_length
#print axioms splitCubes_cover
#print axioms unsat_43_of_leaves
#print axioms cyclic_43
#print axioms cyclic_43_of_leaves
#print axioms orbits_43
#print axioms cyclic_43_iff
#print axioms Lower43.isCyclicRainbow430
#print axioms Lower43.edges430
#print axioms cyclic_43_optimum
#print axioms cyclic_43_optimum_of_leaves
#print axioms cyclic_56
#print axioms cyclic_56_sat
#print axioms orbits_56
#print axioms cyclic_56_iff
#print axioms isCyclicRainbow_iff
#print axioms labeling_bound
#print axioms lower_bound_of_sat
#print axioms labeling_43
#print axioms lower_bound_56_of_sat
#print axioms model_of_sat_sym
#print axioms value_x
#print axioms Model.mirror
#print axioms mirror_sat
#print axioms mirror_unsat
#print axioms expand_cover
#print axioms unsat_of_tree
#print axioms tree44_ok
#print axioms tree47_ok
#print axioms tree48_ok
#print axioms tree52_ok
#print axioms cyclic_of_tree
#print axioms cyclic_44_of_leaves
#print axioms cyclic_47_of_leaves
#print axioms cyclic_48_of_leaves
#print axioms cyclic_52_of_leaves
#print axioms model_of_witness
#print axioms colouring_ok
#print axioms lower_of_witness
#print axioms optimum
#print axioms optimum_small
#print axioms optimum_37
#print axioms optimum_38
#print axioms optimum_39
#print axioms optimum_40
#print axioms optimum_41
#print axioms optimum_42
#print axioms optimum_43
#print axioms optimum_43_of_leaves
#print axioms optimum_44_of_leaves
#print axioms optimum_47_of_leaves
#print axioms optimum_48_of_leaves
#print axioms optimum_52_of_leaves
#print axioms lower_56
#print axioms optimum_56
