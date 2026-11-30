import Cyc43Graph

/-! Statements and axioms of the main results:  lake env lean AxiomAudit.lean -/

open Cyc43

#print IsCyclicRainbow
#print LeafVerdicts
#check @cyclic_optimum
#check @IsCyclicRainbow.edges_le
#print Verdicts
#check @base_unsat
#check @base_unsat_of_leaves
#check @cover_unsat
#check @gen_unsat
#check @Model.gen_sat
#check @IsCyclicRainbow.exists_model
#check @unsat_of_leaves_of_cover

#print axioms unsat_of_leaves_of_cover
#print axioms readChars_showCNF
#print axioms readDimacs_baseText
#print axioms readDimacs_leafText
#print axioms readDimacs_coverText
#print axioms base_unsat
#print axioms cover_unsat
#print axioms base_unsat_of_leaves
#print axioms readDimacs_genText
#print axioms readDimacs_genLeafText
#print axioms readDimacs_genCoverText
#print axioms gen_cover_unsat
#print axioms gen_unsat
#print axioms keys_checked
#print axioms keys_valid
#print axioms Model.gen_sat
#print axioms IsCyclicRainbow.no_forbidden
#print axioms IsCyclicRainbow.degree_eq
#print axioms exists_best
#print axioms IsCyclicRainbow.exists_model
#print axioms IsCyclicRainbow.edges_le
#print axioms isCyclicRainbow430
#print axioms edges430
#print axioms cyclic_optimum
