import HallKernel.Numbers
import HallKernel.SixteenReplay
import HallKernel.EighteenReplay

/-! # The values on sixteen to eighteen points, checked by the kernel

Theorems of `SixteenPointSoundness`, `SixteenPointNumbers`, `EighteenPointProfile`,
`EighteenPointNeighborhood`, `EighteenPointBridges`, `EighteenPointNeighborhoodPairs`,
`EighteenPointNormalForm`, `EighteenPointLabels` and `EighteenPointUpper` that use native
evaluation there, with the same statements and with standard axioms only. The file
`HallKernel/Compare.lean` checks that the statements are the same;
`sevenFourNumber_eighteen_interval` is new.

The nine theorems from `degree_sequence_18_25` to `exists_eighteen_normal` speak about families
of 25 triples on eighteen points. No such family exists, by `sevenFourNumber_eighteen_upper`.
They belong to the proof of that bound (see `EighteenStructure`) and are not separate structural
results. -/

set_option autoImplicit false
namespace Erdos810.HallKernel

open TripleIncidence

/-- There is no family of nineteen triples on sixteen points in normal form. -/
theorem no_sixteen_normal {G : SixteenSearch.Family} (normal : SixteenNormal G) : False :=
  Sixteen.no_sixteen_normal sixteen_refuted normal

/-- At most eighteen triples can be placed on sixteen points without four of them on seven
points, and eighteen are possible. -/
theorem sevenFourNumber_sixteen : sevenFourNumber 16 = 18 := sevenFourNumber_sixteen_of sixteen_refuted

/-- The maximum on seventeen points. -/
theorem sevenFourNumber_seventeen : sevenFourNumber 17 = 21 := sevenFourNumber_seventeen_of sixteen_refuted

/-- Any 32-triple free family on 21 points is linear. The statement is conditional: no such
family is known here, and whether one exists is open. -/
theorem linear_21_of_32 {H : Finset (Finset (Fin 21))} (free : SevenFourFree H)
    (uniform : ∀ t ∈ H, t.card = 3) (size : H.card = 32) : ∀ t ∈ H, IsLinearMember H t :=
  linear_21_of_32_of sixteen_refuted free uniform size

theorem sevenFourNumber_eighteen_range : 23 ≤ sevenFourNumber 18 ∧ sevenFourNumber 18 ≤ 25 :=
  sevenFourNumber_eighteen_range_of sixteen_refuted

/-- The degree profile of a hypothetical family of 25 triples on eighteen points (none
exists). -/
theorem degree_sequence_18_25 {H : Finset (Finset (Fin 18))} (free : SevenFourFree H)
    (uniform : ∀ t ∈ H, t.card = 3) (size : H.card = 25) :
    (∀ t ∈ H, IsLinearMember H t) ∧
    (∀ x, degree H x = 4 ∨ degree H x = 5) ∧
    (degreeClass H 4).card = 15 ∧ (degreeClass H 5).card = 3 ∧
    (∀ t ∈ H, (degreeClass H 5 ∩ t).card ≤ 1) ∧
    (H.filter (fun t ↦ (degreeClass H 5 ∩ t).Nonempty)).card = 15 :=
  Eighteen.degree_sequence_18_25 sevenFourNumber_seventeen free uniform size

theorem high_triple_neighborhood {H : Finset (Finset (Fin 18))} (free : SevenFourFree H)
    (uniform : ∀ t ∈ H, t.card = 3) (size : H.card = 25)
    {e : Finset (Fin 18)} (he : e ∈ H) {x : Fin 18} (xe : x ∈ e) (high : degree H x = 5) :
    (touchingTriples H e).card = 10 ∧
    (∀ t ∈ touchingTriples H e, (t \ e).card = 2) ∧
    (∀ z ∉ e, ∃ t ∈ touchingTriples H e, z ∈ t \ e) ∧
    (∀ t ∈ touchingTriples H e, ∃! u, u ∈ touchingTriples H e ∧ t ≠ u ∧
      ((t \ e) ∩ (u \ e)).Nonempty) :=
  Eighteen.high_triple_neighborhood sevenFourNumber_seventeen free uniform size he xe high

theorem unique_star_bridge {H : Finset (Finset (Fin 18))} (free : SevenFourFree H)
    (uniform : ∀ t ∈ H, t.card = 3) (size : H.card = 25) {x : Fin 18}
    (high : degree H x = 5) {e a : Finset (Fin 18)} (he : e ∈ H) (ha : a ∈ H)
    (xe : x ∈ e) (xa : x ∈ a) (diff : e ≠ a) :
    ∃! t, t ∈ H ∧ x ∉ t ∧ (e ∩ t).Nonempty ∧ (a ∩ t).Nonempty :=
  Eighteen.unique_star_bridge sevenFourNumber_seventeen free uniform size high he ha xe xa diff

theorem star_bridge_meets_at_most_two {H : Finset (Finset (Fin 18))} (free : SevenFourFree H)
    (uniform : ∀ t ∈ H, t.card = 3) (size : H.card = 25) {x : Fin 18}
    (high : degree H x = 5) {t : Finset (Fin 18)} (ht : t ∈ H) (xt : x ∉ t) :
    (H.filter (fun a ↦ x ∈ a ∧ (a ∩ t).Nonempty)).card ≤ 2 :=
  Eighteen.star_bridge_meets_at_most_two sevenFourNumber_seventeen free uniform size high ht xt

theorem high_edge_path_counts {H : Finset (Finset (Fin 18))} (free : SevenFourFree H)
    (uniform : ∀ t ∈ H, t.card = 3) (size : H.card = 25)
    {e : Finset (Fin 18)} (he : e ∈ H) {x y z : Fin 18} (root : e = {x,y,z})
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (high : degree H x = 5) :
    (neighborhoodPairs H e x y).card = 2 ∧ (neighborhoodPairs H e x z).card = 2 ∧
    (neighborhoodPairs H e y z).card = 1 :=
  Eighteen.high_edge_path_counts sevenFourNumber_seventeen free uniform size he root xy xz yz high

theorem high_root_paths_disjoint {H : Finset (Finset (Fin 18))} (free : SevenFourFree H)
    (uniform : ∀ t ∈ H, t.card = 3) (size : H.card = 25) {e : Finset (Fin 18)} (he : e ∈ H)
    {x y z : Fin 18} (xe : x ∈ e) (ye : y ∈ e) (ze : z ∈ e)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (high : degree H x = 5) :
    ((orientedNeighborhoodPairs H e x y z : Finset _) : Set _).PairwiseDisjoint (neighborhoodExterior e) :=
  Eighteen.high_root_paths_disjoint sevenFourNumber_seventeen free uniform size he xe ye ze xy xz yz high

theorem five_oriented_neighborhood_paths {H : Finset (Finset (Fin 18))} (free : SevenFourFree H)
    (uniform : ∀ t ∈ H, t.card = 3) (size : H.card = 25) {e : Finset (Fin 18)} (he : e ∈ H)
    {x y z : Fin 18} (root : e={x,y,z}) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (high : degree H x=5) :
    (orientedNeighborhoodPairs H e x y z).card=5 :=
  Eighteen.five_oriented_neighborhood_paths sevenFourNumber_seventeen free uniform size he root xy xz yz high

theorem high_root_paths_cover {H : Finset (Finset (Fin 18))} (free : SevenFourFree H)
    (uniform : ∀ t ∈ H, t.card = 3) (size : H.card = 25) {e : Finset (Fin 18)} (he : e ∈ H)
    {x y z : Fin 18} (root : e={x,y,z}) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (high : degree H x=5) :
    (orientedNeighborhoodPairs H e x y z).biUnion (neighborhoodExterior e) = Finset.univ \ e :=
  Eighteen.high_root_paths_cover sevenFourNumber_seventeen free uniform size he root xy xz yz high

/-- A family of 25 triples would give some family in normal form. Neither exists, by
`sevenFourNumber_eighteen_upper` and `no_eighteen_normal`. -/
theorem exists_eighteen_normal {H : EighteenFamily} (free : SevenFourFree H)
    (unif : ∀ t ∈ H, t.card=3) (size : H.card=25) : ∃ G, EighteenNormal G :=
  Eighteen.exists_eighteen_normal sevenFourNumber_seventeen free unif size

/-- There is no family of twenty-five triples on eighteen points in normal form. -/
theorem no_eighteen_normal {G : EighteenSearch.Family} (norm : EighteenNormal G) : False :=
  Eighteen.no_eighteen_normal sevenFourNumber_seventeen eighteen_refuted norm

/-- At most twenty-four triples can be placed on eighteen points without four of them on
seven points. -/
theorem sevenFourNumber_eighteen_upper : sevenFourNumber 18 ≤ 24 :=
  sevenFourNumber_eighteen_upper_of sixteen_refuted eighteen_refuted

/-- The two values that remain possible on eighteen points. -/
theorem sevenFourNumber_eighteen_interval : 23 ≤ sevenFourNumber 18 ∧ sevenFourNumber 18 ≤ 24 :=
  sevenFourNumber_eighteen_interval_of sixteen_refuted eighteen_refuted

end Erdos810.HallKernel
