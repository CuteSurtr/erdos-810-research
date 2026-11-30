import EighteenPointNeighborhoodPairs

/-! # Disjoint three-point paths outside the root -/

set_option autoImplicit false

namespace Erdos810.TripleIncidence

private theorem third_point {α : Type*} [DecidableEq α] {t : Finset α}
    (size : t.card = 3) {a m : α} (at' : a ∈ t) (mt : m ∈ t) (am : a ≠ m) :
    ∃ l ∈ t, l ≠ a ∧ l ≠ m ∧ t = {a,m,l} := by
  have hm : m ∈ t.erase a := Finset.mem_erase.mpr ⟨am.symm,mt⟩
  have hc : ((t.erase a).erase m).card = 1 := by
    rw [Finset.card_erase_of_mem hm, Finset.card_erase_of_mem at',size]
  obtain ⟨l,hl⟩ := Finset.card_pos.mp (show 0 < ((t.erase a).erase m).card by omega)
  obtain ⟨lm,hl⟩ := Finset.mem_erase.mp hl
  obtain ⟨la,lt⟩ := Finset.mem_erase.mp hl
  refine ⟨l,lt,la,lm,(Finset.eq_of_subset_of_card_le ?_ ?_).symm⟩
  · intro v hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl|rfl <;> assumption
  · simp [size,am,la.symm,lm.symm]

private theorem common_point {n : ℕ} {H : Finset (Finset (Fin n))}
    (linear : ∀ t ∈ H, IsLinearMember H t) {a b : Finset (Fin n)} (ha : a ∈ H) (hb : b ∈ H)
    (ab : a ≠ b) {x y : Fin n} (xa : x ∈ a) (xb : x ∈ b) (ya : y ∈ a) (yb : y ∈ b) : x = y :=
  Finset.card_le_one.mp (linear a ha b hb ab.symm) x (Finset.mem_inter.mpr ⟨xa,xb⟩) y (Finset.mem_inter.mpr ⟨ya,yb⟩)

/-- The exterior of a pair of joined neighbors consists of a three-point path.
Its endpoints and middle point are all distinct and lie outside the root. -/
theorem neighborhoodPair_path {n : ℕ} {H : Finset (Finset (Fin n))} (uniform : ∀ t ∈ H, t.card = 3)
    (linear : ∀ t ∈ H, IsLinearMember H t) {e t u : Finset (Fin n)} (he : e ∈ H)
    {a b : Fin n} (ae : a ∈ e) (be : b ∈ e) (pair : (t,u) ∈ neighborhoodPairs H e a b) :
    ∃ l m r : Fin n, l ∉ e ∧ m ∉ e ∧ r ∉ e ∧ l ≠ m ∧ m ≠ r ∧ l ≠ r ∧
      t={a,l,m} ∧ u={b,m,r} := by
  obtain ⟨ht,hu,at',bu,tu,m,h⟩ := mem_neighborhoodPairs.mp pair
  obtain ⟨te,tH,_⟩ := mem_touchingTriples.mp ht
  obtain ⟨ue,uH,_⟩ := mem_touchingTriples.mp hu
  obtain ⟨mt,mu⟩ := Finset.mem_inter.mp h
  obtain ⟨mt,me⟩ := Finset.mem_sdiff.mp mt
  have mu := (Finset.mem_sdiff.mp mu).1
  obtain ⟨l,lt,la,lm,eqt⟩ := third_point (uniform t tH) at' mt (fun eq ↦ me (eq ▸ ae))
  obtain ⟨r,ru,rb,rm,equ⟩ := third_point (uniform u uH) bu mu (fun eq ↦ me (eq ▸ be))
  have le : l ∉ e := fun root ↦ la (common_point linear he tH te.symm root lt ae at')
  have re : r ∉ e := fun root ↦ rb (common_point linear he uH ue.symm root ru be bu)
  have lr : l ≠ r := fun eq ↦ lm (common_point linear tH uH tu lt (eq.symm ▸ ru) mt mu)
  refine ⟨l,m,r,le,me,re,lm,rm.symm,lr,?_,equ⟩
  rw [eqt,Finset.pair_comm m l]

/-- Exterior vertices of an ordered pair of neighboring triples. -/
def neighborhoodExterior {n : ℕ} (e : Finset (Fin n)) (p : Finset (Fin n) × Finset (Fin n)) :=
  (p.1 ∪ p.2) \ e

private def Sticks {n : ℕ} (e t u : Finset (Fin n)) :=
  t ≠ u ∧ ((t \ e) ∩ (u \ e)).Nonempty

private theorem sticks_symm {n : ℕ} {e t u : Finset (Fin n)} (rel : Sticks e t u) : Sticks e u t :=
  ⟨rel.1.symm,by simpa only [Finset.inter_comm] using rel.2⟩

/-- At a saturated root, intersecting exterior paths have the same unordered
pair of neighbors. -/
private theorem touching_paths_equal {n : ℕ} {H : Finset (Finset (Fin n))} {e : Finset (Fin n)}
    (mate : ∀ t ∈ touchingTriples H e, ∃! u, u ∈ touchingTriples H e ∧ Sticks e t u)
    {a b c d : Finset (Fin n)} (ha : a ∈ touchingTriples H e) (hb : b ∈ touchingTriples H e)
    (hc : c ∈ touchingTriples H e) (hd : d ∈ touchingTriples H e)
    (ab : Sticks e a b) (cd : Sticks e c d)
    {v : Fin n} (va : v ∈ a) (vc : v ∈ c) (ve : v ∉ e) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have unique {t u w} (ht : t ∈ touchingTriples H e) (hu : u ∈ touchingTriples H e)
      (hw : w ∈ touchingTriples H e) (tu : Sticks e t u) (tw : Sticks e t w) : u=w := by
    obtain ⟨_,_,only⟩ := mate t ht
    exact (only u ⟨hu,tu⟩).trans (only w ⟨hw,tw⟩).symm
  by_cases eq : a=c
  · subst c
    exact Or.inl ⟨rfl,unique ha hb hd ab cd⟩
  · have ac : Sticks e a c := ⟨eq,v,Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨va,ve⟩,Finset.mem_sdiff.mpr ⟨vc,ve⟩⟩⟩
    have eq' := unique ha hb hc ab ac
    subst c
    exact Or.inr ⟨unique hb ha hd (sticks_symm ab) cd,rfl⟩


/-- Orient the three possible types of path using the chosen ordering of the root points. -/
def orientedNeighborhoodPairs {n : ℕ} (H : Finset (Finset (Fin n))) (e : Finset (Fin n)) (x y z : Fin n) :=
  neighborhoodPairs H e x y ∪ neighborhoodPairs H e x z ∪ neighborhoodPairs H e y z

private def rootRank {n : ℕ} (x y : Fin n) (t : Finset (Fin n)) : ℕ :=
  if x ∈ t then 0 else if y ∈ t then 1 else 2

private theorem oriented_data {n : ℕ} {H : Finset (Finset (Fin n))} {e t u : Finset (Fin n)}
    (linear : ∀ t ∈ H, IsLinearMember H t) (he : e ∈ H) {x y z : Fin n}
    (xe : x ∈ e) (ye : y ∈ e) (ze : z ∈ e) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (pair : (t,u) ∈ orientedNeighborhoodPairs H e x y z) :
    t ∈ touchingTriples H e ∧ u ∈ touchingTriples H e ∧ Sticks e t u ∧ rootRank x y t < rootRank x y u := by
  have other {v : Finset (Fin n)} (hv : v ∈ touchingTriples H e) {a b : Fin n}
      (ae : a ∈ e) (be : b ∈ e) (ab : a ≠ b) (inb : b ∈ v) : a ∉ v := by
    obtain ⟨ve,vH,_⟩ := mem_touchingTriples.mp hv
    exact fun ina ↦ ab (common_point linear he vH ve.symm ae ina be inb)
  rcases Finset.mem_union.mp pair with h|h
  · rcases Finset.mem_union.mp h with h|h
    · obtain ⟨ht,hu,xt,yu,ne,j⟩ := mem_neighborhoodPairs.mp h
      exact ⟨ht,hu,⟨ne,j⟩,by simp [rootRank,xt,yu,other hu xe ye xy yu]⟩
    · obtain ⟨ht,hu,xt,zu,ne,j⟩ := mem_neighborhoodPairs.mp h
      exact ⟨ht,hu,⟨ne,j⟩,by simp [rootRank,xt,other hu xe ze xz zu,other hu ye ze yz zu]⟩
  · obtain ⟨ht,hu,yt,zu,ne,j⟩ := mem_neighborhoodPairs.mp h
    exact ⟨ht,hu,⟨ne,j⟩,by simp [rootRank,yt,other ht xe ye xy yt,other hu xe ze xz zu,other hu ye ze yz zu]⟩

/-- The five exterior paths use disjoint triples of points. -/
theorem high_root_paths_disjoint {H : Finset (Finset (Fin 18))} (free : SevenFourFree H)
    (uniform : ∀ t ∈ H, t.card = 3) (size : H.card = 25) {e : Finset (Fin 18)} (he : e ∈ H)
    {x y z : Fin 18} (xe : x ∈ e) (ye : y ∈ e) (ze : z ∈ e)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (high : degree H x = 5) :
    ((orientedNeighborhoodPairs H e x y z : Finset _) : Set _).PairwiseDisjoint (neighborhoodExterior e) := by
  classical
  have linear := (degree_sequence_18_25 free uniform size).1
  have mate : ∀ t ∈ touchingTriples H e, ∃! u, u ∈ touchingTriples H e ∧ Sticks e t u :=
    (high_triple_neighborhood free uniform size he xe high).2.2.2
  rintro ⟨a,b⟩ hp ⟨c,d⟩ hq ne
  apply Finset.disjoint_left.mpr
  intro v vp vq
  obtain ⟨ha,hb,ab,ord1⟩ := oriented_data linear he xe ye ze xy xz yz hp
  obtain ⟨hc,hd,cd,ord2⟩ := oriented_data linear he xe ye ze xy xz yz hq
  obtain ⟨vab,ve⟩ := Finset.mem_sdiff.mp vp
  obtain ⟨vcd,_⟩ := Finset.mem_sdiff.mp vq
  have result : (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
    rcases Finset.mem_union.mp vab with va|vb <;> rcases Finset.mem_union.mp vcd with vc|vd
    · exact touching_paths_equal mate ha hb hc hd ab cd va vc ve
    · exact Or.symm (touching_paths_equal mate ha hb hd hc ab (sticks_symm cd) va vd ve)
    · rcases touching_paths_equal mate hb ha hc hd (sticks_symm ab) cd vb vc ve with ⟨m,n⟩|⟨m,n⟩
      · exact Or.inr ⟨n,m⟩
      · exact Or.inl ⟨n,m⟩
    · rcases touching_paths_equal mate hb ha hd hc (sticks_symm ab) (sticks_symm cd) vb vd ve with ⟨m,n⟩|⟨m,n⟩
      · exact Or.inl ⟨n,m⟩
      · exact Or.inr ⟨n,m⟩
  rcases result with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ne rfl
  · exact (Nat.lt_asymm ord1 ord2)

theorem five_oriented_neighborhood_paths {H : Finset (Finset (Fin 18))} (free : SevenFourFree H)
    (uniform : ∀ t ∈ H, t.card = 3) (size : H.card = 25) {e : Finset (Fin 18)} (he : e ∈ H)
    {x y z : Fin 18} (root : e={x,y,z}) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (high : degree H x=5) :
    (orientedNeighborhoodPairs H e x y z).card=5 := by
  classical
  obtain ⟨c1,c2,c3⟩ := high_edge_path_counts free uniform size he root xy xz yz high
  have linear := (degree_sequence_18_25 free uniform size).1
  have same {t : Finset (Fin 18)} (ht : t ∈ touchingTriples H e) {a b : Fin 18}
      (ae : a ∈ e) (be : b ∈ e) (at' : a ∈ t) (bt : b ∈ t) : a=b :=
    common_point linear he (mem_touchingTriples.mp ht).2.1 (mem_touchingTriples.mp ht).1.symm ae at' be bt
  have dis1 : Disjoint (neighborhoodPairs H e x y) (neighborhoodPairs H e x z) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨t,u⟩ first second
    obtain ⟨_,hu,_,yu,_,_⟩ := mem_neighborhoodPairs.mp first
    exact yz (same hu (by simp [root]) (by simp [root]) yu (mem_neighborhoodPairs.mp second).2.2.2.1)
  have dis2 : Disjoint (neighborhoodPairs H e x y ∪ neighborhoodPairs H e x z) (neighborhoodPairs H e y z) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨t,u⟩ first second
    obtain ⟨ht,_,yt,_,_,_⟩ := mem_neighborhoodPairs.mp second
    rcases Finset.mem_union.mp first with a|a <;>
      exact xy (same ht (by simp [root]) (by simp [root]) (mem_neighborhoodPairs.mp a).2.2.1 yt)
  rw [orientedNeighborhoodPairs,Finset.card_union_of_disjoint dis2,Finset.card_union_of_disjoint dis1,c1,c2,c3]

/-- Three exterior points of a single oriented path, expressed as a finset. -/
theorem neighborhoodExterior_eq {n : ℕ} {H : Finset (Finset (Fin n))}
    (uniform : ∀ t ∈ H, t.card = 3) (linear : ∀ t ∈ H, IsLinearMember H t)
    {e t u : Finset (Fin n)} (he : e ∈ H) {a b : Fin n} (ae : a ∈ e) (be : b ∈ e)
    (pair : (t,u) ∈ neighborhoodPairs H e a b) :
    ∃ l m r : Fin n, l ≠ m ∧ m ≠ r ∧ l ≠ r ∧
      neighborhoodExterior e (t,u) = {l,m,r} ∧ t={a,l,m} ∧ u={b,m,r} := by
  obtain ⟨l,m,r,le,me,re,lm,mr,lr,ht,hu⟩ := neighborhoodPair_path uniform linear he ae be pair
  refine ⟨l,m,r,lm,mr,lr,?_,ht,hu⟩
  ext v
  simp only [neighborhoodExterior,ht,hu,Finset.mem_sdiff,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
  grind

/-- The five disjoint paths partition all fifteen points outside the root. -/
theorem high_root_paths_cover {H : Finset (Finset (Fin 18))} (free : SevenFourFree H)
    (uniform : ∀ t ∈ H, t.card = 3) (size : H.card = 25) {e : Finset (Fin 18)} (he : e ∈ H)
    {x y z : Fin 18} (root : e={x,y,z}) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (high : degree H x=5) :
    (orientedNeighborhoodPairs H e x y z).biUnion (neighborhoodExterior e) = Finset.univ \ e := by
  classical
  have xe : x ∈ e := by simp [root]
  have ye : y ∈ e := by simp [root]
  have ze : z ∈ e := by simp [root]
  have linear := (degree_sequence_18_25 free uniform size).1
  have three {t u : Finset (Fin 18)} {a b : Fin 18} (ae : a ∈ e) (be : b ∈ e)
      (h : (t,u) ∈ neighborhoodPairs H e a b) : (neighborhoodExterior e (t,u)).card=3 := by
    obtain ⟨l,m,r,lm,mr,lr,h,_,_⟩ := neighborhoodExterior_eq uniform linear he ae be h
    simp [h,lm,mr,lr]
  have three' : ∀ p ∈ orientedNeighborhoodPairs H e x y z, (neighborhoodExterior e p).card=3 := by
    rintro ⟨t,u⟩ h
    rcases Finset.mem_union.mp h with h|h
    · rcases Finset.mem_union.mp h with h|h
      · exact three xe ye h
      · exact three xe ze h
    · exact three ye ze h
  apply Finset.eq_of_subset_of_card_le
  · intro v hv
    obtain ⟨p,_,hv⟩ := Finset.mem_biUnion.mp hv
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(Finset.mem_sdiff.mp hv).2⟩
  · rw [Finset.card_biUnion (high_root_paths_disjoint free uniform size he xe ye ze xy xz yz high),
        Finset.sum_congr rfl three',Finset.card_sdiff_of_subset (Finset.subset_univ e)]
    simp [five_oriented_neighborhood_paths free uniform size he root xy xz yz high,uniform e he]

end Erdos810.TripleIncidence

#assert_no_sorry Erdos810.TripleIncidence.neighborhoodPair_path
#print axioms Erdos810.TripleIncidence.neighborhoodPair_path

#assert_no_sorry Erdos810.TripleIncidence.high_root_paths_disjoint Erdos810.TripleIncidence.five_oriented_neighborhood_paths
#assert_no_sorry Erdos810.TripleIncidence.neighborhoodExterior_eq Erdos810.TripleIncidence.high_root_paths_cover
