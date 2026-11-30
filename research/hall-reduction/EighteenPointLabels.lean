import EighteenPointNormalForm

/-! # Canonical labels for the five paths at a high root on eighteen points -/

set_option autoImplicit false
namespace Erdos810.TripleIncidence

abbrev EighteenFamily := Finset (Finset (Fin 18))

def pathPoint (i : Fin 5) (j : Fin 3) : Fin 18 := ⟨3 + 3*i.val + j.val, by omega⟩
def firstAnchor : Fin 5 → Fin 18 := ![0,0,0,0,1]
def secondAnchor : Fin 5 → Fin 18 := ![1,1,2,2,2]
def highRoot : Finset (Fin 18) := {0,1,2}
def firstArm (i : Fin 5) : Finset (Fin 18) := {firstAnchor i,pathPoint i 0,pathPoint i 1}
def secondArm (i : Fin 5) : Finset (Fin 18) := {secondAnchor i,pathPoint i 1,pathPoint i 2}

/-- A high root and the ten prescribed neighbors in a standard labeling. -/
structure EighteenNormal (G : EighteenFamily) : Prop where
  free : SevenFourFree G
  uniform : ∀ t ∈ G, t.card=3
  size : G.card=25
  high : degree G 0=5
  root : highRoot ∈ G
  first : ∀ i, firstArm i ∈ G
  second : ∀ i, secondArm i ∈ G

private theorem ordered_root {H : EighteenFamily} (free : SevenFourFree H) (unif : ∀ t ∈ H, t.card=3)
    (size : H.card=25) : ∃ (e : Finset (Fin 18)) (x y z : Fin 18), e ∈ H ∧
      e={x,y,z} ∧ x≠y ∧ x≠z ∧ y≠z ∧ degree H x=5 := by
  classical
  have profile := degree_sequence_18_25 free unif size
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (degreeClass H 5).card by rw [profile.2.2.2.1]; decide)
  have high := mem_degreeClass.mp hx
  have inc : 0 < (H.filter fun t ↦ x ∈ t).card := by change 0 < degree H x; omega
  obtain ⟨e,he,xe⟩ := Finset.filter_nonempty_iff.mp (Finset.card_pos.mp inc)
  obtain ⟨y,z,yz,rest⟩ := Finset.card_eq_two.mp
    (show (e.erase x).card=2 by rw [Finset.card_erase_of_mem xe,unif e he])
  have ym : y ∈ e.erase x := by simp [rest]
  have zm : z ∈ e.erase x := by simp [rest]
  exact ⟨e,x,y,z,he,by rw [← Finset.insert_erase xe,rest],(Finset.mem_erase.mp ym).1.symm,
    (Finset.mem_erase.mp zm).1.symm,yz,high⟩

/-- Every hypothetical 25-triple family with no four triples on seven points
can be relabeled with the high root at 0,1,2 and the five paths in consecutive blocks. -/
theorem exists_eighteen_normal {H : EighteenFamily} (free : SevenFourFree H)
    (unif : ∀ t ∈ H, t.card=3) (size : H.card=25) : ∃ G, EighteenNormal G := by
  classical
  obtain ⟨e,x,y,z,he,root,xy,xz,yz,high⟩ := ordered_root free unif size
  have xe : x∈e := by simp [root]
  have ye : y∈e := by simp [root]
  have ze : z∈e := by simp [root]
  obtain ⟨c1,c2,c3⟩ := high_edge_path_counts free unif size he root xy xz yz high
  obtain ⟨p0,p1,_,hxy⟩ := Finset.card_eq_two.mp c1
  obtain ⟨p2,p3,_,hxz⟩ := Finset.card_eq_two.mp c2
  obtain ⟨p4,hyz⟩ := Finset.card_eq_one.mp c3
  let paths := ![p0,p1,p2,p3,p4]
  let a := ![x,x,x,x,y]
  let b := ![y,y,z,z,z]
  have pair (i : Fin 5) : paths i ∈ neighborhoodPairs H e (a i) (b i) := by
    fin_cases i <;> simp [paths,a,b,hxy,hxz,hyz]
  have insideA (i : Fin 5) : a i ∈ e := by fin_cases i <;> simp [a,xe,ye]
  have insideB (i : Fin 5) : b i ∈ e := by fin_cases i <;> simp [b,ye,ze]
  have all (u) (hu : u ∈ orientedNeighborhoodPairs H e x y z) : ∃ i, paths i = u := by
    rcases Finset.mem_union.mp hu with h|h
    · rcases Finset.mem_union.mp h with h|h
      · rw [hxy] at h
        rcases Finset.mem_insert.mp h with rfl|h
        · exact ⟨0,rfl⟩
        · obtain rfl := Finset.mem_singleton.mp h; exact ⟨1,rfl⟩
      · rw [hxz] at h
        rcases Finset.mem_insert.mp h with rfl|h
        · exact ⟨2,rfl⟩
        · obtain rfl := Finset.mem_singleton.mp h; exact ⟨3,rfl⟩
    · rw [hyz] at h
      obtain rfl := Finset.mem_singleton.mp h; exact ⟨4,rfl⟩
  have linear := (degree_sequence_18_25 free unif size).1
  have shape (i : Fin 5) := neighborhoodExterior_eq unif linear he (insideA i) (insideB i) (pair i)
  choose l m r _ _ _ exterior ht hu using shape
  let pts (i : Fin 5) := ![l i,m i,r i]
  let roots := ![x,y,z]
  let put (v : Fin 18) := if h : v.val<3 then roots ⟨v.val,h⟩
    else pts ⟨(v.val-3)/3,by omega⟩ ⟨(v.val-3)%3,Nat.mod_lt _ (by decide)⟩
  have po (i : Fin 5) (j : Fin 3) : put (pathPoint i j) = pts i j := by
    have h : ¬ (pathPoint i j).val<3 := by dsimp [pathPoint]; omega
    have hi : ((pathPoint i j).val-3)/3=i.val := by dsimp [pathPoint]; omega
    have hj : ((pathPoint i j).val-3)%3=j.val := by dsimp [pathPoint]; omega
    simp only [put,dif_neg h,hi,hj]
  have onto : Function.Surjective put := by
    intro v
    by_cases ve : v∈e
    · rw [root] at ve
      simp only [Finset.mem_insert,Finset.mem_singleton] at ve
      rcases ve with rfl|rfl|rfl
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
    · have vv : v ∈ (Finset.univ : Finset (Fin 18)) \ e := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,ve⟩
      rw [← high_root_paths_cover free unif size he root xy xz yz high] at vv
      obtain ⟨s,hs,vs⟩ := Finset.mem_biUnion.mp vv
      obtain ⟨i,rfl⟩ := all s hs
      have extEq : neighborhoodExterior e (paths i) = {l i,m i,r i} := exterior i
      rw [extEq] at vs
      simp only [Finset.mem_insert,Finset.mem_singleton] at vs
      rcases vs with eq|eq|eq
      · exact ⟨pathPoint i 0,(po i 0).trans eq.symm⟩
      · exact ⟨pathPoint i 1,(po i 1).trans eq.symm⟩
      · exact ⟨pathPoint i 2,(po i 2).trans eq.symm⟩
  let p := Equiv.ofBijective put onto.bijective_of_finite
  let G := relabel p.symm H
  have p0 : p 0=x := rfl
  have p1 : p 1=y := rfl
  have p2 : p 2=z := rfl
  have pf (i : Fin 5) : p (firstAnchor i)=a i := by fin_cases i <;> rfl
  have ps (i : Fin 5) : p (secondAnchor i)=b i := by fin_cases i <;> rfl
  have path (i : Fin 5) (j : Fin 3) : p (pathPoint i j)=pts i j := po i j
  have member {u : Finset (Fin 18)} (mem : u∈H) {v w z : Fin 18} (eq : u={p v,p w,p z}) :
      ({v,w,z} : Finset (Fin 18))∈G := by
    refine Finset.mem_map.mpr ⟨u,mem,?_⟩
    change u.map p.symm.toEmbedding = _
    rw [eq]; simp
  refine ⟨G,free_relabel _ free,?_,by simpa [G,relabel] using size,?_,member he (by rw [root,p0,p1,p2]),?_,?_⟩
  · intro u h
    obtain ⟨s,hs,rfl⟩ := Finset.mem_map.mp h
    change (s.map p.symm.toEmbedding).card=3
    simpa using unif s hs
  · have q := degree_relabel p.symm H (p 0)
    rw [Equiv.symm_apply_apply] at q
    exact q.trans high
  · intro i
    apply member (mem_touchingTriples.mp (mem_neighborhoodPairs.mp (pair i)).1).2.1
    rw [ht i,pf,path,path]; rfl
  · intro i
    apply member (mem_touchingTriples.mp (mem_neighborhoodPairs.mp (pair i)).2.1).2.1
    rw [hu i,ps,path,path]; rfl

end Erdos810.TripleIncidence

#assert_no_sorry Erdos810.TripleIncidence.exists_eighteen_normal
