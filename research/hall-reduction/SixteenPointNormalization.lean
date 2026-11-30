import SixteenPointStar
import Mathlib.Data.Fintype.Sum

/-! # Putting the degree classes and a high star in standard position -/

set_option autoImplicit false
namespace Erdos810.TripleIncidence

variable {n : ℕ}

/-- Transport a family along a relabeling of its point set. -/
def relabel (p : Equiv.Perm (Fin n)) (H : Finset (Finset (Fin n))) :=
  H.map (Finset.mapEmbedding p.toEmbedding).toEmbedding

theorem degree_relabel (p : Equiv.Perm (Fin n)) (H : Finset (Finset (Fin n))) (x : Fin n) :
    degree (relabel p H) (p x) = degree H x := by
  unfold degree relabel
  rw [Finset.filter_map,Finset.card_map]
  congr 1
  apply Finset.filter_congr
  intro t _
  change (p x ∈ t.map p.toEmbedding) ↔ x ∈ t
  exact Finset.mem_map' _

theorem free_relabel (p : Equiv.Perm (Fin n)) {H : Finset (Finset (Fin n))}
    (hf : SevenFourFree H) : SevenFourFree (relabel p H) := by
  intro S size
  let R := S.map p.symm.toEmbedding
  have same (t : Finset (Fin n)) : (t.map p.toEmbedding ⊆ S) ↔ t ⊆ R := by
    constructor
    · intro sub x hx
      exact Finset.mem_map.mpr ⟨p x,sub (Finset.mem_map.mpr ⟨x,hx,rfl⟩),p.symm_apply_apply x⟩
    · intro sub x hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨z,hz,eq⟩ := Finset.mem_map.mp (sub hy)
      change p.symm z = y at eq
      change p y ∈ S
      simpa only [← eq,Equiv.apply_symm_apply] using hz
  unfold relabel
  rw [Finset.filter_map,Finset.card_map]
  have eq : H.filter ((fun t ↦ t ⊆ S) ∘ (Finset.mapEmbedding p.toEmbedding).toEmbedding) = H.filter (· ⊆ R) :=
    Finset.filter_congr (fun t _ ↦ same t)
  rw [eq]
  exact hf R (by simpa [R] using size)

variable {H : Finset (Finset (Fin 16))}

private theorem star_high_order (s : SixteenStar H) (count : (degreeClass H 4).card = 9) :
    ∃ h : Fin 9 ≃ degreeClass H 4, (h 0).val = s.center ∧
      ∀ i : Fin 4, (h ⟨i+1,by omega⟩).val = s.high i := by
  classical
  let f (i : Fin 9) := if i.val = 0 then s.center else s.high ⟨(i.val-1)%4,Nat.mod_lt _ (by decide)⟩
  let S := Finset.univ.filter (fun i : Fin 9 ↦ i.val < 5)
  have inj : Set.InjOn f S := by
    intro a ha b hb eq
    have ha := (Finset.mem_filter.mp ha).2
    have hb := (Finset.mem_filter.mp hb).2
    change (if _ then _ else _) = (if _ then _ else _) at eq
    split at eq <;> split at eq
    · apply Fin.ext; omega
    · exact False.elim (s.high_ne_center _ eq.symm)
    · exact False.elim (s.high_ne_center _ eq)
    · have h := congrArg Fin.val (s.high.injective eq)
      simp only at h
      apply Fin.ext; omega
  obtain ⟨h,agrees⟩ := Finset.exists_equiv_extend_of_card_eq (α := Fin 9)
    (by simpa using count.symm) (s := S) (f := f) (by
      rintro v hv
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
      apply mem_degreeClass.mpr
      unfold f
      split <;> first | exact s.center_degree | exact s.high_degree _) inj
  refine ⟨h,by simpa [f] using agrees 0 (by decide),?_⟩
  intro i
  have hmem : (⟨i+1,by omega⟩ : Fin 9) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by change i.val+1<5; omega⟩
  simpa [f,Nat.mod_eq_of_lt i.isLt] using agrees _ hmem

private theorem star_low_order (s : SixteenStar H) (count : (degreeClass H 3).card = 7) :
    ∃ l : Fin 7 ≃ degreeClass H 3, ∀ i : Fin 4, (l ⟨i,by omega⟩).val = s.low i := by
  classical
  let f (i : Fin 7) := s.low ⟨i.val%4,Nat.mod_lt _ (by decide)⟩
  let S := Finset.univ.filter (fun i : Fin 7 ↦ i.val < 4)
  obtain ⟨l,agrees⟩ := Finset.exists_equiv_extend_of_card_eq (α := Fin 7)
    (by simpa using count.symm) (s := S) (f := f) (by
      rintro v hv
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
      exact mem_degreeClass.mpr (s.low_degree _)) (by
      intro a ha b hb eq
      have ha := (Finset.mem_filter.mp ha).2
      have hb := (Finset.mem_filter.mp hb).2
      have h := congrArg Fin.val (s.low.injective eq)
      exact Fin.ext (by simpa only [Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using h))
  refine ⟨l,fun i ↦ ?_⟩
  simpa [f,Nat.mod_eq_of_lt i.isLt] using agrees (⟨i,by omega⟩ : Fin 7)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,i.isLt⟩)

/-- In a standard labeling the nine high points come first, and the four
partners of 0 have labels `1+i` and `9+i` on the four arms. -/
structure SixteenNormal (G : Finset (Finset (Fin 16))) : Prop where
  free : SevenFourFree G
  uniform : ∀ t ∈ G, t.card = 3
  size : G.card = 19
  degrees : ∀ x : Fin 16, degree G x = if x.val < 9 then 4 else 3
  arms : ∀ i : Fin 4, ({0,⟨i+1,by omega⟩,⟨9+i,by omega⟩} : Finset (Fin 16)) ∈ G

theorem exists_sixteen_normal (hf : SevenFourFree H) (uniform : ∀ t ∈ H, t.card = 3)
    (size : H.card = 19) : ∃ G, SixteenNormal G := by
  classical
  obtain ⟨_,degrees,threes,fours⟩ := degree_sequence_16_19 hf uniform size
  obtain ⟨s⟩ := exists_sixteen_star hf uniform size
  obtain ⟨high,hub,hi⟩ := star_high_order s fours
  obtain ⟨low,lo⟩ := star_low_order s threes
  let put (v : Fin 16) : Fin 16 := if h : v.val < 9 then (high ⟨v,h⟩).val else (low ⟨v.val-9,by omega⟩).val
  have dput (v : Fin 16) : degree H (put v) = if v.val < 9 then 4 else 3 := by
    unfold put
    split
    · exact mem_degreeClass.mp (high _).property
    · exact mem_degreeClass.mp (low _).property
  have inj : Function.Injective put := by
    intro a b eq
    have da := dput a
    rw [eq,dput] at da
    unfold put at eq
    split at eq <;> split at eq <;> rename_i ha hb
    · exact Fin.ext (congrArg (fun i : Fin 9 ↦ i.val) (high.injective (Subtype.ext eq)))
    · simp_all
    · simp_all
    · have q := congrArg Fin.val (low.injective (Subtype.ext eq))
      simp only at q
      apply Fin.ext; omega
  let p := Equiv.ofBijective put (Finite.injective_iff_bijective.mp inj)
  have p0 : p 0 = s.center := hub
  have ph (i : Fin 4) : p ⟨i+1,by omega⟩ = s.high i := by
    change put _ = _
    simpa only [put,dif_pos (by change i.val+1<9; omega)] using hi i
  have pl (i : Fin 4) : p ⟨9+i,by omega⟩ = s.low i := by
    change put _ = _
    simpa [put,show ¬9+i.val<9 by omega] using lo i
  let G := relabel p.symm H
  refine ⟨G,free_relabel _ hf,?_,by simpa [G,relabel] using size,?_,?_⟩
  · intro t ht
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp ht
    change (u.map p.symm.toEmbedding).card = 3
    simpa using uniform u hu
  · intro v
    have eq := degree_relabel p.symm H (p v)
    simpa [G,p] using eq.trans (dput v)
  · intro i
    refine Finset.mem_map.mpr ⟨_,s.members i,?_⟩
    change Finset.map p.symm.toEmbedding _ = _
    simp [← p0,← ph i,← pl i]

end Erdos810.TripleIncidence

#assert_no_sorry Erdos810.TripleIncidence.exists_sixteen_normal
