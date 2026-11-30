import TenPointReduction
import ErdosSzekeres.Suk.FourPoint
import Mathlib.LinearAlgebra.AffineSpace.Basis
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Linarith

namespace TenPointPlane

open ErdosSzekeres TenPointReduction Finset
open scoped BigOperators

/-- Replacing a suitable vertex of a simplex by any specified point preserves
membership in the convex hull for the designated point inside the simplex. -/
theorem basis_replacement {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : AffineBasis ι ℝ Point) {p : Point} (inside : p ∈ convexHull ℝ (Set.range b)) (x : Point) :
    ∃ i : ι, p ∈ convexHull ℝ (Set.range (fun j => if j = i then x else b j)) := by
  classical
  let u := fun j => b.coord j p
  let v := fun j => b.coord j x
  have hp : ∀ j, 0 ≤ u j := by rwa [b.convexHull_eq_nonneg_coord] at inside
  have su : ∑ j, u j = 1 := b.sum_coord_apply_eq_one p
  have sv : ∑ j, v j = 1 := b.sum_coord_apply_eq_one x
  have pos : ∃ j, 0 < v j := by
    by_contra! hn
    have h : ∑ j, v j ≤ 0 := Finset.sum_nonpos fun j _ => hn j
    linarith
  let positive := Finset.univ.filter (fun j => 0 < v j)
  obtain ⟨z,hz⟩ := pos
  have ne : positive.Nonempty := ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩⟩
  obtain ⟨i,hi,least⟩ := positive.exists_min_image (fun j => u j / v j) ne
  have vi : 0 < v i := (Finset.mem_filter.mp hi).2
  let t := u i / v i
  let k := fun j => u j - t*v j
  have ht : 0 ≤ t := div_nonneg (hp i) vi.le
  have ki : k i = 0 := by simp [k,t,vi.ne']
  have nonneg (j : ι) : 0 ≤ k j := by
    dsimp only [k]
    by_cases yes : 0 < v j
    · exact sub_nonneg.mpr ((le_div_iff₀ yes).mp (least j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,yes⟩)))
    · exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_gt yes)).trans (hp j))
  let weights := fun j => k j + if j = i then t else 0
  let points := fun j => if j = i then x else b j
  have ksum : ∑ j, k j = 1-t := by simp only [k,sum_sub_distrib,← mul_sum,su,sv,mul_one]
  have kpos : ∑ j, k j • b j = p - t • x := by
    simp only [k,u,v,sub_smul,mul_smul,sum_sub_distrib,← smul_sum,b.linear_combination_coord_eq_self]
  refine ⟨i,mem_convexHull_of_exists_fintype weights points ?_ ?_ (fun j => ⟨j,rfl⟩) ?_⟩
  · intro j
    apply add_nonneg (nonneg j)
    split_ifs
    exacts [ht,le_refl _]
  · simp [weights,sum_add_distrib,ksum]
  · have term (j : ι) : weights j • points j = k j • b j + if j = i then t • x else 0 := by
      by_cases eq : j = i
      · subst j; simp [weights,points,ki]
      · simp [weights,points,eq]
    simp only [term,sum_add_distrib,kpos]
    simp

/-- A nonconvex finite planar set of size at least four contains a nonconvex quadruple. -/
theorem plane_has_bad_four (W : Finset Point) : hasBadFour ConvexPosition W := by
  intro S _ hs hn
  by_contra! h
  exact hn (Suk.convexPosition_of_four_subsets hs h)

/-- Among five general-position real points a bad quadruple has a companion. -/
theorem plane_five_companion {W : Finset Point} (gp : GeneralPosition W) :
    fiveCompanion ConvexPosition W := by
  classical
  intro F fw f5 Q qf q4 bad
  have witness : ∃ p ∈ Q, p ∈ convexHull ℝ ((Q : Set Point) \ {p}) := by
    by_contra! h
    exact bad ((convexPosition_iff Q).mpr h)
  obtain ⟨p,pq,pin⟩ := witness
  let B := Q.erase p
  have size : B.card = 3 := by simp [B,card_erase_of_mem pq,q4]
  obtain ⟨a,b,c,ab,ac,bc,eq⟩ := Finset.card_eq_three.mp size
  have places : ∀ y ∈ B, y ∈ W := fun y hy => fw (qf (Finset.mem_of_mem_erase hy))
  have triangle : ¬ Collinear ℝ ({a,b,c} : Set Point) :=
    gp a (places a (by simp [eq])) b (places b (by simp [eq])) c (places c (by simp [eq])) ab ac bc
  have indep : AffineIndependent ℝ ![a,b,c] := affineIndependent_iff_not_collinear_set.mpr triangle
  let basis : AffineBasis (Fin 3) ℝ Point :=
    ⟨![a,b,c],indep,indep.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)⟩
  have range_b : Set.range basis = (B : Set Point) := by
    change Set.range ![a,b,c] = (B : Set Point)
    rw [eq]
    ext y
    simp [Matrix.range_cons, Matrix.range_empty,or_comm,or_left_comm]
  have inside : p ∈ convexHull ℝ (Set.range basis) := by
    rw [range_b]
    simpa only [B,Finset.coe_erase] using pin
  obtain ⟨x,xf,xq⟩ := Finset.exists_mem_notMem_of_card_lt_card (show Q.card < F.card by omega)
  obtain ⟨i,rebuilt⟩ := basis_replacement basis inside x
  have memB (j : Fin 3) : basis j ∈ B := by
    change basis j ∈ (B : Set Point)
    rw [← range_b]
    exact ⟨j,rfl⟩
  have inQ (j : Fin 3) : basis j ∈ Q := Finset.mem_of_mem_erase (memB j)
  have notP (j : Fin 3) : basis j ≠ p := (Finset.mem_erase.mp (memB j)).1
  let R := insert x (Q.erase (basis i))
  have xr : x ∈ R := Finset.mem_insert_self _ _
  have xp : x ≠ p := fun e => xq (e ▸ pq)
  have pr : p ∈ R := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨(notP i).symm,pq⟩)
  refine ⟨R,Finset.insert_subset xf ((Finset.erase_subset _ _).trans qf),?_,?_,?_⟩
  · change (insert x (Q.erase _)).card = 4
    rw [card_insert_of_notMem (fun hx => xq (Finset.mem_of_mem_erase hx)),card_erase_of_mem (inQ i),q4]
  · exact fun h => xq (h ▸ xr)
  · intro convex
    apply (convexPosition_iff R).mp convex p pr
    apply convexHull_mono (t := (R : Set Point) \ {p}) _ rebuilt
    rintro y ⟨j,rfl⟩
    by_cases equal : j = i
    · simpa [equal] using (show x ∈ (R : Set Point) \ {p} from ⟨xr,xp⟩)
    · simp only [if_neg equal]
      exact ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => equal (basis.ind.injective h),inQ j⟩),notP j⟩

theorem plane_pair_bound {W : Finset Point} (gp : GeneralPosition W) (large : 7 ≤ W.card)
    (none : ¬ HasConvexNGon (W.card-2) W) {A : Finset Point} (inW : A ⊆ W) (pair : A.card = 2) :
    ∃ D ⊆ W \ A, D.card ≤ 3 ∧ ∀ T, omission ConvexPosition W T → A ⊆ T → T \ A ⊆ D := by
  exact three_partners_per_pair (fun sub cvx => cvx.mono sub) (plane_has_bad_four W)
    (plane_five_companion gp) large none inW pair

end TenPointPlane

assert_no_sorry TenPointPlane.basis_replacement
assert_no_sorry TenPointPlane.plane_has_bad_four
assert_no_sorry TenPointPlane.plane_five_companion
assert_no_sorry TenPointPlane.plane_pair_bound
#print axioms TenPointPlane.basis_replacement
#print axioms TenPointPlane.plane_has_bad_four
#print axioms TenPointPlane.plane_five_companion
#print axioms TenPointPlane.plane_pair_bound

