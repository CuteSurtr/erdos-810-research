import TwoDeletions
import Mathlib.Data.Fin.VecNotation

namespace PlanarTenWitness

open ErdosSzekeres TwoDeletions

def coords : Fin 10 → Fin 2 → ℤ :=
  ![![38,20],![43,27],![44,14],![45,33],![49,30],![50,4],![52,7],![56,11],![57,17],![59,23]]

def point (i : Fin 10) : Point := fun k => (coords i k : ℝ)
noncomputable def W := (Finset.univ : Finset (Fin 10)).image point

theorem orient_cast (i j k : Fin 10) :
    orient (point i) (point j) (point k) = (orient (coords i) (coords j) (coords k) : ℤ) := by
  simp [point,orient]

private theorem distinct_x : ∀ i j : Fin 10, coords i 0 = coords j 0 → i=j := by decide
private theorem no_zero : ∀ i j k : Fin 10, i ≠ j → i ≠ k → j ≠ k →
    orient (coords i) (coords j) (coords k) ≠ 0 := by decide

theorem injective : Function.Injective point := by
  intro i j eq
  have h : (coords i 0 : ℝ) = (coords j 0 : ℝ) := congrArg (fun v : Point => v 0) eq
  exact distinct_x i j (by exact_mod_cast h)

private theorem real_ne {i j k : Fin 10} (ab : i ≠ j) (ac : i ≠ k) (bc : j ≠ k) :
    orient (point i) (point j) (point k) ≠ 0 := by
  rw [orient_cast]
  exact_mod_cast no_zero i j k ab ac bc

theorem general_position : GeneralPosition W := by
  classical
  rintro a ha b hb c hc ab ac bc
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hc
  rw [← orient_eq_zero_iff_collinear]
  exact real_ne (fun h => ab (congrArg point h)) (fun h => ac (congrArg point h)) (fun h => bc (congrArg point h))

def sign (i j k : Fin 10) := decide (0 < orient (coords i) (coords j) (coords k))
def valid (i j k l : Fin 10) := QuadConvexSigns (sign i j k) (sign i j l) (sign i k l) (sign j k l)
instance (i j k l : Fin 10) : Decidable (valid i j k l) := inferInstanceAs (Decidable (QuadConvexSigns _ _ _ _))

private theorem sign_cast (i j k : Fin 10) :
    decide (0 < orient (point i) (point j) (point k)) = sign i j k := by simp [orient_cast,sign]

theorem convex_four {i j k l : Fin 10} (ij : i<j) (jk : j<k) (kl : k<l) :
    ConvexPosition ({point i,point j,point k,point l} : Finset Point) ↔ valid i j k l := by
  rw [convexPosition_four_iff_signs]
  · simp [valid,sign_cast]
  all_goals apply real_ne <;> omega

def good (s : Finset (Fin 10)) : Prop := ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, ∀ l ∈ s,
  i < j → j < k → k < l → valid i j k l

instance (s : Finset (Fin 10)) : Decidable (good s) := by unfold good;infer_instance

theorem convex_iff_good {s : Finset (Fin 10)} (size : 4 ≤ s.card) :
    ConvexPosition (s.image point) ↔ good s := by
  classical
  constructor
  · intro cvx i hi j hj k hk l hl ij jk kl
    apply (convex_four ij jk kl).1 (cvx.mono ?_)
    simp [Finset.insert_subset_iff,Finset.mem_image_of_mem point hi,Finset.mem_image_of_mem point hj,
      Finset.mem_image_of_mem point hk,Finset.mem_image_of_mem point hl]
  · intro h
    apply convexPosition_image_of_increasing_quadruples point injective s size
    intro i hi j hj k hk l hl ij jk kl
    exact (convex_four ij jk kl).2 (h i hi j hj k hk l hl ij jk kl)

private theorem controls :
    (∀ s : Finset (Fin 10), s.card = 8 → ¬ good s) ∧
    (∀ v : Fin 10, ∃ s : Finset (Fin 10), v ∉ s ∧ s.card = 7 ∧ good s) := by native_decide

theorem size : W.card = 10 := by simp [W,Finset.card_image_of_injective _ injective]

theorem avoids_octagon : ¬ HasConvexNGon 8 W := by
  classical
  rintro ⟨Q,qw,sz,cvx⟩
  obtain ⟨s,_,eq⟩ := Finset.subset_image_iff.mp qw
  have card : s.card=8 := by simpa only [← eq,Finset.card_image_of_injective _ injective] using sz
  exact controls.1 s card ((convex_iff_good (by omega)).mp (eq ▸ cvx))

theorem each_erasure {v : Point} (hv : v ∈ W) : HasConvexNGon 7 (W.erase v) := by
  classical
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨s,away,sz,ok⟩ := controls.2 i
  refine ⟨s.image point,?_,(Finset.card_image_of_injective _ injective).trans sz,(convex_iff_good (by omega)).2 ok⟩
  intro y hy
  obtain ⟨j,js,rfl⟩ := Finset.mem_image.mp hy
  exact Finset.mem_erase.mpr ⟨fun eq => away (injective eq ▸ js),Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

theorem minimal_witness : GeneralPosition W ∧ W.card = 10 ∧ ¬ Repairable W ∧ ∀ S ⊂ W, Repairable S := by
  classical
  refine ⟨general_position,size,?_,?_⟩
  · intro yes
    exact avoids_octagon (by simpa [size] using (repair_iff W).mp yes)
  · intro S sub
    obtain ⟨v,vW,out⟩ := Finset.exists_of_ssubset sub
    have erased := Finset.card_erase_of_mem vW
    have nine : (W.erase v).card=9 := by rw [erased,size]
    apply hereditary (W := W.erase v) _ ((repair_iff _).mpr (by simpa [nine] using each_erasure vW))
    intro x hx
    exact Finset.mem_erase.mpr ⟨fun eq => out (eq ▸ hx),(Finset.ssubset_iff_subset_ne.mp sub).1 hx⟩

end PlanarTenWitness

assert_no_sorry PlanarTenWitness.general_position
assert_no_sorry PlanarTenWitness.avoids_octagon
assert_no_sorry PlanarTenWitness.each_erasure
assert_no_sorry PlanarTenWitness.minimal_witness
#print axioms PlanarTenWitness.general_position
#print axioms PlanarTenWitness.avoids_octagon
#print axioms PlanarTenWitness.each_erasure
#print axioms PlanarTenWitness.minimal_witness
