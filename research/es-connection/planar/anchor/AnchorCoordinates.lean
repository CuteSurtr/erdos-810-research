import AnchorInput
import ErdosSzekeres.OrientationObstructions
import ErdosSzekeres.OrientationConvexity
import Mathlib.Util.AssertNoSorry
import Mathlib.Data.Fin.VecNotation

namespace OctagonAnchor

open ErdosSzekeres

def point (i : Fin 17) : Point := fun k => (coords i k : ℝ)
noncomputable def W := (Finset.univ : Finset (Fin 17)).image point

theorem orient_cast (i j k : Fin 17) :
    orient (point i) (point j) (point k) = (orient (coords i) (coords j) (coords k) : ℤ) := by
  simp [point,orient]

private theorem distinct_x : ∀ i j : Fin 17, coords i 0 = coords j 0 → i=j := by native_decide
private theorem no_zero : ∀ i j k : Fin 17, i ≠ j → i ≠ k → j ≠ k →
    orient (coords i) (coords j) (coords k) ≠ 0 := by native_decide

theorem injective : Function.Injective point := by
  intro i j eq
  have h : (coords i 0 : ℝ) = (coords j 0 : ℝ) := congrArg (fun v : Point => v 0) eq
  exact distinct_x i j (by exact_mod_cast h)

private theorem real_ne {i j k : Fin 17} (ab : i ≠ j) (ac : i ≠ k) (bc : j ≠ k) :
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

def sign (i j k : Fin 17) := decide (0 < orient (coords i) (coords j) (coords k))
def valid (i j k l : Fin 17) := QuadConvexSigns (sign i j k) (sign i j l) (sign i k l) (sign j k l)
instance (i j k l : Fin 17) : Decidable (valid i j k l) := inferInstanceAs (Decidable (QuadConvexSigns _ _ _ _))

private theorem sign_cast (i j k : Fin 17) :
    decide (0 < orient (point i) (point j) (point k)) = sign i j k := by simp [orient_cast,sign]

theorem convex_four {i j k l : Fin 17} (ij : i<j) (jk : j<k) (kl : k<l) :
    ConvexPosition ({point i,point j,point k,point l} : Finset Point) ↔ valid i j k l := by
  rw [convexPosition_four_iff_signs]
  · simp [valid,sign_cast]
  all_goals apply real_ne <;> omega

def good (s : Finset (Fin 17)) : Prop := ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, ∀ l ∈ s,
  i < j → j < k → k < l → valid i j k l

instance (s : Finset (Fin 17)) : Decidable (good s) := by unfold good;infer_instance

theorem convex_iff_good {s : Finset (Fin 17)} (size : 4 ≤ s.card) :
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

abbrev I := Fin 17

def mask (s : Finset I) : Nat := ∑ i ∈ s, 2 ^ i.val
def smallTable := (include_str "Small table.txt").toUTF8
def label (s : Finset I) := (smallTable[mask s]?).getD 48

def isPolygon (s : Finset I) : Prop := ∀ q ∈ s.powersetCard 4, label q = 51
instance (s : Finset I) : Decidable (isPolygon s) := by unfold isPolygon; infer_instance

private theorem four_controls : ∀ q ∈ (Finset.univ : Finset I).powersetCard 4,
    label q = 51 ↔ good q := by native_decide

theorem polygon_iff {s : Finset I} (size : 4 ≤ s.card) :
    ConvexPosition (s.image point) ↔ isPolygon s := by
  classical
  constructor
  · intro cvx q hq
    obtain ⟨sub,card⟩ := Finset.mem_powersetCard.mp hq
    have valid := (convex_iff_good (by omega : 4 ≤ q.card)).1 (cvx.mono (Finset.image_subset_image sub))
    exact (four_controls q (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,card⟩)).2 valid
  · intro h
    apply Suk.convexPosition_of_four_subsets (by simpa only [Finset.card_image_of_injective _ injective] using size)
    intro q sub card
    obtain ⟨u,us,eq⟩ := Finset.subset_image_iff.mp sub
    have size' : u.card = 4 := by simpa only [← eq, Finset.card_image_of_injective _ injective] using card
    rw [← eq]
    apply (convex_iff_good (by omega)).2
    exact (four_controls u (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,size'⟩)).1
      (h u (Finset.mem_powersetCard.mpr ⟨us,size'⟩))

def indexedTurns (up : Bool) (s : Finset I) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i < j → j < k →
    if up then 0 < orient (coords i) (coords j) (coords k) else orient (coords i) (coords j) (coords k) < 0
instance (u : Bool) (s : Finset I) : Decidable (indexedTurns u s) := by unfold indexedTurns; infer_instance

/-- All increasing-x triples turn in the indicated direction. -/
def Turns (up : Bool) (K : Finset Point) : Prop :=
  ∀ a ∈ K, ∀ b ∈ K, ∀ c ∈ K, a 0 < b 0 → b 0 < c 0 →
    if up then 0 < orient a b c else orient a b c < 0

private theorem x_control : ∀ i j : I, (coords i 0 < coords j 0 ↔ i < j) := by native_decide
theorem x_lt (i j : I) : point i 0 < point j 0 ↔ i < j := by
  change (coords i 0 : ℝ) < (coords j 0 : ℝ) ↔ _
  exact_mod_cast x_control i j

theorem turns_iff_indexed {u : Bool} {s : Finset I} : Turns u (s.image point) ↔ indexedTurns u s := by
  constructor
  · intro h i hi j hj k hk ij jk
    have sign := h _ (Finset.mem_image_of_mem _ hi) _ (Finset.mem_image_of_mem _ hj) _
      (Finset.mem_image_of_mem _ hk) ((x_lt _ _).2 ij) ((x_lt _ _).2 jk)
    rw [orient_cast] at sign
    cases u <;> simp_all
  · rintro h _ ha _ hb _ hc ab bc
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hc
    rw [orient_cast]
    have sign := h i hi j hj k hk ((x_lt _ _).1 ab) ((x_lt _ _).1 bc)
    cases u <;> simp_all

def isChain (up : Bool) (s : Finset I) : Prop :=
  ∀ q ∈ s.powersetCard 3, label q = (if up then 49 else 50)
instance (u : Bool) (s : Finset I) : Decidable (isChain u s) := by unfold isChain; infer_instance

private theorem three_controls : ∀ u : Bool, ∀ q ∈ (Finset.univ : Finset I).powersetCard 3,
    label q = (if u then 49 else 50) ↔ indexedTurns u q := by native_decide

theorem chain_iff {u : Bool} {s : Finset I} : Turns u (s.image point) ↔ isChain u s := by
  rw [turns_iff_indexed]
  constructor
  · intro h q hq
    obtain ⟨sub,card⟩ := Finset.mem_powersetCard.mp hq
    apply (three_controls u q (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,card⟩)).2
    exact fun i hi j hj k hk ij jk => h i (sub hi) j (sub hj) k (sub hk) ij jk
  · intro h i hi j hj k hk ij jk
    let q : Finset I := {i,j,k}
    have sub : q ⊆ s := by simp [q,Finset.insert_subset_iff,hi,hj,hk]
    have card : q.card=3 := by simp [q,Finset.card_insert_of_notMem,ij.ne,jk.ne,(ij.trans jk).ne]
    have checked := (three_controls u q (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,card⟩)).1
      (h q (Finset.mem_powersetCard.mpr ⟨sub,card⟩))
    exact checked i (by simp [q]) j (by simp [q]) k (by simp [q]) ij jk

def gons (k : Nat) : Finset (Finset I) := ((Finset.univ : Finset I).powersetCard k).filter isPolygon
def chains (u : Bool) (k : Nat) : Finset (Finset I) :=
  ((Finset.univ : Finset I).powersetCard k).filter (isChain u)

theorem mem_gons {q : Finset I} {k : Nat} (hk : 4 ≤ k) :
    q ∈ gons k ↔ q.card=k ∧ ConvexPosition (q.image point) := by
  simp only [gons,Finset.mem_filter,Finset.mem_powersetCard,Finset.subset_univ,true_and]
  constructor
  · rintro ⟨sz,cvx⟩; exact ⟨sz,(polygon_iff (by omega)).2 cvx⟩
  · rintro ⟨sz,cvx⟩; exact ⟨sz,(polygon_iff (by omega)).1 cvx⟩

theorem mem_chains {q : Finset I} {k : Nat} {u : Bool} :
    q ∈ chains u k ↔ q.card=k ∧ Turns u (q.image point) := by
  simp only [chains,Finset.mem_filter,Finset.mem_powersetCard,Finset.subset_univ,true_and,chain_iff]

end OctagonAnchor

assert_no_sorry OctagonAnchor.general_position
#print axioms OctagonAnchor.general_position
assert_no_sorry OctagonAnchor.mem_gons
#print axioms OctagonAnchor.mem_gons
assert_no_sorry OctagonAnchor.mem_chains
#print axioms OctagonAnchor.mem_chains

