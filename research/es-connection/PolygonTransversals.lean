import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.NormNum
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.Ring

/-! Finite deductions for polygon hitting sets. The geometric deletion lemma
from the 18 November ES record is an explicit hypothesis wherever used. -/

namespace PolygonTransversals

variable {α : Type*}

def Has (P : Finset α → Prop) (k : ℕ) (S : Finset α) : Prop :=
  ∃ Q ⊆ S, Q.card = k ∧ P Q

theorem has_mono {P : Finset α → Prop} {k : ℕ} {S T : Finset α}
    (h : S ⊆ T) : Has P k S → Has P k T := by
  rintro ⟨Q, hQ, hc, hp⟩
  exact ⟨Q, hQ.trans h, hc, hp⟩

variable [DecidableEq α]

/-- Lemma I from THEORY_1118, with convexity replaced by a predicate. -/
def LocalDeletion (P : Finset α → Prop) : Prop :=
  ∀ (k : ℕ) (S : Finset α), 6 ≤ k → S.card = k + 1 → ¬ Has P k S →
    ∃ v ∈ S, ¬ Has P (k - 1) (S.erase v)

theorem transversal_bound {P : Finset α → Prop} (step : LocalDeletion P)
    {n : ℕ} {W : Finset α} (hn : 6 ≤ n) (hsize : n + 1 ≤ W.card)
    (hnone : ¬ Has P n W) :
    ∃ D ⊆ W, D.card = W.card - n ∧ ¬ Has P (n - 1) (W \ D) := by
  obtain ⟨S, hS, hs⟩ := Finset.exists_subset_card_eq hsize
  obtain ⟨v, hv, h⟩ := step n S hn hs (fun x => hnone (has_mono hS x))
  have ht : S.erase v ⊆ W := (Finset.erase_subset v S).trans hS
  have hc : (S.erase v).card = n := by rw [Finset.card_erase_of_mem hv, hs]; omega
  refine ⟨W \ S.erase v, Finset.sdiff_subset, ?_, ?_⟩
  · rw [Finset.card_sdiff_of_subset ht, hc]
  · rwa [Finset.sdiff_sdiff_eq_self ht]

/-- Iterate the local deletion step down to a six-point obstruction. -/
theorem six_core {P : Finset α → Prop} (step : LocalDeletion P) (t : ℕ)
    {S : Finset α} (hc : S.card = 6 + t) (hn : ¬ Has P (5 + t) S) :
    ∃ C ⊆ S, C.card = 6 ∧ ¬ Has P 5 C := by
  induction t generalizing S with
  | zero => exact ⟨S, Finset.Subset.rfl, by simpa using hc, by simpa using hn⟩
  | succ t ih =>
    have hn' : ¬ Has P (6 + t) S := by rwa [show 6 + t = 5 + (t + 1) by omega]
    obtain ⟨v, hv, h⟩ := step (6 + t) S (by omega) (by omega) hn'
    have hs : (S.erase v).card = 6 + t := by rw [Finset.card_erase_of_mem hv]; omega
    rw [show 6 + t - 1 = 5 + t by omega] at h
    obtain ⟨C, hC, hsize, hbad⟩ := ih hs h
    exact ⟨C, hC.trans (Finset.erase_subset v S), hsize, hbad⟩

/-- Soundness of an explicit six-point certificate only needs heredity. -/
theorem six_core_blocks {P : Finset α → Prop}
    (hered : ∀ {A B : Finset α}, A ⊆ B → P B → P A) {C S : Finset α}
    (hCS : C ⊆ S) (hc : C.card = 6) (hbad : ¬ Has P 5 C) {k : ℕ}
    (hs : S.card = k + 1) : ¬ Has P k S := by
  rintro ⟨Q, hQ, hq, hp⟩
  have hdiff := Finset.card_le_card
    (Finset.sdiff_subset_sdiff hCS (show Q ⊆ Q from Finset.Subset.rfl))
  rw [Finset.card_sdiff_of_subset hQ, hs, hq] at hdiff
  have hsum := Finset.card_sdiff_add_card_inter C Q
  have hlarge : 5 ≤ (C ∩ Q).card := by omega
  obtain ⟨A, hA, ha⟩ := Finset.exists_subset_card_eq hlarge
  exact hbad ⟨A, hA.trans Finset.inter_subset_left, ha,
    hered (hA.trans Finset.inter_subset_right) hp⟩

/-- Every point outside the same six-element set completes a prescribed prefix. -/
theorem six_exceptions {P : Finset α → Prop} (step : LocalDeletion P)
    (hered : ∀ {A B : Finset α}, A ⊆ B → P B → P A) {R : Finset α} {n : ℕ}
    (hn : 6 ≤ n) (hs : R.card = n + 1) (hbad : ¬ Has P n R) :
    ∃ C ⊆ R, C.card = 6 ∧ ∀ v ∈ R, v ∉ C → ¬ Has P (n - 1) (R.erase v) := by
  have h' : ¬ Has P (5 + (n - 5)) R := by rwa [show 5 + (n - 5) = n by omega]
  obtain ⟨C, hCR, hc, hb⟩ := six_core step (n - 5) (S := R) (by omega) h'
  refine ⟨C, hCR, hc, ?_⟩
  intro v hv hvc
  apply six_core_blocks hered (C := C) _ hc hb
  · rw [Finset.card_erase_of_mem hv]; omega
  · intro x hx
    exact Finset.mem_erase.mpr ⟨fun he => hvc (he ▸ hx), hCR hx⟩

omit [DecidableEq α] in
/-- Each outside omission has two core neighbors; a core vertex has at most four
outside neighbors. The geometric derivation of the degree bounds is in the note. -/
theorem outside_bound {A B : Finset α} (r : α → α → Prop) [DecidableRel r]
    (hc : A.card = 6)
    (hout : ∀ x ∈ B, 2 ≤ (A.bipartiteAbove r x).card)
    (hin : ∀ a ∈ A, (B.bipartiteBelow r a).card ≤ 4) : B.card ≤ 12 := by
  have h : B.card • (2 : ℕ) ≤ A.card • (4 : ℕ) :=
    Finset.card_nsmul_le_card_nsmul r hout hin
  have hn : B.card * 2 ≤ 24 := by simpa [nsmul_eq_mul, hc] using h
  omega

/-- Determinant for the two raised points of the explicit parabola family.
The three offsets are the differences from y = 2x². -/
theorem lifted_det (i j k u v w : ℤ) :
    (j-i) * ((2*k^2+w) - (2*j^2+v)) - (k-j) * ((2*j^2+v) - (2*i^2+u)) =
    (k-i) * (2*(j-i)*(k-j)-v) + (k-j)*u + (j-i)*w := by ring

/-! ## Sharpness of the six exceptional indices in the raised-parabola example -/

def liftOffset (i : ℤ) : ℤ := if i = 1 ∨ i = 4 then 3 else 0

def liftedHeight (i : ℤ) : ℤ := 2*i^2 + liftOffset i

def liftedTurn (i j k : ℤ) : ℤ :=
  (j-i) * (liftedHeight k - liftedHeight j) - (k-j) * (liftedHeight j - liftedHeight i)

def exceptionalTriple (i j k : ℤ) : Prop :=
  (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 3 ∧ j = 4 ∧ k = 5)

private theorem offset_bounds (i : ℤ) : 0 ≤ liftOffset i ∧ liftOffset i ≤ 3 := by
  unfold liftOffset
  split <;> decide

private theorem turn_formula (i j k : ℤ) :
    liftedTurn i j k =
      (k-i) * (2*((j-i)*(k-j))-liftOffset j) + (k-j)*liftOffset i + (j-i)*liftOffset k := by
  simpa only [liftedTurn, liftedHeight, mul_assoc] using
    lifted_det i j k (liftOffset i) (liftOffset j) (liftOffset k)

private theorem turn_positive_of_gap {i j k : ℤ} (ij : i < j) (jk : j < k)
    (gap : liftOffset j < 2*((j-i)*(k-j))) : 0 < liftedTurn i j k := by
  rw [turn_formula]
  have main := mul_pos (show 0 < k-i by omega)
    (show 0 < 2*((j-i)*(k-j))-liftOffset j by omega)
  have left := mul_nonneg (show 0 ≤ k-j by omega) (offset_bounds i).1
  have right := mul_nonneg (show 0 ≤ j-i by omega) (offset_bounds k).1
  omega

/-- Exactly the two exceptional triples turn clockwise. Each other ordered triple
turns strictly counterclockwise, so every finite initial segment is in general position. -/
theorem lifted_turn_sign {i j k : ℤ} (ij : i < j) (jk : j < k) :
    (exceptionalTriple i j k → liftedTurn i j k = -2) ∧
    (¬ exceptionalTriple i j k → 0 < liftedTurn i j k) := by
  constructor
  · rintro (⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩) <;> norm_num [liftedTurn, liftedHeight, liftOffset]
  · intro ordinary
    apply turn_positive_of_gap ij jk
    by_cases high : j = 1 ∨ j = 4
    · have apart : 2 ≤ j-i ∨ 2 ≤ k-j := by
        unfold exceptionalTriple at ordinary
        omega
      have product : 2 ≤ (j-i)*(k-j) := by
        rcases apart with left | right
        · calc
            2 ≤ (j-i)*1 := by omega
            _ ≤ _ := mul_le_mul_of_nonneg_left (by omega) (by omega)
        · calc
            2 ≤ 1*(k-j) := by omega
            _ ≤ _ := mul_le_mul_of_nonneg_right (by omega) (by omega)
      have := (offset_bounds j).2
      omega
    · rw [liftOffset, if_neg high]
      have := mul_pos (show 0 < j-i by omega) (show 0 < k-j by omega)
      omega

theorem lifted_general_position {i j k : ℤ} (ij : i < j) (jk : j < k) : liftedTurn i j k ≠ 0 := by
  by_cases ex : exceptionalTriple i j k
  · have := (lifted_turn_sign ij jk).1 ex
    omega
  · have := (lifted_turn_sign ij jk).2 ex
    omega

/-- A cup in the lifted configuration is an increasing-x subset whose triples turn left. -/
def liftedCup (S : Finset ℤ) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i < j → j < k → 0 < liftedTurn i j k

theorem liftedCup_iff (S : Finset ℤ) :
    liftedCup S ↔ ¬ ({0,1,2} : Finset ℤ) ⊆ S ∧ ¬ ({3,4,5} : Finset ℤ) ⊆ S := by
  constructor
  · intro h
    constructor
    · intro h012
      have pos := h 0 (h012 (by decide)) 1 (h012 (by decide)) 2 (h012 (by decide))
        (by decide) (by decide)
      have neg := (lifted_turn_sign (i := 0) (j := 1) (k := 2) (by decide) (by decide)).1
        (Or.inl ⟨rfl,rfl,rfl⟩)
      omega
    · intro h345
      have pos := h 3 (h345 (by decide)) 4 (h345 (by decide)) 5 (h345 (by decide))
        (by decide) (by decide)
      have neg := (lifted_turn_sign (i := 3) (j := 4) (k := 5) (by decide) (by decide)).1
        (Or.inr ⟨rfl,rfl,rfl⟩)
      omega
  · rintro ⟨left,right⟩ i hi j hj k hk ij jk
    apply (lifted_turn_sign ij jk).2
    rintro (⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩)
    · exact left (by simp [Finset.insert_subset_iff, hi, hj, hk])
    · exact right (by simp [Finset.insert_subset_iff, hi, hj, hk])

/-- A cup omits at least two points as soon as the ground set contains both exceptional triples. -/
theorem two_omissions_of_liftedCup {S V : Finset ℤ} (cup : liftedCup S) (inside : S ⊆ V)
    (first : ({0,1,2} : Finset ℤ) ⊆ V) (second : ({3,4,5} : Finset ℤ) ⊆ V) :
    S.card + 2 ≤ V.card := by
  obtain ⟨a,ha,outA⟩ := Finset.not_subset.mp ((liftedCup_iff S).1 cup).1
  obtain ⟨b,hb,outB⟩ := Finset.not_subset.mp ((liftedCup_iff S).1 cup).2
  have distinct : a ≠ b := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    omega
  have sub : ({a,b} : Finset ℤ) ⊆ V \ S := by
    simp [Finset.insert_subset_iff, first ha, second hb, outA, outB]
  have count := Finset.card_le_card sub
  rw [Finset.card_sdiff_of_subset inside] at count
  have small := Finset.card_le_card inside
  simp [distinct] at count
  omega

/-- Every choice of one omitted index from each triple yields a largest cup. -/
theorem largest_liftedCup {V : Finset ℤ} (first : ({0,1,2} : Finset ℤ) ⊆ V)
    (second : ({3,4,5} : Finset ℤ) ⊆ V) {a b : ℤ}
    (ha : a ∈ ({0,1,2} : Finset ℤ)) (hb : b ∈ ({3,4,5} : Finset ℤ)) :
    liftedCup (V \ {a,b}) ∧ (V \ {a,b}).card + 2 = V.card ∧
    ∀ S ⊆ V, liftedCup S → S.card ≤ (V \ {a,b}).card := by
  have distinct : a ≠ b := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    omega
  have sub : ({a,b} : Finset ℤ) ⊆ V := by simp [Finset.insert_subset_iff, first ha, second hb]
  have size := Finset.card_sdiff_add_card_eq_card sub
  simp [distinct] at size
  refine ⟨(liftedCup_iff _).2 ⟨fun bad ↦ ?_,fun bad ↦ ?_⟩, size, ?_⟩
  · exact (Finset.mem_sdiff.mp (bad ha)).2 (by simp)
  · exact (Finset.mem_sdiff.mp (bad hb)).2 (by simp)
  · intro S inside cup
    have := two_omissions_of_liftedCup cup inside first second
    omega

end PolygonTransversals
