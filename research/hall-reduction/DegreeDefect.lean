import CensusDegreeProfile

/-! # Integer degree bounds for (7,4)-free families of triples -/

set_option autoImplicit false

namespace Erdos810.TripleIncidence

variable {n : ℕ} {H : Finset (Finset (Fin n))}

/-- The points of the indicated degree in the triple family. -/
def degreeClass {n : ℕ} (H : Finset (Finset (Fin n))) (d : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun x ↦ degree H x = d)

@[simp] theorem mem_degreeClass {n k : ℕ} {H : Finset (Finset (Fin n))} {x : Fin n} :
    x ∈ degreeClass H k ↔ degree H x = k := by simp [degreeClass]

/-- Sum any function of the degrees by its degree classes. -/
theorem sum_degree_classes (K : Finset ℕ) (range : ∀ x, degree H x ∈ K) (w : ℕ → ℕ) :
    (∑ x, w (degree H x)) = ∑ d ∈ K, (degreeClass H d).card * w d := by
  classical
  simpa [degreeClass] using (Finset.sum_fiberwise_of_maps_to' (s := Finset.univ) (t := K)
    (fun x _ ↦ range x) w).symm

/-- The four consecutive degree classes, with their multiplicities. -/
theorem sum_four_degree_classes {k : ℕ}
    (range : ∀ x, degree H x = k ∨ degree H x = k+1 ∨ degree H x = k+2 ∨ degree H x = k+3)
    (w : ℕ → ℕ) :
    (∑ x, w (degree H x)) = (degreeClass H k).card * w k + (degreeClass H (k+1)).card * w (k+1) +
      (degreeClass H (k+2)).card * w (k+2) + (degreeClass H (k+3)).card * w (k+3) := by
  classical
  rw [sum_degree_classes {k,k+1,k+2,k+3} (fun x ↦ by simpa using range x) w]
  simp [Nat.add_assoc]

/-- Consecutive integers give a supporting line to the square at the integer points. -/
theorem degree_square_lower (k d : ℕ) : (2*k+1)*d ≤ d^2 + k*(k+1) := by
  have aux : ((2 : ℤ)*(k : ℤ)+1)*(d : ℤ) ≤ (d : ℤ)^2 + (k : ℤ)*((k : ℤ)+1) := by
    rcases le_or_gt (d : ℤ) (k : ℤ) with h | h
    · nlinarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ (k : ℤ)+1-d by omega)]
    · nlinarith only [mul_nonneg (show 0 ≤ (d : ℤ)-k by omega) (show 0 ≤ (d : ℤ)-(k+1) by omega)]
  exact_mod_cast aux

/-- The excess of a squared degree above the line through the two values at k and k+1. -/
def degreeDefect (k d : ℕ) : ℕ := d^2 + k*(k+1) - (2*k+1)*d

theorem degreeDefect_add (k d : ℕ) :
    degreeDefect k d + (2*k+1)*d = d^2 + k*(k+1) :=
  Nat.sub_add_cancel (degree_square_lower k d)

/-- Every member contributes three point incidences. -/
theorem sum_degrees_eq_three_mul (uniform : ∀ t ∈ H, t.card = 3) :
    (∑ x, degree H x) = 3*H.card := by
  rw [sum_degrees]
  simpa [Finset.univ_inter, Nat.mul_comm] using Finset.sum_const_nat uniform

/-- A cap on each triple's degree sum bounds the second moment of the point degrees. -/
theorem sum_squared_degrees_le_of_cap {D : ℕ}
    (cap : ∀ t ∈ H, (∑ x ∈ t, degree H x) ≤ D) :
    (∑ x, degree H x ^ 2) ≤ H.card*D := by
  calc
    _ = ∑ t ∈ H, ∑ x ∈ t, degree H x := by
      simpa only [pow_two] using sum_incidence_weights H (degree H)
    _ ≤ ∑ _t ∈ H, D := Finset.sum_le_sum cap
    _ = _ := by simp

/-- Accumulating the degree excess expresses the integer correction to the second moment. -/
theorem sum_degreeDefect (k : ℕ) (uniform : ∀ t ∈ H, t.card = 3) :
    (∑ x, degreeDefect k (degree H x)) + (2*k+1)*(3*H.card) =
      (∑ x, degree H x ^ 2) + n*(k*(k+1)) := by
  rw [← sum_degrees_eq_three_mul uniform, Finset.mul_sum, ← Finset.sum_add_distrib]
  simp_rw [degreeDefect_add]
  simp [Finset.sum_add_distrib]

/-- The integer correction to the incidence bound holds for every choice of k. -/
theorem sevenFourNumber_integer_incidence (n k : ℕ) (hn : 12 ≤ n) :
    (2*k+1)*(3*Erdos810.sevenFourNumber n) ≤
      Erdos810.sevenFourNumber n*(1+2*n/3) + n*(k*(k+1)) := by
  obtain ⟨H, hc, uniform, hf⟩ := exists_extremal_sevenFourNumber n
  have total := sum_degreeDefect k uniform
  have upper := sum_squared_degrees_le_of_cap fun t ht ↦ degree_sum_on_triple hn uniform hf ht
  rw [← hc]
  omega

end Erdos810.TripleIncidence

#assert_no_sorry Erdos810.TripleIncidence.sevenFourNumber_integer_incidence
