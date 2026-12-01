import PolySupp.Counting

/-!
# Exceptional quadruples are collinear

The equivalence stated in Section 4 of the note: for distinct slopes `a ≠ y` both phase
coefficients of the quadruple `(a, y, c, e)`, `e = y c / a`, vanish if and only if the four palette
points lie on one nonvertical line.  Repeated slopes are allowed.  (For the counts only one
direction, and only three of the points, are needed.)
-/

set_option autoImplicit false

open Finset

namespace PolySupp

variable {F : Type*} [Field F]

/-- **Section 4 of the note**: exceptional means collinear. -/
theorem exceptional_iff_collinear (b : Fˣ → F) (a y c : Fˣ) (hay : a ≠ y) :
    (kap1 b a y c = 0 ∧ kap2 b a y c = 0) ↔
      ∃ u v : F, b a = u * (a : F) + v ∧ b y = u * (y : F) + v ∧ b c = u * (c : F) + v ∧
        b (y * c * a⁻¹) = u * ((y * c * a⁻¹ : Fˣ) : F) + v := by
  have ha := a.ne_zero
  have hy := y.ne_zero
  have hc := c.ne_zero
  have hne : (y : F) - (a : F) ≠ 0 := fun h0 => hay (Units.ext (sub_eq_zero.mp h0).symm)
  have he : ((y * c * a⁻¹ : Fˣ) : F) = (y : F) * c / a := by field_eq
  unfold kap1 kap2
  rw [he]
  generalize b (y * c * a⁻¹) = e
  constructor
  · rintro ⟨hk1, hk2⟩
    have k1 : (c : F) * (b y - b a) + a * (b c - e) = 0 := by
      have : (c : F) * (b y - b a) + a * (b c - e) =
          ((a : F) * c) * ((b y - b a) * ((a⁻¹ : Fˣ) : F) + (b c - e) * ((c⁻¹ : Fˣ) : F)) := by
        field_eq
      rw [this, hk1, mul_zero]
    have k2 : (y : F) * (b a - b c) + a * (e - b y) = 0 := by
      have : (y : F) * (b a - b c) + a * (e - b y) =
          (y : F) * ((b a - b c) + ((a * y⁻¹ : Fˣ) : F) * (e - b y)) := by
        field_eq
      rw [this, hk2, mul_zero]
    refine ⟨(b y - b a) / ((y : F) - a), ((y : F) * b a - a * b y) / ((y : F) - a),
      ?_, ?_, ?_, ?_⟩
    · rw [div_mul_eq_mul_div, ← add_div, eq_div_iff hne]
      ring
    · rw [div_mul_eq_mul_div, ← add_div, eq_div_iff hne]
      ring
    · rw [div_mul_eq_mul_div, ← add_div, eq_div_iff hne]
      linear_combination (-1 : F) * k1 - k2
    · have hden : (a : F) * ((y : F) - a) ≠ 0 := mul_ne_zero ha hne
      have h1 : e = ((b y - b a) * ((y : F) * c) + a * ((y : F) * b a - a * b y)) /
          ((a : F) * ((y : F) - a)) := by
        rw [eq_div_iff hden]
        linear_combination (-(y : F)) * k1 - (a : F) * k2
      have h2 : (b y - b a) / ((y : F) - a) * ((y : F) * c / a) +
          ((y : F) * b a - a * b y) / ((y : F) - a) =
          ((b y - b a) * ((y : F) * c) + a * ((y : F) * b a - a * b y)) /
          ((a : F) * ((y : F) - a)) := by
        generalize (y : F) - (a : F) = t at hne
        field_eq
      rw [h2]
      exact h1
  · rintro ⟨u, v, h1, h2, h3, h4⟩
    rw [h1, h2, h3, h4]
    constructor
    · field_eq
    · field_eq

end PolySupp
