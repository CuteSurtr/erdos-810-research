import PolySupp.Counting

/-!
# The affine quotient energy

`affSet` is the index set which occurs in the fourth moment of the axis block.  Here it is
identified with the affine quotient energy
`#{(g, h, u, v) ∈ A⁴ : σ_g σ_h⁻¹ = σ_u σ_v⁻¹}` of the palette, as in the note.
-/

set_option autoImplicit false

open Finset

namespace PolySupp

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The map `σ_g σ_h⁻¹`, that is, `x ↦ g (x - b h) / h + b g`. -/
def quotMap (b : Fˣ → F) (g h : Fˣ) (x : F) : F :=
  (g : F) * (((h⁻¹ : Fˣ) : F) * (x - b h)) + b g

/-- The affine quotient energy quadruples. -/
def quotEnergy (A : Finset Fˣ) (b : Fˣ → F) : Finset (Fˣ × Fˣ × Fˣ × Fˣ) :=
  univ.filter fun w => w.1 ∈ A ∧ w.2.1 ∈ A ∧ w.2.2.1 ∈ A ∧ w.2.2.2 ∈ A ∧
    ∀ x : F, quotMap b w.1 w.2.1 x = quotMap b w.2.2.1 w.2.2.2 x

omit [Fintype F] [DecidableEq F] in
theorem quotMap_eq_iff (b : Fˣ → F) (g h u v : Fˣ) :
    (∀ x : F, quotMap b g h x = quotMap b u v x) ↔
      v = u * h * g⁻¹ ∧ kap1 b g u h = 0 := by
  have hg := g.ne_zero
  have hh := h.ne_zero
  have hu := u.ne_zero
  have hv := v.ne_zero
  constructor
  · intro H
    have H0 := H 0
    have H1 := H 1
    simp only [quotMap] at H0 H1
    have hs : (g : F) * ((h⁻¹ : Fˣ) : F) = (u : F) * ((v⁻¹ : Fˣ) : F) := by
      linear_combination H1 - H0
    have hv' : v = u * h * g⁻¹ := by
      apply Units.ext
      push_cast at hs ⊢
      calc (v : F) = (v : F) * ((g : F) * (h : F)⁻¹) * ((h : F) * (g : F)⁻¹) := by field_eq
        _ = (v : F) * ((u : F) * (v : F)⁻¹) * ((h : F) * (g : F)⁻¹) := by rw [hs]
        _ = (u : F) * (h : F) * (g : F)⁻¹ := by field_eq
    refine ⟨hv', ?_⟩
    unfold kap1
    rw [← hv']
    push_cast at H0 hs ⊢
    have hs' : (u : F) * (v : F)⁻¹ = (g : F) * (h : F)⁻¹ := hs.symm
    have e : (g : F) * ((b u - b g) * (g : F)⁻¹ + (b h - b v) * (h : F)⁻¹) = 0 := by
      have e1 : (g : F) * ((b u - b g) * (g : F)⁻¹ + (b h - b v) * (h : F)⁻¹) =
          (b u - b g) + (g : F) * (h : F)⁻¹ * (b h - b v) := by
        field_eq
      rw [e1]
      linear_combination (-1 : F) * H0 + (b v) * hs'
    exact (mul_eq_zero.mp e).resolve_left hg
  · rintro ⟨hv', hk⟩ x
    unfold kap1 at hk
    rw [← hv'] at hk
    simp only [quotMap]
    have hs : (u : F) * ((v⁻¹ : Fˣ) : F) = (g : F) * ((h⁻¹ : Fˣ) : F) := by
      rw [hv']
      field_eq
    have e : (b u - b g) + (g : F) * ((h⁻¹ : Fˣ) : F) * (b h - b v) = 0 := by
      have e1 : (b u - b g) + (g : F) * ((h⁻¹ : Fˣ) : F) * (b h - b v) =
          (g : F) * ((b u - b g) * ((g⁻¹ : Fˣ) : F) + (b h - b v) * ((h⁻¹ : Fˣ) : F)) := by
        field_eq
      rw [e1, hk, mul_zero]
    linear_combination (-1 : F) * e - (x - b v) * hs

/-- The quadruples counted by the axis block are the affine quotient energy quadruples. -/
theorem card_quotEnergy (A : Finset Fˣ) (b : Fˣ → F) :
    (quotEnergy A b).card = (affSet A b).card := by
  refine card_nbij' (fun w => (w.1, w.2.2.1, w.2.1)) (fun w => (w.1, w.2.2, w.2.1,
    w.2.1 * w.2.2 * w.1⁻¹)) ?_ ?_ ?_ ?_
  · rintro ⟨g, h, u, v⟩ hw
    obtain ⟨-, h1, h2, h3, h4, h5⟩ := mem_filter.mp (mem_coe.mp hw)
    obtain ⟨hv, hk⟩ := (quotMap_eq_iff b g h u v).mp h5
    refine mem_coe.mpr (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h1, h3, h2, ?_⟩, hk⟩)
    simp only at h4 ⊢
    rw [← hv]
    exact h4
  · rintro ⟨a, y, c⟩ hw
    obtain ⟨hen, hk⟩ := mem_filter.mp (mem_coe.mp hw)
    obtain ⟨-, h1, h2, h3, h4⟩ := mem_filter.mp hen
    refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, h1, h3, h2, h4, ?_⟩)
    exact (quotMap_eq_iff b a c y (y * c * a⁻¹)).mpr ⟨rfl, hk⟩
  · rintro ⟨g, h, u, v⟩ hw
    obtain ⟨-, h1, h2, h3, h4, h5⟩ := mem_filter.mp (mem_coe.mp hw)
    obtain ⟨hv, hk⟩ := (quotMap_eq_iff b g h u v).mp h5
    simp only [← hv]
  · rintro ⟨a, y, c⟩ _
    rfl

/-- **Equation (8) of the note**: the affine quotient energy of a polynomial palette of degree
`D ≥ 2` is at most `(2 D - 1) d²`. -/
theorem card_quotEnergy_le (A : Finset Fˣ) (b : Fˣ → F) (β : Polynomial F)
    (hD : 2 ≤ β.natDegree) (hb : ∀ a ∈ A, b a = β.eval (a : F)) :
    (quotEnergy A b).card ≤ (2 * β.natDegree - 1) * A.card ^ 2 := by
  rw [card_quotEnergy]
  exact card_affSet_le A b β hD hb

end PolySupp
