import PolySupp.Blocks

/-!
# Fourth moments of the Fourier blocks

The fourth moment of a nonzero product block is a sum of complete exponential sums
`∑ r ≠ 0, ψ (α r + γ / r)` over the multiplicative quadruples of `A`; that of the axis block is
counted exactly by the affine quotient energy.  The only analytic input is a bound `W` for the
Kloosterman sums with two nonzero coefficients; it enters as an explicit hypothesis.
-/

set_option autoImplicit false

open Finset
open scoped ComplexConjugate

namespace PolySupp

/-- Closes an identity between coerced units of a field by clearing denominators. -/
macro "field_eq" : tactic =>
  `(tactic| first
    | (push_cast; done)
    | (push_cast; rfl)
    | (push_cast; ring1)
    | (push_cast; field_simp; done)
    | (push_cast; field_simp; ring1))

/-- Closes an identity between units of a field by clearing denominators. -/
macro "unit_eq" : tactic => `(tactic| (apply Units.ext; field_eq))

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The complete exponential sum `∑ ψ (α r + γ / r)` over nonzero `r`. -/
noncomputable def kl (ψ : AddChar F ℂ) (α γ : F) : ℂ :=
  ∑ r : Fˣ, ψ (α * (r : F) + γ * ((r⁻¹ : Fˣ) : F))

/-- `W` bounds all Kloosterman sums of the character `ψ` with two nonzero coefficients. -/
def KloostermanBound (ψ : AddChar F ℂ) (W : ℝ) : Prop :=
  ∀ α γ : F, α ≠ 0 → γ ≠ 0 → ‖kl ψ α γ‖ ≤ W

theorem kl_norm_le_card (ψ : AddChar F ℂ) (α γ : F) : ‖kl ψ α γ‖ ≤ (Fintype.card F : ℝ) := by
  unfold kl
  refine (norm_sum_le _ _).trans ?_
  simp only [AddChar.norm_apply, sum_const, nsmul_eq_mul, mul_one]
  rw [card_univ]
  exact_mod_cast Fintype.card_le_of_injective (fun u : Fˣ => (u : F)) fun _ _ h => Units.ext h

/-- A complete sum with one zero and one nonzero coefficient is `-1`; hence a bound `W ≥ 1` for
the Kloosterman sums bounds every sum with a nonzero coefficient. -/
theorem kl_norm_le {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) {W : ℝ} (hK : KloostermanBound ψ W)
    (hW : 1 ≤ W) {α γ : F} (h : ¬(α = 0 ∧ γ = 0)) : ‖kl ψ α γ‖ ≤ W := by
  by_cases hα : α = 0
  · have hγ : γ ≠ 0 := fun h0 => h ⟨hα, h0⟩
    have e : kl ψ α γ = -1 := by
      have h1 : kl ψ α γ = ∑ r : Fˣ, ψ ((r : F) * γ) := by
        unfold kl
        rw [← Equiv.sum_comp (Equiv.inv Fˣ) (fun r : Fˣ => ψ ((r : F) * γ))]
        refine sum_congr rfl fun r _ => ?_
        rw [hα, zero_mul, zero_add, mul_comm, Equiv.inv_apply]
      rw [h1, sum_char_units hψ, if_neg hγ, zero_sub]
    rw [e, norm_neg, norm_one]
    exact hW
  · by_cases hγ : γ = 0
    · have e : kl ψ α γ = -1 := by
        have h1 : kl ψ α γ = ∑ r : Fˣ, ψ ((r : F) * α) := by
          unfold kl
          refine sum_congr rfl fun r _ => ?_
          rw [hγ, zero_mul, add_zero, mul_comm]
        rw [h1, sum_char_units hψ, if_neg hα, zero_sub]
      rw [e, norm_neg, norm_one]
      exact hW
    · exact hK α γ hα hγ

/-- The first phase coefficient of a multiplicative quadruple `(x, y, z, y z / x)`. -/
def kap1 (b : Fˣ → F) (x y z : Fˣ) : F :=
  (b y - b x) * ((x⁻¹ : Fˣ) : F) + (b z - b (y * z * x⁻¹)) * ((z⁻¹ : Fˣ) : F)

/-- The second phase coefficient (without the factor `t`). -/
def kap2 (b : Fˣ → F) (x y z : Fˣ) : F :=
  (b x - b z) + ((x * y⁻¹ : Fˣ) : F) * (b (y * z * x⁻¹) - b y)

/-- The multiplicative quadruples of `A`, written as `(x, y, z)` with fourth entry `y z / x`. -/
def energySet (A : Finset Fˣ) : Finset (Fˣ × Fˣ × Fˣ) :=
  univ.filter fun w => w.1 ∈ A ∧ w.2.1 ∈ A ∧ w.2.2 ∈ A ∧ w.2.1 * w.2.2 * w.1⁻¹ ∈ A

/-- The quadruples on which the first phase coefficient vanishes.  They are the affine quotient
energy quadruples: `σ_x σ_z⁻¹ = σ_y σ_e⁻¹` with `e = y z / x`. -/
def affSet (A : Finset Fˣ) (b : Fˣ → F) : Finset (Fˣ × Fˣ × Fˣ) :=
  (energySet A).filter fun w => kap1 b w.1 w.2.1 w.2.2 = 0

/-- The exceptional quadruples: both phase coefficients vanish. -/
def excSet (A : Finset Fˣ) (b : Fˣ → F) : Finset (Fˣ × Fˣ × Fˣ) :=
  (energySet A).filter fun w => kap1 b w.1 w.2.1 w.2.2 = 0 ∧ kap2 b w.1 w.2.1 w.2.2 = 0

theorem excSet_subset_affSet (A : Finset Fˣ) (b : Fˣ → F) : excSet A b ⊆ affSet A b := by
  intro w hw
  obtain ⟨h1, h2, -⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨h1, h2⟩

theorem card_energySet_le (A : Finset Fˣ) : (energySet A).card ≤ A.card ^ 3 := by
  have hsub : energySet A ⊆ A ×ˢ A ×ˢ A := by
    intro w hw
    obtain ⟨-, h1, h2, h3, -⟩ := mem_filter.mp hw
    exact mem_product.mpr ⟨h1, mem_product.mpr ⟨h2, h3⟩⟩
  refine (card_le_card hsub).trans (le_of_eq ?_)
  rw [card_product, card_product]
  ring

theorem sum_energySet (A : Finset Fˣ) (f : Fˣ → Fˣ → Fˣ → ℂ) :
    ∑ w ∈ energySet A, f w.1 w.2.1 w.2.2 =
      ∑ a : Fˣ, ∑ y : Fˣ, ∑ c : Fˣ,
        if a ∈ A ∧ y ∈ A ∧ c ∈ A ∧ y * c * a⁻¹ ∈ A then f a y c else 0 := by
  unfold energySet
  rw [sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  exact Fintype.sum_prod_type (fun z : Fˣ × Fˣ =>
    if a ∈ A ∧ z.1 ∈ A ∧ z.2 ∈ A ∧ z.1 * z.2 * a⁻¹ ∈ A then f a z.1 z.2 else 0)

/-- The sum of the squared Gram entries as a fourfold sum. -/
theorem gram_moment {I J : Type*} [Fintype I] [Fintype J] (M : I → J → ℂ) :
    ((∑ j, ∑ k, ‖∑ i, M i j * conj (M i k)‖ ^ 2 : ℝ) : ℂ) =
      ∑ i, ∑ j, ∑ l, ∑ k, M i j * conj (M i k) * (conj (M l j) * M l k) := by
  push_cast
  calc ∑ j, ∑ k, (‖∑ i, M i j * conj (M i k)‖ : ℂ) ^ 2
      = ∑ j, ∑ k, ∑ i, ∑ l, M i j * conj (M i k) * (conj (M l j) * M l k) := by
        refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
        rw [← Complex.mul_conj', map_sum, sum_mul_sum]
        refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
        rw [map_mul, Complex.conj_conj]
    _ = ∑ j, ∑ i, ∑ k, ∑ l, M i j * conj (M i k) * (conj (M l j) * M l k) :=
        sum_congr rfl fun j _ => sum_comm
    _ = ∑ j, ∑ i, ∑ l, ∑ k, M i j * conj (M i k) * (conj (M l j) * M l k) :=
        sum_congr rfl fun j _ => sum_congr rfl fun i _ => sum_comm
    _ = _ := sum_comm

omit [Fintype F] in
theorem blockM_apply (ψ : AddChar F ℂ) (A : Finset Fˣ) (b : Fˣ → F) {t r s a : Fˣ} {x y : F}
    (h : r * s * t⁻¹ = a) (hx : ((t * r⁻¹ : Fˣ) : F) = x) (hy : ((t * s⁻¹ : Fˣ) : F) = y) :
    blockM ψ A b t r s = if a ∈ A then ψ (b a * (x - y)) else 0 := by
  subst h hx hy
  rfl

omit [Fintype F] in
theorem axisN_apply (ψ : AddChar F ℂ) (A : Finset Fˣ) (b : Fˣ → F) {r s a : Fˣ} {x : F}
    (h : r * s⁻¹ = a) (hx : (s : F) = x) :
    axisN ψ A b r s = if a ∈ A then ψ (-(b a * x)) else 0 := by
  subst h hx
  rfl

/-- The product of the four entries of a product block in the variables `(r, a, y, c)`. -/
theorem block_product (ψ : AddChar F ℂ) (A : Finset Fˣ) (b : Fˣ → F) (t r a y c : Fˣ) :
    blockM ψ A b t r (t * r⁻¹ * a) * conj (blockM ψ A b t r (t * r⁻¹ * c)) *
      (conj (blockM ψ A b t (r * a⁻¹ * y) (t * r⁻¹ * a)) *
        blockM ψ A b t (r * a⁻¹ * y) (t * r⁻¹ * c)) =
    if a ∈ A ∧ y ∈ A ∧ c ∈ A ∧ y * c * a⁻¹ ∈ A then
      ψ (kap1 b a y c * (r : F) + ((t : F) * kap2 b a y c) * ((r⁻¹ : Fˣ) : F)) else 0 := by
  have hr0 : (r : F) ≠ 0 := r.ne_zero
  have ht0 : (t : F) ≠ 0 := t.ne_zero
  have ha0 : (a : F) ≠ 0 := a.ne_zero
  have hy0 : (y : F) ≠ 0 := y.ne_zero
  have hc0 : (c : F) ≠ 0 := c.ne_zero
  have e1 : r * (t * r⁻¹ * a) * t⁻¹ = a := by unit_eq
  have e2 : r * (t * r⁻¹ * c) * t⁻¹ = c := by unit_eq
  have e3 : r * a⁻¹ * y * (t * r⁻¹ * a) * t⁻¹ = y := by unit_eq
  have e4 : r * a⁻¹ * y * (t * r⁻¹ * c) * t⁻¹ = y * c * a⁻¹ := by unit_eq
  have x1 : ((t * r⁻¹ : Fˣ) : F) = (t : F) * (r : F)⁻¹ := by field_eq
  have x2 : ((t * (r * a⁻¹ * y)⁻¹ : Fˣ) : F) = (t : F) * (a : F) * (y : F)⁻¹ * (r : F)⁻¹ := by
    field_eq
  have y1 : ((t * (t * r⁻¹ * a)⁻¹ : Fˣ) : F) = (r : F) * (a : F)⁻¹ := by field_eq
  have y2 : ((t * (t * r⁻¹ * c)⁻¹ : Fˣ) : F) = (r : F) * (c : F)⁻¹ := by field_eq
  rw [blockM_apply ψ A b e1 x1 y1, blockM_apply ψ A b e2 x1 y2, blockM_apply ψ A b e3 x2 y1,
    blockM_apply ψ A b e4 x2 y2]
  by_cases hn : a ∈ A ∧ y ∈ A ∧ c ∈ A ∧ y * c * a⁻¹ ∈ A
  · obtain ⟨ha, hy, hc, he⟩ := hn
    rw [if_pos ha, if_pos hc, if_pos hy, if_pos he, if_pos ⟨ha, hy, hc, he⟩]
    rw [← AddChar.map_neg_eq_conj, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul,
      ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    simp only [kap1, kap2]
    push_cast
    ring
  · rw [if_neg hn]
    by_cases ha : a ∈ A
    · by_cases hy : y ∈ A
      · by_cases hc : c ∈ A
        · have he : y * c * a⁻¹ ∉ A := fun he => hn ⟨ha, hy, hc, he⟩
          rw [if_neg he, mul_zero, mul_zero]
        · rw [if_neg hc, map_zero, mul_zero, zero_mul]
      · rw [if_neg hy, map_zero, zero_mul, mul_zero]
    · rw [if_neg ha, zero_mul, zero_mul]

/-- The fourth moment of a product block as a sum of complete exponential sums. -/
theorem block_moment_eq (ψ : AddChar F ℂ) (A : Finset Fˣ) (b : Fˣ → F) (t : Fˣ) :
    ((∑ j, ∑ k, ‖∑ i, blockM ψ A b t i j * conj (blockM ψ A b t i k)‖ ^ 2 : ℝ) : ℂ) =
      ∑ w ∈ energySet A, kl ψ (kap1 b w.1 w.2.1 w.2.2) ((t : F) * kap2 b w.1 w.2.1 w.2.2) := by
  rw [gram_moment (blockM ψ A b t),
    sum_energySet A (fun a y c => kl ψ (kap1 b a y c) ((t : F) * kap2 b a y c))]
  set M := blockM ψ A b t with hM
  calc ∑ r : Fˣ, ∑ s : Fˣ, ∑ u : Fˣ, ∑ v : Fˣ, M r s * conj (M r v) * (conj (M u s) * M u v)
      = ∑ r : Fˣ, ∑ a : Fˣ, ∑ y : Fˣ, ∑ c : Fˣ,
          M r (t * r⁻¹ * a) * conj (M r (t * r⁻¹ * c)) *
            (conj (M (r * a⁻¹ * y) (t * r⁻¹ * a)) * M (r * a⁻¹ * y) (t * r⁻¹ * c)) := by
        refine sum_congr rfl fun r _ => ?_
        rw [← Equiv.sum_comp (Equiv.mulLeft (t * r⁻¹)) (fun s : Fˣ => ∑ u : Fˣ, ∑ v : Fˣ,
          M r s * conj (M r v) * (conj (M u s) * M u v))]
        refine sum_congr rfl fun a _ => ?_
        rw [← Equiv.sum_comp (Equiv.mulLeft (r * a⁻¹)) (fun u : Fˣ => ∑ v : Fˣ,
          M r (Equiv.mulLeft (t * r⁻¹) a) * conj (M r v) *
            (conj (M u (Equiv.mulLeft (t * r⁻¹) a)) * M u v))]
        refine sum_congr rfl fun y _ => ?_
        rw [← Equiv.sum_comp (Equiv.mulLeft (t * r⁻¹)) (fun v : Fˣ =>
          M r (Equiv.mulLeft (t * r⁻¹) a) * conj (M r v) *
            (conj (M (Equiv.mulLeft (r * a⁻¹) y) (Equiv.mulLeft (t * r⁻¹) a)) *
              M (Equiv.mulLeft (r * a⁻¹) y) v))]
        rfl
    _ = ∑ r : Fˣ, ∑ a : Fˣ, ∑ y : Fˣ, ∑ c : Fˣ,
          (if a ∈ A ∧ y ∈ A ∧ c ∈ A ∧ y * c * a⁻¹ ∈ A then
            ψ (kap1 b a y c * (r : F) + ((t : F) * kap2 b a y c) * ((r⁻¹ : Fˣ) : F)) else 0) := by
        refine sum_congr rfl fun r _ => sum_congr rfl fun a _ => sum_congr rfl fun y _ =>
          sum_congr rfl fun c _ => ?_
        exact block_product ψ A b t r a y c
    _ = ∑ a : Fˣ, ∑ r : Fˣ, ∑ y : Fˣ, ∑ c : Fˣ,
          (if a ∈ A ∧ y ∈ A ∧ c ∈ A ∧ y * c * a⁻¹ ∈ A then
            ψ (kap1 b a y c * (r : F) + ((t : F) * kap2 b a y c) * ((r⁻¹ : Fˣ) : F)) else 0) :=
        sum_comm
    _ = ∑ a : Fˣ, ∑ y : Fˣ, ∑ r : Fˣ, ∑ c : Fˣ,
          (if a ∈ A ∧ y ∈ A ∧ c ∈ A ∧ y * c * a⁻¹ ∈ A then
            ψ (kap1 b a y c * (r : F) + ((t : F) * kap2 b a y c) * ((r⁻¹ : Fˣ) : F)) else 0) :=
        sum_congr rfl fun a _ => sum_comm
    _ = ∑ a : Fˣ, ∑ y : Fˣ, ∑ c : Fˣ, ∑ r : Fˣ,
          (if a ∈ A ∧ y ∈ A ∧ c ∈ A ∧ y * c * a⁻¹ ∈ A then
            ψ (kap1 b a y c * (r : F) + ((t : F) * kap2 b a y c) * ((r⁻¹ : Fˣ) : F)) else 0) :=
        sum_congr rfl fun a _ => sum_congr rfl fun y _ => sum_comm
    _ = _ := by
        refine sum_congr rfl fun a _ => sum_congr rfl fun y _ => sum_congr rfl fun c _ => ?_
        split_ifs
        · rfl
        · rw [sum_const_zero]

/-- **Fourth moment of a product block** (equation (6) of the note). -/
theorem block_moment_le {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) {W : ℝ}
    (hK : KloostermanBound ψ W) (hW : 1 ≤ W) (A : Finset Fˣ) (b : Fˣ → F) (t : Fˣ) :
    ∑ j, ∑ k, ‖∑ i, blockM ψ A b t i j * conj (blockM ψ A b t i k)‖ ^ 2 ≤
      (Fintype.card F : ℝ) * ((excSet A b).card : ℝ) + W * ((energySet A).card : ℝ) := by
  set S : ℝ := ∑ j, ∑ k, ‖∑ i, blockM ψ A b t i j * conj (blockM ψ A b t i k)‖ ^ 2 with hS
  have hS0 : 0 ≤ S := sum_nonneg fun j _ => sum_nonneg fun k _ => by positivity
  have h1 : S = ‖(S : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hS0]
  rw [h1, hS, block_moment_eq]
  refine (norm_sum_le _ _).trans ?_
  have h2 : ∀ w ∈ energySet A,
      ‖kl ψ (kap1 b w.1 w.2.1 w.2.2) ((t : F) * kap2 b w.1 w.2.1 w.2.2)‖ ≤
        (if kap1 b w.1 w.2.1 w.2.2 = 0 ∧ kap2 b w.1 w.2.1 w.2.2 = 0
          then (Fintype.card F : ℝ) else 0) + W := by
    intro w _
    split_ifs with h
    · have := kl_norm_le_card ψ (kap1 b w.1 w.2.1 w.2.2) ((t : F) * kap2 b w.1 w.2.1 w.2.2)
      linarith
    · rw [zero_add]
      refine kl_norm_le hψ hK hW fun h0 => h ⟨h0.1, ?_⟩
      exact (mul_eq_zero.mp h0.2).resolve_left t.ne_zero
  refine (sum_le_sum h2).trans (le_of_eq ?_)
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  unfold excSet
  ring

/-- The product of the four entries of the axis block in the variables `(r, a, y, c)`. -/
theorem axis_product (ψ : AddChar F ℂ) (A : Finset Fˣ) (b : Fˣ → F) (r a y c : Fˣ) :
    axisN ψ A b r (r * a⁻¹) * conj (axisN ψ A b r (r * c⁻¹)) *
      (conj (axisN ψ A b (r * a⁻¹ * y) (r * a⁻¹)) * axisN ψ A b (r * a⁻¹ * y) (r * c⁻¹)) =
    if a ∈ A ∧ y ∈ A ∧ c ∈ A ∧ y * c * a⁻¹ ∈ A then ψ ((r : F) * kap1 b a y c) else 0 := by
  have hr0 : (r : F) ≠ 0 := r.ne_zero
  have ha0 : (a : F) ≠ 0 := a.ne_zero
  have hy0 : (y : F) ≠ 0 := y.ne_zero
  have hc0 : (c : F) ≠ 0 := c.ne_zero
  have e1 : r * (r * a⁻¹)⁻¹ = a := by unit_eq
  have e2 : r * (r * c⁻¹)⁻¹ = c := by unit_eq
  have e3 : r * a⁻¹ * y * (r * a⁻¹)⁻¹ = y := by unit_eq
  have e4 : r * a⁻¹ * y * (r * c⁻¹)⁻¹ = y * c * a⁻¹ := by unit_eq
  have x1 : ((r * a⁻¹ : Fˣ) : F) = (r : F) * (a : F)⁻¹ := by field_eq
  have x2 : ((r * c⁻¹ : Fˣ) : F) = (r : F) * (c : F)⁻¹ := by field_eq
  rw [axisN_apply ψ A b e1 x1, axisN_apply ψ A b e2 x2, axisN_apply ψ A b e3 x1,
    axisN_apply ψ A b e4 x2]
  by_cases hn : a ∈ A ∧ y ∈ A ∧ c ∈ A ∧ y * c * a⁻¹ ∈ A
  · obtain ⟨ha, hy, hc, he⟩ := hn
    rw [if_pos ha, if_pos hc, if_pos hy, if_pos he, if_pos ⟨ha, hy, hc, he⟩]
    rw [← AddChar.map_neg_eq_conj, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul,
      ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    simp only [kap1]
    push_cast
    ring
  · rw [if_neg hn]
    by_cases ha : a ∈ A
    · by_cases hy : y ∈ A
      · by_cases hc : c ∈ A
        · have he : y * c * a⁻¹ ∉ A := fun he => hn ⟨ha, hy, hc, he⟩
          rw [if_neg he, mul_zero, mul_zero]
        · rw [if_neg hc, map_zero, mul_zero, zero_mul]
      · rw [if_neg hy, map_zero, zero_mul, mul_zero]
    · rw [if_neg ha, zero_mul, zero_mul]

/-- The fourth moment of the axis block, exactly. -/
theorem axis_moment_eq {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) (A : Finset Fˣ) (b : Fˣ → F) :
    ∑ j, ∑ k, ‖∑ i, axisN ψ A b i j * conj (axisN ψ A b i k)‖ ^ 2 =
      (Fintype.card F : ℝ) * ((affSet A b).card : ℝ) - ((energySet A).card : ℝ) := by
  have key : ((∑ j, ∑ k, ‖∑ i, axisN ψ A b i j * conj (axisN ψ A b i k)‖ ^ 2 : ℝ) : ℂ) =
      (Fintype.card F : ℂ) * ((affSet A b).card : ℂ) - ((energySet A).card : ℂ) := by
    rw [gram_moment (axisN ψ A b)]
    set M := axisN ψ A b with hM
    calc ∑ r : Fˣ, ∑ s : Fˣ, ∑ u : Fˣ, ∑ v : Fˣ, M r s * conj (M r v) * (conj (M u s) * M u v)
        = ∑ r : Fˣ, ∑ a : Fˣ, ∑ y : Fˣ, ∑ c : Fˣ,
            M r (r * a⁻¹) * conj (M r (r * c⁻¹)) *
              (conj (M (r * a⁻¹ * y) (r * a⁻¹)) * M (r * a⁻¹ * y) (r * c⁻¹)) := by
          refine sum_congr rfl fun r _ => ?_
          rw [← Equiv.sum_comp ((Equiv.inv Fˣ).trans (Equiv.mulLeft r)) (fun s : Fˣ =>
            ∑ u : Fˣ, ∑ v : Fˣ, M r s * conj (M r v) * (conj (M u s) * M u v))]
          refine sum_congr rfl fun a _ => ?_
          rw [← Equiv.sum_comp (Equiv.mulLeft (r * a⁻¹)) (fun u : Fˣ => ∑ v : Fˣ,
            M r ((Equiv.inv Fˣ).trans (Equiv.mulLeft r) a) * conj (M r v) *
              (conj (M u ((Equiv.inv Fˣ).trans (Equiv.mulLeft r) a)) * M u v))]
          refine sum_congr rfl fun y _ => ?_
          rw [← Equiv.sum_comp ((Equiv.inv Fˣ).trans (Equiv.mulLeft r)) (fun v : Fˣ =>
            M r ((Equiv.inv Fˣ).trans (Equiv.mulLeft r) a) * conj (M r v) *
              (conj (M (Equiv.mulLeft (r * a⁻¹) y)
                ((Equiv.inv Fˣ).trans (Equiv.mulLeft r) a)) *
                M (Equiv.mulLeft (r * a⁻¹) y) v))]
          rfl
      _ = ∑ r : Fˣ, ∑ a : Fˣ, ∑ y : Fˣ, ∑ c : Fˣ,
            (if a ∈ A ∧ y ∈ A ∧ c ∈ A ∧ y * c * a⁻¹ ∈ A
              then ψ ((r : F) * kap1 b a y c) else 0) := by
          refine sum_congr rfl fun r _ => sum_congr rfl fun a _ => sum_congr rfl fun y _ =>
            sum_congr rfl fun c _ => ?_
          exact axis_product ψ A b r a y c
      _ = ∑ a : Fˣ, ∑ r : Fˣ, ∑ y : Fˣ, ∑ c : Fˣ,
            (if a ∈ A ∧ y ∈ A ∧ c ∈ A ∧ y * c * a⁻¹ ∈ A
              then ψ ((r : F) * kap1 b a y c) else 0) := sum_comm
      _ = ∑ a : Fˣ, ∑ y : Fˣ, ∑ r : Fˣ, ∑ c : Fˣ,
            (if a ∈ A ∧ y ∈ A ∧ c ∈ A ∧ y * c * a⁻¹ ∈ A
              then ψ ((r : F) * kap1 b a y c) else 0) := sum_congr rfl fun a _ => sum_comm
      _ = ∑ a : Fˣ, ∑ y : Fˣ, ∑ c : Fˣ, ∑ r : Fˣ,
            (if a ∈ A ∧ y ∈ A ∧ c ∈ A ∧ y * c * a⁻¹ ∈ A
              then ψ ((r : F) * kap1 b a y c) else 0) :=
          sum_congr rfl fun a _ => sum_congr rfl fun y _ => sum_comm
      _ = ∑ a : Fˣ, ∑ y : Fˣ, ∑ c : Fˣ,
            (if a ∈ A ∧ y ∈ A ∧ c ∈ A ∧ y * c * a⁻¹ ∈ A
              then ((if kap1 b a y c = 0 then (Fintype.card F : ℂ) else 0) - 1) else 0) := by
          refine sum_congr rfl fun a _ => sum_congr rfl fun y _ => sum_congr rfl fun c _ => ?_
          split_ifs with h h0
          · rw [sum_char_units hψ, if_pos h0]
          · rw [sum_char_units hψ, if_neg h0]
          · rw [sum_const_zero]
      _ = ∑ w ∈ energySet A,
            ((if kap1 b w.1 w.2.1 w.2.2 = 0 then (Fintype.card F : ℂ) else 0) - 1) :=
          (sum_energySet A
            (fun a y c => (if kap1 b a y c = 0 then (Fintype.card F : ℂ) else 0) - 1)).symm
      _ = _ := by
          rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
          unfold affSet
          ring
  exact_mod_cast key

/-- **Fourth moment of the axis block** (equation (9) of the note). -/
theorem axis_moment_le {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) (A : Finset Fˣ) (b : Fˣ → F) :
    ∑ j, ∑ k, ‖∑ i, axisN ψ A b i j * conj (axisN ψ A b i k)‖ ^ 2 ≤
      (Fintype.card F : ℝ) * ((affSet A b).card : ℝ) := by
  rw [axis_moment_eq hψ]
  have : (0 : ℝ) ≤ ((energySet A).card : ℝ) := Nat.cast_nonneg _
  linarith

/-- The form of (9) printed in the note: the factor is `q - 1`. -/
theorem axis_moment_le' {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) (A : Finset Fˣ) (b : Fˣ → F) :
    ∑ j, ∑ k, ‖∑ i, axisN ψ A b i j * conj (axisN ψ A b i k)‖ ^ 2 ≤
      ((Fintype.card F : ℝ) - 1) * ((affSet A b).card : ℝ) := by
  rw [axis_moment_eq hψ]
  have : ((affSet A b).card : ℝ) ≤ ((energySet A).card : ℝ) := by
    exact_mod_cast card_le_card (filter_subset _ _)
  linarith

end PolySupp
