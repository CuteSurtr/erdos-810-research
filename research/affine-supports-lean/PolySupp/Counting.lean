import PolySupp.Moments
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-!
# Counting the degenerate quadruples

* `card_excSet_le`: a bound for the exceptional quadruples of a product block in terms of the
  largest number of palette points on a nonvertical line (arbitrary intercepts);
* `card_affSet_le`: the affine quotient energy for polynomial intercepts of degree `D ≥ 2`.
-/

set_option autoImplicit false

open Finset

namespace PolySupp

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

omit [Fintype F] in
theorem card_roots_units_le (H : Polynomial F) (hH : H ≠ 0) (S : Finset Fˣ) {n : ℕ}
    (hn : H.natDegree ≤ n) : (S.filter fun x : Fˣ => H.eval (x : F) = 0).card ≤ n := by
  have h1 : ((S.filter fun x : Fˣ => H.eval (x : F) = 0).image fun x : Fˣ => (x : F)).card ≤
      H.natDegree := by
    refine Polynomial.card_le_degree_of_subset_roots ?_
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp (mem_val.mp hy)
    exact (Polynomial.mem_roots hH).mpr (mem_filter.mp hx).2
  rw [card_image_of_injective _ (fun _ _ h => Units.ext h)] at h1
  exact h1.trans hn

omit [Fintype F] in
/-- A nonvertical line meets the graph of a polynomial of degree `D ≥ 2` in at most `D` points. -/
theorem card_on_line_le (β : Polynomial F) (hD : 2 ≤ β.natDegree) (A : Finset Fˣ) (u v : F) :
    (A.filter fun a : Fˣ => β.eval (a : F) = u * (a : F) + v).card ≤ β.natDegree := by
  set l : Polynomial F := Polynomial.C u * Polynomial.X + Polynomial.C v with hl
  have hdl : l.natDegree < β.natDegree :=
    lt_of_le_of_lt Polynomial.natDegree_linear_le (by omega)
  have hdeg : (β - l).natDegree = β.natDegree :=
    Polynomial.natDegree_sub_eq_left_of_natDegree_lt hdl
  have hne : β - l ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg
    omega
  have h := card_roots_units_le (β - l) hne A hdeg.le
  refine le_trans (le_of_eq ?_) h
  congr 1
  refine filter_congr fun a _ => ?_
  simp [hl, sub_eq_zero]

/-- **Exceptional triples** (Section 4 of the note), for arbitrary intercepts.  If every nonvertical
line contains at most `L` palette points, at most `(L + 1) d²` quadruples are exceptional. -/
theorem card_excSet_le (A : Finset Fˣ) (b : Fˣ → F) (L : ℕ)
    (hL : ∀ u v : F, (A.filter fun a : Fˣ => b a = u * (a : F) + v).card ≤ L) :
    (excSet A b).card ≤ (L + 1) * A.card ^ 2 := by
  have hmaps : Set.MapsTo (fun w : Fˣ × Fˣ × Fˣ => (w.1, w.2.1))
      ((excSet A b : Finset (Fˣ × Fˣ × Fˣ)) : Set (Fˣ × Fˣ × Fˣ))
      ((A ×ˢ A : Finset (Fˣ × Fˣ)) : Set (Fˣ × Fˣ)) := by
    intro w hw
    obtain ⟨-, h1, h2, -, -⟩ := mem_filter.mp (mem_filter.mp (mem_coe.mp hw)).1
    exact mem_coe.mpr (mem_product.mpr ⟨h1, h2⟩)
  rw [card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ z ∈ A ×ˢ A,
      ((excSet A b).filter fun w => (w.1, w.2.1) = z).card ≤
        (if z.1 = z.2 then A.card else 0) + L := by
    rintro ⟨a, y⟩ _
    show ((excSet A b).filter fun w => (w.1, w.2.1) = (a, y)).card ≤
      (if a = y then A.card else 0) + L
    by_cases hay : a = y
    · rw [if_pos hay]
      refine le_trans ?_ (Nat.le_add_right _ _)
      refine card_le_card_of_injOn (fun w => w.2.2) ?_ ?_
      · intro w hw
        obtain ⟨hw, -⟩ := mem_filter.mp (mem_coe.mp hw)
        obtain ⟨-, -, -, h3, -⟩ := mem_filter.mp (mem_filter.mp hw).1
        exact mem_coe.mpr h3
      · intro w hw w' hw' h
        have e := (mem_filter.mp (mem_coe.mp hw)).2
        have e' := (mem_filter.mp (mem_coe.mp hw')).2
        obtain ⟨w1, w2, w3⟩ := w
        obtain ⟨w1', w2', w3'⟩ := w'
        simp only [Prod.mk.injEq] at e e' h ⊢
        exact ⟨e.1.trans e'.1.symm, e.2.trans e'.2.symm, h⟩
    · rw [if_neg hay, zero_add]
      have hne : (y : F) - (a : F) ≠ 0 := by
        intro h0
        exact hay (Units.ext (sub_eq_zero.mp h0).symm)
      refine le_trans ?_ (hL ((b y - b a) / ((y : F) - a)) (((y : F) * b a - a * b y) / ((y : F) - a)))
      refine card_le_card_of_injOn (fun w => w.2.2) ?_ ?_
      · intro w hw
        obtain ⟨hw, e⟩ := mem_filter.mp (mem_coe.mp hw)
        obtain ⟨hen, hk1, hk2⟩ := mem_filter.mp hw
        obtain ⟨-, -, -, h3, -⟩ := mem_filter.mp hen
        obtain ⟨w1, w2, c⟩ := w
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        refine mem_coe.mpr (mem_filter.mpr ⟨h3, ?_⟩)
        show b c = (b w2 - b w1) / ((w2 : F) - (w1 : F)) * (c : F) +
          ((w2 : F) * b w1 - w1 * b w2) / ((w2 : F) - (w1 : F))
        simp only [kap1, kap2] at hk1 hk2
        have ha := w1.ne_zero
        have hy := w2.ne_zero
        have hc := c.ne_zero
        set e := b (w2 * c * w1⁻¹) with he
        have k1 : (c : F) * (b w2 - b w1) + w1 * (b c - e) = 0 := by
          have : (c : F) * (b w2 - b w1) + w1 * (b c - e) =
              ((w1 : F) * c) * ((b w2 - b w1) * ((w1⁻¹ : Fˣ) : F) + (b c - e) * ((c⁻¹ : Fˣ) : F)) := by
            field_eq
          rw [this, hk1, mul_zero]
        have k2 : (w2 : F) * (b w1 - b c) + w1 * (e - b w2) = 0 := by
          have : (w2 : F) * (b w1 - b c) + w1 * (e - b w2) =
              (w2 : F) * ((b w1 - b c) + ((w1 * w2⁻¹ : Fˣ) : F) * (e - b w2)) := by
            field_eq
          rw [this, hk2, mul_zero]
        rw [div_mul_eq_mul_div, ← add_div, eq_div_iff hne]
        linear_combination (-1 : F) * k1 - k2
      · intro w hw w' hw' h
        have e := (mem_filter.mp (mem_coe.mp hw)).2
        have e' := (mem_filter.mp (mem_coe.mp hw')).2
        obtain ⟨w1, w2, w3⟩ := w
        obtain ⟨w1', w2', w3'⟩ := w'
        simp only [Prod.mk.injEq] at e e' h ⊢
        exact ⟨e.1.trans e'.1.symm, e.2.trans e'.2.symm, h⟩
  refine (sum_le_sum hfib).trans (le_of_eq ?_)
  rw [sum_add_distrib, sum_const, card_product, smul_eq_mul,
    sum_product' A A (fun x y => if x = y then A.card else 0)]
  have h1 : ∀ a ∈ A, (∑ y ∈ A, if a = y then A.card else 0) = A.card := by
    intro a ha
    rw [sum_ite_eq, if_pos ha]
  rw [sum_congr rfl h1, sum_const, smul_eq_mul]
  ring

/-- For polynomial intercepts of degree `D ≥ 2`, at most `(D + 1) d²` quadruples are exceptional. -/
theorem card_excSet_le_poly (A : Finset Fˣ) (b : Fˣ → F) (β : Polynomial F)
    (hD : 2 ≤ β.natDegree) (hb : ∀ a ∈ A, b a = β.eval (a : F)) :
    (excSet A b).card ≤ (β.natDegree + 1) * A.card ^ 2 := by
  refine card_excSet_le A b β.natDegree fun u v => ?_
  refine le_trans (le_of_eq ?_) (card_on_line_le β hD A u v)
  congr 1
  refine filter_congr fun a ha => ?_
  rw [hb a ha]

/-- The polynomial in the middle slope `y` which vanishes on the affine quotient energy
quadruples with given outer slopes `a`, `c`. -/
noncomputable def quotPoly (β : Polynomial F) (a c : F) : Polynomial F :=
  Polynomial.C c * β - Polynomial.C a * β.comp (Polynomial.C (c / a) * Polynomial.X) +
    Polynomial.C (a * β.eval c - c * β.eval a)

omit [Fintype F] [DecidableEq F] in
theorem quotPoly_coeff (β : Polynomial F) (a c : F) (n : ℕ) (hn : n ≠ 0) :
    (quotPoly β a c).coeff n = c * β.coeff n - a * (β.coeff n * (c / a) ^ n) := by
  unfold quotPoly
  rw [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    Polynomial.comp_C_mul_X_coeff, Polynomial.coeff_C_ne_zero hn, add_zero]

omit [Fintype F] [DecidableEq F] in
theorem quotPoly_natDegree_le (β : Polynomial F) (a c : F) (hD : 2 ≤ β.natDegree) :
    (quotPoly β a c).natDegree ≤ β.natDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [quotPoly_coeff β a c N (by omega), Polynomial.coeff_eq_zero_of_natDegree_lt hN]
  ring

omit [Fintype F] [DecidableEq F] in
theorem quotPoly_ne_zero (β : Polynomial F) {a c : F} (ha : a ≠ 0) (hc : c ≠ 0)
    (hD : 2 ≤ β.natDegree) (hac : c ^ (β.natDegree - 1) ≠ a ^ (β.natDegree - 1)) :
    quotPoly β a c ≠ 0 := by
  intro h0
  have h1 := quotPoly_coeff β a c β.natDegree (by omega)
  rw [h0, Polynomial.coeff_zero] at h1
  set D := β.natDegree with hDdef
  have hlead : β.coeff D ≠ 0 := by
    have : β ≠ 0 := by
      intro hβ
      rw [hDdef, hβ, Polynomial.natDegree_zero] at hD
      omega
    exact Polynomial.leadingCoeff_ne_zero.mpr this
  obtain ⟨n, hn⟩ : ∃ n, D = n + 1 := ⟨D - 1, by omega⟩
  rw [hn, Nat.add_sub_cancel] at hac
  rw [hn] at h1 hlead
  apply hac
  have h2 : β.coeff (n + 1) * (c * (a ^ n - c ^ n)) = 0 := by
    have h3 : a ^ n * (c * β.coeff (n + 1) - a * (β.coeff (n + 1) * (c / a) ^ (n + 1))) =
        β.coeff (n + 1) * (c * (a ^ n - c ^ n)) := by
      rw [div_pow]
      first
      | (field_simp; done)
      | (field_simp; ring)
    rw [← h3, ← h1, mul_zero]
  have h4 := (mul_eq_zero.mp h2).resolve_left hlead
  have h5 := (mul_eq_zero.mp h4).resolve_left hc
  exact (sub_eq_zero.mp h5).symm

/-- **Affine quotient energy** (equation (8) of the note): for polynomial intercepts of degree
`D ≥ 2` there are at most `(2 D - 1) d²` affine quotient energy quadruples. -/
theorem card_affSet_le (A : Finset Fˣ) (b : Fˣ → F) (β : Polynomial F) (hD : 2 ≤ β.natDegree)
    (hb : ∀ a ∈ A, b a = β.eval (a : F)) :
    (affSet A b).card ≤ (2 * β.natDegree - 1) * A.card ^ 2 := by
  set D := β.natDegree with hDdef
  have hmaps : Set.MapsTo (fun w : Fˣ × Fˣ × Fˣ => (w.1, w.2.2))
      ((affSet A b : Finset (Fˣ × Fˣ × Fˣ)) : Set (Fˣ × Fˣ × Fˣ))
      ((A ×ˢ A : Finset (Fˣ × Fˣ)) : Set (Fˣ × Fˣ)) := by
    intro w hw
    obtain ⟨-, h1, -, h3, -⟩ := mem_filter.mp (mem_filter.mp (mem_coe.mp hw)).1
    exact mem_coe.mpr (mem_product.mpr ⟨h1, h3⟩)
  rw [card_eq_sum_card_fiberwise hmaps]
  have hinj : ∀ z : Fˣ × Fˣ, Set.InjOn (fun w : Fˣ × Fˣ × Fˣ => w.2.1)
      (((affSet A b).filter fun w => (w.1, w.2.2) = z : Finset (Fˣ × Fˣ × Fˣ)) :
        Set (Fˣ × Fˣ × Fˣ)) := by
    intro z w hw w' hw' h
    have e := (mem_filter.mp (mem_coe.mp hw)).2
    have e' := (mem_filter.mp (mem_coe.mp hw')).2
    obtain ⟨w1, w2, w3⟩ := w
    obtain ⟨w1', w2', w3'⟩ := w'
    subst e
    simp only [Prod.mk.injEq] at e' h ⊢
    exact ⟨e'.1.symm, h, e'.2.symm⟩
  have hfib : ∀ z ∈ A ×ˢ A,
      ((affSet A b).filter fun w => (w.1, w.2.2) = z).card ≤
        (if (z.2 : F) ^ (D - 1) = (z.1 : F) ^ (D - 1) then A.card else 0) + D := by
    rintro ⟨a, c⟩ hz
    show ((affSet A b).filter fun w => (w.1, w.2.2) = (a, c)).card ≤
      (if (c : F) ^ (D - 1) = (a : F) ^ (D - 1) then A.card else 0) + D
    obtain ⟨haA, hcA⟩ := mem_product.mp hz
    simp only at haA hcA
    by_cases hac : (c : F) ^ (D - 1) = (a : F) ^ (D - 1)
    · rw [if_pos hac]
      refine le_trans ?_ (Nat.le_add_right _ _)
      refine card_le_card_of_injOn (fun w => w.2.1) ?_ (hinj (a, c))
      intro w hw
      obtain ⟨hw, -⟩ := mem_filter.mp (mem_coe.mp hw)
      obtain ⟨-, -, h2, -, -⟩ := mem_filter.mp (mem_filter.mp hw).1
      exact mem_coe.mpr h2
    · rw [if_neg hac, zero_add]
      have hne := quotPoly_ne_zero β a.ne_zero c.ne_zero hD hac
      refine le_trans ?_
        (card_roots_units_le (quotPoly β a c) hne A (quotPoly_natDegree_le β a c hD))
      refine card_le_card_of_injOn (fun w => w.2.1) ?_ (hinj (a, c))
      intro w hw
      obtain ⟨hw, e⟩ := mem_filter.mp (mem_coe.mp hw)
      obtain ⟨hen, hk1⟩ := mem_filter.mp hw
      obtain ⟨-, -, h2, -, h4⟩ := mem_filter.mp hen
      obtain ⟨w1, y, w3⟩ := w
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      refine mem_coe.mpr (mem_filter.mpr ⟨h2, ?_⟩)
      show (quotPoly β (w1 : F) (w3 : F)).eval (y : F) = 0
      simp only [kap1] at hk1 h2 h4
      rw [hb _ haA, hb _ hcA, hb _ h2, hb _ h4] at hk1
      have ha := w1.ne_zero
      have hc := w3.ne_zero
      have harg : ((y * w3 * w1⁻¹ : Fˣ) : F) = (w3 : F) / w1 * y := by field_eq
      rw [harg] at hk1
      have heval : (quotPoly β (w1 : F) (w3 : F)).eval (y : F) =
          ((w1 : F) * w3) * ((β.eval (y : F) - β.eval (w1 : F)) * ((w1⁻¹ : Fˣ) : F) +
            (β.eval (w3 : F) - β.eval ((w3 : F) / w1 * y)) * ((w3⁻¹ : Fˣ) : F)) := by
        unfold quotPoly
        simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X]
        generalize Polynomial.eval ((w3 : F) / (w1 : F) * (y : F)) β = Z
        field_eq
      rw [heval, hk1, mul_zero]
  refine (sum_le_sum hfib).trans ?_
  rw [sum_add_distrib, sum_const, card_product, smul_eq_mul,
    sum_product' A A (fun x y : Fˣ => if (y : F) ^ (D - 1) = (x : F) ^ (D - 1) then A.card else 0)]
  have hbad : ∀ a ∈ A, (∑ c ∈ A, if (c : F) ^ (D - 1) = (a : F) ^ (D - 1) then A.card else 0) ≤
      (D - 1) * A.card := by
    intro a _
    rw [← sum_filter, sum_const, smul_eq_mul]
    refine Nat.mul_le_mul_right _ ?_
    have hne : (Polynomial.X ^ (D - 1) - Polynomial.C ((a : F) ^ (D - 1)) : Polynomial F) ≠ 0 :=
      Polynomial.X_pow_sub_C_ne_zero (by omega) _
    have h := card_roots_units_le _ hne A
      (le_of_eq (Polynomial.natDegree_X_pow_sub_C (n := D - 1) (r := (a : F) ^ (D - 1))))
    refine le_trans (le_of_eq ?_) h
    congr 1
    refine filter_congr fun c _ => ?_
    simp [sub_eq_zero]
  have h1 := sum_le_sum hbad
  rw [sum_const, smul_eq_mul] at h1
  have h2 : 2 * D - 1 = (D - 1) + D := by omega
  rw [h2]
  calc (∑ a ∈ A, ∑ c ∈ A, if (c : F) ^ (D - 1) = (a : F) ^ (D - 1) then A.card else 0) +
        A.card * A.card * D
      ≤ A.card * ((D - 1) * A.card) + A.card * A.card * D := Nat.add_le_add_right h1 _
    _ = (D - 1 + D) * A.card ^ 2 := by ring

end PolySupp
