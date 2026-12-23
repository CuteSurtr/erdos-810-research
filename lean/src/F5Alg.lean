import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Defs
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # the algebraic half

* (T2) `injOn_of_criterion`: the criterion "no bad pair" forces `α` and `β = α - id` to be
  injective on `D` (any additive commutative group).
* Theorem 1.3, criterion form, over any field with `2 ≠ 0` (`criterion_iff_Q`), and over `ZMod p`,
  `p` an odd prime (`criterion_iff_Q_zmod`).

Notation: `qα c e d = c d² + e d` (the quadratic `α`), `β d = α d - d`, `qφ c e y = 4 c y + 2 e - 1`,
`D' = D.image (qφ c e)`.
-/

set_option autoImplicit false

namespace Erdos810.F5

section T2

variable {G : Type*} [AddCommGroup G]

/-- (T2) The criterion alone forces `α` and `β = fun d => α d - d` to be injective on `D`. -/
theorem injOn_of_criterion {D : Finset G} {α : G → G}
    (h : ¬∃ d₁ ∈ D, ∃ d₂ ∈ D, d₁ ≠ d₂ ∧ α d₁ - (α d₂ - d₂) ∈ D ∧ α d₂ - (α d₁ - d₁) ∈ D) :
    Set.InjOn α D ∧ Set.InjOn (fun d => α d - d) D := by
  constructor
  · intro d₁ h₁ d₂ h₂ he
    have h₁' : d₁ ∈ D := Finset.mem_coe.1 h₁
    have h₂' : d₂ ∈ D := Finset.mem_coe.1 h₂
    by_contra hne
    apply h
    refine ⟨d₁, h₁', d₂, h₂', hne, ?_, ?_⟩
    · rw [he, sub_sub_cancel]; exact h₂'
    · rw [← he, sub_sub_cancel]; exact h₁'
  · intro d₁ h₁ d₂ h₂ he
    have h₁' : d₁ ∈ D := Finset.mem_coe.1 h₁
    have h₂' : d₂ ∈ D := Finset.mem_coe.1 h₂
    have he' : α d₁ - d₁ = α d₂ - d₂ := he
    by_contra hne
    apply h
    refine ⟨d₁, h₁', d₂, h₂', hne, ?_, ?_⟩
    · rw [← he', sub_sub_cancel]; exact h₁'
    · rw [he', sub_sub_cancel]; exact h₂'

end T2

section Quad

variable {F : Type*} [Field F]

/-- the quadratic base map `α(d) = c d² + e d`. -/
def qα (c e d : F) : F := c * d ^ 2 + e * d

/-- the affine change of variable `φ(y) = 4 c y + 2 e - 1`. -/
def qφ (c e y : F) : F := 4 * c * y + 2 * e - 1

theorem four_ne_zero_of_two (h2 : (2 : F) ≠ 0) : (4 : F) ≠ 0 := by
  have h : (4 : F) = 2 * 2 := by norm_num
  rw [h]
  exact mul_ne_zero h2 h2

theorem qφ_injective {c e : F} (h2 : (2 : F) ≠ 0) (hc : c ≠ 0) : Function.Injective (qφ c e) := by
  intro y y' h
  have h' : 4 * c * y + 2 * e - 1 = 4 * c * y' + 2 * e - 1 := h
  have h'' : 4 * c * y = 4 * c * y' := by linear_combination h'
  exact mul_left_cancel₀ (mul_ne_zero (four_ne_zero_of_two h2) hc) h''

/-- The key identity: `4 φ(α d₁ - β d₂) = (φ d₁ + φ d₂)(φ d₁ - φ d₂ + 2)`. -/
theorem key_identity (c e d₁ d₂ : F) :
    4 * qφ c e (qα c e d₁ - (qα c e d₂ - d₂)) =
      (qφ c e d₁ + qφ c e d₂) * (qφ c e d₁ - qφ c e d₂ + 2) := by
  unfold qφ qα
  ring

/-- If `φ d₁ = s + t` and `φ d₂ = s - t`, then `φ(α d₁ - β d₂) = s + s t` and `φ(α d₂ - β d₁) = s - s t`. -/
theorem qφ_cross {c e d₁ d₂ s t : F} (h2 : (2 : F) ≠ 0) (h₁ : qφ c e d₁ = s + t)
    (h₂ : qφ c e d₂ = s - t) :
    qφ c e (qα c e d₁ - (qα c e d₂ - d₂)) = s + s * t ∧
      qφ c e (qα c e d₂ - (qα c e d₁ - d₁)) = s - s * t := by
  have h4 := four_ne_zero_of_two h2
  constructor
  · apply mul_left_cancel₀ h4
    rw [key_identity, h₁, h₂]
    ring
  · apply mul_left_cancel₀ h4
    rw [key_identity, h₁, h₂]
    ring

/-- The pattern `s ± t, s ± s t` (with `t ≠ 0`) does not occur in `S`. -/
def PatternFree (S : Finset F) : Prop :=
  ∀ s t : F, t ≠ 0 → ¬(s + t ∈ S ∧ s - t ∈ S ∧ s + s * t ∈ S ∧ s - s * t ∈ S)

variable [DecidableEq F]

/-- Criterion for the quadratic base `⟺` the image `D' = φ(D)` is pattern free. -/
theorem criterion_iff_patternFree {c e : F} (h2 : (2 : F) ≠ 0) (hc : c ≠ 0) (D : Finset F) :
    (¬∃ d₁ ∈ D, ∃ d₂ ∈ D, d₁ ≠ d₂ ∧ qα c e d₁ - (qα c e d₂ - d₂) ∈ D ∧
        qα c e d₂ - (qα c e d₁ - d₁) ∈ D) ↔
      PatternFree (D.image (qφ c e)) := by
  have hinj : Function.Injective (qφ c e) := qφ_injective h2 hc
  have hmem : ∀ y, qφ c e y ∈ D.image (qφ c e) ↔ y ∈ D := fun y => hinj.mem_finset_image
  constructor
  · intro hcrit s t ht hS
    obtain ⟨m1, m2, m3, m4⟩ := hS
    obtain ⟨d₁, hd₁, e₁⟩ := Finset.mem_image.1 m1
    obtain ⟨d₂, hd₂, e₂⟩ := Finset.mem_image.1 m2
    obtain ⟨X1, X2⟩ := qφ_cross h2 e₁ e₂
    apply hcrit
    refine ⟨d₁, hd₁, d₂, hd₂, ?_, ?_, ?_⟩
    · intro hd
      apply ht
      rw [hd] at e₁
      have h2t : (2 : F) * t = 0 := by linear_combination e₂ - e₁
      exact (mul_eq_zero.1 h2t).resolve_left h2
    · exact (hmem _).1 (by rw [X1]; exact m3)
    · exact (hmem _).1 (by rw [X2]; exact m4)
  · rintro hPF ⟨d₁, hd₁, d₂, hd₂, hne, m1, m2⟩
    have e₁ : qφ c e d₁ = (2 * c * (d₁ + d₂) + 2 * e - 1) + 2 * c * (d₁ - d₂) := by
      unfold qφ; ring
    have e₂ : qφ c e d₂ = (2 * c * (d₁ + d₂) + 2 * e - 1) - 2 * c * (d₁ - d₂) := by
      unfold qφ; ring
    obtain ⟨X1, X2⟩ := qφ_cross h2 e₁ e₂
    have ht : 2 * c * (d₁ - d₂) ≠ 0 := mul_ne_zero (mul_ne_zero h2 hc) (sub_ne_zero.2 hne)
    refine hPF (2 * c * (d₁ + d₂) + 2 * e - 1) (2 * c * (d₁ - d₂)) ht ⟨?_, ?_, ?_, ?_⟩
    · rw [← e₁]; exact (hmem _).2 hd₁
    · rw [← e₂]; exact (hmem _).2 hd₂
    · rw [← X1]; exact (hmem _).2 m1
    · rw [← X2]; exact (hmem _).2 m2

/-- Pattern free `⟺` Q0 ∧ Q1 ∧ Q2 (Theorem 1.3's case split `x = ±1`, `x = 0`, other `x`). -/
theorem patternFree_iff (h2 : (2 : F) ≠ 0) (S : Finset F) :
    PatternFree S ↔
      ((∀ u ∈ S, ∀ v ∈ S, u ≠ v → u + v ≠ 2 ∧ u + v ≠ -2) ∧
        ¬(0 ∈ S ∧ ∃ h : F, h ≠ 0 ∧ h ∈ S ∧ -h ∈ S) ∧
        ∀ x h : F, x ≠ 0 → x ≠ 1 → x ≠ -1 → h ≠ 0 →
          ¬(x + h ∈ S ∧ x - h ∈ S ∧ x + x * h ∈ S ∧ x - x * h ∈ S)) := by
  obtain ⟨i, hi⟩ : ∃ i : F, 2 * i = 1 := ⟨2⁻¹, mul_inv_cancel₀ h2⟩
  have hi0 : i ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hi
    exact zero_ne_one hi
  constructor
  · intro hP
    refine ⟨?_, ?_, ?_⟩
    · intro u hu v hv huv
      have ht : i * (u - v) ≠ 0 := mul_ne_zero hi0 (sub_ne_zero.2 huv)
      constructor
      · intro hs
        have e1 : 1 + i * (u - v) = u := by linear_combination (-i) * hs + (u - 1) * hi
        have e2 : 1 - i * (u - v) = v := by linear_combination (-i) * hs + (v - 1) * hi
        have e3 : 1 + 1 * (i * (u - v)) = u := by linear_combination (-i) * hs + (u - 1) * hi
        have e4 : 1 - 1 * (i * (u - v)) = v := by linear_combination (-i) * hs + (v - 1) * hi
        refine hP 1 (i * (u - v)) ht ⟨?_, ?_, ?_, ?_⟩
        · rw [e1]; exact hu
        · rw [e2]; exact hv
        · rw [e3]; exact hu
        · rw [e4]; exact hv
      · intro hs
        have e1 : -1 + i * (u - v) = u := by linear_combination (-i) * hs + (u + 1) * hi
        have e2 : -1 - i * (u - v) = v := by linear_combination (-i) * hs + (v + 1) * hi
        have e3 : -1 + -1 * (i * (u - v)) = v := by linear_combination (-i) * hs + (v + 1) * hi
        have e4 : -1 - -1 * (i * (u - v)) = u := by linear_combination (-i) * hs + (u + 1) * hi
        refine hP (-1) (i * (u - v)) ht ⟨?_, ?_, ?_, ?_⟩
        · rw [e1]; exact hu
        · rw [e2]; exact hv
        · rw [e3]; exact hv
        · rw [e4]; exact hu
    · rintro ⟨h0, h, hh, hh1, hh2⟩
      refine hP 0 h hh ⟨?_, ?_, ?_, ?_⟩
      · rw [zero_add]; exact hh1
      · rw [zero_sub]; exact hh2
      · rw [zero_mul, zero_add]; exact h0
      · rw [zero_mul, sub_zero]; exact h0
    · intro x h _ _ _ hh
      exact hP x h hh
  · rintro ⟨hQ0, hQ1, hQ2⟩ s t ht ⟨m1, m2, m3, m4⟩
    rcases eq_or_ne s 0 with rfl | hs0
    · rw [zero_add] at m1
      rw [zero_sub] at m2
      rw [zero_mul, zero_add] at m3
      exact hQ1 ⟨m3, t, ht, m1, m2⟩
    rcases eq_or_ne s 1 with rfl | hs1
    · have hne : 1 + t ≠ 1 - t := by
        intro h
        apply ht
        have h2t : (2 : F) * t = 0 := by linear_combination h
        exact (mul_eq_zero.1 h2t).resolve_left h2
      exact (hQ0 _ m1 _ m2 hne).1 (by ring)
    rcases eq_or_ne s (-1) with rfl | hsm1
    · have hne : -1 + t ≠ -1 - t := by
        intro h
        apply ht
        have h2t : (2 : F) * t = 0 := by linear_combination h
        exact (mul_eq_zero.1 h2t).resolve_left h2
      exact (hQ0 _ m1 _ m2 hne).2 (by ring)
    exact hQ2 s t hs0 hs1 hsm1 ht ⟨m1, m2, m3, m4⟩

/-- Theorem 1.3, criterion form, over any field with `2 ≠ 0`. -/
theorem criterion_iff_Q {c e : F} (h2 : (2 : F) ≠ 0) (hc : c ≠ 0) (D : Finset F) :
    (¬∃ d₁ ∈ D, ∃ d₂ ∈ D, d₁ ≠ d₂ ∧ qα c e d₁ - (qα c e d₂ - d₂) ∈ D ∧
        qα c e d₂ - (qα c e d₁ - d₁) ∈ D) ↔
      ((∀ u ∈ D.image (qφ c e), ∀ v ∈ D.image (qφ c e), u ≠ v → u + v ≠ 2 ∧ u + v ≠ -2) ∧
        ¬(0 ∈ D.image (qφ c e) ∧ ∃ h : F, h ≠ 0 ∧ h ∈ D.image (qφ c e) ∧ -h ∈ D.image (qφ c e)) ∧
        ∀ x h : F, x ≠ 0 → x ≠ 1 → x ≠ -1 → h ≠ 0 →
          ¬(x + h ∈ D.image (qφ c e) ∧ x - h ∈ D.image (qφ c e) ∧
            x + x * h ∈ D.image (qφ c e) ∧ x - x * h ∈ D.image (qφ c e))) :=
  (criterion_iff_patternFree h2 hc D).trans (patternFree_iff h2 _)

end Quad

/-- In `ZMod p`, `p` an odd prime, `2 ≠ 0`. -/
theorem two_ne_zero_zmod {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff (ZMod p) p] at h'
  have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) h'
  have hge : 2 ≤ p := hp.out.two_le
  exact hp2 (le_antisymm hle hge)

/-- (T3, criterion form) Theorem 1.3 over `ZMod p`, `p` an odd prime, `c ≠ 0`:
`(α, β injective on D ∧ criterion) ⟺ Q0 ∧ Q1 ∧ Q2` for `D' = φ(D)`. -/
theorem n4_thm_1_3_criterion (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (c e : ZMod p) (hc : c ≠ 0)
    (D : Finset (ZMod p)) :
    ((Set.InjOn (qα c e) D ∧ Set.InjOn (fun d => qα c e d - d) D) ∧
        ¬∃ d₁ ∈ D, ∃ d₂ ∈ D, d₁ ≠ d₂ ∧ qα c e d₁ - (qα c e d₂ - d₂) ∈ D ∧
          qα c e d₂ - (qα c e d₁ - d₁) ∈ D) ↔
      ((∀ u ∈ D.image (qφ c e), ∀ v ∈ D.image (qφ c e), u ≠ v → u + v ≠ 2 ∧ u + v ≠ -2) ∧
        ¬(0 ∈ D.image (qφ c e) ∧ ∃ h : ZMod p, h ≠ 0 ∧ h ∈ D.image (qφ c e) ∧ -h ∈ D.image (qφ c e)) ∧
        ∀ x h : ZMod p, x ≠ 0 → x ≠ 1 → x ≠ -1 → h ≠ 0 →
          ¬(x + h ∈ D.image (qφ c e) ∧ x - h ∈ D.image (qφ c e) ∧
            x + x * h ∈ D.image (qφ c e) ∧ x - x * h ∈ D.image (qφ c e))) := by
  have hQ := criterion_iff_Q (two_ne_zero_zmod hp2) hc D (e := e)
  constructor
  · rintro ⟨-, h⟩
    exact hQ.1 h
  · intro h
    have hc' := hQ.2 h
    exact ⟨injOn_of_criterion hc', hc'⟩

end Erdos810.F5
