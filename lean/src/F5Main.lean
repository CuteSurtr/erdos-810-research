import F5Alg
import F5Cyc

/-! # main statements

* (T1) `Erdos810.F5.valid_iff_criterion` (in `F5Cyc`).
* (T2) `Erdos810.F5.injOn_of_criterion` (in `F5Alg`).
* `criterion_iff_injOn_and_valid`, `criterion_iff_proper_and_valid`: the criterion characterises
  PROPER-and-valid bases (T1, T2 and `isProper_iff`).
* (T3) `n4_thm_1_3_criterion` (in `F5Alg`) and `n4_thm_1_3_graph`,
  `n4_thm_1_3_graph_injOn` ("P is proper and valid iff Q0 ∧ Q1 ∧ Q2").
-/

set_option autoImplicit false

open SimpleGraph

namespace Erdos810.F5

variable {G : Type*} [AddCommGroup G]

/-- The criterion holds iff `α`, `β` are injective on `D` and the colouring is valid. -/
theorem criterion_iff_injOn_and_valid (D : Finset G) (α : G → G) :
    (¬∃ d₁ ∈ D, ∃ d₂ ∈ D, d₁ ≠ d₂ ∧ α d₁ - (α d₂ - d₂) ∈ D ∧ α d₂ - (α d₁ - d₁) ∈ D) ↔
      (Set.InjOn α D ∧ Set.InjOn (fun d => α d - d) D) ∧
        (cycLabeling D α).IsRainbowFor (cycleGraph 4) := by
  constructor
  · intro h
    have hp := injOn_of_criterion h
    exact ⟨hp, (valid_iff_criterion D α hp.1 hp.2).2 h⟩
  · rintro ⟨hp, hv⟩
    exact (valid_iff_criterion D α hp.1 hp.2).1 hv

/-- The criterion holds iff the colouring is proper (each colour class a matching) and valid. -/
theorem criterion_iff_proper_and_valid (D : Finset G) (α : G → G) :
    (¬∃ d₁ ∈ D, ∃ d₂ ∈ D, d₁ ≠ d₂ ∧ α d₁ - (α d₂ - d₂) ∈ D ∧ α d₂ - (α d₁ - d₁) ∈ D) ↔
      (cycLabeling D α).IsProper ∧ (cycLabeling D α).IsRainbowFor (cycleGraph 4) := by
  rw [isProper_iff]
  exact criterion_iff_injOn_and_valid D α

/-- (T3, graph form, with injectivity) For `p` an odd prime, `c ≠ 0`,
`α d = c d² + e d`, `β d = α d - d`, `φ y = 4 c y + 2 e - 1`, `D' = φ(D)`:
(`α`, `β` injective on `D` and every 4-cycle rainbow) ⟺ Q0 ∧ Q1 ∧ Q2. -/
theorem n4_thm_1_3_graph_injOn (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (c e : ZMod p) (hc : c ≠ 0)
    (D : Finset (ZMod p)) :
    ((Set.InjOn (qα c e) D ∧ Set.InjOn (fun d => qα c e d - d) D) ∧
        (cycLabeling D (qα c e)).IsRainbowFor (cycleGraph 4)) ↔
      ((∀ u ∈ D.image (qφ c e), ∀ v ∈ D.image (qφ c e), u ≠ v → u + v ≠ 2 ∧ u + v ≠ -2) ∧
        ¬(0 ∈ D.image (qφ c e) ∧ ∃ h : ZMod p, h ≠ 0 ∧ h ∈ D.image (qφ c e) ∧ -h ∈ D.image (qφ c e)) ∧
        ∀ x h : ZMod p, x ≠ 0 → x ≠ 1 → x ≠ -1 → h ≠ 0 →
          ¬(x + h ∈ D.image (qφ c e) ∧ x - h ∈ D.image (qφ c e) ∧
            x + x * h ∈ D.image (qφ c e) ∧ x - x * h ∈ D.image (qφ c e))) :=
  (criterion_iff_injOn_and_valid D (qα c e)).symm.trans
    (criterion_iff_Q (two_ne_zero_zmod hp2) hc D)

/-- (T3, graph form) The quadratic base is proper and valid
⟺ Q0 ∧ Q1 ∧ Q2 on `D' = φ(D)`. -/
theorem n4_thm_1_3_graph (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (c e : ZMod p) (hc : c ≠ 0)
    (D : Finset (ZMod p)) :
    ((cycLabeling D (qα c e)).IsProper ∧ (cycLabeling D (qα c e)).IsRainbowFor (cycleGraph 4)) ↔
      ((∀ u ∈ D.image (qφ c e), ∀ v ∈ D.image (qφ c e), u ≠ v → u + v ≠ 2 ∧ u + v ≠ -2) ∧
        ¬(0 ∈ D.image (qφ c e) ∧ ∃ h : ZMod p, h ≠ 0 ∧ h ∈ D.image (qφ c e) ∧ -h ∈ D.image (qφ c e)) ∧
        ∀ x h : ZMod p, x ≠ 0 → x ≠ 1 → x ≠ -1 → h ≠ 0 →
          ¬(x + h ∈ D.image (qφ c e) ∧ x - h ∈ D.image (qφ c e) ∧
            x + x * h ∈ D.image (qφ c e) ∧ x - x * h ∈ D.image (qφ c e))) :=
  (criterion_iff_proper_and_valid D (qα c e)).symm.trans
    (criterion_iff_Q (two_ne_zero_zmod hp2) hc D)

end Erdos810.F5
