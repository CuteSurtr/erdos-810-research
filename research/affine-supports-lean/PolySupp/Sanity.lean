import PolySupp.Statement

/-!
# Sanity checks

* the hypothesis `WeilKloosterman p` holds for `p ≤ 5` by the trivial bound (so it is not
  contradictory for a trivial reason; for larger primes it is Weil's theorem and is not proved);
* a palette with a single colour satisfies condition B, so the hypotheses of the main theorem can
  hold with a nonempty edge set.
-/

set_option autoImplicit false

open Finset

namespace PolySupp

theorem weilKloosterman_of_le_five (p : ℕ) [Fact p.Prime] (hp : p ≤ 5) : WeilKloosterman p := by
  intro α γ _ _
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  refine (norm_sum_le _ _).trans ?_
  simp only [AddChar.norm_apply, sum_const, nsmul_eq_mul, mul_one]
  rw [card_univ, ZMod.card_units_eq_totient, Nat.totient_prime Fact.out,
    Nat.cast_sub (by omega), Nat.cast_one]
  refine le_of_sq_le (by positivity) ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
  have h1 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  have h2 : (p : ℝ) ≤ 5 := by exact_mod_cast hp
  nlinarith

/-- A palette with a single colour satisfies condition B. -/
theorem condB_of_single {F : Type*} [Field F] (P : Palette F) (a : Fˣ) (hA : P.A = {a}) :
    P.CondB := by
  refine Palette.condB_iff.mpr ⟨?_, ?_⟩
  · rintro c e x y ⟨hc, -, -⟩ ⟨he, -, -⟩
    rw [hA, mem_singleton] at hc he
    rw [hc, he]
  · rintro a₁ a₂ a₃ a₄ x z y w hxz hyw ⟨h1, -, e1⟩ ⟨h2, -, e2⟩ - -
    rw [hA, mem_singleton] at h1 h2
    subst h1
    subst h2
    exact absurd (Palette.line_injective _ (e1.trans e2.symm)) hxz

end PolySupp
