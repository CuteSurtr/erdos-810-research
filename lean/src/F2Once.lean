import F2Main

/-! # counting each alternating path once (`β`)

`altPathsOnce C` keeps the orientation with `y₀ < y₄`; reversal shows `|altPaths C| = 2 β`, where
`β = |altPathsOnce C|` is the number of (undirected) alternating 4-edge paths.  The main
theorems are restated with `β` literally: `e ≤ (3/13 + ε) n² + 2β/n`, etc.
-/

set_option autoImplicit false

open SimpleGraph Finset Filter

namespace Erdos810.F2

noncomputable section
open Classical

section Once

variable {V K : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V}

/-- Alternating 4-edge paths, each counted once (the orientation with `y₀ < y₄`). -/
def altPathsOnce (C : G.EdgeLabeling K) : Finset (V × V × V × V × V) :=
  (altPaths C).filter fun p ↦ p.1 < p.2.2.2.2

/-- Reversal of a 5-tuple. -/
def rev5 (p : V × V × V × V × V) : V × V × V × V × V :=
  (p.2.2.2.2, p.2.2.2.1, p.2.2.1, p.2.1, p.1)

theorem altPath_rev {C : G.EdgeLabeling K} {y₀ y₁ y₂ y₃ y₄ : V}
    (h : AltPath C y₀ y₁ y₂ y₃ y₄) : AltPath C y₄ y₃ y₂ y₁ y₀ := by
  obtain ⟨hnd, a, b, hab, h1, h2, h3, h4⟩ := h
  refine ⟨?_, b, a, Ne.symm hab, h4.symm, h3.symm, h2.symm, h1.symm⟩
  first
  | exact List.nodup_reverse.2 hnd
  | simpa using List.nodup_reverse.2 hnd

theorem altPath_ends_ne {C : G.EdgeLabeling K} {y₀ y₁ y₂ y₃ y₄ : V}
    (h : AltPath C y₀ y₁ y₂ y₃ y₄) : y₀ ≠ y₄ := by
  obtain ⟨hnd, -⟩ := h
  intro e
  subst e
  simp at hnd

/-- For a proper colouring the condition `a ≠ b` in `AltPath` is automatic, i.e. `AltPath` is
exactly "a 4-edge path on five distinct vertices coloured `a, b, a, b`" (the β of Theorem S4-A). -/
theorem altPath_iff_of_proper {C : G.EdgeLabeling K} (hp : ProperAtVertices C)
    {y₀ y₁ y₂ y₃ y₄ : V} :
    AltPath C y₀ y₁ y₂ y₃ y₄ ↔ [y₀, y₁, y₂, y₃, y₄].Nodup ∧ ∃ a b : K, AdjOfColor C a y₀ y₁ ∧
      AdjOfColor C b y₁ y₂ ∧ AdjOfColor C a y₂ y₃ ∧ AdjOfColor C b y₃ y₄ := by
  constructor
  · rintro ⟨hnd, a, b, -, h1, h2, h3, h4⟩
    exact ⟨hnd, a, b, h1, h2, h3, h4⟩
  · rintro ⟨hnd, a, b, h1, h2, h3, h4⟩
    have h02 : y₀ ≠ y₂ := by
      intro e
      subst e
      simp at hnd
    exact ⟨hnd, a, b, colours_ne hp h1 h2 h02, h1, h2, h3, h4⟩

/-- Each undirected alternating path is listed exactly twice in `altPaths`. -/
theorem card_altPaths_eq (C : G.EdgeLabeling K) :
    (altPaths C).card = 2 * (altPathsOnce C).card := by
  have h := Finset.card_filter_add_card_filter_not (s := altPaths C)
    (fun p : V × V × V × V × V ↦ p.1 < p.2.2.2.2)
  have h' : (altPathsOnce C).card +
      ((altPaths C).filter fun p : V × V × V × V × V ↦ ¬ p.1 < p.2.2.2.2).card =
      (altPaths C).card := h
  have hrev : ((altPaths C).filter fun p : V × V × V × V × V ↦ ¬ p.1 < p.2.2.2.2).card =
      (altPathsOnce C).card := by
    refine Finset.card_nbij' rev5 rev5 ?_ ?_ ?_ ?_
    · rintro ⟨y₀, y₁, y₂, y₃, y₄⟩ hp
      rw [Finset.mem_coe, Finset.mem_filter, mem_altPaths] at hp
      obtain ⟨hp, hlt⟩ := hp
      show (y₄, y₃, y₂, y₁, y₀) ∈ altPathsOnce C
      rw [altPathsOnce, Finset.mem_filter, mem_altPaths]
      exact ⟨altPath_rev hp, lt_of_le_of_ne (not_lt.1 hlt) (altPath_ends_ne hp).symm⟩
    · rintro ⟨y₀, y₁, y₂, y₃, y₄⟩ hp
      rw [Finset.mem_coe, altPathsOnce, Finset.mem_filter, mem_altPaths] at hp
      obtain ⟨hp, hlt⟩ := hp
      show (y₄, y₃, y₂, y₁, y₀) ∈ (altPaths C).filter fun p : V × V × V × V × V ↦ ¬ p.1 < p.2.2.2.2
      rw [Finset.mem_filter, mem_altPaths]
      exact ⟨altPath_rev hp, not_lt.2 hlt.le⟩
    · rintro ⟨y₀, y₁, y₂, y₃, y₄⟩ _
      rfl
    · rintro ⟨y₀, y₁, y₂, y₃, y₄⟩ _
      rfl
  omega

end Once

/-- **Theorem S4-A** with `β` counted once: `e ≤ (3/13 + ε) n² + 2β/n`. -/
theorem theorem_S4A_once (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, q ≤ n → ∀ (G : SimpleGraph (Fin n)) (C : G.EdgeLabeling (Fin q)),
      ProperAtVertices C → C.IsRainbowFor (cycleGraph 4) →
      (G.edgeSet.ncard : ℝ) ≤ (3 / 13 + ε) * (n : ℝ) ^ 2 + 2 * ((altPathsOnce C).card : ℝ) / n := by
  filter_upwards [theorem_S4A ε hε] with n h
  intro q hq G C hp hr
  have h1 := h q hq G C hp hr
  rw [card_altPaths_eq, Nat.cast_mul, Nat.cast_ofNat] at h1
  exact h1

/-- **Cor S4-A.1** with `β` counted once: `e ≥ (1/4 − δ) n² ⇒ β ≥ (1/96 − 7δ/12 − ε) n³`. -/
theorem cor_S4A1_once (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, q ≤ n → ∀ (G : SimpleGraph (Fin n)) (C : G.EdgeLabeling (Fin q)),
      ProperAtVertices C → C.IsRainbowFor (cycleGraph 4) →
      ∀ δ : ℝ, (1 / 4 - δ) * (n : ℝ) ^ 2 ≤ G.edgeSet.ncard →
        (1 / 96 - 7 / 12 * δ - ε) * (n : ℝ) ^ 3 ≤ (altPathsOnce C).card := by
  filter_upwards [cor_S4A1 ε hε] with n h
  intro q hq G C hp hr δ hδ
  have h1 := h q hq G C hp hr δ hδ
  rw [card_altPaths_eq, Nat.cast_mul, Nat.cast_ofNat] at h1
  linarith

/-- **Cor 6.1** with `β_G` counted once (arbitrary `C₄`-rainbow colouring):
`e ≤ (3/13 + ε) n² + 2β_G/n`. -/
theorem cor_6_1_once (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, q ≤ n → ∀ (G : SimpleGraph (Fin n)) (C : G.EdgeLabeling (Fin q)),
      C.IsRainbowFor (cycleGraph 4) →
      (G.edgeSet.ncard : ℝ) ≤ (3 / 13 + ε) * (n : ℝ) ^ 2 + 2 * ((altPathsOnce C).card : ℝ) / n := by
  filter_upwards [cor_6_1 ε hε] with n h
  intro q hq G C hr
  have h1 := h q hq G C hr
  rw [card_altPaths_eq, Nat.cast_mul, Nat.cast_ofNat] at h1
  exact h1

/-- **Cor 6.1, second part** with `β_G` counted once:
`e ≥ (1/4 − δ) n² ⇒ β_G ≥ (1/96 − 7δ/12 − ε) n³`. -/
theorem cor_6_1_count_once (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, q ≤ n → ∀ (G : SimpleGraph (Fin n)) (C : G.EdgeLabeling (Fin q)),
      C.IsRainbowFor (cycleGraph 4) →
      ∀ δ : ℝ, (1 / 4 - δ) * (n : ℝ) ^ 2 ≤ G.edgeSet.ncard →
        (1 / 96 - 7 / 12 * δ - ε) * (n : ℝ) ^ 3 ≤ (altPathsOnce C).card := by
  filter_upwards [cor_6_1_count ε hε] with n h
  intro q hq G C hr δ hδ
  have h1 := h q hq G C hr δ hδ
  rw [card_altPaths_eq, Nat.cast_mul, Nat.cast_ofNat] at h1
  linarith

end

end Erdos810.F2
