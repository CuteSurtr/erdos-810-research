import F3Thm5

/-! # Thm 5 for an arbitrary colour type with at most n colours *used*

`thm5_general` takes a finite palette `K` with `|K| ≤ n`.  Here the colour type is arbitrary and only
the number of colours actually used, `(Set.range C).ncard`, is bounded by n (the convention in
`thm_1_1_ii_general`).  Proof: corestrict `C` to its range `Z = Set.range C` (the paper's Z, §0);
properness, both star conditions and C4-rainbowness pass to the corestriction, which has |Z| ≤ n.
-/

set_option autoImplicit false

open SimpleGraph

namespace Erdos810.F3

open F1

universe u v

variable {V : Type u} {K : Type v} {G : SimpleGraph V}

/-- The corestriction of `C` to the colours it uses. -/
def rangeLabel (C : G.EdgeLabeling K) : G.EdgeLabeling (Set.range C) :=
  fun e ↦ ⟨C e, e, rfl⟩

theorem rangeLabel_get_val (C : G.EdgeLabeling K) {x y : V} (h : G.Adj x y) :
    ((rangeLabel C).get x y h).1 = C.get x y h := rfl

theorem adjOfColor_rangeLabel {C : G.EdgeLabeling K} {a : Set.range C} {x y : V}
    (h : AdjOfColor (rangeLabel C) a x y) : AdjOfColor C a.1 x y := by
  obtain ⟨hxy, ha⟩ := h
  exact ⟨hxy, (rangeLabel_get_val C hxy).symm.trans (congrArg Subtype.val ha)⟩

theorem rangeLabel_isProper {C : G.EdgeLabeling K} (hp : C.IsProper) : (rangeLabel C).IsProper :=
  fun _ _ _ huv huw hvw heq ↦ hp huv huw hvw (congrArg Subtype.val heq)

theorem rangeLabel_noP5 {C : G.EdgeLabeling K} (hP : ∀ y₀ y₁ y₂ y₃ y₄ : V, ¬ TwoColouredP5 C y₀ y₁ y₂ y₃ y₄) :
    ∀ y₀ y₁ y₂ y₃ y₄ : V, ¬ TwoColouredP5 (rangeLabel C) y₀ y₁ y₂ y₃ y₄ := by
  rintro y₀ y₁ y₂ y₃ y₄ ⟨hnd, a, b, h1, h2, h3, h4⟩
  exact hP y₀ y₁ y₂ y₃ y₄ ⟨hnd, a.1, b.1,
    h1.imp adjOfColor_rangeLabel adjOfColor_rangeLabel, h2.imp adjOfColor_rangeLabel adjOfColor_rangeLabel,
    h3.imp adjOfColor_rangeLabel adjOfColor_rangeLabel, h4.imp adjOfColor_rangeLabel adjOfColor_rangeLabel⟩

theorem rangeLabel_noC4 {C : G.EdgeLabeling K} (hC : ∀ y₀ y₁ y₂ y₃ : V, ¬ TwoColouredC4 C y₀ y₁ y₂ y₃) :
    ∀ y₀ y₁ y₂ y₃ : V, ¬ TwoColouredC4 (rangeLabel C) y₀ y₁ y₂ y₃ := by
  rintro y₀ y₁ y₂ y₃ ⟨hnd, a, b, h1, h2, h3, h4⟩
  exact hC y₀ y₁ y₂ y₃ ⟨hnd, a.1, b.1,
    h1.imp adjOfColor_rangeLabel adjOfColor_rangeLabel, h2.imp adjOfColor_rangeLabel adjOfColor_rangeLabel,
    h3.imp adjOfColor_rangeLabel adjOfColor_rangeLabel, h4.imp adjOfColor_rangeLabel adjOfColor_rangeLabel⟩

theorem rangeLabel_rainbow {C : G.EdgeLabeling K} (hr : C.IsRainbowFor (cycleGraph 4)) :
    (rangeLabel C).IsRainbowFor (cycleGraph 4) :=
  fun f _ _ h ↦ hr f (congrArg Subtype.val h)

/-- **Thm 5**, most literal form: n-vertex graph (any finite type), any colour type,
at most n colours used, proper, star, all C4 rainbow ⇒ e(G) ≤ (7/32 + ε)n² for n ≥ N₀(ε). -/
theorem thm5_used (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (V : Type u) [Fintype V] (K : Type v) (G : SimpleGraph V) (C : G.EdgeLabeling K),
      N₀ ≤ Fintype.card V → (Set.range C).ncard ≤ Fintype.card V →
      C.IsProper → (∀ y₀ y₁ y₂ y₃ y₄ : V, ¬ TwoColouredP5 C y₀ y₁ y₂ y₃ y₄) →
      (∀ y₀ y₁ y₂ y₃ : V, ¬ TwoColouredC4 C y₀ y₁ y₂ y₃) → C.IsRainbowFor (cycleGraph 4) →
      (G.edgeSet.ncard : ℝ) ≤ (7 / 32 + ε) * (Fintype.card V : ℝ) ^ 2 := by
  obtain ⟨N₀, h⟩ := thm5_general.{u, v} ε hε
  refine ⟨N₀, fun V _ K G C hV hq hp hP hC hr ↦ ?_⟩
  classical
  letI : Fintype (Set.range C) := (Set.finite_range (C : G.edgeSet → K)).fintype
  have hcard : Fintype.card (Set.range C) = (Set.range C).ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  exact h V (Set.range C) G (rangeLabel C) hV (by rw [hcard]; exact hq) (rangeLabel_isProper hp)
    (rangeLabel_noP5 hP) (rangeLabel_noC4 hC) (rangeLabel_rainbow hr)

end Erdos810.F3
