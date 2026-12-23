import LinearPalette

/-! # Theorem 1.1(ii) of the paper for real `C > 0`

`linear_palette_rectangles` (LinearPalette.lean) is the rectangle bound for an integer `c ≥ 1` and a
palette `Fin q`, `q ≤ c n`. Here:
* `real_palette_rectangles`: the same for real `C > 0` and `(q : ℝ) ≤ C n` (via `c = ⌈C⌉₊`);
* `real_palette_edges`: `e(G) ≤ (1/4 + ε) n²` (take `X = Y = univ`; darts = 2 edges);
* `card_rectangle_eq`: `e_G(A,B) = #{(u,v) ∈ A × B : uv ∈ E(G)}` as a set of ordered pairs.
The paper's wording (arbitrary colour type, any finite vertex type, `limsup`) is in RealPaletteGeneral. -/

set_option autoImplicit false

open Filter SimpleGraph

namespace Erdos810.RealPalette

/-- Rectangle bound for real `C > 0`: `N₀(C, ε) := N₀(⌈C⌉₊, ε)` of `linear_palette_rectangles`. -/
theorem real_palette_rectangles (C : ℝ) (hC : 0 < C) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (q : ℕ), (q : ℝ) ≤ C * n → ∀ (G : SimpleGraph (Fin n))
      (c : G.EdgeLabeling (Fin q)), c.IsRainbowFor (cycleGraph 4) → ∀ X Y : Finset (Fin n),
      ((rectangle G X Y).card : ℝ) ≤ (X.card : ℝ) * Y.card / 2 + ε * (n : ℝ) ^ 2 := by
  filter_upwards [RowAverage.linear_palette_rectangles ⌈C⌉₊ (Nat.ceil_pos.mpr hC) ε hε]
    with n h q hq
  apply h q
  have : (q : ℝ) ≤ ((⌈C⌉₊ * n : ℕ) : ℝ) := by
    push_cast
    exact hq.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (Nat.cast_nonneg n))
  exact_mod_cast this

/-- All darts form the full rectangle: `|rectangle G V V| = 2 e(G)`. -/
theorem card_rectangle_univ {n : ℕ} (G : SimpleGraph (Fin n)) :
    (rectangle G Finset.univ Finset.univ).card = 2 * G.edgeSet.ncard := by
  classical
  have h : rectangle G Finset.univ Finset.univ = Finset.univ := by
    ext d; simp [mem_rectangle]
  rw [h, Finset.card_univ, G.dart_card_eq_twice_card_edges, ← G.coe_edgeFinset,
    Set.ncard_coe_finset]

/-- Edge form for real `C > 0`: `e(G) ≤ (1/4 + ε) n²`. -/
theorem real_palette_edges (C : ℝ) (hC : 0 < C) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (q : ℕ), (q : ℝ) ≤ C * n → ∀ (G : SimpleGraph (Fin n))
      (c : G.EdgeLabeling (Fin q)), c.IsRainbowFor (cycleGraph 4) →
      (G.edgeSet.ncard : ℝ) ≤ (1 / 4 + ε) * (n : ℝ) ^ 2 := by
  filter_upwards [real_palette_rectangles C hC ε hε] with n h q hq G c hc
  have hr := h q hq G c hc Finset.univ Finset.univ
  rw [card_rectangle_univ, Finset.card_univ, Fintype.card_fin] at hr
  push_cast at hr
  have hsq : (n : ℝ) * n = (n : ℝ) ^ 2 := by ring
  nlinarith [mul_nonneg hε.le (sq_nonneg (n : ℝ))]

/-- `e_G(A,B)` as in the paper: ordered pairs `(u,v) ∈ A × B` with `uv ∈ E(G)`. -/
theorem card_rectangle_eq {V : Type*} [Fintype V] (G : SimpleGraph V) (X Y : Finset V) :
    (rectangle G X Y).card = {p : V × V | p.1 ∈ X ∧ p.2 ∈ Y ∧ G.Adj p.1 p.2}.ncard := by
  classical
  rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ SimpleGraph.Dart.toProd_injective]
  congr 1
  ext ⟨u, v⟩
  simp only [Set.mem_image, Finset.mem_coe, mem_rectangle, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨⟨a, b⟩, hab⟩, ⟨hx, hy⟩, h⟩
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hx, hy, hab⟩
  · rintro ⟨hx, hy, h⟩
    exact ⟨⟨(u, v), h⟩, ⟨hx, hy⟩, rfl⟩

end Erdos810.RealPalette

assert_no_sorry Erdos810.RealPalette.real_palette_rectangles
assert_no_sorry Erdos810.RealPalette.real_palette_edges
assert_no_sorry Erdos810.RealPalette.card_rectangle_eq
