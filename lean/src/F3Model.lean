import LinearPalette

/-! # the half-bounded model for an arbitrary finite vertex type and palette

Lemma 2.4 / Theorem 1.1(iii) in the form needed by (L1) and (L2): if `H` is a graph on a finite type `W`
with `m = |W|` vertices and a C4-rainbow labelling by a palette of size ≤ m, then there is `U : W → W → ℝ`
with values in [0,½] and `|Σ_{S×T} (1_H − U)| ≤ ε m²` for all S, T ⊆ W.

The package has this only for `Fin n` with labels `Fin n` (`RowAverage.unrestricted_models`, ported from
LinearPalette.lean).  `half_model_of` transports it along `Fintype.equivFin W` (vertices) and an
embedding of the palette into `Fin m` (labels), exactly as `linear_palette_rectangles` does.
The threshold `N` is taken as a hypothesis (the `∃ N` of `unrestricted_models`), so the lemma can be
used at several universe levels with one `N`.
-/

set_option autoImplicit false

open SimpleGraph

namespace Erdos810.F3

open RowAverage KernelCut

theorem board_mem {W : Type*} (H : SimpleGraph W) (x y : W) : 0 ≤ board H x y ∧ board H x y ≤ 1 := by
  unfold board
  split <;> norm_num

theorem half_model_of {ε : ℝ} {N : ℕ}
    (hN : ∀ b : ℕ, N ≤ b → ∀ (G : SimpleGraph (Fin b)) (C : G.EdgeLabeling (Fin b)),
      C.IsRainbowFor (cycleGraph 4) → ∃ U : Kernel (Fin b), (∀ x y, U x y = U y x) ∧
        (∀ x y, 0 ≤ U x y) ∧ (∀ x y, U x y ≤ 1 / 2) ∧ Close (board G) U ε)
    {W : Type*} [Fintype W] (hW : N ≤ Fintype.card W) (hW0 : 0 < Fintype.card W)
    (H : SimpleGraph W) {L : Type*} [Fintype L] (hL : Fintype.card L ≤ Fintype.card W)
    (C : H.EdgeLabeling L) (hr : C.IsRainbowFor (cycleGraph 4)) :
    ∃ U : W → W → ℝ, (∀ x y, 0 ≤ U x y) ∧ (∀ x y, U x y ≤ 1 / 2) ∧
      ∀ S T : Finset W, |∑ x ∈ S, ∑ y ∈ T, (board H x y - U x y)| ≤ ε * (Fintype.card W : ℝ) ^ 2 := by
  classical
  let f : W ↪ Fin (Fintype.card W) := (Fintype.equivFin W).toEmbedding
  let g : L ↪ Fin (Fintype.card W) := (Fintype.equivFin L).toEmbedding.trans (Fin.castLEEmb hL)
  haveI : Nonempty W := ⟨(Fintype.equivFin W).symm ⟨0, hW0⟩⟩
  haveI : Nonempty (Fin (Fintype.card W)) := ⟨⟨0, hW0⟩⟩
  obtain ⟨C', hr'⟩ := exists_map_rainbow f (C.compRight g) (hr.compRight g.injective)
  obtain ⟨U, -, u0, uh, close⟩ := hN (Fintype.card W) hW (H.map f) C' hr'
  refine ⟨fun x y ↦ U (f x) (f y), fun x y ↦ u0 _ _, fun x y ↦ uh _ _, fun S T ↦ ?_⟩
  have hb : ∀ x y, board (H.map f) (f x) (f y) = board H x y := by
    intro x y
    have h := SimpleGraph.map_adj_apply (G := H) (f := f) (a := x) (b := y)
    unfold board
    by_cases hxy : H.Adj x y
    · rw [if_pos (h.2 hxy), if_pos hxy]
    · rw [if_neg (fun h' ↦ hxy (h.1 h')), if_neg hxy]
  have hc := close (S.map f) (T.map f)
  change |cutMass (fun x y ↦ board (H.map f) x y - U x y) (S.map f) (T.map f)| ≤ ε at hc
  rw [rawCut, Fintype.card_fin, Finset.sum_product, Finset.sum_map] at hc
  simp only [Finset.sum_map, hb] at hc
  have hm0 : (0 : ℝ) < (Fintype.card W : ℝ) ^ 2 := by positivity
  rw [abs_div, abs_of_pos hm0, div_le_iff₀ hm0] at hc
  exact hc

end Erdos810.F3
