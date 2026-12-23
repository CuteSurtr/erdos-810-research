import RealPalette
import RealRelabel

/-! # Theorem 1.1(ii) for an arbitrary finite vertex type, and `limsup M(n)/n² ≤ 1/4`

`thm_1_1_ii_general`: the paper's wording for every finite vertex type `V` with `|V| = n ≥ N₀`, an
arbitrary colour type `K`, "at most `C n` colours" read as `(Set.range c).ncard ≤ C n`, and
`e_G(A,B) = #{(u,v) ∈ A × B : uv ∈ E(G)}`; `N₀` depends only on `C`, `ε`. Proved by relabelling the
used colours onto `Fin` (RealRelabel) and transporting along `Fintype.equivFin V`, exactly as
`linear_palette_rectangles` transports along `Fin.castLEEmb`. `thm_1_1_ii` is the case `V = Fin n`.
`limsup_maxRainbowC4Edges_le`: the literal `limsup` form of the last claim of Thm 1.1(ii),
from the theorem `maxRainbowC4Edges_eventually_one_quarter`. -/

set_option autoImplicit false

open Filter SimpleGraph

namespace Erdos810.RealPalette

/-- Copy of the private `map_rectangle_le` of LinearPalette.lean (same proof). -/
theorem map_rectangle_le' {A B : Type*} [Fintype A] [Fintype B] (G : SimpleGraph A)
    (f : A ↪ B) (X Y : Finset A) :
    (rectangle G X Y).card ≤ (rectangle (G.map f) (X.map f) (Y.map f)).card := by
  classical
  let g : G.Dart → (G.map f).Dart := fun d ↦ ⟨(f d.fst, f d.snd), map_adj_apply.mpr d.adj⟩
  apply Finset.card_le_card_of_injOn g
  · intro d hd
    obtain ⟨a, b⟩ := (mem_rectangle X Y d).mp hd
    exact (mem_rectangle _ _ _).mpr ⟨Finset.mem_map.mpr ⟨d.fst, a, rfl⟩,
      Finset.mem_map.mpr ⟨d.snd, b, rfl⟩⟩
  · intro d _ e _ h
    exact Dart.ext _ _ (Prod.ext (f.injective (congrArg (fun z : (G.map f).Dart ↦ z.fst) h))
      (f.injective (congrArg (fun z : (G.map f).Dart ↦ z.snd) h)))

theorem card_rectangle_univ' {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (rectangle G Finset.univ Finset.univ).card = 2 * G.edgeSet.ncard := by
  classical
  have h : rectangle G Finset.univ Finset.univ = Finset.univ := by
    ext d; simp [mem_rectangle]
  rw [h, Finset.card_univ, G.dart_card_eq_twice_card_edges, ← G.coe_edgeFinset,
    Set.ncard_coe_finset]

/-- **Theorem 1.1(ii)** for every finite vertex type: `N₀` depends only on `C`, `ε`. -/
theorem thm_1_1_ii_general (C : ℝ) (hC : 0 < C) (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (V : Type*) [Fintype V], N₀ ≤ Fintype.card V → ∀ (G : SimpleGraph V) {K : Type*}
      (c : G.EdgeLabeling K), ((Set.range c).ncard : ℝ) ≤ C * Fintype.card V →
      c.IsRainbowFor (cycleGraph 4) →
      (∀ A B : Finset V,
        ({p : V × V | p.1 ∈ A ∧ p.2 ∈ B ∧ G.Adj p.1 p.2}.ncard : ℝ) ≤
          (A.card : ℝ) * B.card / 2 + ε * (Fintype.card V : ℝ) ^ 2) ∧
      (G.edgeSet.ncard : ℝ) ≤ (1 / 4 + ε) * (Fintype.card V : ℝ) ^ 2 := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (real_palette_rectangles C hC ε hε)
  refine ⟨max N 1, fun V _ hV G K c hq hc ↦ ?_⟩
  haveI : Nonempty V := Fintype.card_pos_iff.mp (lt_of_lt_of_le Nat.one_pos (le_of_max_le_right hV))
  have rect : ∀ A B : Finset V, ((rectangle G A B).card : ℝ) ≤
      (A.card : ℝ) * B.card / 2 + ε * (Fintype.card V : ℝ) ^ 2 := by
    intro A B
    obtain ⟨c', hc'⟩ := exists_fin_relabel c hc
    let f : V ↪ Fin (Fintype.card V) := (Fintype.equivFin V).toEmbedding
    obtain ⟨C', hC'⟩ := exists_map_rainbow f c' hc'
    have upper := hN _ (le_of_max_le_left hV) _ hq (G.map f) C' hC' (A.map f) (B.map f)
    rw [Finset.card_map, Finset.card_map] at upper
    exact le_trans (by exact_mod_cast map_rectangle_le' G f A B) upper
  refine ⟨fun A B ↦ ?_, ?_⟩
  · rw [← card_rectangle_eq]; exact rect A B
  · have h := rect Finset.univ Finset.univ
    rw [card_rectangle_univ', Finset.card_univ] at h
    push_cast at h
    have hsq : (Fintype.card V : ℝ) * Fintype.card V = (Fintype.card V : ℝ) ^ 2 := by ring
    nlinarith [mul_nonneg hε.le (sq_nonneg (Fintype.card V : ℝ))]

/-- **Theorem 1.1(ii)**, vertex set `Fin n` (the case `V = Fin n` of `thm_1_1_ii_general`). -/
theorem thm_1_1_ii (C : ℝ) (hC : 0 < C) (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (G : SimpleGraph (Fin n)) {K : Type*} (c : G.EdgeLabeling K),
      ((Set.range c).ncard : ℝ) ≤ C * n → c.IsRainbowFor (cycleGraph 4) →
      (∀ A B : Finset (Fin n),
        ({p : Fin n × Fin n | p.1 ∈ A ∧ p.2 ∈ B ∧ G.Adj p.1 p.2}.ncard : ℝ) ≤
          (A.card : ℝ) * B.card / 2 + ε * (n : ℝ) ^ 2) ∧
      (G.edgeSet.ncard : ℝ) ≤ (1 / 4 + ε) * (n : ℝ) ^ 2 := by
  obtain ⟨N, hN⟩ := thm_1_1_ii_general C hC ε hε
  refine ⟨N, fun n hn G K c hq hc ↦ ?_⟩
  have h := hN (Fin n) (by rw [Fintype.card_fin]; exact hn) G c (by rw [Fintype.card_fin]; exact hq) hc
  rw [Fintype.card_fin] at h
  exact h

/-- `n ↦ M(n)/n²` is eventually bounded above, so the `limsup` below is not a junk value. -/
theorem isBoundedUnder_maxRainbowC4Edges :
    IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ (maxRainbowC4Edges n : ℝ) / (n : ℝ) ^ 2) := by
  refine isBoundedUnder_of_eventually_le (a := 1 / 4 + 1) ?_
  filter_upwards [maxRainbowC4Edges_eventually_one_quarter 1 one_pos, eventually_gt_atTop 0]
    with n h hn
  have hpos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  rw [div_le_iff₀ hpos]
  exact h

/-- `limsup_{n→∞} M(n)/n² ≤ 1/4` (Thm 1.1(ii), last claim), literally with `Filter.limsup`. -/
theorem limsup_maxRainbowC4Edges_le :
    limsup (fun n : ℕ ↦ (maxRainbowC4Edges n : ℝ) / (n : ℝ) ^ 2) atTop ≤ 1 / 4 := by
  refine _root_.le_of_forall_pos_le_add fun ε hε ↦ limsup_le_of_le ?_ ?_
  · exact isCoboundedUnder_le_of_le atTop fun n ↦ div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  · filter_upwards [maxRainbowC4Edges_eventually_one_quarter ε hε, eventually_gt_atTop 0]
      with n h hn
    have hpos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    rw [div_le_iff₀ hpos]
    linarith

end Erdos810.RealPalette

assert_no_sorry Erdos810.RealPalette.thm_1_1_ii_general
assert_no_sorry Erdos810.RealPalette.thm_1_1_ii
assert_no_sorry Erdos810.RealPalette.isBoundedUnder_maxRainbowC4Edges
assert_no_sorry Erdos810.RealPalette.limsup_maxRainbowC4Edges_le
