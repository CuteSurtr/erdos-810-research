import F9S11A

/-! # S11-B — e ≤ (1/5 + ε)n² for star, all-C4-rainbow colourings

Proof (§2.5, unnormalised): re-index the palette K (|K| ≤ n) injectively into `Fin n` (so that |K| = n:
|Z| = n exactly, unused colours are padding); the re-indexed colouring is still star and all-C4-rainbow
(`isStar_compRight`, through F1's `LocalStar`).  Models from the package `unrestricted_models` (η = ε/68):
* G: symmetric U ∈ [0,½] with all rectangle sums of A − U at most ηn² (`half_model_sym` = F3 `half_model_of`
  keeping the package's symmetry clause);
* the incidence graph on V ⊕ Fin n (C4-rainbow because the colouring is star, F1): W ∈ [0,½] with all
  rectangle sums of I − W at most η(2n)² (F3 `half_model_of`, as in F6 `thmB_isStar`).
`s11A` (F9S11A): S₂ + K₂ + 6(P₀+t₀) ≤ ne + 3e + 6nηn² + 7nη(2n)² = ne + 3e + (ε/2)n³.
Cauchy–Schwarz: 4e² ≤ nS₂ and (2e)² ≤ n·S2c = 4nK₂.  Hence 5e² ≤ n²e + 3ne + (ε/2)n⁴, and `finalS11` with
n ≥ 3/ε gives e ≤ (1/5 + ε)n².  Statement forms copy F6's `thmB_isStar` / `thmB_general` / `thmB` /
`thmB_used` with (√24)⁻¹ replaced by 1/5 (same hypotheses).
-/

set_option autoImplicit false

open SimpleGraph

namespace Erdos810.F9

open Erdos810.F3 Erdos810.F1 Erdos810.F6 RowAverage KernelCut

universe u v

/-- F3 `half_model_of`, keeping the symmetry clause of the package's model. -/
theorem half_model_sym {ε : ℝ} {N : ℕ}
    (hN : ∀ b : ℕ, N ≤ b → ∀ (G : SimpleGraph (Fin b)) (C : G.EdgeLabeling (Fin b)),
      C.IsRainbowFor (cycleGraph 4) → ∃ U : Kernel (Fin b), (∀ x y, U x y = U y x) ∧
        (∀ x y, 0 ≤ U x y) ∧ (∀ x y, U x y ≤ 1 / 2) ∧ Close (board G) U ε)
    {W : Type*} [Fintype W] (hW : N ≤ Fintype.card W) (hW0 : 0 < Fintype.card W)
    (H : SimpleGraph W) {L : Type*} [Fintype L] (hL : Fintype.card L ≤ Fintype.card W)
    (C : H.EdgeLabeling L) (hr : C.IsRainbowFor (cycleGraph 4)) :
    ∃ U : W → W → ℝ, (∀ x y, U x y = U y x) ∧ (∀ x y, 0 ≤ U x y) ∧ (∀ x y, U x y ≤ 1 / 2) ∧
      ∀ S T : Finset W, |∑ x ∈ S, ∑ y ∈ T, (board H x y - U x y)| ≤ ε * (Fintype.card W : ℝ) ^ 2 := by
  classical
  let f : W ↪ Fin (Fintype.card W) := (Fintype.equivFin W).toEmbedding
  let g : L ↪ Fin (Fintype.card W) := (Fintype.equivFin L).toEmbedding.trans (Fin.castLEEmb hL)
  haveI : Nonempty W := ⟨(Fintype.equivFin W).symm ⟨0, hW0⟩⟩
  haveI : Nonempty (Fin (Fintype.card W)) := ⟨⟨0, hW0⟩⟩
  obtain ⟨C', hr'⟩ := exists_map_rainbow f (C.compRight g) (hr.compRight g.injective)
  obtain ⟨U, us, u0, uh, close⟩ := hN (Fintype.card W) hW (H.map f) C' hr'
  refine ⟨fun x y ↦ U (f x) (f y), fun x y ↦ us _ _, fun x y ↦ u0 _ _, fun x y ↦ uh _ _,
    fun S T ↦ ?_⟩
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

section Relabel

variable {V K L : Type*} [Fintype V] {G : SimpleGraph V} {C : G.EdgeLabeling K}

theorem adjOfColor_compRight {g : K → L} (hg : Function.Injective g) {c : K} {x y : V} :
    AdjOfColor (C.compRight g) (g c) x y ↔ AdjOfColor C c x y :=
  ⟨fun ⟨h, hc⟩ ↦ ⟨h, hg (by rw [EdgeLabeling.compRight_get] at hc; exact hc)⟩,
    fun ⟨h, hc⟩ ↦ ⟨h, by rw [EdgeLabeling.compRight_get, hc]⟩⟩

theorem colorSupport_compRight {g : K → L} (hg : Function.Injective g) (c : K) :
    colorSupport (C.compRight g) (g c) = colorSupport C c := by
  ext x
  rw [mem_colorSupport, mem_colorSupport]
  exact exists_congr (fun y ↦ adjOfColor_compRight hg)

theorem proper_compRight {g : K → L} (hg : Function.Injective g) (hp : ProperAtVertices C) :
    ProperAtVertices (C.compRight g) := by
  intro a b c hab hbc hac h
  rw [EdgeLabeling.compRight_get, EdgeLabeling.compRight_get] at h
  exact hp hab hbc hac (hg h)

theorem localStar_compRight {g : K → L} (hg : Function.Injective g) (hl : LocalStar C) :
    LocalStar (C.compRight g) := by
  intro x w v hxw hxv hwv h
  rw [EdgeLabeling.compRight_get, EdgeLabeling.compRight_get, colorSupport_compRight hg,
    colorSupport_compRight hg] at h
  exact hl x w v hxw hxv hwv h

/-- Re-indexing the palette injectively preserves star (via F1 `isStar_iff_localStar`). -/
theorem isStar_compRight {g : K → L} (hg : Function.Injective g) (hs : IsStar C) :
    IsStar (C.compRight g) :=
  (isStar_iff_localStar (proper_compRight hg hs.1)).2
    (localStar_compRight hg ((isStar_iff_localStar hs.1).1 hs))

end Relabel

/-- The closing real inequality: 5e² ≤ n²e + 3ne + (ε/2)n⁴, 2e ≤ n², εn ≥ 3 ⇒ e ≤ (1/5 + ε)n². -/
theorem finalS11 (n e ε : ℝ) (hn : 1 ≤ n) (he : 0 ≤ e) (hε : 0 < ε) (hεn : 3 ≤ ε * n)
    (hen : 2 * e ≤ n ^ 2) (h : 5 * e ^ 2 ≤ n ^ 2 * e + 3 * n * e + ε / 2 * n ^ 4) :
    e ≤ (1 / 5 + ε) * n ^ 2 := by
  have hn0 : 0 ≤ n := by linarith
  have hnp : 0 < n := by linarith
  have h1 : 3 * n * e ≤ ε / 2 * n ^ 4 := by
    have a : n * (2 * e) ≤ n * n ^ 2 := mul_le_mul_of_nonneg_left hen hn0
    have b : 3 * n ^ 3 ≤ (ε * n) * n ^ 3 := mul_le_mul_of_nonneg_right hεn (pow_nonneg hn0 3)
    nlinarith
  by_contra hc
  push_neg at hc
  have h5 : 0 < 5 * ε * n ^ 2 := mul_pos (mul_pos (by norm_num) hε) (pow_pos hnp 2)
  have h2 : 5 * ε * n ^ 2 < 5 * e - n ^ 2 := by linarith
  have h3 : (1 / 5 + ε) * n ^ 2 * (5 * ε * n ^ 2) < e * (5 * e - n ^ 2) :=
    calc (1 / 5 + ε) * n ^ 2 * (5 * ε * n ^ 2) < e * (5 * ε * n ^ 2) :=
          mul_lt_mul_of_pos_right hc h5
      _ ≤ e * (5 * e - n ^ 2) := mul_le_mul_of_nonneg_left h2.le he
  have h4 : 0 ≤ ε ^ 2 * n ^ 4 := mul_nonneg (sq_nonneg ε) (pow_nonneg hn0 4)
  nlinarith

/-- **S11-B**, with F1's `IsStar`. -/
theorem s11B_isStar (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (V : Type u) [Fintype V] (K : Type v) [Fintype K] (G : SimpleGraph V)
      (C : G.EdgeLabeling K), N₀ ≤ Fintype.card V → Fintype.card K ≤ Fintype.card V →
      IsStar C → C.IsRainbowFor (cycleGraph 4) →
      (G.edgeSet.ncard : ℝ) ≤ (1 / 5 + ε) * (Fintype.card V : ℝ) ^ 2 := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (unrestricted_models (ε / 68) (by positivity))
  refine ⟨max (max N 1) ⌈3 / ε⌉₊, ?_⟩
  intro V _ K _ G C hV hK hs hr
  classical
  have hVN : N ≤ Fintype.card V := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hV
  have hV1 : 1 ≤ Fintype.card V := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hV
  have hVε : ⌈3 / ε⌉₊ ≤ Fintype.card V := le_trans (le_max_right _ _) hV
  -- re-index the palette into `Fin n` (|Z| = n exactly)
  let g : K ↪ Fin (Fintype.card V) := (Fintype.equivFin K).toEmbedding.trans (Fin.castLEEmb hK)
  have hs' : IsStar (C.compRight g) := isStar_compRight g.injective hs
  have hr' : (C.compRight g).IsRainbowFor (cycleGraph 4) := hr.compRight g.injective
  have hp' : ProperAtVertices (C.compRight g) := hs'.1
  have hKn : Fintype.card (Fin (Fintype.card V)) = Fintype.card V := Fintype.card_fin _
  have hcardI : Fintype.card (V ⊕ Fin (Fintype.card V)) = Fintype.card V + Fintype.card V := by
    rw [Fintype.card_sum, Fintype.card_fin]
  -- the symmetric model of G
  obtain ⟨U, us, u0, uh, hU⟩ := half_model_sym hN hVN (by omega) G hK C hr
  -- the model of the incidence graph of the re-indexed colouring (C4-rainbow since star, F1)
  have hrI : (incLabel (C.compRight g)).IsRainbowFor (cycleGraph 4) :=
    (incidence_rainbow_iff_star hp').2 hs'
  obtain ⟨UI, i0, ih, hUI⟩ := half_model_of hN (by omega) (by omega) (incGraph (C.compRight g))
    (by omega) (incLabel (C.compRight g)) hrI
  simp only [hcardI, Nat.cast_add] at hUI
  have hcutI : ∀ (S : Finset V) (T : Finset (Fin (Fintype.card V))),
      |∑ x ∈ S, ∑ c ∈ T, (incF (C.compRight g) x c - UI (Sum.inl x) (Sum.inr c))| ≤
        ε / 68 * ((Fintype.card V : ℝ) + (Fintype.card V : ℝ)) ^ 2 := by
    intro A B
    have h := hUI (A.map Function.Embedding.inl) (B.map Function.Embedding.inr)
    simp only [Finset.sum_map, Function.Embedding.inl_apply, Function.Embedding.inr_apply] at h
    exact h
  -- S11-A′
  have hA := s11A hKn hs' hr' U u0 uh us (fun x c ↦ UI (Sum.inl x) (Sum.inr c))
    (fun x c ↦ i0 _ _) (fun x c ↦ ih _ _) _ _ hU hcutI
  -- Cauchy–Schwarz on degrees and on colour classes
  have hCS : (∑ x, (G.degree x : ℝ)) ^ 2 ≤ (Fintype.card V : ℝ) * ∑ x, (G.degree x : ℝ) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset V))
      (f := fun x ↦ (G.degree x : ℝ))
    rwa [Finset.card_univ] at h
  rw [sum_degree_real] at hCS
  have hK2 := two_e_sq_le hp'
  rw [S2c_eq hp', hKn] at hK2
  have hsum : ∑ x, (G.degree x : ℝ) = 2 * (G.edgeFinset.card : ℝ) := sum_degree_real
  have hen : 2 * (G.edgeFinset.card : ℝ) ≤ (Fintype.card V : ℝ) * (Fintype.card V : ℝ) := by
    rw [← hsum]
    calc ∑ x, (G.degree x : ℝ) ≤ ∑ _x : V, (Fintype.card V : ℝ) :=
          Finset.sum_le_sum (fun x _ ↦ by
            rw [← G.card_neighborFinset_eq_degree]
            exact_mod_cast Finset.card_le_univ _)
      _ = (Fintype.card V : ℝ) * (Fintype.card V : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hen2 : 2 * (G.edgeFinset.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by rw [sq]; exact hen
  have hn : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast hV1
  have hn0 : (0 : ℝ) ≤ Fintype.card V := by linarith
  have hεn : 3 ≤ ε * (Fintype.card V : ℝ) := by
    have h1 : 3 / ε ≤ (⌈3 / ε⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈3 / ε⌉₊ : ℝ) ≤ Fintype.card V := by exact_mod_cast hVε
    have h3 := (div_le_iff₀ hε).1 (h1.trans h2)
    linarith
  have hP : (0 : ℝ) ≤ (P0 (C.compRight g) : ℝ) + (tri0 (C.compRight g) : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hA hn0
  have hnP := mul_nonneg hn0 hP
  have key : 5 * (G.edgeFinset.card : ℝ) ^ 2 ≤ (Fintype.card V : ℝ) ^ 2 * (G.edgeFinset.card : ℝ)
      + 3 * (Fintype.card V : ℝ) * (G.edgeFinset.card : ℝ) + ε / 2 * (Fintype.card V : ℝ) ^ 4 := by
    linarith
  have main := finalS11 (Fintype.card V) (G.edgeFinset.card) ε hn (Nat.cast_nonneg _) hε hεn hen2 key
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
  exact main

/-- **S11-B**, general form (hypotheses of F6 `thmB_general`). -/
theorem s11B_general (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (V : Type u) [Fintype V] (K : Type v) [Fintype K] (G : SimpleGraph V)
      (C : G.EdgeLabeling K), N₀ ≤ Fintype.card V → Fintype.card K ≤ Fintype.card V →
      C.IsProper → (∀ y₀ y₁ y₂ y₃ y₄ : V, ¬ TwoColouredP5 C y₀ y₁ y₂ y₃ y₄) →
      (∀ y₀ y₁ y₂ y₃ : V, ¬ TwoColouredC4 C y₀ y₁ y₂ y₃) → C.IsRainbowFor (cycleGraph 4) →
      (G.edgeSet.ncard : ℝ) ≤ (1 / 5 + ε) * (Fintype.card V : ℝ) ^ 2 := by
  obtain ⟨N₀, h⟩ := s11B_isStar.{u, v} ε hε
  exact ⟨N₀, fun V _ K _ G C hV hK hp hP hC hr ↦
    h V K G C hV hK ((isStar_iff C).2 ⟨hp, hP, hC⟩) hr⟩

/-- **S11-B** on `Fin n` with the palette `Fin n` (hypotheses of F6 `thmB`). -/
theorem s11B : ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
    ∀ (G : SimpleGraph (Fin n)) (C : G.EdgeLabeling (Fin n)),
      C.IsProper → (∀ y₀ y₁ y₂ y₃ y₄, ¬ TwoColouredP5 C y₀ y₁ y₂ y₃ y₄) →
      (∀ y₀ y₁ y₂ y₃, ¬ TwoColouredC4 C y₀ y₁ y₂ y₃) → C.IsRainbowFor (cycleGraph 4) →
      (G.edgeSet.ncard : ℝ) ≤ (1 / 5 + ε) * (n : ℝ) ^ 2 := by
  intro ε hε
  obtain ⟨N₀, h⟩ := s11B_general.{0, 0} ε hε
  filter_upwards [Filter.eventually_ge_atTop N₀] with n hn G C hp hP hC hr
  have := h (Fin n) (Fin n) G C (by simpa using hn) (by simp) hp hP hC hr
  simpa using this

/-- **S11-B, headline**, with EXACTLY the hypotheses of F6 `thmB_used`:
n-vertex graph (any finite type), any colour type, at most n colours used, proper, star, all C4 rainbow
⇒ e(G) ≤ (1/5 + ε)n² for n ≥ N₀(ε). -/
theorem s11B_used (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (V : Type u) [Fintype V] (K : Type v) (G : SimpleGraph V) (C : G.EdgeLabeling K),
      N₀ ≤ Fintype.card V → (Set.range C).ncard ≤ Fintype.card V →
      C.IsProper → (∀ y₀ y₁ y₂ y₃ y₄ : V, ¬ TwoColouredP5 C y₀ y₁ y₂ y₃ y₄) →
      (∀ y₀ y₁ y₂ y₃ : V, ¬ TwoColouredC4 C y₀ y₁ y₂ y₃) → C.IsRainbowFor (cycleGraph 4) →
      (G.edgeSet.ncard : ℝ) ≤ (1 / 5 + ε) * (Fintype.card V : ℝ) ^ 2 := by
  obtain ⟨N₀, h⟩ := s11B_general.{u, v} ε hε
  refine ⟨N₀, fun V _ K G C hV hq hp hP hC hr ↦ ?_⟩
  classical
  letI : Fintype (Set.range C) := (Set.finite_range (C : G.edgeSet → K)).fintype
  have hcard : Fintype.card (Set.range C) = (Set.range C).ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  exact h V (Set.range C) G (rangeLabel C) hV (by rw [hcard]; exact hq) (rangeLabel_isProper hp)
    (rangeLabel_noP5 hP) (rangeLabel_noC4 hC) (rangeLabel_rainbow hr)

end Erdos810.F9
