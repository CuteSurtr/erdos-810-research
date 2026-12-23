import F6Arith
import F6Count
import F3Used

/-! # Theorem B — C-colourings with ≤ n colours have e ≤ (1/√24 + ε)n²

Proof (§6, ordered form):
* `M1_star`: ordered (M1) (`M1_ordered`) with W2 = 0 (star, `W2_eq_zero_of_localStar`) and Q0, T0, T3 ≥ 0:
  6·S2c ≤ n³ + 24e − E1 − 6E2.
* Lemma R (`E1_lower`, `E2_lower`) with the half-bounded models of G (on V) and of the incidence graph I
  (on V ⊕ K, F1's `incGraph`, C4-rainbow because C is star: F1 `incidence_rainbow_iff_star`), both from the
  package theorem `unrestricted_models` via F3's `half_model_of`, error ε/100·m².
* Cauchy–Schwarz over colours (2e)² ≤ |K|·S2c (`two_e_sq_le`), 2e ≤ n², and `finalB` with s = (√24)⁻¹.
The statement forms copy F3's `thm5_isStar` / `thm5_general` / `thm5` / `thm5_used` with 7/32 replaced by
(√24)⁻¹.
-/

set_option autoImplicit false

open SimpleGraph

namespace Erdos810.F6

open Erdos810.F3 Erdos810.F1 RowAverage

universe u v

section Star

variable {V K : Type*} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K] {G : SimpleGraph V}
  [DecidableRel G.Adj] {C : G.EdgeLabeling K}

/-- Ordered (M1) under star: 6·S2c ≤ n³ + 24e − E1 − 6E2. -/
theorem M1_star (hs : IsStar C) (hr : C.IsRainbowFor (cycleGraph 4)) :
    6 * S2c C ≤ (Fintype.card V : ℝ) ^ 3 + 24 * (G.edgeFinset.card : ℝ) - E1 G - 6 * E2 C := by
  have hp : ProperAtVertices C := hs.1
  have hm := M1_ordered hp hr
  have hW := W2_eq_zero_of_localStar ((isStar_iff_localStar hp).1 hs)
  have h0 := Q0_nonneg (C := C)
  have h1 := T0_nonneg (C := C)
  have h3 := T3_nonneg (C := C)
  linarith

end Star

/-- **Theorem B**, with F1's `IsStar` (= proper + no 2-coloured P5 + no 2-coloured C4). -/
theorem thmB_isStar (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (V : Type u) [Fintype V] (K : Type v) [Fintype K] (G : SimpleGraph V)
      (C : G.EdgeLabeling K), N₀ ≤ Fintype.card V → Fintype.card K ≤ Fintype.card V →
      IsStar C → C.IsRainbowFor (cycleGraph 4) →
      (G.edgeSet.ncard : ℝ) ≤ ((Real.sqrt 24)⁻¹ + ε) * (Fintype.card V : ℝ) ^ 2 := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (unrestricted_models (ε / 100) (by positivity))
  refine ⟨max (max N 1) ⌈4 / ε⌉₊, ?_⟩
  intro V _ K _ G C hV hK hs hr
  classical
  have hVN : N ≤ Fintype.card V := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hV
  have hV1 : 1 ≤ Fintype.card V := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hV
  have hVε : ⌈4 / ε⌉₊ ≤ Fintype.card V := le_trans (le_max_right _ _) hV
  have hcardI : Fintype.card (V ⊕ K) = Fintype.card V + Fintype.card K := Fintype.card_sum
  have hp : ProperAtVertices C := hs.1
  -- the model of G
  obtain ⟨UG, g0, gh, hUG⟩ := half_model_of hN hVN (by omega) G hK C hr
  -- the model of the incidence graph (C4-rainbow since C is star)
  have hrI : (incLabel C).IsRainbowFor (cycleGraph 4) := (incidence_rainbow_iff_star hp).2 hs
  obtain ⟨UI, i0, ih, hUI⟩ := half_model_of hN (by omega) (by omega) (incGraph C) (by omega)
    (incLabel C) hrI
  simp only [hcardI, Nat.cast_add] at hUI
  have hcutI : ∀ (S : Finset V) (T : Finset K),
      |∑ x ∈ S, ∑ c ∈ T, (incF C x c - UI (Sum.inl x) (Sum.inr c))| ≤
        ε / 100 * ((Fintype.card V : ℝ) + (Fintype.card K : ℝ)) ^ 2 := by
    intro A B
    have h := hUI (A.map Function.Embedding.inl) (B.map Function.Embedding.inr)
    simp only [Finset.sum_map, Function.Embedding.inl_apply, Function.Embedding.inr_apply] at h
    exact h
  -- Lemma R
  have hE1 : -(14 * (Fintype.card V : ℝ) * (ε / 100 * (Fintype.card V : ℝ) ^ 2)) ≤ E1 G :=
    E1_lower (board G) UG _ (fun x y ↦ (board_mem G x y).1) (fun x y ↦ (board_mem G x y).2) g0 gh hUG
  have hE2 : -(4 * (Fintype.card K : ℝ) * (ε / 100 * (Fintype.card V : ℝ) ^ 2)
      + 2 * (Fintype.card V : ℝ) * (ε / 100 * ((Fintype.card V : ℝ) + (Fintype.card K : ℝ)) ^ 2))
      ≤ E2 C :=
    E2_lower (board G) UG (incF C) (fun x c ↦ UI (Sum.inl x) (Sum.inr c)) _ _
      (fun x y ↦ (board_mem G x y).1) (fun x y ↦ (board_mem G x y).2) g0 gh
      (incF_nonneg C) (incF_le_one C) (fun x c ↦ i0 _ _) (fun x c ↦ ih _ _) hUG hcutI
  -- ordered (M1) under star, Cauchy–Schwarz
  have hid := M1_star hs hr
  have hCS := two_e_sq_le hp
  have hS := S2c_nonneg (C := C)
  have hsum : ∑ x, (G.degree x : ℝ) = 2 * (G.edgeFinset.card : ℝ) := sum_degree_real
  have hen : 2 * (G.edgeFinset.card : ℝ) ≤ (Fintype.card V : ℝ) * (Fintype.card V : ℝ) := by
    rw [← hsum]
    calc ∑ x, (G.degree x : ℝ) ≤ ∑ _x : V, (Fintype.card V : ℝ) :=
          Finset.sum_le_sum (fun x _ ↦ by
            rw [← G.card_neighborFinset_eq_degree]
            exact_mod_cast Finset.card_le_univ _)
      _ = (Fintype.card V : ℝ) * (Fintype.card V : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast hV1
  have hkn : (Fintype.card K : ℝ) ≤ Fintype.card V := by exact_mod_cast hK
  have hεn : 4 ≤ ε * (Fintype.card V : ℝ) := by
    have h1 : 4 / ε ≤ (⌈4 / ε⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈4 / ε⌉₊ : ℝ) ≤ Fintype.card V := by exact_mod_cast hVε
    have h3 := (div_le_iff₀ hε).1 (h1.trans h2)
    linarith
  obtain ⟨hs2, hs5⟩ := sqrt24_facts
  have main := finalB (Fintype.card V) (Fintype.card K) (G.edgeFinset.card) (S2c C) (E1 G) (E2 C) ε
    (Real.sqrt 24)⁻¹ hn hkn (by positivity) hε hεn hs2 hs5 hid hE1 hE2 (by positivity) hS hCS hen
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
  exact main

/-- **Theorem B**, general form: every finite vertex type `V` (n = |V| ≥ N₀(ε)), every
palette `K` with |K| ≤ n, every proper, star, all-C4-rainbow colouring: e(G) ≤ (1/√24 + ε)n². -/
theorem thmB_general (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (V : Type u) [Fintype V] (K : Type v) [Fintype K] (G : SimpleGraph V)
      (C : G.EdgeLabeling K), N₀ ≤ Fintype.card V → Fintype.card K ≤ Fintype.card V →
      C.IsProper → (∀ y₀ y₁ y₂ y₃ y₄ : V, ¬ TwoColouredP5 C y₀ y₁ y₂ y₃ y₄) →
      (∀ y₀ y₁ y₂ y₃ : V, ¬ TwoColouredC4 C y₀ y₁ y₂ y₃) → C.IsRainbowFor (cycleGraph 4) →
      (G.edgeSet.ncard : ℝ) ≤ ((Real.sqrt 24)⁻¹ + ε) * (Fintype.card V : ℝ) ^ 2 := by
  obtain ⟨N₀, h⟩ := thmB_isStar.{u, v} ε hε
  exact ⟨N₀, fun V _ K _ G C hV hK hp hP hC hr ↦
    h V K G C hV hK ((isStar_iff C).2 ⟨hp, hP, hC⟩) hr⟩

/-- **Theorem B** on `Fin n` with the palette `Fin n`. -/
theorem thmB : ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
    ∀ (G : SimpleGraph (Fin n)) (C : G.EdgeLabeling (Fin n)),
      C.IsProper → (∀ y₀ y₁ y₂ y₃ y₄, ¬ TwoColouredP5 C y₀ y₁ y₂ y₃ y₄) →
      (∀ y₀ y₁ y₂ y₃, ¬ TwoColouredC4 C y₀ y₁ y₂ y₃) → C.IsRainbowFor (cycleGraph 4) →
      (G.edgeSet.ncard : ℝ) ≤ ((Real.sqrt 24)⁻¹ + ε) * (n : ℝ) ^ 2 := by
  intro ε hε
  obtain ⟨N₀, h⟩ := thmB_general.{0, 0} ε hε
  filter_upwards [Filter.eventually_ge_atTop N₀] with n hn G C hp hP hC hr
  have := h (Fin n) (Fin n) G C (by simpa using hn) (by simp) hp hP hC hr
  simpa using this

/-- **Theorem B**, literal form: n-vertex graph (any finite type), any colour type,
at most n colours used, proper, star, all C4 rainbow ⇒ e(G) ≤ (1/√24 + ε)n² for n ≥ N₀(ε). -/
theorem thmB_used (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (V : Type u) [Fintype V] (K : Type v) (G : SimpleGraph V) (C : G.EdgeLabeling K),
      N₀ ≤ Fintype.card V → (Set.range C).ncard ≤ Fintype.card V →
      C.IsProper → (∀ y₀ y₁ y₂ y₃ y₄ : V, ¬ TwoColouredP5 C y₀ y₁ y₂ y₃ y₄) →
      (∀ y₀ y₁ y₂ y₃ : V, ¬ TwoColouredC4 C y₀ y₁ y₂ y₃) → C.IsRainbowFor (cycleGraph 4) →
      (G.edgeSet.ncard : ℝ) ≤ ((Real.sqrt 24)⁻¹ + ε) * (Fintype.card V : ℝ) ^ 2 := by
  obtain ⟨N₀, h⟩ := thmB_general.{u, v} ε hε
  refine ⟨N₀, fun V _ K G C hV hq hp hP hC hr ↦ ?_⟩
  classical
  letI : Fintype (Set.range C) := (Set.finite_range (C : G.edgeSet → K)).fintype
  have hcard : Fintype.card (Set.range C) = (Set.range C).ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  exact h V (Set.range C) G (rangeLabel C) hV (by rw [hcard]; exact hq) (rangeLabel_isProper hp)
    (rangeLabel_noP5 hP) (rangeLabel_noC4 hC) (rangeLabel_rainbow hr)

end Erdos810.F6
