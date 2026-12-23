import F3Lemma25
import F3Link
import F3Model
import F3Arith
import F1Count

/-! # Thm 5: C-colourings with ≤ n colours have e ≤ (7/32 + ε)n²

§2.2–2.3.  Ingredients:
* (★) `F1.star_inequality`: 2Δ + 2t ≤ S₂ + 2e (star, exact).
* (L1) `L1`: Lemma 2.5 with Ω = V, K = K, F(x,c) = [x ∈ S_c] (incidence graph I restricted to V×K),
  F′ = the half-bounded model of I (`half_model_of` on V ⊕ K), E = adjacency of G:  Δ ≥ S₂ − |K|·2e/4 − 3nδ_I.
* (L2) `L2`: Lemma 2.5 with Ω = K = V, F = adjacency of G, F′ = its model, E = adjacency:
  6t ≥ #ordered triangles ≥ S₂ − n·2e/4 − 3nδ_G.
* Cauchy–Schwarz (2e)² ≤ nS₂, 2e ≤ n², and `final_arith`.
-/

set_option autoImplicit false

open SimpleGraph

namespace Erdos810.F3

open RowAverage F1

universe u v

section Sums

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem sum_board_mul (x : V) (Z : V → ℝ) :
    ∑ y, board G x y * Z y = ∑ y ∈ G.neighborFinset x, Z y := by
  classical
  have h : ∀ y, board G x y * Z y = if y ∈ G.neighborFinset x then Z y else 0 := by
    intro y
    by_cases hy : G.Adj x y <;> simp [board, hy]
  rw [Finset.sum_congr rfl (fun y _ ↦ h y), Fintype.sum_ite_mem]

theorem sum_board_row (x : V) : ∑ y, board G x y = (G.degree x : ℝ) := by
  have h := sum_board_mul (G := G) x (fun _ ↦ 1)
  simp only [mul_one] at h
  rw [h, Finset.sum_const, nsmul_eq_mul, mul_one, G.card_neighborFinset_eq_degree]

theorem board_symm (x y : V) : board G x y = board G y x := by
  by_cases h : G.Adj x y
  · simp [board, h, h.symm]
  · have h' : ¬ G.Adj y x := fun h'' ↦ h h''.symm
    simp [board, h, h']

theorem sum_board_left (h : V → ℝ) :
    ∑ x, ∑ y, board G x y * h x = ∑ x, (G.degree x : ℝ) * h x := by
  refine Finset.sum_congr rfl (fun x _ ↦ ?_)
  rw [← Finset.sum_mul, sum_board_row]

theorem sum_board_right (h : V → ℝ) :
    ∑ x, ∑ y, board G x y * h y = ∑ y, (G.degree y : ℝ) * h y := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ ↦ ?_)
  have hs : ∀ x, board G x y * h y = board G y x * h y := fun x ↦ by rw [board_symm]
  rw [Finset.sum_congr rfl (fun x _ ↦ hs x), ← Finset.sum_mul, sum_board_row]

theorem sum_board_all : ∑ x, ∑ y, board G x y = 2 * (G.edgeFinset.card : ℝ) := by
  simp only [sum_board_row]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

/-- Σ_{x,y} A(x,y)(d(x)+d(y))/2 = S₂ when d is the degree. -/
theorem sum_board_deg_avg (d : V → ℝ) (hd : ∀ x, d x = G.degree x) :
    ∑ x, ∑ y, board G x y * ((d x + d y) / 2) = ∑ x, (G.degree x : ℝ) ^ 2 := by
  calc ∑ x, ∑ y, board G x y * ((d x + d y) / 2)
      = (∑ x, ∑ y, board G x y * (d x / 2)) + ∑ x, ∑ y, board G x y * (d y / 2) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun x _ ↦ ?_)
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun y _ ↦ by ring)
    _ = (∑ x, (G.degree x : ℝ) * (d x / 2)) + ∑ y, (G.degree y : ℝ) * (d y / 2) := by
        rw [sum_board_left, sum_board_right]
    _ = ∑ x, (G.degree x : ℝ) ^ 2 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun x _ ↦ by rw [hd]; ring)

/-- Ordered triangles: Σ_{x,y,c} A(x,y)A(x,c)A(y,c) ≤ 6·t(G). -/
theorem sum_board_triangles [DecidableEq V] :
    ∑ x, ∑ y, board G x y * ∑ c, board G x c * board G y c
      ≤ 6 * ((G.cliqueFinset 3).card : ℝ) := by
  let Tr : Finset (V × V × V) := Finset.univ.filter
    (fun p ↦ G.Adj p.1 p.2.1 ∧ G.Adj p.1 p.2.2 ∧ G.Adj p.2.1 p.2.2)
  have hpt : ∀ x y c, board G x y * (board G x c * board G y c) =
      if (G.Adj x y ∧ G.Adj x c ∧ G.Adj y c) then (1 : ℝ) else 0 := by
    intro x y c
    by_cases h1 : G.Adj x y <;> by_cases h2 : G.Adj x c <;> by_cases h3 : G.Adj y c <;>
      simp [board, h1, h2, h3]
  have hcount : ∑ x, ∑ y, board G x y * ∑ c, board G x c * board G y c = (Tr.card : ℝ) := by
    have e : (Tr.card : ℝ) = ∑ p : V × V × V,
        if (G.Adj p.1 p.2.1 ∧ G.Adj p.1 p.2.2 ∧ G.Adj p.2.1 p.2.2) then (1 : ℝ) else 0 :=
      Finset.natCast_card_filter _ _
    rw [e, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun x _ ↦ ?_)
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun y _ ↦ ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun c _ ↦ hpt x y c)
  have hmaps : ∀ p ∈ Tr, ({p.1, p.2.1, p.2.2} : Finset V) ∈ G.cliqueFinset 3 := by
    intro p hp
    have hp' := (Finset.mem_filter.1 hp).2
    rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_triple_iff]
    exact hp'
  have hfib : Tr.card ≤ 6 * (G.cliqueFinset 3).card := by
    refine Finset.card_le_mul_card_image_of_maps_to hmaps 6 (fun s hs ↦ ?_)
    rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_iff] at hs
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := hs
    calc (Tr.filter (fun p ↦ ({p.1, p.2.1, p.2.2} : Finset V) = {a, b, c})).card
        ≤ ({(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)} :
            Finset (V × V × V)).card := by
          apply Finset.card_le_card
          intro p hp
          obtain ⟨hpT, hs⟩ := Finset.mem_filter.1 hp
          obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.1 hpT
          obtain ⟨x, y, z⟩ := p
          simp only at h1 h2 h3 hs
          have hx : x ∈ ({a, b, c} : Finset V) := by rw [← hs]; simp
          have hy : y ∈ ({a, b, c} : Finset V) := by rw [← hs]; simp
          have hz : z ∈ ({a, b, c} : Finset V) := by rw [← hs]; simp
          have nxy := h1.ne
          have nxz := h2.ne
          have nyz := h3.ne
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz ⊢
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
            rcases hz with rfl | rfl | rfl <;> simp_all
      _ ≤ 6 := Finset.card_le_six
  rw [hcount]
  exact_mod_cast hfib

end Sums

section Incidence

variable {V K : Type*} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K] {G : SimpleGraph V}
  [DecidableRel G.Adj]

/-- For proper χ, |col(x)| = d(x). -/
theorem card_col {C : G.EdgeLabeling K} (hp : ProperAtVertices C) (x : V) :
    (col C x).card = G.degree x := by
  have inj : Function.Injective (fun y : {y // y ∈ G.neighborFinset x} ↦
      C.get x y.1 ((G.mem_neighborFinset x y.1).1 y.2)) := by
    intro y₁ y₂ h
    exact Subtype.ext (hp.unique_color_neighbor ⟨_, h⟩ ⟨_, rfl⟩)
  unfold col
  rw [Finset.card_image_of_injective _ inj, Finset.card_attach, G.card_neighborFinset_eq_degree]

/-- F(x,c) = [x ∈ S_c], the V×K block of the incidence graph. -/
noncomputable def incF (C : G.EdgeLabeling K) (x : V) (c : K) : ℝ :=
  board (incGraph C) (Sum.inl x) (Sum.inr c)

theorem incF_eq (C : G.EdgeLabeling K) (x : V) (c : K) :
    incF C x c = if c ∈ col C x then 1 else 0 := by
  by_cases h : c ∈ col C x
  · have h' : (incGraph C).Adj (Sum.inl x) (Sum.inr c) := mem_col.1 h
    simp [incF, board, h, h']
  · have h' : ¬ (incGraph C).Adj (Sum.inl x) (Sum.inr c) := fun h'' ↦ h (mem_col.2 h'')
    simp [incF, board, h, h']

/-- **(L1)**: Δ ≥ S₂ − |K|·2e/4 − 3nδ, from a half-bounded model of the incidence graph. -/
theorem L1 {C : G.EdgeLabeling K} (hp : ProperAtVertices C)
    (U : (V ⊕ K) → (V ⊕ K) → ℝ) (u0 : ∀ x y, 0 ≤ U x y) (uh : ∀ x y, U x y ≤ 1 / 2) (δ : ℝ)
    (hU : ∀ S T : Finset (V ⊕ K), |∑ x ∈ S, ∑ y ∈ T, (board (incGraph C) x y - U x y)| ≤ δ) :
    ∑ x, (G.degree x : ℝ) ^ 2 - (Fintype.card K : ℝ) * (2 * (G.edgeFinset.card : ℝ)) / 4
      - 3 * (Fintype.card V : ℝ) * δ ≤ (deltaSum C : ℝ) := by
  have hdeg : ∀ x, ∑ c, incF C x c = (G.degree x : ℝ) := by
    intro x
    simp only [incF_eq]
    rw [Fintype.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one, card_col hp]
  have hpair : ∀ x y, ∑ c, incF C x c * incF C y c = ((col C x ∩ col C y).card : ℝ) := by
    intro x y
    have h : ∀ c, incF C x c * incF C y c = if c ∈ col C x ∩ col C y then 1 else 0 := by
      intro c
      rw [incF_eq, incF_eq]
      split_ifs <;> simp_all
    simp only [h]
    rw [Fintype.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcut : ∀ (A : Finset V) (B : Finset K),
      |∑ x ∈ A, ∑ c ∈ B, (incF C x c - U (Sum.inl x) (Sum.inr c))| ≤ δ := by
    intro A B
    have h := hU (A.map Function.Embedding.inl) (B.map Function.Embedding.inr)
    simp only [Finset.sum_map, Function.Embedding.inl_apply, Function.Embedding.inr_apply] at h
    exact h
  have h := lemma_2_5 (incF C) (fun x c ↦ U (Sum.inl x) (Sum.inr c)) (board G) δ
    (fun x c ↦ (board_mem _ _ _).1) (fun x c ↦ (board_mem _ _ _).2) (fun x c ↦ u0 _ _)
    (fun x c ↦ uh _ _) (fun x y ↦ (board_mem _ _ _).1) (fun x y ↦ (board_mem _ _ _).2) hcut
  rw [sum_board_deg_avg (fun x ↦ ∑ c, incF C x c) hdeg, sum_board_all] at h
  have hΔ : ∑ x, ∑ y, board G x y * ∑ c, incF C x c * incF C y c = (deltaSum C : ℝ) := by
    simp only [hpair, sum_board_mul, deltaSum, Nat.cast_sum]
  linarith

/-- **(L2)**: 6t ≥ S₂ − n·2e/4 − 3nδ, from a half-bounded model of G. -/
theorem L2 (U : V → V → ℝ) (u0 : ∀ x y, 0 ≤ U x y) (uh : ∀ x y, U x y ≤ 1 / 2) (δ : ℝ)
    (hU : ∀ S T : Finset V, |∑ x ∈ S, ∑ y ∈ T, (board G x y - U x y)| ≤ δ) :
    ∑ x, (G.degree x : ℝ) ^ 2 - (Fintype.card V : ℝ) * (2 * (G.edgeFinset.card : ℝ)) / 4
      - 3 * (Fintype.card V : ℝ) * δ ≤ 6 * ((G.cliqueFinset 3).card : ℝ) := by
  have h := lemma_2_5 (board G) U (board G) δ
    (fun x c ↦ (board_mem _ _ _).1) (fun x c ↦ (board_mem _ _ _).2) u0 uh
    (fun x y ↦ (board_mem _ _ _).1) (fun x y ↦ (board_mem _ _ _).2) hU
  rw [sum_board_deg_avg (fun x ↦ ∑ c, board G x c) (fun x ↦ sum_board_row x), sum_board_all] at h
  have ht := sum_board_triangles (G := G)
  linarith

end Incidence

/-- **Thm 5**, with F1's `IsStar` (= proper + no 2-coloured P5 + no 2-coloured C4). -/
theorem thm5_isStar (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (V : Type u) [Fintype V] (K : Type v) [Fintype K] (G : SimpleGraph V)
      (C : G.EdgeLabeling K), N₀ ≤ Fintype.card V → Fintype.card K ≤ Fintype.card V →
      IsStar C → C.IsRainbowFor (cycleGraph 4) →
      (G.edgeSet.ncard : ℝ) ≤ (7 / 32 + ε) * (Fintype.card V : ℝ) ^ 2 := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (unrestricted_models (ε / 100) (by positivity))
  refine ⟨max (max N 1) ⌈2 / ε⌉₊, ?_⟩
  intro V _ K _ G C hV hK hs hr
  classical
  have hVN : N ≤ Fintype.card V := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hV
  have hV1 : 1 ≤ Fintype.card V := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hV
  have hVε : ⌈2 / ε⌉₊ ≤ Fintype.card V := le_trans (le_max_right _ _) hV
  have hcardI : Fintype.card (V ⊕ K) = Fintype.card V + Fintype.card K := Fintype.card_sum
  -- (L2): the model of G
  obtain ⟨UG, g0, gh, hUG⟩ := half_model_of hN hVN (by omega) G hK C hr
  have l2 := L2 (G := G) UG g0 gh _ hUG
  -- (L1): the model of the incidence graph (Lemma 2.3: it is C4-rainbow)
  have hrI : (incLabel C).IsRainbowFor (cycleGraph 4) := (incidence_rainbow_iff_star hs.1).2 hs
  obtain ⟨UI, i0, ih, hUI⟩ := half_model_of hN (by omega) (by omega) (incGraph C) (by omega)
    (incLabel C) hrI
  have l1 := L1 hs.1 UI i0 ih _ hUI
  rw [hcardI] at l1
  push_cast at l1
  -- (★)
  have star : 2 * (deltaSum C : ℝ) + 2 * ((G.cliqueFinset 3).card : ℝ) ≤
      ∑ x, (G.degree x : ℝ) ^ 2 + 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast star_inequality hs
  -- degree sums
  have hsum : ∑ x, (G.degree x : ℝ) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hCS : (2 * (G.edgeFinset.card : ℝ)) ^ 2 ≤
      (Fintype.card V : ℝ) * ∑ x, (G.degree x : ℝ) ^ 2 := by
    rw [← hsum]
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset V))
      (f := fun x ↦ (G.degree x : ℝ))
    rwa [Finset.card_univ] at h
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
  have hεn : 2 ≤ ε * (Fintype.card V : ℝ) := by
    have h1 : 2 / ε ≤ (⌈2 / ε⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈2 / ε⌉₊ : ℝ) ≤ Fintype.card V := by exact_mod_cast hVε
    have h3 := (div_le_iff₀ hε).1 (h1.trans h2)
    linarith
  have main := final_arith (Fintype.card V) (Fintype.card K) (G.edgeFinset.card)
    (∑ x, (G.degree x : ℝ) ^ 2) (deltaSum C) ((G.cliqueFinset 3).card) ε hn (by positivity) hkn
    (by positivity) hε hεn (by linarith) (by linarith) (by linarith) hCS hen
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
  exact main

/-- **Thm 5**, general form: every finite vertex type `V` (n = |V| ≥ N₀(ε)), every
palette `K` with |K| ≤ n, every proper, star, all-C4-rainbow colouring: e(G) ≤ (7/32 + ε)n². -/
theorem thm5_general (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (V : Type u) [Fintype V] (K : Type v) [Fintype K] (G : SimpleGraph V)
      (C : G.EdgeLabeling K), N₀ ≤ Fintype.card V → Fintype.card K ≤ Fintype.card V →
      C.IsProper → (∀ y₀ y₁ y₂ y₃ y₄ : V, ¬ TwoColouredP5 C y₀ y₁ y₂ y₃ y₄) →
      (∀ y₀ y₁ y₂ y₃ : V, ¬ TwoColouredC4 C y₀ y₁ y₂ y₃) → C.IsRainbowFor (cycleGraph 4) →
      (G.edgeSet.ncard : ℝ) ≤ (7 / 32 + ε) * (Fintype.card V : ℝ) ^ 2 := by
  obtain ⟨N₀, h⟩ := thm5_isStar.{u, v} ε hε
  exact ⟨N₀, fun V _ K _ G C hV hK hp hP hC hr ↦
    h V K G C hV hK ((isStar_iff C).2 ⟨hp, hP, hC⟩) hr⟩

/-- **Thm 5** on `Fin n` with the palette `Fin n` (the package's M(n) convention). -/
theorem thm5 : ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
    ∀ (G : SimpleGraph (Fin n)) (C : G.EdgeLabeling (Fin n)),
      C.IsProper → (∀ y₀ y₁ y₂ y₃ y₄, ¬ TwoColouredP5 C y₀ y₁ y₂ y₃ y₄) →
      (∀ y₀ y₁ y₂ y₃, ¬ TwoColouredC4 C y₀ y₁ y₂ y₃) → C.IsRainbowFor (cycleGraph 4) →
      (G.edgeSet.ncard : ℝ) ≤ (7 / 32 + ε) * (n : ℝ) ^ 2 := by
  intro ε hε
  obtain ⟨N₀, h⟩ := thm5_general.{0, 0} ε hε
  filter_upwards [Filter.eventually_ge_atTop N₀] with n hn G C hp hP hC hr
  have := h (Fin n) (Fin n) G C (by simpa using hn) (by simp) hp hP hC hr
  simpa using this

end Erdos810.F3
