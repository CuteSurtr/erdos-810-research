import F6ThmB

/-! # L-U3 — proper all-C4-rainbow colourings with ≤ n colours:
h(x) = 3x² − x/2 − 1/24 ≤ 2W_E/n³ + ε  (x = e/n², W_E literal)

Proof (§6 Thm 2, ordered form): ordered (M2) (`M2_ordered`) with Q0, T0, T3 ≥ 0,
Lemma R for E1 and E3 (`E1_lower`, `E3_lower`: only the model of G is needed, no star hypothesis), Cauchy–Schwarz
over colours and over vertices, `finalU`, and the multiplicity W2 = 2·W_E (`W2_eq_two_WE`, proved here).

W_E (literal, §1): the set of pairs (x₀, {v, v'}) ∈ V × Sym2 V such that x₀vv' is a triangle,
v ∈ S_χ(x₀v') and v' ∈ S_χ(x₀v) (S_c = `colorSupport C c`, the package's set of vertices incident to colour c).
-/

set_option autoImplicit false

open SimpleGraph

namespace Erdos810.F6

open Erdos810.F3 Erdos810.F1 RowAverage

universe u v

/-- **W_E, literal**: pairs (x₀, {v,v'}) with x₀vv' a triangle, v ∈ S_χ(x₀v'), v' ∈ S_χ(x₀v). -/
def WE {V K : Type*} [Fintype V] {G : SimpleGraph V} (C : G.EdgeLabeling K) : Set (V × Sym2 V) :=
  {p | ∃ (x₀ v v' : V) (h : G.Adj x₀ v) (h' : G.Adj x₀ v'), G.Adj v v' ∧
    v ∈ colorSupport C (C.get x₀ v' h') ∧ v' ∈ colorSupport C (C.get x₀ v h) ∧ p = (x₀, s(v, v'))}

section W

variable {V K : Type*} {G : SimpleGraph V}

/-- The ordered W-configurations: (x, y, z) a triangle with y ∈ S_χ(xz), z ∈ S_χ(xy). -/
def WP (C : G.EdgeLabeling K) (x y z : V) : Prop :=
  G.Adj x y ∧ G.Adj y z ∧ G.Adj z x ∧ Meets C x z y ∧ Meets C x y z

theorem WP_swap {C : G.EdgeLabeling K} {x y z : V} (h : WP C x y z) : WP C x z y :=
  ⟨h.2.2.1.symm, h.2.1.symm, h.1.symm, h.2.2.2.2, h.2.2.2.1⟩

/-- `(x, y, z) ↦ (x, {y, z})`. -/
def wkey (q : V × V × V) : V × Sym2 V := (q.1, s(q.2.1, q.2.2))

theorem mem_WE [Fintype V] {C : G.EdgeLabeling K} {p : V × Sym2 V} :
    p ∈ WE C ↔ ∃ x y z : V, WP C x y z ∧ p = wkey (x, y, z) := by
  constructor
  · rintro ⟨x, v, v', h, h', hvv', m1, m2, rfl⟩
    exact ⟨x, v, v', ⟨h, hvv', h'.symm, (mem_support_get_iff h').1 m1, (mem_support_get_iff h).1 m2⟩,
      rfl⟩
  · rintro ⟨x, y, z, ⟨hxy, hyz, hzx, m1, m2⟩, rfl⟩
    exact ⟨x, y, z, hxy, hzx.symm, hyz, (mem_support_get_iff hzx.symm).2 m1,
      (mem_support_get_iff hxy).2 m2, rfl⟩

theorem meets_rangeLabel {C : G.EdgeLabeling K} {x v w : V} :
    Meets (rangeLabel C) x v w ↔ Meets C x v w := by
  constructor
  · rintro ⟨a, h1, y, h2⟩
    exact ⟨a.1, adjOfColor_rangeLabel h1, y, adjOfColor_rangeLabel h2⟩
  · rintro ⟨c, ⟨h1, hc⟩, y, ⟨h2, hc'⟩⟩
    refine ⟨(rangeLabel C).get x v h1, ⟨h1, rfl⟩, y, h2, ?_⟩
    apply Subtype.ext
    rw [rangeLabel_get_val, rangeLabel_get_val, hc, hc']

theorem WE_rangeLabel [Fintype V] (C : G.EdgeLabeling K) : WE (rangeLabel C) = WE C := by
  ext p
  rw [mem_WE, mem_WE]
  simp only [WP, meets_rangeLabel]

end W

section Count

variable {V K : Type*} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K] {G : SimpleGraph V}
  [DecidableRel G.Adj] {C : G.EdgeLabeling K}

theorem Mf_of_meets {y z x : V} (h : Meets C y z x) : Mf C y z x = 1 := by
  obtain ⟨c, ⟨hyz, hc⟩, hx⟩ := h
  unfold Mf
  rw [Finset.sum_eq_single c]
  · rw [dI_of ⟨hyz, hc⟩, incF_of hx, one_mul]
  · intro b _ hb
    rw [dI_of_not (fun ⟨h', hb'⟩ ↦ hb (hb'.symm.trans hc)), zero_mul]
  · intro h'
    exact absurd (Finset.mem_univ _) h'

theorem Mf_of_not_meets {y z x : V} (h : ¬ Meets C y z x) : Mf C y z x = 0 := by
  unfold Mf
  refine Finset.sum_eq_zero (fun c _ ↦ ?_)
  by_cases hd : AdjOfColor C c y z
  · by_cases hx : ∃ w, AdjOfColor C c x w
    · exact absurd ⟨c, hd, hx⟩ h
    · rw [incF_of_not hx, mul_zero]
  · rw [dI_of_not hd, zero_mul]

theorem W2_term (x y z : V) [Decidable (WP C x y z)] :
    Tr G x y z * (Mf C x z y * Mf C x y z) = if WP C x y z then 1 else 0 := by
  by_cases hw : WP C x y z
  · rw [if_pos hw]
    obtain ⟨hxy, hyz, hzx, m1, m2⟩ := hw
    unfold Tr
    rw [board_of hxy, board_of hyz, board_of hzx, Mf_of_meets m1, Mf_of_meets m2]
    norm_num
  · rw [if_neg hw]
    unfold Tr
    by_cases hxy : G.Adj x y
    swap
    · rw [board_of_not hxy]; ring
    by_cases hyz : G.Adj y z
    swap
    · rw [board_of_not hyz]; ring
    by_cases hzx : G.Adj z x
    swap
    · rw [board_of_not hzx]; ring
    by_cases m1 : Meets C x z y
    swap
    · rw [Mf_of_not_meets m1]; ring
    by_cases m2 : Meets C x y z
    swap
    · rw [Mf_of_not_meets m2]; ring
    exact absurd ⟨hxy, hyz, hzx, m1, m2⟩ hw

/-- The ordered W-configurations as a finset. -/
noncomputable def WS (C : G.EdgeLabeling K) : Finset (V × V × V) := by
  classical exact Finset.univ.filter (fun p ↦ WP C p.1 p.2.1 p.2.2)

theorem mem_WS {p : V × V × V} : p ∈ WS C ↔ WP C p.1 p.2.1 p.2.2 := by
  classical
  unfold WS
  rw [Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ _)

theorem W2_eq_card : W2 C = ((WS C).card : ℝ) := by
  classical
  have e : ((WS C).card : ℝ) = ∑ p : V × V × V, if WP C p.1 p.2.1 p.2.2 then (1 : ℝ) else 0 := by
    rw [WS, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl (fun p _ ↦ by split_ifs <;> simp)
  rw [e, Fintype.sum_prod_type]
  unfold W2 Ts
  refine Finset.sum_congr rfl (fun x _ ↦ ?_)
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl (fun y _ ↦ Finset.sum_congr rfl (fun z _ ↦ W2_term x y z))

theorem card_WS : (WS C).card = 2 * ((WS C).image wkey).card := by
  classical
  rw [Finset.card_eq_sum_card_image wkey (WS C)]
  rw [Finset.sum_congr rfl (g := fun _ ↦ 2) ?_]
  · rw [Finset.sum_const, smul_eq_mul, mul_comm]
  intro a ha
  obtain ⟨⟨x, y, z⟩, hq, rfl⟩ := Finset.mem_image.1 ha
  have hw : WP C x y z := mem_WS.1 hq
  have hyz : y ≠ z := hw.2.1.ne
  have hfib : (WS C).filter (fun q ↦ wkey q = wkey (x, y, z)) = {(x, y, z), (x, z, y)} := by
    ext ⟨x', y', z'⟩
    rw [Finset.mem_filter, mem_WS, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨-, he⟩
      have he' : (x', s(y', z')) = (x, s(y, z)) := he
      have h1 : x' = x := (Prod.mk.inj he').1
      have h2 : s(y', z') = s(y, z) := (Prod.mk.inj he').2
      rcases Sym2.eq_iff.1 h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · left; rw [h1, h3, h4]
      · right; rw [h1, h3, h4]
    · rintro (h | h)
      · rw [h]; exact ⟨hw, rfl⟩
      · rw [h]
        exact ⟨WP_swap hw, show (x, s(z, y)) = (x, s(y, z)) by rw [Sym2.eq_swap]⟩
  rw [hfib]
  apply Finset.card_pair
  intro h
  exact hyz (Prod.mk.inj (Prod.mk.inj h).2).1

theorem WE_eq_image : WE C = ↑((WS C).image wkey) := by
  classical
  ext p
  rw [mem_WE, Finset.coe_image, Set.mem_image]
  constructor
  · rintro ⟨x, y, z, hw, rfl⟩
    exact ⟨(x, y, z), Finset.mem_coe.2 (mem_WS.2 hw), rfl⟩
  · rintro ⟨⟨x, y, z⟩, hq, rfl⟩
    exact ⟨x, y, z, mem_WS.1 (Finset.mem_coe.1 hq), rfl⟩

/-- **Multiplicity W2 = 2·W_E** (ordered (x₀, v, v') ↦ (x₀, {v, v'}) is 2:1, v ≠ v'). -/
theorem W2_eq_two_WE : W2 C = 2 * ((WE C).ncard : ℝ) := by
  rw [W2_eq_card, card_WS, WE_eq_image, Set.ncard_coe_finset]
  push_cast
  ring

end Count

/-- **L-U3**, general form: finite palette `K`, |K| ≤ n, proper, all C4 rainbow ⇒
3x² − x/2 − 1/24 ≤ 2W_E/n³ + ε with x = e/n², for n ≥ N₀(ε). -/
theorem LU3_general (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (V : Type u) [Fintype V] (K : Type v) [Fintype K] (G : SimpleGraph V)
      (C : G.EdgeLabeling K), N₀ ≤ Fintype.card V → Fintype.card K ≤ Fintype.card V →
      C.IsProper → C.IsRainbowFor (cycleGraph 4) →
      3 * ((G.edgeSet.ncard : ℝ) / (Fintype.card V : ℝ) ^ 2) ^ 2
        - (G.edgeSet.ncard : ℝ) / (Fintype.card V : ℝ) ^ 2 / 2 - 1 / 24
        ≤ 2 * ((WE C).ncard : ℝ) / (Fintype.card V : ℝ) ^ 3 + ε := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (unrestricted_models (ε / 100) (by positivity))
  refine ⟨max (max N 1) ⌈1 / ε⌉₊, ?_⟩
  intro V _ K _ G C hV hK hpr hr
  classical
  have hVN : N ≤ Fintype.card V := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hV
  have hV1 : 1 ≤ Fintype.card V := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hV
  have hVε : ⌈1 / ε⌉₊ ≤ Fintype.card V := le_trans (le_max_right _ _) hV
  have hp : ProperAtVertices C := (properAtVertices_iff_isProper C).2 hpr
  -- the model of G (the only model needed)
  obtain ⟨UG, g0, gh, hUG⟩ := half_model_of hN hVN (by omega) G hK C hr
  -- Lemma R
  have hE1 : -(14 * (Fintype.card V : ℝ) * (ε / 100 * (Fintype.card V : ℝ) ^ 2)) ≤ E1 G :=
    E1_lower (board G) UG _ (fun x y ↦ (board_mem G x y).1) (fun x y ↦ (board_mem G x y).2) g0 gh hUG
  have hE3 : -(2 * (Fintype.card K : ℝ) * (ε / 100 * (Fintype.card V : ℝ) ^ 2)) ≤ E3 C :=
    E3_lower (board G) UG (incF C) _ gh (incF_nonneg C) (incF_le_one C) hUG
  -- ordered (M2), signs
  have hm := M2_ordered hp hr
  have h0 := Q0_nonneg (C := C)
  have h1 := T0_nonneg (C := C)
  have h3 := T3_nonneg (C := C)
  have hid : 6 * S2c C + 12 * ∑ x, (G.degree x : ℝ) ^ 2
      - 12 * (Fintype.card V : ℝ) * (G.edgeFinset.card : ℝ)
      ≤ (Fintype.card V : ℝ) ^ 3 + 24 * (G.edgeFinset.card : ℝ) + 24 * W2 C - E1 G - 12 * E3 C := by
    linarith
  -- Cauchy–Schwarz (colours, vertices), 2e ≤ n²
  have hCS := two_e_sq_le hp
  have hS := S2c_nonneg (C := C)
  have hsum : ∑ x, (G.degree x : ℝ) = 2 * (G.edgeFinset.card : ℝ) := sum_degree_real
  have hCS2 : (2 * (G.edgeFinset.card : ℝ)) ^ 2 ≤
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
  have hεn : 1 ≤ ε * (Fintype.card V : ℝ) := by
    have h1 : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈1 / ε⌉₊ : ℝ) ≤ Fintype.card V := by exact_mod_cast hVε
    have h3 := (div_le_iff₀ hε).1 (h1.trans h2)
    linarith
  have main := finalU (Fintype.card V) (Fintype.card K) (G.edgeFinset.card)
    (∑ x, (G.degree x : ℝ) ^ 2) (S2c C) (W2 C) (E1 G) (E3 C) ε hn hkn (by positivity) hε hεn hid
    hE1 hE3 hS hCS hCS2 hen
  rw [W2_eq_two_WE] at main
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
  exact main

/-- **L-U3**, literal form: n-vertex graph (any finite type), any colour type, at most n
colours used, proper, all C4 rainbow ⇒ h(e/n²) ≤ 2W_E/n³ + ε for n ≥ N₀(ε). -/
theorem LU3_used (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (V : Type u) [Fintype V] (K : Type v) (G : SimpleGraph V) (C : G.EdgeLabeling K),
      N₀ ≤ Fintype.card V → (Set.range C).ncard ≤ Fintype.card V →
      C.IsProper → C.IsRainbowFor (cycleGraph 4) →
      3 * ((G.edgeSet.ncard : ℝ) / (Fintype.card V : ℝ) ^ 2) ^ 2
        - (G.edgeSet.ncard : ℝ) / (Fintype.card V : ℝ) ^ 2 / 2 - 1 / 24
        ≤ 2 * ((WE C).ncard : ℝ) / (Fintype.card V : ℝ) ^ 3 + ε := by
  obtain ⟨N₀, h⟩ := LU3_general.{u, v} ε hε
  refine ⟨N₀, fun V _ K G C hV hq hp hr ↦ ?_⟩
  classical
  letI : Fintype (Set.range C) := (Set.finite_range (C : G.edgeSet → K)).fintype
  have hcard : Fintype.card (Set.range C) = (Set.range C).ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have := h V (Set.range C) G (rangeLabel C) hV (by rw [hcard]; exact hq) (rangeLabel_isProper hp)
    (rangeLabel_rainbow hr)
  rwa [WE_rangeLabel] at this

end Erdos810.F6
