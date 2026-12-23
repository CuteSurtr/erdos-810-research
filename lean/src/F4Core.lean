import AntiRamsey
import Mathlib.Combinatorics.Additive.Corner.Roth
import Mathlib.Tactic.Group

/-! # free colour-preserving group actions force density → 0 (Thm 2)

Core module:
* `no_right_prog` (P1): for a free, edge-preserving, colour-preserving action and a C4-rainbow colouring, the label set
  `{g | u ~ g • v}` contains no right progression `a, a d, a d d` with `d ≠ 1` (explicit C4 `u, ad•v, k•u, k•(ad•v)`,
  `k = a d a⁻¹`).
* `card_edgeFinset_le` (P2): `#Γ · deg u = Σ_v #{g | u ~ g • v}` and `2 e = Σ_u deg u`.
* `exists_prog_of_comm_subgroup` (P3): a commutative subgroup `H` with `cornersTheoremBound δ ≤ #H` forces a right
  progression in every `T ⊆ Γ` with `#T ≥ δ #Γ` (averaging over left translates + Mathlib's `roth_3ap_theorem`).
* `LargeCommSubgroups` (P4, a named `Prop`, NOT assumed anywhere as an axiom), the conditional theorem
  `free_colour_preserving_of_largeComm`, and the separately labelled abelian theorem `free_colour_preserving_comm`.
-/

set_option autoImplicit false

open SimpleGraph Finset

namespace Erdos810.F4

/-! ## (P1) The C4 lemma -/

/-- No right progression `a, a d, a d d` (`d ≠ 1`) in a label set `{g | u ~ g • v}`. -/
theorem no_right_prog {Γ V K : Type*} [Group Γ] [MulAction Γ V] {G : SimpleGraph V}
    (C : G.EdgeLabeling K)
    (hfree : ∀ (g : Γ) (v : V), g • v = v → g = 1)
    (haut : ∀ (g : Γ) (u v : V), G.Adj u v → G.Adj (g • u) (g • v))
    (hcol : ∀ (g : Γ) (u v : V) (h : G.Adj u v) (h' : G.Adj (g • u) (g • v)),
      C.get (g • u) (g • v) h' = C.get u v h)
    (hrb : C.IsRainbowFor (cycleGraph 4)) (u v : V) (a d : Γ) (hd : d ≠ 1)
    (h1 : G.Adj u (a • v)) (h2 : G.Adj u ((a * d) • v)) (h3 : G.Adj u ((a * d * d) • v)) :
    False := by
  obtain ⟨k, hk⟩ : ∃ k : Γ, k = a * d * a⁻¹ := ⟨_, rfl⟩
  have hk1 : k ≠ 1 := by
    intro h
    apply hd
    calc d = a⁻¹ * (a * d * a⁻¹) * a := by group
      _ = 1 := by rw [← hk, h]; group
  have hka : k * a = a * d := by rw [hk]; group
  have hkad : k * (a * d) = a * d * d := by rw [hk]; group
  -- the 4-cycle  u — (a d)•v — k•u — k•((a d)•v) — u
  have e2 : G.Adj ((a * d) • v) (k • u) := by
    have := haut k u (a • v) h1
    rw [smul_smul, hka] at this
    exact this.symm
  have e3 : G.Adj (k • u) (k • ((a * d) • v)) := haut k u _ h2
  have e4 : G.Adj (k • ((a * d) • v)) u := by
    rw [smul_smul, hkad]
    exact h3.symm
  have hne1 : u ≠ k • u := fun h => hk1 (hfree k u h.symm)
  have hne2 : (a * d) • v ≠ k • ((a * d) • v) := fun h => hk1 (hfree k _ h.symm)
  have hL := (EdgeLabeling.isRainbowFor_cycleGraph_four_iff.mp hrb) u ((a * d) • v) (k • u)
    (k • ((a * d) • v)) h2 e2 e3 e4 hne1 hne2
  -- the opposite edges `u — (a d)•v` and `k•u — k•((a d)•v)` have the same colour
  rw [hcol k u ((a * d) • v) h2 e3] at hL
  exact (List.nodup_cons.mp hL).1 (by simp)

/-! ## (P2) Counting -/

/-- If every label set `{g | u ~ g • v}` has at most `δ #Γ` elements, then `e(G) ≤ δ n² / 2`. -/
theorem card_edgeFinset_le {Γ V : Type*} [Group Γ] [Fintype Γ] [MulAction Γ V] [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (δ : ℝ)
    (hT : ∀ u v : V, ((univ.filter fun g : Γ => G.Adj u (g • v)).card : ℝ) ≤ δ * Fintype.card Γ) :
    (G.edgeFinset.card : ℝ) ≤ δ * (Fintype.card V : ℝ) ^ 2 / 2 := by
  have hΓ : (0 : ℝ) < Fintype.card Γ := by exact_mod_cast Fintype.card_pos
  have hdeg : ∀ u : V, (G.degree u : ℝ) ≤ δ * Fintype.card V := by
    intro u
    have h1 : ∀ g : Γ, ∑ v : V, (if G.Adj u (g • v) then (1 : ℕ) else 0) = G.degree u := by
      intro g
      rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, card_filter]
      exact Equiv.sum_comp (MulAction.toPerm g) (fun v => if G.Adj u v then (1 : ℕ) else 0)
    have h2 : Fintype.card Γ * G.degree u
        = ∑ v : V, (univ.filter fun g : Γ => G.Adj u (g • v)).card := by
      simp_rw [card_filter]
      rw [Finset.sum_comm]
      simp only [h1, sum_const, card_univ, smul_eq_mul]
    have h3 : (Fintype.card Γ : ℝ) * G.degree u ≤ Fintype.card V * (δ * Fintype.card Γ) := by
      have h2' : ((Fintype.card Γ * G.degree u : ℕ) : ℝ)
          = ∑ v : V, (((univ.filter fun g : Γ => G.Adj u (g • v)).card : ℕ) : ℝ) := by
        rw [h2, Nat.cast_sum]
      rw [Nat.cast_mul] at h2'
      rw [h2']
      calc ∑ v : V, (((univ.filter fun g : Γ => G.Adj u (g • v)).card : ℕ) : ℝ)
          ≤ ∑ _v : V, δ * (Fintype.card Γ : ℝ) := sum_le_sum fun v _ => hT u v
        _ = Fintype.card V * (δ * Fintype.card Γ) := by rw [sum_const, card_univ, nsmul_eq_mul]
    have h4 : (Fintype.card Γ : ℝ) * G.degree u ≤ Fintype.card Γ * (δ * Fintype.card V) := by
      calc (Fintype.card Γ : ℝ) * G.degree u ≤ Fintype.card V * (δ * Fintype.card Γ) := h3
        _ = Fintype.card Γ * (δ * Fintype.card V) := by ring
    exact le_of_mul_le_mul_left h4 hΓ
  have hsum : ∑ v, G.degree v = 2 * G.edgeFinset.card := by
    convert G.sum_degrees_eq_twice_card_edges
  have h5 : ((2 * G.edgeFinset.card : ℕ) : ℝ) ≤ Fintype.card V * (δ * Fintype.card V) := by
    rw [← hsum, Nat.cast_sum]
    calc ∑ v : V, (G.degree v : ℝ) ≤ ∑ _v : V, δ * (Fintype.card V : ℝ) :=
          sum_le_sum fun v _ => hdeg v
      _ = Fintype.card V * (δ * Fintype.card V) := by rw [sum_const, card_univ, nsmul_eq_mul]
  push_cast at h5
  have h6 : (Fintype.card V : ℝ) * (δ * Fintype.card V) = δ * (Fintype.card V : ℝ) ^ 2 := by ring
  linarith

/-! ## (P3) Right progressions from a large commutative subgroup -/

/-- If `H ≤ Γ` is commutative with `cornersTheoremBound δ ≤ #H`, every `T ⊆ Γ` with `δ #Γ ≤ #T` contains
`a, a d, a d d` with `d ≠ 1` (indeed `d ∈ H`). -/
theorem exists_prog_of_comm_subgroup {Γ : Type*} [Group Γ] [Fintype Γ] (δ : ℝ) (hδ : 0 < δ)
    (H : Subgroup Γ) (hH : ∀ x ∈ H, ∀ y ∈ H, x * y = y * x)
    (hcard : cornersTheoremBound δ ≤ Nat.card H)
    (T : Finset Γ) (hT : δ * Fintype.card Γ ≤ T.card) :
    ∃ a d : Γ, d ≠ 1 ∧ a ∈ T ∧ a * d ∈ T ∧ a * d * d ∈ T := by
  classical
  letI : CommGroup H :=
    { (inferInstance : Group H) with mul_comm := fun x y => Subtype.ext (hH _ x.2 _ y.2) }
  obtain ⟨φ, hφ⟩ : ∃ φ : Additive H → Γ, ∀ x, φ x = ((Additive.toMul x : H) : Γ) :=
    ⟨_, fun _ => rfl⟩
  have hφadd : ∀ x y, φ (x + y) = φ x * φ y := by
    intro x y
    rw [hφ, hφ, hφ]
    rfl
  obtain ⟨A, hA⟩ : ∃ A : Γ → Finset (Additive H), ∀ g, A g = univ.filter fun x => g * φ x ∈ T :=
    ⟨_, fun _ => rfl⟩
  -- averaging: Σ_g #A g = #H · #T
  have hsumN : ∑ g : Γ, (A g).card = Fintype.card (Additive H) * T.card := by
    have h1 : ∀ x : Additive H, ∑ g : Γ, (if g * φ x ∈ T then 1 else 0 : ℕ) = T.card := by
      intro x
      refine (Equiv.sum_comp (Equiv.mulRight (φ x)) (fun g => if g ∈ T then (1 : ℕ) else 0)).trans ?_
      rw [sum_ite_mem, ← card_eq_sum_ones, univ_inter]
    simp_rw [hA, card_filter]
    rw [Finset.sum_comm]
    simp only [h1, sum_const, card_univ, smul_eq_mul]
  obtain ⟨g, -, hg⟩ := Finset.exists_le_of_sum_le (s := (univ : Finset Γ)) ⟨1, mem_univ _⟩
    (f := fun _ => δ * (Fintype.card (Additive H) : ℝ)) (g := fun g => ((A g).card : ℝ)) (by
      show ∑ _i : Γ, δ * (Fintype.card (Additive H) : ℝ) ≤ ∑ i : Γ, ((A i).card : ℝ)
      rw [sum_const, card_univ, nsmul_eq_mul, ← Nat.cast_sum, hsumN, Nat.cast_mul]
      calc (Fintype.card Γ : ℝ) * (δ * Fintype.card (Additive H))
          = Fintype.card (Additive H) * (δ * Fintype.card Γ) := by ring
        _ ≤ Fintype.card (Additive H) * T.card := mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg _))
  have hbound : cornersTheoremBound δ ≤ Fintype.card (Additive H) := by
    rw [Fintype.card_additive, ← Nat.card_eq_fintype_card]
    exact hcard
  have hnot := roth_3ap_theorem δ hδ hbound (A g) hg
  by_contra hno
  push_neg at hno
  apply hnot
  intro x hx y hy z hz hxyz
  by_contra hxy
  have hx' : g * φ x ∈ T := by simpa [hA] using hx
  have hy' : g * φ y ∈ T := by simpa [hA] using hy
  have hz' : g * φ z ∈ T := by simpa [hA] using hz
  have hd : φ (y - x) ≠ 1 := by
    intro h
    apply hxy
    have h' : (Additive.toMul (y - x) : H) = 1 := Subtype.ext (by rw [← hφ]; exact h)
    have h'' : y - x = 0 := toMul_eq_one.mp h'
    exact (sub_eq_zero.mp h'').symm
  have e1 : g * φ x * φ (y - x) = g * φ y := by
    rw [mul_assoc, ← hφadd]
    congr 2
    abel
  have e2 : g * φ x * φ (y - x) * φ (y - x) = g * φ z := by
    rw [mul_assoc, mul_assoc, ← hφadd, ← hφadd]
    congr 2
    calc x + ((y - x) + (y - x)) = (y + y) - x := by abel
      _ = (x + z) - x := by rw [hxyz]
      _ = z := by abel
  exact hno (g * φ x) (φ (y - x)) hd hx' (by rw [e1]; exact hy') (by rw [e2]; exact hz')

/-! ## Assembly -/

/-- The edge bound, for one group `Γ` that has a large commutative subgroup. -/
theorem edge_bound_of_comm_subgroup {Γ : Type*} [Group Γ] [Fintype Γ] (δ : ℝ) (hδ : 0 < δ)
    (H : Subgroup Γ) (hH : ∀ x ∈ H, ∀ y ∈ H, x * y = y * x)
    (hcard : cornersTheoremBound δ ≤ Nat.card H)
    (V : Type*) [Fintype V] [DecidableEq V] [MulAction Γ V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (K : Type*) (C : G.EdgeLabeling K)
    (hfree : ∀ (g : Γ) (v : V), g • v = v → g = 1)
    (haut : ∀ (g : Γ) (u v : V), G.Adj u v → G.Adj (g • u) (g • v))
    (hcol : ∀ (g : Γ) (u v : V) (h : G.Adj u v) (h' : G.Adj (g • u) (g • v)),
      C.get (g • u) (g • v) h' = C.get u v h)
    (hrb : C.IsRainbowFor (cycleGraph 4)) :
    (G.edgeFinset.card : ℝ) ≤ δ * (Fintype.card V : ℝ) ^ 2 / 2 := by
  apply card_edgeFinset_le (Γ := Γ) G δ
  intro u v
  by_contra hlt
  push_neg at hlt
  obtain ⟨a, d, hd, ha, had, hadd⟩ := exists_prog_of_comm_subgroup δ hδ H hH hcard _ hlt.le
  simp only [mem_filter, mem_univ, true_and] at ha had hadd
  exact no_right_prog C hfree haut hcol hrb u v a d hd ha had hadd

/-- (P4) as a named proposition: every sufficiently large finite group has a commutative subgroup of order `≥ m`.
It is a HYPOTHESIS of `free_colour_preserving_of_largeComm`, never an axiom. -/
def LargeCommSubgroups : Prop :=
  ∀ m : ℕ, ∃ N : ℕ, ∀ (Γ : Type) [Group Γ] [Fintype Γ], N ≤ Fintype.card Γ →
    ∃ H : Subgroup Γ, (∀ x ∈ H, ∀ y ∈ H, x * y = y * x) ∧ m ≤ Nat.card H

/-- CONDITIONAL on `LargeCommSubgroups`: the target statement (≤ form). -/
theorem free_colour_preserving_of_largeComm (hL : LargeCommSubgroups) (δ : ℝ) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ (Γ : Type) [Group Γ] [Fintype Γ], N₀ ≤ Fintype.card Γ →
    ∀ (V : Type) [Fintype V] [DecidableEq V] [MulAction Γ V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (K : Type) (C : G.EdgeLabeling K),
      (∀ (g : Γ) (v : V), g • v = v → g = 1) →
      (∀ (g : Γ) (u v : V), G.Adj u v → G.Adj (g • u) (g • v)) →
      (∀ (g : Γ) (u v : V) (h : G.Adj u v) (h' : G.Adj (g • u) (g • v)),
        C.get (g • u) (g • v) h' = C.get u v h) →
      C.IsRainbowFor (cycleGraph 4) →
      (G.edgeFinset.card : ℝ) ≤ δ * (Fintype.card V : ℝ) ^ 2 / 2 := by
  obtain ⟨N, hN⟩ := hL (cornersTheoremBound δ)
  refine ⟨N, ?_⟩
  intro Γ _ _ hΓ V _ _ _ G _ K C hfree haut hcol hrb
  obtain ⟨H, hH, hcard⟩ := hN Γ hΓ
  exact edge_bound_of_comm_subgroup δ hδ H hH hcard V G K C hfree haut hcol hrb

/-- ABELIAN CASE ONLY (separately labelled; not the target): the statement for `[CommGroup Γ]`, with
`N₀ = cornersTheoremBound δ` (Mathlib's explicit corners bound). -/
theorem free_colour_preserving_comm (δ : ℝ) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ (Γ : Type) [CommGroup Γ] [Fintype Γ], N₀ ≤ Fintype.card Γ →
    ∀ (V : Type) [Fintype V] [DecidableEq V] [MulAction Γ V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (K : Type) (C : G.EdgeLabeling K),
      (∀ (g : Γ) (v : V), g • v = v → g = 1) →
      (∀ (g : Γ) (u v : V), G.Adj u v → G.Adj (g • u) (g • v)) →
      (∀ (g : Γ) (u v : V) (h : G.Adj u v) (h' : G.Adj (g • u) (g • v)),
        C.get (g • u) (g • v) h' = C.get u v h) →
      C.IsRainbowFor (cycleGraph 4) →
      (G.edgeFinset.card : ℝ) ≤ δ * (Fintype.card V : ℝ) ^ 2 / 2 := by
  refine ⟨cornersTheoremBound δ, ?_⟩
  intro Γ _ _ hΓ V _ _ _ G _ K C hfree haut hcol hrb
  refine edge_bound_of_comm_subgroup δ hδ ⊤ (fun x _ y _ => mul_comm x y) ?_ V G K C hfree haut hcol hrb
  rw [Subgroup.card_top, Nat.card_eq_fintype_card]
  exact hΓ

end Erdos810.F4
