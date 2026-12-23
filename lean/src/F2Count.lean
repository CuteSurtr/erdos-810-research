import F2Defs

/-! # exact vertex-indexed counts (Lemmas 1.1, 1.3, 1.5 in ordered form)

Ordered triples `(x, v, w)`, `v, w ∈ N(x)`:
* `TT` : `v ≠ w` (so `|TT| = Σ_x d_x(d_x − 1)`),
* `MM` : `v ≠ w` and `v ∈ S_{χ(xw)}` (so `Δ = 2e + |MM|`),
* `OO` : `v ∉ S_{χ(xw)}` (these are the cut edges, `|OO| = Σ_c e(S_c, V∖S_c)`),
* `ZZ` / `WW` : `σ_x(v,w) = 0` / `σ_x(v,w) = 2` (ordered, i.e. `2Z` / `2W`),
* `ME` / `MN` : the triples of `MM` with `vw` an edge / a non-edge.
Nothing in this file uses properness or the rainbow condition.
-/

set_option autoImplicit false

open SimpleGraph Finset

namespace Erdos810.F2

noncomputable section
open Classical

variable {V K : Type*} [Fintype V] {G : SimpleGraph V}

/-- Ordered pairs of distinct neighbours `(x; v, w)`. -/
def TT (G : SimpleGraph V) : Finset (V × V × V) := triples fun x v w ↦ G.Adj x v ∧ G.Adj x w ∧ v ≠ w

/-- `v ≠ w` neighbours of `x` with `v ∈ S_{χ(xw)}`. -/
def MM (C : G.EdgeLabeling K) : Finset (V × V × V) :=
  triples fun x v w ↦ G.Adj x v ∧ G.Adj x w ∧ v ≠ w ∧ Meets C x w v

/-- The same with the roles of `v`, `w` exchanged. -/
def MM' (C : G.EdgeLabeling K) : Finset (V × V × V) :=
  triples fun x v w ↦ G.Adj x v ∧ G.Adj x w ∧ v ≠ w ∧ Meets C x v w

/-- Neighbours `v, w` of `x` with `v ∉ S_{χ(xw)}`. -/
def OO (C : G.EdgeLabeling K) : Finset (V × V × V) :=
  triples fun x v w ↦ G.Adj x v ∧ G.Adj x w ∧ ¬ Meets C x w v

/-- Zero incidences (σ = 0), ordered. -/
def ZZ (C : G.EdgeLabeling K) : Finset (V × V × V) :=
  triples fun x v w ↦ G.Adj x v ∧ G.Adj x w ∧ v ≠ w ∧ ¬ Meets C x w v ∧ ¬ Meets C x v w

/-- Two-incidences (σ = 2), ordered. -/
def WW (C : G.EdgeLabeling K) : Finset (V × V × V) :=
  triples fun x v w ↦ G.Adj x v ∧ G.Adj x w ∧ v ≠ w ∧ Meets C x w v ∧ Meets C x v w

/-- Triples of `MM` whose pair `vw` is an edge (apex triangles). -/
def ME (C : G.EdgeLabeling K) : Finset (V × V × V) :=
  triples fun x v w ↦ G.Adj x v ∧ G.Adj x w ∧ v ≠ w ∧ Meets C x w v ∧ G.Adj v w

/-- Triples of `MM` whose pair `vw` is not an edge. -/
def MN (C : G.EdgeLabeling K) : Finset (V × V × V) :=
  triples fun x v w ↦ G.Adj x v ∧ G.Adj x w ∧ v ≠ w ∧ Meets C x w v ∧ ¬ G.Adj v w

/-- `|TT| + Σ_x d_x = Σ_x d_x²`. -/
theorem card_TT (G : SimpleGraph V) : (TT G).card + ∑ x, G.degree x = ∑ x, G.degree x ^ 2 := by
  have hA : ∀ x v w, (v, w) ∈ (G.neighborFinset x).offDiag ↔ G.Adj x v ∧ G.Adj x w ∧ v ≠ w := by
    intro x v w
    simp [Finset.mem_offDiag, mem_neighborFinset]
  rw [TT, card_triples' _ _ hA, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.offDiag_card, G.card_neighborFinset_eq_degree]
  have := Nat.le_mul_self (G.degree x)
  rw [sq]
  omega

/-- `TT = MM ⊔ OO` (cut identity, vertex form). -/
theorem card_TT_split (C : G.EdgeLabeling K) : (TT G).card = (MM C).card + (OO C).card := by
  have hU : TT G = MM C ∪ OO C := by
    ext ⟨x, v, w⟩
    simp only [TT, MM, OO, mem_triples, Finset.mem_union]
    constructor
    · rintro ⟨h1, h2, h3⟩
      by_cases hm : Meets C x w v
      · exact Or.inl ⟨h1, h2, h3, hm⟩
      · exact Or.inr ⟨h1, h2, hm⟩
    · rintro (⟨h1, h2, h3, -⟩ | ⟨h1, h2, hm⟩)
      · exact ⟨h1, h2, h3⟩
      · refine ⟨h1, h2, ?_⟩
        rintro rfl
        exact hm (meets_self h1)
  have hD : Disjoint (MM C) (OO C) := by
    rw [Finset.disjoint_left]
    rintro ⟨x, v, w⟩ h1 h2
    simp only [MM, OO, mem_triples] at h1 h2
    exact h2.2.2 h1.2.2.2
  rw [hU, Finset.card_union_of_disjoint hD]

/-- σ-identity (Lemma 1.1, ordered): `2|MM| + |ZZ| = |TT| + |WW|`. -/
theorem card_sigma_identity (C : G.EdgeLabeling K) :
    2 * (MM C).card + (ZZ C).card = (TT G).card + (WW C).card := by
  have hswap : (MM' C).card = (MM C).card := by
    refine Finset.card_nbij' (fun p ↦ (p.1, p.2.2, p.2.1)) (fun p ↦ (p.1, p.2.2, p.2.1)) ?_ ?_ ?_ ?_
    · rintro ⟨x, v, w⟩ h
      simp only [MM, MM', mem_triples, Finset.mem_coe] at h ⊢
      exact ⟨h.2.1, h.1, Ne.symm h.2.2.1, h.2.2.2⟩
    · rintro ⟨x, v, w⟩ h
      simp only [MM, MM', mem_triples, Finset.mem_coe] at h ⊢
      exact ⟨h.2.1, h.1, Ne.symm h.2.2.1, h.2.2.2⟩
    · rintro ⟨x, v, w⟩ _
      rfl
    · rintro ⟨x, v, w⟩ _
      rfl
  have hinter : MM C ∩ MM' C = WW C := by
    ext ⟨x, v, w⟩
    simp only [MM, MM', WW, mem_triples, Finset.mem_inter]
    tauto
  have hunion : (MM C ∪ MM' C) ∪ ZZ C = TT G := by
    ext ⟨x, v, w⟩
    simp only [MM, MM', ZZ, TT, mem_triples, Finset.mem_union]
    tauto
  have hdisj : Disjoint (MM C ∪ MM' C) (ZZ C) := by
    rw [Finset.disjoint_left]
    rintro ⟨x, v, w⟩ h1 h2
    simp only [MM, MM', ZZ, mem_triples, Finset.mem_union] at h1 h2
    tauto
  have h1 := Finset.card_union_add_card_inter (MM C) (MM' C)
  have h2 := Finset.card_union_of_disjoint hdisj
  rw [hunion] at h2
  rw [hinter, hswap] at h1
  omega

/-- Triangle step (replaces Lemma 1.3 + Lemma 3.0's `A ≤ t + W_E`, with `t` eliminated):
`|ME| ≤ |ZZ| + 2|WW|`. Pointwise: for a triangle `x v w` with `v ∈ S_{χ(xw)}`,
either `σ_x(v,w) = 2`, or `σ_w(x,v) = 2`, or `σ_v(x,w) = 0`. -/
theorem card_ME_le (C : G.EdgeLabeling K) : (ME C).card ≤ (ZZ C).card + 2 * (WW C).card := by
  let f₁ : V × V × V → V × V × V := fun p ↦ (p.2.1, p.1, p.2.2)
  let f₂ : V × V × V → V × V × V := fun p ↦ (p.2.1, p.2.2, p.1)
  have hsub : ME C ⊆ ((ZZ C).image f₁ ∪ WW C) ∪ (WW C).image f₂ := by
    rintro ⟨x, v, w⟩ h
    simp only [ME, mem_triples] at h
    obtain ⟨hxv, hxw, hvw, hα, hadj⟩ := h
    rw [Finset.mem_union, Finset.mem_union]
    by_cases hβ : Meets C x v w
    · left; right
      simp only [WW, mem_triples]
      exact ⟨hxv, hxw, hvw, hα, hβ⟩
    · by_cases hγ : Meets C v w x
      · right
        rw [Finset.mem_image]
        refine ⟨(w, x, v), ?_, rfl⟩
        simp only [WW, mem_triples]
        exact ⟨hxw.symm, hadj.symm, hxv.ne, meets_comm.1 hγ, meets_comm.1 hα⟩
      · left; left
        rw [Finset.mem_image]
        refine ⟨(v, x, w), ?_, rfl⟩
        simp only [ZZ, mem_triples]
        exact ⟨hxv.symm, hadj, hxw.ne, hγ, fun h ↦ hβ (meets_comm.1 h)⟩
  have a1 := Finset.card_le_card hsub
  have a2 := Finset.card_union_le ((ZZ C).image f₁ ∪ WW C) ((WW C).image f₂)
  have a3 := Finset.card_union_le ((ZZ C).image f₁) (WW C)
  have a4 : ((ZZ C).image f₁).card ≤ (ZZ C).card := Finset.card_image_le
  have a5 : ((WW C).image f₂).card ≤ (WW C).card := Finset.card_image_le
  omega

/-- `MM = ME ⊔ MN`. -/
theorem card_MM_split (C : G.EdgeLabeling K) : (MM C).card = (ME C).card + (MN C).card := by
  have hU : MM C = ME C ∪ MN C := by
    ext ⟨x, v, w⟩
    simp only [MM, ME, MN, mem_triples, Finset.mem_union]
    tauto
  have hD : Disjoint (ME C) (MN C) := by
    rw [Finset.disjoint_left]
    rintro ⟨x, v, w⟩ h1 h2
    simp only [ME, MN, mem_triples] at h1 h2
    exact h2.2.2.2.2 h1.2.2.2.2
  rw [hU, Finset.card_union_of_disjoint hD]

/-- `Σ_x d_x = 2 e(G)`. -/
theorem sum_degree_ncard (G : SimpleGraph V) : ∑ x, G.degree x = 2 * G.edgeSet.ncard := by
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
  first
  | exact G.sum_degrees_eq_twice_card_edges
  | convert G.sum_degrees_eq_twice_card_edges using 2

/-- Cauchy–Schwarz for degrees: `(Σ_x d_x)² ≤ n · Σ_x d_x²`. -/
theorem cs_degrees (G : SimpleGraph V) :
    (∑ x, G.degree x) ^ 2 ≤ Fintype.card V * ∑ x, G.degree x ^ 2 := by
  have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset V)) (f := fun x ↦ G.degree x)
  simpa only [Finset.card_univ, Nat.cast_id] using h

end

end Erdos810.F2
