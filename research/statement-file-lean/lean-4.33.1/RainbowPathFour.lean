import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Combinatorics.SimpleGraph.Triangle.Tripartite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Choose.Cast

/-!
# Colorings in which every path with three edges is rainbow

`RainbowPathFour.exists_forall_not_rainbow`: for every `ε > 0` and every `c`, if `n` is large then no
graph with `n` vertices and at least `ε n²` edges has an edge coloring with at most `c n` colors in
which every path with three edges gets three different colors.

The argument is the usual one for induced matchings. Let `t` be the set of triples `(a, b, k)` where
`a b` is an edge with color `k` and both ends have degree at least three. Two edges at a vertex have
different colors if one of the other ends has degree at least three, and two edges of the same color
are not joined by an edge of the graph. So the tripartite graph on vertices, vertices and colors in
which every `(a, b, k) ∈ t` spans a triangle has no other triangles and its triangles are edge
disjoint. It has at least `2 m - 4 n` and at most `n²` triangles, where `m` is the number of edges,
and Mathlib's triangle removal lemma gives a contradiction for large `n`.
-/

open Finset SimpleGraph SimpleGraph.TripartiteFromTriangles

namespace RainbowPathFour

variable {V K : Type*}

/-- Every path `a b p q` with three edges gets three different colors. -/
def Rainbow (G : SimpleGraph V) (C : G.edgeSet → K) : Prop :=
  ∀ (a b p q : V) (hab : G.Adj a b) (hbp : G.Adj b p) (hpq : G.Adj p q), a ≠ p → a ≠ q → b ≠ q →
    C ⟨s(a, b), hab⟩ ≠ C ⟨s(b, p), hbp⟩ ∧ C ⟨s(a, b), hab⟩ ≠ C ⟨s(p, q), hpq⟩ ∧
      C ⟨s(b, p), hbp⟩ ≠ C ⟨s(p, q), hpq⟩

/-- `HasColor C a b k` says that `a b` is an edge with color `k`. -/
def HasColor {G : SimpleGraph V} (C : G.edgeSet → K) (a b : V) (k : K) : Prop :=
  ∃ h : G.Adj a b, C ⟨s(a, b), h⟩ = k

variable {G : SimpleGraph V} {C : G.edgeSet → K} {a b a' b' p q : V} {k k' k₁ k₂ k₃ : K}

lemma HasColor.symm (h : HasColor C a b k) : HasColor C b a k := by
  obtain ⟨h, rfl⟩ := h
  exact ⟨h.symm, congrArg C (Subtype.ext Sym2.eq_swap)⟩

lemma HasColor.unique (h : HasColor C a b k) (h' : HasColor C a b k') : k = k' := by
  obtain ⟨_, rfl⟩ := h
  obtain ⟨_, rfl⟩ := h'
  rfl

lemma Rainbow.ne (hC : Rainbow G C) (h₁ : HasColor C a b k₁) (h₂ : HasColor C b p k₂)
    (h₃ : HasColor C p q k₃) (hap : a ≠ p) (haq : a ≠ q) (hbq : b ≠ q) :
    k₁ ≠ k₂ ∧ k₁ ≠ k₃ ∧ k₂ ≠ k₃ := by
  obtain ⟨h₁, rfl⟩ := h₁
  obtain ⟨h₂, rfl⟩ := h₂
  obtain ⟨h₃, rfl⟩ := h₃
  exact hC a b p q h₁ h₂ h₃ hap haq hbq

section
open scoped Classical
variable [Fintype V]

lemma exists_third (h : 3 ≤ G.degree a) (x y : V) : ∃ z, G.Adj a z ∧ z ≠ x ∧ z ≠ y := by
  have hlt : #({x, y} : Finset V) < #(G.neighborFinset a) := by
    rw [G.card_neighborFinset_eq_degree]
    exact (card_le_two).trans_lt h
  obtain ⟨z, hz, hz'⟩ := exists_mem_notMem_of_card_lt_card hlt
  simp only [mem_insert, mem_singleton, not_or] at hz'
  exact ⟨z, by simpa using hz, hz'.1, hz'.2⟩

/-- Two edges at a vertex `a` have different colors if one of the other endpoints has degree at
least three. -/
lemma Rainbow.eq_of_same_color (hC : Rainbow G C) (hb : 3 ≤ G.degree b) (h : HasColor C a b k)
    (h' : HasColor C a b' k) : b = b' := by
  by_contra hne
  obtain ⟨z, hz, hza, hzb'⟩ := exists_third hb a b'
  exact (hC.ne h'.symm h ⟨hz, rfl⟩ (Ne.symm hne) (Ne.symm hzb') (Ne.symm hza)).1 rfl

variable [Fintype K]

/-- The triples `(a, b, k)` where `a b` is an edge with color `k` and both ends have degree at
least three. -/
noncomputable def triples (G : SimpleGraph V) (C : G.edgeSet → K) : Finset (V × V × K) :=
  univ.filter fun x ↦ HasColor C x.1 x.2.1 x.2.2 ∧ 3 ≤ G.degree x.1 ∧ 3 ≤ G.degree x.2.1

lemma mem_triples :
    (a, b, k) ∈ triples G C ↔ HasColor C a b k ∧ 3 ≤ G.degree a ∧ 3 ≤ G.degree b := by
  simp [triples]

lemma Rainbow.explicitDisjoint (hC : Rainbow G C) : ExplicitDisjoint (triples G C) where
  inj₀ a b k a' h h' := by
    rw [mem_triples] at h h'
    exact hC.eq_of_same_color h.2.1 h.1.symm h'.1.symm
  inj₁ a b k b' h h' := by
    rw [mem_triples] at h h'
    exact hC.eq_of_same_color h.2.2 h.1 h'.1
  inj₂ a b k k' h h' := by
    rw [mem_triples] at h h'
    exact h.1.unique h'.1

lemma Rainbow.noAccidental (hC : Rainbow G C) : NoAccidental (triples G C) where
  eq_or_eq_or_eq a a' b b' k k' h₁ h₂ h₃ := by
    rw [mem_triples] at h₁ h₂ h₃
    by_contra! hne
    obtain ⟨haa', hbb', -⟩ := hne
    by_cases hx : a' = b'
    · subst hx
      exact h₃.1.1.ne' (hC.eq_of_same_color h₁.2.2 h₁.1 h₂.1.symm)
    · exact (hC.ne h₁.1 h₃.1.symm h₂.1 (Ne.symm haa') hx hbb').2.1 rfl

lemma card_triples_le : #(triples G C) ≤ Fintype.card V ^ 2 := by
  have hinj : Set.InjOn (fun x : V × V × K ↦ (x.1, x.2.1)) (triples G C) := by
    rintro ⟨a, b, k⟩ h ⟨a', b', k'⟩ h' hh
    simp only [Prod.mk.injEq] at hh
    obtain ⟨rfl, rfl⟩ := hh
    rw [mem_coe, mem_triples] at h h'
    rw [h.1.unique h'.1]
  calc #(triples G C) ≤ #(univ : Finset (V × V)) :=
        card_le_card_of_injOn _ (fun _ _ ↦ mem_univ _) hinj
    _ = Fintype.card V ^ 2 := by rw [card_univ, Fintype.card_prod, sq]

lemma card_low_le : #{x : V × V | G.Adj x.1 x.2 ∧ G.degree x.1 < 3} ≤ 2 * Fintype.card V := by
  rw [← card_univ]
  refine card_le_mul_card_image_of_maps_to (f := Prod.fst) (fun _ _ ↦ mem_univ _) 2 fun v _ ↦ ?_
  by_cases hv : G.degree v < 3
  · calc _ ≤ #(G.neighborFinset v) := by
          refine card_le_card_of_injOn Prod.snd ?_ ?_
          · rintro ⟨x, y⟩ h
            simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at h
            obtain ⟨⟨h, -⟩, rfl⟩ := h
            simpa using h
          · rintro ⟨x, y⟩ h ⟨x', y'⟩ h' hh
            simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at h h' hh
            rw [h.2, h'.2, hh]
      _ ≤ 2 := by rw [G.card_neighborFinset_eq_degree]; omega
  · refine (card_eq_zero.mpr (filter_eq_empty_iff.mpr ?_)).trans_le (Nat.zero_le _)
    rintro ⟨x, y⟩ h rfl
    simp only [mem_filter, mem_univ, true_and] at h
    exact hv h.2

lemma two_mul_card_edgeFinset_le (C : G.edgeSet → K) :
    2 * #G.edgeFinset ≤ #(triples G C) + 4 * Fintype.card V := by
  have h₀ : 2 * #G.edgeFinset = #(univ.filter fun x : V × V ↦ G.Adj x.1 x.2) :=
    G.two_mul_card_edgeFinset.trans (congrArg card (filter_congr fun _ _ ↦ Iff.rfl))
  let A : Finset (V × V) := {x | G.Adj x.1 x.2 ∧ G.degree x.1 < 3}
  have hA : #A ≤ 2 * Fintype.card V := card_low_le
  have hsub : (univ.filter fun x : V × V ↦ G.Adj x.1 x.2) ⊆
      (triples G C).image (fun x ↦ (x.1, x.2.1)) ∪ (A ∪ A.image Prod.swap) := by
    rintro ⟨x, y⟩ h
    simp only [mem_filter, mem_univ, true_and] at h
    by_cases hx : G.degree x < 3
    · exact mem_union_right _ (mem_union_left _ (by simp [A, h, hx]))
    by_cases hy : G.degree y < 3
    · refine mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨(y, x), ?_, rfl⟩))
      simp [A, h.symm, hy]
    · refine mem_union_left _ (mem_image.mpr ⟨(x, y, C ⟨s(x, y), h⟩), ?_, rfl⟩)
      exact mem_triples.mpr ⟨⟨h, rfl⟩, not_lt.mp hx, not_lt.mp hy⟩
  have h₁ := (card_le_card hsub).trans (card_union_le _ _)
  have h₂ := card_union_le A (A.image Prod.swap)
  have h₃ : #(A.image Prod.swap) ≤ #A := card_image_le
  have h₄ : #((triples G C).image fun x ↦ (x.1, x.2.1)) ≤ #(triples G C) := card_image_le
  rw [h₀]
  omega

/-- The quantitative form. If the edges of a graph with `n` vertices and at least `ε n² / 2 + 2 n`
edges are colored with at most `(L - 2) n` colors so that every path with three edges is rainbow,
then `n` is bounded in terms of `ε` and `L`. -/
theorem Rainbow.removal_bound (hC : Rainbow G C) {ε L : ℝ} (hL : 0 < L)
    (hK : 2 * (Fintype.card V : ℝ) + Fintype.card K ≤ L * Fintype.card V)
    (hm : ε * (Fintype.card V : ℝ) ^ 2 + 4 * Fintype.card V ≤ 2 * #G.edgeFinset) :
    triangleRemovalBound (ε / L ^ 2) * (Fintype.card V : ℝ) ^ 3 ≤ (Fintype.card V : ℝ) ^ 2 := by
  have := hC.explicitDisjoint
  have := hC.noAccidental
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hlow : (2 * #G.edgeFinset : ℝ) ≤ #(triples G C) + 4 * n := by
    rw [hn]
    exact_mod_cast two_mul_card_edgeFinset_le C
  have hN : ((Fintype.card V + Fintype.card V + Fintype.card K : ℕ) : ℝ) ≤ L * n := by
    push_cast
    rw [← hn]
    linarith
  rcases le_or_gt ε 0 with hε | hε
  · have hb : triangleRemovalBound (ε / L ^ 2) ≤ 0 :=
      triangleRemovalBound_nonpos (div_nonpos_of_nonpos_of_nonneg hε (by positivity))
    have : triangleRemovalBound (ε / L ^ 2) * n ^ 3 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hb (by positivity)
    exact this.trans (by positivity)
  have hfar : (graph (triples G C)).FarFromTriangleFree (ε / L ^ 2) := by
    refine farFromTriangleFree (t := triples G C) ?_
    push_cast
    have hsq : ((Fintype.card V : ℝ) + Fintype.card V + Fintype.card K) ^ 2 ≤ (L * n) ^ 2 := by
      push_cast at hN
      gcongr
    calc ε / L ^ 2 * ((Fintype.card V : ℝ) + Fintype.card V + Fintype.card K) ^ 2
        ≤ ε / L ^ 2 * (L * n) ^ 2 := by gcongr
      _ = ε * n ^ 2 := by field_simp
      _ ≤ (#(triples G C) : ℝ) := by linarith
  have hcount := hfar.le_card_cliqueFinset
  rw [card_triangles] at hcount
  have hb : 0 < triangleRemovalBound (ε / L ^ 2) := triangleRemovalBound_pos (by positivity)
  have hcard : n ≤ Fintype.card (V ⊕ V ⊕ K) := by
    rw [hn]
    simp only [Fintype.card_sum]
    push_cast
    linarith [(Nat.cast_nonneg (Fintype.card V) : (0 : ℝ) ≤ _),
      (Nat.cast_nonneg (Fintype.card K) : (0 : ℝ) ≤ _)]
  calc triangleRemovalBound (ε / L ^ 2) * n ^ 3
      ≤ triangleRemovalBound (ε / L ^ 2) * (Fintype.card (V ⊕ V ⊕ K) : ℝ) ^ 3 := by gcongr
    _ ≤ (#(triples G C) : ℝ) := hcount
    _ ≤ n ^ 2 := by rw [hn]; exact_mod_cast card_triples_le

end

/-- For fixed `ε > 0` and `c`, if `n` is large then no graph with `n` vertices and at least `ε n²`
edges has an edge coloring with at most `c n` colors in which every path with three edges gets
three different colors. -/
theorem exists_forall_not_rainbow (ε : ℝ) (hε : 0 < ε) (c : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ r : ℕ, r ≤ c * n → ∀ (G : SimpleGraph (Fin n))
      (C : G.edgeSet → Fin r), ε * (n : ℝ) ^ 2 ≤ G.edgeSet.ncard → ¬ Rainbow G C := by
  classical
  set L : ℝ := c + 2 with hL
  have hLpos : 0 < L := by positivity
  have hb : 0 < triangleRemovalBound (ε / L ^ 2) := triangleRemovalBound_pos (by positivity)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (4 / ε)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (1 / triangleRemovalBound (ε / L ^ 2))
  refine ⟨max 1 (max N₁ N₂), fun n hn r hr G C hm hC ↦ ?_⟩
  simp only [max_le_iff] at hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn.1
  have hn₁ : 4 / ε < n := hN₁.trans_le (by exact_mod_cast hn.2.1)
  have hn₂ : 1 / triangleRemovalBound (ε / L ^ 2) < n := hN₂.trans_le (by exact_mod_cast hn.2.2)
  have hedge : (G.edgeSet.ncard : ℝ) = #G.edgeFinset := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset]
  rw [hedge] at hm
  have h4 : 4 < ε * n := by rwa [div_lt_iff₀' hε] at hn₁
  have hrem := hC.removal_bound (ε := ε) (L := L) hLpos
    (by
      simp only [Fintype.card_fin]
      have : (r : ℝ) ≤ c * n := by exact_mod_cast hr
      rw [hL]; linarith)
    (by
      simp only [Fintype.card_fin]
      have : 4 * (n : ℝ) ≤ ε * n ^ 2 := by nlinarith
      linarith)
  simp only [Fintype.card_fin] at hrem
  have h1 : 1 < triangleRemovalBound (ε / L ^ 2) * n := by rwa [div_lt_iff₀' hb] at hn₂
  have : (n : ℝ) ^ 2 < triangleRemovalBound (ε / L ^ 2) * n ^ 3 := by
    have hsq : 0 < (n : ℝ) ^ 2 := by positivity
    nlinarith
  linarith

end RainbowPathFour

#print axioms RainbowPathFour.exists_forall_not_rainbow
