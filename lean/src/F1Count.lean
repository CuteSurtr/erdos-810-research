import F1Star

/-! # the inequality (★) in integer form

Paper wording: with col(x) = {χ(xy) : y ∈ N(x)}, Δ = Σ_{(x,v) ∈ E⃗} |col(x) ∩ col(v)|,
S₂ = Σ_x d_x², e = e(G), t = t(G) (number of triangles):
  (★)  Δ ≤ S₂/2 + e − t(G)      [χ star; exact, every n].
Integer form: 2Δ ≤ S₂ + 2e − 2t, stated in ℕ as 2Δ + 2t ≤ S₂ + 2e
(`star_inequality`) and in ℤ literally (`star_inequality_int`).

Proof: for fixed x, ordered pairs (v,v') of distinct neighbours split into
A_x = {v ∈ S_{χ(xv')}}, its swap, and the zero pairs Z_x; Lemma 0 makes A_x and swap(A_x) disjoint,
so 2 Σ_{v ∈ N(x)} |col x ∩ col v| + |Z_x| ≤ d_x² + d_x.  Every triangle has a vertex with a
zero pair (two ordered entries), so Σ_x |Z_x| ≥ 2t.
-/

set_option autoImplicit false

open SimpleGraph

namespace Erdos810.F1

variable {V K : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
  [DecidableEq K]

/-- `col C x = {χ(xy) : y ∈ N(x)}`, the set of colours at `x`. -/
def col (C : G.EdgeLabeling K) (x : V) : Finset K :=
  (G.neighborFinset x).attach.image fun y ↦ C.get x y.1 ((G.mem_neighborFinset x y.1).1 y.2)

/-- `Δ = Σ_{(x,v) ordered adjacent pair} |col(x) ∩ col(v)|`. -/
def deltaSum (C : G.EdgeLabeling K) : ℕ :=
  ∑ x, ∑ v ∈ G.neighborFinset x, (col C x ∩ col C v).card

/-- Ordered pairs `(v,v')` of distinct neighbours of `x` with `v ∈ S_{χ(xv')}`. -/
noncomputable def meetPairs (C : G.EdgeLabeling K) (x : V) : Finset (V × V) := by
  classical exact (G.neighborFinset x).offDiag.filter (fun p ↦ Meets C x p.2 p.1)

/-- Ordered zero pairs at `x`: distinct neighbours `v, v'` with `σ_x(v,v') = 0`. -/
noncomputable def zeroPairs (C : G.EdgeLabeling K) (x : V) : Finset (V × V) := by
  classical exact
    (G.neighborFinset x).offDiag.filter (fun p ↦ ¬ Meets C x p.2 p.1 ∧ ¬ Meets C x p.1 p.2)

theorem mem_col {C : G.EdgeLabeling K} {x : V} {c : K} :
    c ∈ col C x ↔ ∃ y, AdjOfColor C c x y := by
  unfold col
  constructor
  · intro h
    obtain ⟨⟨y, hy⟩, -, rfl⟩ := Finset.mem_image.1 h
    exact ⟨y, _, rfl⟩
  · rintro ⟨y, hxy, rfl⟩
    exact Finset.mem_image.2 ⟨⟨y, (G.mem_neighborFinset x y).2 hxy⟩, Finset.mem_attach _ _, rfl⟩

theorem mem_meetPairs {C : G.EdgeLabeling K} {x : V} {p : V × V} :
    p ∈ meetPairs C x ↔ G.Adj x p.1 ∧ G.Adj x p.2 ∧ p.1 ≠ p.2 ∧ Meets C x p.2 p.1 := by
  unfold meetPairs
  simp only [Finset.mem_filter, Finset.mem_offDiag, mem_neighborFinset, and_assoc]

theorem mem_zeroPairs {C : G.EdgeLabeling K} {x : V} {p : V × V} :
    p ∈ zeroPairs C x ↔
      G.Adj x p.1 ∧ G.Adj x p.2 ∧ p.1 ≠ p.2 ∧ ¬ Meets C x p.2 p.1 ∧ ¬ Meets C x p.1 p.2 := by
  unfold zeroPairs
  simp only [Finset.mem_filter, Finset.mem_offDiag, mem_neighborFinset, and_assoc]

open Classical in
/-- `|col(x) ∩ col(v)| = #{v' ∈ N(x) : v ∈ S_{χ(xv')}}` for proper χ. -/
theorem card_col_inter {C : G.EdgeLabeling K} (hp : ProperAtVertices C) (x v : V) :
    (col C x ∩ col C v).card = ((G.neighborFinset x).filter (fun v' ↦ Meets C x v' v)).card := by
  symm
  refine Finset.card_bij
    (fun v' hv' ↦ C.get x v' ((G.mem_neighborFinset x v').1 (Finset.mem_filter.1 hv').1)) ?_ ?_ ?_
  · intro v' hv'
    obtain ⟨-, hm⟩ := Finset.mem_filter.1 hv'
    obtain ⟨c, ⟨e, rfl⟩, y, hy⟩ := hm
    exact Finset.mem_inter.2 ⟨mem_col.2 ⟨v', e, rfl⟩, mem_col.2 ⟨y, hy⟩⟩
  · intro v₁ h₁ v₂ h₂ heq
    exact hp.unique_color_neighbor (x := x) ⟨_, heq⟩ ⟨_, rfl⟩
  · intro c hc
    obtain ⟨hcx, hcv⟩ := Finset.mem_inter.1 hc
    obtain ⟨v', e, rfl⟩ := mem_col.1 hcx
    exact ⟨v', Finset.mem_filter.2 ⟨(G.mem_neighborFinset x v').2 e, ⟨_, ⟨e, rfl⟩, mem_col.1 hcv⟩⟩,
      rfl⟩

/-- Per-vertex form of (★): `2 Σ_{v ∈ N(x)} |col x ∩ col v| + |Z_x| ≤ d_x² + d_x`. -/
theorem vertex_bound {C : G.EdgeLabeling K} (hp : ProperAtVertices C) (hl : LocalStar C) (x : V) :
    2 * ∑ v ∈ G.neighborFinset x, (col C x ∩ col C v).card + (zeroPairs C x).card ≤
      G.degree x ^ 2 + G.degree x := by
  classical
  -- Step 1: Σ_{v ∈ N(x)} |col x ∩ col v| ≤ d_x + |A_x|
  have h1 : ∑ v ∈ G.neighborFinset x, (col C x ∩ col C v).card ≤
      (G.neighborFinset x).card + (meetPairs C x).card := by
    have hsum : ∑ v ∈ G.neighborFinset x, (col C x ∩ col C v).card =
        ((G.neighborFinset x ×ˢ G.neighborFinset x).filter (fun p ↦ Meets C x p.2 p.1)).card := by
      simp only [card_col_inter hp, Finset.card_filter, Finset.sum_product]
    rw [hsum, ← Finset.diag_card (G.neighborFinset x)]
    refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
    intro p hp'
    rw [Finset.mem_filter, Finset.mem_product] at hp'
    rw [Finset.mem_union, Finset.mem_diag, mem_meetPairs]
    by_cases h : p.1 = p.2
    · exact Or.inl ⟨hp'.1.1, h⟩
    · exact Or.inr ⟨(G.mem_neighborFinset x p.1).1 hp'.1.1, (G.mem_neighborFinset x p.2).1 hp'.1.2,
        h, hp'.2⟩
  -- Step 2: A_x, swap(A_x), Z_x are disjoint inside the ordered distinct pairs
  have h2 : 2 * (meetPairs C x).card + (zeroPairs C x).card ≤
      (G.neighborFinset x).offDiag.card := by
    have hAB : Disjoint (meetPairs C x) ((meetPairs C x).image Prod.swap) := by
      rw [Finset.disjoint_left]
      intro p hpA hpB
      obtain ⟨q, hqA, rfl⟩ := Finset.mem_image.1 hpB
      have hq := mem_meetPairs.1 hqA
      have hq' := mem_meetPairs.1 hpA
      exact hl.meets hq.1 hq.2.1 hq.2.2.1 ⟨hq.2.2.2, hq'.2.2.2⟩
    have hABZ : Disjoint (meetPairs C x ∪ (meetPairs C x).image Prod.swap) (zeroPairs C x) := by
      rw [Finset.disjoint_left]
      intro p hp' hpZ
      have hz := mem_zeroPairs.1 hpZ
      rcases Finset.mem_union.1 hp' with hpA | hpB
      · exact hz.2.2.2.1 (mem_meetPairs.1 hpA).2.2.2
      · obtain ⟨q, hqA, rfl⟩ := Finset.mem_image.1 hpB
        exact hz.2.2.2.2 (mem_meetPairs.1 hqA).2.2.2
    have hsub : meetPairs C x ∪ (meetPairs C x).image Prod.swap ∪ zeroPairs C x ⊆
        (G.neighborFinset x).offDiag := by
      intro p hp'
      rw [Finset.mem_offDiag, mem_neighborFinset, mem_neighborFinset]
      rcases Finset.mem_union.1 hp' with hp' | hpZ
      · rcases Finset.mem_union.1 hp' with hpA | hpB
        · have hq := mem_meetPairs.1 hpA
          exact ⟨hq.1, hq.2.1, hq.2.2.1⟩
        · obtain ⟨q, hqA, rfl⟩ := Finset.mem_image.1 hpB
          have hq := mem_meetPairs.1 hqA
          exact ⟨hq.2.1, hq.1, hq.2.2.1.symm⟩
      · have hz := mem_zeroPairs.1 hpZ
        exact ⟨hz.1, hz.2.1, hz.2.2.1⟩
    have hB : ((meetPairs C x).image Prod.swap).card = (meetPairs C x).card :=
      Finset.card_image_of_injective _ Prod.swap_injective
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hABZ, Finset.card_union_of_disjoint hAB, hB] at hc
    omega
  -- Step 3: arithmetic, with |offDiag N| = d² − d
  have h3 := Finset.offDiag_card (G.neighborFinset x)
  have h4 := Nat.le_mul_self (G.neighborFinset x).card
  have hdeg : (G.neighborFinset x).card = G.degree x := G.card_neighborFinset_eq_degree x
  rw [← hdeg, sq]
  omega

/-- Summed over x: `2Δ + Σ_x |Z_x| ≤ S₂ + 2e`. -/
theorem star_sum {C : G.EdgeLabeling K} (hp : ProperAtVertices C) (hl : LocalStar C) :
    2 * deltaSum C + ∑ x, (zeroPairs C x).card ≤ ∑ x, G.degree x ^ 2 + 2 * G.edgeFinset.card := by
  have hdeg : ∑ v, G.degree v = 2 * G.edgeFinset.card := by
    convert G.sum_degrees_eq_twice_card_edges
  have h := Finset.sum_le_sum (fun x (_ : x ∈ (Finset.univ : Finset V)) ↦ vertex_bound hp hl x)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hdeg] at h
  exact h

/-- Lemma 2.2 (triangle deficit): in a triangle {a,b,c} some vertex has its opposite pair as a
zero pair (both orders). -/
theorem triangle_zero {C : G.EdgeLabeling K} (hl : LocalStar C) {a b c : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) :
    (¬ Meets C a c b ∧ ¬ Meets C a b c) ∨ (¬ Meets C b c a ∧ ¬ Meets C b a c) ∨
      (¬ Meets C c b a ∧ ¬ Meets C c a b) := by
  have ha := hl.meets hab hac hbc.ne
  have hb := hl.meets hab.symm hbc hac.ne
  have hc := hl.meets hac.symm hbc.symm hab.ne
  have e1 : Meets C b a c ↔ Meets C a b c := ⟨Meets.swap, Meets.swap⟩
  have e2 : Meets C c b a ↔ Meets C b c a := ⟨Meets.swap, Meets.swap⟩
  have e3 : Meets C c a b ↔ Meets C a c b := ⟨Meets.swap, Meets.swap⟩
  tauto

/-- `2t(G) ≤ Σ_x |Z_x|`. -/
theorem two_triangles_le {C : G.EdgeLabeling K} (hl : LocalStar C) :
    2 * (G.cliqueFinset 3).card ≤ ∑ x, (zeroPairs C x).card := by
  have hσ : ((Finset.univ : Finset V).sigma fun x ↦ zeroPairs C x).card =
      ∑ x, (zeroPairs C x).card := Finset.card_sigma _ _
  rw [← hσ]
  set W := ((Finset.univ : Finset V).sigma fun x ↦ zeroPairs C x).filter
    (fun p ↦ G.Adj p.2.1 p.2.2) with hW
  have hmemW : ∀ {x v v' : V}, G.Adj x v → G.Adj x v' → G.Adj v v' → ¬ Meets C x v' v →
      ¬ Meets C x v v' → (⟨x, (v, v')⟩ : Σ _ : V, V × V) ∈ W := by
    intro x v v' hxv hxv' hvv' h1 h2
    rw [hW, Finset.mem_filter, Finset.mem_sigma, mem_zeroPairs]
    exact ⟨⟨Finset.mem_univ _, hxv, hxv', hvv'.ne, h1, h2⟩, hvv'⟩
  have hmaps : ∀ p ∈ W, ({p.1, p.2.1, p.2.2} : Finset V) ∈ G.cliqueFinset 3 := by
    intro p hp
    rw [hW, Finset.mem_filter, Finset.mem_sigma, mem_zeroPairs] at hp
    rw [mem_cliqueFinset_iff, is3Clique_triple_iff]
    exact ⟨hp.1.2.1, hp.1.2.2.1, hp.2⟩
  have hfib : ∀ s ∈ G.cliqueFinset 3,
      2 ≤ (W.filter (fun p ↦ ({p.1, p.2.1, p.2.2} : Finset V) = s)).card := by
    intro s hs
    rw [mem_cliqueFinset_iff, is3Clique_iff] at hs
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := hs
    have key : ∀ {x v v' : V}, G.Adj x v → G.Adj x v' → G.Adj v v' → ¬ Meets C x v' v →
        ¬ Meets C x v v' → ({x, v, v'} : Finset V) = {a, b, c} →
        2 ≤ (W.filter (fun p ↦ ({p.1, p.2.1, p.2.2} : Finset V) = {a, b, c})).card := by
      intro x v v' hxv hxv' hvv' h1 h2 hs
      have hs' : ({x, v', v} : Finset V) = {a, b, c} := by
        rw [← hs]; ext y; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      have m1 : (⟨x, (v, v')⟩ : Σ _ : V, V × V) ∈
          W.filter (fun p ↦ ({p.1, p.2.1, p.2.2} : Finset V) = {a, b, c}) :=
        Finset.mem_filter.2 ⟨hmemW hxv hxv' hvv' h1 h2, hs⟩
      have m2 : (⟨x, (v', v)⟩ : Σ _ : V, V × V) ∈
          W.filter (fun p ↦ ({p.1, p.2.1, p.2.2} : Finset V) = {a, b, c}) :=
        Finset.mem_filter.2 ⟨hmemW hxv' hxv hvv'.symm h2 h1, hs'⟩
      have hne : (⟨x, (v, v')⟩ : Σ _ : V, V × V) ≠ ⟨x, (v', v)⟩ :=
        fun h ↦ hvv'.ne (congrArg (fun p : Σ _ : V, V × V ↦ p.2.1) h)
      have := Finset.one_lt_card.2 ⟨_, m1, _, m2, hne⟩
      omega
    rcases triangle_zero hl hab hac hbc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact key hab hac hbc h1 h2 rfl
    · exact key hab.symm hbc hac h1 h2
        (by ext y; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
    · exact key hac.symm hbc.symm hab h1 h2
        (by ext y; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
  calc 2 * (G.cliqueFinset 3).card = ∑ _s ∈ G.cliqueFinset 3, 2 := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ s ∈ G.cliqueFinset 3, (W.filter (fun p ↦ ({p.1, p.2.1, p.2.2} : Finset V) = s)).card :=
        Finset.sum_le_sum hfib
    _ = W.card := (Finset.card_eq_sum_card_fiberwise
        (f := fun p : Σ _ : V, V × V ↦ ({p.1, p.2.1, p.2.2} : Finset V)) (s := W)
        (t := G.cliqueFinset 3) (by intro p hp; exact hmaps p hp)).symm
    _ ≤ _ := Finset.card_le_card (Finset.filter_subset _ _)

/-- **(F-b) (★) in integer form.** If χ is proper and star, then
`2Δ + 2t(G) ≤ S₂ + 2e`, i.e. `2Δ ≤ S₂ + 2e − 2t(G)`. -/
theorem star_inequality {C : G.EdgeLabeling K} (hs : IsStar C) :
    2 * deltaSum C + 2 * (G.cliqueFinset 3).card ≤
      ∑ x, G.degree x ^ 2 + 2 * G.edgeFinset.card := by
  have hl := (isStar_iff_localStar hs.1).1 hs
  have h1 := star_sum hs.1 hl
  have h2 := two_triangles_le hl
  omega

/-- **(F-b)**, literal ℤ form: `2Δ ≤ S₂ + 2e − 2t(G)`. -/
theorem star_inequality_int {C : G.EdgeLabeling K} (hs : IsStar C) :
    (2 * deltaSum C : ℤ) ≤
      ∑ x, (G.degree x : ℤ) ^ 2 + 2 * G.edgeFinset.card - 2 * (G.cliqueFinset 3).card := by
  have h := star_inequality hs
  zify at h
  linarith

end Erdos810.F1
