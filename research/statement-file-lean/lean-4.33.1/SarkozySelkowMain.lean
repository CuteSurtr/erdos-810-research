import SarkozySelkowRegularity

/-!
# Rainbow copies of a connected bipartite graph, part 3: the theorem

Take a regular partition of `G`. Call an edge good if it joins two parts that form a uniform dense
pair and each end has many neighbors in the part of the other end. Most edges are good
(`card_good`). If every copy of `L` is rainbow, then a vertex is in a bounded number of good edges of
the same color (`star_bound`). So some color `k` has linearly many good edges, and some good edge of
color `k` joins two parts that both have a positive proportion of vertices in such edges. Now
`exists_pair` gives edges `a b` and `c d` of color `k` with `b c` an edge, such that a large complete
bipartite graph minus the edge `a d` contains them, and `L` has a copy there that is not rainbow.
-/

open Finset SimpleGraph

namespace SarkozySelkow

open scoped Classical

section Good
variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
  {P : Finpartition (univ : Finset α)} {e β η : ℝ} {x y : α}

/-- The edges of `G` between two different parts that form a uniform dense pair, with both ends
having many neighbors on the other side. -/
def Good (P : Finpartition (univ : Finset α)) (G : SimpleGraph α) [DecidableRel G.Adj] (e β : ℝ)
    (x y : α) : Prop :=
  G.Adj x y ∧ ∃ U ∈ P.parts, ∃ V ∈ P.parts, x ∈ U ∧ y ∈ V ∧ U ≠ V ∧ G.IsUniform e U V ∧
    β + e ≤ G.edgeDensity U V ∧ β * #V ≤ #{v ∈ V | G.Adj v x} ∧ β * #U ≤ #{u ∈ U | G.Adj u y}

theorem Good.symm (h : Good P G e β x y) : Good P G e β y x := by
  obtain ⟨hxy, U, hU, V, hV, hx, hy, hne, hu, hd, h₁, h₂⟩ := h
  exact ⟨hxy.symm, V, hV, U, hU, hy, hx, hne.symm, hu.symm, by rwa [edgeDensity_comm], h₂, h₁⟩

theorem card_atypical_le (he : 0 ≤ e) (he1 : e ≤ 1) :
    (#{p : α × α | ∃ U ∈ P.parts, ∃ V ∈ P.parts, p.1 ∈ U ∧ p.2 ∈ V ∧ G.IsUniform e U V ∧
      β + e ≤ G.edgeDensity U V ∧ (#{v ∈ V | G.Adj v p.1} : ℝ) < β * #V} : ℝ) ≤
      e * (Fintype.card α : ℝ) ^ 2 := by
  let Z : Finset α × Finset α → Finset (α × α) := fun W ↦
    if G.IsUniform e W.1 W.2 ∧ β + e ≤ G.edgeDensity W.1 W.2 then
      {x ∈ W.1 | (#{v ∈ W.2 | G.Adj v x} : ℝ) < β * #W.2} ×ˢ W.2 else ∅
  have hsub : ({p : α × α | ∃ U ∈ P.parts, ∃ V ∈ P.parts, p.1 ∈ U ∧ p.2 ∈ V ∧
      G.IsUniform e U V ∧ β + e ≤ G.edgeDensity U V ∧
      (#{v ∈ V | G.Adj v p.1} : ℝ) < β * #V} : Finset (α × α)) ⊆
      (P.parts ×ˢ P.parts).biUnion Z := by
    rintro ⟨x, y⟩ hp
    obtain ⟨U, hU, V, hV, hx, hy, hu, hd, hlt⟩ := (mem_filter.mp hp).2
    refine mem_biUnion.mpr ⟨(U, V), mem_product.mpr ⟨hU, hV⟩, ?_⟩
    simp only [Z, if_pos (⟨hu, hd⟩ : G.IsUniform e U V ∧ β + e ≤ G.edgeDensity U V)]
    exact mem_product.mpr ⟨mem_filter.mpr ⟨hx, hlt⟩, hy⟩
  have hZ : ∀ W ∈ P.parts ×ˢ P.parts, (#(Z W) : ℝ) ≤ e * ((#W.1 : ℝ) * #W.2) := by
    rintro ⟨U, V⟩ -
    by_cases h : G.IsUniform e U V ∧ β + e ≤ G.edgeDensity U V
    · simp only [Z, if_pos h, card_product]
      push_cast
      have hfew : (#{x ∈ U | (#{v ∈ V | G.Adj v x} : ℝ) < β * #V} : ℝ) ≤ #U * e :=
        few_atypical h.1.symm (by rw [edgeDensity_comm]; exact h.2) Subset.rfl
          (mul_le_of_le_one_right (Nat.cast_nonneg _) he1)
      calc _ ≤ (#U * e) * (#V : ℝ) := by gcongr
        _ = _ := by ring
    · simp only [Z, if_neg h, card_empty, Nat.cast_zero]
      positivity
  have hsum : ∑ U ∈ P.parts, (#U : ℝ) = Fintype.card α := by
    rw [← Nat.cast_sum, P.sum_card_parts, card_univ]
  calc _ ≤ (#((P.parts ×ˢ P.parts).biUnion Z) : ℝ) := by exact_mod_cast card_le_card hsub
    _ ≤ ∑ W ∈ P.parts ×ˢ P.parts, (#(Z W) : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ W ∈ P.parts ×ˢ P.parts, e * ((#W.1 : ℝ) * #W.2) := sum_le_sum hZ
    _ = e * (Fintype.card α : ℝ) ^ 2 := by
        have hprod : ∑ W ∈ P.parts ×ˢ P.parts, ((#W.1 : ℝ) * #W.2) =
            (∑ U ∈ P.parts, (#U : ℝ)) * ∑ V ∈ P.parts, (#V : ℝ) := by
          rw [sum_mul_sum]
          exact sum_product' P.parts P.parts fun U V ↦ (#U : ℝ) * #V
        rw [← mul_sum, hprod, hsum, sq]

/-- Few edges are not good. -/
theorem card_good [Nonempty α] (hP : P.IsEquipartition) (hPu : P.IsUniform G e) (he : 0 < e)
    (he1 : e ≤ 1) (hβ : 0 ≤ β) (hη : 0 < η) (hparts : 4 / η ≤ #P.parts) :
    (2 * #G.edgeFinset : ℝ) ≤ #{p : α × α | Good P G e β p.1 p.2} +
      (4 * e + η / 2 + 4 * (β + e) + 2 * e) * (Fintype.card α : ℝ) ^ 2 := by
  let N : Finset (α × α) := (P.nonUniforms G e).biUnion fun (U, V) ↦ U ×ˢ V
  let O : Finset (α × α) := P.parts.biUnion offDiag
  let Sp : Finset (α × α) := (P.sparsePairs G (β + e)).biUnion fun (U, V) ↦ G.interedges U V
  let A : Finset (α × α) := {p : α × α | ∃ U ∈ P.parts, ∃ V ∈ P.parts, p.1 ∈ U ∧ p.2 ∈ V ∧
    G.IsUniform e U V ∧ β + e ≤ G.edgeDensity U V ∧ (#{v ∈ V | G.Adj v p.1} : ℝ) < β * #V}
  have hN : (#N : ℝ) < 4 * e * (#(univ : Finset α) : ℝ) ^ 2 :=
    hP.sum_nonUniforms_lt univ_nonempty he hPu
  have hO : (#O : ℝ) ≤ η / 2 * (#(univ : Finset α) : ℝ) ^ 2 :=
    hP.card_biUnion_offDiag_le hη hparts
  have hSp : (#Sp : ℝ) ≤ 4 * (β + e) * (#(univ : Finset α) : ℝ) ^ 2 :=
    hP.card_interedges_sparsePairs_le (G := G) (by positivity)
  have hA : (#A : ℝ) ≤ e * (Fintype.card α : ℝ) ^ 2 := card_atypical_le he.le he1
  have hA' : #(A.image Prod.swap) ≤ #A := card_image_le
  have hsub : (univ.filter fun p : α × α ↦ G.Adj p.1 p.2) ⊆
      ({p : α × α | Good P G e β p.1 p.2} : Finset (α × α)) ∪
        (N ∪ (O ∪ (Sp ∪ (A ∪ A.image Prod.swap)))) := by
    rintro ⟨x, y⟩ h
    have hxy : G.Adj x y := (mem_filter.mp h).2
    obtain ⟨U, hU, hx⟩ := P.exists_mem (mem_univ x)
    obtain ⟨V, hV, hy⟩ := P.exists_mem (mem_univ y)
    by_cases hUV : U = V
    · subst hUV
      exact mem_union_right _ (mem_union_right _ (mem_union_left _
        (mem_biUnion.mpr ⟨U, hU, mem_offDiag.mpr ⟨hx, hy, hxy.ne⟩⟩)))
    by_cases hu : G.IsUniform e U V
    swap
    · exact mem_union_right _ (mem_union_left _ (mem_biUnion.mpr
        ⟨(U, V), (P.mk_mem_nonUniforms G).mpr ⟨hU, hV, hUV, hu⟩, mem_product.mpr ⟨hx, hy⟩⟩))
    by_cases hd : β + e ≤ G.edgeDensity U V
    swap
    · exact mem_union_right _ (mem_union_right _ (mem_union_right _ (mem_union_left _
        (mem_biUnion.mpr ⟨(U, V), (P.mk_mem_sparsePairs G U V (β + e)).mpr
          ⟨hU, hV, hUV, not_le.mp hd⟩, (G.mk_mem_interedges_iff).mpr ⟨hx, hy, hxy⟩⟩))))
    by_cases h₁ : β * #V ≤ #{v ∈ V | G.Adj v x}
    swap
    · refine mem_union_right _ (mem_union_right _ (mem_union_right _ (mem_union_right _
        (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, ?_⟩)))))
      exact ⟨U, hU, V, hV, hx, hy, hu, hd, not_le.mp h₁⟩
    by_cases h₂ : β * #U ≤ #{u ∈ U | G.Adj u y}
    swap
    · refine mem_union_right _ (mem_union_right _ (mem_union_right _ (mem_union_right _
        (mem_union_right _ (mem_image.mpr ⟨(y, x), mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩)))))
      exact ⟨V, hV, U, hU, hy, hx, hu.symm, by rw [edgeDensity_comm]; exact hd, not_le.mp h₂⟩
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,
      ⟨hxy, U, hU, V, hV, hx, hy, hUV, hu, hd, h₁, h₂⟩⟩)
  have hcard : 2 * #G.edgeFinset ≤ #{p : α × α | Good P G e β p.1 p.2} +
      (#N + (#O + (#Sp + (#A + #A)))) := by
    have h₀ : 2 * #G.edgeFinset = #(univ.filter fun p : α × α ↦ G.Adj p.1 p.2) :=
      G.two_mul_card_edgeFinset.trans (congrArg card (filter_congr fun _ _ ↦ Iff.rfl))
    rw [h₀]
    refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
    refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
    refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
    refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
    exact (card_union_le _ _).trans (Nat.add_le_add_left hA' _)
  have hcard' : (2 * #G.edgeFinset : ℝ) ≤ #{p : α × α | Good P G e β p.1 p.2} +
      (#N + (#O + (#Sp + (#A + #A)))) := by exact_mod_cast hcard
  rw [card_univ] at hN hO hSp
  nlinarith

end Good

/-- The good edges of color `k`. -/
def GoodColor {α K : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (P : Finpartition (univ : Finset α)) (C : G.edgeSet → K) (e β : ℝ) (k : K) (x y : α) : Prop :=
  Good P G e β x y ∧ HasColor C x y k

section Main
variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
  {P : Finpartition (univ : Finset α)} {e β θ ε c : ℝ} {W K : Type*} [Fintype W]
  {L : SimpleGraph W} {col : L.Coloring Bool} {a₀ b₀ c₀ d₀ : W} {C : G.edgeSet → K} {K₀ : ℕ}

/-- In a coloring in which every copy of `L` is rainbow, no vertex is in many good edges of the same
color. -/
theorem star_bound (hC : Rainbow C L) (hab₀ : L.Adj a₀ b₀) (hcb₀ : L.Adj c₀ b₀)
    (hcd₀ : L.Adj c₀ d₀) (had₀ : ¬ L.Adj a₀ d₀) (ha₀ : col a₀ = true) (hb₀ : col b₀ = false)
    (hc₀ : col c₀ = true) (hd₀ : col d₀ = false) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hK : (Fintype.card W + 3 : ℝ) ≤ K₀ * β)
    (hsize : ∀ U ∈ P.parts, K₀ * (2 ^ K₀ * (Fintype.card W + 2)) ≤ #U) (k : K) (x : α) :
    #{y | GoodColor P C e β k x y} ≤ K₀ := by
  have hac₀ : a₀ ≠ c₀ := by rintro rfl; exact had₀ hcd₀
  have hbd₀ : b₀ ≠ d₀ := by rintro rfl; exact had₀ hab₀
  by_contra! h
  obtain ⟨I, hI, hIcard⟩ := exists_subset_card_eq h.le
  obtain ⟨U, hU, hxU⟩ := P.exists_mem (mem_univ x)
  have hdeg : ∀ i ∈ I, β * #U ≤ #{u ∈ U | G.Adj u i} := by
    intro i hi
    obtain ⟨⟨-, U', hU', V', hV', hxU', hiV', -, -, -, -, h₂⟩, -⟩ := (mem_filter.mp (hI hi)).2
    rwa [P.eq_of_mem_parts hU hU' hxU hxU']
  obtain ⟨T, hTI, hTc, S, hSU, hSc, hTS⟩ := exists_complete (G := G) hIcard hβ
    hβ1 hK (hsize U hU) hdeg
  have hxT : ∀ i ∈ T, HasColor C x i k := fun i hi ↦ (mem_filter.mp (hI (hTI hi))).2.2
  have hSx : #S - 1 ≤ #(S.erase x) := pred_card_le_card_erase
  obtain ⟨a, haS⟩ : (S.erase x).Nonempty := card_pos.mp (by omega)
  obtain ⟨b, hb, d, hd, hbd⟩ := one_lt_card.mp (by omega : 1 < #T)
  have hSa : #(S.erase x) - 1 ≤ #((S.erase x).erase a) := pred_card_le_card_erase
  have hTb : #T - 1 ≤ #(T.erase b) := pred_card_le_card_erase
  have hTd : #(T.erase b) - 1 ≤ #((T.erase b).erase d) := pred_card_le_card_erase
  have hAS : ∀ {v}, v ∈ (S.erase x).erase a → v ∈ S := fun hv ↦
    mem_of_mem_erase (mem_of_mem_erase hv)
  have hBT : ∀ {v}, v ∈ (T.erase b).erase d → v ∈ T := fun hv ↦
    mem_of_mem_erase (mem_of_mem_erase hv)
  have haS' : a ∈ S := mem_of_mem_erase haS
  obtain ⟨f, -, hfb, hfc, hfd⟩ := exists_copy (G := G) col ha₀ hb₀ hc₀ hd₀ hac₀ hbd₀ had₀
    (a := a) (b := b) (c := x) (d := d) (A := (S.erase x).erase a) (B := (T.erase b).erase d)
    (hTS b hb a haS') (hxT b hb).1 (hxT d hd).1 (ne_of_mem_erase haS) hbd
    (hTS d hd a haS').ne (by omega) (by omega) (fun v hv w hw ↦ hTS w (hBT hw) v (hAS hv))
    (fun v hv ↦ hTS b hb v (hAS hv)) (fun v hv ↦ hTS d hd v (hAS hv))
    (fun w hw ↦ hTS w (hBT hw) a haS') (fun w hw ↦ (hxT w (hBT hw)).1)
    (notMem_erase _ _) (fun hx ↦ ne_of_mem_erase (mem_of_mem_erase hx) rfl)
    (fun hb' ↦ ne_of_mem_erase (mem_of_mem_erase hb') rfl) (notMem_erase _ _)
  refine hC.false_of_hasColor f hcb₀ hcd₀ (fun h ↦ hbd₀ (Sym2.congr_right.mp h)) (k := k) ?_ ?_
  · rw [hfc, hfb]
    exact hxT b hb
  · rw [hfc, hfd]
    exact hxT d hd

set_option maxHeartbeats 2000000 in
/-- The finite statement: with suitable constants, a regular partition with many good edges rules
out a coloring with few colors in which every copy of `L` is rainbow. -/
theorem not_rainbow [Nonempty α] [Fintype K] (hab₀ : L.Adj a₀ b₀) (hcb₀ : L.Adj c₀ b₀)
    (hcd₀ : L.Adj c₀ d₀) (had₀ : ¬ L.Adj a₀ d₀) (ha₀ : col a₀ = true) (hb₀ : col b₀ = false)
    (hc₀ : col c₀ = true) (hd₀ : col d₀ = false) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hK : (Fintype.card W + 3 : ℝ) ≤ K₀ * β) (hθ : 0 < θ) (he : 0 < e) (he1 : e ≤ θ * β / 8)
    (he2 : e ≤ β ^ 2 / 4)
    (hsize₁ : ∀ U ∈ P.parts, ((K₀ * (2 ^ K₀ * (Fintype.card W + 2)) : ℕ) : ℝ) ≤ β ^ 2 * #U)
    (hsize₂ : ∀ U ∈ P.parts, 8 * (K₀ : ℝ) ≤ β * (θ * #U))
    (hsize₃ : ∀ U ∈ P.parts, 4 * ((K₀ : ℝ) + 2) ≤ β ^ 2 * #U) (hc : 0 < c) (hε : 0 < ε)
    (hθc : 2 * K₀ * θ * c < ε) (hcard : (Fintype.card K : ℝ) ≤ c * Fintype.card α)
    (hgood : 3 / 2 * ε * (Fintype.card α : ℝ) ^ 2 ≤ #{p : α × α | Good P G e β p.1 p.2}) :
    ¬ Rainbow C L := by
  intro hC
  have hac₀ : a₀ ≠ c₀ := by rintro rfl; exact had₀ hcd₀
  have hbd₀ : b₀ ≠ d₀ := by rintro rfl; exact had₀ hab₀
  have hn : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hββ : β ^ 2 ≤ 1 := pow_le_one₀ hβ.le hβ1
  have hββ' : β ^ 2 ≤ β := by nlinarith
  have hsize : ∀ U ∈ P.parts, K₀ * (2 ^ K₀ * (Fintype.card W + 2)) ≤ #U := by
    intro U hU
    have h₁ := hsize₁ U hU
    have h₂ : β ^ 2 * (#U : ℝ) ≤ #U := mul_le_of_le_one_left (Nat.cast_nonneg _) hββ
    exact_mod_cast h₁.trans h₂
  -- a color with many good edges
  obtain ⟨k, hk⟩ : ∃ k, ε / c * Fintype.card α ≤
      (#{p : α × α | GoodColor P C e β k p.1 p.2} : ℝ) := by
    by_contra! hlt
    have hsub : ({p : α × α | Good P G e β p.1 p.2} : Finset (α × α)) ⊆
        (univ : Finset K).biUnion fun k ↦
          {p : α × α | GoodColor P C e β k p.1 p.2} := by
      intro p hp
      have hp' := (mem_filter.mp hp).2
      exact mem_biUnion.mpr ⟨C ⟨s(p.1, p.2), hp'.1⟩, mem_univ _,
        mem_filter.mpr ⟨mem_univ _, hp', hp'.1, rfl⟩⟩
    have h₁ : (#{p : α × α | Good P G e β p.1 p.2} : ℝ) ≤
        ∑ k : K, (#{p : α × α | GoodColor P C e β k p.1 p.2} : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    have h₂ : ∑ k : K, (#{p : α × α | GoodColor P C e β k p.1 p.2} : ℝ) ≤
        Fintype.card K * (ε / c * Fintype.card α) := by
      rw [← nsmul_eq_mul, ← card_univ]
      exact sum_le_card_nsmul _ _ _ fun k _ ↦ (hlt k).le
    have h₃ : (Fintype.card K : ℝ) * (ε / c * Fintype.card α) ≤
        c * Fintype.card α * (ε / c * Fintype.card α) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    have h₄ : c * Fintype.card α * (ε / c * Fintype.card α) = ε * (Fintype.card α : ℝ) ^ 2 := by
      rw [div_mul_eq_mul_div, mul_div_assoc', div_eq_iff hc.ne']
      ring
    have h₅ : 0 < ε * (Fintype.card α : ℝ) ^ 2 := by positivity
    linarith
  have hEsymm : ∀ x y, GoodColor P C e β k x y → GoodColor P C e β k y x :=
    fun x y h ↦ ⟨h.1.symm, h.2.symm⟩
  have hEdeg : ∀ x, #{y | GoodColor P C e β k x y} ≤ K₀ := fun x ↦
    star_bound hC hab₀ hcb₀ hcd₀ had₀ ha₀ hb₀ hc₀ hd₀ hβ hβ1 hK hsize k x
  -- vertices in parts with few ends of such edges
  let S : Finset α → Finset α := fun U ↦ {x ∈ U | ∃ y, GoodColor P C e β k x y}
  let X : Finset α := {x | (∃ y, GoodColor P C e β k x y) ∧ ∀ U ∈ P.parts, x ∈ U → (#(S U) : ℝ) < θ * #U}
  have hX : (#X : ℝ) ≤ θ * Fintype.card α := by
    have hsub : X ⊆ P.parts.biUnion fun U ↦ if (#(S U) : ℝ) < θ * #U then S U else ∅ := by
      intro x hx
      obtain ⟨hy, hpoor⟩ := (mem_filter.mp hx).2
      obtain ⟨U, hU, hxU⟩ := P.exists_mem (mem_univ x)
      refine mem_biUnion.mpr ⟨U, hU, ?_⟩
      rw [if_pos (hpoor U hU hxU)]
      exact mem_filter.mpr ⟨hxU, hy⟩
    calc (#X : ℝ) ≤ ∑ U ∈ P.parts, (#(if (#(S U) : ℝ) < θ * #U then S U else ∅) : ℝ) := by
          exact_mod_cast (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ U ∈ P.parts, θ * (#U : ℝ) := by
          refine sum_le_sum fun U _ ↦ ?_
          split_ifs with h
          · exact h.le
          · rw [card_empty, Nat.cast_zero]
            positivity
      _ = θ * Fintype.card α := by
          rw [← mul_sum, ← Nat.cast_sum, P.sum_card_parts, card_univ]
  have hX₁ : (#{p ∈ X ×ˢ (univ : Finset α) | GoodColor P C e β k p.1 p.2} : ℝ) ≤ #X * K₀ :=
    card_pairs_le (GoodColor P C e β k) _ fun b _ ↦ by exact_mod_cast hEdeg b
  have hX₂ : (#{p ∈ (univ : Finset α) ×ˢ X | GoodColor P C e β k p.1 p.2} : ℝ) ≤ #X * K₀ := by
    refine card_pairs_le' (GoodColor P C e β k) _ fun c _ ↦ ?_
    have hsub : ({b ∈ (univ : Finset α) | GoodColor P C e β k b c} : Finset α) ⊆
        ({y | GoodColor P C e β k c y} : Finset α) := fun b hb ↦
      mem_filter.mpr ⟨mem_univ _, hEsymm _ _ (mem_filter.mp hb).2⟩
    exact_mod_cast (card_le_card hsub).trans (hEdeg c)
  obtain ⟨x, y, hxy, hxX, hyX⟩ : ∃ x y, GoodColor P C e β k x y ∧ x ∉ X ∧ y ∉ X := by
    by_contra! hno
    have hsub : ({p : α × α | GoodColor P C e β k p.1 p.2} : Finset (α × α)) ⊆
        {p ∈ X ×ˢ (univ : Finset α) | GoodColor P C e β k p.1 p.2} ∪ {p ∈ (univ : Finset α) ×ˢ X | GoodColor P C e β k p.1 p.2} := by
      rintro ⟨x, y⟩ hp
      have hp' : GoodColor P C e β k x y := (mem_filter.mp hp).2
      by_cases hx : x ∈ X
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨hx, mem_univ _⟩, hp'⟩)
      · exact mem_union_right _ (mem_filter.mpr
          ⟨mem_product.mpr ⟨mem_univ _, hno x y hp' hx⟩, hp'⟩)
    have h₁ : (#{p : α × α | GoodColor P C e β k p.1 p.2} : ℝ) ≤
        #X * K₀ + #X * K₀ := by
      refine le_trans ?_ (add_le_add hX₁ hX₂)
      exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
    have h₂ : (#X : ℝ) * K₀ ≤ θ * Fintype.card α * K₀ :=
      mul_le_mul_of_nonneg_right hX (Nat.cast_nonneg _)
    have h₃ : ε / c * Fintype.card α ≤ 2 * K₀ * θ * Fintype.card α := by linarith
    have h₄ : ε / c ≤ 2 * K₀ * θ := le_of_mul_le_mul_right h₃ hn
    rw [div_le_iff₀ hc] at h₄
    linarith
  have rich : ∀ z, z ∉ X → (∃ w, GoodColor P C e β k z w) → ∃ U ∈ P.parts, z ∈ U ∧ θ * #U ≤ #(S U) := by
    intro z hz hw
    by_contra! hno
    exact hz (mem_filter.mpr ⟨mem_univ _, hw, hno⟩)
  obtain ⟨U, hU, hxU, hSU⟩ := rich x hxX ⟨y, hxy⟩
  obtain ⟨V, hV, hyV, hSV⟩ := rich y hyX ⟨x, hEsymm _ _ hxy⟩
  obtain ⟨-, U', hU', V', hV', hxU', hyV', -, hu, hd, -, -⟩ := hxy.1
  obtain rfl := P.eq_of_mem_parts hU hU' hxU hxU'
  obtain rfl := P.eq_of_mem_parts hV hV' hyV hyV'
  -- partners
  let π : α → α := fun b ↦ if h : ∃ w, GoodColor P C e β k b w then h.choose else b
  have hπE : ∀ b, (∃ w, GoodColor P C e β k b w) → GoodColor P C e β k b (π b) := by
    intro b hb
    simp only [π, dif_pos hb]
    exact hb.choose_spec
  have hπ : ∀ U ∈ P.parts, ∀ b ∈ S U, GoodColor P C e β k b (π b) ∧ β * #U ≤ #{u ∈ U | G.Adj u (π b)} := by
    intro U hU b hb
    obtain ⟨hbU, hw⟩ := mem_filter.mp hb
    have hE := hπE b hw
    refine ⟨hE, ?_⟩
    obtain ⟨⟨-, U', hU', V', hV', hbU', -, -, -, -, -, h₂⟩, -⟩ := hE
    rwa [P.eq_of_mem_parts hU hU' hbU hbU']
  have hUpos : 0 < #U := card_pos.mpr ⟨x, hxU⟩
  have hVpos : 0 < #V := card_pos.mpr ⟨y, hyV⟩
  have heβ : e ≤ β := by nlinarith
  have heθ : e ≤ θ := by nlinarith
  obtain ⟨b, hb, c', hc', hbc, hnE, hπne, hUs, hVs⟩ := exists_pair (S := S U) (T := S V)
    (E := GoodColor P C e β k) (D := K₀) (π := π) (ρ := π) hu hd hβ hβ1 hθ he1 heβ heθ hUpos hVpos (filter_subset _ _) (filter_subset _ _) hSU
    hSV (hsize₂ V hV) hEdeg (hπ U hU) (hπ V hV) hEsymm
  set a := π b with ha
  set d := π c' with hd'
  have hEba : GoodColor P C e β k b a := (hπ U hU b hb).1
  have hEcd : GoodColor P C e β k c' d := (hπ V hV c' hc').1
  let Us : Finset α := {u ∈ U | G.Adj u a ∧ G.Adj u c'}
  let Vs : Finset α := {v ∈ V | G.Adj v d ∧ G.Adj v b}
  let Q : Finset α := {v ∈ V | (#{u ∈ Us | G.Adj u v} : ℝ) < β * #Us}
  have hQ : (#Q : ℝ) ≤ #V * e := by
    refine few_atypical hu hd (filter_subset _ _) (le_trans ?_ hUs)
    have : e ≤ β ^ 2 := by nlinarith
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)
  have hVcard : K₀ ≤ #((Vs \ Q) \ {a, c'}) := by
    have h₁ : #Vs - #Q ≤ #(Vs \ Q) := le_card_sdiff _ _
    have h₂ : #(Vs \ Q) - #({a, c'} : Finset α) ≤ #((Vs \ Q) \ {a, c'}) := le_card_sdiff _ _
    have h₃ : #({a, c'} : Finset α) ≤ 2 := card_le_two
    have h₄ : (#Q : ℝ) + K₀ + 2 ≤ #Vs := by
      have hV₃ := hsize₃ V hV
      have hVe : (#V : ℝ) * e ≤ β ^ 2 * #V / 4 := by
        calc (#V : ℝ) * e ≤ #V * (β ^ 2 / 4) :=
              mul_le_mul_of_nonneg_left he2 (Nat.cast_nonneg _)
          _ = β ^ 2 * #V / 4 := by ring
      have hK₀0 : (0 : ℝ) ≤ K₀ := Nat.cast_nonneg _
      have hVs' : β ^ 2 * (#V : ℝ) ≤ #Vs := hVs
      linarith
    have h₅ : #Q + K₀ + 2 ≤ #Vs := by exact_mod_cast h₄
    omega
  obtain ⟨I, hI, hIcard⟩ := exists_subset_card_eq hVcard
  have hdeg : ∀ i ∈ I, β * #Us ≤ #{u ∈ Us | G.Adj u i} := by
    intro i hi
    have hi₁ := mem_sdiff.mp (mem_sdiff.mp (hI hi)).1
    have hi₂ := (mem_filter.mp hi₁.1).1
    by_contra! hlt
    exact hi₁.2 (mem_filter.mpr ⟨hi₂, hlt⟩)
  obtain ⟨T, hTI, hTc, B, hBU, hBc, hTB⟩ := exists_complete (G := G)
    (ℓ := Fintype.card W) hIcard hβ hβ1 hK (by exact_mod_cast (hsize₁ U hU).trans hUs) hdeg
  have hTV : ∀ v ∈ T, G.Adj v d ∧ G.Adj v b := fun v hv ↦
    (mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp (hI (hTI hv))).1).1).2
  have hTnot : ∀ v ∈ T, v ≠ a ∧ v ≠ c' := by
    intro v hv
    have := (mem_sdiff.mp (hI (hTI hv))).2
    simpa only [mem_insert, mem_singleton, not_or] using this
  have hBUs : ∀ w ∈ B, G.Adj w a ∧ G.Adj w c' := fun w hw ↦ (mem_filter.mp (hBU hw)).2
  have hB₁ : #B - 1 ≤ #(B.erase b) := pred_card_le_card_erase
  have hB₂ : #(B.erase b) - 1 ≤ #((B.erase b).erase d) := pred_card_le_card_erase
  have hBB : ∀ {w}, w ∈ (B.erase b).erase d → w ∈ B := fun hw ↦
    mem_of_mem_erase (mem_of_mem_erase hw)
  obtain ⟨f, hfa, hfb, hfc, hfd⟩ := exists_copy (G := G) col ha₀ hb₀ hc₀ hd₀ hac₀ hbd₀ had₀
    (a := a) (b := b) (c := c') (d := d) (A := T) (B := (B.erase b).erase d)
    hEba.2.1.symm hbc.symm hEcd.2.1 (fun h ↦ hnE (by rw [← h]; exact hEba))
    (fun h ↦ hnE (hEsymm _ _ (by rw [h]; exact hEcd))) hπne (by omega) (by omega)
    (fun v hv w hw ↦ (hTB v hv w (hBB hw)).symm) (fun v hv ↦ (hTV v hv).2)
    (fun v hv ↦ (hTV v hv).1) (fun w hw ↦ (hBUs w (hBB hw)).1.symm)
    (fun w hw ↦ (hBUs w (hBB hw)).2.symm) (fun h ↦ (hTnot a h).1 rfl)
    (fun h ↦ (hTnot c' h).2 rfl) (fun h ↦ ne_of_mem_erase (mem_of_mem_erase h) rfl)
    (notMem_erase _ _)
  refine hC.false_of_hasColor f hab₀ hcd₀ ?_ (k := k) ?_ ?_
  · intro h
    rcases Sym2.eq_iff.mp h with ⟨h₁, -⟩ | ⟨h₁, -⟩
    · exact hac₀ h₁
    · rw [h₁, hd₀] at ha₀
      exact Bool.false_ne_true ha₀
  · rw [hfa, hfb]
    exact hEba.2.symm
  · rw [hfc, hfd]
    exact hEcd.2

end Main

/-- For a connected bipartite graph `L` that is not complete bipartite, `ε > 0` and `c`: if `n` is
large, then no graph with `n` vertices and at least `ε n²` edges has an edge coloring with at most
`c n` colors in which every copy of `L` is rainbow. -/
theorem exists_forall_not_rainbow {W : Type*} [Finite W] (L : SimpleGraph W) (hL : L.Connected)
    (hL' : L.IsBipartite) (hL'' : ∀ s t : ℕ, IsEmpty (L ≃g completeBipartiteGraph (Fin s) (Fin t)))
    (ε : ℝ) (hε : 0 < ε) (c : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ r : ℕ, r ≤ c * n → ∀ (G : SimpleGraph (Fin n))
      (C : G.edgeSet → Fin r), ε * (n : ℝ) ^ 2 ≤ G.edgeSet.ncard → ¬ Rainbow C L := by
  have := Fintype.ofFinite W
  let col : L.Coloring Bool := L.recolorOfEquiv finTwoEquiv hL'.some
  obtain ⟨a₀, b₀, c₀, d₀, hab₀, hcb₀, hcd₀, had₀, ha₀, hb₀, hc₀, hd₀⟩ :=
    exists_induced_path hL col hL''
  -- the constants
  obtain ⟨β, hβ, hβ1, hβε⟩ : ∃ β : ℝ, 0 < β ∧ β ≤ 1 ∧ β ≤ ε / 32 :=
    ⟨min 1 (ε / 32), lt_min one_pos (by positivity), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨K₀, hK₀⟩ := exists_nat_ge ((Fintype.card W + 3 : ℝ) / β)
  have hK : (Fintype.card W + 3 : ℝ) ≤ K₀ * β := (div_le_iff₀ hβ).mp hK₀
  have hKpos : (0 : ℝ) < K₀ := lt_of_lt_of_le (by positivity) hK₀
  obtain ⟨θ, hθ, hθc⟩ : ∃ θ : ℝ, 0 < θ ∧ 2 * K₀ * θ * (c + 1 : ℝ) < ε := by
    refine ⟨ε / (4 * K₀ * (c + 1)), by positivity, ?_⟩
    have : 2 * (K₀ : ℝ) * (ε / (4 * K₀ * (c + 1))) * (c + 1) = ε / 2 := by
      rw [mul_div_assoc', div_mul_eq_mul_div, div_eq_div_iff (by positivity) two_ne_zero]
      ring
    rw [this]
    linarith
  obtain ⟨e, he, he1, he2⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ θ * β / 8 ∧ e ≤ β ^ 2 / 4 :=
    ⟨min (θ * β / 8) (β ^ 2 / 4), lt_min (by positivity) (by positivity), min_le_left _ _,
      min_le_right _ _⟩
  obtain ⟨l, hl⟩ := exists_nat_ge (8 / ε)
  obtain ⟨M₁, hM₁⟩ := exists_nat_ge
    (((K₀ * (2 ^ K₀ * (Fintype.card W + 2)) : ℕ) : ℝ) / β ^ 2)
  obtain ⟨M₂, hM₂⟩ := exists_nat_ge (8 * (K₀ : ℝ) / (β * θ))
  obtain ⟨M₃, hM₃⟩ := exists_nat_ge (4 * ((K₀ : ℝ) + 2) / β ^ 2)
  let M := max M₁ (max M₂ M₃)
  refine ⟨max 1 (max l (M * SzemerediRegularity.bound e l)), fun n hn r hr G C hm ↦ ?_⟩
  simp only [max_le_iff] at hn
  obtain ⟨hn1, hnl, hnM⟩ := hn
  have : Nonempty (Fin n) := ⟨⟨0, hn1⟩⟩
  have hcardn : Fintype.card (Fin n) = n := Fintype.card_fin n
  obtain ⟨P, hP, hlP, hPB, hPu⟩ := szemeredi_regularity G he (l := l) (by rwa [hcardn])
  have hPpos : 0 < #P.parts := by
    obtain ⟨U, hU, -⟩ := P.exists_mem (mem_univ (⟨0, hn1⟩ : Fin n))
    exact card_pos.mpr ⟨U, hU⟩
  have hMU : ∀ U ∈ P.parts, M ≤ #U := by
    intro U hU
    refine le_trans ?_ (hP.average_le_card_part hU)
    rw [card_univ, hcardn, Nat.le_div_iff_mul_le hPpos]
    exact (Nat.mul_le_mul_left M hPB).trans hnM
  have hMU' : ∀ U ∈ P.parts, (M₁ : ℝ) ≤ #U ∧ (M₂ : ℝ) ≤ #U ∧ (M₃ : ℝ) ≤ #U := by
    intro U hU
    have h := hMU U hU
    simp only [M, max_le_iff] at h
    exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2.1, by exact_mod_cast h.2.2⟩
  have hedge : (G.edgeSet.ncard : ℝ) = #G.edgeFinset := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset]
  rw [hedge] at hm
  have he3 : e ≤ 1 := by nlinarith
  have hgood := card_good (P := P) (G := G) (β := β) (η := ε / 2) hP hPu he he3 hβ.le
    (by positivity) (by
      have h₁ : 4 / (ε / 2) = 8 / ε := by
        rw [div_div_eq_mul_div]
        norm_num
      rw [h₁]
      exact hl.trans (by exact_mod_cast hlP))
  rw [hcardn] at hgood
  refine not_rainbow (P := P) (e := e) (β := β) (θ := θ) (ε := ε) (c := (c + 1 : ℝ)) (K₀ := K₀)
    hab₀ hcb₀ hcd₀ had₀ ha₀ hb₀ hc₀ hd₀ hβ hβ1 hK hθ he he1 he2 ?_ ?_ ?_ (by positivity) hε hθc
    ?_ ?_
  · intro U hU
    exact (div_le_iff₀' (by positivity)).mp (hM₁.trans (hMU' U hU).1)
  · intro U hU
    have := (div_le_iff₀' (by positivity)).mp (hM₂.trans (hMU' U hU).2.1)
    linarith
  · intro U hU
    exact (div_le_iff₀' (by positivity)).mp (hM₃.trans (hMU' U hU).2.2)
  · rw [Fintype.card_fin, hcardn]
    have : (r : ℝ) ≤ c * n := by exact_mod_cast hr
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  · rw [hcardn]
    have hcoef : 4 * e + ε / 2 / 2 + 4 * (β + e) + 2 * e ≤ ε / 2 := by
      have h₁ : β ^ 2 ≤ β := by nlinarith
      linarith
    have hn2 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_right hcoef hn2
    linarith

end SarkozySelkow

#print axioms SarkozySelkow.exists_forall_not_rainbow
