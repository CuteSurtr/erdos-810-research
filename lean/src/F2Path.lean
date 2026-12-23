import F2Count
import F2Class

/-! # the bijections `MN ≃ QG`, `OO ≃ OC`, the bound `|WW| ≤ |altPaths|`, and monotonicity
of `altPaths` under passing to a subgraph. -/

set_option autoImplicit false

open SimpleGraph Finset

namespace Erdos810.F2

noncomputable section
open Classical

variable {V K : Type*} [Fintype V] [Fintype K] {G : SimpleGraph V}

theorem mem_QG {C : G.EdgeLabeling K} {c : K} {x v : V} :
    (c, x, v) ∈ QG C ↔ (x ∈ colorSupport C c ∧ v ∈ colorSupport C c ∧ v ≠ x ∧ v ≠ mate C c x) ∧
      G.Adj x v ∧ ¬ G.Adj v (mate C c x) := by
  simp only [QG, Finset.mem_filter, mem_QQ, Good]

theorem mem_OC {C : G.EdgeLabeling K} {c : K} {x v : V} :
    (c, x, v) ∈ OC C ↔ x ∈ colorSupport C c ∧ G.Adj x v ∧ v ∉ colorSupport C c := by
  simp only [OC, mem_kvv]

/-- `|MN| = |QG|` (proper): `(c, x, v) ↦ (x, v, π_c x)`. -/
theorem card_MN_eq {C : G.EdgeLabeling K} (hp : ProperAtVertices C) :
    (MN C).card = (QG C).card := by
  symm
  refine Finset.card_bij (fun p _ ↦ (p.2.1, p.2.2, mate C p.1 p.2.1)) ?_ ?_ ?_
  · rintro ⟨c, x, v⟩ h
    rw [mem_QG] at h
    obtain ⟨⟨hx, hv, -, hvx'⟩, hxv, hn⟩ := h
    have hxw := mate_spec (mem_colorSupport.1 hx)
    show (x, v, mate C c x) ∈ MN C
    simp only [MN, mem_triples]
    exact ⟨hxv, adj_of_adjOfColor hxw, hvx', (meets_iff hxw).2 (mem_colorSupport.1 hv), hn⟩
  · rintro ⟨c, x, v⟩ h ⟨c', x', v'⟩ h' e
    rw [mem_QG] at h h'
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, e⟩ := e
    have a1 := mate_spec (mem_colorSupport.1 h.1.1)
    have a2 := mate_spec (mem_colorSupport.1 h'.1.1)
    rw [e] at a1
    rw [adjOfColor_unique a1 a2]
  · rintro ⟨x, v, w⟩ h
    simp only [MN, mem_triples] at h
    obtain ⟨hxv, hxw, hvw, hm, hn⟩ := h
    have hc := adjOfColor_get (C := C) hxw
    have hmate := mate_eq hp hc
    refine ⟨(C.get x w hxw, x, v), ?_, ?_⟩
    · rw [mem_QG, hmate]
      exact ⟨⟨mem_colorSupport.2 ⟨w, hc⟩, mem_colorSupport.2 ((meets_iff hc).1 hm), hxv.ne.symm,
        hvw⟩, hxv, hn⟩
    · show (x, v, mate C (C.get x w hxw) x) = (x, v, w)
      rw [hmate]

/-- `|OO| = |OC|` (proper): `(c, x, v) ↦ (x, v, π_c x)`. -/
theorem card_OO_eq {C : G.EdgeLabeling K} (hp : ProperAtVertices C) :
    (OO C).card = (OC C).card := by
  symm
  refine Finset.card_bij (fun p _ ↦ (p.2.1, p.2.2, mate C p.1 p.2.1)) ?_ ?_ ?_
  · rintro ⟨c, x, v⟩ h
    rw [mem_OC] at h
    obtain ⟨hx, hxv, hv⟩ := h
    have hxw := mate_spec (mem_colorSupport.1 hx)
    show (x, v, mate C c x) ∈ OO C
    simp only [OO, mem_triples]
    exact ⟨hxv, adj_of_adjOfColor hxw, fun hm ↦ hv (mem_colorSupport.2 ((meets_iff hxw).1 hm))⟩
  · rintro ⟨c, x, v⟩ h ⟨c', x', v'⟩ h' e
    rw [mem_OC] at h h'
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, e⟩ := e
    have a1 := mate_spec (mem_colorSupport.1 h.1)
    have a2 := mate_spec (mem_colorSupport.1 h'.1)
    rw [e] at a1
    rw [adjOfColor_unique a1 a2]
  · rintro ⟨x, v, w⟩ h
    simp only [OO, mem_triples] at h
    obtain ⟨hxv, hxw, hm⟩ := h
    have hc := adjOfColor_get (C := C) hxw
    have hmate := mate_eq hp hc
    refine ⟨(C.get x w hxw, x, v), ?_, ?_⟩
    · rw [mem_OC]
      exact ⟨mem_colorSupport.2 ⟨w, hc⟩, hxv,
        fun hv ↦ hm ((meets_iff hc).2 (mem_colorSupport.1 hv))⟩
    · show (x, v, mate C (C.get x w hxw) x) = (x, v, w)
      rw [hmate]

/-- `|WW| ≤ |altPaths|` (proper + rainbow): every `(x; v, w)` with `σ_x(v,w) = 2` is the middle
`(y₂; y₁, y₃)` of an alternating path `y₀ v x w y₄`. -/
theorem card_WW_le {C : G.EdgeLabeling K} (hp : ProperAtVertices C)
    (hr : C.IsRainbowFor (cycleGraph 4)) : (WW C).card ≤ (altPaths C).card := by
  refine Finset.card_le_card_of_surjOn (fun p ↦ (p.2.2.1, p.2.1, p.2.2.2.1)) ?_
  rintro ⟨x, v, w⟩ h
  rw [Finset.mem_coe] at h
  simp only [WW, mem_triples] at h
  obtain ⟨hxv, hxw, hvw, ⟨β, hβ, y, hy⟩, ⟨α, hα, y', hy'⟩⟩ := h
  -- hβ : xw has colour β, hy : vy has colour β, hα : xv has colour α, hy' : wy' has colour α
  have hab : α ≠ β := colours_ne hp hα.symm hβ hvw
  have hyv : y ≠ v := (adj_of_adjOfColor hy).ne.symm
  have hyx : y ≠ x := by
    intro e
    rw [e] at hy
    exact hab (adjOfColor_unique hα.symm hy)
  have hyw : y ≠ w := by
    intro e
    rw [e] at hy
    exact hxv.ne (hp.unique_color_neighbor hy.symm hβ.symm).symm
  have hyy' : y ≠ y' := by
    intro e
    rw [← e] at hy'
    exact rainbow_two hr hy.symm hβ hxv.symm (adj_of_adjOfColor hy') hyx hvw
  have hvy' : v ≠ y' := by
    intro e
    rw [← e] at hy'
    exact hxw.ne (hp.unique_color_neighbor hy'.symm hα.symm).symm
  have hxy' : x ≠ y' := by
    intro e
    rw [← e] at hy'
    exact hab (adjOfColor_unique hy' hβ.symm)
  have hwy' : w ≠ y' := (adj_of_adjOfColor hy').ne
  refine (Set.mem_image _ _ _).2 ⟨(y, v, x, w, y'), ?_, rfl⟩
  rw [Finset.mem_coe, mem_altPaths]
  exact ⟨nodup5 hyv hyx hyw hyy' hxv.ne.symm hvw hvy' hxw.ne hxy' hwy', β, α, Ne.symm hab,
    hy.symm, hα.symm, hβ, hy'⟩

/-- Colour adjacency in the restriction to a subgraph `F ≤ G` is colour adjacency in `G`. -/
theorem adjOfColor_pullback {F : SimpleGraph V} (hFG : F ≤ G) {C : G.EdgeLabeling K} {c : K}
    {x y : V} (h : AdjOfColor (C.pullback (Hom.ofLE hFG)) c x y) : AdjOfColor C c x y := by
  obtain ⟨h, rfl⟩ := h
  exact ⟨hFG h, rfl⟩

/-- Alternating paths of the restriction are alternating paths of the original colouring. -/
theorem altPaths_mono {F : SimpleGraph V} (hFG : F ≤ G) (C : G.EdgeLabeling K) :
    altPaths (C.pullback (Hom.ofLE hFG)) ⊆ altPaths C := by
  rintro ⟨y₀, y₁, y₂, y₃, y₄⟩ h
  rw [mem_altPaths] at h ⊢
  obtain ⟨hnd, a, b, hab, h1, h2, h3, h4⟩ := h
  exact ⟨hnd, a, b, hab, adjOfColor_pullback hFG h1, adjOfColor_pullback hFG h2,
    adjOfColor_pullback hFG h3, adjOfColor_pullback hFG h4⟩

end

end Erdos810.F2
