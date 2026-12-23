import F1Star

/-! # the colour-incidence graph

Paper wording: incidence graph I, bipartite on V ⊔ Z, u ~ c iff u ∈ S_c, edge (u,c)
coloured π_c(u) ∈ V (the c-partner of u).  Lemma 2.3: I is properly coloured, and I is B
(every C4 rainbow) ⟺ χ is star.

Here Z is the whole colour type `K`; colours that are not used are isolated vertices of I.
The label of the edge (u,c) is chosen by `Classical.choose` among the c-partners of u;
`incLabel_get` says it is a c-partner, `incLabel_get_eq` that it is THE c-partner when χ is proper.
-/

set_option autoImplicit false

open SimpleGraph

namespace Erdos810.F1

variable {V K : Type*} {G : SimpleGraph V}

/-- Colour-incidence graph on `V ⊕ K`: `inl u ~ inr c` iff `u ∈ S_c` (u has an edge of colour c). -/
def incGraph (C : G.EdgeLabeling K) : SimpleGraph (V ⊕ K) where
  Adj
    | .inl _, .inl _ => False
    | .inl u, .inr c => ∃ y, AdjOfColor C c u y
    | .inr c, .inl u => ∃ y, AdjOfColor C c u y
    | .inr _, .inr _ => False
  symm := ⟨fun p q ↦ by cases p <;> cases q <;> exact id⟩
  loopless := ⟨fun p ↦ by cases p <;> exact id⟩

theorem incGraph_adj_inl_inr {C : G.EdgeLabeling K} {u : V} {c : K} :
    (incGraph C).Adj (.inl u) (.inr c) ↔ ∃ y, AdjOfColor C c u y := Iff.rfl

theorem incGraph_adj_inr_inl {C : G.EdgeLabeling K} {u : V} {c : K} :
    (incGraph C).Adj (.inr c) (.inl u) ↔ ∃ y, AdjOfColor C c u y := Iff.rfl

theorem incGraph_edge (C : G.EdgeLabeling K) (e : (incGraph C).edgeSet) :
    ∃ y : V, ∃ u : V, ∃ c : K, (e : Sym2 (V ⊕ K)) = s(.inl u, .inr c) ∧ AdjOfColor C c u y := by
  obtain ⟨e, he⟩ := e
  revert he
  induction e using Sym2.ind with
  | _ p q =>
    intro he
    have he' : (incGraph C).Adj p q := he
    rcases p with u | c <;> rcases q with u' | c'
    · exact False.elim he'
    · obtain ⟨y, hy⟩ := he'
      exact ⟨y, u, c', rfl, hy⟩
    · obtain ⟨y, hy⟩ := he'
      exact ⟨y, u', c, Sym2.eq_swap, hy⟩
    · exact False.elim he'

/-- The edge (u,c) of I is coloured by a c-partner of u (in V). -/
noncomputable def incLabel (C : G.EdgeLabeling K) : (incGraph C).EdgeLabeling V :=
  fun e ↦ Classical.choose (incGraph_edge C e)

theorem incLabel_spec (C : G.EdgeLabeling K) (e : (incGraph C).edgeSet) :
    ∃ u : V, ∃ c : K, (e : Sym2 (V ⊕ K)) = s(.inl u, .inr c) ∧ AdjOfColor C c u (incLabel C e) :=
  Classical.choose_spec (incGraph_edge C e)

/-- The label of the I-edge (u,c) is a c-partner of u. -/
theorem incLabel_get (C : G.EdgeLabeling K) {u : V} {c : K}
    (h : (incGraph C).Adj (.inl u) (.inr c)) :
    AdjOfColor C c u ((incLabel C).get (.inl u) (.inr c) h) := by
  obtain ⟨u₀, c₀, he, hy⟩ := incLabel_spec C ⟨s(.inl u, .inr c), h⟩
  have he' : s((Sum.inl u : V ⊕ K), Sum.inr c) = s(Sum.inl u₀, Sum.inr c₀) := he
  rw [Sym2.eq_iff] at he'
  rcases he' with ⟨h₁, h₂⟩ | ⟨h₁, -⟩
  · cases h₁
    cases h₂
    exact hy
  · cases h₁

theorem incLabel_get_inr (C : G.EdgeLabeling K) {u : V} {c : K}
    (h : (incGraph C).Adj (.inr c) (.inl u)) :
    AdjOfColor C c u ((incLabel C).get (.inr c) (.inl u) h) := by
  rw [get_swap (incLabel C) h]
  exact incLabel_get C h.symm

/-- For proper χ the label of (u,c) is the c-partner π_c(u). -/
theorem incLabel_get_eq {C : G.EdgeLabeling K} (hp : ProperAtVertices C) {u y : V} {c : K}
    (h : (incGraph C).Adj (.inl u) (.inr c)) (hy : AdjOfColor C c u y) :
    (incLabel C).get (.inl u) (.inr c) h = y :=
  hp.unique_color_neighbor (incLabel_get C h) hy

/-- **(F-c), part 1.** If χ is proper, the incidence colouring of I is proper. -/
theorem incidence_proper {C : G.EdgeLabeling K} (hp : ProperAtVertices C) :
    ProperAtVertices (incLabel C) := by
  intro p q r hpq hqr hne heq
  rcases q with u | c
  · rcases p with u₁ | a
    · exact False.elim hpq
    rcases r with u₂ | b
    · exact False.elim hqr
    -- p = inr a, q = inl u, r = inr b: two colour classes a ≠ b at u share the partner
    have h₁ := incLabel_get_inr C hpq
    have h₂ := incLabel_get C hqr
    rw [heq] at h₁
    obtain ⟨e₁, c₁⟩ := h₁
    obtain ⟨e₂, c₂⟩ := h₂
    exact hne (congrArg Sum.inr (c₁.symm.trans c₂))
  · rcases p with u₁ | a
    swap
    · exact False.elim hpq
    rcases r with u₂ | b
    swap
    · exact False.elim hqr
    -- p = inl u₁, q = inr c, r = inl u₂: u₁ ≠ u₂ with the same c-partner
    have h₁ := incLabel_get C hpq
    have h₂ := incLabel_get_inr C hqr
    rw [heq] at h₁
    exact hne (congrArg Sum.inl (hp.unique_color_neighbor h₁.symm h₂.symm))

/-- Opposite edges of a C4 of I with equal labels violate the local star condition. -/
theorem opp_ne [Fintype V] {C : G.EdgeLabeling K} (hl : LocalStar C) {u₁ u₂ w : V} {α β : K}
    (h₁ : AdjOfColor C α u₁ w) (h₂ : AdjOfColor C β u₂ w) (hne : u₁ ≠ u₂)
    (s₁ : ∃ y, AdjOfColor C β u₁ y) (s₂ : ∃ y, AdjOfColor C α u₂ y) : False := by
  obtain ⟨e₁, c₁⟩ := h₁.symm
  obtain ⟨e₂, c₂⟩ := h₂.symm
  refine hl w u₁ u₂ e₁ e₂ hne ⟨?_, ?_⟩
  · rw [c₂]; exact mem_colorSupport.2 s₁
  · rw [c₁]; exact mem_colorSupport.2 s₂

theorem incidence_rainbow_iff_localStar [Fintype V] {C : G.EdgeLabeling K}
    (hp : ProperAtVertices C) :
    (incLabel C).IsRainbowFor (cycleGraph 4) ↔ LocalStar C := by
  rw [EdgeLabeling.isRainbowFor_cycleGraph_four_iff]
  constructor
  · intro hR x w v hxw hxv hwv hm
    obtain ⟨hw, hv⟩ := hm
    rw [mem_colorSupport] at hw hv
    have hxa : AdjOfColor C (C.get x v hxv) x v := ⟨hxv, rfl⟩
    have hxb : AdjOfColor C (C.get x w hxw) x w := ⟨hxw, rfl⟩
    have hva : AdjOfColor C (C.get x v hxv) v x := hxa.symm
    have hwb : AdjOfColor C (C.get x w hxw) w x := hxb.symm
    have hab : C.get x v hxv ≠ C.get x w hxw :=
      colours_ne hp hva (⟨hxw, rfl⟩ : AdjOfColor C (C.get x w hxw) x w) hwv.symm
    have h1 : (incGraph C).Adj (.inl w) (.inr (C.get x v hxv)) := hw
    have h2 : (incGraph C).Adj (.inr (C.get x v hxv)) (.inl v) := ⟨x, hva⟩
    have h3 : (incGraph C).Adj (.inl v) (.inr (C.get x w hxw)) := hv
    have h4 : (incGraph C).Adj (.inr (C.get x w hxw)) (.inl w) := ⟨x, hwb⟩
    have hne1 : (Sum.inl w : V ⊕ K) ≠ Sum.inl v := fun h ↦ hwv (Sum.inl_injective h)
    have hne2 : (Sum.inr (C.get x v hxv) : V ⊕ K) ≠ Sum.inr (C.get x w hxw) :=
      fun h ↦ hab (Sum.inr_injective h)
    have hN := hR _ _ _ _ h1 h2 h3 h4 hne1 hne2
    -- the two edges at the colour vertices are both labelled x (= π_a(v) = π_b(w))
    have e2 : (incLabel C).get (.inr (C.get x v hxv)) (.inl v) h2 = x := by
      rw [get_swap]; exact incLabel_get_eq hp _ hva
    have e4 : (incLabel C).get (.inr (C.get x w hxw)) (.inl w) h4 = x := by
      rw [get_swap]; exact incLabel_get_eq hp _ hwb
    rw [e2, e4] at hN
    simp at hN
  · intro hl a b c d hab hbc hcd hda hac hbd
    have hP : ProperAtVertices (incLabel C) := incidence_proper hp
    have n12 := hP hab hbc hac
    have n23 := hP hbc hcd hbd
    have n34 := hP hcd hda hac.symm
    have n41 := hP hda hab hbd.symm
    have hopp : (incLabel C).get a b hab ≠ (incLabel C).get c d hcd ∧
        (incLabel C).get b c hbc ≠ (incLabel C).get d a hda := by
      rcases a with u₁ | α
      · rcases b with _ | α
        · exact False.elim hab
        rcases c with u₂ | _
        swap
        · exact False.elim hbc
        rcases d with _ | β
        · exact False.elim hcd
        have hu : u₁ ≠ u₂ := fun h ↦ hac (congrArg Sum.inl h)
        have k1 := incLabel_get C hab
        have k2 := incLabel_get_inr C hbc
        have k3 := incLabel_get C hcd
        have k4 := incLabel_get_inr C hda
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · rw [← h] at k3
          exact opp_ne hl k1 k3 hu hda hbc
        · rw [← h] at k4
          exact opp_ne hl k2 k4 hu.symm hcd hab
      · rcases b with u₁ | _
        swap
        · exact False.elim hab
        rcases c with _ | β
        · exact False.elim hbc
        rcases d with u₂ | _
        swap
        · exact False.elim hcd
        have hu : u₁ ≠ u₂ := fun h ↦ hbd (congrArg Sum.inl h)
        have k1 := incLabel_get_inr C hab
        have k2 := incLabel_get C hbc
        have k3 := incLabel_get_inr C hcd
        have k4 := incLabel_get C hda
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · rw [← h] at k3
          exact opp_ne hl k1 k3 hu hbc hda
        · rw [← h] at k4
          exact opp_ne hl k4 k2 hu.symm hcd hab
    exact nodup4 n12 hopp.1 n41.symm n23 hopp.2 n34

/-- **(F-c), part 2.** For proper χ: every C4 of the incidence graph I is rainbow
⟺ χ is star. -/
theorem incidence_rainbow_iff_star [Fintype V] {C : G.EdgeLabeling K} (hp : ProperAtVertices C) :
    (incLabel C).IsRainbowFor (cycleGraph 4) ↔ IsStar C :=
  (incidence_rainbow_iff_localStar hp).trans (isStar_iff_localStar hp).symm

end Erdos810.F1
