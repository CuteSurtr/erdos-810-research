import Erdos810Checks
import Erdos810SarkozySelkow

/-! What is left of the question of [BEGS89, Section 8] once `sarkozy_selkow` is proved: exactly the
complete bipartite graphs `K_{s,t}` with `s, t ≥ 2`. The four-cycle is `K_{2,2}`. -/

open Filter SimpleGraph

namespace Erdos810Checks

section Iso
variable {V W W' K : Type*} {G : SimpleGraph V} {L : SimpleGraph W} {L' : SimpleGraph W'}

theorem isRainbowFor_of_iso (e : L ≃g L') {C : G.EdgeLabeling K} (hC : C.IsRainbowFor L) :
    C.IsRainbowFor L' := by
  rw [EdgeLabeling.isRainbowFor_iff] at hC ⊢
  intro f x y hxy
  have key : ∀ z : L'.edgeSet,
      (f.comp e.toCopy).mapEdgeSet (e.symm.mapEdgeSet z) = f.mapEdgeSet z := by
    rintro ⟨z, hz⟩
    induction z using Sym2.ind with
    | _ u v =>
      refine Subtype.ext ?_
      change s(f (e (e.symm u)), f (e (e.symm v))) = s(f u, f v)
      rw [e.apply_symm_apply, e.apply_symm_apply]
  have h := hC (f.comp e.toCopy) (e.symm.mapEdgeSet x) (e.symm.mapEdgeSet y)
    (by rw [key, key]; exact hxy)
  exact e.symm.mapEdgeSet.injective h

theorem isRainbowFor_congr (e : L ≃g L') (C : G.EdgeLabeling K) :
    C.IsRainbowFor L ↔ C.IsRainbowFor L' :=
  ⟨isRainbowFor_of_iso e, isRainbowFor_of_iso e.symm⟩

/-- `maxAntiRamseyNumber` only depends on the isomorphism class of the sample graph. -/
theorem maxAntiRamseyNumber_congr (e : L ≃g L') (n m : ℕ) :
    maxAntiRamseyNumber n m L = maxAntiRamseyNumber n m L' := by
  unfold maxAntiRamseyNumber
  congr 1
  ext r
  simp only [isRainbowFor_congr e]

end Iso

section CompleteBipartite

theorem completeBipartiteGraph_adj {V W : Type*} (x y : V ⊕ W) :
    (completeBipartiteGraph V W).Adj x y ↔
      (x.isLeft ∧ y.isRight ∨ x.isRight ∧ y.isLeft) := Iff.rfl

theorem connected_completeBipartiteGraph {s t : ℕ} (hs : 0 < s) (ht : 0 < t) :
    (completeBipartiteGraph (Fin s) (Fin t)).Connected := by
  have hlr : ∀ (i : Fin s) (j : Fin t),
      (completeBipartiteGraph (Fin s) (Fin t)).Adj (.inl i) (.inr j) := fun i j ↦ by simp
  let i₀ : Fin s := ⟨0, hs⟩
  let j₀ : Fin t := ⟨0, ht⟩
  have hreach : ∀ x, (completeBipartiteGraph (Fin s) (Fin t)).Reachable (.inl i₀) x := by
    rintro (i | j)
    · exact (hlr i₀ j₀).reachable.trans (hlr i j₀).symm.reachable
    · exact (hlr i₀ j).reachable
  have : Nonempty (Fin s ⊕ Fin t) := ⟨.inl i₀⟩
  exact ⟨fun x y ↦ (hreach x).symm.trans (hreach y)⟩

theorem isBipartite_completeBipartiteGraph (s t : ℕ) :
    (completeBipartiteGraph (Fin s) (Fin t)).IsBipartite :=
  ⟨(completeBipartiteGraph (Fin s) (Fin t)).recolorOfEquiv finTwoEquiv.symm
    (CompleteBipartiteGraph.bicoloring (Fin s) (Fin t))⟩

theorem completeBipartiteGraph_ne_starGraph {s t : ℕ} (hs : 2 ≤ s) (ht : 2 ≤ t)
    (v : Fin s ⊕ Fin t) : completeBipartiteGraph (Fin s) (Fin t) ≠ starGraph v := by
  intro h
  have key : ∀ x y, (completeBipartiteGraph (Fin s) (Fin t)).Adj x y ↔ (starGraph v).Adj x y :=
    fun x y ↦ by rw [h]
  rcases v with i | j
  · obtain ⟨i', hi'⟩ : ∃ i' : Fin s, i' ≠ i :=
      ⟨if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩, by
        intro hh
        have := congrArg Fin.val hh
        split_ifs at this with h0 <;> simp at this <;> omega⟩
    have := (key (.inl i') (.inr ⟨0, by omega⟩)).mp (by simp)
    simp [starGraph_adj, hi'] at this
  · obtain ⟨j', hj'⟩ : ∃ j' : Fin t, j' ≠ j :=
      ⟨if j.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩, by
        intro hh
        have := congrArg Fin.val hh
        split_ifs at this with h0 <;> simp at this <;> omega⟩
    have := (key (.inl ⟨0, by omega⟩) (.inr j')).mp (by simp)
    simp [starGraph_adj, hj'] at this

/-- A connected graph isomorphic to `K_{s,t}` with `s ≤ 1` or `t ≤ 1` is a star. -/
theorem exists_eq_starGraph {V : Type*} {L : SimpleGraph V} (hL : L.Connected) {s t : ℕ}
    (e : L ≃g completeBipartiteGraph (Fin s) (Fin t)) (hst : s < 2 ∨ t < 2) :
    ∃ v, L = starGraph v := by
  have hadj : ∀ x y, L.Adj x y ↔
      ((e x).isLeft ∧ (e y).isRight ∨ (e x).isRight ∧ (e y).isLeft) := fun x y ↦
    e.map_adj_iff.symm
  -- without edges a connected graph has a single vertex
  have hbot : (∀ x y, ¬ L.Adj x y) → ∃ v, L = starGraph v := by
    intro hno
    obtain ⟨v⟩ := hL.nonempty
    refine ⟨v, ?_⟩
    have hsub : ∀ x y : V, x = y := by
      intro x y
      obtain ⟨p⟩ := hL.preconnected x y
      cases p with
      | nil => rfl
      | cons h _ => exact (hno _ _ h).elim
    ext x y
    simp [hsub x y]
  -- one side has at most one vertex
  rcases hst with hs | ht
  · by_cases hs0 : s = 0
    · subst hs0
      refine hbot fun x y h ↦ ?_
      rw [hadj] at h
      rcases hx : e x with i | j <;> rcases hy : e y with i' | j'
      · exact i.elim0
      · exact i.elim0
      · exact i'.elim0
      · simp [hx, hy] at h
    · obtain rfl : s = 1 := by omega
      refine ⟨e.symm (.inl 0), ?_⟩
      ext x y
      have hx0 : ∀ x, x = e.symm (.inl 0) ↔ (e x).isLeft := by
        intro x
        rw [← e.injective.eq_iff, e.apply_symm_apply]
        rcases e x with i | j
        · simp [Subsingleton.elim i 0]
        · simp
      rw [starGraph_adj, hadj, hx0, hx0]
      constructor
      · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
        · refine ⟨?_, Or.inl h₁⟩
          rintro rfl
          cases hx : e x <;> simp [hx] at h₁ h₂
        · refine ⟨?_, Or.inr h₂⟩
          rintro rfl
          cases hx : e x <;> simp [hx] at h₁ h₂
      · rintro ⟨hne, h | h⟩
        · refine Or.inl ⟨h, ?_⟩
          by_contra hr
          have hyl : (e y).isLeft := by cases hy : e y <;> simp [hy] at hr ⊢
          exact hne (((hx0 x).mpr h).trans ((hx0 y).mpr hyl).symm)
        · refine Or.inr ⟨?_, h⟩
          by_contra hr
          have hxl : (e x).isLeft := by cases hx : e x <;> simp [hx] at hr ⊢
          exact hne (((hx0 x).mpr hxl).trans ((hx0 y).mpr h).symm)
  · by_cases ht0 : t = 0
    · subst ht0
      refine hbot fun x y h ↦ ?_
      rw [hadj] at h
      rcases hx : e x with i | j <;> rcases hy : e y with i' | j'
      · simp [hx, hy] at h
      · exact j'.elim0
      · exact j.elim0
      · exact j.elim0
    · obtain rfl : t = 1 := by omega
      refine ⟨e.symm (.inr 0), ?_⟩
      ext x y
      have hx0 : ∀ x, x = e.symm (.inr 0) ↔ (e x).isRight := by
        intro x
        rw [← e.injective.eq_iff, e.apply_symm_apply]
        rcases e x with i | j
        · simp
        · simp [Subsingleton.elim j 0]
      rw [starGraph_adj, hadj, hx0, hx0]
      constructor
      · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
        · refine ⟨?_, Or.inr h₂⟩
          rintro rfl
          cases hx : e x <;> simp [hx] at h₁ h₂
        · refine ⟨?_, Or.inl h₁⟩
          rintro rfl
          cases hx : e x <;> simp [hx] at h₁ h₂
      · rintro ⟨hne, h | h⟩
        · refine Or.inr ⟨h, ?_⟩
          by_contra hr
          have hyl : (e y).isRight := by cases hy : e y <;> simp [hy] at hr ⊢
          exact hne (((hx0 x).mpr h).trans ((hx0 y).mpr hyl).symm)
        · refine Or.inl ⟨?_, h⟩
          by_contra hr
          have hxl : (e x).isRight := by cases hx : e x <;> simp [hx] at hr ⊢
          exact hne (((hx0 x).mpr hxl).trans ((hx0 y).mpr h).symm)

end CompleteBipartite

/-- The question of [BEGS89, Section 8] is equivalent to its restriction to the complete bipartite
graphs `K_{s,t}` with `s, t ≥ 2`. This restriction is open; nothing about it is proved here. -/
theorem connectedBipartiteQuestion_iff : ConnectedBipartiteQuestion ↔
    ∀ s t : ℕ, 2 ≤ s → 2 ≤ t → ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      Tendsto (fun n : ℕ ↦ (maxAntiRamseyNumber n ⌈ε * n ^ 2⌉₊
        (completeBipartiteGraph (Fin s) (Fin t)) : ℝ) / n) atTop atTop := by
  constructor
  · intro h s t hs ht ε hε hε'
    exact h (Fin s ⊕ Fin t) (completeBipartiteGraph (Fin s) (Fin t))
      (connected_completeBipartiteGraph (by omega) (by omega))
      (isBipartite_completeBipartiteGraph s t) (completeBipartiteGraph_ne_starGraph hs ht) ε hε hε'
  · intro h V _ L hL hL' hstar ε hε hε'
    by_cases hst : ∃ s t : ℕ, Nonempty (L ≃g completeBipartiteGraph (Fin s) (Fin t))
    · obtain ⟨s, t, ⟨e⟩⟩ := hst
      have hs : 2 ≤ s ∧ 2 ≤ t := by
        by_contra hlt
        obtain ⟨v, hv⟩ := exists_eq_starGraph hL e (by omega)
        exact hstar v hv
      simp only [maxAntiRamseyNumber_congr e]
      exact h s t hs.1 hs.2 ε hε hε'
    · refine Erdos810Proofs.sarkozy_selkow V L hL hL' (fun s t ↦ ?_) ε hε hε'
      exact not_nonempty_iff.mp fun he ↦ hst ⟨s, t, he⟩

/-- The two proofs of the statement for the path agree: it is the special case of
`sarkozy_selkow`. -/
example (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1 / 2) :
    Tendsto (fun n : ℕ ↦ (maxAntiRamseyNumber n ⌈ε * n ^ 2⌉₊ (pathGraph 4) : ℝ) / n)
      atTop atTop := by
  obtain ⟨h₁, h₂, h₃⟩ := Erdos810.erdos_810.test.pathGraph_four
  exact Erdos810Proofs.sarkozy_selkow (Fin 4) (pathGraph 4) h₁ h₂ h₃ ε hε hε'

end Erdos810Checks

#print axioms Erdos810Checks.connectedBipartiteQuestion_iff
