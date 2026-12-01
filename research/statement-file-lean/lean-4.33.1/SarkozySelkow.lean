import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Regularity.Lemma

/-!
# Rainbow copies of a connected bipartite graph, part 1: combinatorial lemmas

The three files `SarkozySelkow`, `SarkozySelkowRegularity` and `SarkozySelkowMain` prove the theorem
that [SaSe06] is cited for in `Erdos810.lean`: if `L` is a connected bipartite graph that is not
complete bipartite, `ε > 0` and `c` are fixed and `n` is large, then no graph with `n` vertices and
at least `ε n²` edges has an edge coloring with at most `c n` colors in which every copy of `L` is
rainbow. The proof given here was written for this file and may differ from the published one.

This part has three lemmas. `exists_common`: many vertices with many neighbors in a set contain a
large set with a large common neighborhood (pigeonhole). `exists_induced_path`: the graph `L` contains
an induced path `a b c d`. `exists_copy`: `L` embeds in a complete bipartite graph minus the edge
`a d`.
-/

open Finset

namespace SarkozySelkow

/-! ### Common neighbors -/

/-- If every vertex of `I` is related to at least `m` elements of `U` and `m` is a fixed proportion
of the size of `U`, then some `t` vertices of `I` have at least `s` common related elements. -/
theorem exists_common {ι β : Type*} (R : ι → β → Prop) [∀ i u, Decidable (R i u)] (I : Finset ι) (U : Finset β) (t s m : ℕ)
    (hI : 0 < #I) (ht : t ≤ #I) (hdeg : ∀ i ∈ I, m ≤ #{u ∈ U | R i u})
    (h : t * #U + #I * (2 ^ #I * s) ≤ #I * m) :
    ∃ T ⊆ I, #T = t ∧ ∃ S ⊆ U, #S = s ∧ ∀ i ∈ T, ∀ u ∈ S, R i u := by
  classical
  let d : β → ℕ := fun u ↦ #{i ∈ I | R i u}
  have hsum : ∑ i ∈ I, #{u ∈ U | R i u} = ∑ u ∈ U, d u :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := I) (t := U) R
  have hlow : #I * m ≤ ∑ u ∈ U, d u := by
    rw [← hsum, ← smul_eq_mul]
    exact card_nsmul_le_sum _ _ _ hdeg
  let U₁ : Finset β := {u ∈ U | t ≤ d u}
  have hup : ∑ u ∈ U, d u ≤ #I * #U₁ + t * #U := by
    calc ∑ u ∈ U, d u ≤ ∑ u ∈ U, ((if t ≤ d u then #I else 0) + t) := by
          refine sum_le_sum fun u _ ↦ ?_
          split_ifs with hu
          · exact (card_filter_le _ _).trans (Nat.le_add_right _ _)
          · omega
      _ = #I * #U₁ + t * #U := by
          rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul]
          exact congrArg₂ (· + ·) (mul_comm _ _) (mul_comm _ _)
  have hU₁ : 2 ^ #I * s ≤ #U₁ := by
    have : #I * (2 ^ #I * s) ≤ #I * #U₁ := by omega
    exact Nat.le_of_mul_le_mul_left this hI
  have hchoose : ∀ u, ∃ T ⊆ I, u ∈ U₁ → #T = t ∧ ∀ i ∈ T, R i u := by
    intro u
    by_cases hu : u ∈ U₁
    · obtain ⟨T, hT, hTt⟩ := exists_subset_card_eq (mem_filter.mp hu).2
      exact ⟨T, hT.trans (filter_subset _ _), fun _ ↦
        ⟨hTt, fun i hi ↦ (mem_filter.mp (hT hi)).2⟩⟩
    · exact ⟨∅, empty_subset _, fun h ↦ absurd h hu⟩
  choose f hfI hf using hchoose
  have hmaps : ∀ u ∈ U₁, f u ∈ I.powersetCard t := fun u hu ↦
    mem_powersetCard.mpr ⟨hfI u, (hf u hu).1⟩
  have hcard : #(I.powersetCard t) * s ≤ #U₁ := by
    have hsub : I.powersetCard t ⊆ I.powerset := fun T hT ↦
      mem_powerset.mpr (mem_powersetCard.mp hT).1
    have := card_le_card hsub
    rw [card_powerset] at this
    exact (Nat.mul_le_mul_right s this).trans hU₁
  obtain ⟨T, hT, hTs⟩ : ∃ T ∈ I.powersetCard t, s ≤ #{u ∈ U₁ | f u = T} := by
    by_contra! hlt
    have hne : 0 < #(I.powersetCard t) := card_pos.mpr (powersetCard_nonempty.mpr ht)
    obtain ⟨T₀, hT₀⟩ := card_pos.mp hne
    have hs : 0 < s := (Nat.zero_le _).trans_lt (hlt T₀ hT₀)
    have h₁ := card_le_mul_card_image_of_maps_to hmaps (s - 1)
      fun T hT ↦ Nat.le_sub_one_of_lt (hlt T hT)
    have h₂ : (s - 1) * #(I.powersetCard t) < s * #(I.powersetCard t) :=
      Nat.mul_lt_mul_of_pos_right (Nat.sub_lt hs one_pos) hne
    rw [mul_comm s] at h₂
    omega
  obtain ⟨S, hS, hSs⟩ := exists_subset_card_eq hTs
  refine ⟨T, (mem_powersetCard.mp hT).1, (mem_powersetCard.mp hT).2, S, ?_, hSs, ?_⟩
  · exact (hS.trans (filter_subset _ _)).trans (filter_subset _ _)
  · intro i hi u hu
    obtain ⟨hu₁, hfu⟩ := mem_filter.mp (hS hu)
    exact (hf u hu₁).2 i (by rw [hfu]; exact hi)

/-! ### Connected bipartite graphs that are not complete bipartite -/

section Structure
variable {W : Type*} {L : SimpleGraph W}

/-- If the ends of every walk with three edges are adjacent, then vertices of different colors that
are joined by a walk are adjacent. -/
theorem adj_of_walk (col : L.Coloring Bool)
    (H : ∀ a b c d, L.Adj a b → L.Adj b c → L.Adj c d → L.Adj a d) :
    ∀ {x y : W}, L.Walk x y → (col x ≠ col y → L.Adj x y) ∧
      (col x = col y → x = y ∨ ∃ w, L.Adj x w ∧ L.Adj w y)
  | _, _, .nil => ⟨fun h ↦ absurd rfl h, fun _ ↦ Or.inl rfl⟩
  | x, y, .cons (v := v) h q => by
    obtain ⟨h₁, h₂⟩ := adj_of_walk col H q
    have hxv : col x ≠ col v := col.valid h
    constructor
    · intro hxy
      have hvy : col v = col y := by
        revert hxv hxy
        cases col x <;> cases col v <;> cases col y <;> simp
      rcases h₂ hvy with rfl | ⟨w, hvw, hwy⟩
      · exact h
      · exact H x v w y h hvw hwy
    · intro hxy
      have hvy : col v ≠ col y := by
        rw [← hxy]
        exact hxv.symm
      exact Or.inr ⟨v, h, h₁ hvy⟩

/-- A bipartite graph in which any two vertices of different colors are adjacent is complete
bipartite. -/
theorem iso_completeBipartiteGraph [Finite W] (col : L.Coloring Bool)
    (h : ∀ x y, col x ≠ col y → L.Adj x y) :
    ∃ s t : ℕ, Nonempty (L ≃g completeBipartiteGraph (Fin s) (Fin t)) := by
  classical
  let e₀ : W ≃ {v // col v = true} ⊕ {v // ¬ col v = true} :=
    (Equiv.sumCompl fun v ↦ col v = true).symm
  let e := e₀.trans (Equiv.sumCongr (Finite.equivFin {v // col v = true})
    (Finite.equivFin {v // ¬ col v = true}))
  have hleft : ∀ v, (e v).isLeft = col v := by
    intro v
    by_cases hv : col v = true
    · simp [e, e₀, hv]
    · simp [e, e₀, hv]
  have hright : ∀ v, (e v).isRight = !col v := by
    intro v
    rw [← hleft v]
    cases e v <;> rfl
  refine ⟨_, _, ⟨⟨e, ?_⟩⟩⟩
  intro x y
  change ((e x).isLeft ∧ (e y).isRight ∨ (e x).isRight ∧ (e y).isLeft) ↔ L.Adj x y
  rw [hleft, hleft, hright, hright]
  constructor
  · intro hxy
    refine h x y ?_
    revert hxy
    cases col x <;> cases col y <;> simp
  · intro hxy
    have := col.valid hxy
    revert this
    cases col x <;> cases col y <;> simp

/-- A connected bipartite graph that is not complete bipartite contains an induced path with three
edges. -/
theorem exists_induced_path [Finite W] (hL : L.Connected) (col : L.Coloring Bool)
    (hne : ∀ s t : ℕ, IsEmpty (L ≃g completeBipartiteGraph (Fin s) (Fin t))) :
    ∃ a b c d, L.Adj a b ∧ L.Adj c b ∧ L.Adj c d ∧ ¬ L.Adj a d ∧
      col a = true ∧ col b = false ∧ col c = true ∧ col d = false := by
  have h : ∃ a b c d, L.Adj a b ∧ L.Adj b c ∧ L.Adj c d ∧ ¬ L.Adj a d := by
    by_contra! H
    obtain ⟨s, t, ⟨e⟩⟩ := iso_completeBipartiteGraph col fun x y hxy ↦
      (adj_of_walk col H (hL.preconnected x y).some).1 hxy
    exact (hne s t).false e
  obtain ⟨a, b, c, d, hab, hbc, hcd, had⟩ := h
  have h₁ := col.valid hab
  have h₂ := col.valid hbc
  have h₃ := col.valid hcd
  by_cases ha : col a = true
  · refine ⟨a, b, c, d, hab, hbc.symm, hcd, had, ha, ?_, ?_, ?_⟩ <;>
      revert h₁ h₂ h₃ ha <;> cases col a <;> cases col b <;> cases col c <;> cases col d <;> simp
  · refine ⟨d, c, b, a, hcd.symm, hbc, hab.symm, fun h ↦ had h.symm, ?_, ?_, ?_, ?_⟩ <;>
      revert h₁ h₂ h₃ ha <;> cases col a <;> cases col b <;> cases col c <;> cases col d <;> simp

end Structure

/-! ### Copies -/

section Copies
variable {V W K : Type*} {G : SimpleGraph V} {L : SimpleGraph W}

/-- `L` embeds in a complete bipartite graph minus the edge `a d`, if `a₀ d₀` is not an edge of
`L`. -/
theorem exists_copy [Fintype W] (col : L.Coloring Bool) {a₀ b₀ c₀ d₀ : W} (ha₀ : col a₀ = true)
    (hb₀ : col b₀ = false) (hc₀ : col c₀ = true) (hd₀ : col d₀ = false) (hac₀ : a₀ ≠ c₀)
    (hbd₀ : b₀ ≠ d₀) (had₀ : ¬ L.Adj a₀ d₀) {a b c d : V} (hab : G.Adj a b) (hcb : G.Adj c b)
    (hcd : G.Adj c d) (hac : a ≠ c) (hbd : b ≠ d) (had : a ≠ d) {A B : Finset V}
    (hA : Fintype.card W ≤ #A) (hB : Fintype.card W ≤ #B) (hAB : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y)
    (hAb : ∀ x ∈ A, G.Adj x b) (hAd : ∀ x ∈ A, G.Adj x d) (haB : ∀ y ∈ B, G.Adj a y)
    (hcB : ∀ y ∈ B, G.Adj c y) (haA : a ∉ A) (hcA : c ∉ A) (hbB : b ∉ B) (hdB : d ∉ B) :
    ∃ f : L.Copy G, f a₀ = a ∧ f b₀ = b ∧ f c₀ = c ∧ f d₀ = d := by
  classical
  obtain ⟨gA⟩ : Nonempty (W ↪ A) :=
    Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_coe])
  obtain ⟨gB⟩ : Nonempty (W ↪ B) :=
    Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_coe])
  have hgA : ∀ {x y}, (gA x : V) = gA y → x = y := fun h ↦ gA.injective (Subtype.ext h)
  have hgB : ∀ {x y}, (gB x : V) = gB y → x = y := fun h ↦ gB.injective (Subtype.ext h)
  have hmA : ∀ x, (gA x : V) ∈ A := fun x ↦ (gA x).2
  have hmB : ∀ x, (gB x : V) ∈ B := fun x ↦ (gB x).2
  let l : W → V := fun v ↦ if v = a₀ then a else if v = c₀ then c else gA v
  let r : W → V := fun v ↦ if v = b₀ then b else if v = d₀ then d else gB v
  have hl3 : ∀ x, (x = a₀ ∧ l x = a) ∨ (x = c₀ ∧ l x = c) ∨ l x = gA x := by
    intro x
    by_cases h₁ : x = a₀
    · exact Or.inl ⟨h₁, if_pos h₁⟩
    by_cases h₂ : x = c₀
    · exact Or.inr (Or.inl ⟨h₂, (if_neg h₁).trans (if_pos h₂)⟩)
    · exact Or.inr (Or.inr ((if_neg h₁).trans (if_neg h₂)))
  have hr3 : ∀ x, (x = b₀ ∧ r x = b) ∨ (x = d₀ ∧ r x = d) ∨ r x = gB x := by
    intro x
    by_cases h₁ : x = b₀
    · exact Or.inl ⟨h₁, if_pos h₁⟩
    by_cases h₂ : x = d₀
    · exact Or.inr (Or.inl ⟨h₂, (if_neg h₁).trans (if_pos h₂)⟩)
    · exact Or.inr (Or.inr ((if_neg h₁).trans (if_neg h₂)))
  have hl : Function.Injective l := by
    intro x y hxy
    rcases hl3 x with ⟨hx, ex⟩ | ⟨hx, ex⟩ | ex <;>
      rcases hl3 y with ⟨hy, ey⟩ | ⟨hy, ey⟩ | ey <;> rw [ex, ey] at hxy
    · rw [hx, hy]
    · exact absurd hxy hac
    · exact (haA (by rw [hxy]; exact hmA y)).elim
    · exact absurd hxy.symm hac
    · rw [hx, hy]
    · exact (hcA (by rw [hxy]; exact hmA y)).elim
    · exact (haA (by rw [← hxy]; exact hmA x)).elim
    · exact (hcA (by rw [← hxy]; exact hmA x)).elim
    · exact hgA hxy
  have hr : Function.Injective r := by
    intro x y hxy
    rcases hr3 x with ⟨hx, ex⟩ | ⟨hx, ex⟩ | ex <;>
      rcases hr3 y with ⟨hy, ey⟩ | ⟨hy, ey⟩ | ey <;> rw [ex, ey] at hxy
    · rw [hx, hy]
    · exact absurd hxy hbd
    · exact (hbB (by rw [hxy]; exact hmB y)).elim
    · exact absurd hxy.symm hbd
    · rw [hx, hy]
    · exact (hdB (by rw [hxy]; exact hmB y)).elim
    · exact (hbB (by rw [← hxy]; exact hmB x)).elim
    · exact (hdB (by rw [← hxy]; exact hmB x)).elim
    · exact hgB hxy
  have hadj : ∀ x y, ¬ (x = a₀ ∧ y = d₀) → G.Adj (l x) (r y) := by
    intro x y hxy
    rcases hl3 x with ⟨hx, ex⟩ | ⟨hx, ex⟩ | ex <;>
      rcases hr3 y with ⟨hy, ey⟩ | ⟨hy, ey⟩ | ey <;> rw [ex, ey]
    · exact hab
    · exact absurd ⟨hx, hy⟩ hxy
    · exact haB _ (hmB y)
    · exact hcb
    · exact hcd
    · exact hcB _ (hmB y)
    · exact hAb _ (hmA x)
    · exact hAd _ (hmA x)
    · exact hAB _ (hmA x) _ (hmB y)
  have hla : l a₀ = a := if_pos rfl
  have hlc : l c₀ = c := (if_neg hac₀.symm).trans (if_pos rfl)
  have hrb : r b₀ = b := if_pos rfl
  have hrd : r d₀ = d := (if_neg hbd₀.symm).trans (if_pos rfl)
  let f : W → V := fun v ↦ if col v = true then l v else r v
  have hlv : ∀ {v}, col v = true → f v = l v := fun h ↦ if_pos h
  have hrv : ∀ {v}, col v = false → f v = r v := fun h ↦ if_neg (by simp [h])
  have hlr : ∀ x y, l x ≠ r y := by
    intro x y h
    by_cases hxy : x = a₀ ∧ y = d₀
    · rw [hxy.1, hxy.2, hla, hrd] at h
      exact had h
    · exact (hadj x y hxy).ne h
  have hf : ∀ {x y}, L.Adj x y → G.Adj (f x) (f y) := by
    intro x y hxy
    have hcol := col.valid hxy
    cases hx : col x <;> cases hy : col y
    · exact absurd (hx.trans hy.symm) hcol
    · rw [hrv hx, hlv hy]
      refine (hadj y x ?_).symm
      rintro ⟨hy', hx'⟩
      exact had₀ (by rw [← hy', ← hx']; exact hxy.symm)
    · rw [hlv hx, hrv hy]
      refine hadj x y ?_
      rintro ⟨hx', hy'⟩
      exact had₀ (by rw [← hx', ← hy']; exact hxy)
    · exact absurd (hx.trans hy.symm) hcol
  have hinj : Function.Injective f := by
    intro x y hxy
    cases hx : col x <;> cases hy : col y
    · rw [hrv hx, hrv hy] at hxy
      exact hr hxy
    · rw [hrv hx, hlv hy] at hxy
      exact absurd hxy.symm (hlr _ _)
    · rw [hlv hx, hrv hy] at hxy
      exact absurd hxy (hlr _ _)
    · rw [hlv hx, hlv hy] at hxy
      exact hl hxy
  refine ⟨⟨⟨f, hf⟩, hinj⟩, ?_, ?_, ?_, ?_⟩
  · exact (hlv ha₀).trans hla
  · exact (hrv hb₀).trans hrb
  · exact (hlv hc₀).trans hlc
  · exact (hrv hd₀).trans hrd

/-- `HasColor C a b k` says that `a b` is an edge with color `k`. -/
def HasColor (C : G.edgeSet → K) (a b : V) (k : K) : Prop :=
  ∃ h : G.Adj a b, C ⟨s(a, b), h⟩ = k

theorem HasColor.symm {C : G.edgeSet → K} {a b : V} {k : K} (h : HasColor C a b k) :
    HasColor C b a k := by
  obtain ⟨h, rfl⟩ := h
  exact ⟨h.symm, congrArg C (Subtype.ext Sym2.eq_swap)⟩

/-- Every copy of `L` in `G` gets different colors on its edges. -/
def Rainbow (C : G.edgeSet → K) (L : SimpleGraph W) : Prop :=
  ∀ f : L.Copy G, Function.Injective fun e ↦ C (f.mapEdgeSet e)

theorem Rainbow.false_of_hasColor {C : G.edgeSet → K} (hC : Rainbow C L) (f : L.Copy G)
    {p q p' q' : W} (h : L.Adj p q) (h' : L.Adj p' q') (hne : s(p, q) ≠ s(p', q')) {k : K}
    (hk : HasColor C (f p) (f q) k) (hk' : HasColor C (f p') (f q') k) : False := by
  obtain ⟨_, hk⟩ := hk
  obtain ⟨_, hk'⟩ := hk'
  have heq : C (f.mapEdgeSet ⟨s(p, q), h⟩) = C (f.mapEdgeSet ⟨s(p', q'), h'⟩) := hk.trans hk'.symm
  exact hne (congrArg Subtype.val (hC f heq))

end Copies

end SarkozySelkow

#print axioms SarkozySelkow.exists_common
#print axioms SarkozySelkow.exists_induced_path
#print axioms SarkozySelkow.exists_copy
#print axioms SarkozySelkow.Rainbow.false_of_hasColor
