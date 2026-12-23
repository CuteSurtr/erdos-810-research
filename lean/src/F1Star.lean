import EndpointBound

/-! # star edge-colourings and their local form

Paper wording: for a proper edge-colouring χ, "star" = proper and
no 2-coloured path with 4 edges and no 2-coloured C4. S_c = V(M_c) is the set of vertices covered
by the colour class c (`colorSupport C c` of the 43-module package).

Lemma 0: for proper χ, χ is star ⟺ for every vertex x and distinct neighbours w, v of x,
NOT (w ∈ S_{χ(xv)} and v ∈ S_{χ(xw)}).  Formalized as `isStar_iff_localStar`.

Package notions reused: `ProperAtVertices`, `AdjOfColor`, `colorSupport`, `mem_colorSupport`,
`ProperAtVertices.unique_color_neighbor`, `get_swap` (Erdos810, package).
-/

set_option autoImplicit false

open SimpleGraph

namespace Erdos810.F1

variable {V K : Type*} {G : SimpleGraph V}

/-- `Meets C x v w`: the colour of the edge `xv` occurs at `w`, i.e. `w ∈ S_{χ(xv)}`.
(Used only inside proofs; the statements use `colorSupport`.) -/
def Meets (C : G.EdgeLabeling K) (x v w : V) : Prop :=
  ∃ c, AdjOfColor C c x v ∧ ∃ y, AdjOfColor C c w y

/-- `y₀ – y₁ – y₂ – y₃ – y₄` is a path with four edges (five distinct vertices) whose four edges
carry at most two colours `a, b` ("2-coloured path with 4 edges"). -/
def TwoColouredP5 (C : G.EdgeLabeling K) (y₀ y₁ y₂ y₃ y₄ : V) : Prop :=
  [y₀, y₁, y₂, y₃, y₄].Nodup ∧ ∃ a b : K,
    (AdjOfColor C a y₀ y₁ ∨ AdjOfColor C b y₀ y₁) ∧ (AdjOfColor C a y₁ y₂ ∨ AdjOfColor C b y₁ y₂) ∧
    (AdjOfColor C a y₂ y₃ ∨ AdjOfColor C b y₂ y₃) ∧ (AdjOfColor C a y₃ y₄ ∨ AdjOfColor C b y₃ y₄)

/-- `y₀ – y₁ – y₂ – y₃ – y₀` is a 4-cycle (four distinct vertices, chords allowed) whose four edges
carry at most two colours ("2-coloured C4"). -/
def TwoColouredC4 (C : G.EdgeLabeling K) (y₀ y₁ y₂ y₃ : V) : Prop :=
  [y₀, y₁, y₂, y₃].Nodup ∧ ∃ a b : K,
    (AdjOfColor C a y₀ y₁ ∨ AdjOfColor C b y₀ y₁) ∧ (AdjOfColor C a y₁ y₂ ∨ AdjOfColor C b y₁ y₂) ∧
    (AdjOfColor C a y₂ y₃ ∨ AdjOfColor C b y₂ y₃) ∧ (AdjOfColor C a y₃ y₀ ∨ AdjOfColor C b y₃ y₀)

/-- Star edge-colouring: proper, no 2-coloured path with 4 edges, and no
2-coloured C4.  "2-coloured" = the edges use at most two colours; for proper colourings this is
the same as "coloured a, b, a, b" (`alt_of_P5`, `alt_of_C4`). -/
def IsStar (C : G.EdgeLabeling K) : Prop :=
  ProperAtVertices C ∧ (∀ y₀ y₁ y₂ y₃ y₄ : V, ¬ TwoColouredP5 C y₀ y₁ y₂ y₃ y₄) ∧
    (∀ y₀ y₁ y₂ y₃ : V, ¬ TwoColouredC4 C y₀ y₁ y₂ y₃)

/-- Right-hand side of Lemma 0: for every vertex `x` and distinct neighbours `w, v` of `x`,
not both `w ∈ S_{χ(xv)}` and `v ∈ S_{χ(xw)}`. -/
def LocalStar [Fintype V] (C : G.EdgeLabeling K) : Prop :=
  ∀ (x w v : V) (hxw : G.Adj x w) (hxv : G.Adj x v), w ≠ v →
    ¬ (w ∈ colorSupport C (C.get x v hxv) ∧ v ∈ colorSupport C (C.get x w hxw))

theorem nodup4 {α : Type*} {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : [a, b, c, d].Nodup := by
  simp [List.nodup_nil, hab, hac, had, hbc, hbd, hcd]

theorem nodup5 {α : Type*} {a b c d e : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hae : a ≠ e) (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e)
    (hde : d ≠ e) : [a, b, c, d, e].Nodup := by
  simp [List.nodup_nil, hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde]

/-- In a proper colouring, two edges `pq`, `qr` with `p ≠ r` have different colours. -/
theorem colours_ne {C : G.EdgeLabeling K} (hp : ProperAtVertices C) {a b : K} {p q r : V}
    (h₁ : AdjOfColor C a p q) (h₂ : AdjOfColor C b q r) (hpr : p ≠ r) : a ≠ b := by
  obtain ⟨e₁, rfl⟩ := h₁
  obtain ⟨e₂, rfl⟩ := h₂
  exact hp e₁ e₂ hpr

theorem mem_support_get_iff [Fintype V] {C : G.EdgeLabeling K} {x v w : V} (hxv : G.Adj x v) :
    w ∈ colorSupport C (C.get x v hxv) ↔ Meets C x v w := by
  rw [mem_colorSupport]
  constructor
  · intro h
    exact ⟨_, ⟨hxv, rfl⟩, h⟩
  · rintro ⟨c, ⟨h, rfl⟩, hw⟩
    exact hw

theorem Meets.swap {C : G.EdgeLabeling K} {x v w : V} (h : Meets C x v w) : Meets C v x w := by
  obtain ⟨c, hc, hw⟩ := h
  exact ⟨c, hc.symm, hw⟩

/-- The local condition in `Meets` form. -/
theorem LocalStar.meets [Fintype V] {C : G.EdgeLabeling K} (hl : LocalStar C) {x w v : V}
    (hxw : G.Adj x w) (hxv : G.Adj x v) (hne : w ≠ v) : ¬ (Meets C x v w ∧ Meets C x w v) :=
  fun h ↦ hl x w v hxw hxv hne ⟨(mem_support_get_iff hxv).2 h.1, (mem_support_get_iff hxw).2 h.2⟩

/-- Proper + at most two colours on a 4-edge path ⇒ the colours alternate a, b, a, b. -/
theorem alt_of_P5 {C : G.EdgeLabeling K} (hp : ProperAtVertices C) {y₀ y₁ y₂ y₃ y₄ : V}
    (h : TwoColouredP5 C y₀ y₁ y₂ y₃ y₄) :
    ∃ a b : K, AdjOfColor C a y₀ y₁ ∧ AdjOfColor C b y₁ y₂ ∧ AdjOfColor C a y₂ y₃ ∧
      AdjOfColor C b y₃ y₄ := by
  obtain ⟨hnd, a, b, h01, h12, h23, h34⟩ := h
  have n02 : y₀ ≠ y₂ := by rintro rfl; simp at hnd
  have n13 : y₁ ≠ y₃ := by rintro rfl; simp at hnd
  have n24 : y₂ ≠ y₄ := by rintro rfl; simp at hnd
  rcases h01 with h01 | h01 <;> rcases h12 with h12 | h12 <;> rcases h23 with h23 | h23 <;>
    rcases h34 with h34 | h34 <;>
    first
    | exact ⟨_, _, h01, h12, h23, h34⟩
    | exact (colours_ne hp h01 h12 n02 rfl).elim
    | exact (colours_ne hp h12 h23 n13 rfl).elim
    | exact (colours_ne hp h23 h34 n24 rfl).elim

/-- Proper + at most two colours on a 4-cycle ⇒ the colours alternate a, b, a, b. -/
theorem alt_of_C4 {C : G.EdgeLabeling K} (hp : ProperAtVertices C) {y₀ y₁ y₂ y₃ : V}
    (h : TwoColouredC4 C y₀ y₁ y₂ y₃) :
    ∃ a b : K, AdjOfColor C a y₀ y₁ ∧ AdjOfColor C b y₁ y₂ ∧ AdjOfColor C a y₂ y₃ ∧
      AdjOfColor C b y₃ y₀ := by
  obtain ⟨hnd, a, b, h01, h12, h23, h30⟩ := h
  have n02 : y₀ ≠ y₂ := by rintro rfl; simp at hnd
  have n13 : y₁ ≠ y₃ := by rintro rfl; simp at hnd
  have n20 : y₂ ≠ y₀ := Ne.symm n02
  rcases h01 with h01 | h01 <;> rcases h12 with h12 | h12 <;> rcases h23 with h23 | h23 <;>
    rcases h30 with h30 | h30 <;>
    first
    | exact ⟨_, _, h01, h12, h23, h30⟩
    | exact (colours_ne hp h01 h12 n02 rfl).elim
    | exact (colours_ne hp h12 h23 n13 rfl).elim
    | exact (colours_ne hp h23 h30 n20 rfl).elim

/-- **(F-a) Lemma 0.** For a proper edge-colouring `C` of a finite simple graph:
`C` is star ⟺ for every `x` and distinct neighbours `w, v` of `x`,
`¬ (w ∈ S_{χ(xv)} ∧ v ∈ S_{χ(xw)})`. -/
theorem isStar_iff_localStar [Fintype V] {C : G.EdgeLabeling K} (hp : ProperAtVertices C) :
    IsStar C ↔ LocalStar C := by
  constructor
  · rintro ⟨-, hP, hC⟩ x w v hxw hxv hwv ⟨hw, hv⟩
    obtain ⟨a, hxa, u', hwu'⟩ := (mem_support_get_iff hxv).1 hw
    obtain ⟨b, hxb, u, hvu⟩ := (mem_support_get_iff hxw).1 hv
    -- hxa : x –a– v, hwu' : w –a– u', hxb : x –b– w, hvu : v –b– u
    have nxv : x ≠ v := hxv.ne
    have nxw : x ≠ w := hxw.ne
    have nvu : v ≠ u := by obtain ⟨h, -⟩ := hvu; exact h.ne
    have nwu' : w ≠ u' := by obtain ⟨h, -⟩ := hwu'; exact h.ne
    have nux : u ≠ x := by
      intro h; rw [h] at hvu; exact colours_ne hp hvu hxb hwv.symm rfl
    have nuw : u ≠ w := by
      intro h; rw [h] at hvu; exact colours_ne hp hvu hxb.symm nxv.symm rfl
    have nu'x : u' ≠ x := by
      intro h; rw [h] at hwu'; exact colours_ne hp hwu' hxa hwv rfl
    have nu'v : u' ≠ v := by
      intro h; rw [h] at hwu'; exact colours_ne hp hwu' hxa.symm nxw.symm rfl
    by_cases huu : u = u'
    · -- 2-coloured C4  u –b– v –a– x –b– w –a– u
      have hwu : AdjOfColor C a w u := by rw [huu]; exact hwu'
      exact hC u v x w ⟨nodup4 nvu.symm nux nuw nxv.symm hwv.symm nxw, b, a,
        Or.inl hvu.symm, Or.inr hxa.symm, Or.inl hxb, Or.inr hwu⟩
    · -- 2-coloured path  u –b– v –a– x –b– w –a– u'
      exact hP u v x w u' ⟨nodup5 nvu.symm nux nuw huu nxv.symm hwv.symm nu'v.symm nxw
        nu'x.symm nwu', b, a, Or.inl hvu.symm, Or.inr hxa.symm, Or.inl hxb, Or.inr hwu'⟩
  · intro hl
    refine ⟨hp, ?_, ?_⟩
    · intro y₀ y₁ y₂ y₃ y₄ h
      have halt := alt_of_P5 hp h
      obtain ⟨hnd, -⟩ := h
      obtain ⟨a, b, h01, h12, h23, h34⟩ := halt
      have n13 : y₁ ≠ y₃ := by rintro rfl; simp at hnd
      have e21 : G.Adj y₂ y₁ := by obtain ⟨e, -⟩ := h12; exact e.symm
      have e23 : G.Adj y₂ y₃ := by obtain ⟨e, -⟩ := h23; exact e
      exact hl.meets e21 e23 n13 ⟨⟨a, h23, y₀, h01.symm⟩, ⟨b, h12.symm, y₄, h34⟩⟩
    · intro y₀ y₁ y₂ y₃ h
      have halt := alt_of_C4 hp h
      obtain ⟨hnd, -⟩ := h
      obtain ⟨a, b, h01, h12, h23, h30⟩ := halt
      have n13 : y₁ ≠ y₃ := by rintro rfl; simp at hnd
      have e21 : G.Adj y₂ y₁ := by obtain ⟨e, -⟩ := h12; exact e.symm
      have e23 : G.Adj y₂ y₃ := by obtain ⟨e, -⟩ := h23; exact e
      exact hl.meets e21 e23 n13 ⟨⟨a, h23, y₀, h01.symm⟩, ⟨b, h12.symm, y₀, h30⟩⟩

end Erdos810.F1
