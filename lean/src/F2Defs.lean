import LinearPalette

/-! # definitions and basic facts for the Lean proof of Theorem S4-A

Notation: `S_c = colorSupport C c` (vertices covered by colour `c`), `π_c = mate C c`.
`Meets C x w v` : the colour of the edge `xw` occurs at `v`, i.e. `v ∈ S_{χ(xw)}`.
`AltPath C y₀ y₁ y₂ y₃ y₄` : five distinct vertices, consecutive ones adjacent, with
χ(y₀y₁) = χ(y₂y₃) ≠ χ(y₁y₂) = χ(y₃y₄) (an alternating "abab" 4-edge path).
Package notions reused (package): `ProperAtVertices`, `AdjOfColor`, `colorSupport`, `rectangle`,
`ProperAtVertices.unique_color_neighbor`, `AdjOfColor.symm`, `get_swap`.
All finsets are built with classical decidability; statements never mention instances.
-/

set_option autoImplicit false

open SimpleGraph Finset

namespace Erdos810.F2

noncomputable section
open Classical

variable {V K : Type*} {G : SimpleGraph V}

/-- The partner of `x` in the colour class `c` (`x` itself if `x ∉ S_c`). -/
def mate (C : G.EdgeLabeling K) (c : K) (x : V) : V :=
  if h : ∃ y, AdjOfColor C c x y then h.choose else x

/-- `Meets C x w v`: the colour of the edge `xw` occurs at `v` (`v ∈ S_{χ(xw)}`). -/
def Meets (C : G.EdgeLabeling K) (x w v : V) : Prop :=
  ∃ c, AdjOfColor C c x w ∧ ∃ y, AdjOfColor C c v y

/-- Alternating 4-edge path `y₀ y₁ y₂ y₃ y₄`: five distinct vertices, and
χ(y₀y₁) = χ(y₂y₃) = a ≠ b = χ(y₁y₂) = χ(y₃y₄). -/
def AltPath (C : G.EdgeLabeling K) (y₀ y₁ y₂ y₃ y₄ : V) : Prop :=
  [y₀, y₁, y₂, y₃, y₄].Nodup ∧ ∃ a b : K, a ≠ b ∧ AdjOfColor C a y₀ y₁ ∧ AdjOfColor C b y₁ y₂ ∧
    AdjOfColor C a y₂ y₃ ∧ AdjOfColor C b y₃ y₄

theorem adj_of_adjOfColor {C : G.EdgeLabeling K} {c : K} {x y : V} (h : AdjOfColor C c x y) :
    G.Adj x y := by
  obtain ⟨h, -⟩ := h
  exact h

theorem adjOfColor_unique {C : G.EdgeLabeling K} {c c' : K} {x y : V} (h : AdjOfColor C c x y)
    (h' : AdjOfColor C c' x y) : c = c' := by
  obtain ⟨h1, rfl⟩ := h
  obtain ⟨h2, rfl⟩ := h'
  rfl

theorem adjOfColor_get {C : G.EdgeLabeling K} {x y : V} (h : G.Adj x y) :
    AdjOfColor C (C.get x y h) x y := ⟨h, rfl⟩

/-- In a proper colouring, two edges `pq`, `qr` with `p ≠ r` have different colours. -/
theorem colours_ne {C : G.EdgeLabeling K} (hp : ProperAtVertices C) {a b : K} {p q r : V}
    (h₁ : AdjOfColor C a p q) (h₂ : AdjOfColor C b q r) (hpr : p ≠ r) : a ≠ b := by
  obtain ⟨e₁, rfl⟩ := h₁
  obtain ⟨e₂, rfl⟩ := h₂
  exact hp e₁ e₂ hpr

theorem mate_spec {C : G.EdgeLabeling K} {c : K} {x : V} (h : ∃ y, AdjOfColor C c x y) :
    AdjOfColor C c x (mate C c x) := by
  unfold mate
  rw [dif_pos h]
  exact h.choose_spec

theorem mate_eq {C : G.EdgeLabeling K} (hp : ProperAtVertices C) {c : K} {x y : V}
    (h : AdjOfColor C c x y) : mate C c x = y :=
  hp.unique_color_neighbor (mate_spec ⟨y, h⟩) h

theorem mate_mate {C : G.EdgeLabeling K} (hp : ProperAtVertices C) {c : K} {x : V}
    (h : ∃ y, AdjOfColor C c x y) : mate C c (mate C c x) = x :=
  mate_eq hp (mate_spec h).symm

theorem mate_ne {C : G.EdgeLabeling K} {c : K} {x : V} (h : ∃ y, AdjOfColor C c x y) :
    mate C c x ≠ x := by
  intro e
  have h2 := mate_spec h
  rw [e] at h2
  exact (adj_of_adjOfColor h2).ne rfl

theorem meets_comm {C : G.EdgeLabeling K} {x w v : V} : Meets C x w v ↔ Meets C w x v :=
  ⟨fun ⟨c, h, hv⟩ ↦ ⟨c, h.symm, hv⟩, fun ⟨c, h, hv⟩ ↦ ⟨c, h.symm, hv⟩⟩

theorem meets_iff {C : G.EdgeLabeling K} {c : K} {x w v : V} (h : AdjOfColor C c x w) :
    Meets C x w v ↔ ∃ y, AdjOfColor C c v y := by
  constructor
  · rintro ⟨c', h', hv⟩
    rw [adjOfColor_unique h h']
    exact hv
  · intro hv
    exact ⟨c, h, hv⟩

theorem meets_self {C : G.EdgeLabeling K} {x v : V} (h : G.Adj x v) : Meets C x v v :=
  ⟨C.get x v h, adjOfColor_get h, x, (adjOfColor_get h).symm⟩

theorem nodup4 {α : Type*} {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : [a, b, c, d].Nodup := by
  simp [List.nodup_nil, hab, hac, had, hbc, hbd, hcd]

theorem nodup5 {α : Type*} {a b c d e : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hae : a ≠ e) (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e)
    (hde : d ≠ e) : [a, b, c, d, e].Nodup := by
  simp [List.nodup_nil, hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde]

/-- A 4-cycle `a b c d` (with `a ≠ c`, `b ≠ d`) whose opposite edges `ab`, `cd` have the same
colour is not rainbow. -/
theorem rainbow_two {C : G.EdgeLabeling K} (hr : C.IsRainbowFor (cycleGraph 4)) {k : K}
    {a b c d : V} (hab : AdjOfColor C k a b) (hcd : AdjOfColor C k c d) (hbc : G.Adj b c)
    (hda : G.Adj d a) (hac : a ≠ c) (hbd : b ≠ d) : False := by
  obtain ⟨hab', hk⟩ := hab
  obtain ⟨hcd', hk'⟩ := hcd
  have h := EdgeLabeling.isRainbowFor_cycleGraph_four_iff.mp hr a b c d hab' hbc hcd' hda hac hbd
  rw [hk, hk'] at h
  simp at h

variable [Fintype V]

/-- Vertices outside `S`. -/
def outside (S : Finset V) : Finset V := univ.filter fun x ↦ x ∉ S

@[simp] theorem mem_outside {S : Finset V} {x : V} : x ∈ outside S ↔ x ∉ S := by
  simp [outside]

theorem card_outside (S : Finset V) : (outside S).card + S.card = Fintype.card V := by
  have h : outside S = univ \ S := by
    ext x
    simp [outside]
  rw [h, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S), Finset.card_univ]

/-- All alternating 4-edge paths, as ordered 5-tuples `(y₀, y₁, y₂, y₃, y₄)`.
Each undirected path is listed twice (once per direction), see `card_altPaths_eq`. -/
def altPaths (C : G.EdgeLabeling K) : Finset (V × V × V × V × V) :=
  univ.filter fun p ↦ AltPath C p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2

@[simp] theorem mem_altPaths {C : G.EdgeLabeling K} {p : V × V × V × V × V} :
    p ∈ altPaths C ↔ AltPath C p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
  simp [altPaths]

/-- Ordered vertex triples `(x, v, w)` with `P x v w`. -/
def triples (P : V → V → V → Prop) : Finset (V × V × V) :=
  univ.filter fun p ↦ P p.1 p.2.1 p.2.2

@[simp] theorem mem_triples {P : V → V → V → Prop} {x v w : V} :
    (x, v, w) ∈ triples P ↔ P x v w := by
  simp [triples]

theorem card_triples (P : V → V → V → Prop) :
    (triples P).card = ∑ x, (univ.filter fun q : V × V ↦ P x q.1 q.2).card := by
  simp only [triples, Finset.card_filter, Fintype.sum_prod_type]

/-- Instance-free form of `card_triples`: the fibres may be given by any finset family. -/
theorem card_triples' (P : V → V → V → Prop) (A : V → Finset (V × V))
    (hA : ∀ x v w, (v, w) ∈ A x ↔ P x v w) : (triples P).card = ∑ x, (A x).card := by
  rw [card_triples]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  congr 1
  ext ⟨v, w⟩
  simp [Finset.mem_filter, hA]

variable [Fintype K]

/-- Triples `(c, x, v)` (colour, vertex, vertex) with `P c x v`. -/
def kvv (P : K → V → V → Prop) : Finset (K × V × V) :=
  univ.filter fun p ↦ P p.1 p.2.1 p.2.2

@[simp] theorem mem_kvv {P : K → V → V → Prop} {c : K} {x v : V} :
    (c, x, v) ∈ kvv P ↔ P c x v := by
  simp [kvv]

theorem card_kvv (P : K → V → V → Prop) :
    (kvv P).card = ∑ c, ∑ x, (univ.filter fun v : V ↦ P c x v).card := by
  simp only [kvv, Finset.card_filter, Fintype.sum_prod_type]

/-- Instance-free form of `card_kvv`. -/
theorem card_kvv' (P : K → V → V → Prop) (A : K → V → Finset V)
    (hA : ∀ c x v, v ∈ A c x ↔ P c x v) : (kvv P).card = ∑ c, ∑ x, (A c x).card := by
  rw [card_kvv]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  congr 1
  ext v
  simp [Finset.mem_filter, hA]

end

end Erdos810.F2
