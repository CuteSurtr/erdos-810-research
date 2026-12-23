import F2Defs

/-! # colour-class counts (Lemma 1.2 / §2–3 in ordered form)

Colour-indexed triples `(c, x, v)`:
* `QQ` : `x, v ∈ S_c`, `v ≠ x`, `v ≠ π_c x`  (so `|QQ| + 2Σ_c s_c = Σ_c s_c²`),
* `QG` : those of `QQ` with `x ~ v` and `v ≁ π_c x`  (`|QG| = |MN|`, and `4|QG| ≤ |QQ|`),
* `OC` : `x ∈ S_c`, `x ~ v`, `v ∉ S_c`  (`|OC| = |OO| = Σ_c |rectangle G S_c (V ∖ S_c)|`).
The rotation `ρ(c, x, v) = (c, π_c v, x)` permutes `QQ`; along each `ρ`-orbit at most one point
lies in `QG` (two would give a 4-cycle with two opposite `c`-edges).
-/

set_option autoImplicit false

open SimpleGraph Finset

namespace Erdos810.F2

noncomputable section
open Classical

variable {V K : Type*} [Fintype V] {G : SimpleGraph V}

/-- Ordered pairs `(a, b)` with `P a b`. -/
def pairs {α β : Type*} [Fintype α] [Fintype β] (P : α → β → Prop) : Finset (α × β) :=
  univ.filter fun p ↦ P p.1 p.2

@[simp] theorem mem_pairs {α β : Type*} [Fintype α] [Fintype β] {P : α → β → Prop} {a : α}
    {b : β} : (a, b) ∈ pairs P ↔ P a b := by
  simp [pairs]

theorem card_pairs' {α β : Type*} [Fintype α] [Fintype β] (P : α → β → Prop)
    (A : α → Finset β) (hA : ∀ a b, b ∈ A a ↔ P a b) : (pairs P).card = ∑ a, (A a).card := by
  have h : (pairs P).card = ∑ a, (univ.filter fun b ↦ P a b).card := by
    simp only [pairs, Finset.card_filter, Fintype.sum_prod_type]
  rw [h]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1
  ext b
  simp [Finset.mem_filter, hA]

/-- `Σ_x d_x = Σ_c s_c` for a proper colouring (each vertex meets `d_x` colours). -/
theorem sum_support_card (C : G.EdgeLabeling K) [Fintype K] (hp : ProperAtVertices C) :
    ∑ c, (colorSupport C c).card = ∑ x, G.degree x := by
  have h1 := card_pairs' (fun (c : K) (x : V) ↦ x ∈ colorSupport C c) (colorSupport C)
    (fun _ _ ↦ Iff.rfl)
  have h2 := card_pairs' (fun (x : V) (w : V) ↦ G.Adj x w) (fun x ↦ G.neighborFinset x)
    (fun _ _ ↦ by simp [mem_neighborFinset])
  simp only [G.card_neighborFinset_eq_degree] at h2
  rw [← h1, ← h2]
  refine Finset.card_bij (fun p _ ↦ (p.2, mate C p.1 p.2)) ?_ ?_ ?_
  · rintro ⟨c, x⟩ h
    simp only [mem_pairs] at h ⊢
    exact adj_of_adjOfColor (mate_spec (mem_colorSupport.1 h))
  · rintro ⟨c, x⟩ h ⟨c', x'⟩ h' e
    simp only [mem_pairs, Prod.mk.injEq] at h h' e
    obtain ⟨rfl, e⟩ := e
    have a1 := mate_spec (mem_colorSupport.1 h)
    have a2 := mate_spec (mem_colorSupport.1 h')
    rw [e] at a1
    rw [adjOfColor_unique a1 a2]
  · rintro ⟨x, w⟩ h
    simp only [mem_pairs] at h
    refine ⟨(C.get x w h, x), ?_, ?_⟩
    · simp only [mem_pairs]
      exact mem_colorSupport.2 ⟨w, adjOfColor_get h⟩
    · show (x, mate C (C.get x w h) x) = (x, w)
      rw [mate_eq hp (adjOfColor_get h)]

/-- Cauchy–Schwarz for colour classes: `(Σ_c s_c)² ≤ |K| · Σ_c s_c²`. -/
theorem cs_colors (C : G.EdgeLabeling K) [Fintype K] :
    (∑ c, (colorSupport C c).card) ^ 2 ≤ Fintype.card K * ∑ c, (colorSupport C c).card ^ 2 := by
  have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset K))
    (f := fun c ↦ (colorSupport C c).card)
  simpa only [Finset.card_univ, Nat.cast_id] using h

variable [Fintype K]

/-- `(c, x, v)` with `x, v ∈ S_c`, `v ≠ x`, `v ≠ π_c x`. -/
def QQ (C : G.EdgeLabeling K) : Finset (K × V × V) :=
  kvv fun c x v ↦ x ∈ colorSupport C c ∧ v ∈ colorSupport C c ∧ v ≠ x ∧ v ≠ mate C c x

/-- The "good" condition: `x ~ v` and `v ≁ π_c x`. -/
def Good (C : G.EdgeLabeling K) (p : K × V × V) : Prop :=
  G.Adj p.2.1 p.2.2 ∧ ¬ G.Adj p.2.2 (mate C p.1 p.2.1)

/-- The points of `QQ` that are good. -/
def QG (C : G.EdgeLabeling K) : Finset (K × V × V) := (QQ C).filter (Good C)

/-- `(c, x, v)` with `x ∈ S_c`, `x ~ v`, `v ∉ S_c` (cut edges, by colour). -/
def OC (C : G.EdgeLabeling K) : Finset (K × V × V) :=
  kvv fun c x v ↦ x ∈ colorSupport C c ∧ G.Adj x v ∧ v ∉ colorSupport C c

/-- The rotation `ρ(c, x, v) = (c, π_c v, x)`. -/
def rho (C : G.EdgeLabeling K) (p : K × V × V) : K × V × V := (p.1, mate C p.1 p.2.2, p.2.1)

/-- Its inverse `(c, y, z) ↦ (c, z, π_c y)`. -/
def rhoInv (C : G.EdgeLabeling K) (p : K × V × V) : K × V × V := (p.1, p.2.2, mate C p.1 p.2.1)

theorem mem_QQ {C : G.EdgeLabeling K} {c : K} {x v : V} :
    (c, x, v) ∈ QQ C ↔
      x ∈ colorSupport C c ∧ v ∈ colorSupport C c ∧ v ≠ x ∧ v ≠ mate C c x := by
  simp only [QQ, mem_kvv]

theorem mate_mem {C : G.EdgeLabeling K} {c : K} {x : V} (hx : x ∈ colorSupport C c) :
    mate C c x ∈ colorSupport C c :=
  mem_colorSupport.2 ⟨x, (mate_spec (mem_colorSupport.1 hx)).symm⟩

theorem rho_mem {C : G.EdgeLabeling K} (hp : ProperAtVertices C) {p : K × V × V}
    (h : p ∈ QQ C) : rho C p ∈ QQ C := by
  obtain ⟨c, x, v⟩ := p
  rw [mem_QQ] at h
  obtain ⟨hx, hv, hvx, hvx'⟩ := h
  show (c, mate C c v, x) ∈ QQ C
  rw [mem_QQ, mate_mate hp (mem_colorSupport.1 hv)]
  refine ⟨mate_mem hv, hx, ?_, fun e ↦ hvx e.symm⟩
  intro e
  -- `x = π_c v` gives `v = π_c x`
  apply hvx'
  rw [e, mate_mate hp (mem_colorSupport.1 hv)]

theorem rhoInv_mem {C : G.EdgeLabeling K} (hp : ProperAtVertices C) {p : K × V × V}
    (h : p ∈ QQ C) : rhoInv C p ∈ QQ C := by
  obtain ⟨c, y, z⟩ := p
  rw [mem_QQ] at h
  obtain ⟨hy, hz, hzy, hzy'⟩ := h
  show (c, z, mate C c y) ∈ QQ C
  rw [mem_QQ]
  refine ⟨hz, mate_mem hy, fun e ↦ hzy' e.symm, ?_⟩
  intro e
  -- `π_c y = π_c z` gives `y = z`
  apply hzy
  have := congrArg (mate C c) e
  rw [mate_mate hp (mem_colorSupport.1 hy), mate_mate hp (mem_colorSupport.1 hz)] at this
  exact this.symm

theorem rhoInv_rho {C : G.EdgeLabeling K} (hp : ProperAtVertices C) {p : K × V × V}
    (h : p ∈ QQ C) : rhoInv C (rho C p) = p := by
  obtain ⟨c, x, v⟩ := p
  rw [mem_QQ] at h
  show (c, x, mate C c (mate C c v)) = (c, x, v)
  rw [mate_mate hp (mem_colorSupport.1 h.2.1)]

theorem rho_rhoInv {C : G.EdgeLabeling K} (hp : ProperAtVertices C) {p : K × V × V}
    (h : p ∈ QQ C) : rho C (rhoInv C p) = p := by
  obtain ⟨c, y, z⟩ := p
  rw [mem_QQ] at h
  show (c, mate C c (mate C c y), z) = (c, y, z)
  rw [mate_mate hp (mem_colorSupport.1 h.1)]

/-- `ρ` permutes `QQ`. -/
theorem sum_rho {C : G.EdgeLabeling K} (hp : ProperAtVertices C) (g : K × V × V → ℕ) :
    ∑ p ∈ QQ C, g (rho C p) = ∑ p ∈ QQ C, g p :=
  Finset.sum_nbij' (rho C) (rhoInv C) (fun _ h ↦ rho_mem hp h) (fun _ h ↦ rhoInv_mem hp h)
    (fun _ h ↦ rhoInv_rho hp h) (fun _ h ↦ rho_rhoInv hp h) (fun _ _ ↦ rfl)

/-- Indicator of `Good`. -/
def ind (C : G.EdgeLabeling K) (p : K × V × V) : ℕ := if Good C p then 1 else 0

theorem ind_of_good {C : G.EdgeLabeling K} {p : K × V × V} (h : Good C p) : ind C p = 1 :=
  if_pos h

theorem ind_of_not {C : G.EdgeLabeling K} {p : K × V × V} (h : ¬ Good C p) : ind C p = 0 :=
  if_neg h

/-- Two points that are not both good contribute at most one. -/
theorem ind_add_le {C : G.EdgeLabeling K} {p p' : K × V × V} (h : ¬ (Good C p ∧ Good C p')) :
    ind C p + ind C p' ≤ 1 := by
  by_cases h1 : Good C p
  · have h2 : ¬ Good C p' := fun h2 ↦ h ⟨h1, h2⟩
    rw [ind_of_good h1, ind_of_not h2] <;> omega
  · by_cases h2 : Good C p'
    · rw [ind_of_not h1, ind_of_good h2] <;> omega
    · rw [ind_of_not h1, ind_of_not h2] <;> omega

/-- Along a `ρ`-orbit of `QQ` at most one point is good (proper + rainbow). -/
theorem orbit_le {C : G.EdgeLabeling K} (hp : ProperAtVertices C)
    (hr : C.IsRainbowFor (cycleGraph 4)) {p : K × V × V} (h : p ∈ QQ C) :
    ind C p + ind C (rho C p) + ind C (rho C (rho C p)) + ind C (rho C (rho C (rho C p))) ≤ 1 := by
  obtain ⟨c, x, v⟩ := p
  rw [mem_QQ] at h
  obtain ⟨hx, hv, hvx, hvx'⟩ := h
  have hxx' := mate_spec (mem_colorSupport.1 hx)
  have hvv' := mate_spec (mem_colorSupport.1 hv)
  have hmx := mate_mate hp (mem_colorSupport.1 hx)
  have hmv := mate_mate hp (mem_colorSupport.1 hv)
  -- `x ≠ π_c v` and `π_c x ≠ π_c v`
  have hxv' : x ≠ mate C c v := by
    intro e
    apply hvx'
    rw [e, hmv]
  have hx'v' : mate C c x ≠ mate C c v := by
    intro e
    apply hvx
    have := congrArg (mate C c) e
    rw [hmx, hmv] at this
    exact this.symm
  -- the two forbidden configurations
  have B1 : ¬ (G.Adj x v ∧ G.Adj (mate C c x) (mate C c v)) := by
    rintro ⟨h1, h2⟩
    exact rainbow_two hr hxx' hvv'.symm h2 h1.symm hxv' (Ne.symm hvx')
  have B2 : ¬ (G.Adj x (mate C c v) ∧ G.Adj (mate C c x) v) := by
    rintro ⟨h1, h2⟩
    exact rainbow_two hr hxx' hvv' h2 h1.symm (Ne.symm hvx) hx'v'
  have e1 : rho C (c, x, v) = (c, mate C c v, x) := rfl
  have e2 : rho C (c, mate C c v, x) = (c, mate C c x, mate C c v) := rfl
  have e3 : rho C (c, mate C c x, mate C c v) = (c, v, mate C c x) := by
    show (c, mate C c (mate C c v), mate C c x) = (c, v, mate C c x)
    rw [hmv]
  rw [e1, e2, e3]
  have g0 : Good C (c, x, v) ↔ G.Adj x v ∧ ¬ G.Adj (mate C c x) v := by
    show G.Adj x v ∧ ¬ G.Adj v (mate C c x) ↔ _
    rw [G.adj_comm v (mate C c x)]
  have g1 : Good C (c, mate C c v, x) ↔ G.Adj x (mate C c v) ∧ ¬ G.Adj x v := by
    show G.Adj (mate C c v) x ∧ ¬ G.Adj x (mate C c (mate C c v)) ↔ _
    rw [hmv, G.adj_comm (mate C c v) x]
  have g2 : Good C (c, mate C c x, mate C c v) ↔
      G.Adj (mate C c x) (mate C c v) ∧ ¬ G.Adj x (mate C c v) := by
    show G.Adj (mate C c x) (mate C c v) ∧ ¬ G.Adj (mate C c v) (mate C c (mate C c x)) ↔ _
    rw [hmx, G.adj_comm (mate C c v) x]
  have g3 : Good C (c, v, mate C c x) ↔
      G.Adj (mate C c x) v ∧ ¬ G.Adj (mate C c x) (mate C c v) := by
    show G.Adj v (mate C c x) ∧ ¬ G.Adj (mate C c x) (mate C c v) ↔ _
    rw [G.adj_comm v (mate C c x)]
  have q01 := ind_add_le (C := C) (p := (c, x, v)) (p' := (c, mate C c v, x))
    fun ⟨a, b⟩ ↦ (g1.1 b).2 (g0.1 a).1
  have q02 := ind_add_le (C := C) (p := (c, x, v)) (p' := (c, mate C c x, mate C c v))
    fun ⟨a, b⟩ ↦ B1 ⟨(g0.1 a).1, (g2.1 b).1⟩
  have q03 := ind_add_le (C := C) (p := (c, x, v)) (p' := (c, v, mate C c x))
    fun ⟨a, b⟩ ↦ (g0.1 a).2 (g3.1 b).1
  have q12 := ind_add_le (C := C) (p := (c, mate C c v, x)) (p' := (c, mate C c x, mate C c v))
    fun ⟨a, b⟩ ↦ (g2.1 b).2 (g1.1 a).1
  have q13 := ind_add_le (C := C) (p := (c, mate C c v, x)) (p' := (c, v, mate C c x))
    fun ⟨a, b⟩ ↦ B2 ⟨(g1.1 a).1, (g3.1 b).1⟩
  have q23 := ind_add_le (C := C) (p := (c, mate C c x, mate C c v)) (p' := (c, v, mate C c x))
    fun ⟨a, b⟩ ↦ (g3.1 b).2 (g2.1 a).1
  omega

theorem card_QG_eq_sum (C : G.EdgeLabeling K) : (QG C).card = ∑ p ∈ QQ C, ind C p := by
  show ((QQ C).filter (Good C)).card = ∑ p ∈ QQ C, (if Good C p then 1 else 0)
  exact Finset.card_filter (Good C) (QQ C)

/-- `4|QG| ≤ |QQ|` (proper + rainbow). -/
theorem four_QG_le {C : G.EdgeLabeling K} (hp : ProperAtVertices C)
    (hr : C.IsRainbowFor (cycleGraph 4)) : 4 * (QG C).card ≤ (QQ C).card := by
  have e0 := card_QG_eq_sum C
  have e1 : ∑ p ∈ QQ C, ind C (rho C p) = (QG C).card := (sum_rho hp (ind C)).trans e0.symm
  have e2 : ∑ p ∈ QQ C, ind C (rho C (rho C p)) = (QG C).card :=
    ((sum_rho hp (fun p ↦ ind C (rho C p))).trans e1)
  have e3 : ∑ p ∈ QQ C, ind C (rho C (rho C (rho C p))) = (QG C).card :=
    ((sum_rho hp (fun p ↦ ind C (rho C (rho C p)))).trans e2)
  have hle : ∑ p ∈ QQ C, (ind C p + ind C (rho C p) + ind C (rho C (rho C p)) +
      ind C (rho C (rho C (rho C p)))) ≤ ∑ _p ∈ QQ C, 1 :=
    Finset.sum_le_sum fun p hp' ↦ orbit_le hp hr hp'
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, e1, e2, e3,
    ← e0, ← Finset.card_eq_sum_ones] at hle
  omega

/-- Fibre of `QQ` over `(c, x)`. -/
def qFib (C : G.EdgeLabeling K) (c : K) (x : V) : Finset V :=
  if x ∈ colorSupport C c then ((colorSupport C c).erase x).erase (mate C c x) else ∅

/-- Fibre of `OC` over `(c, x)`. -/
def oFib (C : G.EdgeLabeling K) (c : K) (x : V) : Finset V :=
  if x ∈ colorSupport C c then (outside (colorSupport C c)).filter (G.Adj x) else ∅

/-- `|QQ| + 2 Σ_c s_c = Σ_c s_c²` (proper). -/
theorem card_QQ {C : G.EdgeLabeling K} (hp : ProperAtVertices C) :
    (QQ C).card + 2 * ∑ c, (colorSupport C c).card = ∑ c, (colorSupport C c).card ^ 2 := by
  have hA : ∀ c x v, v ∈ qFib C c x ↔
      x ∈ colorSupport C c ∧ v ∈ colorSupport C c ∧ v ≠ x ∧ v ≠ mate C c x := by
    intro c x v
    unfold qFib
    by_cases hx : x ∈ colorSupport C c
    · rw [if_pos hx, Finset.mem_erase, Finset.mem_erase]
      tauto
    · rw [if_neg hx]
      simp [hx]
  rw [QQ, card_kvv' _ _ hA, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hsub : ∑ x ∈ colorSupport C c, (qFib C c x).card = ∑ x, (qFib C c x).card :=
    Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ by
      unfold qFib
      rw [if_neg hx, Finset.card_empty]
  have hpt : ∀ x ∈ colorSupport C c, (qFib C c x).card + 2 = (colorSupport C c).card := by
    intro x hx
    unfold qFib
    rw [if_pos hx]
    have hm : mate C c x ∈ (colorSupport C c).erase x :=
      Finset.mem_erase.2 ⟨mate_ne (mem_colorSupport.1 hx), mate_mem hx⟩
    have a1 := Finset.card_erase_add_one hm
    have a2 := Finset.card_erase_add_one hx
    omega
  rw [← hsub]
  calc ∑ x ∈ colorSupport C c, (qFib C c x).card + 2 * (colorSupport C c).card
      = ∑ x ∈ colorSupport C c, ((qFib C c x).card + 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
        ring
    _ = ∑ _x ∈ colorSupport C c, (colorSupport C c).card := Finset.sum_congr rfl hpt
    _ = (colorSupport C c).card ^ 2 := by rw [Finset.sum_const, smul_eq_mul, sq]

/-- `|OC| = Σ_c |rectangle G S_c (V ∖ S_c)|`. -/
theorem card_OC (C : G.EdgeLabeling K) :
    (OC C).card = ∑ c, (rectangle G (colorSupport C c) (outside (colorSupport C c))).card := by
  have hA : ∀ c x v, v ∈ oFib C c x ↔
      x ∈ colorSupport C c ∧ G.Adj x v ∧ v ∉ colorSupport C c := by
    intro c x v
    unfold oFib
    by_cases hx : x ∈ colorSupport C c
    · rw [if_pos hx, Finset.mem_filter, mem_outside]
      tauto
    · rw [if_neg hx]
      simp [hx]
  rw [OC, card_kvv' _ _ hA]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hsub : ∑ x ∈ colorSupport C c, (oFib C c x).card = ∑ x, (oFib C c x).card :=
    Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ by
      unfold oFib
      rw [if_neg hx, Finset.card_empty]
  rw [← hsub, ← sum_rectangle_rows]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  unfold oFib
  rw [if_pos hx]

end

end Erdos810.F2
