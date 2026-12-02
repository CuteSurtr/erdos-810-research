import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Fintype.Units
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import CycEnc.Text
import CycEnc.Walks

/-!
# Cyclic rainbow colourings and the formula

A *cyclic rainbow colouring* is a graph on `ZMod n` that is invariant under the rotation `v ↦ v + 1`, with an edge
colouring by `ZMod n` that satisfies `c (e + 1) = c e + 1`, in which the four edges of every four-cycle have four different
colours.

This file turns such a colouring with at least `k n` edges into a `Model n k sym`, that is, into a normalised colouring in
orbit form, for every `n` and `k`.  Both normalisations come from explicit automorphisms:
* `IsCyclicRainbow.mul`: the vertex map `x ↦ m x` and the colour map `x ↦ m x` for a unit `m`,
* `IsCyclicRainbow.translate`: the colour map `x ↦ x + t`.
-/

set_option autoImplicit false

namespace CycEnc

/-- A rotation invariant graph on `ZMod n` with a rotation equivariant edge colouring in which no four-cycle repeats a
colour.  (The vertices `w, x, y, z` of a closed walk with `w ≠ y`, `x ≠ z` are pairwise different, because adjacent
vertices are different.) -/
structure IsCyclicRainbow {n : ℕ} (G : SimpleGraph (ZMod n)) (c : Sym2 (ZMod n) → ZMod n) : Prop where
  rot : ∀ u v, G.Adj u v → G.Adj (u + 1) (v + 1)
  col : ∀ u v, G.Adj u v → c s(u + 1, v + 1) = c s(u, v) + 1
  rainbow : ∀ w x y z, G.Adj w x → G.Adj x y → G.Adj y z → G.Adj z w → w ≠ y → x ≠ z →
    [c s(w, x), c s(x, y), c s(y, z), c s(z, w)].Nodup

variable {n : ℕ} [NeZero n] {G : SimpleGraph (ZMod n)} {c : Sym2 (ZMod n) → ZMod n}

/-! ## Rotations -/

omit [NeZero n] in
theorem IsCyclicRainbow.rot_nat (h : IsCyclicRainbow G c) (j : ℕ) {u v : ZMod n} (huv : G.Adj u v) :
    G.Adj (u + j) (v + j) ∧ c s(u + j, v + j) = c s(u, v) + j := by
  induction j with
  | zero => simpa using huv
  | succ j ih =>
    have h1 := h.rot _ _ ih.1
    have h2 := h.col _ _ ih.1
    rw [Nat.cast_succ, ← add_assoc, ← add_assoc, ← add_assoc]
    exact ⟨h1, by rw [h2, ih.2]⟩

theorem IsCyclicRainbow.rot_add (h : IsCyclicRainbow G c) (t : ZMod n) {u v : ZMod n} (huv : G.Adj u v) :
    G.Adj (u + t) (v + t) ∧ c s(u + t, v + t) = c s(u, v) + t := by
  have := h.rot_nat t.val huv
  rwa [ZMod.natCast_zmod_val] at this

theorem IsCyclicRainbow.adj_neg (h : IsCyclicRainbow G c) {x : ZMod n} (hx : G.Adj 0 x) : G.Adj 0 (-x) := by
  have := (h.rot_add (-x) hx).1
  rw [zero_add, add_neg_cancel] at this
  exact this.symm

/-- There are no diameters: the rotation by `x = n / 2` would fix the edge `0, x` and change its colour. -/
theorem IsCyclicRainbow.no_diam (h : IsCyclicRainbow G c) {x : ZMod n} (hx : G.Adj 0 x) : x + x ≠ 0 := by
  intro e
  have hc := (h.rot_add x hx).2
  rw [e, zero_add, Sym2.eq_swap (a := x) (b := 0)] at hc
  have hx0 : x = 0 := by
    have := hc.symm
    rwa [add_eq_left] at this
  rw [hx0] at hx
  exact G.irrefl hx

/-! ## The two automorphisms -/

/-- The graph seen through the multiplier `m`. -/
def mulGraph (m : (ZMod n)ˣ) (G : SimpleGraph (ZMod n)) : SimpleGraph (ZMod n) := G.comap fun x => (m : ZMod n) * x

/-- The colouring seen through the multiplier `m`. -/
def mulColour (m : (ZMod n)ˣ) (c : Sym2 (ZMod n) → ZMod n) (e : Sym2 (ZMod n)) : ZMod n :=
  (↑m⁻¹ : ZMod n) * c (e.map fun x => (m : ZMod n) * x)

omit [NeZero n] in
theorem mulGraph_adj {m : (ZMod n)ˣ} {u v : ZMod n} :
    (mulGraph m G).Adj u v ↔ G.Adj ((m : ZMod n) * u) ((m : ZMod n) * v) := Iff.rfl

omit [NeZero n] in
theorem mulColour_mk {m : (ZMod n)ˣ} {u v : ZMod n} :
    mulColour m c s(u, v) = (↑m⁻¹ : ZMod n) * c s((m : ZMod n) * u, (m : ZMod n) * v) := rfl

/-- **Multipliers.**  The vertex map `x ↦ m x` together with the colour map `x ↦ m x` is an automorphism of the family. -/
theorem IsCyclicRainbow.mul (h : IsCyclicRainbow G c) (m : (ZMod n)ˣ) :
    IsCyclicRainbow (mulGraph m G) (mulColour m c) where
  rot u v huv := by
    rw [mulGraph_adj] at huv ⊢
    rw [mul_add_one, mul_add_one]
    exact (h.rot_add (m : ZMod n) huv).1
  col u v huv := by
    rw [mulGraph_adj] at huv
    rw [mulColour_mk, mulColour_mk, mul_add_one, mul_add_one, (h.rot_add (m : ZMod n) huv).2, mul_add, Units.inv_mul]
  rainbow w x y z hwx hxy hyz hzw hwy hxz := by
    rw [mulGraph_adj] at hwx hxy hyz hzw
    have hinj : ∀ a b : ZMod n, a ≠ b → (m : ZMod n) * a ≠ (m : ZMod n) * b := fun a b hab e => hab (m.mul_right_inj.mp e)
    have hr := h.rainbow _ _ _ _ hwx hxy hyz hzw (hinj _ _ hwy) (hinj _ _ hxz)
    have hinj' : Function.Injective fun x : ZMod n => (↑m⁻¹ : ZMod n) * x := fun a b e => (m⁻¹).mul_right_inj.mp e
    exact hr.map hinj'

omit [NeZero n] in
/-- **Translation of the colours.** -/
theorem IsCyclicRainbow.translate (h : IsCyclicRainbow G c) (t : ZMod n) : IsCyclicRainbow G fun e => c e + t where
  rot := h.rot
  col u v huv := by
    show c s(u + 1, v + 1) + t = c s(u, v) + t + 1
    rw [h.col u v huv, add_right_comm]
  rainbow w x y z hwx hxy hyz hzw hwy hxz := (h.rainbow w x y z hwx hxy hyz hzw hwy hxz).map (add_left_injective t)

/-! ## Orbit form -/

open Classical in
/-- The orbit of the difference `d` is present. -/
noncomputable def pres (G : SimpleGraph (ZMod n)) (d : ℕ) : Bool := decide (G.Adj 0 (d : ZMod n))

/-- The offset of the orbit `d`: the colour of the edge `0, d`. -/
def offs (c : Sym2 (ZMod n) → ZMod n) (d : ℕ) : ℕ := (c s(0, (d : ZMod n))).val

omit [NeZero n] in
theorem pres_true {d : ℕ} : pres G d = true ↔ G.Adj 0 (d : ZMod n) := by simp [pres]

omit [NeZero n] in
theorem pres_false {d : ℕ} : pres G d = false ↔ ¬ G.Adj 0 (d : ZMod n) := by simp [pres]

/-- Edges and colours in orbit form. -/
theorem IsCyclicRainbow.edge (h : IsCyclicRainbow G c) {v w : ℕ} (hv : v < n) {s : ℕ × ℕ}
    (hs : step n v w = some s) (hp : pres G s.1 = true) :
    G.Adj (v : ZMod n) (w : ZMod n) ∧ c s((v : ZMod n), (w : ZMod n)) = c s(0, (s.1 : ZMod n)) + (s.2 : ZMod n) := by
  have ht : (((w + n - v) % n : ℕ) : ZMod n) = (w : ZMod n) - v := by
    rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero]
  obtain ⟨d, b⟩ := s
  rw [pres_true] at hp
  simp only [step] at hs
  split at hs
  · simp only [Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    have h2 := h.rot_add (v : ZMod n) hp
    simp only [ht, zero_add, sub_add_cancel] at h2 ⊢
    exact h2
  · split at hs
    · simp only [Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      have hd : ((n - (w + n - v) % n : ℕ) : ZMod n) = (v : ZMod n) - w := by
        rw [Nat.cast_sub (Nat.mod_lt _ (NeZero.pos n)).le, ht, ZMod.natCast_self]
        ring
      have h2 := h.rot_add (w : ZMod n) hp
      simp only [hd, zero_add, sub_add_cancel] at h2 ⊢
      rw [Sym2.eq_swap (a := (v : ZMod n)) (b := (w : ZMod n))]
      exact ⟨h2.1.symm, h2.2⟩
    · exact absurd hs (by simp)

/-- Two different colours of edges, in terms of offsets. -/
theorem diff_ne {a b : ZMod n} {i j : ℕ} (hi : i < n) (h : a + (i : ZMod n) ≠ b + (j : ZMod n)) :
    a.val ≠ (b.val + (j + n - i) % n) % n := by
  intro e
  apply h
  have := congrArg (Nat.cast : ℕ → ZMod n) e
  rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self,
    ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_zero] at this
  rw [this]
  ring

/-- A pair of edges of a four-cycle whose four orbits are present cannot give a forbidden difference. -/
theorem pair_ok {p : ℕ → Bool} {C : ℕ → ZMod n} {s t : ℕ × ℕ} {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hs : s.2 < n)
    (ht : t.2 < n) {q : Key} (hq : q ∈ pairKey n s t x y)
    (main : p s.1 = true → p t.1 = true → p x = true → p y = true → C s.1 + (s.2 : ZMod n) ≠ C t.1 + (t.2 : ZMod n))
    (ha : p q.da = true) (hb : p q.db = true) (h1 : q.o1 ≠ 0 → p q.o1 = true) (h2 : q.o2 ≠ 0 → p q.o2 = true) :
    (C q.da).val ≠ ((C q.db).val + q.dl) % n := by
  rcases pairKey_spec hq with rfl | rfl
  · obtain ⟨p1, p2, p3, p4⟩ := mkKey_present hx hy ha hb h1 h2
    exact diff_ne hs (main p1 p2 p3 p4)
  · obtain ⟨p1, p2, p3, p4⟩ := mkKey_present hx hy ha hb h1 h2
    exact diff_ne ht (main p2 p1 p3 p4).symm

omit [NeZero n] in
theorem cast_ne {a b : ℕ} (ha : a < n) (hb : b < n) (hab : a ≠ b) : (a : ZMod n) ≠ (b : ZMod n) := by
  intro h
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h
  exact hab h

/-- **No forbidden difference occurs.** -/
theorem IsCyclicRainbow.no_key (h : IsCyclicRainbow G c) {q : Key} (hq : q ∈ rawKeys n) (ha : pres G q.da = true)
    (hb : pres G q.db = true) (h1 : q.o1 ≠ 0 → pres G q.o1 = true) (h2 : q.o2 ≠ 0 → pres G q.o2 = true) :
    offs c q.da ≠ (offs c q.db + q.dl) % n := by
  obtain ⟨v1, v2, v3, s0, s1, s2, s3, l1, l2, l3, z1, z2, z3, n21, n31, n32, e0, e1, e2, e3, hk⟩ := mem_rawKeys hq
  have hn : 0 < n := NeZero.pos n
  obtain ⟨a0, b0, d0⟩ := step_range hn l1 e0
  obtain ⟨a1, b1, d1⟩ := step_range l1 l2 e1
  obtain ⟨a2, b2, d2⟩ := step_range l2 l3 e2
  obtain ⟨a3, b3, d3⟩ := step_range l3 hn e3
  let C : ℕ → ZMod n := fun d => c s(0, (d : ZMod n))
  -- the four colours are different if the four orbits are present
  have rain : pres G s0.1 = true → pres G s1.1 = true → pres G s2.1 = true → pres G s3.1 = true →
      [C s0.1 + (s0.2 : ZMod n), C s1.1 + (s1.2 : ZMod n), C s2.1 + (s2.2 : ZMod n), C s3.1 + (s3.2 : ZMod n)].Nodup := by
    intro p0 p1 p2 p3
    obtain ⟨adj0, c0⟩ := h.edge hn e0 p0
    obtain ⟨adj1, c1⟩ := h.edge l1 e1 p1
    obtain ⟨adj2, c2⟩ := h.edge l2 e2 p2
    obtain ⟨adj3, c3⟩ := h.edge l3 e3 p3
    have hr := h.rainbow _ _ _ _ adj0 adj1 adj2 adj3 (cast_ne hn l2 (Ne.symm z2)) (cast_ne l1 l3 (Ne.symm n31))
    rwa [c0, c1, c2, c3] at hr
  have rain' : pres G s0.1 = true → pres G s1.1 = true → pres G s2.1 = true → pres G s3.1 = true →
      (C s0.1 + (s0.2 : ZMod n) ≠ C s1.1 + (s1.2 : ZMod n) ∧ C s0.1 + (s0.2 : ZMod n) ≠ C s2.1 + (s2.2 : ZMod n) ∧
        C s0.1 + (s0.2 : ZMod n) ≠ C s3.1 + (s3.2 : ZMod n)) ∧
      (C s1.1 + (s1.2 : ZMod n) ≠ C s2.1 + (s2.2 : ZMod n) ∧ C s1.1 + (s1.2 : ZMod n) ≠ C s3.1 + (s3.2 : ZMod n)) ∧
      C s2.1 + (s2.2 : ZMod n) ≠ C s3.1 + (s3.2 : ZMod n) := by
    intro p0 p1 p2 p3
    have hr := rain p0 p1 p2 p3
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
      not_false_eq_true] at hr
    exact hr
  simp only [walkKeys, List.mem_append] at hk
  rcases hk with hk | hk | hk | hk | hk | hk
  · exact pair_ok (C := C) a2 a3 d0 d1 hk (fun p0 p1 p2 p3 => (rain' p0 p1 p2 p3).1.1) ha hb h1 h2
  · exact pair_ok (C := C) a1 a3 d0 d2 hk (fun p0 p2 p1 p3 => (rain' p0 p1 p2 p3).1.2.1) ha hb h1 h2
  · exact pair_ok (C := C) a1 a2 d0 d3 hk (fun p0 p3 p1 p2 => (rain' p0 p1 p2 p3).1.2.2) ha hb h1 h2
  · exact pair_ok (C := C) a0 a3 d1 d2 hk (fun p1 p2 p0 p3 => (rain' p0 p1 p2 p3).2.1.1) ha hb h1 h2
  · exact pair_ok (C := C) a0 a2 d1 d3 hk (fun p1 p3 p0 p2 => (rain' p0 p1 p2 p3).2.1.2) ha hb h1 h2
  · exact pair_ok (C := C) a0 a1 d2 d3 hk (fun p2 p3 p0 p1 => (rain' p0 p1 p2 p3).2.2) ha hb h1 h2

/-! ## Counting -/

theorem absent_add (p : ℕ → Bool) (i : ℕ) :
    absent p i + ((Finset.range i).filter fun d => p (d + 1) = true).card = i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [absent_succ, Finset.range_add_one, Finset.filter_insert]
    by_cases hp : p (i + 1) = true
    · rw [if_pos hp, if_pos hp, Finset.card_insert_of_notMem (by simp)]
      omega
    · rw [if_neg hp, if_neg hp]
      omega

/-- The number of edges is `n` times the number of present orbits. -/
theorem IsCyclicRainbow.edges (h : IsCyclicRainbow G c) :
    G.edgeSet.ncard = ((Finset.range (orbs n)).filter fun d => pres G (d + 1) = true).card * n := by
  classical
  have hn : 0 < n := NeZero.pos n
  have h2n := two_orbs_lt hn
  set D := (Finset.range (orbs n)).filter fun d => pres G (d + 1) = true with hD
  have hmem : ∀ d, d ∈ D ↔ d < orbs n ∧ G.Adj 0 ((d + 1 : ℕ) : ZMod n) := fun d => by
    rw [hD, Finset.mem_filter, Finset.mem_range, pres_true]
  let f : ℕ × ZMod n → Sym2 (ZMod n) := fun q => s(q.2, ((q.1 + 1 : ℕ) : ZMod n) + q.2)
  have himg : G.edgeSet = f '' ((D ×ˢ (Finset.univ : Finset (ZMod n)) : Finset (ℕ × ZMod n)) : Set (ℕ × ZMod n)) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet]
      constructor
      · intro huv
        have h0 : G.Adj 0 (v - u) := by
          have := (h.rot_add (-u) huv).1
          rwa [add_neg_cancel, ← sub_eq_add_neg] at this
        have hne : (v - u).val ≠ 0 := fun e => by
          rw [ZMod.val_eq_zero] at e
          rw [e] at h0
          exact G.irrefl h0
        have hlt : (v - u).val < n := ZMod.val_lt _
        have hdi : 2 * (v - u).val ≠ n := fun e => by
          apply h.no_diam h0
          have e2 : ((2 * (v - u).val : ℕ) : ZMod n) = 0 := by rw [e, ZMod.natCast_self]
          rw [two_mul, Nat.cast_add, ZMod.natCast_zmod_val] at e2
          exact e2
        by_cases hle : (v - u).val ≤ orbs n
        · have e1 : (v - u).val - 1 + 1 = (v - u).val := by omega
          refine ⟨((v - u).val - 1, u), ?_, ?_⟩
          · rw [Finset.mem_coe, Finset.mem_product, hmem]
            refine ⟨⟨by show (v - u).val - 1 < orbs n; omega, ?_⟩, Finset.mem_univ _⟩
            show G.Adj 0 (((v - u).val - 1 + 1 : ℕ) : ZMod n)
            rw [e1, ZMod.natCast_zmod_val]
            exact h0
          · show s(u, (((v - u).val - 1 + 1 : ℕ) : ZMod n) + u) = s(u, v)
            rw [e1, ZMod.natCast_zmod_val, sub_add_cancel]
        · have e1 : n - (v - u).val - 1 + 1 = n - (v - u).val := by omega
          have e3 : ((n - (v - u).val : ℕ) : ZMod n) = -(v - u) := by
            rw [Nat.cast_sub hlt.le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]
          refine ⟨(n - (v - u).val - 1, v), ?_, ?_⟩
          · rw [Finset.mem_coe, Finset.mem_product, hmem]
            refine ⟨⟨?_, ?_⟩, Finset.mem_univ _⟩
            · show n - (v - u).val - 1 < orbs n
              unfold orbs at hle ⊢
              omega
            · show G.Adj 0 ((n - (v - u).val - 1 + 1 : ℕ) : ZMod n)
              rw [e1, e3]
              exact h.adj_neg h0
          · show s(v, ((n - (v - u).val - 1 + 1 : ℕ) : ZMod n) + v) = s(u, v)
            rw [e1, e3, neg_sub, sub_add_cancel, Sym2.eq_swap]
      · rintro ⟨⟨d, i⟩, hq, he⟩
        rw [Finset.mem_coe, Finset.mem_product, hmem] at hq
        have := (h.rot_add i hq.1.2).1
        rw [zero_add] at this
        rw [← SimpleGraph.mem_edgeSet, ← he]
        exact this
  have hinj : Set.InjOn f ((D ×ˢ (Finset.univ : Finset (ZMod n)) : Finset (ℕ × ZMod n)) : Set (ℕ × ZMod n)) := by
    rintro ⟨d, i⟩ hq ⟨e, j⟩ hr heq
    rw [Finset.mem_coe, Finset.mem_product, hmem] at hq hr
    have hd : d < orbs n := hq.1.1
    have he : e < orbs n := hr.1.1
    have heq : s(i, ((d + 1 : ℕ) : ZMod n) + i) = s(j, ((e + 1 : ℕ) : ZMod n) + j) := heq
    rcases Sym2.eq_iff.mp heq with ⟨g1, g2⟩ | ⟨g1, g2⟩
    · have g1 : i = j := g1
      have g2 : ((d + 1 : ℕ) : ZMod n) + i = ((e + 1 : ℕ) : ZMod n) + j := g2
      rw [g1] at g2
      have g3 := add_right_cancel g2
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at g3
      rw [g1, Nat.add_right_cancel g3]
    · have g1 : i = ((e + 1 : ℕ) : ZMod n) + j := g1
      have g2 : ((d + 1 : ℕ) : ZMod n) + i = j := g2
      rw [g1, ← add_assoc, ← Nat.cast_add, add_eq_right, ZMod.natCast_eq_zero_iff] at g2
      have := Nat.le_of_dvd (by omega) g2
      exfalso
      omega
  rw [himg, Set.ncard_image_of_injOn hinj, Set.ncard_coe_finset, Finset.card_product, Finset.card_univ, ZMod.card]

omit [NeZero n] in
theorem mulGraph_edges (m : (ZMod n)ˣ) : (mulGraph m G).edgeSet.ncard = G.edgeSet.ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (SimpleGraph.Iso.comap (Units.mulLeft m) G).mapEdgeSet

/-! ## The lexicographically largest presence vector -/

/-- The first `i` entries of a presence vector as a binary number. -/
def num (p : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | i + 1 => 2 * num p i + (if p (i + 1) = true then 1 else 0)

theorem num_congr {p q : ℕ → Bool} {i : ℕ} (h : ∀ e, 1 ≤ e → e ≤ i → p e = q e) : num p i = num q i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [num, num, ih fun e h1 h2 => h e h1 (by omega), h (i + 1) (by omega) (by omega)]

theorem num_lt {p q : ℕ → Bool} {e : ℕ} (he : 1 ≤ e) (h : ∀ e', 1 ≤ e' → e' < e → p e' = q e') (hp : p e = false)
    (hq : q e = true) : ∀ i, e ≤ i → num p i + 1 ≤ num q i := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base =>
    obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    have := num_congr (i := e) fun e' h1 h2 => h e' h1 (by omega)
    rw [num, num, hp, hq, this]
    simp
  | succ i hi ih =>
    rw [num, num]
    split <;> split <;> omega

/-- The image of the presence vector under a multiplier is the presence vector of the transformed graph. -/
theorem IsCyclicRainbow.image (h : IsCyclicRainbow G c) {μ : (ZMod n)ˣ} {w : ℕ} (hw : (μ : ZMod n) = w) (e : ℕ) :
    pres G (orbitOf n (w * e)) = pres (mulGraph μ G) e := by
  have key : G.Adj 0 ((orbitOf n (w * e) : ℕ) : ZMod n) ↔ (mulGraph μ G).Adj 0 (e : ZMod n) := by
    have hcast : ((w * e % n : ℕ) : ZMod n) = (w : ZMod n) * e := by rw [ZMod.natCast_mod, Nat.cast_mul]
    rw [mulGraph_adj, mul_zero, hw]
    unfold orbitOf
    split
    · rw [hcast]
    · have : ((n - w * e % n : ℕ) : ZMod n) = -((w : ZMod n) * e) := by
        rw [Nat.cast_sub (Nat.mod_lt _ (NeZero.pos n)).le, hcast, ZMod.natCast_self, zero_sub]
      rw [this]
      exact ⟨fun hx => by simpa using h.adj_neg hx, fun hx => h.adj_neg hx⟩
  cases hq : pres (mulGraph μ G) e with
  | true => rw [pres_true] at hq ⊢; exact key.mpr hq
  | false => rw [pres_false] at hq ⊢; exact fun hx => hq (key.mp hx)

omit [NeZero n] in
theorem mulGraph_mulGraph (m μ : (ZMod n)ˣ) : mulGraph μ (mulGraph m G) = mulGraph (m * μ) G := by
  ext u v
  rw [mulGraph_adj, mulGraph_adj, mulGraph_adj, Units.val_mul, mul_assoc, mul_assoc]

/-- There is a multiplier with a lexicographically largest presence vector. -/
theorem exists_best (G : SimpleGraph (ZMod n)) :
    ∃ m : (ZMod n)ˣ, ∀ m' : (ZMod n)ˣ, num (pres (mulGraph m' G)) (orbs n) ≤ num (pres (mulGraph m G)) (orbs n) :=
  Finite.exists_max fun m : (ZMod n)ˣ => num (pres (mulGraph m G)) (orbs n)

/-! ## From a colouring to a model -/

open Classical in
/-- **A cyclic rainbow colouring with at least `k n` edges gives a normalised colouring in orbit form.** -/
theorem IsCyclicRainbow.exists_model (h : IsCyclicRainbow G c) {k : ℕ} (sym : ℕ) (hk : k * n ≤ G.edgeSet.ncard) :
    Nonempty (Model n k sym) := by
  obtain ⟨m, hbest⟩ := exists_best G
  have h1 := h.mul m
  let hex : Prop := ∃ d, 1 ≤ d ∧ d ≤ orbs n ∧ pres (mulGraph m G) d = true
  let t : ZMod n := if hx : hex then mulColour m c s(0, ((Nat.find hx : ℕ) : ZMod n)) else 0
  have h2 := h1.translate (-t)
  refine ⟨⟨pres (mulGraph m G), offs fun e => mulColour m c e + -t, fun d => ZMod.val_lt _, ?_, ?_, ?_, ?_⟩⟩
  · exact fun q hq ha hb g1 g2 => h2.no_key hq ha hb g1 g2
  · have e1 := h1.edges
    rw [mulGraph_edges] at e1
    rw [e1] at hk
    have e2 := absent_add (pres (mulGraph m G)) (orbs n)
    have e3 := Nat.le_of_mul_le_mul_right hk (NeZero.pos n)
    omega
  · intro _ d g1 g2 hp hfirst
    have hx : hex := ⟨d, g1, g2, hp⟩
    have hspec := Nat.find_spec hx
    have hle : Nat.find hx ≤ d := Nat.find_min' hx ⟨g1, g2, hp⟩
    have heq : Nat.find hx = d := by
      rcases Nat.eq_or_lt_of_le hle with e | e
      · exact e
      · have := hfirst _ hspec.1 e
        rw [hspec.2.2] at this
        exact absurd this (by decide)
    have ht : t = mulColour m c s(0, (d : ZMod n)) := by
      show (if hx : hex then mulColour m c s(0, ((Nat.find hx : ℕ) : ZMod n)) else 0) = _
      rw [dif_pos hx, heq]
    show (mulColour m c s(0, (d : ZMod n)) + -t).val = 0
    rw [ht, add_neg_cancel, ZMod.val_zero]
  · intro _ u hu e g1 g2 hag hq
    by_contra hp
    have hp : pres (mulGraph m G) e = false := by
      cases hpe : pres (mulGraph m G) e with
      | true => exact absurd hpe hp
      | false => rfl
    have hinv := inverse_spec hu
    have hmul : ((inverse n u : ℕ) : ZMod n) * (u : ZMod n) = 1 := by
      have e1 := congrArg (Nat.cast : ℕ → ZMod n) hinv
      rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_one] at e1
      rw [mul_comm]
      exact e1
    let μ : (ZMod n)ˣ := Units.mkOfMulEqOne _ _ hmul
    have hμ : (μ : ZMod n) = (inverse n u : ℕ) := rfl
    have himage : ∀ e, pres (mulGraph m G) (orbitOf n (inverse n u * e)) = pres (mulGraph (m * μ) G) e := fun e => by
      rw [h1.image hμ e, mulGraph_mulGraph]
    have hlt := num_lt (p := pres (mulGraph m G)) (q := pres (mulGraph (m * μ) G)) g1
      (fun e' c1 c2 => by rw [← himage]; exact hag e' c1 c2) hp (by rw [← himage]; exact hq) (orbs n) g2
    have := hbest (m * μ)
    omega

/-! ## The encoder is sound -/

open Std.Sat

/-- **Soundness.**  A cyclic rainbow colouring with at least `k n` edges satisfies the formula (with or without the two
symmetry breakings). -/
theorem IsCyclicRainbow.sat (h : IsCyclicRainbow G c) {k : ℕ} (sym : ℕ) (hk : k * n ≤ G.edgeSet.ncard) :
    ∃ a, CNF.eval a (formula n k sym) = true := by
  obtain ⟨M⟩ := h.exists_model sym hk
  exact M.sat fun _ hu => inverse_spec hu

/-- **Soundness, for the text of the formula.**  If the DIMACS text `text n k sym` is unsatisfiable, then every cyclic
rainbow colouring on `n` vertices has fewer than `k n` edges. -/
theorem IsCyclicRainbow.edges_lt (h : IsCyclicRainbow G c) {k sym : ℕ} (hu : CNF.Unsat (readDimacs (text n k sym))) :
    G.edgeSet.ncard < k * n := by
  by_contra hlt
  obtain ⟨a, ha⟩ := h.sat sym (Nat.le_of_not_lt hlt)
  have := hu a
  rw [readDimacs_text, ha] at this
  exact absurd this (by decide)

/-- The number of edges is a multiple of `n`, therefore it is at most `(k - 1) n`. -/
theorem IsCyclicRainbow.edges_le (h : IsCyclicRainbow G c) {k sym : ℕ} (hu : CNF.Unsat (readDimacs (text n k sym))) :
    G.edgeSet.ncard ≤ (k - 1) * n := by
  have h1 := h.edges_lt hu
  have h2 := h.edges
  rw [h2] at h1 ⊢
  have h3 := Nat.lt_of_mul_lt_mul_right h1
  exact Nat.mul_le_mul_right n (by omega)

end CycEnc

#print axioms CycEnc.IsCyclicRainbow.mul
#print axioms CycEnc.IsCyclicRainbow.translate
#print axioms CycEnc.IsCyclicRainbow.exists_model
#print axioms CycEnc.IsCyclicRainbow.sat
#print axioms CycEnc.IsCyclicRainbow.edges_lt
#print axioms CycEnc.IsCyclicRainbow.edges_le
