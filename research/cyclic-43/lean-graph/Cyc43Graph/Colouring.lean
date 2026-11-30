import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic
import Cyc43.Soundness

/-!
# Cyclic colourings of circulant graphs on 43 vertices

A *cyclic rainbow colouring* is a graph on `ZMod 43` that is invariant under the rotation `v ↦ v + 1`, with an edge
colouring by `ZMod 43` that satisfies `c (e + 1) = c e + 1`, in which the four edges of every four-cycle have four
different colours.

This file turns such a colouring with at least eleven orbits of edges into a `Model`, that is, into a normalised
colouring in orbit form.  The two normalisations (a multiplier that makes the presence vector lexicographically
maximal, and a translation of the colours that makes the offset of the first present orbit 0) are proved here.
-/

set_option autoImplicit false

namespace Cyc43

open Finset

instance : Fact (Nat.Prime 43) := ⟨by norm_num⟩

/-- A rotation invariant graph on 43 vertices with a rotation equivariant edge colouring without a four-cycle that
repeats a colour. -/
structure IsCyclicRainbow (G : SimpleGraph (ZMod 43)) (c : Sym2 (ZMod 43) → ZMod 43) : Prop where
  rot : ∀ u v, G.Adj u v → G.Adj (u + 1) (v + 1)
  col : ∀ u v, G.Adj u v → c s(u + 1, v + 1) = c s(u, v) + 1
  rainbow : ∀ w x y z, G.Adj w x → G.Adj x y → G.Adj y z → G.Adj z w → w ≠ y → x ≠ z →
    [c s(w, x), c s(x, y), c s(y, z), c s(z, w)].Nodup

variable {G : SimpleGraph (ZMod 43)} {c : Sym2 (ZMod 43) → ZMod 43}

theorem IsCyclicRainbow.rot_nat (h : IsCyclicRainbow G c) (n : ℕ) {u v : ZMod 43} (huv : G.Adj u v) :
    G.Adj (u + n) (v + n) ∧ c s(u + n, v + n) = c s(u, v) + n := by
  induction n with
  | zero => simpa using huv
  | succ n ih =>
    have h1 := h.rot _ _ ih.1
    have h2 := h.col _ _ ih.1
    push_cast
    rw [← add_assoc, ← add_assoc, ← add_assoc]
    exact ⟨h1, by rw [h2, ih.2]⟩

theorem IsCyclicRainbow.rot_add (h : IsCyclicRainbow G c) (t : ZMod 43) {u v : ZMod 43} (huv : G.Adj u v) :
    G.Adj (u + t) (v + t) ∧ c s(u + t, v + t) = c s(u, v) + t := by
  have := h.rot_nat t.val huv
  rwa [ZMod.natCast_zmod_val] at this

theorem IsCyclicRainbow.adj_neg (h : IsCyclicRainbow G c) {x : ZMod 43} (hx : G.Adj 0 x) : G.Adj 0 (-x) := by
  have := (h.rot_add (-x) hx).1
  rw [zero_add, add_neg_cancel] at this
  exact this.symm

/-! ## Orbit form after multiplication -/

/-- The base offset of the orbit `d` after division by the multiplier `m`. -/
noncomputable def offZ (c : Sym2 (ZMod 43) → ZMod 43) (m : ZMod 43) (d : ℕ) : ZMod 43 := m⁻¹ * c s(0, m * d)

open Classical in
/-- Presence of the orbit `d` after division by the multiplier `m`. -/
noncomputable def presM (G : SimpleGraph (ZMod 43)) (m : ZMod 43) (d : ℕ) : Bool := decide (G.Adj 0 (m * d))

theorem presM_eq_true {m : ZMod 43} {d : ℕ} : presM G m d = true ↔ G.Adj 0 (m * d) := by simp [presM]

theorem presM_eq_false {m : ZMod 43} {d : ℕ} : presM G m d = false ↔ ¬ G.Adj 0 (m * d) := by simp [presM]

/-- The pair `v, w` is the edge from `bas v w` with the difference `orb v w`. -/
theorem pair_eq {v w : ℕ} (hv : v < 43) (hw : w < 43) :
    (bas v w = v ∧ (w : ZMod 43) = orb v w + v) ∨ (bas v w = w ∧ (v : ZMod 43) = orb v w + w) := by
  unfold bas orb orbitOf
  split
  · next h =>
    left
    refine ⟨rfl, ?_⟩
    rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff']
    unfold diff
    omega
  · next h =>
    right
    refine ⟨rfl, ?_⟩
    rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff']
    unfold diff at h ⊢
    omega

/-- Edges and colours in orbit form. -/
theorem IsCyclicRainbow.edge (h : IsCyclicRainbow G c) {m : ZMod 43} (hm : m ≠ 0) {v w : ℕ} (hv : v < 43) (hw : w < 43)
    (hp : presM G m (orb v w) = true) :
    G.Adj (m * v) (m * w) ∧ c s(m * v, m * w) = m * (offZ c m (orb v w) + bas v w) := by
  rw [presM_eq_true] at hp
  have key : ∀ x : ZMod 43, m * (offZ c m (orb v w) + x) = c s(0, m * (orb v w : ℕ)) + m * x := by
    intro x
    rw [offZ, mul_add, ← mul_assoc, mul_inv_cancel₀ hm, one_mul]
  rcases pair_eq hv hw with ⟨hb, e⟩ | ⟨hb, e⟩
  · have := h.rot_add (m * v) hp
    rw [zero_add, ← mul_add, ← e] at this
    rw [hb, key]
    exact this
  · have := h.rot_add (m * w) hp
    rw [zero_add, ← mul_add, ← e] at this
    rw [hb, key, Sym2.eq_swap]
    exact ⟨this.1.symm, this.2⟩

/-! ## No forbidden difference -/

theorem vert_lt {k : Key} (hk : Valid k) (i : ℕ) : vert k i < 43 := by
  have := hk.v1_lt
  have := hk.v2_lt
  have := hk.v3_lt
  unfold vert
  split
  · assumption
  · split
    · assumption
    · split
      · assumption
      · omega

theorem named_pres {k : Key} {p : ℕ → Bool} {d : ℕ} (hn : named k d = true) (ha : p k.da = true) (hb : p k.db = true)
    (h1 : k.o1 ≠ 0 → p k.o1 = true) (h2 : k.o2 ≠ 0 → p k.o2 = true) : p d = true := by
  simp only [named, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hn
  rcases hn with (rfl | rfl) | ⟨h0, rfl | rfl⟩
  · exact ha
  · exact hb
  · exact h1 (by omega)
  · exact h2 (by omega)

theorem cast_ne {a b : ℕ} (ha : a < 43) (hb : b < 43) (hab : a ≠ b) : (a : ZMod 43) ≠ (b : ZMod 43) := by
  intro h
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h
  exact hab h

theorem IsCyclicRainbow.no_forbidden (h : IsCyclicRainbow G c) {m : ZMod 43} (hm : m ≠ 0) (t : ZMod 43) (k : Key)
    (hk : Valid k) (ha : presM G m k.da = true) (hb : presM G m k.db = true)
    (h1 : k.o1 ≠ 0 → presM G m k.o1 = true) (h2 : k.o2 ≠ 0 → presM G m k.o2 = true) :
    (offZ c m k.da - t).val ≠ ((offZ c m k.db - t).val + k.dl) % 43 := by
  intro heq
  have hedge : ∀ i, i < 4 → G.Adj (m * vert k i) (m * vert k (i + 1)) ∧
      c s(m * vert k i, m * vert k (i + 1)) = m * (offZ c m (edgeOrb k i) + edgeBas k i) := fun i hi =>
    h.edge hm (vert_lt hk i) (vert_lt hk (i + 1)) (named_pres (hk.edges i hi) ha hb h1 h2)
  have hcycle : vert k 4 = vert k 0 := rfl
  have hne : ∀ i j, vert k i ≠ vert k j → m * (vert k i : ZMod 43) ≠ m * vert k j := fun i j hij e =>
    cast_ne (vert_lt hk i) (vert_lt hk j) hij (mul_left_cancel₀ hm e)
  have hv2 := hk.v2_pos
  have h02 : vert k 0 ≠ vert k 2 := by
    show 0 ≠ k.v2
    omega
  have hrain := h.rainbow (m * vert k 0) (m * vert k 1) (m * vert k 2) (m * vert k 3) (hedge 0 (by omega)).1
    (hedge 1 (by omega)).1 (hedge 2 (by omega)).1 (by have := (hedge 3 (by omega)).1; rwa [hcycle] at this)
    (hne 0 2 h02) (hne 1 3 hk.v13)
  -- the colours of the four edges are pairwise different
  have hcol : ∀ i j, i < 4 → j < 4 → i ≠ j →
      c s(m * vert k i, m * vert k (i + 1)) ≠ c s(m * vert k j, m * vert k (j + 1)) := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
      not_false_eq_true] at hrain
    obtain ⟨⟨n01, n02, n03⟩, ⟨n12, n13⟩, n23⟩ := hrain
    have c4 : c s(m * vert k 3, m * vert k (3 + 1)) = c s(m * vert k 3, m * vert k 0) := by rw [hcycle]
    intro i j hi hj hij
    interval_cases i <;> interval_cases j
    · exact absurd rfl hij
    · exact n01
    · exact n02
    · rw [c4]; exact n03
    · exact Ne.symm n01
    · exact absurd rfl hij
    · exact n12
    · rw [c4]; exact n13
    · exact Ne.symm n02
    · exact Ne.symm n12
    · exact absurd rfl hij
    · rw [c4]; exact n23
    · rw [c4]; exact Ne.symm n03
    · rw [c4]; exact Ne.symm n13
    · rw [c4]; exact Ne.symm n23
    · exact absurd rfl hij
  apply hcol k.ea k.eb hk.ea_lt hk.eb_lt hk.e_ne
  rw [(hedge k.ea hk.ea_lt).2, (hedge k.eb hk.eb_lt).2, hk.orb_a, hk.orb_b]
  congr 1
  -- offsets and base vertices
  have e1 : offZ c m k.da - t = (offZ c m k.db - t) + k.dl := by
    have := congrArg (Nat.cast : ℕ → ZMod 43) heq
    rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at this
    exact this
  have e2 : (edgeBas k k.ea : ZMod 43) + k.dl = edgeBas k k.eb := by
    have := congrArg (Nat.cast : ℕ → ZMod 43) hk.bas_eq
    rw [ZMod.natCast_mod, Nat.cast_add] at this
    exact this
  rw [← e2]
  linear_combination e1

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

/-- The image of the presence vector under a multiplier is the presence vector of another multiplier. -/
theorem IsCyclicRainbow.image (h : IsCyclicRainbow G c) (m : ZMod 43) (μ e : ℕ) :
    presM G m (orbitOf (μ * e % 43)) = presM G (m * μ) e := by
  have key : G.Adj 0 (m * (orbitOf (μ * e % 43) : ℕ)) ↔ G.Adj 0 (m * μ * e) := by
    have hcast : ((μ * e % 43 : ℕ) : ZMod 43) = μ * e := by rw [ZMod.natCast_mod, Nat.cast_mul]
    unfold orbitOf
    split
    · rw [hcast, mul_assoc]
    · next hlt =>
      have : ((43 - μ * e % 43 : ℕ) : ZMod 43) = -(μ * e) := by
        rw [Nat.cast_sub (by omega), hcast]
        have : ((43 : ℕ) : ZMod 43) = 0 := ZMod.natCast_self 43
        rw [this, zero_sub]
      rw [this, mul_neg, mul_assoc]
      exact ⟨fun hx => by simpa using h.adj_neg hx, fun hx => h.adj_neg hx⟩
  cases hq : presM G (m * μ) e with
  | true => rw [presM_eq_true] at hq ⊢; exact key.mpr hq
  | false => rw [presM_eq_false] at hq ⊢; exact fun hx => hq (key.mp hx)

theorem agree_spec (p : ℕ → Bool) (b : ℕ) : ∀ i, agree p b i = true →
    ∀ e, 1 ≤ e → e ≤ i → p e = p (orbitOf (multiplier b * e % 43)) := by
  intro i
  induction i with
  | zero => intro _ e h1 h2; omega
  | succ i ih =>
    intro h e h1 h2
    rw [agree_succ, Bool.and_eq_true, beq_iff_eq] at h
    rcases Nat.eq_or_lt_of_le h2 with rfl | h2
    · exact h.2
    · exact ih h.1 e h1 (by omega)

theorem multiplier_ne : ∀ b, b < 20 → ((multiplier b : ℕ) : ZMod 43) ≠ 0 := by
  have h : ∀ b : Fin 20, multiplier b.1 % 43 ≠ 0 := by decide +kernel
  intro b hb e
  rw [ZMod.natCast_eq_zero_iff] at e
  exact h ⟨b, hb⟩ (Nat.mod_eq_zero_of_dvd e)

/-- There is a multiplier with a lexicographically largest presence vector. -/
theorem exists_best (G : SimpleGraph (ZMod 43)) :
    ∃ m : ZMod 43, m ≠ 0 ∧ ∀ m' : ZMod 43, m' ≠ 0 → num (presM G m') 21 ≤ num (presM G m) 21 := by
  obtain ⟨m, hm, hbest⟩ := Finset.exists_max_image (Finset.univ.filter fun m : ZMod 43 => m ≠ 0)
    (fun m => num (presM G m) 21) ⟨1, by simp⟩
  refine ⟨m, (Finset.mem_filter.mp hm).2, fun m' hm' => hbest m' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩)⟩

/-! ## Counting -/

theorem absent_add (p : ℕ → Bool) (i : ℕ) :
    absent p i + ∑ d ∈ range i, (if p (d + 1) = true then 1 else 0) = i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [absent_succ, Finset.sum_range_succ]
    split <;> omega

open Classical in
/-- The degree of the vertex 0 is twice the number of present orbits. -/
theorem IsCyclicRainbow.degree_eq (h : IsCyclicRainbow G c) {m : ZMod 43} (hm : m ≠ 0) :
    (Finset.univ.filter fun x : ZMod 43 => G.Adj 0 x).card
      = 2 * ∑ d ∈ range 21, (if presM G m (d + 1) = true then 1 else 0) := by
  set f : ℕ → ℕ := fun d => if presM G m d = true then 1 else 0 with hf
  have step1 : (Finset.univ.filter fun x : ZMod 43 => G.Adj 0 x).card
      = (Finset.univ.filter fun x : ZMod 43 => G.Adj 0 (m * x)).card := by
    apply Finset.card_bij (fun x _ => m⁻¹ * x)
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rwa [← mul_assoc, mul_inv_cancel₀ hm, one_mul]
    · intro x _ y _ hxy
      exact mul_left_cancel₀ (inv_ne_zero hm) hxy
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨m * y, by simpa using hy, ?_⟩
      rw [← mul_assoc, inv_mul_cancel₀ hm, one_mul]
  have step2 : (Finset.univ.filter fun x : ZMod 43 => G.Adj 0 (m * x)).card = ∑ i ∈ range 43, f i := by
    rw [Finset.card_filter]
    have : ∀ x : ZMod 43, (if G.Adj 0 (m * x) then 1 else 0) = f x.val := by
      intro x
      simp only [hf, presM_eq_true, ZMod.natCast_zmod_val]
    rw [Finset.sum_congr rfl fun x _ => this x]
    exact Fin.sum_univ_eq_sum_range (n := 43) f
  have hsym : ∀ d, d ≤ 43 → f (43 - d) = f d := by
    intro d hd
    have : G.Adj 0 (m * ((43 - d : ℕ) : ZMod 43)) ↔ G.Adj 0 (m * d) := by
      have e : ((43 - d : ℕ) : ZMod 43) = -(d : ZMod 43) := by
        rw [Nat.cast_sub hd, ZMod.natCast_self 43, zero_sub]
      rw [e, mul_neg]
      exact ⟨fun hx => by simpa using h.adj_neg hx, fun hx => h.adj_neg hx⟩
    simp only [hf, presM_eq_true, this]
  have h0 : f 0 = 0 := by
    simp [hf, presM]
  rw [step1, step2]
  have e := fun d (hd : d ≤ 43) => hsym d hd
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0]
  rw [show f 42 = f 1 from e 1 (by omega), show f 41 = f 2 from e 2 (by omega), show f 40 = f 3 from e 3 (by omega),
    show f 39 = f 4 from e 4 (by omega), show f 38 = f 5 from e 5 (by omega), show f 37 = f 6 from e 6 (by omega),
    show f 36 = f 7 from e 7 (by omega), show f 35 = f 8 from e 8 (by omega), show f 34 = f 9 from e 9 (by omega),
    show f 33 = f 10 from e 10 (by omega), show f 32 = f 11 from e 11 (by omega), show f 31 = f 12 from e 12 (by omega),
    show f 30 = f 13 from e 13 (by omega), show f 29 = f 14 from e 14 (by omega), show f 28 = f 15 from e 15 (by omega),
    show f 27 = f 16 from e 16 (by omega), show f 26 = f 17 from e 17 (by omega), show f 25 = f 18 from e 18 (by omega),
    show f 24 = f 19 from e 19 (by omega), show f 23 = f 20 from e 20 (by omega), show f 22 = f 21 from e 21 (by omega)]
  ring

/-! ## From a colouring with at least eleven orbits to a model -/

open Classical in
/-- **A cyclic rainbow colouring with at least eleven orbits gives a normalised colouring in orbit form.** -/
theorem IsCyclicRainbow.exists_model (h : IsCyclicRainbow G c)
    (hdeg : 21 < (Finset.univ.filter fun x : ZMod 43 => G.Adj 0 x).card) : Nonempty Model := by
  obtain ⟨m, hm, hbest⟩ := exists_best G
  let hex : Prop := ∃ d, 1 ≤ d ∧ d ≤ 21 ∧ presM G m d = true
  let t : ZMod 43 := if hx : hex then offZ c m (Nat.find hx) else 0
  refine ⟨⟨presM G m, fun d => (offZ c m d - t).val, fun d => ZMod.val_lt _, ?_, ?_, ?_, ?_⟩⟩
  · exact fun k hk ha hb h1 h2 => h.no_forbidden hm t k hk ha hb h1 h2
  · have e1 := h.degree_eq hm
    have e2 := absent_add (presM G m) 21
    omega
  · intro d h1 h2 hp hfirst
    have hx : hex := ⟨d, h1, h2, hp⟩
    have hspec := Nat.find_spec hx
    have hle : Nat.find hx ≤ d := Nat.find_min' hx ⟨h1, h2, hp⟩
    have heq : Nat.find hx = d := by
      rcases Nat.eq_or_lt_of_le hle with e | e
      · exact e
      · have := hfirst _ hspec.1 e
        rw [hspec.2.2] at this
        exact absurd this (by decide)
    have ht : t = offZ c m d := by
      show (if hx : hex then offZ c m (Nat.find hx) else 0) = offZ c m d
      rw [dif_pos hx, heq]
    show (offZ c m d - t).val = 0
    rw [ht, sub_self]
    rfl
  · intro b hb e h1 h2 hag hq
    by_contra hp
    have hp : presM G m e = false := by
      cases hpe : presM G m e with
      | true => exact absurd hpe hp
      | false => rfl
    have hm' : m * ((multiplier b : ℕ) : ZMod 43) ≠ 0 := mul_ne_zero hm (multiplier_ne b hb)
    have hle := hbest _ hm'
    have himage : ∀ e, presM G m (orbitOf (multiplier b * e % 43)) = presM G (m * ((multiplier b : ℕ) : ZMod 43)) e :=
      fun e => h.image m (multiplier b) e
    have hlt := num_lt (p := presM G m) (q := presM G (m * ((multiplier b : ℕ) : ZMod 43))) h1
      (fun e' g1 g2 => by rw [← himage]; exact agree_spec _ b _ hag e' g1 (by omega)) hp (by rw [← himage]; exact hq) 21 h2
    omega

end Cyc43
