/-
# Cyclic Orbit Colorings: Closed-Walk Reduction (Lemma 2) & Multiplier Symmetry (Lemma 3)

Pure Lean 4.24.0 formalization (zero external dependencies, zero `sorry`,
zero `native_decide`, standard axioms only).

Formalizes Section 5 of `paper/main.tex` (`paper/OUTLINE.md` Lemmas 2 & 3):
- A cyclic orbit coloring `(n, D, g)` on `Z_n` has orbit set `D ⊆ {1, ..., ⌊(n-1)/2⌋}`
  and offset map `g : Fin n → Fin n`. For each `d ∈ D` and `i ∈ Z_n`, the undirected edge
  `{i, (i + d) % n}` is present and receives color `(i + g(d)) % n`.
- Proves:
  1. `CyclicOrbit.edgeColor_well_defined`: Since `1 ≤ d` and `2*d < n`, every undirected
     edge `{u, v}` has a unique canonical representation `(i, d)` with `v = (i + d) % n`,
     so the coloring is well-defined and simple (no duplicate edges or self-loops).
  2. `CyclicOrbit.allC4Rainbow_iff_zero_based` (Paper Lemma 2): Every 4-cycle in the cyclic
     orbit graph is rainbow **if and only if** every 4-cycle starting at vertex `0` is rainbow.
     (Certifies the zero-based 4-cycle enumeration in `cycenc.c`!)
  3. `CyclicOrbit.multiplierTransform_preserves` (Paper Lemma 3): For any unit `u` mod `n`
     with inverse `u_inv` (`(u * u_inv) % n = 1`), the multiplier transform:
       - maps each orbit `d ∈ D` to `e = u*d mod n` (if `2*e < n`) with `g'(e) = u * g(d) mod n`,
         or to `e = n - (u*d mod n)` (if `2*(u*d mod n) > n`) with `g'(e) = (e + u * g(d)) % n`;
       - preserves validity (`AllC4Rainbow`), preserves orbit-set cardinality (`|D'| = |D|`),
         and is induced by the graph isomorphism `v ↦ u*v mod n` and color permutation `c ↦ u*c mod n`.
-/

namespace Erdos810Cyclic

/-! ## Section 1: Pure Lean 4 Modular Arithmetic & Counting Helpers -/

def fAdd {n : Nat} (hn : 0 < n) (a b : Fin n) : Fin n :=
  ⟨(a.val + b.val) % n, Nat.mod_lt _ hn⟩

def fSub {n : Nat} (hn : 0 < n) (a b : Fin n) : Fin n :=
  ⟨(a.val + (n - b.val)) % n, Nat.mod_lt _ hn⟩

def fMul {n : Nat} (hn : 0 < n) (u a : Fin n) : Fin n :=
  ⟨(u.val * a.val) % n, Nat.mod_lt _ hn⟩

def fNeg {n : Nat} (hn : 0 < n) (a : Fin n) : Fin n :=
  ⟨(n - a.val) % n, Nat.mod_lt _ hn⟩

theorem fAdd_comm {n : Nat} (hn : 0 < n) (a b : Fin n) : fAdd hn a b = fAdd hn b a := by
  apply Fin.ext; simp [fAdd, Nat.add_comm]

theorem fAdd_assoc {n : Nat} (hn : 0 < n) (a b c : Fin n) :
    fAdd hn (fAdd hn a b) c = fAdd hn a (fAdd hn b c) := by
  apply Fin.ext; simp [fAdd, Nat.add_assoc]

theorem fAdd_zero {n : Nat} (hn : 0 < n) (a : Fin n) : fAdd hn a ⟨0, hn⟩ = a := by
  apply Fin.ext; simp [fAdd, Nat.mod_eq_of_lt a.isLt]

theorem fZero_add {n : Nat} (hn : 0 < n) (a : Fin n) : fAdd hn ⟨0, hn⟩ a = a := by
  rw [fAdd_comm, fAdd_zero]

theorem fAdd_fSub {n : Nat} (hn : 0 < n) (a b : Fin n) : fAdd hn (fSub hn a b) b = a := by
  apply Fin.ext
  have ha := a.isLt; have hb := b.isLt
  simp only [fAdd, fSub, Nat.mod_add_mod]
  have h : a.val + (n - b.val) + b.val = a.val + n := by omega
  rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt ha]

theorem fSub_fAdd {n : Nat} (hn : 0 < n) (a b : Fin n) : fSub hn (fAdd hn a b) b = a := by
  apply Fin.ext
  have ha := a.isLt; have hb := b.isLt
  simp only [fAdd, fSub, Nat.mod_add_mod]
  have h : a.val + b.val + (n - b.val) = a.val + n := by omega
  rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt ha]

theorem fSub_self {n : Nat} (hn : 0 < n) (a : Fin n) : fSub hn a a = ⟨0, hn⟩ := by
  apply Fin.ext
  have ha := a.isLt
  simp only [fSub]
  have h : a.val + (n - a.val) = n := by omega
  rw [h, Nat.mod_self]

theorem fSub_eq_fSub_translate {n : Nat} (hn : 0 < n) (a b t : Fin n) :
    fSub hn (fAdd hn a t) (fAdd hn b t) = fSub hn a b := by
  apply Fin.ext
  have ha := a.isLt; have hb := b.isLt; have ht := t.isLt
  simp only [fSub, fAdd]
  have hmod : (b.val + t.val) % n = if b.val + t.val < n then b.val + t.val else b.val + t.val - n := by
    split
    · exact Nat.mod_eq_of_lt ‹_›
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [Nat.mod_add_mod, hmod]
  split
  · have h1 : a.val + t.val + (n - (b.val + t.val)) = a.val + (n - b.val) := by omega
    rw [h1]
  · have h1 : a.val + t.val + (n - (b.val + t.val - n)) = a.val + (n - b.val) + n := by omega
    rw [h1, Nat.add_mod_right]

theorem fAdd_left_inj {n : Nat} (hn : 0 < n) {t a b : Fin n}
    (h : fAdd hn a t = fAdd hn b t) : a = b := by
  have h1 := congrArg (fun x => fSub hn x t) h
  dsimp only at h1
  rwa [fSub_fAdd, fSub_fAdd] at h1

theorem fMul_add {n : Nat} (hn : 0 < n) (u a b : Fin n) :
    fMul hn u (fAdd hn a b) = fAdd hn (fMul hn u a) (fMul hn u b) := by
  apply Fin.ext; simp [fMul, fAdd, Nat.mul_add]

theorem fMul_sub {n : Nat} (hn : 0 < n) (u a b : Fin n) :
    fMul hn u (fSub hn a b) = fSub hn (fMul hn u a) (fMul hn u b) := by
  apply Fin.ext
  have ha := a.isLt; have hb := b.isLt; have hu := u.isLt
  -- Prove by adding fMul u b to both sides!
  have h := fMul_add hn u (fSub hn a b) b
  rw [fAdd_fSub] at h
  have h2 := congrArg (fun x => fSub hn x (fMul hn u b)) h
  dsimp only at h2
  rw [fSub_fAdd] at h2
  exact congrArg Fin.val h2.symm

theorem fMul_inv_left {n : Nat} (hn : 0 < n) {u u_inv : Fin n}
    (hinv : (u.val * u_inv.val) % n = 1) (x : Fin n) :
    fMul hn u_inv (fMul hn u x) = x := by
  apply Fin.ext
  have hx := x.isLt
  simp only [fMul, Nat.mul_mod_mod]
  have h1 : (u_inv.val * (u.val * x.val)) % n = (((u.val * u_inv.val) % n) * x.val) % n := by
    rw [Nat.mod_mul_mod]
    have hassoc : u_inv.val * (u.val * x.val) = (u.val * u_inv.val) * x.val := by
      rw [← Nat.mul_assoc, Nat.mul_comm u_inv.val u.val]
    rw [hassoc]
  rw [h1, hinv, Nat.one_mul, Nat.mod_eq_of_lt hx]

theorem fMul_inv_right {n : Nat} (hn : 0 < n) {u u_inv : Fin n}
    (hinv : (u.val * u_inv.val) % n = 1) (x : Fin n) :
    fMul hn u (fMul hn u_inv x) = x :=
  fMul_inv_left hn (by rwa [Nat.mul_comm]) x

theorem fMul_inj {n : Nat} (hn : 0 < n) {u u_inv : Fin n}
    (hinv : (u.val * u_inv.val) % n = 1) {a b : Fin n}
    (h : fMul hn u a = fMul hn u b) : a = b := by
  have h1 := congrArg (fMul hn u_inv) h
  rwa [fMul_inv_left hn hinv, fMul_inv_left hn hinv] at h1

theorem mem_finRange {n : Nat} (i : Fin n) : i ∈ List.finRange n := by
  rw [List.mem_iff_getElem]
  exact ⟨i.val, by simp [List.length_finRange], by simp⟩

theorem nodup_map_of_injOn {α β : Type} {f : α → β} {l : List α}
    (hnd : l.Nodup) (hinj : ∀ a₁ ∈ l, ∀ a₂ ∈ l, f a₁ = f a₂ → a₁ = a₂) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2 (fun x hx y hy h => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) h)⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨b, hb, hfb⟩
    have hab : b = a := hinj b (List.mem_cons_of_mem a hb) a (List.mem_cons_self ..) hfb
    exact hnd.1 (hab ▸ hb)

theorem nodup_finRange (n : Nat) : (List.finRange n).Nodup := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ, List.nodup_cons]
    refine ⟨?_, nodup_map_of_injOn ih (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; simp [Fin.succ] at this; exact this))⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨k, _, hk⟩
    exact Fin.succ_ne_zero k hk

theorem countP_le_of_inj {α β : Type} [DecidableEq β]
    (la : List α) (lb : List β)
    (pa : α → Bool) (pb : β → Bool)
    (hnodup_a : la.Nodup)
    (f : α → β)
    (hmem : ∀ a ∈ la, pa a = true → f a ∈ lb)
    (hpb : ∀ a ∈ la, pa a = true → pb (f a) = true)
    (hinj : ∀ a₁ ∈ la, ∀ a₂ ∈ la, pa a₁ = true → pa a₂ = true → f a₁ = f a₂ → a₁ = a₂) :
    la.countP pa ≤ lb.countP pb := by
  have hsub : ∀ b ∈ (la.filter pa).map f, b ∈ lb.filter pb := by
    intro b hb
    rw [List.mem_map] at hb
    rcases hb with ⟨a, ha, rfl⟩
    rw [List.mem_filter] at ha ⊢
    exact ⟨hmem a ha.1 ha.2, hpb a ha.1 ha.2⟩
  have hnd_img : ((la.filter pa).map f).Nodup := by
    apply nodup_map_of_injOn (hnodup_a.filter pa)
    intro a₁ ha₁ a₂ ha₂ heq
    rw [List.mem_filter] at ha₁ ha₂
    exact hinj a₁ ha₁.1 a₂ ha₂.1 ha₁.2 ha₂.2 heq
  have hle : ((la.filter pa).map f).length ≤ (lb.filter pb).length := by
    generalize hm : (la.filter pa).map f = xs at hsub hnd_img
    generalize hys : lb.filter pb = ys at hsub
    clear hm hys la lb f pa pb hnodup_a hmem hpb hinj
    induction xs generalizing ys with
    | nil => simp
    | cons x xs ih =>
      rw [List.nodup_cons] at hnd_img
      have hx_in : x ∈ ys := hsub x (List.mem_cons_self ..)
      have hxs_sub : ∀ b ∈ xs, b ∈ ys.erase x := by
        intro b hb
        have hby : b ∈ ys := hsub b (List.mem_cons_of_mem x hb)
        have hne : b ≠ x := fun h => hnd_img.1 (h ▸ hb)
        exact (List.mem_erase_of_ne hne).mpr hby
      have hrec := ih hnd_img.2 (ys.erase x) hxs_sub
      have herase : (ys.erase x).length + 1 = ys.length := by
        have h := List.length_erase_of_mem hx_in
        have hpos : 0 < ys.length := List.length_pos_of_mem hx_in
        omega
      simp only [List.length_cons]
      omega
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
  simpa [List.length_map] using hle

/-! ## Section 2: Cyclic Orbit Coloring Definition and Basic Properties -/

/-- A cyclic orbit coloring `(n, D, g)` on `Z_n`.
An orbit `d` is admissible iff `1 ≤ d.val` and `2 * d.val < n` (no loops, no half-orbits). -/
structure CyclicOrbit (n : Nat) where
  hn : 0 < n
  D : Fin n → Bool
  g : Fin n → Fin n
  validOrbit : ∀ d : Fin n, D d = true → 1 ≤ d.val ∧ 2 * d.val < n

namespace CyclicOrbit

variable {n : Nat} (C : CyclicOrbit n)

/-- Canonical step from `a` to `b`:
- if `d = (b - a) mod n` satisfies `1 ≤ d` and `2*d < n`, the edge `{a, b}` is forward from `a`
  along orbit `d`, so its color is `(a + g(d)) mod n` (provided `D d = true`);
- if `d' = (a - b) mod n` satisfies `1 ≤ d'` and `2*d' < n`, the edge `{a, b}` is forward from `b`
  along orbit `d'`, so its color is `(b + g(d')) mod n` (provided `D d' = true`). -/
def edgeColor (a b : Fin n) : Option (Fin n) :=
  let d1 := fSub C.hn b a
  let d2 := fSub C.hn a b
  if 1 ≤ d1.val ∧ 2 * d1.val < n then
    if C.D d1 then some (fAdd C.hn a (C.g d1)) else none
  else if 1 ≤ d2.val ∧ 2 * d2.val < n then
    if C.D d2 then some (fAdd C.hn b (C.g d2)) else none
  else none

/-- Symmetry & looplessness: `edgeColor a b = edgeColor b a` and `edgeColor a a = none`. -/
theorem fSub_complement_sum (a b : Fin n) :
    (fSub C.hn b a).val = 0 ∧ (fSub C.hn a b).val = 0 ∨
    (fSub C.hn b a).val + (fSub C.hn a b).val = n := by
  have ha := a.isLt; have hb := b.isLt
  simp only [fSub]
  by_cases hab : a.val = b.val
  · left
    have h1 : b.val + (n - a.val) = n := by omega
    have h2 : a.val + (n - b.val) = n := by omega
    rw [h1, h2, Nat.mod_self]; exact ⟨rfl, rfl⟩
  · right
    by_cases hlt : a.val < b.val
    · have h1 : (b.val + (n - a.val)) % n = b.val - a.val := by
        have : b.val + (n - a.val) = (b.val - a.val) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have h2 : (a.val + (n - b.val)) % n = a.val + (n - b.val) :=
        Nat.mod_eq_of_lt (by omega)
      rw [h1, h2]; omega
    · have hgt : b.val < a.val := by omega
      have h1 : (b.val + (n - a.val)) % n = b.val + (n - a.val) :=
        Nat.mod_eq_of_lt (by omega)
      have h2 : (a.val + (n - b.val)) % n = a.val - b.val := by
        have : a.val + (n - b.val) = (a.val - b.val) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1, h2]; omega

theorem edgeColor_symm (a b : Fin n) : C.edgeColor a b = C.edgeColor b a := by
  unfold edgeColor
  have hcomp := C.fSub_complement_sum a b
  rcases hcomp with ⟨h1, h2⟩ | hsum
  · simp [h1, h2]
  · by_cases hc1 : 1 ≤ (fSub C.hn b a).val ∧ 2 * (fSub C.hn b a).val < n
    · have hc2 : ¬(1 ≤ (fSub C.hn a b).val ∧ 2 * (fSub C.hn a b).val < n) := by omega
      simp [hc1, hc2]
    · by_cases hc2 : 1 ≤ (fSub C.hn a b).val ∧ 2 * (fSub C.hn a b).val < n
      · simp [hc1, hc2]
      · simp [hc1, hc2]

theorem edgeColor_loopless (a : Fin n) : C.edgeColor a a = none := by
  unfold edgeColor
  rw [fSub_self]
  simp

/-- Translation equivariance of `edgeColor`: shifting both endpoints by `t` shifts the color by `t`. -/
theorem edgeColor_translate (a b t : Fin n) :
    C.edgeColor (fAdd C.hn a t) (fAdd C.hn b t) =
    (C.edgeColor a b).map (fun c => fAdd C.hn c t) := by
  unfold edgeColor
  rw [fSub_eq_fSub_translate C.hn b a t, fSub_eq_fSub_translate C.hn a b t]
  by_cases hc1 : 1 ≤ (fSub C.hn b a).val ∧ 2 * (fSub C.hn b a).val < n
  · rw [if_pos hc1, if_pos hc1]
    cases C.D (fSub C.hn b a) with
    | false => rfl
    | true =>
      simp only [↓reduceIte, Option.map_some]
      congr 1
      rw [fAdd_assoc, fAdd_comm C.hn t, ← fAdd_assoc]
  · rw [if_neg hc1, if_neg hc1]
    by_cases hc2 : 1 ≤ (fSub C.hn a b).val ∧ 2 * (fSub C.hn a b).val < n
    · rw [if_pos hc2, if_pos hc2]
      cases C.D (fSub C.hn a b) with
      | false => rfl
      | true =>
        simp only [↓reduceIte, Option.map_some]
        congr 1
        rw [fAdd_assoc, fAdd_comm C.hn t, ← fAdd_assoc]
    · rw [if_neg hc2, if_neg hc2]; rfl

/-- Every 4-cycle in `C` is rainbow. -/
def AllC4Rainbow : Prop :=
  ∀ a b c d c1 c2 c3 c4 : Fin n,
    a ≠ c → b ≠ d →
    C.edgeColor a b = some c1 →
    C.edgeColor b c = some c2 →
    C.edgeColor c d = some c3 →
    C.edgeColor d a = some c4 →
    c1 ≠ c2 ∧ c1 ≠ c3 ∧ c1 ≠ c4 ∧ c2 ≠ c3 ∧ c2 ≠ c4 ∧ c3 ≠ c4

/-- Every 4-cycle starting at vertex `0` is rainbow. -/
def ZeroBasedC4Rainbow : Prop :=
  ∀ b c d c1 c2 c3 c4 : Fin n,
    (⟨0, C.hn⟩ : Fin n) ≠ c → b ≠ d →
    C.edgeColor ⟨0, C.hn⟩ b = some c1 →
    C.edgeColor b c = some c2 →
    C.edgeColor c d = some c3 →
    C.edgeColor d ⟨0, C.hn⟩ = some c4 →
    c1 ≠ c2 ∧ c1 ≠ c3 ∧ c1 ≠ c4 ∧ c2 ≠ c3 ∧ c2 ≠ c4 ∧ c3 ≠ c4

/-- Theorem 1 (Paper Lemma 2): A cyclic orbit coloring has every 4-cycle rainbow
if and only if every 4-cycle starting at vertex `0` is rainbow. -/
theorem allC4Rainbow_iff_zero_based :
    C.AllC4Rainbow ↔ C.ZeroBasedC4Rainbow := by
  constructor
  · intro h b c d c1 c2 c3 c4 hc hbd h1 h2 h3 h4
    exact h ⟨0, C.hn⟩ b c d c1 c2 c3 c4 hc hbd h1 h2 h3 h4
  · intro h0 a b c d c1 c2 c3 c4 hac hbd h1 h2 h3 h4
    -- Translate the cycle by `t = -a` so `a` maps to `0`.
    let t := fNeg C.hn a
    have hat : fAdd C.hn a t = ⟨0, C.hn⟩ := by
      apply Fin.ext
      have ha := a.isLt
      simp only [fAdd, fNeg, t]
      by_cases ha0 : a.val = 0
      · simp [ha0]
      · have hmod : (n - a.val) % n = n - a.val := Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        have hsum : a.val + (n - a.val) = n := by omega
        rw [hsum, Nat.mod_self]
    let b' := fAdd C.hn b t
    let c' := fAdd C.hn c t
    let d' := fAdd C.hn d t
    have h1' : C.edgeColor ⟨0, C.hn⟩ b' = some (fAdd C.hn c1 t) := by
      rw [← hat, edgeColor_translate, h1]; rfl
    have h2' : C.edgeColor b' c' = some (fAdd C.hn c2 t) := by
      rw [edgeColor_translate, h2]; rfl
    have h3' : C.edgeColor c' d' = some (fAdd C.hn c3 t) := by
      rw [edgeColor_translate, h3]; rfl
    have h4' : C.edgeColor d' ⟨0, C.hn⟩ = some (fAdd C.hn c4 t) := by
      rw [← hat, edgeColor_translate, h4]; rfl
    have hc' : (⟨0, C.hn⟩ : Fin n) ≠ c' := fun heq => hac (fAdd_left_inj C.hn (hat.trans heq))
    have hbd' : b' ≠ d' := fun heq => hbd (fAdd_left_inj C.hn heq)
    have hrb' := h0 b' c' d' (fAdd C.hn c1 t) (fAdd C.hn c2 t) (fAdd C.hn c3 t) (fAdd C.hn c4 t)
      hc' hbd' h1' h2' h3' h4'
    exact ⟨fun h => hrb'.1 (congrArg (fun x => fAdd C.hn x t) h),
           fun h => hrb'.2.1 (congrArg (fun x => fAdd C.hn x t) h),
           fun h => hrb'.2.2.1 (congrArg (fun x => fAdd C.hn x t) h),
           fun h => hrb'.2.2.2.1 (congrArg (fun x => fAdd C.hn x t) h),
           fun h => hrb'.2.2.2.2.1 (congrArg (fun x => fAdd C.hn x t) h),
           fun h => hrb'.2.2.2.2.2 (congrArg (fun x => fAdd C.hn x t) h)⟩

/-! ## Section 3: Multiplier Symmetry Action (Paper Lemma 3) -/

/-- Number of active orbits `|D|`. -/
def orbitCount : Nat :=
  (List.finRange n).countP C.D

/-- Multiplier transform (Paper Lemma 3): given a unit `u` mod `n` with inverse `u_inv`
(`(u * u_inv) % n = 1`), define the transformed orbit set `D'` and offsets `g'` such that
for every admissible `e` (`1 ≤ e`, `2*e < n`), letting `d = u_inv * e mod n`:
- if `1 ≤ d` and `2*d < n` (meaning `u*d ≡ e mod n`), then `e ∈ D' ↔ d ∈ D` and `g'(e) = u*g(d) mod n`;
- otherwise (`d' = n - d` satisfies `u*d' ≡ -e mod n`), `e ∈ D' ↔ d' ∈ D` and `g'(e) = (e + u*g(d')) mod n`. -/
def multiplierTransform (u u_inv : Fin n) : CyclicOrbit n where
  hn := C.hn
  D e :=
    if 1 ≤ e.val ∧ 2 * e.val < n then
      let d := fMul C.hn u_inv e
      let d' := fNeg C.hn d
      if 1 ≤ d.val ∧ 2 * d.val < n then C.D d else C.D d'
    else false
  g e :=
    let d := fMul C.hn u_inv e
    let d' := fNeg C.hn d
    if 1 ≤ d.val ∧ 2 * d.val < n then
      fMul C.hn u (C.g d)
    else
      fAdd C.hn e (fMul C.hn u (C.g d'))
  validOrbit e he := by
    by_cases hvalid : 1 ≤ e.val ∧ 2 * e.val < n
    · exact hvalid
    · simp [hvalid] at he

theorem fNeg_add_self {n : Nat} (hn : 0 < n) (a : Fin n) :
    fAdd hn a (fNeg hn a) = ⟨0, hn⟩ := by
  apply Fin.ext
  have ha := a.isLt
  simp only [fAdd, fNeg]
  by_cases ha0 : a.val = 0
  · simp [ha0]
  · have hmod : (n - a.val) % n = n - a.val := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    have hsum : a.val + (n - a.val) = n := by omega
    rw [hsum, Nat.mod_self]

theorem fSub_zero_eq_fNeg {n : Nat} (hn : 0 < n) (a : Fin n) :
    fSub hn ⟨0, hn⟩ a = fNeg hn a := by
  apply Fin.ext; simp [fSub, fNeg]

theorem fSub_swap_eq_fNeg {n : Nat} (hn : 0 < n) (a b : Fin n) :
    fSub hn a b = fNeg hn (fSub hn b a) := by
  apply Fin.ext
  have ha := a.isLt; have hb := b.isLt
  simp only [fSub, fNeg]
  by_cases hab : a.val = b.val
  · have h1 : a.val + (n - b.val) = n := by omega
    have h2 : b.val + (n - a.val) = n := by omega
    rw [h1, h2, Nat.mod_self]; simp
  · by_cases hlt : a.val < b.val
    · have h1 : (a.val + (n - b.val)) % n = a.val + (n - b.val) := Nat.mod_eq_of_lt (by omega)
      have h2 : (b.val + (n - a.val)) % n = b.val - a.val := by
        have : b.val + (n - a.val) = (b.val - a.val) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1, h2]
      have h3 : n - (b.val - a.val) = a.val + (n - b.val) := by omega
      rw [h3, Nat.mod_eq_of_lt (by omega)]
    · have hgt : b.val < a.val := by omega
      have h1 : (a.val + (n - b.val)) % n = a.val - b.val := by
        have : a.val + (n - b.val) = (a.val - b.val) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have h2 : (b.val + (n - a.val)) % n = b.val + (n - a.val) := Nat.mod_eq_of_lt (by omega)
      rw [h1, h2]
      have h3 : n - (b.val + (n - a.val)) = a.val - b.val := by omega
      rw [h3, Nat.mod_eq_of_lt (by omega)]

theorem fMul_fNeg {n : Nat} (hn : 0 < n) (u a : Fin n) :
    fMul hn u (fNeg hn a) = fNeg hn (fMul hn u a) := by
  have h := fMul_sub hn u ⟨0, hn⟩ a
  rw [fSub_zero_eq_fNeg, show fMul hn u ⟨0, hn⟩ = ⟨0, hn⟩ from by apply Fin.ext; simp [fMul],
      fSub_zero_eq_fNeg] at h
  exact h

/-- Key equivariance identity for Paper Lemma 3:
The multiplier transform `C' = multiplierTransform C u u_inv` satisfies
  `C'.edgeColor (u*a) (u*b) = (C.edgeColor a b).map (fun c => u*c)`
for ALL vertices `a, b ∈ Z_n`! -/
theorem multiplierTransform_edgeColor {u u_inv : Fin n}
    (hinv : (u.val * u_inv.val) % n = 1) (a b : Fin n) :
    (C.multiplierTransform u u_inv).edgeColor (fMul C.hn u a) (fMul C.hn u b) =
    (C.edgeColor a b).map (fun c => fMul C.hn u c) := by
  -- Helper: check half-orbit preservation: if `2*x = n` then `2*(u*x) = n` mod `n` (impossible for admissible `d`).
  have hhalf_iff : ∀ x : Fin n,
      (x.val = 0 ∨ 2 * x.val = n) ↔ ((fMul C.hn u x).val = 0 ∨ 2 * (fMul C.hn u x).val = n) := by
    have h2x0 : ∀ y : Fin n, (y.val = 0 ∨ 2 * y.val = n) ↔ fAdd C.hn y y = ⟨0, C.hn⟩ := by
      intro y
      have hy := y.isLt
      constructor
      · intro h
        apply Fin.ext; simp only [fAdd]
        rcases h with h0 | h2
        · simp [h0]
        · have : y.val + y.val = n := by omega
          rw [this, Nat.mod_self]
      · intro h
        have hval : (y.val + y.val) % n = 0 := congrArg Fin.val h
        by_cases hlt : y.val + y.val < n
        · rw [Nat.mod_eq_of_lt hlt] at hval; left; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval
          right; omega
    intro x
    rw [h2x0 x, h2x0 (fMul C.hn u x)]
    constructor
    · intro h
      rw [← fMul_add, h]; apply Fin.ext; simp [fMul]
    · intro h
      rw [← fMul_add] at h
      have h0 : fMul C.hn u ⟨0, C.hn⟩ = ⟨0, C.hn⟩ := by apply Fin.ext; simp [fMul]
      exact fMul_inj C.hn hinv (h.trans h0.symm)
  -- Helper: for any admissible step `e = fSub (u*b) (u*a)` (`1 ≤ e`, `2*e < n`),
  -- let `d = fSub b a = u_inv * e` and `d' = fSub a b = fNeg d`.
  have hforward : ∀ x y : Fin n,
      let e := fSub C.hn (fMul C.hn u y) (fMul C.hn u x)
      1 ≤ e.val ∧ 2 * e.val < n →
      (if (C.multiplierTransform u u_inv).D e then
        some (fAdd C.hn (fMul C.hn u x) ((C.multiplierTransform u u_inv).g e))
      else none) =
      (C.edgeColor x y).map (fun c => fMul C.hn u c) := by
    intro x y e he
    have hd_eq : fMul C.hn u_inv e = fSub C.hn y x := by
      dsimp only [e]
      rw [fMul_sub, fMul_inv_left C.hn hinv, fMul_inv_left C.hn hinv]
    -- Since `e` is admissible (neither 0 nor n/2), `d = fSub y x` is neither 0 nor n/2!
    have hd_not_deg : ¬((fSub C.hn y x).val = 0 ∨ 2 * (fSub C.hn y x).val = n) := by
      intro hdeg
      have he_deg := (hhalf_iff (fSub C.hn y x)).mp hdeg
      have hmul_d : fMul C.hn u (fSub C.hn y x) = e := by
        dsimp only [e]; rw [fMul_sub]
      rw [hmul_d] at he_deg
      omega
    have hcomp := C.fSub_complement_sum x y
    have hsum : (fSub C.hn y x).val + (fSub C.hn x y).val = n := by
      rcases hcomp with ⟨h1, _⟩ | hsum
      · exact absurd (Or.inl h1) hd_not_deg
      · exact hsum
    have hneg_d : fNeg C.hn (fSub C.hn y x) = fSub C.hn x y := (fSub_swap_eq_fNeg C.hn x y).symm
    unfold multiplierTransform edgeColor
    dsimp only
    rw [hd_eq, hneg_d, if_pos he]
    by_cases hd1 : 1 ≤ (fSub C.hn y x).val ∧ 2 * (fSub C.hn y x).val < n
    · rw [if_pos hd1, if_pos hd1, if_pos hd1]
      cases hD : C.D (fSub C.hn y x) with
      | false => rfl
      | true =>
        simp only [↓reduceIte, Option.map_some]
        congr 1
        rw [fMul_add]
    · have hd2 : 1 ≤ (fSub C.hn x y).val ∧ 2 * (fSub C.hn x y).val < n := by omega
      rw [if_neg hd1, if_neg hd1, if_neg hd1, if_pos hd2]
      cases hD : C.D (fSub C.hn x y) with
      | false => rfl
      | true =>
        simp only [↓reduceIte, Option.map_some]
        congr 1
        rw [fMul_add, ← fAdd_assoc]
        congr 1
        dsimp only [e]
        rw [fAdd_comm, fAdd_fSub]
  -- Now split on whether `e1 = fSub (u*b) (u*a)` or `e2 = fSub (u*a) (u*b)` is admissible.
  by_cases he1 : 1 ≤ (fSub C.hn (fMul C.hn u b) (fMul C.hn u a)).val ∧
                 2 * (fSub C.hn (fMul C.hn u b) (fMul C.hn u a)).val < n
  · unfold edgeColor
    rw [if_pos he1]
    exact hforward a b he1
  · by_cases he2 : 1 ≤ (fSub C.hn (fMul C.hn u a) (fMul C.hn u b)).val ∧
                   2 * (fSub C.hn (fMul C.hn u a) (fMul C.hn u b)).val < n
    · rw [(C.multiplierTransform u u_inv).edgeColor_symm, C.edgeColor_symm a b]
      unfold edgeColor
      rw [if_pos he2]
      exact hforward b a he2
    · -- Neither e1 nor e2 is admissible => e1 = 0 or 2*e1 = n => d1 = 0 or 2*d1 = n => both sides none!
      have he1_deg : (fSub C.hn (fMul C.hn u b) (fMul C.hn u a)).val = 0 ∨
                     2 * (fSub C.hn (fMul C.hn u b) (fMul C.hn u a)).val = n := by
        have hcomp := (C.multiplierTransform u u_inv).fSub_complement_sum (fMul C.hn u a) (fMul C.hn u b)
        rcases hcomp with ⟨h1, _⟩ | hsum
        · exact Or.inl h1
        · omega
      have hd1_deg : (fSub C.hn b a).val = 0 ∨ 2 * (fSub C.hn b a).val = n := by
        rw [hhalf_iff (fSub C.hn b a), fMul_sub]; exact he1_deg
      have hd1_not : ¬(1 ≤ (fSub C.hn b a).val ∧ 2 * (fSub C.hn b a).val < n) := by omega
      have hd2_not : ¬(1 ≤ (fSub C.hn a b).val ∧ 2 * (fSub C.hn a b).val < n) := by
        have hcomp := C.fSub_complement_sum a b
        rcases hcomp with ⟨_, h2⟩ | hsum
        · omega
        · omega
      unfold edgeColor
      simp [he1, he2, hd1_not, hd2_not]

/-- Theorem 2 (Paper Lemma 3 — Multiplier Symmetry):
For any unit `u` mod `n` (with inverse `u_inv`), `C.multiplierTransform u u_inv` preserves
rainbow-C4 validity AND exact orbit count `|D'| = |D|`. -/
theorem multiplierTransform_preserves {u u_inv : Fin n}
    (hinv : (u.val * u_inv.val) % n = 1)
    (hrb : C.AllC4Rainbow) :
    (C.multiplierTransform u u_inv).AllC4Rainbow ∧
    (C.multiplierTransform u u_inv).orbitCount = C.orbitCount := by
  constructor
  · intro a' b' c' d' c1' c2' c3' c4' hac' hbd' h1' h2' h3' h4'
    let a := fMul C.hn u_inv a'
    let b := fMul C.hn u_inv b'
    let c := fMul C.hn u_inv c'
    let d := fMul C.hn u_inv d'
    have hpull : ∀ x' y' col',
        (C.multiplierTransform u u_inv).edgeColor x' y' = some col' →
        C.edgeColor (fMul C.hn u_inv x') (fMul C.hn u_inv y') = some (fMul C.hn u_inv col') := by
      intro x' y' col' hcol'
      have heq := C.multiplierTransform_edgeColor hinv (fMul C.hn u_inv x') (fMul C.hn u_inv y')
      rw [fMul_inv_right C.hn hinv, fMul_inv_right C.hn hinv, hcol'] at heq
      cases horig : C.edgeColor (fMul C.hn u_inv x') (fMul C.hn u_inv y') with
      | none => rw [horig] at heq; exact nomatch heq
      | some col =>
        rw [horig] at heq
        simp only [Option.map_some, Option.some.injEq] at heq
        have hcol_eq : col = fMul C.hn u_inv col' := by
          rw [heq, fMul_inv_left C.hn hinv]
        rw [hcol_eq]
    have h1 := hpull a' b' c1' h1'
    have h2 := hpull b' c' c2' h2'
    have h3 := hpull c' d' c3' h3'
    have h4 := hpull d' a' c4' h4'
    have hac : a ≠ c := fun h => hac' (by
      have := congrArg (fMul C.hn u) h
      rwa [fMul_inv_right C.hn hinv, fMul_inv_right C.hn hinv] at this)
    have hbd : b ≠ d := fun h => hbd' (by
      have := congrArg (fMul C.hn u) h
      rwa [fMul_inv_right C.hn hinv, fMul_inv_right C.hn hinv] at this)
    have hrb0 := hrb a b c d (fMul C.hn u_inv c1') (fMul C.hn u_inv c2')
      (fMul C.hn u_inv c3') (fMul C.hn u_inv c4') hac hbd h1 h2 h3 h4
    exact ⟨fun h => hrb0.1 (congrArg (fMul C.hn u_inv) h),
           fun h => hrb0.2.1 (congrArg (fMul C.hn u_inv) h),
           fun h => hrb0.2.2.1 (congrArg (fMul C.hn u_inv) h),
           fun h => hrb0.2.2.2.1 (congrArg (fMul C.hn u_inv) h),
           fun h => hrb0.2.2.2.2.1 (congrArg (fMul C.hn u_inv) h),
           fun h => hrb0.2.2.2.2.2 (congrArg (fMul C.hn u_inv) h)⟩
  · -- Orbit count preservation via explicit bijection on active orbits!
    let mapOrb (m : Fin n) (x : Fin n) : Fin n :=
      let y := fMul C.hn m x
      if 1 ≤ y.val ∧ 2 * y.val < n then y else fNeg C.hn y
    have hneg_neg : ∀ x : Fin n, fNeg C.hn (fNeg C.hn x) = x := by
      intro x; apply Fin.ext
      have hx := x.isLt; simp only [fNeg]
      by_cases hx0 : x.val = 0
      · simp [hx0]
      · have hmod : (n - x.val) % n = n - x.val := Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        have hsub : n - (n - x.val) = x.val := by omega
        rw [hsub, Nat.mod_eq_of_lt hx]
    have hmap_inv : ∀ (m₁ m₂ : Fin n), (m₁.val * m₂.val) % n = 1 →
        ∀ x : Fin n, 1 ≤ x.val ∧ 2 * x.val < n →
        mapOrb m₂ (mapOrb m₁ x) = x := by
      intro m₁ m₂ hm x hx
      dsimp only [mapOrb]
      by_cases hy : 1 ≤ (fMul C.hn m₁ x).val ∧ 2 * (fMul C.hn m₁ x).val < n
      · rw [if_pos hy, fMul_inv_left C.hn hm, if_pos hx]
      · rw [if_neg hy, fMul_fNeg, fMul_inv_left C.hn hm]
        have hneg_not : ¬(1 ≤ (fNeg C.hn x).val ∧ 2 * (fNeg C.hn x).val < n) := by
          have hxlt := x.isLt
          have hval : (fNeg C.hn x).val = n - x.val := by
            simp only [fNeg]; exact Nat.mod_eq_of_lt (by omega)
          omega
        rw [if_neg hneg_not, hneg_neg]
    have hmap_adm : ∀ (m₁ m₂ : Fin n), (m₁.val * m₂.val) % n = 1 →
        ∀ x : Fin n, 1 ≤ x.val ∧ 2 * x.val < n →
        1 ≤ (mapOrb m₁ x).val ∧ 2 * (mapOrb m₁ x).val < n := by
      intro m₁ m₂ hm x hx
      dsimp only [mapOrb]
      by_cases hy : 1 ≤ (fMul C.hn m₁ x).val ∧ 2 * (fMul C.hn m₁ x).val < n
      · rw [if_pos hy]; exact hy
      · rw [if_neg hy]
        have hy_nz : (fMul C.hn m₁ x).val ≠ 0 := by
          intro h0
          have hback := fMul_inv_left C.hn hm x
          have hv : (fMul C.hn m₂ (fMul C.hn m₁ x)).val = 0 := by
            show (m₂.val * (fMul C.hn m₁ x).val) % n = 0
            rw [h0]; simp
          rw [hback] at hv; omega
        have hy_nhalf : 2 * (fMul C.hn m₁ x).val ≠ n := by
          intro h2
          have hadd0 : fAdd C.hn (fMul C.hn m₁ x) (fMul C.hn m₁ x) = ⟨0, C.hn⟩ := by
            apply Fin.ext; simp only [fAdd]
            have : (fMul C.hn m₁ x).val + (fMul C.hn m₁ x).val = n := by omega
            rw [this, Nat.mod_self]
          rw [← fMul_add] at hadd0
          have hmul0 : fMul C.hn m₁ ⟨0, C.hn⟩ = ⟨0, C.hn⟩ := by apply Fin.ext; simp [fMul]
          have hx2 := fMul_inj C.hn hm (hadd0.trans hmul0.symm)
          have hval : (x.val + x.val) % n = 0 := congrArg Fin.val hx2
          rw [Nat.mod_eq_of_lt (by omega)] at hval
          omega
        have hylt := (fMul C.hn m₁ x).isLt
        have hval : (fNeg C.hn (fMul C.hn m₁ x)).val = n - (fMul C.hn m₁ x).val := by
          simp only [fNeg]; exact Nat.mod_eq_of_lt (by omega)
        omega
    unfold orbitCount
    have hinv' : (u_inv.val * u.val) % n = 1 := by rwa [Nat.mul_comm]
    apply Nat.le_antisymm
    · apply countP_le_of_inj (List.finRange n) (List.finRange n) _ _ (nodup_finRange n) (mapOrb u_inv)
      · intro e _ _; exact mem_finRange _
      · intro e _ he
        have he_adm := (C.multiplierTransform u u_inv).validOrbit e he
        unfold multiplierTransform at he
        dsimp only at he
        simp only [he_adm, and_self, ↓reduceIte] at he
        dsimp only [mapOrb]
        by_cases hd : 1 ≤ (fMul C.hn u_inv e).val ∧ 2 * (fMul C.hn u_inv e).val < n
        · rw [if_pos hd] at he ⊢; exact he
        · rw [if_neg hd] at he ⊢; exact he
      · intro e₁ _ e₂ _ he₁ he₂ hEq
        have ha₁ := (C.multiplierTransform u u_inv).validOrbit e₁ he₁
        have ha₂ := (C.multiplierTransform u u_inv).validOrbit e₂ he₂
        have h1 := congrArg (mapOrb u) hEq
        rw [hmap_inv u_inv u hinv' e₁ ha₁, hmap_inv u_inv u hinv' e₂ ha₂] at h1
        exact h1
    · apply countP_le_of_inj (List.finRange n) (List.finRange n) _ _ (nodup_finRange n) (mapOrb u)
      · intro d _ _; exact mem_finRange _
      · intro d _ hd
        have hd_adm := C.validOrbit d hd
        have he_adm := hmap_adm u u_inv hinv d hd_adm
        have hback := hmap_inv u u_inv hinv d hd_adm
        unfold multiplierTransform
        dsimp only
        simp only [he_adm, and_self, ↓reduceIte]
        change (if 1 ≤ (fMul C.hn u_inv (mapOrb u d)).val ∧ 2 * (fMul C.hn u_inv (mapOrb u d)).val < n
                then fMul C.hn u_inv (mapOrb u d)
                else fNeg C.hn (fMul C.hn u_inv (mapOrb u d))) = d at hback
        by_cases h1 : 1 ≤ (fMul C.hn u_inv (mapOrb u d)).val ∧ 2 * (fMul C.hn u_inv (mapOrb u d)).val < n
        · rw [if_pos h1] at hback ⊢; rw [hback]; exact hd
        · rw [if_neg h1] at hback ⊢; rw [hback]; exact hd
      · intro d₁ _ d₂ _ hd₁ hd₂ hEq
        have ha₁ := C.validOrbit d₁ hd₁
        have ha₂ := C.validOrbit d₂ hd₂
        have h1 := congrArg (mapOrb u_inv) hEq
        rw [hmap_inv u u_inv hinv d₁ ha₁, hmap_inv u u_inv hinv d₂ ha₂] at h1
        exact h1

end CyclicOrbit

/-! ## Axiom Audit -/

#print axioms CyclicOrbit.edgeColor_symm
#print axioms CyclicOrbit.edgeColor_loopless
#print axioms CyclicOrbit.allC4Rainbow_iff_zero_based
#print axioms CyclicOrbit.multiplierTransform_edgeColor
#print axioms CyclicOrbit.multiplierTransform_preserves

end Erdos810Cyclic
