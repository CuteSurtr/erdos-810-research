import CycEncGraph.Orbits
import CycEnc.Converse

/-!
# The formula expresses the problem exactly

For `n ≤ 223` (so that the hash table of the encoder has room): `formula n k sym` is satisfiable exactly when there is a
cyclic rainbow colouring on `n` vertices with at least `k n` edges.  One direction is `IsCyclicRainbow.sat`; the other
direction is proved here.
-/

set_option autoImplicit false

namespace CycEnc

open Std.Sat

variable {n : ℕ} [NeZero n]

/-! ## Edges of the orbit graph as steps -/

/-- An edge of the orbit graph is a step of the encoder, and its offset is the base vertex of the edge. -/
theorem adj_step {D : Finset ℕ} (hD : ∀ d ∈ D, 1 ≤ d ∧ d ≤ orbs n) {v w : ℕ} (hv : v < n) (hw : w < n)
    (h : (orbitGraph n D).Adj (v : ZMod n) (w : ZMod n)) :
    ∃ s : ℕ × ℕ, step n v w = some s ∧ s.1 ∈ D ∧ s.2 < n ∧
      s((v : ZMod n), (w : ZMod n)) = s((s.2 : ZMod n), (s.2 : ZMod n) + (s.1 : ZMod n)) := by
  have h2n := two_orbs_lt (NeZero.pos n)
  obtain ⟨_, d, hd, h⟩ := h
  have hr := hD d hd
  have ht : (((w + n - v) % n : ℕ) : ZMod n) = (w : ZMod n) - v := by
    rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero]
  have hlt : (w + n - v) % n < n := Nat.mod_lt _ (NeZero.pos n)
  rcases h with h | h
  · have e : (w + n - v) % n = d := by
      have : (((w + n - v) % n : ℕ) : ZMod n) = ((d : ℕ) : ZMod n) := by rw [ht, h]; ring
      rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (show d < n by omega)] at this
    refine ⟨(d, v), ?_, hd, hv, by rw [h]⟩
    simp only [step, e]
    rw [if_pos hr]
  · have e : (w + n - v) % n = n - d := by
      have : (((w + n - v) % n : ℕ) : ZMod n) = ((n - d : ℕ) : ZMod n) := by
        rw [ht, h, Nat.cast_sub (by omega), ZMod.natCast_self]
        ring
      rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (show n - d < n by omega)] at this
    refine ⟨(d, w), ?_, hd, hw, by rw [h, Sym2.eq_swap]⟩
    simp only [step, e]
    rw [if_neg (by omega), if_pos (by omega), show n - (n - d) = d by omega]

/-! ## Different colours -/

omit [NeZero n] in
/-- Two edges of different orbits of a four-cycle have different colours, if all four orbits are present. -/
theorem Model.pair_ne {k sym : ℕ} (M : Model n k sym) {s t : ℕ × ℕ} {x y : ℕ} (hs : s.2 < n) (ht : t.2 < n)
    (hne : s.1 ≠ t.1) (hmem : ∀ q ∈ pairKey n s t x y, q ∈ rawKeys n) (ps : M.p s.1 = true) (pt : M.p t.1 = true)
    (px : M.p x = true) (py : M.p y = true) :
    (s.2 : ZMod n) + (M.off s.1 : ZMod n) ≠ (t.2 : ZMod n) + (M.off t.1 : ZMod n) := by
  -- the two orders of the pair
  have main : ∀ s t : ℕ × ℕ, s.2 < n → mkKey n s t x y ∈ rawKeys n → M.p s.1 = true → M.p t.1 = true →
      (s.2 : ZMod n) + (M.off s.1 : ZMod n) = (t.2 : ZMod n) + (M.off t.1 : ZMod n) → False := by
    intro s t hs hq ps pt e
    obtain ⟨o1, o2⟩ := others_sub s.1 t.1 x y
    refine M.cycles _ hq ps pt (fun h => ?_) (fun h => ?_) ?_
    · rcases o1 h with e | e
      · show M.p (others s.1 t.1 x y).1 = true
        rw [e]; exact px
      · show M.p (others s.1 t.1 x y).1 = true
        rw [e]; exact py
    · rcases o2 h with e | e
      · show M.p (others s.1 t.1 x y).2 = true
        rw [e]; exact px
      · show M.p (others s.1 t.1 x y).2 = true
        rw [e]; exact py
    · show M.off s.1 = (M.off t.1 + (t.2 + n - s.2) % n) % n
      have e2 : ((M.off s.1 : ℕ) : ZMod n) = ((M.off t.1 + (t.2 + n - s.2) % n : ℕ) : ZMod n) := by
        rw [Nat.cast_add, ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self]
        linear_combination e
      rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (M.off_lt s.1)] at e2
  intro e
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact main s t hs (hmem _ (mkKey_mem_left h)) ps pt e
  · exact main t s ht (hmem _ (mkKey_mem_right h)) pt ps e.symm

/-! ## The colouring of a model -/

/-- The present orbits. -/
def Model.orbitSet {k sym : ℕ} (M : Model n k sym) : Finset ℕ :=
  ((Finset.range (orbs n)).filter fun d => M.p (d + 1) = true).image (· + 1)

omit [NeZero n] in
theorem Model.mem_orbitSet {k sym : ℕ} (M : Model n k sym) {d : ℕ} :
    d ∈ M.orbitSet ↔ (1 ≤ d ∧ d ≤ orbs n) ∧ M.p d = true := by
  rw [Model.orbitSet, Finset.mem_image]
  constructor
  · rintro ⟨e, he, rfl⟩
    rw [Finset.mem_filter, Finset.mem_range] at he
    exact ⟨⟨by omega, by omega⟩, he.2⟩
  · rintro ⟨⟨h1, h2⟩, hp⟩
    refine ⟨d - 1, ?_, by omega⟩
    rw [Finset.mem_filter, Finset.mem_range, show d - 1 + 1 = d by omega]
    exact ⟨by omega, hp⟩

omit [NeZero n] in
theorem Model.card_orbitSet {k sym : ℕ} (M : Model n k sym) : k ≤ M.orbitSet.card := by
  rw [Model.orbitSet, Finset.card_image_of_injective _ (add_left_injective 1)]
  have h1 := absent_add M.p (orbs n)
  have h2 := M.count
  omega

omit [NeZero n] in
/-- Rotations, for any colouring that commutes with the rotation by 1. -/
theorem shift_nat {G : SimpleGraph (ZMod n)} {c : Sym2 (ZMod n) → ZMod n}
    (rot : ∀ u v, G.Adj u v → G.Adj (u + 1) (v + 1)) (col : ∀ u v, G.Adj u v → c s(u + 1, v + 1) = c s(u, v) + 1)
    (j : ℕ) {u v : ZMod n} (huv : G.Adj u v) : G.Adj (u + j) (v + j) ∧ c s(u + j, v + j) = c s(u, v) + j := by
  induction j with
  | zero => simpa using huv
  | succ j ih =>
    have h1 := rot _ _ ih.1
    have h2 := col _ _ ih.1
    rw [Nat.cast_succ, ← add_assoc, ← add_assoc, ← add_assoc]
    exact ⟨h1, by rw [h2, ih.2]⟩

theorem shift {G : SimpleGraph (ZMod n)} {c : Sym2 (ZMod n) → ZMod n}
    (rot : ∀ u v, G.Adj u v → G.Adj (u + 1) (v + 1)) (col : ∀ u v, G.Adj u v → c s(u + 1, v + 1) = c s(u, v) + 1)
    (t : ZMod n) {u v : ZMod n} (huv : G.Adj u v) : G.Adj (u + t) (v + t) ∧ c s(u + t, v + t) = c s(u, v) + t := by
  have := shift_nat rot col t.val huv
  rwa [ZMod.natCast_zmod_val] at this

/-- **The colouring of a model is valid.** -/
theorem Model.orbitColouring {k sym : ℕ} (M : Model n k sym) :
    OrbitColouring n M.orbitSet fun d => (M.off d : ZMod n) := by
  have hD : ∀ d ∈ M.orbitSet, 1 ≤ d ∧ d ≤ orbs n := fun d hd => (M.mem_orbitSet.mp hd).1
  refine ⟨hD, fun c hc => ?_⟩
  have hn : 0 < n := NeZero.pos n
  -- rotations
  have rot : ∀ u v, (orbitGraph n M.orbitSet).Adj u v → (orbitGraph n M.orbitSet).Adj (u + 1) (v + 1) := by
    rintro u v ⟨hne, d, hd, h⟩
    refine ⟨fun e => hne (add_right_cancel e), d, hd, ?_⟩
    rcases h with h | h
    · left; rw [h]; ring
    · right; rw [h]; ring
  have col : ∀ u v, (orbitGraph n M.orbitSet).Adj u v → c s(u + 1, v + 1) = c s(u, v) + 1 := by
    rintro u v ⟨_, d, hd, h⟩
    rcases h with h | h
    · rw [h, show u + (d : ZMod n) + 1 = u + 1 + (d : ZMod n) by ring, hc d hd, hc d hd]
      ring
    · rw [h, Sym2.eq_swap (a := v + (d : ZMod n) + 1), Sym2.eq_swap (a := v + (d : ZMod n)),
        show v + (d : ZMod n) + 1 = v + 1 + (d : ZMod n) by ring, hc d hd, hc d hd]
      ring
  -- four-cycles through 0
  have zero : ∀ x y z : ZMod n, (orbitGraph n M.orbitSet).Adj 0 x → (orbitGraph n M.orbitSet).Adj x y →
      (orbitGraph n M.orbitSet).Adj y z → (orbitGraph n M.orbitSet).Adj z 0 → 0 ≠ y → x ≠ z →
      [c s(0, x), c s(x, y), c s(y, z), c s(z, 0)].Nodup := by
    intro x y z a0 a1 a2 a3 hy hxz
    have hx0 : x ≠ 0 := a0.1.symm
    have hz0 : z ≠ 0 := a3.1
    have hyx : y ≠ x := a1.1.symm
    have hzy : z ≠ y := a2.1.symm
    have vne : ∀ u v : ZMod n, u ≠ v → u.val ≠ v.val := fun u v h e => h (ZMod.val_injective n e)
    have v0 : ∀ u : ZMod n, u ≠ 0 → u.val ≠ 0 := fun u h e => h ((ZMod.val_eq_zero u).mp e)
    have cast : ∀ u : ZMod n, ((u.val : ℕ) : ZMod n) = u := fun u => ZMod.natCast_zmod_val u
    have b0 : (orbitGraph n M.orbitSet).Adj ((0 : ℕ) : ZMod n) ((x.val : ℕ) : ZMod n) := by
      rw [cast, Nat.cast_zero]; exact a0
    have b1 : (orbitGraph n M.orbitSet).Adj ((x.val : ℕ) : ZMod n) ((y.val : ℕ) : ZMod n) := by
      rw [cast, cast]; exact a1
    have b2 : (orbitGraph n M.orbitSet).Adj ((y.val : ℕ) : ZMod n) ((z.val : ℕ) : ZMod n) := by
      rw [cast, cast]; exact a2
    have b3 : (orbitGraph n M.orbitSet).Adj ((z.val : ℕ) : ZMod n) ((0 : ℕ) : ZMod n) := by
      rw [cast, Nat.cast_zero]; exact a3
    obtain ⟨s0, e0, m0, l0, g0⟩ := adj_step hD hn (ZMod.val_lt x) b0
    obtain ⟨s1, e1, m1, l1, g1⟩ := adj_step hD (ZMod.val_lt x) (ZMod.val_lt y) b1
    obtain ⟨s2, e2, m2, l2, g2⟩ := adj_step hD (ZMod.val_lt y) (ZMod.val_lt z) b2
    obtain ⟨s3, e3, m3, l3, g3⟩ := adj_step hD (ZMod.val_lt z) hn b3
    rw [cast, Nat.cast_zero] at g0 g3
    rw [cast, cast] at g1 g2
    have hkeys : ∀ q ∈ walkKeys n s0 s1 s2 s3, q ∈ rawKeys n := fun q hq =>
      mem_rawKeys_of (ZMod.val_lt x) (ZMod.val_lt y) (ZMod.val_lt z) (v0 x hx0) (v0 y hy.symm) (v0 z hz0)
        (vne y x hyx) (vne z x hxz.symm) (vne z y hzy) e0 e1 e2 e3 hq
    simp only [walkKeys, List.mem_append] at hkeys
    have p0 := (M.mem_orbitSet.mp m0).2
    have p1 := (M.mem_orbitSet.mp m1).2
    have p2 := (M.mem_orbitSet.mp m2).2
    have p3 := (M.mem_orbitSet.mp m3).2
    -- two edges of the same orbit with the same colour are equal
    have same : ∀ s t : ℕ × ℕ, s.1 = t.1 →
        (s.2 : ZMod n) + (M.off s.1 : ZMod n) = (t.2 : ZMod n) + (M.off t.1 : ZMod n) →
        s((s.2 : ZMod n), (s.2 : ZMod n) + (s.1 : ZMod n)) = s((t.2 : ZMod n), (t.2 : ZMod n) + (t.1 : ZMod n)) := by
      intro s t h e
      rw [h] at e ⊢
      rw [add_right_cancel e]
    have pair : ∀ (s t : ℕ × ℕ) (a b : ℕ) (e f : Sym2 (ZMod n)), s.2 < n → t.2 < n →
        (∀ q ∈ pairKey n s t a b, q ∈ rawKeys n) → M.p s.1 = true → M.p t.1 = true → M.p a = true → M.p b = true →
        e = s((s.2 : ZMod n), (s.2 : ZMod n) + (s.1 : ZMod n)) → f = s((t.2 : ZMod n), (t.2 : ZMod n) + (t.1 : ZMod n)) →
        s.1 ∈ M.orbitSet → t.1 ∈ M.orbitSet → e ≠ f → c e ≠ c f := by
      intro s t a b e f hs ht hq ps pt pa pb he hf ms mt hne hcol
      rw [he, hf, hc _ ms, hc _ mt] at hcol
      by_cases hst : s.1 = t.1
      · exact hne (he.trans ((same s t hst hcol).trans hf.symm))
      · exact M.pair_ne hs ht hst hq ps pt pa pb hcol
    have ne : ∀ a b u v : ZMod n, ¬ (a = u ∧ b = v) → ¬ (a = v ∧ b = u) → s(a, b) ≠ s(u, v) := fun a b u v h1 h2 e =>
      (Sym2.eq_iff.mp e).elim h1 h2
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
      not_false_eq_true]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · exact pair s0 s1 s2.1 s3.1 _ _ l0 l1 (fun q hq => hkeys q (Or.inl hq)) p0 p1 p2 p3 g0 g1 m0 m1
        (ne _ _ _ _ (fun h => hx0 h.1.symm) (fun h => hy h.1))
    · exact pair s0 s2 s1.1 s3.1 _ _ l0 l2 (fun q hq => hkeys q (Or.inr (Or.inl hq))) p0 p2 p1 p3 g0 g2 m0 m2
        (ne _ _ _ _ (fun h => hy h.1) (fun h => hz0 h.1.symm))
    · exact pair s0 s3 s1.1 s2.1 _ _ l0 l3 (fun q hq => hkeys q (Or.inr (Or.inr (Or.inl hq)))) p0 p3 p1 p2 g0 g3 m0 m3
        (ne _ _ _ _ (fun h => hz0 h.1.symm) (fun h => hxz h.2))
    · exact pair s1 s2 s0.1 s3.1 _ _ l1 l2 (fun q hq => hkeys q (Or.inr (Or.inr (Or.inr (Or.inl hq))))) p1 p2 p0 p3 g1 g2
        m1 m2 (ne _ _ _ _ (fun h => hyx h.1.symm) (fun h => hxz h.1))
    · exact pair s1 s3 s0.1 s2.1 _ _ l1 l3 (fun q hq => hkeys q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq)))))) p1 p3 p0
        p2 g1 g3 m1 m3 (ne _ _ _ _ (fun h => hxz h.1) (fun h => hx0 h.1))
    · exact pair s2 s3 s0.1 s1.1 _ _ l2 l3 (fun q hq => hkeys q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hq)))))) p2 p3 p0
        p1 g2 g3 m2 m3 (ne _ _ _ _ (fun h => hzy h.1.symm) (fun h => hy h.1.symm))
  -- all four-cycles
  intro w x y z a0 a1 a2 a3 hwy hxz
  have sh : ∀ u v, (orbitGraph n M.orbitSet).Adj u v →
      (orbitGraph n M.orbitSet).Adj (u - w) (v - w) ∧ c s(u, v) = c s(u - w, v - w) + w := by
    intro u v huv
    have h1 := (shift rot col (-w) huv).1
    rw [← sub_eq_add_neg, ← sub_eq_add_neg] at h1
    have h2 := (shift rot col w h1).2
    rw [sub_add_cancel, sub_add_cancel] at h2
    exact ⟨h1, h2⟩
  obtain ⟨t0, f0⟩ := sh _ _ a0
  obtain ⟨t1, f1⟩ := sh _ _ a1
  obtain ⟨t2, f2⟩ := sh _ _ a2
  obtain ⟨t3, f3⟩ := sh _ _ a3
  rw [sub_self] at t0 t3 f0 f3
  have hz := zero (x - w) (y - w) (z - w) t0 t1 t2 t3 (fun e => hwy (sub_eq_zero.mp e.symm).symm)
    (fun e => hxz (sub_left_injective e))
  rw [f0, f1, f2, f3]
  exact hz.map (add_left_injective w)

/-! ## The equivalence -/

/-- **The formula is satisfiable exactly when there is a valid orbit colouring with at least `k` orbits.** -/
theorem sat_iff_orbits (n k sym : ℕ) [NeZero n] (hn : n ≤ 223) :
    (∃ a, CNF.eval a (readDimacs (text n k sym)) = true) ↔
      ∃ (D : Finset ℕ) (g : ℕ → ZMod n), OrbitColouring n D g ∧ k ≤ D.card := by
  constructor
  · rintro ⟨a, ha⟩
    rw [readDimacs_text] at ha
    obtain ⟨M⟩ := model_of_sat (NeZero.pos n) (room hn) ha
    exact ⟨M.orbitSet, _, M.orbitColouring, M.card_orbitSet⟩
  · rintro ⟨D, g, h, hk⟩
    exact h.sat sym hk

/-- **The formula is satisfiable exactly when there is a cyclic rainbow colouring with at least `k n` edges.** -/
theorem sat_iff_cyclic (n k sym : ℕ) [NeZero n] (hn : n ≤ 223) :
    (∃ a, CNF.eval a (readDimacs (text n k sym)) = true) ↔
      ∃ (G : SimpleGraph (ZMod n)) (c : Sym2 (ZMod n) → ZMod n), IsCyclicRainbow G c ∧ k * n ≤ G.edgeSet.ncard := by
  constructor
  · intro h
    obtain ⟨D, g, hD, hk⟩ := (sat_iff_orbits n k sym hn).mp h
    obtain ⟨c, hc⟩ := exists_orbitColour hD.1 g
    exact ⟨orbitGraph n D, c, hD.cyclic hc, by rw [hD.edges]; exact Nat.mul_le_mul_right n hk⟩
  · rintro ⟨G, c, h, hk⟩
    rw [readDimacs_text]
    exact h.sat sym hk

/-- The symmetry breakings do not change satisfiability. -/
theorem sat_sym (n k sym sym' : ℕ) [NeZero n] (hn : n ≤ 223) :
    (∃ a, CNF.eval a (readDimacs (text n k sym)) = true) ↔ ∃ a, CNF.eval a (readDimacs (text n k sym')) = true :=
  (sat_iff_orbits n k sym hn).trans (sat_iff_orbits n k sym' hn).symm

/-- **The formula is unsatisfiable exactly when every cyclic rainbow colouring has fewer than `k n` edges.** -/
theorem unsat_iff (n k sym : ℕ) [NeZero n] (hn : n ≤ 223) : CNF.Unsat (readDimacs (text n k sym)) ↔
    ∀ (G : SimpleGraph (ZMod n)) (c : Sym2 (ZMod n) → ZMod n), IsCyclicRainbow G c → G.edgeSet.ncard < k * n := by
  constructor
  · exact fun hu G c h => h.edges_lt hu
  · intro h a
    cases ha : CNF.eval a (readDimacs (text n k sym)) with
    | false => rfl
    | true =>
      obtain ⟨G, c, hG, hk⟩ := (sat_iff_cyclic n k sym hn).mp ⟨a, ha⟩
      exact absurd (h G c hG) (Nat.not_lt.mpr hk)

/-- **43 vertices**: the base formula (SHA-256 67c8465b...) is unsatisfiable exactly when the optimum of the family is
at most 430. -/
theorem cyclic_43_iff : CNF.Unsat (readDimacs (text 43 11 3)) ↔
    ∀ (G : SimpleGraph (ZMod 43)) (c : Sym2 (ZMod 43) → ZMod 43), IsCyclicRainbow G c → G.edgeSet.ncard < 473 :=
  unsat_iff 43 11 3 (by norm_num)

/-- **56 vertices**: the formula (SHA-256 7a96db2d...) is unsatisfiable exactly when no cyclic rainbow colouring has 784
edges or more.  (Which of the two holds is open.) -/
theorem cyclic_56_iff : CNF.Unsat (readDimacs (text 56 14 3)) ↔
    ∀ (G : SimpleGraph (ZMod 56)) (c : Sym2 (ZMod 56) → ZMod 56), IsCyclicRainbow G c → G.edgeSet.ncard < 784 :=
  unsat_iff 56 14 3 (by norm_num)

end CycEnc

#print axioms CycEnc.Model.orbitColouring
#print axioms CycEnc.sat_iff_orbits
#print axioms CycEnc.sat_iff_cyclic
#print axioms CycEnc.sat_sym
#print axioms CycEnc.unsat_iff
#print axioms CycEnc.cyclic_43_iff
#print axioms CycEnc.cyclic_56_iff
