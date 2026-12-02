import CycEncGraph.Cyclic

/-!
# The orbit form of a cyclic colouring

A set `D` of differences between 1 and `orbs n` and a function `g`: the edges are `{i, i + d}` with `d ∈ D`, and the edge
`{i, i + d}` has the colour `i + g d`.  Every such colouring with rainbow four-cycles is a cyclic rainbow colouring with
`|D| n` edges, so the bound for cyclic rainbow colourings is a bound for `|D|`.
-/

set_option autoImplicit false

namespace CycEnc

open Std.Sat

variable {n : ℕ} [NeZero n]

/-- The graph with the edges `{i, i + d}`, `d ∈ D`. -/
def orbitGraph (n : ℕ) (D : Finset ℕ) : SimpleGraph (ZMod n) where
  Adj u v := u ≠ v ∧ ∃ d ∈ D, v = u + (d : ZMod n) ∨ u = v + (d : ZMod n)
  symm := by
    rintro u v ⟨hne, d, hd, h⟩
    exact ⟨hne.symm, d, hd, h.symm⟩
  loopless := fun _ h => h.1 rfl

/-- The orbit colouring of `D` and `g` is valid: all differences are between 1 and `orbs n` (so there is no diameter), and
the colouring `{i, i + d} ↦ i + g d` gives four different colours to the edges of every four-cycle. -/
def OrbitColouring (n : ℕ) (D : Finset ℕ) (g : ℕ → ZMod n) : Prop :=
  (∀ d ∈ D, 1 ≤ d ∧ d ≤ orbs n) ∧
  ∀ c : Sym2 (ZMod n) → ZMod n, (∀ d ∈ D, ∀ i : ZMod n, c s(i, i + (d : ZMod n)) = i + g d) →
    ∀ w x y z, (orbitGraph n D).Adj w x → (orbitGraph n D).Adj x y → (orbitGraph n D).Adj y z →
      (orbitGraph n D).Adj z w → w ≠ y → x ≠ z → [c s(w, x), c s(x, y), c s(y, z), c s(z, w)].Nodup

/-- An edge determines its difference and its base vertex. -/
theorem orbit_edge_unique {d e : ℕ} (hd : 1 ≤ d ∧ d ≤ orbs n) (he : 1 ≤ e ∧ e ≤ orbs n) {i j : ZMod n}
    (h : s(i, i + (d : ZMod n)) = s(j, j + (e : ZMod n))) : i = j ∧ d = e := by
  have h2n := two_orbs_lt (NeZero.pos n)
  rcases Sym2.eq_iff.mp h with ⟨g1, g2⟩ | ⟨g1, g2⟩
  · rw [g1] at g2
    have g3 := add_left_cancel g2
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at g3
    exact ⟨g1, g3⟩
  · rw [g1, add_assoc, ← Nat.cast_add, add_eq_left, ZMod.natCast_eq_zero_iff] at g2
    have := Nat.le_of_dvd (by omega) g2
    exfalso
    omega

open Classical in
/-- The colouring exists (so the second part of `OrbitColouring` is not empty). -/
theorem exists_orbitColour {D : Finset ℕ} (hD : ∀ d ∈ D, 1 ≤ d ∧ d ≤ orbs n) (g : ℕ → ZMod n) :
    ∃ c : Sym2 (ZMod n) → ZMod n, ∀ d ∈ D, ∀ i : ZMod n, c s(i, i + (d : ZMod n)) = i + g d := by
  refine ⟨fun e => if h : ∃ q : ℕ × ZMod n, q.1 ∈ D ∧ e = s(q.2, q.2 + (q.1 : ZMod n)) then
    h.choose.2 + g h.choose.1 else 0, fun d hd i => ?_⟩
  have h : ∃ q : ℕ × ZMod n, q.1 ∈ D ∧ s(i, i + (d : ZMod n)) = s(q.2, q.2 + (q.1 : ZMod n)) := ⟨(d, i), hd, rfl⟩
  have hs := h.choose_spec
  obtain ⟨e1, e2⟩ := orbit_edge_unique (hD d hd) (hD _ hs.1) hs.2
  simp only [dif_pos h]
  rw [← e1, ← e2]

omit [NeZero n] in
/-- A valid orbit colouring is a cyclic rainbow colouring. -/
theorem OrbitColouring.cyclic {D : Finset ℕ} {g : ℕ → ZMod n} (h : OrbitColouring n D g) {c : Sym2 (ZMod n) → ZMod n}
    (hc : ∀ d ∈ D, ∀ i : ZMod n, c s(i, i + (d : ZMod n)) = i + g d) : IsCyclicRainbow (orbitGraph n D) c where
  rot u v huv := by
    obtain ⟨hne, d, hd, h⟩ := huv
    refine ⟨fun e => hne (add_right_cancel e), d, hd, ?_⟩
    rcases h with h | h
    · left; rw [h]; ring
    · right; rw [h]; ring
  col u v huv := by
    obtain ⟨_, d, hd, h⟩ := huv
    rcases h with h | h
    · rw [h, show u + (d : ZMod n) + 1 = u + 1 + (d : ZMod n) by ring, hc d hd, hc d hd]
      ring
    · rw [h, Sym2.eq_swap (a := v + (d : ZMod n) + 1), Sym2.eq_swap (a := v + (d : ZMod n)),
        show v + (d : ZMod n) + 1 = v + 1 + (d : ZMod n) by ring, hc d hd, hc d hd]
      ring
  rainbow := h.2 c hc

theorem pres_orbitGraph {D : Finset ℕ} (hD : ∀ d ∈ D, 1 ≤ d ∧ d ≤ orbs n) {d : ℕ} (h1 : 1 ≤ d) (h2 : d ≤ orbs n) :
    pres (orbitGraph n D) d = true ↔ d ∈ D := by
  have h2n := two_orbs_lt (NeZero.pos n)
  rw [pres_true]
  constructor
  · rintro ⟨_, e, he, h | h⟩
    · rw [zero_add, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by have := hD e he; omega)] at h
      rw [h]
      exact he
    · have h := h.symm
      rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff] at h
      have := Nat.le_of_dvd (by omega) h
      have := hD e he
      exfalso
      omega
  · intro hd
    refine ⟨fun h => ?_, d, hd, Or.inl (zero_add _).symm⟩
    have h := h.symm
    rw [ZMod.natCast_eq_zero_iff] at h
    have := Nat.le_of_dvd (by omega) h
    omega

/-- The number of edges of the orbit form. -/
theorem OrbitColouring.edges {D : Finset ℕ} {g : ℕ → ZMod n} (h : OrbitColouring n D g) :
    (orbitGraph n D).edgeSet.ncard = D.card * n := by
  obtain ⟨c, hc⟩ := exists_orbitColour h.1 g
  rw [(h.cyclic hc).edges]
  congr 1
  apply Finset.card_bij (fun d _ => d + 1)
  · intro d hd
    rw [Finset.mem_filter, Finset.mem_range] at hd
    exact (pres_orbitGraph h.1 (by omega) (by omega)).mp hd.2
  · intro a _ b _ hab
    exact Nat.add_right_cancel hab
  · intro d hd
    have hr := h.1 d hd
    refine ⟨d - 1, ?_, by show d - 1 + 1 = d; omega⟩
    rw [Finset.mem_filter, Finset.mem_range, show d - 1 + 1 = d by omega]
    exact ⟨by omega, (pres_orbitGraph h.1 hr.1 hr.2).mpr hd⟩

/-- **Soundness in orbit form.**  A valid orbit colouring with at least `k` orbits satisfies the formula. -/
theorem OrbitColouring.sat {D : Finset ℕ} {g : ℕ → ZMod n} (h : OrbitColouring n D g) {k : ℕ} (sym : ℕ)
    (hk : k ≤ D.card) : ∃ a, CNF.eval a (readDimacs (text n k sym)) = true := by
  obtain ⟨c, hc⟩ := exists_orbitColour h.1 g
  rw [readDimacs_text]
  exact (h.cyclic hc).sat sym (by rw [h.edges]; exact Nat.mul_le_mul_right n hk)

/-- If the text is unsatisfiable, then a valid orbit colouring has fewer than `k` orbits. -/
theorem OrbitColouring.card_lt {D : Finset ℕ} {g : ℕ → ZMod n} (h : OrbitColouring n D g) {k sym : ℕ}
    (hu : CNF.Unsat (readDimacs (text n k sym))) : D.card < k := by
  by_contra hlt
  obtain ⟨a, ha⟩ := h.sat sym (Nat.le_of_not_lt hlt)
  rw [hu a] at ha
  exact absurd ha (by decide)

end CycEnc

#print axioms CycEnc.exists_orbitColour
#print axioms CycEnc.OrbitColouring.cyclic
#print axioms CycEnc.OrbitColouring.edges
#print axioms CycEnc.OrbitColouring.sat
#print axioms CycEnc.OrbitColouring.card_lt
