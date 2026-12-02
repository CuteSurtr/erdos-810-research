import CycEncGraph.Equivalence
import CycEnc.Normal
import CycEnc.Cubes

/-!
# The mirror image

The multiplier `-1` keeps every orbit and maps the offset `g` of the orbit `d` to `d - g`; after the translation of the
colours by `-1` the offset of the orbit 1 is 0 again, and the offset of the orbit `d` is `d - 1 - g`.  So the formula with
a cube that contains "orbit 1 is present" is unsatisfiable as soon as the formula with the mirrored cube is.  The
lex-leader clauses do not exclude the mirror image, because it has the same presence vector.
-/

set_option autoImplicit false

namespace CycEnc

open Std.Sat

variable {n : ℕ} [NeZero n]

/-- The mirror image of the offset `g` of the orbit `d`: `d - 1 - g` modulo `n`. -/
def mirrorOff (n d g : ℕ) : ℕ := (d + 2 * n - 1 - g) % n

omit [NeZero n] in
theorem mirrorOff_mirrorOff {d g : ℕ} (hg : g < n) : mirrorOff n d (mirrorOff n d g) = g := by
  unfold mirrorOff
  have hx := Nat.div_add_mod (d + 2 * n - 1 - g) n
  have hlt : (d + 2 * n - 1 - g) % n < n := Nat.mod_lt _ (by omega)
  generalize (d + 2 * n - 1 - g) / n = q at hx
  generalize (d + 2 * n - 1 - g) % n = r at hx hlt ⊢
  have e : d + 2 * n - 1 - r = g + n * q := by omega
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hg]

omit [NeZero n] in
theorem mirrorOff_cast {d g : ℕ} (hg : g < n) : ((mirrorOff n d g : ℕ) : ZMod n) = (d : ZMod n) - 1 - (g : ZMod n) := by
  unfold mirrorOff
  rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
    Nat.cast_one]
  ring

/-- Presence is not changed by the multiplier `-1`. -/
theorem IsCyclicRainbow.pres_neg {G : SimpleGraph (ZMod n)} {c : Sym2 (ZMod n) → ZMod n} (h : IsCyclicRainbow G c)
    {d : ℕ} (hp : pres G d = true) : pres (mulGraph (-1) G) d = true := by
  rw [pres_true] at hp ⊢
  rw [mulGraph_adj, mul_zero]
  have e : ((-1 : (ZMod n)ˣ) : ZMod n) * (d : ZMod n) = -(d : ZMod n) := by simp
  rw [e]
  exact h.adj_neg hp

/-- The offsets of the mirror image. -/
theorem IsCyclicRainbow.offs_neg {G : SimpleGraph (ZMod n)} {c : Sym2 (ZMod n) → ZMod n} (h : IsCyclicRainbow G c)
    {d : ℕ} (hp : pres G d = true) :
    mulColour (-1) c s(0, (d : ZMod n)) + -1 = (d : ZMod n) - 1 - c s(0, (d : ZMod n)) := by
  rw [pres_true] at hp
  have h1 := (h.rot_add (-(d : ZMod n)) hp).2
  rw [zero_add, add_neg_cancel, Sym2.eq_swap (a := -(d : ZMod n)) (b := 0)] at h1
  have e1 : ((-1 : (ZMod n)ˣ) : ZMod n) * (d : ZMod n) = -(d : ZMod n) := by simp
  have e2 : (((-1 : (ZMod n)ˣ)⁻¹ : (ZMod n)ˣ) : ZMod n) = -1 := by simp
  rw [mulColour_mk, mul_zero, e1, e2, h1]
  ring

/-- **The mirror image of a normalised colouring with the orbit 1** is a normalised colouring with the same orbits. -/
theorem Model.mirror {k sym : ℕ} (M : Model n k sym) (h1 : M.p 1 = true) :
    ∃ M' : Model n k sym, M'.p = M.p ∧ M'.off = fun d => mirrorOff n d (M.off d) := by
  have hn : 0 < n := NeZero.pos n
  refine ⟨⟨M.p, fun d => mirrorOff n d (M.off d), fun d => Nat.mod_lt _ hn, ?_, M.count, ?_, M.lex⟩, rfl, rfl⟩
  · intro q hq ha hb ho1 ho2
    obtain ⟨c, hc⟩ := exists_orbitColour M.orbitColouring.1 fun d => (M.off d : ZMod n)
    have hG := M.orbitColouring.cyclic hc
    have hm := (hG.mul (-1)).translate (-1)
    have hr := rawKeys_range hq
    have hpG : ∀ d, 1 ≤ d → d ≤ orbs n → M.p d = true → pres (orbitGraph n M.orbitSet) d = true := fun d d1 d2 hp =>
      (pres_orbitGraph M.orbitColouring.1 d1 d2).mpr (M.mem_orbitSet.mpr ⟨⟨d1, d2⟩, hp⟩)
    have hoff : ∀ d, 1 ≤ d → d ≤ orbs n → M.p d = true →
        offs (fun e => mulColour (-1) c e + -1) d = mirrorOff n d (M.off d) := by
      intro d d1 d2 hp
      have hcol : c s((0 : ZMod n), 0 + (d : ZMod n)) = 0 + (M.off d : ZMod n) :=
        hc d (M.mem_orbitSet.mpr ⟨⟨d1, d2⟩, hp⟩) 0
      rw [zero_add, zero_add] at hcol
      show (mulColour (-1) c s(0, (d : ZMod n)) + -1).val = _
      rw [hG.offs_neg (hpG d d1 d2 hp), hcol, ← mirrorOff_cast (M.off_lt d), ZMod.val_natCast]
      exact Nat.mod_eq_of_lt (Nat.mod_lt _ hn)
    have hkey := hm.no_key hq (hG.pres_neg (hpG q.da hr.da_pos hr.da_le ha)) (hG.pres_neg (hpG q.db hr.db_pos hr.db_le hb))
      (fun h => hG.pres_neg (hpG q.o1 (by omega) hr.o1_le (ho1 h)))
      (fun h => hG.pres_neg (hpG q.o2 (by omega) hr.o2_le (ho2 h)))
    rw [hoff q.da hr.da_pos hr.da_le ha, hoff q.db hr.db_pos hr.db_le hb] at hkey
    exact hkey
  · intro hs d d1 d2 hp hfirst
    rcases Nat.eq_or_lt_of_le d1 with hd | hd
    · subst hd
      have h0 := M.first hs 1 d1 d2 h1 fun e e1 e2 => absurd e2 (by omega)
      show mirrorOff n 1 (M.off 1) = 0
      rw [h0]
      unfold mirrorOff
      rw [show 1 + 2 * n - 1 - 0 = n * 2 by omega, Nat.mul_mod_right]
    · have := hfirst 1 (Nat.le_refl 1) hd
      rw [h1] at this
      exact absurd this (by decide)

/-- **The mirror image of a satisfying assignment.** -/
theorem mirror_sat {k sym : ℕ} (hn : n ≤ 223) {a : ℕ → Bool} (h : CNF.eval a (formula n k sym) = true)
    (h1 : a (P n 1) = true) : ∃ a', CNF.eval a' (formula n k sym) = true ∧
      (∀ d, 1 ≤ d → d ≤ orbs n → a' (P n d) = a (P n d)) ∧
      ∀ d g, 1 ≤ d → d ≤ orbs n → g < n → a' (X n d (mirrorOff n d g)) = a (X n d g) := by
  have hpos : 0 < n := NeZero.pos n
  obtain ⟨M, hMp, hMo⟩ := model_of_sat_sym hpos (room hn) h
  obtain ⟨M', hp', ho'⟩ := M.mirror (by rw [hMp]; exact h1)
  obtain ⟨a', hb, ha'⟩ := M'.sat_base fun _ hu => inverse_spec hu
  refine ⟨a', ha', fun d d1 d2 => ?_, fun d g d1 d2 hg => ?_⟩
  · rw [hb.p d d1 d2, hp', hMp]
  · have hlt : mirrorOff n d g < n := Nat.mod_lt _ hpos
    rw [hb.x d _ d1 d2, hp', ho', hMp, hMo, Nat.mod_eq_of_lt hlt, value_x h d1 d2 hg]
    show (a (P n d) && decide (mirrorOff n d (offOf a n d) = mirrorOff n d g)) = (a (P n d) && decide (offOf a n d = g))
    have ho : offOf a n d < n := offOf_lt hpos
    have : (mirrorOff n d (offOf a n d) = mirrorOff n d g) ↔ (offOf a n d = g) := by
      constructor
      · intro e
        have := congrArg (mirrorOff n d) e
        rwa [mirrorOff_mirrorOff ho, mirrorOff_mirrorOff hg] at this
      · intro e
        rw [e]
    simp only [this]

/-! ## Cubes -/

/-- The mirror image of a variable of the orbits. -/
def mirrorVar (n v : ℕ) : ℕ :=
  if v ≤ orbs n * n then X n ((v - 1) / n + 1) (mirrorOff n ((v - 1) / n + 1) ((v - 1) % n)) else v

/-- The mirror image of a literal. -/
def mirrorLit (n : ℕ) (l : Literal ℕ) : Literal ℕ := (mirrorVar n l.1, l.2)

omit [NeZero n] in
theorem mirrorVar_ne {v : ℕ} (hv : 1 ≤ v) : mirrorVar n v ≠ 0 := by
  unfold mirrorVar
  split
  · exact X_ne_zero _ _ _
  · omega

/-- **Transfer of refutations.**  If the cube contains "orbit 1 is present" and only variables of the orbits, then a
refutation of the formula with the mirrored cube gives a refutation of the formula with the cube. -/
theorem mirror_unsat {k sym : ℕ} (hn : n ≤ 223) {cube : List (Literal ℕ)}
    (hbase : ∀ l ∈ cube, 1 ≤ l.1 ∧ l.1 ≤ baseVars n) (h1 : (P n 1, true) ∈ cube)
    (hu : CNF.Unsat (readDimacs (textWith n k sym (unitsOf (cube.map (mirrorLit n)))))) :
    CNF.Unsat (readDimacs (textWith n k sym (unitsOf cube))) := by
  have hpos : 0 < n := NeZero.pos n
  have hne : ∀ l ∈ cube.map (mirrorLit n), l.1 ≠ 0 := by
    intro l hl
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hl
    exact mirrorVar_ne (hbase m hm).1
  have hne' : ∀ l ∈ cube, l.1 ≠ 0 := by
    intro l hl
    have := (hbase l hl).1
    omega
  rw [readDimacs_units n k sym _ hne] at hu
  rw [readDimacs_units n k sym _ hne']
  intro a
  cases ha : CNF.eval a (formula n k sym ++ unitsOf cube) with
  | false => rfl
  | true =>
    exfalso
    rw [CNF.eval_append, Bool.and_eq_true, eval_unitsOf] at ha
    obtain ⟨hf, hc⟩ := ha
    obtain ⟨a', hf', hP, hX⟩ := mirror_sat hn hf (hc _ h1)
    have hcube : CNF.eval a' (unitsOf (cube.map (mirrorLit n))) = true := by
      rw [eval_unitsOf]
      intro l hl
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hl
      obtain ⟨b1, b2⟩ := hbase m hm
      show a' (mirrorVar n m.1) = m.2
      rw [← hc m hm]
      unfold mirrorVar
      split
      · next hle =>
        have hg : (m.1 - 1) % n < n := Nat.mod_lt _ hpos
        have hd : (m.1 - 1) / n < orbs n := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
        rw [hX _ _ (Nat.le_add_left 1 _) hd hg]
        congr 1
        have hdm := Nat.div_add_mod (m.1 - 1) n
        unfold X
        rw [Nat.mod_mod, Nat.add_sub_cancel, Nat.mul_comm]
        omega
      · next hgt =>
        have e : m.1 = P n (m.1 - orbs n * n) := by unfold P; omega
        unfold baseVars at b2
        rw [e]
        exact hP _ (by omega) (by omega)
    have := hu a'
    rw [CNF.eval_append, hf', hcube] at this
    exact absurd this (by decide)

end CycEnc

#print axioms CycEnc.Model.mirror
#print axioms CycEnc.mirror_sat
#print axioms CycEnc.mirror_unsat
