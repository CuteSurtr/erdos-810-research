import CycEnc.Count
import CycEnc.Walks

/-!
# Explicit colourings

`witnessOK n k w` checks a list `w` of orbits with offsets: it runs over the closed walks of four steps from 0 that use the
orbits of the list.  `model_of_witness` says that a checked list is a colouring in orbit form with at least `k` orbits.
-/

set_option autoImplicit false

namespace CycEnc

/-- The offset that belongs to a difference in the list. -/
def entry : List (Nat × Nat) → Nat → Option Nat
  | [], _ => none
  | q :: w, d => match Nat.beq q.1 d with
    | true => some q.2
    | false => entry w d

/-- Presence of an orbit in the list. -/
def presIn (w : List (Nat × Nat)) (d : Nat) : Bool := (entry w d).isSome

/-- The offset of an orbit in the list. -/
def offIn (n : Nat) (w : List (Nat × Nat)) (d : Nat) : Nat := ((entry w d).getD 0) % n

/-- The step by `a` from the vertex `v` along an orbit of the list has the colour `v + moveShift a`. -/
def moveShift (n : Nat) (w : List (Nat × Nat)) (a : Nat) : Option Nat :=
  match Nat.ble a (orbs n) with
  | true => entry w a
  | false => match entry w (n - a) with
    | none => none
    | some g => some (g + a)

/-- The steps along the orbits of the list. -/
def steps (n : Nat) (w : List (Nat × Nat)) : List Nat := w.map (fun q => q.1) ++ w.map (fun q => n - q.1)

/-- Four numbers are pairwise different. -/
def dist4 (a b c d : Nat) : Bool :=
  !Nat.beq a b && (!Nat.beq a c && (!Nat.beq a d && (!Nat.beq b c && (!Nat.beq b d && !Nat.beq c d))))

/-- The last two steps of a closed walk that has come to `v2` by the step `a1` (colour `c1`) and a second step (colour
`c2`). -/
def lastOK (n : Nat) (w : List (Nat × Nat)) (a1 c1 v2 c2 a3 : Nat) : Bool :=
  Nat.beq ((v2 + a3) % n) a1 || match moveShift n w ((n - (v2 + a3) % n) % n) with
    | none => true
    | some s4 => match moveShift n w a3 with
      | none => true
      | some s3 => dist4 c1 c2 ((v2 + s3) % n) (((v2 + a3) % n + s4) % n)

/-- All closed walks of four steps from 0. -/
def cyclesOK (n : Nat) (w : List (Nat × Nat)) : Bool :=
  (steps n w).all fun a1 => match moveShift n w a1 with
    | none => true
    | some s1 => (steps n w).all fun a2 => Nat.beq ((a1 + a2) % n) 0 || match moveShift n w a2 with
      | none => true
      | some s2 => (steps n w).all fun a3 => lastOK n w a1 (s1 % n) ((a1 + a2) % n) ((a1 + s2) % n) a3

/-- The check of a list of orbits with offsets: at least `k` orbits, all four-cycles rainbow. -/
def witnessOK (n k : Nat) (w : List (Nat × Nat)) : Bool :=
  Nat.ble (absent (presIn w) (orbs n) + k) (orbs n) && cyclesOK n w

/-! ## What the check means -/

theorem entry_mem {w : List (Nat × Nat)} {d g : Nat} (h : entry w d = some g) : d ∈ w.map fun q => q.1 := by
  induction w with
  | nil => exact absurd h (by simp [entry])
  | cons q w ih =>
    rw [entry] at h
    cases e : Nat.beq q.1 d with
    | true => simp [Nat.eq_of_beq_eq_true e]
    | false =>
      rw [e] at h
      simp [ih h]

/-- A step of the encoder along an orbit of the list is a step of the check. -/
theorem step_move {n v v' : Nat} {w : List (Nat × Nat)} {s : Nat × Nat} (hv : v < n) (hv' : v' < n)
    (hs : step n v v' = some s) (hp : presIn w s.1 = true) :
    ∃ a sh, a ∈ steps n w ∧ a < n ∧ (v + a) % n = v' ∧ moveShift n w a = some sh ∧
      (v + sh) % n = (s.2 + offIn n w s.1) % n := by
  have hn : 0 < n := by omega
  have hlt : (v' + n - v) % n < n := Nat.mod_lt _ hn
  have hva : (v + (v' + n - v) % n) % n = v' := by
    rw [Nat.add_mod_mod, show v + (v' + n - v) = v' + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hv']
  refine ⟨(v' + n - v) % n, ?_⟩
  simp only [step] at hs
  generalize (v' + n - v) % n = a at hs hlt hva ⊢
  split at hs
  · next hc =>
    obtain rfl := Option.some.inj hs
    cases he : entry w a with
    | none => simp [presIn, he] at hp
    | some g =>
      refine ⟨g, List.mem_append_left _ (entry_mem he), hlt, hva, ?_, ?_⟩
      · rw [moveShift, Nat.ble_eq_true_of_le hc.2]
        exact he
      · show (v + g) % n = (v + offIn n w a) % n
        rw [offIn, he, Option.getD_some, Nat.add_mod_mod]
  · next hc =>
    split at hs
    · next hc2 =>
      obtain rfl := Option.some.inj hs
      have ha : orbs n < a := by
        have := two_orbs_lt hn
        omega
      have hble : Nat.ble a (orbs n) = false := by
        cases e : Nat.ble a (orbs n) with
        | false => rfl
        | true => exact absurd (Nat.le_of_ble_eq_true e) (by omega)
      cases he : entry w (n - a) with
      | none => simp [presIn, he] at hp
      | some g =>
        refine ⟨g + a, List.mem_append_right _ ?_, hlt, hva, ?_, ?_⟩
        · have := entry_mem he
          obtain ⟨q, hq, e⟩ := List.mem_map.mp this
          exact List.mem_map.mpr ⟨q, hq, by omega⟩
        · rw [moveShift, hble]
          simp only [he]
        · show (v + (g + a)) % n = (v' + offIn n w (n - a)) % n
          rw [offIn, he, Option.getD_some, Nat.add_mod_mod, ← hva, Nat.mod_add_mod]
          congr 1
          omega
    · exact absurd hs (by simp)

theorem dist4_spec {a b c d : Nat} (h : dist4 a b c d = true) :
    (a ≠ b ∧ a ≠ c ∧ a ≠ d) ∧ (b ≠ c ∧ b ≠ d) ∧ c ≠ d := by
  have key : ∀ x y : Nat, Nat.beq x y = false → x ≠ y := fun x y h => Nat.ne_of_beq_eq_false h
  simp only [dist4, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨⟨key _ _ h1, key _ _ h2, key _ _ h3⟩, ⟨key _ _ h4, key _ _ h5⟩, key _ _ h6⟩

/-- Different colours, in terms of offsets. -/
theorem diff_ne_nat {n i j f g : Nat} (hi : i < n) (h : (i + f) % n ≠ (j + g) % n) : f ≠ (g + (j + n - i) % n) % n := by
  intro e
  apply h
  rw [e, Nat.add_mod_mod, Nat.add_comm i, Nat.add_assoc, Nat.add_comm g, Nat.add_assoc, Nat.mod_add_mod]
  rw [show j + n - i + (i + g) = j + g + n by omega, Nat.add_mod_right]

/-- The colours of a four-cycle whose orbits are in the list are different. -/
theorem cyclesOK_spec {n : Nat} {w : List (Nat × Nat)} (h : cyclesOK n w = true) {v1 v2 v3 : Nat}
    {s0 s1 s2 s3 : Nat × Nat} (l1 : v1 < n) (l2 : v2 < n) (l3 : v3 < n) (z2 : v2 ≠ 0) (n31 : v3 ≠ v1)
    (e0 : step n 0 v1 = some s0) (e1 : step n v1 v2 = some s1) (e2 : step n v2 v3 = some s2)
    (e3 : step n v3 0 = some s3) (p0 : presIn w s0.1 = true) (p1 : presIn w s1.1 = true) (p2 : presIn w s2.1 = true)
    (p3 : presIn w s3.1 = true) :
    let c := fun s : Nat × Nat => (s.2 + offIn n w s.1) % n
    (c s0 ≠ c s1 ∧ c s0 ≠ c s2 ∧ c s0 ≠ c s3) ∧ (c s1 ≠ c s2 ∧ c s1 ≠ c s3) ∧ c s2 ≠ c s3 := by
  have hn : 0 < n := by omega
  obtain ⟨a1, t1, m1, b1, w1, q1, k1⟩ := step_move hn l1 e0 p0
  obtain ⟨a2, t2, m2, b2, w2, q2, k2⟩ := step_move l1 l2 e1 p1
  obtain ⟨a3, t3, m3, b3, w3, q3, k3⟩ := step_move l2 l3 e2 p2
  obtain ⟨a4, t4, m4, b4, w4, q4, k4⟩ := step_move l3 hn e3 p3
  rw [Nat.zero_add, Nat.mod_eq_of_lt b1] at w1
  subst w1
  have h1 := List.all_eq_true.mp h a1 m1
  simp only [q1] at h1
  have h2 := List.all_eq_true.mp h1 a2 m2
  have g2 : Nat.beq ((a1 + a2) % n) 0 = false := by
    cases e : Nat.beq ((a1 + a2) % n) 0 with
    | false => rfl
    | true => exact absurd (w2.symm.trans (Nat.eq_of_beq_eq_true e)) z2
  simp only [g2, Bool.false_or, q2] at h2
  have h3 := List.all_eq_true.mp h2 a3 m3
  have g3 : Nat.beq v3 a1 = false := by
    cases e : Nat.beq v3 a1 with
    | false => rfl
    | true => exact absurd (Nat.eq_of_beq_eq_true e) n31
  have g4 : (n - v3) % n = a4 := by
    have h4 := Nat.div_add_mod (v3 + a4) n
    rw [w4] at h4
    generalize (v3 + a4) / n = q at h4
    have hq : q = 0 ∨ q = 1 ∨ 2 ≤ q := by omega
    rcases hq with rfl | rfl | hq
    · have : v3 = 0 ∧ a4 = 0 := by omega
      rw [this.1, this.2, Nat.sub_zero, Nat.mod_self]
    · rw [show n - v3 = a4 by omega, Nat.mod_eq_of_lt b4]
    · have : n * 2 ≤ n * q := Nat.mul_le_mul_left n hq
      omega
  simp only [lastOK, w2, w3, g3, Bool.false_or, g4, q4, q3] at h3
  have hd := dist4_spec h3
  rw [Nat.zero_add] at k1
  simp only [← k1, ← k2, ← k3, ← k4]
  exact hd

/-- **A checked list is a colouring in orbit form.** -/
theorem model_of_witness {n k : Nat} {w : List (Nat × Nat)} (hn : 0 < n) (h : witnessOK n k w = true) :
    Nonempty (Model n k 0) := by
  simp only [witnessOK, Bool.and_eq_true] at h
  refine ⟨⟨presIn w, offIn n w, fun d => Nat.mod_lt _ hn, ?_, Nat.le_of_ble_eq_true h.1, fun h => absurd h (by decide),
    fun h => absurd h (by decide)⟩⟩
  intro q hq ha hb ho1 ho2
  obtain ⟨v1, v2, v3, s0, s1, s2, s3, l1, l2, l3, z1, z2, z3, n21, n31, n32, e0, e1, e2, e3, hk⟩ := mem_rawKeys hq
  obtain ⟨a0, b0, d0⟩ := step_range hn l1 e0
  obtain ⟨a1, b1, d1⟩ := step_range l1 l2 e1
  obtain ⟨a2, b2, d2⟩ := step_range l2 l3 e2
  obtain ⟨a3, b3, d3⟩ := step_range l3 hn e3
  have main := fun p0 p1 p2 p3 => cyclesOK_spec h.2 l1 l2 l3 z2 n31 e0 e1 e2 e3 p0 p1 p2 p3
  have pair : ∀ (s t : Nat × Nat) (x y : Nat), 1 ≤ x → 1 ≤ y → s.2 < n → t.2 < n → q ∈ pairKey n s t x y →
      (presIn w s.1 = true → presIn w t.1 = true → presIn w x = true → presIn w y = true →
        (s.2 + offIn n w s.1) % n ≠ (t.2 + offIn n w t.1) % n) → offIn n w q.da ≠ (offIn n w q.db + q.dl) % n := by
    intro s t x y hx hy hs ht hm hne
    rcases pairKey_spec hm with rfl | rfl
    · obtain ⟨g1, g2, g3, g4⟩ := mkKey_present hx hy ha hb ho1 ho2
      exact diff_ne_nat hs (hne g1 g2 g3 g4)
    · obtain ⟨g1, g2, g3, g4⟩ := mkKey_present hx hy ha hb ho1 ho2
      exact diff_ne_nat ht (hne g2 g1 g3 g4).symm
  simp only [walkKeys, List.mem_append] at hk
  rcases hk with hk | hk | hk | hk | hk | hk
  · exact pair _ _ _ _ a2 a3 d0 d1 hk fun p0 p1 p2 p3 => (main p0 p1 p2 p3).1.1
  · exact pair _ _ _ _ a1 a3 d0 d2 hk fun p0 p2 p1 p3 => (main p0 p1 p2 p3).1.2.1
  · exact pair _ _ _ _ a1 a2 d0 d3 hk fun p0 p3 p1 p2 => (main p0 p1 p2 p3).1.2.2
  · exact pair _ _ _ _ a0 a3 d1 d2 hk fun p1 p2 p0 p3 => (main p0 p1 p2 p3).2.1.1
  · exact pair _ _ _ _ a0 a2 d1 d3 hk fun p1 p3 p0 p2 => (main p0 p1 p2 p3).2.1.2
  · exact pair _ _ _ _ a0 a1 d2 d3 hk fun p2 p3 p0 p1 => (main p0 p1 p2 p3).2.2

end CycEnc

#print axioms CycEnc.model_of_witness
