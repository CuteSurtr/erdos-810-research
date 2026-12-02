import CycEncGraph.Results

/-!
# A cyclic rainbow colouring with 430 edges on 43 vertices

Ten orbits (differences 3, 5, 7, 11, 12, 14, 15, 16, 17, 20) with explicit offsets.  Everything is checked by evaluation
in the kernel.
-/

set_option autoImplicit false

namespace CycEnc

namespace Lower43

open Finset

/-- The offsets of the orbits `0 .. 21`; 43 means that the orbit is absent. -/
def offs43 : List Nat :=
  [43, 43, 43, 22, 43, 14, 43, 39, 43, 43, 43, 29, 33, 43, 41, 38, 20, 17, 43, 43, 28, 43]

/-- The offset of an orbit. -/
def offAt (d : Nat) : Nat := offs43.getD d 43

/-- The difference of the pair `v, w`. -/
def diff (v w : Nat) : Nat := (w + 43 - v) % 43

/-- The orbit of the pair `v, w` (the smaller of the two differences). -/
def orb (v w : Nat) : Nat := if diff v w ≤ 21 then diff v w else 43 - diff v w

/-- The vertex from which the pair `v, w` is the edge `{i, i + orbit}`. -/
def bas (v w : Nat) : Nat := if diff v w ≤ 21 then v else w

theorem natBeq_false {x y : Nat} : (Nat.beq x y = false) ↔ x ≠ y := by
  constructor
  · exact Nat.ne_of_beq_eq_false
  · intro h
    cases e : Nat.beq x y with
    | false => rfl
    | true => exact absurd (Nat.eq_of_beq_eq_true e) h

/-- Adjacency of two vertices `0 .. 42`. -/
def adjN (u v : Nat) : Bool := Nat.ble (offAt (orb u v)) 42

/-- Colour of a pair of vertices `0 .. 42`. -/
def colN (u v : Nat) : Nat := (bas u v + offAt (orb u v)) % 43

theorem adjN_symm : ∀ u : Fin 43, ∀ v : Fin 43, adjN u.1 v.1 = adjN v.1 u.1 := by decide +kernel

theorem adjN_self : ∀ u : Fin 43, adjN u.1 u.1 = false := by decide +kernel

theorem colN_symm : ∀ u : Fin 43, ∀ v : Fin 43, colN u.1 v.1 = colN v.1 u.1 := by decide +kernel

/-- The ten-orbit graph. -/
def graph430 : SimpleGraph (ZMod 43) where
  Adj u v := adjN u.val v.val = true
  symm u v h := (adjN_symm v u).trans h
  loopless v h := Bool.false_ne_true ((adjN_self v).symm.trans h)

/-- Its colouring. -/
def col430 : Sym2 (ZMod 43) → ZMod 43 :=
  Sym2.lift ⟨fun u v => (colN u.val v.val : ZMod 43), fun u v => congrArg Nat.cast (colN_symm u v)⟩

theorem col430_mk (u v : ZMod 43) : col430 s(u, v) = (colN u.val v.val : ZMod 43) := rfl

theorem rotN : ∀ u : Fin 43, ∀ v : Fin 43, adjN u.1 v.1 = true →
    adjN ((u.1 + 1) % 43) ((v.1 + 1) % 43) = true ∧
    colN ((u.1 + 1) % 43) ((v.1 + 1) % 43) = (colN u.1 v.1 + 1) % 43 := by decide +kernel

theorem val_add_one (u : ZMod 43) : (u + 1).val = (u.val + 1) % 43 := by
  rw [ZMod.val_add]
  rfl

/-- The four-cycles through the vertex 0. -/
def cyclesOK : Bool :=
  (List.range 43).all fun x => !adjN 0 x || (List.range 43).all fun y =>
    !(adjN x y && !Nat.beq y 0) || (List.range 43).all fun z =>
      !(adjN y z && (adjN z 0 && !Nat.beq x z)) ||
        (!Nat.beq (colN 0 x) (colN x y) && !Nat.beq (colN 0 x) (colN y z) && !Nat.beq (colN 0 x) (colN z 0) &&
          !Nat.beq (colN x y) (colN y z) && !Nat.beq (colN x y) (colN z 0) && !Nat.beq (colN y z) (colN z 0))

theorem cyclesOK_true : cyclesOK = true := by decide +kernel

theorem colN_lt (u v : Nat) : colN u v < 43 := Nat.mod_lt _ (by decide)

theorem cycle_zero {x y z : Nat} (hx : x < 43) (hy : y < 43) (hz : z < 43) (h1 : adjN 0 x = true)
    (h2 : adjN x y = true) (h3 : adjN y z = true) (h4 : adjN z 0 = true) (hy0 : y ≠ 0) (hxz : x ≠ z) :
    colN 0 x ≠ colN x y ∧ colN 0 x ≠ colN y z ∧ colN 0 x ≠ colN z 0 ∧ colN x y ≠ colN y z ∧ colN x y ≠ colN z 0 ∧
      colN y z ≠ colN z 0 := by
  have h := List.all_eq_true.mp cyclesOK_true x (List.mem_range.mpr hx)
  rw [h1, Bool.not_true, Bool.false_or] at h
  have h := List.all_eq_true.mp h y (List.mem_range.mpr hy)
  rw [h2, natBeq_false.mpr hy0, Bool.not_false, Bool.and_true, Bool.not_true, Bool.false_or] at h
  have h := List.all_eq_true.mp h z (List.mem_range.mpr hz)
  rw [h3, h4, natBeq_false.mpr hxz, Bool.not_false, Bool.and_true, Bool.and_true, Bool.not_true, Bool.false_or] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', natBeq_false] at h
  obtain ⟨⟨⟨⟨⟨a, b⟩, d⟩, e⟩, f⟩, g⟩ := h
  exact ⟨a, b, d, e, f, g⟩

theorem cast_inj_lt {a b : Nat} (ha : a < 43) (hb : b < 43) (h : (a : ZMod 43) = b) : a = b := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h
  exact h

theorem rot430 (u v : ZMod 43) (h : graph430.Adj u v) : graph430.Adj (u + 1) (v + 1) := by
  show adjN (u + 1).val (v + 1).val = true
  rw [val_add_one, val_add_one]
  exact (rotN u v h).1

theorem colrot430 (u v : ZMod 43) (h : graph430.Adj u v) :
    col430 s(u + 1, v + 1) = col430 s(u, v) + 1 := by
  rw [col430_mk, col430_mk, val_add_one, val_add_one]
  have := (rotN u v h).2
  have e : ((colN ((u.val + 1) % 43) ((v.val + 1) % 43) : ℕ) : ZMod 43) = ((colN u.val v.val + 1) % 43 : ℕ) :=
    congrArg Nat.cast this
  rw [e, ZMod.natCast_mod]
  push_cast
  rfl

theorem rot430_nat (n : ℕ) {u v : ZMod 43} (h : graph430.Adj u v) :
    graph430.Adj (u + n) (v + n) ∧ col430 s(u + n, v + n) = col430 s(u, v) + n := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have h1 := rot430 _ _ ih.1
    have h2 := colrot430 _ _ ih.1
    push_cast
    rw [← add_assoc, ← add_assoc, ← add_assoc]
    exact ⟨h1, by rw [h2, ih.2]⟩

theorem rot430_add (t : ZMod 43) {u v : ZMod 43} (h : graph430.Adj u v) :
    graph430.Adj (u + t) (v + t) ∧ col430 s(u + t, v + t) = col430 s(u, v) + t := by
  have := rot430_nat t.val h
  rwa [ZMod.natCast_zmod_val] at this

theorem rainbow_zero (x y z : ZMod 43) (h1 : graph430.Adj 0 x) (h2 : graph430.Adj x y) (h3 : graph430.Adj y z)
    (h4 : graph430.Adj z 0) (hy : (0 : ZMod 43) ≠ y) (hxz : x ≠ z) :
    [col430 s(0, x), col430 s(x, y), col430 s(y, z), col430 s(z, 0)].Nodup := by
  have hy0 : y.val ≠ 0 := fun e => hy ((ZMod.val_eq_zero y).mp e).symm
  have hxz' : x.val ≠ z.val := fun e => hxz (ZMod.val_injective 43 e)
  have key := cycle_zero (ZMod.val_lt x) (ZMod.val_lt y) (ZMod.val_lt z) h1 h2 h3 h4 hy0 hxz'
  have ne : ∀ {a b : Nat}, a < 43 → b < 43 → a ≠ b → (a : ZMod 43) ≠ b := fun ha hb hab e => hab (cast_inj_lt ha hb e)
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := key
  have z0 : (0 : ZMod 43).val = 0 := rfl
  simp only [col430_mk, z0, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
    not_false_eq_true]
  exact ⟨⟨ne (colN_lt _ _) (colN_lt _ _) k1, ne (colN_lt _ _) (colN_lt _ _) k2, ne (colN_lt _ _) (colN_lt _ _) k3⟩,
    ⟨ne (colN_lt _ _) (colN_lt _ _) k4, ne (colN_lt _ _) (colN_lt _ _) k5⟩, ne (colN_lt _ _) (colN_lt _ _) k6⟩

/-- The ten-orbit graph with its colouring is a cyclic rainbow colouring. -/
theorem isCyclicRainbow430 : IsCyclicRainbow graph430 col430 := by
  refine ⟨rot430, colrot430, ?_⟩
  intro w x y z h1 h2 h3 h4 hwy hxz
  have t1 := rot430_add (-w) h1
  have t2 := rot430_add (-w) h2
  have t3 := rot430_add (-w) h3
  have t4 := rot430_add (-w) h4
  rw [add_neg_cancel] at t1 t4
  have hn := rainbow_zero (x + -w) (y + -w) (z + -w) t1.1 t2.1 t3.1 t4.1
    (fun e => hwy (by
      have e' : y = w := by linear_combination -e
      exact e'.symm)) (fun e => hxz (add_right_cancel e))
  rw [t1.2, t2.2, t3.2, t4.2] at hn
  have := List.Nodup.of_map (fun a : ZMod 43 => a + -w)
    (l := [col430 s(w, x), col430 s(x, y), col430 s(y, z), col430 s(z, w)]) hn
  exact this

theorem card_orbits : ((Finset.range (orbs 43)).filter fun d => pres graph430 (d + 1) = true).card = 10 := by
  have e : ∀ d, d < 21 → (pres graph430 (d + 1) = true ↔ adjN 0 (d + 1) = true) := by
    intro d hd
    rw [pres_true]
    show adjN (0 : ZMod 43).val ((d + 1 : ℕ) : ZMod 43).val = true ↔ _
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    exact Iff.rfl
  have h21 : orbs 43 = 21 := by decide
  rw [h21, Finset.filter_congr fun d hd => e d (Finset.mem_range.mp hd)]
  decide +kernel

/-- **Lower bound.**  The ten-orbit graph has 430 edges. -/
theorem edges430 : graph430.edgeSet.ncard = 430 := by
  have h := isCyclicRainbow430.edges
  rw [card_orbits] at h
  exact h

end Lower43

open Std.Sat

/-- **The cyclic optimum at 43 vertices, modulo one verdict**: if the base formula (SHA-256 67c8465b...) is unsatisfiable,
then 430 is the largest number of edges of a cyclic rainbow colouring on 43 vertices. -/
theorem cyclic_43_optimum (hu : CNF.Unsat (readDimacs (text 43 11 3))) :
    IsGreatest {e : ℕ | ∃ (G : SimpleGraph (ZMod 43)) (c : Sym2 (ZMod 43) → ZMod 43),
      IsCyclicRainbow G c ∧ G.edgeSet.ncard = e} 430 := by
  constructor
  · exact ⟨Lower43.graph430, Lower43.col430, Lower43.isCyclicRainbow430, Lower43.edges430⟩
  · rintro e ⟨G, c, h, rfl⟩
    exact cyclic_43 hu G c h

/-- The same, modulo the 3,705 leaf verdicts. -/
theorem cyclic_43_optimum_of_leaves (leaf : ∀ c ∈ cubes43, CNF.Unsat (readDimacs (textWith 43 11 3 (unitsOf c)))) :
    IsGreatest {e : ℕ | ∃ (G : SimpleGraph (ZMod 43)) (c : Sym2 (ZMod 43) → ZMod 43),
      IsCyclicRainbow G c ∧ G.edgeSet.ncard = e} 430 :=
  cyclic_43_optimum (unsat_43_of_leaves leaf)

end CycEnc

#print axioms CycEnc.Lower43.isCyclicRainbow430
#print axioms CycEnc.Lower43.edges430
#print axioms CycEnc.cyclic_43_optimum
#print axioms CycEnc.cyclic_43_optimum_of_leaves
