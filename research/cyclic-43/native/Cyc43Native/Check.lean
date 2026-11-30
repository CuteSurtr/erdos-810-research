import Cyc43.GenText
import Std.Tactic.BVDecide.LRAT.Checker
import Std.Tactic.BVDecide.LRAT.Parser

/-!
# Discharging leaf verdicts by native evaluation (optional)

The LRAT checker of the Lean library (`Std.Tactic.BVDecide.LRAT.check`, proved sound there) is run on selected clauses
of a leaf formula.  The statements of this file use the standard axioms only; the batch files evaluate `accepted` with
`native_decide`, so everything built on them is "Lean with native evaluation" and not Lean-checked.
-/

set_option autoImplicit false

namespace Cyc43

open Std.Sat Std.Tactic.BVDecide

/-- The LRAT checker counts variables from 0. -/
def downC (c : CNF.Clause Nat) : CNF.Clause Nat := c.map fun l => (l.1 - 1, l.2)

theorem eval_downC (a : Nat → Bool) (c : CNF.Clause Nat) (h : PosC c) :
    CNF.Clause.eval (fun v => a (v + 1)) (downC c) = CNF.Clause.eval a c := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    have hl : l.1 - 1 + 1 = l.1 := by
      have := h l (by simp)
      omega
    have e : downC (l :: c) = (l.1 - 1, l.2) :: downC c := rfl
    rw [e, CNF.Clause.eval_cons, CNF.Clause.eval_cons, ih fun m hm => h m (by simp [hm])]
    simp only [hl]

theorem unsat_of_down (f g : CNF Nat) (hg : PosF g) (hsub : ∀ c ∈ f, c ∈ g) (h : CNF.Unsat (f.map downC)) :
    CNF.Unsat g := by
  intro a
  cases hga : CNF.eval a g with
  | false => rfl
  | true =>
    exfalso
    have hgc := (eval_eq_true_iff a g).mp hga
    have : CNF.eval (fun v => a (v + 1)) (f.map downC) = true := by
      rw [eval_eq_true_iff]
      intro c hc
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
      rw [eval_downC a d (hg d (hsub d hd))]
      exact hgc d (hsub d hd)
    rw [h] at this
    exact absurd this (by decide)

/-- The clauses of `gen` as an array. -/
def genArr : Array (CNF.Clause Nat) := gen.toArray

/-- The clauses at the given positions of `gen`, followed by the unit clauses of the cube. -/
def pick (cube : List (Literal Nat)) (positions : List Nat) : CNF Nat :=
  positions.filterMap fun i => if i < 410616 then genArr[i]? else (units cube)[i - 410616]?

theorem pick_sub (cube : List (Literal Nat)) (positions : List Nat) :
    ∀ c ∈ pick cube positions, c ∈ gen ++ units cube := by
  intro c hc
  obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hc
  split at hi
  · apply List.mem_append_left
    rw [genArr, List.getElem?_toArray] at hi
    exact List.mem_of_getElem? hi
  · apply List.mem_append_right
    exact List.mem_of_getElem? hi

theorem posF_units {cube : List (Literal Nat)} (h : cube ∈ cubes) : PosF (units cube) := by
  intro c hc l hl
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hc
  rw [List.mem_singleton.mp hl]
  exact cubes_vars cube h m hm

/-- The proof of one leaf: its number, the positions of the clauses that are used, and an LRAT derivation from them. -/
structure Evidence where
  index : Nat
  positions : String
  proof : String

/-- Leaf cube number `i`. -/
def cubeAt (i : Nat) : List (Literal Nat) := cubes.getD i []

/-- The check of one leaf. -/
def accepted (e : Evidence) : Bool :=
  LRAT.check ((LRAT.parseLRATProof e.proof.toUTF8).toOption.getD #[])
    ((pick (cubeAt e.index) ((e.positions.splitOn " ").filterMap String.toNat?)).map downC)

theorem unsat_of_accepted (e : Evidence) (hi : e.index < 3705) (h : accepted e = true) :
    CNF.Unsat (gen ++ units (cubeAt e.index)) := by
  have hmem : cubeAt e.index ∈ cubes := by
    have hlt : e.index < cubes.length := by rw [cubes_length]; exact hi
    have : cubeAt e.index = cubes[e.index] := by
      simp [cubeAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    rw [this]
    exact List.getElem_mem hlt
  apply unsat_of_down _ _ _ (pick_sub _ _) (LRAT.check_sound _ _ h)
  rw [posF_append]
  exact ⟨gen_vars, posF_units hmem⟩

/-- All leaves of a batch. -/
theorem batch_unsat (ev : List Evidence) (a n : Nat) (hidx : ev.map Evidence.index = List.range' a n) (hn : a + n ≤ 3705)
    (h : ev.all accepted = true) : ∀ i, a ≤ i → i < a + n → CNF.Unsat (gen ++ units (cubeAt i)) := by
  intro i h1 h2
  have hi : i ∈ ev.map Evidence.index := by
    rw [hidx, List.mem_range'_1]
    exact ⟨h1, h2⟩
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hi
  exact unsat_of_accepted e (by omega) (List.all_eq_true.mp h e he)

/-- The leaf verdicts from the single leaves. -/
theorem verdicts_of_all (h : ∀ i, i < 3705 → CNF.Unsat (gen ++ units (cubeAt i))) :
    ∀ cube ∈ cubes, CNF.Unsat (readDimacs (genLeafText cube)) := by
  intro cube hc
  rw [readDimacs_genLeafText cube hc]
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
  have e : cubeAt i = cubes[i] := by
    simp [cubeAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rw [← e]
  exact h i (by rw [cubes_length] at hi; exact hi)

end Cyc43

#print axioms Cyc43.unsat_of_accepted
#print axioms Cyc43.batch_unsat
#print axioms Cyc43.verdicts_of_all
