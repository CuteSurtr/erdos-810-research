import MatrixCertificate
import Mathlib.Tactic.Eval

/-! # Cyclic rainbow four-cycle constructions from `bruteforce/results/CYC/C4/solutions.json` -/

namespace Erdos810.CyclicOrbitCertificate
open MatrixCertificate Fin.NatCast

/-- The orbit `(d, g)` gives `{i, i+d}` the colour `i+g`, modulo `n`.
Packed matrix entries start at one, with zero reserved for a missing edge. -/
private def orbitRows (n width : ℕ) (orbits : List (ℕ × ℕ)) : Array ℕ :=
  (List.range n).foldl (init := Array.replicate n 0) fun rows i ↦
    orbits.foldl (init := rows) fun current (d, g) ↦
      let j := (i + d) % n
      let entry := ((i + g) % n + 1) <<< (width * max i j)
      current.modify (min i j) (· ||| entry)

variable {n : ℕ} [NeZero n] (rows : Array ℕ) (width : ℕ)

private def rainbowAt (a : Fin n) : Prop :=
  ∀ b c d : Fin n, (graph n rows width).Adj a b → (graph n rows width).Adj b c →
    (graph n rows width).Adj c d → (graph n rows width).Adj d a → a ≠ c → b ≠ d →
    [label rows width a b, label rows width b c, label rows width c d, label rows width d a].Nodup

private theorem rainbowAt_of_rowOK (a : Fin n) (h : rowOK rows width a = true) :
    rainbowAt rows width a := by
  intro b c d hab hbc hcd hda hac hbd
  simp only [rowOK, List.all_eq_true, List.mem_finRange, forall_true_left] at h
  have pair := h c
  rw [beq_eq_false_iff_ne.mpr hac, Bool.false_or] at pair
  have hb : b ∈ common rows width a c := by simp [common, hab, hbc]
  have hd : d ∈ common rows width a c := by simp [common, hda.symm, hcd.symm]
  simp only [List.all_eq_true] at pair
  simpa only [beq_eq_false_iff_ne.mpr hbd, Bool.false_or, decide_eq_true_eq] using pair b hb d hd

/-- Translating a present edge by one translates its colour by one as well. -/
private def shiftPreserves (a b : Fin n) : Prop :=
  ((graph n rows width).Adj (a + 1) (b + 1) ↔ (graph n rows width).Adj a b) ∧
    ((graph n rows width).Adj a b → label rows width (a + 1) (b + 1) = label rows width a b + 1)

private instance (a b : Fin n) : Decidable (shiftPreserves rows width a b) := by
  unfold shiftPreserves
  infer_instance

private theorem rainbowAt_succ (shift : ∀ a b : Fin n, shiftPreserves rows width a b)
    (a : Fin n) (h : rainbowAt rows width a) : rainbowAt rows width (a + 1) := by
  intro b c d
  obtain ⟨b, rfl⟩ := (Equiv.addRight (1 : Fin n)).surjective b
  obtain ⟨c, rfl⟩ := (Equiv.addRight (1 : Fin n)).surjective c
  obtain ⟨d, rfl⟩ := (Equiv.addRight (1 : Fin n)).surjective d
  intro hab hbc hcd hda hac hbd
  have ab := (shift a b).1.mp hab
  have bc := (shift b c).1.mp hbc
  have cd := (shift c d).1.mp hcd
  have da := (shift d a).1.mp hda
  have distinct := h b c d ab bc cd da (fun eq ↦ hac (congrArg (· + 1) eq))
    (fun eq ↦ hbd (congrArg (· + 1) eq))
  change [label rows width (a + 1) (b + 1), label rows width (b + 1) (c + 1),
      label rows width (c + 1) (d + 1), label rows width (d + 1) (a + 1)].Nodup
  rw [(shift a b).2 ab, (shift b c).2 bc, (shift c d).2 cd, (shift d a).2 da]
  exact distinct.map (add_left_injective (1 : Fin n))

/-- One checked row suffices because rotation by one generates the whole vertex set. -/
private theorem lower_bound_of_shift {m : ℕ} (count : edges n rows width = m)
    (shift : ∀ a b : Fin n, shiftPreserves rows width a b) (zero : rowOK rows width (0 : Fin n) = true) :
    m ≤ maxRainbowC4Edges n := by
  have all (i : ℕ) : rainbowAt rows width (i : Fin n) := by
    induction i with
    | zero => exact rainbowAt_of_rowOK _ _ _ zero
    | succ i ih => simpa only [Nat.cast_succ] using rainbowAt_succ _ _ shift _ ih
  apply le_maxRainbowC4Edges_iff.mpr
  unfold edges at count
  rw [length_filter_orderedPairsList] at count
  refine ⟨graph n rows width, count.ge, coloring rows width,
    SimpleGraph.EdgeLabeling.isRainbowFor_cycleGraph_four_iff.mpr ?_⟩
  intro a
  simpa only [Fin.natCast_eq_mk a.isLt] using all a.val

-- Reflect each orbit list to a packed matrix once. The kernel checks the packing,
-- the exact edge count, the rotation law and every four-cycle through vertex zero.
local macro "certify_orbits " n:num ", " width:num ", " orbits:term : tactic =>
  `(tactic| (
    let packed : Array ℕ := eval% orbitRows $n $width $orbits
    have eq : orbitRows $n $width $orbits = packed := by decide +kernel
    apply lower_bound_of_shift (orbitRows $n $width $orbits) $width <;> rw [eq]
    · decide +kernel
    · intro a
      fin_cases a <;> decide +kernel
    · decide +kernel))

set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem lower_bound_42 : 420 ≤ maxRainbowC4Edges 42 := by
  certify_orbits 42, 6,
    [(3, 0), (4, 15), (8, 38), (10, 13), (11, 33), (12, 36), (13, 29), (14, 32), (17, 6),
     (20, 12)]

theorem lower_bound_53 : 689 ≤ maxRainbowC4Edges 53 := by
  certify_orbits 53, 6,
    [(1, 0), (4, 11), (6, 37), (7, 50), (9, 23), (10, 51), (11, 49), (13, 15), (15, 44),
    (16, 32), (17, 21), (24, 42), (25, 19)]

theorem lower_bound_56 : 728 ≤ maxRainbowC4Edges 56 := by
  certify_orbits 56, 6,
    [(1, 0), (2, 48), (3, 40), (5, 33), (6, 20), (7, 16), (8, 29), (13, 10), (16, 4),
    (17, 43), (21, 39), (23, 25), (24, 30)]

theorem lower_bound_63 : 819 ≤ maxRainbowC4Edges 63 := by
  certify_orbits 63, 6,
    [(1, 0), (2, 45), (4, 59), (5, 37), (8, 30), (9, 12), (13, 29), (14, 56), (19, 25),
    (20, 8), (27, 41), (28, 18), (30, 21)]

theorem lower_bound_74 : 1110 ≤ maxRainbowC4Edges 74 := by
  certify_orbits 74, 7,
    [(8, 0), (12, 18), (14, 25), (15, 34), (17, 41), (20, 30), (21, 23), (25, 16), (26, 69),
    (27, 5), (28, 14), (29, 1), (30, 37), (31, 59), (35, 56)]

theorem lower_bound_85 : 1445 ≤ maxRainbowC4Edges 85 := by
  certify_orbits 85, 7,
    [(1, 0), (2, 19), (3, 49), (4, 36), (5, 74), (6, 63), (7, 30), (8, 45), (10, 16),
    (19, 58), (20, 10), (25, 53), (32, 40), (36, 2), (39, 34), (40, 22), (42, 11)]

theorem lower_bound_88 : 1496 ≤ maxRainbowC4Edges 88 := by
  certify_orbits 88, 7,
    [(1, 0), (2, 12), (4, 63), (7, 15), (9, 52), (10, 68), (14, 20), (16, 54), (18, 74),
    (19, 72), (22, 1), (23, 16), (24, 47), (25, 39), (26, 44), (35, 66), (39, 50)]

theorem lower_bound_95 : 1710 ≤ maxRainbowC4Edges 95 := by
  certify_orbits 95, 7,
    [(1, 0), (2, 42), (3, 10), (6, 88), (8, 66), (9, 32), (11, 79), (17, 3), (22, 28),
    (25, 62), (27, 18), (28, 61), (32, 56), (35, 14), (36, 55), (41, 76), (43, 72), (45, 93)]

#assert_no_sorry lower_bound_42
#assert_no_sorry lower_bound_53
#assert_no_sorry lower_bound_56
#assert_no_sorry lower_bound_63
#assert_no_sorry lower_bound_74
#assert_no_sorry lower_bound_85
#assert_no_sorry lower_bound_88
#assert_no_sorry lower_bound_95

end Erdos810.CyclicOrbitCertificate
