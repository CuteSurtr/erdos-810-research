import MatrixCertificate

/-! # Checking pairs of edges within each color class

A repeated color on a four-cycle occurs on two adjacent or two opposite edges.
For adjacent edges the outer vertices may share only the middle vertex. For
opposite edges the other two edges of the cycle cannot both be present. -/

namespace Erdos810.ColorClassGraphCertificate
open MatrixCertificate SimpleGraph

private def mask (masks : Array ℕ) (u : ℕ) : ℕ := masks.getD u 0

/-- The supplied class lists both orientations of every edge of its color.
The adjacency masks must contain all actual neighbors. -/
def rowOK {n : ℕ} [NeZero n] (rows masks : Array ℕ)
    (classes : Array (List (ℕ × ℕ))) (width : ℕ) (a : Fin n) : Bool :=
  (List.finRange n).all fun b ↦
    !decide ((graph n rows width).Adj a b) ||
      ((mask masks a.val).testBit b.val &&
        (classes.getD (label rows width a b).val []).contains (a.val, b.val))

private def pairOK (masks : Array ℕ) (p q : ℕ × ℕ) : Bool :=
  (if p.2 == q.1 && p.1 != q.2 then
    (mask masks p.1 &&& mask masks q.2) == 2^p.2 else true) &&
  (p.1 == q.1 || p.2 == q.2 ||
    !((mask masks p.2).testBit q.1 && (mask masks q.2).testBit p.1))

/-- Check every ordered pair of same-colored directed edges. -/
def classOK (masks : Array ℕ) (es : List (ℕ × ℕ)) : Bool :=
  es.all fun p ↦ es.all fun q ↦ pairOK masks p q

variable {n : ℕ} [NeZero n] {rows masks : Array ℕ} {classes : Array (List (ℕ × ℕ))}
    {width : ℕ}

private theorem cover_edge (cover : ∀ a : Fin n, rowOK rows masks classes width a = true)
    {a b : Fin n} (hab : (graph n rows width).Adj a b) :
    (mask masks a.val).testBit b.val = true ∧
      (a.val, b.val) ∈ classes.getD (label rows width a b).val [] := by
  have row := cover a
  simp only [rowOK, List.all_eq_true, List.mem_finRange, forall_true_left] at row
  simpa [hab] using row b

private theorem same_color (cover : ∀ a : Fin n, rowOK rows masks classes width a = true)
    (clean : ∀ k : Fin n, classOK masks (classes.getD k.val []) = true)
    {a b c d : Fin n} (hab : (graph n rows width).Adj a b) (hcd : (graph n rows width).Adj c d)
    (h : label rows width a b = label rows width c d) :
    pairOK masks (a.val, b.val) (c.val, d.val) = true := by
  have left := (cover_edge cover hab).2
  rw [h] at left
  have cls := clean (label rows width c d)
  simp only [classOK, List.all_eq_true] at cls
  exact cls _ left _ (cover_edge cover hcd).2

private theorem adjacent_ne (cover : ∀ a : Fin n, rowOK rows masks classes width a = true)
    (clean : ∀ k : Fin n, classOK masks (classes.getD k.val []) = true)
    {a b c d : Fin n} (hab : (graph n rows width).Adj a b) (hbc : (graph n rows width).Adj b c)
    (hcd : (graph n rows width).Adj c d) (hda : (graph n rows width).Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) : label rows width a b ≠ label rows width b c := by
  intro eq
  have hc : a.val ≠ c.val := fun h ↦ hac (Fin.ext h)
  have hd : b.val ≠ d.val := fun h ↦ hbd (Fin.ext h)
  have pair := same_color cover clean hab hbc eq
  simp only [pairOK, Bool.and_eq_true] at pair
  have bits : mask masks a.val &&& mask masks c.val = 2^b.val := by
    simpa [hc] using pair.1
  have atD := congrArg (fun k : ℕ ↦ k.testBit d.val) bits
  simp [Nat.testBit_and, hd, (cover_edge cover hda.symm).1,
    (cover_edge cover hcd).1] at atD

private theorem opposite_ne (cover : ∀ a : Fin n, rowOK rows masks classes width a = true)
    (clean : ∀ k : Fin n, classOK masks (classes.getD k.val []) = true)
    {a b c d : Fin n} (hab : (graph n rows width).Adj a b) (hbc : (graph n rows width).Adj b c)
    (hcd : (graph n rows width).Adj c d) (hda : (graph n rows width).Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) : label rows width a b ≠ label rows width c d := by
  intro eq
  have hc : a.val ≠ c.val := fun h ↦ hac (Fin.ext h)
  have hd : b.val ≠ d.val := fun h ↦ hbd (Fin.ext h)
  have pair := same_color cover clean hab hcd eq
  simp [pairOK, hc, hd, (cover_edge cover hbc).1, (cover_edge cover hda).1] at pair

theorem lower_bound (rows masks : Array ℕ) (classes : Array (List (ℕ × ℕ))) (width : ℕ)
    {m : ℕ} (count : m ≤ edges n rows width)
    (cover : ∀ a : Fin n, rowOK rows masks classes width a = true)
    (clean : ∀ k : Fin n, classOK masks (classes.getD k.val []) = true) :
    m ≤ maxRainbowC4Edges n := by
  apply le_maxRainbowC4Edges_iff.mpr
  unfold edges at count
  rw [length_filter_orderedPairsList] at count
  refine ⟨graph n rows width, count, coloring rows width,
    EdgeLabeling.isRainbowFor_cycleGraph_four_iff.mpr ?_⟩
  intro a b c d hab hbc hcd hda hac hbd
  change [label rows width a b, label rows width b c, label rows width c d,
    label rows width d a].Nodup
  have ab_bc := adjacent_ne cover clean hab hbc hcd hda hac hbd
  have ab_cd := opposite_ne cover clean hab hbc hcd hda hac hbd
  have da_ab := adjacent_ne cover clean hda hab hbc hcd hbd.symm hac
  have bc_cd := adjacent_ne cover clean hbc hcd hda hab hbd hac.symm
  have bc_da := opposite_ne cover clean hbc hcd hda hab hbd hac.symm
  have cd_da := adjacent_ne cover clean hcd hda hab hbc hac.symm hbd.symm
  simp [ab_bc, ab_cd, da_ab.symm, bc_cd, bc_da, cd_da]

#assert_no_sorry lower_bound

end Erdos810.ColorClassGraphCertificate
