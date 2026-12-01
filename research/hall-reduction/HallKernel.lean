import HallKernel.Unconditional
import HallKernel.Controls
import HallKernel.Compare

/-! # The values on sixteen to eighteen points without native evaluation

`sevenFourNumber n` is the largest size of a family of triples on `n` points in which every
seven points contain fewer than four triples. The modules `SixteenPoint*` and
`EighteenPoint*` prove the values on sixteen and seventeen points, the linearity of any such
family of 32 triples on 21 points, and an upper bound on eighteen points with
`native_decide`. This library proves these results with the standard axioms only (`propext`,
`Classical.choice`, `Quot.sound`).

* `Bits`, `Chunks`: bit mask arithmetic and bounded tests that the kernel evaluates quickly.
* `Lrat`, `LratLoad`: an LRAT checker for the kernel, its soundness proof, and commands that
  turn a DIMACS file and an LRAT file into constants. The kernel checks every constant.
* `SixteenOptions`, `SixteenSymmetry`, `SixteenRules`, `SixteenSoundness`: the finite checks
  behind the sixteen-point core, replacing `checked_options`, `checked_moves` and
  `checked_annotations`.
* `EighteenStructure`: the range 23 to 25 on eighteen points and nine theorems about a family of
  25 triples there, with the value on seventeen points as the hypothesis `h17`. The nine belong
  to the proof of `sevenFourNumber 18 ≤ 24`, by which no such family exists; they are not
  separate results.
* `EighteenOptions`, `EighteenSoundness`: the finite checks behind the eighteen-point core,
  replacing `checked_options` and `checked_rules`.
* `SixteenCore`, `EighteenCore`: the two core formulas and the statements `Refuted`.
* `Numbers`: the values on sixteen and seventeen points, `linear_21_of_32` and the bounds on
  eighteen points, with the statements `Refuted` as explicit hypotheses. The two files
  `core.cnf` are also certified by cake_lpr; that the formulas are these files is a program
  check.
* `SixteenReplay`, `EighteenReplay`: the two statements `Refuted`, proved by a replay of the
  LRAT proofs in the kernel (about 1.8 million unit propagations).
* `Unconditional`: the results without these hypotheses. `linear_21_of_32` remains a
  conditional statement: no family of 32 triples on 21 points is known here.
* `Controls`: damaged input is rejected. `Compare`: 21 statements are, as terms, those of
  theorems with native evaluation.
-/
