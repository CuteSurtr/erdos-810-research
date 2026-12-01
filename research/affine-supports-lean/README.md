# Affine coloured graphs with polynomial intercepts: machine-checked proofs

1 December 2026 (KST)

## Result and label

Lean 4.24.0 with Mathlib v4.24.0. "Lean-checked" means: the theorem compiles without `sorry`, without axiom
declarations and without native evaluation, and `#print axioms` shows only `propext`, `Classical.choice` and
`Quot.sound`. The raw audit is in `AXIOMS.txt`. It lists 63 theorems and includes every theorem named in items A to J; helper
lemmas named further below are covered by the kernel replay (`REPLAY_LOG.txt`) and by the audits of the theorems which use them.

| | Statement | Lean name | Label |
|---|---|---|---|
| A | Crossed-involution estimate `<1_E, S_A 1_E> <= m + 2dR`, with equality `= m` for common support | `Palette.T_le`, `Palette.T_eq_of_common` | Lean-checked, purely finite, no analytic input |
| B | Theorem of the written proof: `m <= C_D p^(19/10) + sqrt(2) p sqrt(R)` with the explicit constant `C_D = 1 + (2D+1)^(1/4)` | `polynomial_affine_supports` (written out), `edges_le_of_weil`, `exists_const_of_weil` | Lean-checked **implication from Weil's bound**: Weil's bound for Kloosterman sums modulo `p` is the explicit hypothesis `WeilKloosterman p`; it is not proved here |
| C | The same conclusion without Weil's bound, with exponent `40/21` in place of `19/10` and constant `1 + (2D + (6D)^(1/4))^(1/4)`, over every finite field | `polynomial_affine_supports_unconditional` (written out), `edges_le_elem`, `edges_le_elem_prime` | Lean-checked, no analytic hypothesis |
| D | Complete supports `D_a = X` and `d >= delta p`: exponent `15/8` with an explicit constant | `edges_le_dense_elem` (no analytic hypothesis, every finite field), `edges_le_dense_of_weil` (from Weil's bound) | First theorem: Lean-checked, no analytic hypothesis. Second theorem: Lean-checked **implication from Weil's bound** (explicit hypothesis `WeilKloosterman p`, not proved here) |
| E | `R = o(p^2)` implies `m = o(p^2)` for fixed degree: for every `eps > 0` there are `eta > 0` and `p_0` such that `p >= p_0` and `R <= eta p^2` give `m <= eps p^2`; thresholds exist (values only in the proof) | `edges_small_unconditional` (no analytic hypothesis), `edges_small_of_weil` (from Weil's bound) | First theorem: Lean-checked, no analytic hypothesis. Second theorem: Lean-checked **implication from Weil's bound** (explicit hypothesis `WeilKloosterman p`, not proved here) |
| F | Master spectral inequality for arbitrary intercepts (Section 2 of the companion note on common affine supports, with `L+1` in place of `L+2`) | `master_of_weil`, `master_bound_of_weil` | Lean-checked implication from Weil's bound |
| G | Finite step (20) of Section 8 of the companion note: `L (card X - 1) <= (q-1) r_3(q-1)` for exact common support | `pencil_le_rothNumberNat` | Lean-checked, no analytic input |
| H | Companion note, exact common support and arbitrary intercepts: `m = o(p^2)` | `common_support_of_affineEnergy` | Lean-checked **implication from a published affine energy bound**, which is the explicit hypothesis `AffineEnergyBound` and is not proved here; Roth's theorem (from Mathlib) and an elementary Kloosterman bound replace the other inputs |
| I | Companion note, arbitrary intercepts and supports `D_a` in `X`: `R = o(p^2)` implies `m = o(p^2)` | `near_common_support` | Lean-checked **implication from two published theorems**, the explicit hypotheses `AffineEnergyBound` and `GroupTableTheorem`, not proved here; Weil's bound is not used |
| J | Companion note, first estimate of (Q), exact common support: `m <= 128 (C_0+1) p^2 (p^(-1/11) + (r_3(p-1)/p)^(1/6))`, where `C_0` is the constant of the affine energy bound | `common_support_rate` | Lean-checked **implication from `AffineEnergyBound` and `WeilKloosterman p`**, not proved here |

### What is not claimed

* Weil's bound for Kloosterman sums is **not** proved. Items B, F and J, the second theorem of D (`edges_le_dense_of_weil`) and the
  second theorem of E (`edges_small_of_weil`) are implications from it, and so is every other theorem whose name ends in `_of_weil`
  (for example `edges_le_common_of_weil`). Items A, C, D (first theorem), E (first theorem), G, H and I do not use it.
* The affine energy bound of Petridis, Roche-Newton, Rudnev and Warren (Theorem 2.1 of *An energy bound in the affine group*)
  and Solymosi's theorem on finite group tables (Theorem 5 of *The (7,4)-conjecture in finite groups*) are **not** proved.
  They enter as the explicit hypotheses `AffineEnergyBound` (for at most one point on every vertical line) and `GroupTableTheorem`
  (for commutative groups). Item H is an implication from `AffineEnergyBound` only, item I from `AffineEnergyBound` and
  `GroupTableTheorem`, item J from `AffineEnergyBound` and `WeilKloosterman p`. `AffineEnergyBound` and `GroupTableTheorem` were
  written from the quotations in the companion note. The quotations were not compared with the papers, so the label is
  "implication from the hypothesis as quoted in the note".
* Nothing is said about unrestricted edge colourings. The statements concern partial affine colourings with one colour for
  each slope, with the support conditions written below. The unrestricted problem (Erdős problem 810) is not touched.
* The second estimate of (Q) in the companion note (with a bound of Kelley-Meka type for `r_3`) is not formalized.
* No novelty or priority is claimed for any statement here, including item C. Nothing here has been reviewed by a person.

## The statement in plain terms

Let `p` be a prime, `beta` a polynomial over the field with `p` elements of degree `D >= 2`, `A` a set of nonzero slopes,
`d = |A|`, and for each `a` in `A` let `D_a` be a set of rows contained in a fixed set `X`. Colour `a` selects the edges from
row `x` in `D_a` to column `a x + beta(a)`. Assume

1. no row-column pair is selected with two different colours (the graph is simple);
2. in every selected rectangle, rows `x != z` and columns `y != w`, the four colours are pairwise different (every 4-cycle
   is rainbow).

Put `m = sum |D_a|` and `R = sum (|X| - |D_a|)`. If Weil's bound `|sum_{r != 0} exp(2 pi i (alpha r + gamma/r)/p)| <= 2 sqrt(p)`
holds for all nonzero `alpha, gamma` modulo this `p`, then

    m <= (1 + (2D+1)^(1/4)) p^(19/10) + sqrt(2) p sqrt(R).

Without any assumption on exponential sums,

    m <= (1 + (2D + (6D)^(1/4))^(1/4)) p^(40/21) + sqrt(2) p sqrt(R).

(For `D = 2` the two constants are below `2.50` and `2.56`.) The bounds say something only for large `p`: for `D = 2` and `R = 0` the
first is below the trivial bound `p^2` from about `p = 9.4 * 10^3` on, the second from about `p = 1.9 * 10^4` on; the bound of
item J needs `p > 128^11`.

`Statement.lean` contains both, written out over `ZMod p` without auxiliary structures. Properness of the colouring is
automatic for affine colours with nonzero slopes, so it is not a hypothesis; `Palette.condB_iff` (file `Graph.lean`) proves
that the two conditions above are equivalent to condition B stated for a `SimpleGraph` with a colouring of its edges (proper,
and the four edges of every 4-cycle have four different colours). `Palette.ncard_edgeSet` proves that `m` is the number of
edges of that graph.

Degenerate cases: `A`, `X` and the `D_a` may be empty (then `m = 0` and the bound is trivial); a rectangle has two different
rows and two different columns; `p = 2` is allowed.

Sanity checks (`Sanity.lean`): the hypothesis `WeilKloosterman p` holds for `p <= 5` by the trivial bound, and a palette with
one colour satisfies condition B, so the hypotheses are not contradictory for a trivial reason. `check/sanity.py` compares the
definitions with direct numerical computation for small primes (numerical evidence only, output in `check/sanity.out`). These checks
test the definitions and the identities, not the final inequalities, which are trivial for such small primes.

## Which step is proved where

Written proof: `polynomial-affine-supports.md` (SHA-256 `dc74f4fa77eefe0841bfe9d7ed7e26088420bf58592be2fff9cb0a1072b59238`).
Companion note: `common-affine-supports.md` (SHA-256 `efca886f315b35615735286845377ad64d397d6a46966227ec7e17fb4c3fde18`).

| Written proof | Lean | File |
|---|---|---|
| Section 1, the coloured graph and condition B | `Palette`, `Palette.graph`, `PropertyB`, `Palette.CondB`, `Palette.condB_iff` | `Core`, `Graph` |
| Section 2, `tau_a` are involutions | `Palette.tau_tau` | `Core` |
| Section 2, inequality (2) and equality for `R = 0` | `Palette.T_le`, `Palette.T_eq_of_common` | `Core` |
| Section 3, Fourier transform, Plancherel, invariance of the frequency product | `ft_transition`, `ft_plancherel`, `axis_one`, `axis_two`, `blocks_eq` | `Fourier`, `Blocks` |
| Section 3, operator norm of a block from its fourth moment | `quartic_bound` (two Cauchy-Schwarz steps, no matrix norms) | `Fourier` |
| Section 3, fourth moment of a product block as complete sums, coefficients (4) | `block_moment_eq`, `kap1`, `kap2` | `Moments` |
| Section 3, sums with a zero coefficient | `sum_char_units`, `kl_norm_le`, `kl_eq_neg_one` | `Fourier`, `Moments`, `Elementary` |
| Section 4, exceptional means collinear | `exceptional_iff_collinear` | `Collinear` |
| Section 4, counts (5) and (6) | `card_excSet_le`, `card_excSet_le_poly`, `block_moment_le` | `Counting`, `Moments` |
| Section 5, (8) | `card_quotEnergy_le` (the energy is counted exactly by `card_quotEnergy`) | `Energy`, `Counting` |
| Section 5, (9) | `axis_moment_eq` (exact value), `axis_moment_le'` | `Moments` |
| Section 6, (11) and (12) | `spectral_inequality`, `master_inequality`, `master_inequality_poly`, `quadratic_bound`, `final_numeric` | `Blocks`, `Main`, `Numeric` |
| Section 1, theorem and consequences | `edges_le_of_weil`, `exists_const_of_weil`, `edges_le_common_of_weil`, `edges_le_dense_of_weil`, `edges_small_of_weil` (all five are implications from `WeilKloosterman p`) | `Main`, `Statement` |
| Section 7, Weil's bound | hypothesis `WeilKloosterman p` | `Main` |

`CommonSupport`, `CommonQualitative`, `NearCommon` and `CommonRate` contain items G, H, I and J. The unconditional form (`Kloosterman`, `NumericElem`,
`Elementary`) is not in the written proof. It replaces the pointwise bound by two elementary facts:
every nonzero value of the product of the two phase coefficients is taken by at most `2 D d^2` multiplicative quadruples
(`card_prod_fiber_le`), and the fourth moment of the Kloosterman sums satisfies `sum_x |K(1, t x)|^4 <= 3 q^3`
(`sum_kl_pow_four_le`, Kloosterman's classical argument). `kl_pow_four_le` is the classical pointwise bound
`|K(alpha, gamma)|^4 <= 3 q^3` for `alpha != 0` (`gamma` arbitrary).

## Remarks on the written proof

No gap was found. The formal proof differs in the following points.

* The hypotheses "`p` odd" and "`D < p`" are not used. (For `D >= p` the bound is still true, and it is then weaker than the trivial bound `p^2`.)
* The exceptional quadruples of a product block are a subset of the affine quotient energy quadruples (`excSet_subset_affSet`: the
  latter are exactly the quadruples whose first phase coefficient vanishes). So for polynomial intercepts the count of Section 4 is
  not needed, and `K_D = 2D-1` replaces `max(D+2, 2D-1)`.
* In Section 4 the sum of the two linear equations is the collinearity of the three points with slopes `a, qa, ha`; the rank argument
  is not needed for the count. The case `h = 1` is already among the at most `D` points of the line, so (5) holds with `(D+1) d^2`.
* Centring is replaced by separating the zero frequency, which gives the same inequality (11).
* All arguments work over an arbitrary finite field with a primitive additive character; only the final conditional statements are
  specialized to prime fields.
* Weil's bound only improves the exponent from `40/21` to `19/10`; for `d >= delta p` it is not needed for the exponent `15/8`.
* For items H and I the bound `|K(alpha, gamma)|^4 <= 3 p^3` for `alpha != 0` is enough, because only `lambda = o(p)` is needed. So the
  qualitative theorem of the companion note uses two published inputs, not three.

## Comments in the Lean files

Some comments in the Lean files are to be read as follows (the Lean files themselves were left as they were built).

* The docstrings of `edges_small_of_weil` (`Main.lean`) and `edges_small_unconditional` (`Statement.lean`) say "with explicit
  thresholds". The statements only say that thresholds `eta > 0` and `p_0` exist. The values `eta = eps^2/8` and
  `p_0 = ceil((2C/eps)^10)`, respectively `p_0 = ceil((2C/eps)^(21/2))`, where `C` is the constant of item B, respectively of
  item C, occur only inside the proofs.
* The header of `CommonQualitative.lean` says that the form with `R = o(p^2)` is not formalized. This is out of date: that form is
  item I (`near_common_support` in `NearCommon.lean`).
* The headers of `CommonQualitative.lean` and `NearCommon.lean` quote the elementary bound `|K|^4 <= 3 p^3` without its condition. It
  is proved for `alpha != 0` (`kl_pow_four_le`), and it is used there for nonzero coefficients only.

## Public state

The two written notes are not included in this folder. Both are in the repository of Erdős problem 810 at commit `a14758b`
(8 November 2026), byte-identical to the versions named above; the README there calls them analytic proofs, not Lean-certified.
A text search of the public Erdős-Szekeres repository at commit `c397989e9` for "Kloosterman", "polynomial-affine",
"common-affine", "affine supports" and "crossed involution" gave no hits. In the local refs of the repository of problem 810 that
were searched, no `.lean` file matches "Kloosterman", "crossed involution", "quotEnergy" or "affine energy". Only local clones were
searched, nothing was fetched, and it was not checked whether the repository of problem 810 is public.

## Rebuild

With Lake (downloads Mathlib v4.24.0; the manifest pins all revisions; this route was not run for the present record):

    lake exe cache get
    lake build
    lake env lean Audit.lean

Without Lake, with a compiled Mathlib v4.24.0 (this is what was run, in an empty output folder; about 2 minutes on one core,
at most 3 GB):

    LEAN=/path/to/lean-4.24.0/bin/lean LEAN_PATH=<Mathlib and its dependencies> sh build_direct.sh build > BUILD_LOG.txt 2>&1

The output must contain no error and no warning. The axioms audit is its last part (`AXIOMS.txt`); every line with
"depends on axioms" must end in `[propext, Classical.choice, Quot.sound]` (63 theorems).

Kernel replay of the object files (every declaration of every module is sent to the kernel again, on top of its imports), run
inside this folder:

    LEAN_PATH=<Mathlib and its dependencies>:build lean --run check/replay.lean PolySupp.Core

and in the same way for every other module (`REPLAY_LOG.txt`: 19 modules, 311 declarations accepted). This uses the same kernel as
the build; it is a check of the object files, not an independent implementation.

The replay tool takes the system root from the `lean` that is first on `PATH`. So Lean 4.24.0 must be first on `PATH`, or the command
must be run inside this folder, where the file `lean-toolchain` makes the `lean` of elan choose 4.24.0. Calling the 4.24.0 binary by
its absolute path is not enough: a run from another folder, with a different default toolchain, stopped with `incompatible header`.

Numerical check: `python3 check/sanity.py` (standard library only, below one second).

## Files

* `PolySupp/*.lean`, `PolySupp.lean`, `Audit.lean`: the sources.
* `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`, `build_direct.sh`: build files.
* `AXIOMS.txt`: raw output of `Audit.lean`. `BUILD_LOG.txt`: raw output of the last clean build. `REPLAY_LOG.txt`: kernel replay, one
  run for each module, each followed by its exit code.
* `check/sanity.py`, `check/sanity.out`: numerical comparison for small primes. `check/replay.lean`: the replay tool.
* `SHA256SUMS`: checksums of all other files.

On 1 December 2026 (KST), after the recorded build, the wording of this file and one line of the docstring of `check/sanity.py` were
corrected, and the last line of `BUILD_LOG.txt` (an exit code that had been appended to the raw output) was dropped. The Lean files,
the build files, `AXIOMS.txt`, `REPLAY_LOG.txt` and `check/sanity.out` were not changed.
