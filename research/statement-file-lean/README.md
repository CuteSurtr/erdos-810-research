# Erdős Problem 810 in Lean: proofs of four statements of `Erdos810.lean`, axiom audits and definition checks

1 December 2026 (KST). These files extend the Lean project `erdos-810-lean` (statement file, anti-Ramsey
definitions, finite values, structural audits). Nothing here solves Problem 810.

## Result and label

Everything in the table is **Lean-checked**: the kernel accepts the proof, and the axioms printed for
every declaration of the module (private and auxiliary ones included) are among `propext`,
`Classical.choice` and `Quot.sound`. There is no `sorry`, no declared axiom and no native evaluation in
these proofs. (The two files `AxiomAudit.lean` contain marked controls for exactly these three, and
`Erdos810.lean` has eight theorems with `sorry`, see below; a text search for these words finds them.)
Nothing has been reviewed by a person. No novelty and no priority is claimed for any statement or proof.

| What | Statement in plain words | Lean |
| --- | --- | --- |
| `Erdos810Proofs.path_four` | The answer to Problem 810 with paths on four vertices in place of four-cycles is no: there is no `ε > 0` such that for all large `n` some graph with `n` vertices and at least `ε n²` edges has a coloring with `n` colors in which every path with three edges has three colors. | 4.33.1 |
| `Erdos810Proofs.path_four_tendsto` | For `0 < ε < 1/2` the number `χ_S(n, ⌈ε n²⌉, P₄) / n` tends to infinity. | 4.33.1 |
| `Erdos810Proofs.sarkozy_selkow` | The same for every finite connected bipartite graph `L` that is not complete bipartite. | 4.33.1 |
| `Erdos810Proofs.brown_erdos_sos_seven_four`, `…brownErdosSosTripleNumber_seven_four_le` | `g(n; 7, 4) ≤ M(n)` for every `n ≥ 7`, so the constant is `1`. | 4.33.1 |
| `Erdos810Checks.connectedBipartiteQuestion_iff` | The question `connected_bipartite` of `Erdos810.lean` (attributed there to [BEGS89, Section 8]) is equivalent to its restriction to the graphs `K_{s,t}` with `s, t ≥ 2`. | 4.33.1 |
| `Erdos810Checks.not_question_of_connectedBipartite` | A positive answer to that question gives a negative answer to Problem 810. | 4.33.1 |
| `SmallValuesCore`, `SmallValuesA`, …, `SmallValuesE` | `M(n) = 0, 0, 1, 3, 5, 7, 11` for `n = 0, …, 6` (`Erdos810.maxRainbowC4Edges_zero`, …, `_six`); `M(n) ≥ 14, 17, 23, 30, 34, 40` for `n = 7, …, 12` (`fourteen_le_maxRainbowC4Edges_seven`, …, `forty_le_maxRainbowC4Edges_twelve`). | 4.33.1 |
| `BruteForce.lean` | The same values for its own copies of the definitions; equivalent forms of the problem. | 4.24.0 |
| `HypergraphReduction`, `SemanticAudit`, `ProperBipartiteLift`, `BipartiteHypergraphExtraction`, `ExtremalReplacementCertificate` | Structural lemmas, the separating examples and a ten-point triple system (see below). | 4.24.0 |

The first four rows are the statements `path_four`, `path_four_tendsto`, `sarkozy_selkow` and
`brown_erdos_sos_seven_four` as given in `Erdos810.lean`, which leaves them as `sorry`. The files check by
`example : type_of% @Erdos810.erdos_810.variants.… := …` that the types are the same.
`Erdos810.lean` marks the four as solved. Its comments attribute rows 1, 2 and 4 to Burr, Erdős, Graham and
Sós (1989) and row 3 to Sárközy and Selkow (2006). The papers were not consulted: nobody has checked these
attributions, the theorem numbers or the exact hypotheses in the papers. References to [BEGS89] and [SaSe06]
in this folder repeat the comments of the original project files, and where a comment calls the statements
known it means that `Erdos810.lean` marks them as solved. The first three rows are not elementary: the path
case uses Mathlib's triangle removal lemma, the general case uses Mathlib's regularity lemma. Their proofs
were written for these files and may differ from the published ones. The fourth row, with the constant `1`,
is the project's earlier argument with Hall's theorem, carried over from Lean 4.24.0 (already public, see
below).

## Notation and Lean statements

* `M(n)` (`Erdos810.maxRainbowC4Edges n`): the largest number of edges of a graph with `n` vertices whose
  edges can be colored with at most `n` colors so that every four-cycle gets four colors.
* `χ_S(n, e, L)` (`SimpleGraph.maxAntiRamseyNumber n e L`): the least number of colors for which some graph
  with `n` vertices and exactly `e` edges has an edge coloring in which every copy of `L` has different
  colors on its edges; `0` if no graph with `n` vertices has `e` edges. Copies need not be induced.
* `g(n; 7, 4)` (`Erdos810.brownErdosSosTripleNumber n 7 4`): the largest number of triples on `n` points
  such that no set of seven points contains four of them.

```lean
theorem Erdos810Proofs.path_four : False ↔
    ∃ ε > (0 : ℝ), ∀ᶠ n in atTop, ∃ G : SimpleGraph (Fin n), ε * n ^ 2 ≤ G.edgeSet.ncard ∧
      ∃ C : G.EdgeLabeling (Fin n), C.IsRainbowFor (pathGraph 4)

theorem Erdos810Proofs.path_four_tendsto (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1 / 2) :
    Tendsto (fun n : ℕ ↦ (maxAntiRamseyNumber n ⌈ε * n ^ 2⌉₊ (pathGraph 4) : ℝ) / n) atTop atTop

theorem Erdos810Proofs.sarkozy_selkow (V : Type) [Finite V] (L : SimpleGraph V)
    (hL : L.Connected) (hL' : L.IsBipartite)
    (hL'' : ∀ s t : ℕ, IsEmpty (L ≃g completeBipartiteGraph (Fin s) (Fin t)))
    (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1 / 2) :
    Tendsto (fun n : ℕ ↦ (maxAntiRamseyNumber n ⌈ε * n ^ 2⌉₊ L : ℝ) / n) atTop atTop

theorem Erdos810Proofs.brownErdosSosTripleNumber_seven_four_le (hn : 7 ≤ n) :
    brownErdosSosTripleNumber n 7 4 ≤ maxRainbowC4Edges n

theorem Erdos810Checks.connectedBipartiteQuestion_iff : ConnectedBipartiteQuestion ↔
    ∀ s t : ℕ, 2 ≤ s → 2 ≤ t → ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      Tendsto (fun n : ℕ ↦ (maxAntiRamseyNumber n ⌈ε * n ^ 2⌉₊
        (completeBipartiteGraph (Fin s) (Fin t)) : ℝ) / n) atTop atTop
```

The finite forms behind the second and third statement: for `ε > 0` and `c` there is an `N` such that for
`n ≥ N` and `r ≤ c n` no graph with `n` vertices and at least `ε n²` edges has a labeling with `r` labels
that is rainbow for `L` (`exists_forall_not_isRainbowFor_pathGraph_four`,
`exists_forall_not_isRainbowFor`). The bound `N` comes from the regularity lemma and is enormous.

## What is not proved

`Erdos810.lean` has eight theorems that use `sorry` (mechanical list with the elaborated statements in
`lean-4.33.1/logs/Audit_sorry_list.txt`). Four are proved in the other files as described above. The
other four are marked open in the file and stay as they are:

* `erdos_810`, `erdos_810.variants.max_anti_ramsey`, `erdos_810.variants.max_rainbow_edges`: Problem 810
  in three equivalent forms (the equivalences are proved in the file);
* `erdos_810.variants.connected_bipartite`: what is left of it is exactly the case of the complete
  bipartite graphs `K_{s,t}` with `s, t ≥ 2`; the case `K_{2,2}` is the four-cycle.

The exact values of `M(n)` for `n ≥ 7` are not proved here, only lower bounds up to `n = 12`.

## The original files under Lean 4.33.1

The folder as found did not build with its own pins (Lean 4.33.1, Mathlib v4.33.1, formal-conjectures
`b3f2641`). Logs in `lean-4.33.1/logs/original_*.txt`. The public copies of these files in the project's
repository for Problem 810 have the same content and need the same repairs (`lean-4.33.1/repairs.diff`).

* `AntiRamsey.lean`, lines 172 and 173: the fields `symm` and `loopless` of `c4ConflictGraph` have a
  different shape in this Mathlib. Repair: `symm.symm _ _ := …` and `loopless.irrefl _ := …`.
* `Erdos810.lean`, line 105: `fun e ⟨G, hG, -⟩ ↦ ?_` is a syntax error (`-` is not a term). Repair: `_`
  for `-`.

With these changes (two lines in one file, one character in the other) and no other, `AntiRamsey`,
`Erdos810` and `Audit` build. The copies in `lean-4.33.1` contain them. `AntiRamsey.lean` has no `sorry`;
all 25 theorem constants use standard axioms. In `Erdos810.lean` 13 of 21 do; the other 8 are the ones with
`sorry`.

## Definitions against the prose

`Erdos810Checks.lean` and `Erdos810Remainder.lean` contain the checks; all are Lean-checked.

* `answer(sorry)` is elaborated as `True` by the pinned version of formal-conjectures, so the four open
  statements are compiled as `True ↔ …`. Read literally, a proof of one of them would be a proof of the
  affirmative answer, although (according to the comment in the file) the authors of [BEGS89] believed
  that the answer is no. This is a convention of that library, not an error, but the compiled statement
  must not be used as if it were neutral.
* `cycleGraph 4` and `pathGraph 4` are the four-cycle and the path with three edges (adjacency lists).
* `IsRainbowFor` for `cycleGraph 4` says that every four-cycle, with or without chords, gets four labels
  (`isRainbowFor_cycleGraph_four_iff` in `AntiRamsey.lean`), and for `pathGraph 4` that every path with
  three edges gets three (`isRainbowFor_pathGraph_four_iff`).
* Colors: labels in `Fin n` mean at most `n` colors. If a graph has at least `n` edges this is the same
  as exactly `n` colors (`exists_surjective_isRainbowFor`).
* `M(n)` is a maximum (`maxRainbowC4Edges_isGreatest`), `M(0) = M(1) = 0`.
* The hypothesis `ε < 1/2` in the statements with `χ_S` is needed: for `ε ≥ 1/2` and `n ≥ 1` the value is
  the junk value `0` (`maxAntiRamseyNumber_junk`).
* Controls: with `n²` colors the density question has the answer yes
  (`question_with_square_many_colors`); with paths in place of four-cycles it has the answer no
  (`path_four`). So neither part of the statement is vacuous.
* `brownErdosSosTripleNumber n k e` quantifies over sets of exactly `k` points. It is a maximum for
  `e ≥ 1`. For `n < k` the condition is vacuous and the value is `n.choose 3`; for `e = 0` and `k ≤ n` it
  is the junk value `0`. For `n ≥ 7` the condition with `k = 7`, `e = 4` is the usual one, any four
  triples span at least eight points (`sevenFourFree_iff`). The statement only concerns large `n`.
* A connected graph isomorphic to `K_{s,t}` with `s ≤ 1` or `t ≤ 1` is a star in the sense of `starGraph`
  (`exists_eq_starGraph`); this includes the single vertex. So these graphs are excluded from
  `connected_bipartite` and from `sarkozy_selkow`, as they must be.
* `BruteForce.lean` has its own copies of the definitions (`EdgeLabeling`, `IsRainbow`, `cycleGraph`,
  `maxRainbowC4Edges`, …). Its values are about those copies and not about the constants of
  `Erdos810.lean`. `SmallValuesCore.lean` and `SmallValuesA.lean` to `SmallValuesE.lean` carry them over to
  the definitions of `AntiRamsey.lean` and `Erdos810.lean` under Lean 4.33.1; there the finite checks are
  evaluated by the kernel (`decide +kernel`), without native evaluation.

## The files for Lean 4.24.0

* `ProperBipartiteLift.lean`, `BipartiteHypergraphExtraction.lean` and `ExtremalReplacementCertificate.lean`
  are unchanged. All their theorem constants (17, 21 and 7) use standard axioms.
* `BruteForce.lean`: one comment is corrected and nothing else is changed. Line 57, in the comment at the
  head of the file, said `χ_S(4, 6, C₄) = 5`. This is false: the only graph with four vertices and six edges
  is `K₄`, and any two of its edges lie in a common four-cycle, so the value is `6`. The line now says
  `χ_S(4, 6, C₄) > 4`, which is what the file proves (`four_lt_maxAntiRamseyNumber_four_six`). No statement
  and no proof is affected. All 134 theorem constants use standard axioms.
* The logs of the six files are from one run of `build.sh` with all of them, after this correction.
  `logs/HypergraphReduction_as_found_options.txt` shows four separate runs of `HypergraphReduction.lean` as
  found.
* `HypergraphReduction.lean`: two earlier receipts disagreed. Both were right for the options they used (all
  13 complete error lines of the failing receipt occur in the log here). The file uses `Type u` and
  `Type v` without declaring `u` and `v`. With Lean's default options the names are bound automatically
  and the file is accepted (17 theorem constants, 16 without axioms, `Graph.mk.injEq` with `propext`).
  With the option `autoImplicit = false` of the project's lake file it is rejected (28 errors, the first
  one `unknown universe level` in line 57; `logs/HypergraphReduction_as_found_options.txt`). It is not a lake
  target, so a project build never applies that option to it. The copy here declares `universe u v` and
  is accepted with both option sets; types and definitions of all 40 constants of the module are identical
  to the original ones (mechanical comparison with `DumpTypes.lean`). `SemanticAudit.lean` got the same
  line.
* The comments of `HypergraphReduction.lean` claimed more than the file proves (that its hypothesis is
  `(7, 4)`-freeness, an "if and only if" of which one direction is proved, a statement about 37,569
  graphs, novelty). They are corrected in the copy. `SemanticAudit.lean` proves that the hypothesis is
  equivalent to the conclusion, `ProperBipartiteLift.lean` that it does not imply `(7, 4)`-freeness even
  for properly colored bipartite graphs with a linear lift, and `BipartiteHypergraphExtraction.lean` that
  global `(7, 4)`-freeness does imply rainbow rectangles and excludes alternating paths.
* `ExtremalReplacementCertificate.lean` checks one explicit linear family of seven triples on ten points
  in which any four span at least eight. The extremal argument that uses it is not formalized.
* The axiom audit of these files has controls (`Audit_controls.out`): `sorry`, a declared axiom and
  native evaluation are reported.

## What was already public

In the project's repository for Problem 810 (`erdos-810-research`), state of 1 December 2026:

* The originals of `BruteForce`, `HypergraphReduction`, `SemanticAudit`, `ProperBipartiteLift`,
  `BipartiteHypergraphExtraction` and `ExtremalReplacementCertificate` are on the main branch
  (`research/local-progress`) with identical content. For these six files only the axiom audit, the corrected
  comments of `HypergraphReduction` and `BruteForce`, and the line `universe u v` in `HypergraphReduction` and
  `SemanticAudit` are new here. `AntiRamsey.lean` and `Erdos810.lean` as found are public too (see above).
* The public copies of `BruteForce.lean` (`research/local-progress` on the main branch, `formalization/legacy`
  on the branch `lean-formalization`) contain the wrong comment that is corrected here.
* The Hall argument (`g(n; 7, 4) ≤ M(n)` for `n ≥ 7`, Lean 4.24.0) is on the branches
  `research/810-evening-20261120`, `research/810-overnight-20261121` and `research/810-finish-20261201` (commit
  `997db9e` of 1 December 2026, 07:45 KST), in `HallReduction.lean` as `sevenFourNumber_le_maxRainbowC4Edges`.
  It is not on the main branch.

Nothing of this was found in the project's Erdős–Szekeres repository at commit `c397989e9`.

## Rebuild

Lean 4.33.1 (the network is needed for the toolchain, the compiled Mathlib and formal-conjectures). The
command below fetches only the part of Mathlib that is needed (about 2 GB); `lake exe cache get` without
arguments fetches all of it. One Lean process needs about 2.5 GB of memory, `SmallValuesE` about 4.5 GB.

```bash
cd lean-4.33.1
lake exe cache get Mathlib.Combinatorics.SimpleGraph.Triangle.Removal Mathlib.Combinatorics.SimpleGraph.Triangle.Tripartite \
  Mathlib.Combinatorics.Hall.Finite Mathlib.Combinatorics.Enumerative.DoubleCounting Mathlib.Data.Sym.Card \
  Mathlib.Algebra.Order.Archimedean.Real.Basic Mathlib.Combinatorics.SimpleGraph.Clique \
  Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex \
  Mathlib.Combinatorics.SimpleGraph.CycleGraph Mathlib.Combinatorics.SimpleGraph.Star Mathlib.Data.ENat.Lattice \
  Mathlib.Data.Fin.VecNotation Mathlib.Data.NNRat.Floor Mathlib.Data.Nat.Choose.Cast Mathlib.Data.Set.Card \
  Mathlib.Order.CompletePartialOrder Mathlib.Order.Filter.AtTopBot.Basic Mathlib.Order.Filter.AtTopBot.Defs \
  Mathlib.Combinatorics.SimpleGraph.Bipartite
for m in AntiRamsey Erdos810 Audit RainbowPathFour SarkozySelkow SarkozySelkowRegularity SarkozySelkowMain Erdos810Proofs Erdos810SarkozySelkow Erdos810Checks Erdos810Remainder SmallValuesCore SmallValuesA SmallValuesB SmallValuesC SmallValuesD SmallValuesE AxiomAudit; do lake build $m || break; done
for f in Audit_*.lean; do lake env lean -s 65536 "$f"; done
for m in AntiRamsey Erdos810 RainbowPathFour SarkozySelkow SarkozySelkowRegularity SarkozySelkowMain Erdos810Proofs Erdos810SarkozySelkow Erdos810Checks Erdos810Remainder SmallValuesCore SmallValuesA SmallValuesB SmallValuesC SmallValuesD SmallValuesE; do lake env leanchecker $m && echo "$m replayed"; done
```

Lean 4.24.0 with a compiled Mathlib v4.24.0:

```bash
LEAN=<lean 4.24.0> LEAN_PATH=<search path of Mathlib v4.24.0> bash lean-4.24.0/build.sh <output folder>
```

The logs come from the same files and the same single commands, with one difference: for Lean 4.33.1 the
pinned packages and the compiled part of Mathlib had already been fetched. Nobody has rebuilt the 4.33.1 part
from an empty folder with a fresh toolchain and download; whether the commands work there as written is
UNKNOWN (on macOS the cache tool may need `SDKROOT` for linking). `build.sh` was run as written, with all six
files in one go.

`shasum -a 256 -c SHA256SUMS` checks the files. Logs of the runs of 1 December are in the two `logs`
folders: the build, one axiom audit per module, the list of `sorry`, and the replay of the declarations
of the 16 statement and proof modules for Lean 4.33.1 through the kernel by the checker of the toolchain
(`leanchecker`, exit 0 for each; the imported modules are taken as given).

## Separate check

On 1 December 2026 this folder was checked separately from the work that produced it, in the state before the
corrections listed at the end of this section. The files of that check are not part of this folder, and it is
not a review by a person.

* Every module was compiled again from a copy, the 18 targets for Lean 4.33.1 also by `lake` in a clone of the
  packages, offline. `build.sh` was run with all six files in one go, exit 0. The 18 audit logs for Lean 4.33.1
  and the 16 output logs of `build.sh` were identical to the ones here. The copies of `HypergraphReduction`
  and `SemanticAudit` were also compiled under Lean 4.33.1, with both option sets.
* The originals of `AntiRamsey.lean` and `Erdos810.lean` fail with the errors shown in
  `lean-4.33.1/logs/original_*.txt`, and `repairs.diff` turns them into the files here, byte for byte.
* A separately written search through everything the declarations refer to found only the three standard
  axioms in the proof modules. As controls it reported a `sorry`, a declared axiom and native evaluation.
* The four statements, and the reduction of `connected_bipartite` to the graphs `K_{s,t}`, were stated as
  theorems with the types of `Erdos810.lean`. Raw forms (relations and color functions on `Fin n`, no notion
  of the graph library in the statement) of `path_four`, of `sarkozy_selkow`, of the statement on triples and
  of `M(n)` with its values for `n = 4, 5, 6` were derived from the files in Lean, and so was
  `χ_S(4, 6, C₄) = 6`, all with the standard axioms.
* The definitions were read against the prose. No wrong quantifier and no vacuity was found. For `ε = 1/2` the
  statement on paths with `χ_S` is false (junk value).
* `leanchecker` gave exit 0 for the 16 modules and rejected a tampered module.
* A second implementation of the kernel (nanoda 0.4.33) accepted these theorems with the types of
  `Erdos810.lean`, the raw forms (for the values: `n = 4, 5`) and `χ_S(4, 6, C₄) = 6`, together with everything
  they use from Mathlib (23,226 declarations, only the three axioms permitted). It rejected a `sorry` and a
  tampered proof. The exporter and the checker binary are trusted. `M(6)` and the bounds for `n = 7, …, 12`
  rest on the Lean kernel, `leanchecker` and a separate Python check.
* The 20 modules of the cache command cover all 1,817 Mathlib modules that are needed.
* Not checked: the rebuild from an empty folder, and the attributions to the two papers.

Corrections made after that check: the comment in line 57 of `lean-4.24.0/BruteForce.lean`, followed by the
run of `build.sh` whose logs are here (the 16 output logs are the same as before, `build_summary.txt` now
includes `BruteForce`); one section of `lean-4.24.0/logs/HypergraphReduction_as_found_options.txt` (only the
first 3 of its 28 lines were there, without a remark); and this README (attributions, public state, rebuild,
origin of the logs, this section). Apart from these and `SHA256SUMS` no file was changed.

## References

* [BEGS89] S. A. Burr, P. Erdős, R. L. Graham and V. T. Sós, *Maximal anti-Ramsey graphs and the strong
  chromatic number*, J. Graph Theory 13 (1989), 263-282.
* [SaSe06] G. N. Sárközy and S. M. Selkow, *On an anti-Ramsey problem of Burr, Erdős, Graham, and
  T. Sós*, J. Graph Theory 52 (2006), 147-156.

Licence: Apache-2.0 (`LICENSE`), as the original project.
