# The encoder of the cyclic formulas (Erdős problem 810) in Lean, for all n and k

1 December 2026 (KST).  No person has reviewed this.  The text was corrected after a separate check of the same day (section 6).

## 1. Results and labels

A *cyclic rainbow colouring* on n vertices is a graph on Z_n that is invariant under the rotation v -> v+1, with an edge
colouring by Z_n that commutes with the rotation (colour(e+1) = colour(e)+1), such that the four edges of every four-cycle
have four different colours.  Such a graph is a union of whole orbits {i, i+d} of n edges, and the edge {i, i+d} has the
colour i + g(d).  (For even n the diameter d = n/2 cannot occur: the rotation by n/2 fixes the edge and would change its
colour.  This is proved, not assumed: `IsCyclicRainbow.no_diam`.)

The C program `cycenc n k sym` (src/cycenc.c, unchanged) writes a CNF formula for "there are at least k orbits".  `sym` is
the sum of 1 (colour translation: the smallest present orbit has offset 0) and 2 (lex-leader clauses for multipliers).

| | statement | label |
|---|---|---|
| A | `CycEnc.formula n k sym`, `CycEnc.text n k sym`: the encoder as a Lean definition **for all n, k, sym**, including the order of its hash table and its variable numbers, and a Lean program that writes the text.  The text has the recorded SHA-256, byte for byte, for (43, 11, 3): `67c8465b...`, for (56, 14, 3): `7a96db2d...`, and for ten more recorded formulas (data/recorded.tsv); 488 further files agree byte for byte with those of the C program | comparison of program outputs, outside the Lean kernel |
| B | **Soundness, all n >= 1, all k, all sym:** a cyclic rainbow colouring with at least k n edges satisfies the formula.  Hence: text unsatisfiable => every cyclic rainbow colouring has at most (k-1) n edges | Lean-checked |
| C | **Converse, n <= 223:** a satisfying assignment gives a cyclic rainbow colouring with at least k n edges.  Hence the text is unsatisfiable *exactly when* every cyclic rainbow colouring has fewer than k n edges, and the two symmetry breakings do not change satisfiability | Lean-checked |
| D | **43 vertices:** the largest number of edges is 430, *if* the base formula (SHA-256 `67c8465b...`) is unsatisfiable; the same from the verdicts of its 3,705 leaf formulas | Lean-checked modulo one verdict.  There is no single run with this verdict (the public run on the whole formula ended UNKNOWN); the form with the leaves is Lean-checked modulo 3,705 verdicts, which are CERTIFIED in the 43-vertex package of the same day and were not repeated here (four of them were in the separate check).  Not new as a statement: the leaf form is also a theorem of the 43-vertex package (`Cyc43.cyclic_optimum`) |
| E | **56 vertices:** the formula with k = 14 (SHA-256 `7a96db2d...`) is unsatisfiable *exactly when* no cyclic rainbow colouring has 784 = 56^2/4 edges or more; 728 edges are possible; if the formula is unsatisfiable, 728 is the largest number | Lean-checked; the reduction only: whether the formula is satisfiable is **open**.  Already public: the lower bound, as 728 <= M(56) with the same colouring (`CyclicOrbitCertificate.lower_bound_56`).  What this package adds is the exact equivalence for the formula with k = 14 |
| F | **3 <= n <= 36:** the exact largest number of edges of a cyclic rainbow colouring, kmax(n) n (data/small_n.tsv).  Lower bounds: explicit colourings, checked in the kernel; upper bounds: theorem B with one CERTIFIED verdict for each n | Lean-checked modulo one CERTIFIED verdict for each n |
| G | **44, 47, 48, 52 vertices:** the largest number of edges is 440, 517, 528, 624, from the verdicts of the leaves of the public refutations (24, 29, 7,811, 10,872 leaves; these numbers are program output, the kernel checks that the trees are well formed, not their length).  That the leaves cover is proved, the trees and the colourings are checked in the kernel | Lean-checked modulo these verdicts; they are verdicts of the public records of October and November 2026 (cake_lpr; the proofs were not kept and no hashes of proofs are recorded publicly, so they are **not CERTIFIED**; for 44 vertices the files differ from the Lean texts in comment lines) and were **not repeated here** (16 of the 18,736 were in the separate check); see "About statement G" |
| H | **Mirror image, n <= 223:** if a cube contains "orbit 1 present" and only variables of the orbits, then a refutation of the formula with the mirrored cube (offset g of orbit d becomes d - 1 - g) gives a refutation of the formula with the cube | Lean-checked |

"Lean-checked": Lean 4.24.0, Mathlib v4.24.0; `#print axioms` shows only propext, Classical.choice, Quot.sound (raw output:
logs/lean_build.txt, logs/lean-graph_build.txt, logs/axiom_audit.txt); no sorry, no native evaluation, no axiom declaration.
"CERTIFIED": cake_lpr printed exactly the line `s VERIFIED UNSAT` for a formula and a proof whose SHA-256 is recorded.
In D, F and G the link between the Lean texts in the hypotheses and the files that cake_lpr has read is an evaluation by the
compiled Lean program plus SHA-256, outside the Lean kernel, and that the parser of cake_lpr agrees with `readDimacs` is not
formalised (section 3); this belongs to these labels.

No novelty and no priority is claimed.  No person has reviewed this.  The 56-point question is open.  Nothing is said about
graphs without the rotation, or about the asymptotic question of problem 810.

## 2. The theorems in Lean and in words

`IsCyclicRainbow G c` (lean-graph/CycEncGraph/Cyclic.lean): `G : SimpleGraph (ZMod n)`, `c : Sym2 (ZMod n) -> ZMod n`;
`rot`: u~v implies u+1~v+1; `col`: c{u+1,v+1} = c{u,v}+1 for edges; `rainbow`: for every closed walk w,x,y,z of edges with
w /= y and x /= z the four colours are pairwise different (adjacent vertices are different, so these are four vertices).

* `IsCyclicRainbow.mul`: **multipliers.**  For a unit m, x -> m x on vertices and colours is an automorphism of the family.
* `IsCyclicRainbow.translate`: **translation of the colours.**
* `IsCyclicRainbow.exists_model`: a colouring with at least k n edges gives a normalised colouring in orbit form.  Among all
  multipliers one with the lexicographically largest presence vector is chosen, then the colours are translated.  The encoder's
  multipliers are units because `inverse_spec` finds the inverse of every u with gcd(u, n) = 1.
* `Model.sat`: a normalised colouring satisfies `formula n k sym` (block by block, the auxiliary variables in the order in
  which the encoder takes them).
* `IsCyclicRainbow.sat`, `.edges_lt`, `.edges_le`, `cyclic_bound`: statement B.
* `OrbitColouring n D g`, `OrbitColouring.sat`, `.card_lt`: the same for a set D of differences with offsets g.
* `model_of_sat`, `Model.orbitColouring`, `sat_iff_orbits`, `sat_iff_cyclic`, `sat_sym`, `unsat_iff`: statement C.  The bound
  n <= 223 makes sure that the 2^26 cells of the hash table are not all occupied (`room`).
* `cyclic_43`, `cyclic_43_optimum`, `orbits_43`, `cyclic_43_iff` (one verdict); `cyclic_43_of_leaves`,
  `cyclic_43_optimum_of_leaves` (3,705 verdicts; that the cubes cover is proved: `splitCubes_cover`).  430 is attained:
  `Lower43.edges430` (evaluated in the kernel).
* `cyclic_56`, `cyclic_56_sat`, `orbits_56`, `cyclic_56_iff`: statement E.
* `unsat_of_tree`, `cyclic_of_tree`, `cyclic_44_of_leaves`, ..., `cyclic_52_of_leaves`: the upper bounds of statement G.
* `witnessOK`, `model_of_witness`, `lower_of_witness`: lists of orbits with offsets, checked by evaluation in the kernel;
  `optimum` (exact value from a list and a verdict), `optimum_small` (3 <= n <= 36), `optimum_37` ... `optimum_42` (see below),
  `optimum_43`, `optimum_43_of_leaves`, `optimum_44_of_leaves`, `optimum_47_of_leaves`, `optimum_48_of_leaves`,
  `optimum_52_of_leaves`, `lower_56`, `optimum_56`.  `CyclicEdges n` is the set of the numbers of edges.
* `model_of_sat_sym`, `Model.mirror`, `mirror_sat`, `mirror_unsat`: statement H.
* `readDimacs_text`, `readDimacs_textWith`: reading the text gives back exactly the clauses; `formula_rng`: for n >= 3 every
  variable number is between 1 and the number in the `p` line.
* `isCyclicRainbow_iff`, `labeling_bound`, `labeling_43`, `lower_bound_of_sat` (Bridge.lean): the same with the definitions of
  the finite model of problem 810 (edge labelings, `IsRainbowFor (cycleGraph 4)`, M(n) = `maxRainbowC4Edges n`).  The theorems of
  Bridge.lean are Lean-checked against the compiled BruteForce module of the repository of problem 810 (a local build, compiled on
  19 November 2026 (KST); its source has the same SHA-256 `aa3ef0db...` as third-party/BruteForce.lean, last commit of 6 November
  2026 (KST), unmodified).  The packaged source itself was compiled neither here nor in the separate check.

Degenerate cases.  n = 0 (Z) is excluded.  n = 1, 2 have no orbits (`orbs n = 0`); the statements hold and say that there are
no edges.  For these two n and k >= 1 the C program writes a header with 0 variables and the clauses `1 0`, `-1 0`; `formula_rng`
therefore assumes n >= 3.  k = 0: the formula is satisfiable.  k > orbs n: the formula contains `1 0` and `-1 0`.

About statement D.  It is not new as a statement: the leaf form is `Cyc43.cyclic_optimum` of the 43-vertex package of the same day
(research/cyclic-43 in the repository of problem 810, see "Public state" below).  There the formula for (43, 11) is listed, with
17,115 forbidden differences as data; here the statement is derived from the general definition, the formula is computed by it, and
nothing about the formula is stored as data.  The 3,705 verdicts are CERTIFIED there: its tables list 3,705 times
`s VERIFIED UNSAT`, on exactly the formulas of data/leaves43.tsv, and the separate check of that package records 3,705 of 3,705
again (the cover formula has a cake_lpr verdict there too).  They were not repeated here; the separate check of this package
certified four of them again.  The leaf verdicts are the hypotheses of `unsat_43_of_leaves`, `cyclic_43_of_leaves`,
`optimum_43_of_leaves` (the cover is proved here).  data/leaves43.tsv was taken from the table data/leaves.tsv of that package
(SHA-256 `d0c935acfda131c88ed7aa99f0c3c67f779343600d4f55a93c1cc0f3c77a4bc3`), and all texts of this package have the SHA-256 of that
table (logs/check_leaves.txt).

About statement G.  The numbers of leaves 24, 29, 7,811, 10,872 are program output (logs/check_leaves.txt; comments of Trees.lean and
Optima.lean quote them): the kernel checks that the trees are well formed, not their length.  (Only for 43 vertices the number of the
cubes is a theorem: `cubes43_length`.)  The 24 verdicts for 44 vertices were given for files that differ from the Lean texts in
comment lines (section 3).  No hashes of the proofs are recorded publicly, so none of the 18,736 verdicts is CERTIFIED in the sense of
section 1.  16 of them, four for each n, were repeated in the separate check.

About 37 to 42 vertices.  `optimum_37` ... `optimum_42` have one verdict each as hypothesis (kmax 9, 9, 9, 10, 10, 10).  For n = 42
the public records have a cake_lpr verdict, for n = 35, 36 and 38 a drat-trim verdict, on exactly the texts of this package
(data/recorded.tsv); for n = 36, k = 10 the public validation log also has a cake_lpr verdict `s VERIFIED UNSAT` for the whole
formula (without a hash of the formula).  They were not repeated here, except as table F says.  For n = 37, 39, 40, 41 the public
runs used other encoders, and no verdict for the texts of this package is known unless the number is in table F: reduction only.

Public state on 1 December 2026 (KST), before this package.  The Erdős-Szekeres repository (commit c397989e9) contains nothing
about these formulas.  The repository of problem 810 contains the C program, the logs and the SHA-256 values that are cited here.
Its branch research/810-finish-20261201 (commit 997db9e of 1 December 2026, 07:45 KST) also contains the 43-vertex package
research/cyclic-43 with the (43,11) formula as a Lean definition, both symmetry reductions and the theorem Cyc43.cyclic_optimum
(statement D from the 3,705 leaf verdicts, lower bound included), and research/hall-reduction/CyclicOrbitCertificate.lean with
420 <= M(42) and 728 <= M(56) from the same colourings.  Not in it: the definition and the soundness for all n, k, sym, the
converse, and statements F, G (as Lean statements) and H.

## 3. What remains outside the Lean kernel

* The verdicts (D: the base formula or its leaves; F: one for each n; G: the leaves).  Trust in cake_lpr (its correctness
  theorem is proved in HOL4 and not repeated here), in its binary and in the machine; for G also in the public records.
* The identity of the Lean strings with the files.  It is an evaluation by the compiled Lean program (for (43, 11, 3) also by the
  Lean interpreter) and a comparison of SHA-256 values: logs/check_texts.txt, logs/check_leaves.txt.  For 44 vertices the
  recorded leaf files differ from the Lean texts in comment lines (16 files have none, 8 have one more); with this difference
  undone the SHA-256 agree.
* The reader.  `readDimacs` is the meaning that Lean gives to a DIMACS text; that the parser of cake_lpr gives the same meaning
  is not formalised.
* The C program is not verified and no theorem depends on it.  For n with more than 2^25 different keys it stops; the Lean
  definition has no such test.
* The theorems of Bridge.lean rest on the compiled BruteForce module of the repository of problem 810 (section 2); it has the same
  source, but it was not compiled from this package.

## 4. Files

| | |
|---|---|
| lean/ | part without Mathlib: `Generator` (the encoder), `Dimacs` (reader and printer, the file of the 43-vertex package with another namespace), `Text` (text, reading, inverses), `Sound`, `Model`, `Count` (a normalised colouring satisfies the formula), `Walks`, `Cubes` (splitting into cubes, the 3,705 cubes), `Trees`, `TreesSmall`, `Tree48`, `Tree52` (trees of cubes), `Converse`, `Normal` (a satisfying assignment gives a normalised colouring), `Witness`, `Colourings`, `ColouringsBig` (explicit colourings); programs `Main` (writes the text) and `Leaves` (pieces of the leaf texts); `Replay`; build.sh |
| lean-graph/ | part with Mathlib: `Cyclic`, `Orbits`, `Results`, `Equivalence`, `Lower43`, `Bridge`, `Mirror`, `Trees`, `Optima`; `AxiomAudit`; third-party/BruteForce.lean (unchanged copy of research/local-progress/BruteForce.lean of the repository, Apache-2.0); build.sh |
| src/ | cycenc.c; check_texts.py (recorded SHA-256), check_leaves.py (leaf texts for n = 43, 44, 47, 48, 52), sweep.py (C against Lean), controls.py (brute force for n <= 14), certify_small.py and verify_certificates.py (table F), make_trees.py (trees and tables of G), make_colourings.py (colourings) |
| data/ | recorded.tsv (recorded SHA-256 and where), leaves43.tsv ... leaves52.tsv (SHA-256 of the leaf formulas), small_n.tsv (table F), colourings.tsv (colourings and their sources) |
| certificates/ | LRAT proofs of table F (xz), as far as they are below 50 MB unpacked; the others are made again by certify_small.py; one of the 30 files is not in the public repository (see "File above 5 MB") |
| logs/ | raw outputs: builds with axioms, audit, replay through the kernel, text and leaf comparisons, sweeps, controls, certificates |

Origin of files.  Taken over from the 43-vertex package (research/cyclic-43): `Dimacs` (with another namespace), `Replay` (the same
file except for one comment line), `Lower43` (its Lower.lean with small changes) and the definition `IsCyclicRainbow` (there for 43
vertices only).  Some short definitions and lemmas of `Cyclic`, `Model`, `Count`, `Cubes` and `Sound` agree with those there too, word
for word or up to names and n in place of 43 (for example `num_lt`, `absent`, `rot_add`), and src/cycenc.c is the same file.

File above 5 MB.  One file, certificates/c_30_8_3.lrat.xz (7,319,036 bytes), is **not stored in the public repository**.  It is kept
in the owner's private archive repository (release `mac-finish-2026-12-01`) and Drive archive, and it is listed in SHA256SUMS.  It is
not needed for the Lean builds; only verify_certificates.py reads it.  Without it `shasum -a 256 -c SHA256SUMS` reports exactly this
file as missing (`shasum -a 256 --ignore-missing -c SHA256SUMS` checks the other files), and verify_certificates.py stops at n = 30.
`python3 -B src/certify_small.py lean/cycenc_lean TOOLS OUT 30 30` makes this proof again and writes it to OUT/c_30_8_3.lrat.xz, which
can be put into certificates/ (what verify_certificates.py compares is the SHA-256 of the unpacked proof, data/small_n.tsv).

Controls.  Brute force over all D and all g with g(min D) = 0 for 3 <= n <= 14 and all k: the text is satisfiable exactly for
k <= the optimum, for sym = 0, 1, 2, 3 (logs/controls_3_14.txt).  (In the separate check a brute force without any normalisation,
n <= 10, gave the same values.)  Every certificate of table F has two negative controls: the proof with its first derived clause
removed, and the proof with the formula for k - 1 (which is satisfiable); cake_lpr refused all of them (logs/certify_3_36.txt).  The
second control is weak: cake_lpr refuses it at line 1 of the proof in all 34 cases, because the clauses have other numbers.  A
control with the same clause numbers was made in the separate check: one counter clause was made a tautology, the solver answered
SAT, and the correct proof was then refused.  It worked in all 23 cases that were run (n = 9 and 11 to 32); its program is not part
of this folder.  After the run of logs/certify_3_36.txt certify_small.py got the argument HEAP_MB and a longer time limit; without
the argument it does the same.

## 5. Rebuild

Copy the folder first (the builds write into it).  Lean 4.24.0 (leanprover/lean4:v4.24.0), Mathlib v4.24.0 (revision
f897ebcf72cd16f89ab4577d0c826cd14afaafc7); cake_lpr (SHA-256 of the binary 2fee767af4478ed817f8bdf6feea5866e5e59f1f67c2a4477e98ee961612881d),
CaDiCaL 3.0.1 (e12ecc8ce8a489394a2b7411e3fa264f037e4ceb2e615bab534158e19d04ac01), lrat-trim
(fcb4fef7d7572ee3e1e9907efc3c471919845f0718637f59cc8d556534cb3b5a), Python 3, a C compiler.  TOOLS is a folder with cadical,
lrat-trim and cake_lpr.

```
shasum -a 256 -c SHA256SUMS
cd lean && LEAN=.../bin/lean sh build.sh && cd ..        (2 minutes, at most 3 GB; compiles, prints axioms, links cycenc_lean and leaves_lean)
lean/cycenc_lean 43 11 3 out.cnf && shasum -a 256 out.cnf
python3 -B src/check_texts.py lean/cycenc_lean data/recorded.tsv
python3 -B src/check_leaves.py data/leaves43.tsv 0080210e8277f09c10e61bb5f41b1232641fa469a045ab062b760fb4e5a491cc lean/leaves_lean 43
for n in 44 47 48 52; do python3 -B src/check_leaves.py data/leaves$n.tsv - lean/leaves_lean $n; done
cc -O2 -o cycenc src/cycenc.c
python3 -B src/sweep.py ./cycenc lean/cycenc_lean 1 16 all
python3 -B src/sweep.py ./cycenc lean/cycenc_lean 17 48 some
python3 -B src/controls.py lean/cycenc_lean TOOLS/cadical 14
python3 -B src/verify_certificates.py lean/cycenc_lean TOOLS/cake_lpr data/small_n.tsv certificates EMPTY_DIR
python3 -B src/certify_small.py lean/cycenc_lean TOOLS OUT 3 36
cd lean-graph && BRUTEFORCE_PATH=dir LEAN=.../bin/lean MATHLIB_PATH=dir1:dir2:... sh build.sh && cd ..      (40 s, 2.7 GB, with BRUTEFORCE_PATH)
cd lean && LEAN_PATH=. .../bin/lean -s 65536 --run Replay.lean CycEnc.Generator && cd ..          (and so on, one module after the other)
cd lean-graph && LEAN_PATH=dir1:dir2:...:../lean:.:dir .../bin/lean -s 65536 --run ../lean/Replay.lean CycEncGraph.Cyclic && cd ..   (and so on)
```

MATHLIB_PATH lists the folders .lake/build/lib/lean of a compiled Mathlib v4.24.0 and of its dependencies.  BRUTEFORCE_PATH is a
folder with a compiled BruteForce.olean; the run recorded in logs/ took it from the compiled repository package.  Without
BRUTEFORCE_PATH build.sh compiles third-party/BruteForce.lean first; compiling third-party/BruteForce.lean needs more than 5.6 GB
and was not done here (in the separate check one attempt was stopped at 5.6 GB, and a second one with 9 GB did not get the memory).
Only Bridge.lean needs it.  The part without Mathlib needs about two minutes and at most 3 GB (ColouringsBig; most files need
0.5 GB).  check_leaves.py for 52 vertices takes about six minutes.  The lake files describe the same builds (`lake build` in lean/
and in lean-graph/); they were not used, neither here nor in the separate check.  The interpreter writes the same text:
`cd lean && LEAN_PATH=. .../bin/lean -s 65536 --run Main.lean 43 11 3 out.cnf`.

Replay.  logs/kernel_replay_lean.txt: all 1,180 declarations of the part without Mathlib were sent through the Lean kernel again,
module by module.  For the part with Mathlib this was done in the separate check: 254 constants of the 9 modules were accepted, one
module per process, at most 2.7 GB (an attempt here with all modules in one process was stopped at 7 GB).  The compiled BruteForce
module was not sent through the kernel again.

## 6. Separate check of 1 December 2026 (KST)

A separate check on the same day worked on a copy of this folder, inside the project.  It is not a review by a person, and its
programs and logs are not part of this folder.  It accepted A to H and asked for corrections of texts and labels; they are applied
in this version.

* Builds.  All Lean modules except third-party/BruteForce.lean were compiled again from the files of this folder; both build scripts
  ran on a fresh copy (with BRUTEFORCE_PATH), and the axiom audit was byte-identical to logs/axiom_audit.txt.  The axioms of all 1,434
  constants together are propext, Classical.choice and Quot.sound; all 1,434 (1,180 and 254) were accepted again by the Lean kernel.
* Statements.  The definition of a cyclic rainbow colouring was written again from the prose and proved equivalent; B to F and the
  case of 52 vertices of G were stated again with it (no other axioms).
* Texts.  The twelve recorded hashes; the archived base files of (43, 11, 3) and (56, 14, 3), identical; 564 further pairs of files of
  the C program and the Lean program, 0 different; all 22,441 leaf texts for 43, 44, 47, 48 and 52 vertices (44: up to comment lines).
* Verdicts.  All 34 verdicts of table F were reproduced: the 30 stored proofs were accepted again, and all 34 proofs were made again
  with the recorded SHA-256, also for n = 33 to 36, whose proofs are not stored.  The values of table F agree with a brute force from
  the prose definition for n <= 24 (without any normalisation for n <= 10) and with another SAT encoding for n <= 22.  All 46
  colourings of data/colourings.tsv were checked by separate code.  20 leaf verdicts were certified again (four each for 43, 44, 47,
  48 and 52 vertices).
* Mirror image.  150 random pairs of cubes gave equal solver answers (126 UNSAT, 24 SAT).
* External kernel.  A kernel written in Rust (nanoda_lib), used with a driver that goes on after a refusal, accepted 11,159 of 11,162
  declarations and, with the evaluations of the trees and colourings, 9,745 of 9,748.  The three that it refused are `not_mem_line1`,
  `not_mem_line2` and `not_mem_line3`; `readDimacs_text` depends on them, so this checker alone does not confirm theorems with a
  hypothesis `readDimacs (text ...)`.  The cause, read in its source: it expands string literals with `String.ofList`, and Lean 4.24
  has `String.mk` (it also refuses `" map " = String.mk [...]` by rfl).  The same three lemmas with explicit character lists are
  accepted (1,599 of 1,599 declarations).  The Lean kernel accepts everything.
* Not done there either: compiling third-party/BruteForce.lean, repeating all leaf verdicts of D and G, `lake build`.

Changes after the separate check: this file and the comments of lean/build.sh and lean-graph/build.sh were corrected, and SHA256SUMS
was written again.  The Lean files, the data, the certificates, the programs in src/ and the logs are unchanged, and the commands in
the two build scripts are the same, so nothing was built again.  The check was not repeated on the corrected text.
