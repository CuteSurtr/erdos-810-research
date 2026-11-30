Cyclic colourings on 43 vertices (Erdős problem 810, cyclic orbit family, n = 43, k = 11)
==========================================================================================
1 December 2026 (KST)

1. Result
---------
Let G be a graph on the vertex set Z_43 that is invariant under the rotation v -> v+1, with an edge colouring by Z_43
that commutes with it (colour(e+1) = colour(e)+1), such that the four edges of every four-cycle of G have four
different colours.  Then G has at most 430 edges (ten orbits of edges), and 430 is attained.

Label: Lean-checked modulo 3,705 CERTIFIED verdicts.  The link between the Lean strings in these hypotheses and the files
that cake_lpr has read is an evaluation by the Lean interpreter plus SHA-256, and the agreement of the cake_lpr parser with
the Lean reader is not formalised (section 3); this belongs to the label wherever it is quoted.

  Lean theorem   Cyc43.cyclic_optimum   (lean-graph/Cyc43Graph/Lower.lean)
      (leaf : LeafVerdicts) : IsGreatest {e | exists G c, IsCyclicRainbow G c and G.edgeSet.ncard = e} 430
  axioms         propext, Classical.choice, Quot.sound             (raw output: logs/axioms.txt)
  hypothesis     LeafVerdicts: for each of the 3,705 cubes the DIMACS text genLeafText(cube) is an unsatisfiable formula
  verdicts       cake_lpr printed exactly "s VERIFIED UNSAT" for each of the 3,705 leaf files
                 (data/certificates.tsv, logs/leaf_verdicts.jsonl.xz)

The result concerns the cyclic family only.  It says nothing about graphs on 43 vertices without the symmetry and
nothing about the asymptotic question of problem 810.

2. What is proved where
-----------------------
(a) CERTIFIED (cake_lpr on the full formula; SHA-256 of formula and proof recorded):
    * 3,705 leaf formulas = base formula + unit clauses of one cube.  The base formula is the output of
      "cycenc 43 11 3" (src/cycenc.c; its header counts 21 multipliers, the 21st is 42 = -1 and emits no clause), SHA-256 67c8465bc7bb834875a8f5fc599579e3e30c3f1946f0a82f5190990faa74b33e,
      11,446 variables, 410,616 clauses.
    * the cover formula = base formula + the negations of the 3,705 cubes,
      SHA-256 0080210e8277f09c10e61bb5f41b1232641fa469a045ab062b760fb4e5a491cc.
    The proof of the cover formula uses 2,189 of the 3,705 negated cubes and 323 base clauses, so it is not a pure cube
    cover; the pure cover (two presence clauses only) is the Lean theorem "covered".
    Negative controls: 33 damaged or misused proofs were refused (22 of them for a structural reason: 11 "clause index
    unavailable", 11 "empty clause not derived"), 7 undamaged ones accepted (logs/negative_controls.txt;
    two further misuse tests were left out, because those proofs do not use the clause in which the formulas differ).
(b) Lean-checked (standard axioms, no verdict used):
    * Cyc43.unsat_of_leaves_of_cover       generic composition: leaf refutations + cover refutation => base refutation
    * Cyc43.cover_unsat                    the cover formula (as a DIMACS text) is unsatisfiable
    * Cyc43.keys_checked                   each of the 17,115 forbidden differences of the formula comes from a
                                           four-cycle (evaluated in the kernel)
    * Cyc43.IsCyclicRainbow.exists_model   a cyclic rainbow colouring with more than 21 neighbours of a vertex gives a
                                           normalised colouring ("Model").  This contains both symmetry reductions: the
                                           multiplier that makes the presence vector lexicographically maximal, and the
                                           translation of the colours
    * Cyc43.Model.gen_sat                  a normalised colouring satisfies the formula "gen" (all 410,616 clauses)
    The counts 17,115 and 410,616 come from evaluation and from the hash of the file; cubes.length = 3705 is a theorem.
    * Cyc43.isCyclicRainbow430, Cyc43.edges430   a cyclic rainbow colouring with 430 edges
(c) Lean-checked modulo CERTIFIED verdicts:
    * Cyc43.base_unsat                     3,706 verdicts (3,705 leaves and the cover) => the base formula, as a DIMACS
                                           text, is unsatisfiable
    * Cyc43.base_unsat_of_leaves           the same from the 3,705 leaf verdicts only
    * Cyc43.gen_unsat                      the same for the formula that is defined in Lean
    * Cyc43.IsCyclicRainbow.edges_le, Cyc43.cyclic_optimum     the statement of section 1
(d) Lean with native evaluation (NOT Lean-checked: the axioms contain Lean.ofReduceBool and Lean.trustCompiler):
    * Cyc43.leafVerdicts_native, Cyc43.gen_unsat_native   (native/Cyc43Native/All.lean) all 3,705 leaf verdicts, by the
      LRAT checker of the Lean library on the same proofs; it works on the clauses of gen, no DIMACS text is involved
    * Cyc43.cyclic_optimum_native                         (native/Optimum.lean) the statement of section 1, no hypothesis
    Axioms: propext, Classical.choice, Lean.ofReduceBool, Lean.trustCompiler, Quot.sound (logs/native_batches.txt,
    logs/native_optimum.txt).  Three damaged derivations were refused (logs/native_controls.txt).

3. What remains outside the Lean kernel
---------------------------------------
* The 3,705 verdicts: trust in cake_lpr (its correctness theorem is proved in HOL4; not repeated here), in the compiled
  binary and in the machine.
* The texts.  The hypotheses of the Lean theorems speak about the Lean strings genLeafText(cube) (in base_unsat:
  leafText(cube) and coverText).  src/check_texts.py lets the Lean interpreter evaluate these strings and compares their
  SHA-256 with the files that cake_lpr has read: equal for the base formula, the cover formula and all 3,705 leaves, for
  the texts of Base.lean and of Generator.lean (logs/check_texts.txt).  This comparison is an evaluation outside the
  kernel; in particular "gen is the base formula file" rests on it.
* The reader.  Cyc43.readDimacs is the meaning that Lean gives to a DIMACS text; it is proved to be the inverse of the
  printer.  That the parser of cake_lpr gives the same meaning to these files is not formalised.  Every clause line of
  the base file is a list of nonzero integers in the variable range, closed by 0 (checked by src/slice_base.py).
* The C program cycenc.c is not verified, and no statement depends on it: the formula is a Lean definition (gen).  Lean
  proves that colourings satisfy gen.  The converse (a model of gen gives a colouring) is neither needed nor proved.

4. Files
--------
data/c_43_11_3.cnf.xz    base formula
data/cubes.txt           the 3,705 cubes, one clause line per cube
data/leaves.tsv          input table: cube, unit literals, SHA-256 of the leaf formula and of the stored DRAT proof,
                         SHA-256 of the DRAT proof of the solver run of 6 November 2026 (KST; public log)
data/certificates.tsv    result table: SHA-256 and size of formula, DRAT proof and LRAT proof, output of cake_lpr
data/cover.json, data/cover.lrat.xz    hashes and proof of the cover formula (the formula: src/make_cover.py)
certificates/*.tar.xz    (400 MB; not in the public repository: the owner's private archive repository, release
                         mac-finish-2026-12-01, and Drive archive)  the stored proofs NNNN.drat (binary DRAT).  Kind "compact" (2,185 leaves): core lemmas only,
                         from the archive of 26 November 2026 (KST; twelve of them were stored there with references to
                         clauses of the base formula and were expanded).  Kind "original" (1,520 leaves): no compact
                         proof was stored, this is the complete (short) proof of the solver.
                         The LRAT files that cake_lpr has read (22.7 GB) are not stored; drat-trim makes them again
                         from the DRAT proofs with the recorded SHA-256 (section 6).
src/                     certify.py (leaves), make_cover.py, controls.py (negative controls), check_texts.py,
                         slice_base.py, make_keydata.py (structure of the base formula, writes KeyData.lean),
                         verify_package.py (everything again), cycenc.c (encoder), third-party/drat-trim.c with licence
lean/                    Lean part without Mathlib:
                           Compose (composition), Dimacs (reader, printer), Base (included texts, cover, composition),
                           KeyData, Generator (the formula as a Lean definition), GenText (its texts, composition),
                           KeyCheck and KeyMeaning (forbidden differences), Soundness (Model, gen_sat)
lean-graph/              Lean part that uses Mathlib: Colouring (definition, symmetry reductions), Upper, Lower
native/                  Lean with native evaluation (optional): Check.lean (generic part, standard axioms), make_batch.py
                         and run_native.py (write and compile 149 batches), All.lean (assembly), Optimum.lean
logs/                    raw outputs:
                           first_run.txt, leaf_verdicts.jsonl.xz   first run of the leaves
                           verify_package.txt, second_run.jsonl.xz second run, from the packaged files
                           cover_verdict.txt, negative_controls.txt, tools.txt
                           lean_build.txt, lean-graph_build.txt    Lean builds from the packaged sources, with axioms
                           axioms.txt                              statements and axioms of the main results
                           kernel_replay.txt                       all declarations sent through the kernel again
                           source_scan.txt                         search for sorry, axiom, native_decide and the like
                           check_texts.txt                         SHA-256 of the Lean texts
                           closecheck_public_log.txt               the older coverage check on the public leaf log
                           archived_generic_lemmas_axioms.txt      axioms of two lemma files of November 2026
                                                                   (CyclicProofSoundness, CyclicFrontierSoundness)
                           regeneration.txt                        KeyData.lean, part?.txt and the base formula made again
                           native_batches.txt, native_optimum.txt, native_controls.txt     native part

5. Rebuild
----------
Used: Lean 4.24.0 (leanprover/lean4:v4.24.0), Mathlib v4.24.0 (revision f897ebcf72cd16f89ab4577d0c826cd14afaafc7),
cake_lpr (SHA-256 of the binary 2fee767af4478ed817f8bdf6feea5866e5e59f1f67c2a4477e98ee961612881d), drat-trim (compiled
from src/third-party/drat-trim.c with "cc -O2"), CaDiCaL 3.0.1 and lrat-trim (only for the cover proof), Python 3.
Put the folder certificates/ back first (it is listed in SHA256SUMS).  Run the commands on a copy of this folder: the Lean builds create .lake folders, and verify_package.py accepts no files
that are not listed in SHA256SUMS ("python3 -B" writes no cache files).  Do not run "lake update": the revisions of
Mathlib and its dependencies are fixed in lean-graph/lake-manifest.json.

  python3 -B src/verify_package.py --tools DIR --work EMPTY_DIR
      checksums, cubes, cover, and all 3,705 leaves: formula rebuilt, DRAT -> LRAT, cake_lpr (1.6 h of processor time);
      DIR contains the executables drat-trim and cake_lpr
  cd lean && lake build                        Lean part without Mathlib (one minute)
  cd lean-graph && lake build                  needs Mathlib v4.24.0 (lake exe cache get)
  cd lean-graph && lake env lean AxiomAudit.lean     statements and axioms
  cd lean && lake env lean --run Replay.lean Cyc43.Compose Cyc43.Dimacs Cyc43.Base Cyc43.KeyData Cyc43.Generator \
      Cyc43.GenText Cyc43.KeyCheck Cyc43.KeyMeaning Cyc43.Soundness
  cd lean-graph && lake env lean --run ../lean/Replay.lean Cyc43Graph.Colouring Cyc43Graph.Upper Cyc43Graph.Lower
  python3 -B src/check_texts.py --lean-dir lean --table data/leaves.tsv --cubes data/cubes.txt \
      --cover-sha 0080210e8277f09c10e61bb5f41b1232641fa469a045ab062b760fb4e5a491cc
  xz -dk data/c_43_11_3.cnf.xz; python3 -B src/make_keydata.py data/c_43_11_3.cnf KeyData.lean
      writes lean/Cyc43/KeyData.lean again (byte for byte); src/slice_base.py writes lean/data/part?.txt again
  python3 -B src/controls.py ...                  negative controls (arguments: see the head of the file)
  cd native && lake build && python3 run_native.py --base BASE.cnf --table ../data/leaves.tsv --cores DIR --tools DIR \
      --work EMPTY_DIR --log FILE              (1.1 h, about 10 GB below native/.lake; DIR of --cores: the unpacked proofs)
  native/Optimum.lean: compile it with a LEAN_PATH that lists the build folders (.lake/build/lib/lean) of native, lean,
      lean-graph and of Mathlib and its dependencies:  lean Optimum.lean

6. Second run
-------------
The whole package was checked again from the packaged files with src/verify_package.py (logs/verify_package.txt,
logs/second_run.jsonl.xz), with a drat-trim that was compiled anew from src/third-party/drat-trim.c: checksums of all
files, the cubes, the cover proof (cake_lpr: s VERIFIED UNSAT), and all 3,705 leaves.  Accepted by cake_lpr: 3,705 of
3,705.  LRAT files with the same SHA-256 as in the first run: 3,705 of 3,705
(22,693,618,092 bytes, 40,561,464 core lemmas, no RAT step).
After that run this file, several logs, lean-graph/AxiomAudit.lean and the native part were added; data/, certificates/,
src/, lean/ and the other files of lean-graph/ were not changed (logs/verify_package.txt therefore counts 61 files).
SHA256SUMS was then written again, and verify_package.py was run on the final folder with --step 500 (8 leaves).
