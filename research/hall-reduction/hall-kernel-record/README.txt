g(n;7,4) on sixteen, seventeen and eighteen points without native evaluation (Erdős problem 810, Hall reduction)
================================================================================================================
1 December 2026 (KST).  No person has reviewed this record.

g(n;7,4), in Lean sevenFourNumber n, is the largest number of triples on n points such that every seven points contain
at most three of the triples.

1. Results
----------
Lean theorems of the library HallKernel (Lean 4.24.0, Mathlib v4.24.0).  They take no verdict as a hypothesis, and their
axioms are exactly propext, Classical.choice, Quot.sound (raw output: results/print-axioms.log).  Label: Lean-checked.

  Erdos810.HallKernel.sevenFourNumber_sixteen             g(16;7,4) = 18
  Erdos810.HallKernel.sevenFourNumber_seventeen           g(17;7,4) = 21
  Erdos810.HallKernel.sevenFourNumber_eighteen_upper      g(18;7,4) <= 24
  Erdos810.HallKernel.sevenFourNumber_eighteen_interval   23 <= g(18;7,4) <= 24
  Erdos810.HallKernel.linear_21_of_32                     in a family of 32 triples on 21 points such that every seven
                                                          points contain at most three of them, any two triples share
                                                          at most one point

linear_21_of_32 is conditional: no such family is known here (Lean has g(21;7,4) >= 30), and the question whether one
exists stays open.  The theorems leave the two values 23 and 24 for g(18;7,4).

The modules SixteenPoint* and EighteenPoint* of the package prove these results with native evaluation (their axioms
contain Lean.ofReduceBool and Lean.trustCompiler).  They are kept as they are.  Except for the interval, which is new,
the statements above are, as terms, the statements proved there (HallKernel/Compare.lean).

Steps, not separate results: nine theorems, from degree_sequence_18_25 to exists_eighteen_normal, speak about families
of 25 triples on 18 points.  Such families do not exist by sevenFourNumber_eighteen_upper, so these theorems say nothing
about any existing family.  They belong to the proof of g(18;7,4) <= 24: with the hypothesis that g(17;7,4) = 21 seven of
them are steps of that proof (HallKernel/EighteenStructure.lean), and unique_star_bridge and
star_bridge_meets_at_most_two are not used in it.  No normal form on sixteen or on eighteen points exists either
(no_sixteen_normal, no_eighteen_normal); exists_eighteen_normal says only that a family of 25 triples would give some
normal family.

2. How it is proved
-------------------
Two CNF formulas, the cores, are refuted.  For n = 16 a family of 19 triples and for n = 18 a family of 25 triples would
give a satisfying assignment.

  sixteen/core.cnf    21,430 clauses, 4,036 variables occur (header: 6,433); proof: 11,420 derived clauses, 1,367,377 hints
                      SHA-256  456ce5f87c70128f2513e4430b16b03529624ea2ef49cdf6a30e7ea50e421b07
            core.lrat          da4f2cb108bc8b65c59ef66a337321af249fe197b9d63f41a0da4fea22085cf2
  eighteen/core.cnf   14,653 clauses, 222 variables; proof: 15,782 derived clauses, 454,986 hints
                      SHA-256  ce73683f3415a7e24a9be023fd3293bf9acbebe626f09f5b1b9d166b44200124
            core.lrat          4eb898f909ca4468e70d9db18f649d7352bba4dc38d447289987bfc6e7ba22f5

(a) CERTIFIED: cake_lpr (SHA-256 of the binary 2fee767af4478ed817f8bdf6feea5866e5e59f1f67c2a4477e98ee961612881d) prints
    exactly "s VERIFIED UNSAT" for both cores.  Five damaged certificates for each core are rejected
    (results/certificates).
(b) Lean-checked: sixteen_refuted : SixteenCore.Refuted and eighteen_refuted : EighteenCore.Refuted.  An LRAT checker
    with a soundness proof (HallKernel/Lrat.lean) is evaluated by the kernel on all 27,202 derived clauses.  The ten
    damaged certificates of (a) are rejected by the same command (results/damaged), and a second kernel pass accepts
    the compiled library (results/recheck.log).
(c) Lean-checked: the families in question satisfy every clause of the cores.  The kernel evaluates bit masks for this
    (options, permutations, all 21,430 and all 14,653 reasons); damaged input is rejected (HallKernel/Controls.lean).
(d) Lean-checked modulo the two CERTIFIED verdicts, with the link to the files as below: the theorems named *_of in
    HallKernel/Numbers.lean take SixteenCore.Refuted and EighteenCore.Refuted as hypotheses.  The results of section 1 do
    not need this form.

Outside the Lean kernel: that the Lean formulas are the files core.cnf is a program check, not a kernel theorem
(binding/, results/binding).  The string literal in the older modules has the SHA-256 of the file, and so have the parsed
value and the formula decoded from the compiled constant when they are printed as DIMACS.  The results of section 1 do
not depend on it.

The 43 native theorem entries of the package (25 public, 11 private, 7 generated), see audit/native-theorems.tsv: for 21
there is a theorem with standard axioms of the same type (all 21 pairs are checked in HallKernel/Compare.lean), six are
reformulated, nine are private helpers with corresponding helpers (conflict_sound corresponds to pairOK_sound together
with quadOK_sound), seven are parts of native_decide.  The six reformulated ones speak about constants that are parsed
from text by String functions, where kernel evaluation got stuck; the results of section 1 do not need them.

3. Counts
---------
A theorem entry is a constant of a compiled module that is a theorem.  Most entries are generated by the elaborator, so
these numbers are not numbers of theorems written in the sources.  Three kinds: public + private + generated.

  library HallKernel                     20 modules      873 =   153 +  57 +    663    all standard
  package without HallKernel            257 modules   17,906 = 1,025 + 275 + 16,606    17,863 standard, 43 native, 0 other
  older objects                         232 objects   17,708 =   903 + 283 + 16,522    17,665 standard, 43 native, 0 other
    of these with a source file         231 objects   17,641
  degree receipt                          9 modules      157 =    41 +   7 +    109    all standard

"Standard" means that the axioms are among propext, Classical.choice, Quot.sound.

The package audit (results/audit-package) is an audit over mixed objects and not a build receipt: 218 compiled files
of the package build, 36 compiled by the audit program (compile.log is the output of the earlier run that compiled them;
"theorems" in its last lines means theorem entries), and 3 taken from the older objects, with equal sources (ProfileSigns
of 20 November, CensusImprovements and LargerTripleBounds of 24 November).  At the time of the check of section 5 the
numbers were 217, 36 and 4: Certificate128 was compiled in the package in between, and its compiled file is the same as
the older one.  Ten of the 36 were compiled against the older object of ProfileSigns.  The Lake traces of the 218 files
record the current sources, imports and data (objects.tsv).  Of the 45 that were compiled between 03:25 and 03:29, the
check of section 5 made 14 in its own build and 31 by compiling them again, byte for byte the same (Order055 only with
the lakefile option -DElab.async=false).

The older objects (results/audit-older-objects; a build folder of 19 to 24 November 2026: 181 objects of 24 November, 50
of 20 November, 1 of 19 November): the audit ends with exit code 3 and is incomplete.  CutCoefficientSigns (20 November,
67 theorem entries) has no source file, and OddStarParity was compiled before the imports of SaturatedTripleStar changed.
The degree receipt has OddStarParity compiled from the current sources.

4. Larger lower bounds (extra/)
-------------------------------
The thirteen lower bounds of LargerTripleBounds and CensusImprovements (from g(21;7,4) >= 30 to g(30;7,4) >= 56) are
proved again in small kernel pieces, with standard axioms (results/extra; about ten minutes, up to 5 GB).  A compile of
LargerTripleBounds was stopped above 22 GB without finishing.  compare.log compares the statements with the older
objects of these two modules.

5. Check, and what is not known
-------------------------------
A separate check on the same day accepted the results of sections 1 to 4.  It consisted of a rebuild from a copy, the
statements written out with Mathlib notions only, audits and controls of its own, an LRAT checker written for it, new
solver proofs certified by cake_lpr, a test of both encodings in Python, and a replay of a patched copy of the LRAT part
with the kernel of Lean 4.36.0.  It asked for seven corrections of wording and tools and for corrected labels.  These are
applied in this version, and the files were built and run again (section 7); the check was not repeated on them.

Unknown, or not reproduced by that check: a complete fresh build of the package; Certificate128, ProfileSigns,
CensusImprovements and LargerTripleBounds as built from the current sources; its own compile of IteratedSigns7 and
IteratedSigns8; a kernel theorem that links Refuted to the text of core.cnf.

6. Files
--------
In the package research/hall-reduction the library is HallKernel.lean and HallKernel/, the data are the files of the
package in sixteen/ and eighteen/, and everything else is in research/hall-reduction/hall-kernel-record.  In the separate
record folder all of it lies together, with a copy of the data in data/.  The library sources are the same in both.

HallKernel.lean            overview of the library
HallKernel/                Lrat, LratLoad (LRAT checker), SixteenCore, EighteenCore (formulas), SixteenReplay,
                           EighteenReplay (refutations), Bits, Chunks, SixteenOptions, SixteenSymmetry, SixteenRules,
                           SixteenSoundness, EighteenStructure, EighteenOptions, EighteenSoundness (finite checks),
                           Numbers, Unconditional (results), Controls, Compare
lakefile-addition.toml     the section of the lakefile for the library
rebuild.sh                 builds HallKernel from the package sources and checks it again (steps in its header)
audit/                     Audit.lean (axioms of every theorem entry), Objects.lean (do the compiled files belong to the
                           current sources), run_audit.sh, complete_audit.py, PrintAxioms.lean, Recheck.lean (second
                           kernel pass), native-theorems.tsv
binding/                   check that the Lean formulas are the two DIMACS files
certificates/              cake_lpr on both cores, and the damaged certificates
controls/                  the damaged certificates against the kernel replay
extra/                     the thirteen larger lower bounds in small pieces
receipts/                  degree-receipt.json: nine degree modules compiled from the current sources
results/                   outputs: lake-build.log, print-axioms.log, recheck.log, rebuild-output.log, data-sha256.txt,
                           replay-progress-*.txt (from the same build), audit-hallkernel/, audit-package/,
                           audit-older-objects/, binding/, certificates/, damaged/, extra/
SHA256SUMS                 all other files (in the package also the library and the data files)

7. Rebuild
----------
PKG is the folder research/hall-reduction with .lake/packages (Mathlib compiled for Lean 4.24.0), CAKE the cake_lpr
binary, OLD a folder of the package with an earlier build; WORK and OUT are new folders.

  shasum -a 256 -c SHA256SUMS
  LEAN_NUM_THREADS=1 sh rebuild.sh PKG WORK CAKE
      builds HallKernel and makes results/audit-hallkernel, binding, certificates, damaged and the logs; it ends with
      "all steps finished".  About ten minutes and up to 7 GB for the build, twenty minutes for the rest.
  sh audit/run_audit.sh PKG OUT 25
      axiom audit of the compiled files of a package; exit code 3: a source without a compiled file, a compiled file
      without a source, or one that does not belong to the current sources.  results/audit-older-objects is the output
      for OLD.
  python3 -I audit/complete_audit.py PKG OLD WORK OUT --from-old ProfileSigns CensusImprovements LargerTripleBounds
      results/audit-package (made before HallKernel was added to the package)
  python3 -I receipts/refresh_receipts.py PKG WORK degree-receipt.json TripleIncidence DegreeDefect LinearDegreePacking \
      CensusDegreeProfile CensusDegreeFourteen SaturatedPairs SaturatedTripleStar OddStarParity DiamondPacking
  sh extra/check_extra.sh PKG OUT
      results/extra; the comparison of the statements is made if LargerTripleBounds and CensusImprovements are compiled
      in PKG (here: OLD)
  sh certificates/certify_cores.sh CAKE DATA OUT
      the two certificates alone; DATA is the folder that holds sixteen/ and eighteen/

rebuild.sh covers HallKernel, its audit, the link to the files, the two certificates, the controls and the second kernel
pass; the package audit, the audit of the older objects, the receipt and extra/ have the commands above.

Recorded runs of 1 December 2026 (KST), one processor thread, after the corrections:
  08:52 to 09:23   rebuild.sh, exit code 0, "all steps finished", largest process 7.0 GB
  09:23 to 09:24   run_audit.sh for OLD, exit code 3 (section 3)
  09:24            complete_audit.py, exit code 0; the 36 files of compile.log were used again and not compiled again
  09:24 to 09:27   refresh_receipts.py, exit code 0; the same as the receipt of 05:06 apart from date, hash of Audit.lean
                   and the line of the audit
  09:27 to 09:35   check_extra.sh for OLD, exit code 0
  09:35 to 09:43   in the package itself: lake build HallKernel, exit code 0; all 62 compiled files are byte for byte
                   those of rebuild.sh; PrintAxioms.lean prints the lines of results/print-axioms.log; run_audit.sh for
                   the 20 modules of HallKernel, exit code 0
Compared with the first version the statements, all theorem tables (theorems.tsv, native.tsv) and print-axioms.log are the
same.  Of the 62 compiled files of the rebuild 55 are byte for byte those of the first version; the other seven are the
modules with corrected texts (HallKernel, EighteenCore, EighteenStructure, Numbers, SixteenCore, Unconditional) and
Compare, which has one more pair.  After these runs only comment lines were changed, in extra/check_extra.sh,
audit/complete_audit.py and audit/PrintAxioms.lean (the last was run again in the package, with the same output).
