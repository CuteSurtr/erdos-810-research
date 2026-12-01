# Cyclic 56-point formula (k = 14): archived leaf refutations, a random sample checked with cake_lpr

1 December 2026 (KST)

Everywhere in this folder "closed" and "open", said of a cube or a branch, mean the status in the partition table of 24 November 2026, and nothing else
(see "What is not claimed"). The ten files above 5 MB, `certificates/proofs-00.tar` to `certificates/proofs-09.tar` (the packed proofs), are not in the public
repository (section 7).

## 1. Result and label

| part | accepted / run | label |
|---|---|---|
| archived leaf formulas (18,075): random sample of 300 | 300 / 300 | CERTIFIED for the 300 formulas |
| streamed leaf formulas (668): random sample of 30 | 30 / 30 | CERTIFIED for the 30 formulas |
| extra leaf formulas (17): all | 17 / 17 | CERTIFIED for the 17 formulas |
| further leaves, not part of the random sample (section 3 and section 4) | 57 / 57 | CERTIFIED for the 57 formulas |
| cover: base formula and the negations of all 19,045 cubes (18,760 closed and 285 open in the table of 24 November 2026) | 1 / 1 | CERTIFIED |
| the same with 27 clauses of the base formula only (recorded formula and recorded proof) | 1 / 1 | CERTIFIED |
| top-level branches with cover and all leaves: `-1`; `1,-2,-3,-4`; `1,-2,-3,4` | 58 leaves and 3 covers | every cover and every leaf CERTIFIED; that base formula + branch is unsatisfiable is the written argument in section 4 |

Mismatches: 0. Rejected: 0. Unknown: 0.

A leaf formula is the base formula (SHA-256 `7a96db2d27407c3b3f971800021e1d2f7c97ec58614e558820ce6256270b09ad`, 23,272 variables,
1,144,581 clauses, output of `cycenc 56 14 3`) together with the unit clauses of one cube. CERTIFIED means here: cake_lpr read the full
leaf formula and an LRAT proof and its standard output was exactly the line `s VERIFIED UNSAT`; the SHA-256 of the formula and of the
proof are in `data/results.tsv`. Exit codes were not used.

The label is for the individual formulas that were run, and for nothing else.

In the sample 80 of the 300 archive formulas, 7 of the 30 streamed formulas and 7 of the 17 extra formulas have one-step proofs (they are refuted by unit
propagation alone).

### What is not claimed

* Nothing is claimed about the leaves that were not run (17,773 of the archive class and 583 of the streamed class). No conclusion about them is drawn from the sample. They keep the
  labels they had: solver and drat-trim (or, for 117 rows of the public logs, a streamed cake_lpr run whose proof was not kept), and Lean
  with native evaluation.
* The 56-point statement is open. "285 open" is the status in the partition table of 24 November 2026 only: these 285 cubes have no refutation in that
  table. No attempt was made on them here, and no statement about their satisfiability is made or used here. The cover says only that a model of the base
  formula would satisfy one of the 19,045 cubes.
* Later records refute some of these 285 cubes. Local records of 25 November 2026 in the same archive folder as that table ("Direct frontier proofs",
  "Offset reflection"; not part of this folder) hold unconditional Lean refutations, with native evaluation, of 82 of them. The later public log of 1,033
  rows (branch `research-2026-11-07` of the repository erdos-810-research, drat-trim verdicts) refutes 86 of them, counted in the second check (section 8) by
  following the splits of the log. Together 97 of the 285 cubes are refuted by some record (none of these refutations is CERTIFIED), and 188 are refuted by no
  record that was found. None of these refutations is used here, and none was checked here. The 56-point statement stays open either way.
* Nothing is claimed about graphs or colourings. The encoder `cycenc.c` is not verified; every statement here is about DIMACS files.
* The recorded partition (table of 24 November 2026) is the one built on the 558-row log of 8 November 2026 plus 17 extra leaves. The later public log of
  1,033 rows refutes some of the cubes that are open in this table and splits others; that log is not used.
* CERTIFIED rests on cake_lpr (its correctness theorem is proved in HOL4; not repeated here), on the compiled binary, on the machine and on
  SHA-256. It is not a Lean statement; no Lean file was compiled or changed for this folder. The folder contains no Lean file, so no axioms audit applies.
* No novelty and no priority is claimed. Nothing here has been reviewed by a person.

## 2. Where the formulas come from

Variables (orbit d = 1..27, offset g = 0..55): `x(d,g) = 1 + 56(d-1) + g`, `p(d) = 1512 + d`, then auxiliary variables. A cube is written as a
list of tokens: `d` or `-d` is the literal `p(d)` or `-p(d)`, `d:g` is the literal `x(d,g)`.

Leaves that are closed in the recorded partition (table of 24 November 2026), three disjoint classes, together exactly the 18,760 closed cubes of that table:

| class | number | stored proof |
|---|---|---|
| archive | 18,075 | 15,631 compact binary DRAT proofs (core lemmas, kept as gzip, xz, or xz with references to clauses), 2,444 complete (short) gzip DRAT proofs of the solver |
| streamed | 668 | 667 compact binary DRAT proofs made on 24/25 November 2026 by new solver runs (the proofs of the original runs were not kept); one leaf (cube `1,2,-3,-4,2:4`) has no stored proof |
| extra | 17 | 9 LRAT proofs, 8 complete DRAT proofs (zstd), 24 November 2026 |

`src/make_table.py` built `data/leaves.tsv` from the local records of 24 to 26 November 2026 (these records are not part of this folder). It computed the SHA-256 of all 19,045 formulas "base + cube" again (hash only)
and required that they agree with the archive index, the catalogue of the streamed formulas, the journal of the extra leaves, the partition table,
the unit clauses in the index, and the 18,743 UNSAT rows for (n, k) = (56, 14) of the public leaf logs (repository erdos-810-research, `main` at
`a14758b`, log digests in `logs/make_table.txt`). All agreed. The base formula was written again with the public encoder: same SHA-256.

## 3. Sample

In every class the leaves are ordered by the SHA-256 of the text `cyc56sample-20261201:` followed by the SHA-256 of the
leaf formula (column `rank` of `data/leaves.tsv`). The sample is ranks 0-299 of the archive class, 0-29 of the streamed class and all 17 extra leaves.
The full run is the same command with larger rank ranges, so every completed prefix of ranks is itself such a sample.

That the sample was fixed before the first run rests on the fixed seed text and on file times of 1 December 2026 (KST): the leaf table was created at 06:36,
the first run started at 06:40. The table was written again at 06:49, during the runs; the ranks recorded in the runs equal the final ones.

Pipeline (`src/certify56.py`), one leaf at a time:

1. write the leaf CNF again (base formula, cube), compare its SHA-256 with the record;
2. unpack the stored proof, compare its SHA-256 with the record (for compact proofs of the archive class: the digest in the Lean receipts);
3. DRAT to LRAT with drat-trim (untrusted; its verdict is not used). A stored LRAT proof is used as it is;
4. cake_lpr on the full leaf CNF and the LRAT file; both files are hashed again after the check.

Verdicts are CERTIFIED, MISMATCH (a digest differs), REJECTED (cake_lpr refuses the proof) and UNKNOWN (time, memory, crash, no stored proof).
Flags: for the leaves cake_lpr was run with `--CML_HEAP_SIZE=1000 --CML_STACK_SIZE=200`, not with the 3000 and 600 that are the default of the scripts. The
recorded cover run (`data/cover.json`) and the branch covers (`data/branches.json`) were run with 500 and 100, as their peaks of about 580 MB (full formulas)
show, and so were a few small tests; with 1000 and 200 a cover run in the second check (section 8) had a peak of 1,081 MB. Too little memory can only make a
run fail. In the second check five leaves were repeated with 3000 and 600, among them the one with the largest archive proof (606 MB LRAT): all were accepted.

Of the 12 archive proofs that are stored with references to clauses (container DRATREF1) none falls into the sample; one of them (rank 2039) was run in
addition and is CERTIFIED. All streamed proofs of the kind `streamed-xz` use the same encoding.

Side check, by script only: for 386 of the 387 archive and streamed leaves that were run, the number of core lemmas that drat-trim reports equals the number of derived clauses in the Lean receipt of November 2026 (different: 1, not comparable: 0). The exception is the leaf of the cube `-1` (3,196 and 2,749 lemmas): its stored proof is a complete solver proof, and the Lean run of November used a proof that had been trimmed once before.

### Numbers

```
leaves with a record: 404, lines: 404

archive: sample of the first 300 ranks (of 18075 leaves); run: 300; not run: 0
  verdicts: {'CERTIFIED': 300}
  storage: {'archive-xz': 220, 'archive-gz': 46, 'kept-gz': 34}
  LRAT digests that could be compared with a recorded digest: 0 equal: 0
  steps with RAT: 0  core lemmas: 20613875  LRAT bytes: 12983665104
  processor time per leaf: mean 11.47 (standard error 0.97), median 6.47, largest 166.54, total 3441 s
  drat-trim: mean 9.58 (standard error 0.88), median 4.98, largest 147.46, total 2873 s
  cake_lpr: mean 1.75 (standard error 0.08), median 1.35, largest 17.49, total 526 s
  wall time per leaf (shared machine): mean 12.20 (standard error 1.02), median 6.94, largest 170.64, total 3661 s
  whole class by extrapolation: 57.6 h of processor time (two standard errors: 9.7 h)
  whole class by the recorded sizes (18075 leaves, 26663 MB packed): 53.0 h of processor time (0.97 s + 6.50 s per packed MB)
  LRAT per leaf: mean 43.3 MB, largest 606.2 MB

streamed: sample of the first 30 ranks (of 668 leaves); run: 30; not run: 0
  verdicts: {'CERTIFIED': 30}
  storage: {'streamed-xz': 23, 'streamed-gz': 7}
  LRAT digests that could be compared with a recorded digest: 30 equal: 30
  steps with RAT: 0  core lemmas: 2356388  LRAT bytes: 1465210389
  processor time per leaf: mean 14.15 (standard error 3.16), median 6.47, largest 66.15, total 425 s
  drat-trim: mean 11.84 (standard error 2.85), median 4.95, largest 59.54, total 355 s
  cake_lpr: mean 2.04 (standard error 0.27), median 1.37, largest 5.83, total 61 s
  wall time per leaf (shared machine): mean 16.12 (standard error 3.60), median 6.88, largest 74.08, total 484 s
  whole class by extrapolation: 2.6 h of processor time (two standard errors: 1.2 h)
  whole class by the recorded sizes (667 leaves, 1304 MB packed): 2.5 h of processor time (1.49 s + 6.18 s per packed MB)
  LRAT per leaf: mean 48.8 MB, largest 184.3 MB

extra: sample of the first 17 ranks (of 17 leaves); run: 17; not run: 0
  verdicts: {'CERTIFIED': 17}
  storage: {'extra-zst-lrat': 9, 'extra-zst-drat': 8}
  LRAT digests that could be compared with a recorded digest: 17 equal: 17
  steps with RAT: 0  core lemmas: 1640319  LRAT bytes: 2113558760
  processor time per leaf: mean 25.14 (standard error 9.43), median 1.80, largest 119.18, total 427 s
  drat-trim: mean 43.72 (standard error 15.51), median 39.78, largest 108.94, total 350 s
  cake_lpr: mean 4.24 (standard error 1.10), median 1.68, largest 15.60, total 72 s
  wall time per leaf (shared machine): mean 28.51 (standard error 10.61), median 2.25, largest 124.03, total 485 s
  whole class by extrapolation: 0.1 h of processor time (two standard errors: 0.1 h)
  whole class by the recorded sizes (17 leaves, 374 MB packed): 0.1 h of processor time (22.12 s + 0.14 s per packed MB)
  LRAT per leaf: mean 124.3 MB, largest 469.2 MB

further leaves (not part of the random sample): 57
  verdicts: {('archive', 'CERTIFIED'): 2, ('streamed', 'CERTIFIED'): 55}
  LRAT digests that could be compared with a recorded digest: 55 equal: 55
  processor time: 1328 s, LRAT bytes: 5359994714
```

## 4. Cover of the recorded partition

`data/cover.json`, `src/cover56.py`.

* full: base formula with the clause count raised by 19,045 and, for every cube, the clause of its negated literals
  (SHA-256 `ed35021651e5760800171cf4a0fecf39de9fce7fe78982c186e52dcdcb01342e`, 1,163,626 clauses). Proof made on 1 December 2026 (KST) with CaDiCaL and
  lrat-trim, `s VERIFIED UNSAT`. So every model of the base formula satisfies at least one of the 19,045 cubes (18,760 closed and 285 open in the table of
  24 November 2026).
* small: only the 27 clauses "orbit d present -> some offset" of the base formula (positions in `data/cover.json`) and the same 19,045 clauses
  (SHA-256 `d8de9883bf26fe48a56634f72d19a9092051a75e21eed85f5aaa02152856cde6`, the digest recorded on 24 November 2026), with the LRAT proof recorded then
  (SHA-256 `bece0add5c74874a974445a295cb56ff027db9ee98434d247842f5ce374ba86c`): `s VERIFIED UNSAT`.
* The cubes alone, without any clause of the base formula, are NOT a cover: the assignment "orbits 1 to 4 present, every other variable false" satisfies
  none of the 19,045 cubes (tested by `cover56.py`). Splitting an orbit into its 56 offsets uses the clause that a present orbit has an offset. So "pure
  cover" means here: cover modulo these 27 clauses (form "small"), and nothing more of the base formula is used.
* By script only (not CERTIFIED): the cubes form a complete split tree with 19,045 leaves and 792 inner nodes (784 below the nine top-level cubes);
  every inner node splits into `d`, `-d` or, for a present orbit d, into `d:0` ... `d:55`; only the offsets of the orbits 2 to 7 are split.
* The four top-level branches without a cube that is open in the table of 24 November 2026 (`-1`; `1,-2,-3,-4`; `1,-2,-3,4`; `1,-2,3,-4`): the cover of each
  branch by its 1, 1, 56 and 56 cubes, all closed in that table, is CERTIFIED in the same two forms (`data/branches.json`; formula: base formula, unit clauses
  of the branch, clauses of the negated literals of the cubes). Leaves below them that were run here: `-1`: 1 of 1 leaves CERTIFIED; `1,-2,-3,-4`: 1 of 1 leaves CERTIFIED; `1,-2,-3,4`: 56 of 56 leaves CERTIFIED; `1,-2,3,-4`: 5 of 56 leaves CERTIFIED.
  Where all leaves of a branch are CERTIFIED, "base formula + unit clauses of the branch" is unsatisfiable by the following argument, which no program
  has checked: a model of it would satisfy one of the cubes below the branch (cover), so it would be a model of the leaf formula of that cube. For the
  branches `-1` and `1,-2,-3,-4` the leaf formula is this formula itself, so its own verdict says it.

## 5. Negative controls

`logs/negative_controls.txt` (complete output of cake_lpr), `src/controls56.py`. 13 undamaged proofs were accepted, as they must be (seven leaves, one of every kind of stored proof; both cover formulas; the full cover formulas of the four branches of section 4). 110 damaged proofs, weakened formulas or misused proofs were tested and none was accepted; unexpected outcomes: 0. Of these, 17 test the pipeline itself: a negated cube literal and a changed bit of the stored proof end in MISMATCH, and a truncated DRAT proof (with the recorded digest replaced) is not CERTIFIED. 2 further tests were left out because the proof does not use the clause in question (lines "skip"). No solver was run on any damaged or weakened formula.

The four small branch cover formulas are not among these controls. In the second check (section 8) 20 damaged or weakened cases of them were tested, and all were refused.

## 6. Time, and the full run

Processor seconds per leaf (formula, unpacking, drat-trim, cake_lpr; shared machine). Every run took one leaf after the other, but two runs (A and B) worked in
parallel on 1 December 2026 (KST) from 06:40 to 07:11; the processor times per leaf are not affected:

| class | leaves | mean | standard error | median | largest |
|---|---|---|---|---|---|
| archive | 300 | 11.5 | 1.0 | 6.5 | 166.5 |
| streamed | 30 | 14.2 | 3.2 | 6.5 | 66.2 |
| extra | 17 | 25.1 | 9.4 | 1.8 | 119.2 |

In the archive class drat-trim took 83 % and cake_lpr 15 % of the time. Observed peak memory: drat-trim 614 MB, cake_lpr 1080 MB (heap and stack are limited by the flags).
Estimate for the whole archive class: 58 h of processor time (mean of the sample, two standard errors 10 h), or 53 h by a straight line in the recorded proof sizes; streamed class: 2.6 h.

Full run (resumable: the same command again skips the leaves that are already CERTIFIED in the output file; a run that was stopped loses at most one
leaf). `ARCHIVE`, `COVERAGE` and `KEPT` are the folders "Cyclic archive recovery", "Cyclic coverage" and the folder of the kept gzip proofs
(`bruteforce/results` of the 810 working copy); `TOOLS` contains `drat-trim` and `cake_lpr`. Four processes; a process needed at most 1.5 GB in the
runs made so far (an observed peak, not a bound):

```
(work in a folder outside of the package; P = the package folder: verify_package.py accepts no files that are not listed in SHA256SUMS)
xz -dkc P/data/c_56_14_3.cnf.xz > base.cnf; xz -dkc P/data/leaves.tsv.xz > leaves.tsv
for k in 0 1 2 3; do
  python3 -B P/src/certify56.py --base base.cnf --table leaves.tsv --tools TOOLS --work work$k --out full-$k.jsonl \
    --heap 1000 --stack 200 --archive "$ARCHIVE" --coverage "$COVERAGE" --kept "$KEPT" \
    --select archive:$k-18074:4 --select streamed:$k-667:4 --select extra:$k-16:4 &
done; wait
python3 -B P/src/summary56.py --table leaves.tsv --runs full-?.jsonl --sample archive:18075 --sample streamed:668 --sample extra:17
```

The observed peak is well supported: the sample contains the largest packed proof of the archive class; 8 streamed leaves have larger packed proofs than the largest
streamed one that was run, but all of them are smaller than that archive proof.
A leaf that ends as UNKNOWN for lack of memory is to be run again with `--heap 3000 --stack 600` (cake_lpr says "heap space exhausted" or "stack space
exhausted"; a test of this classification is in `logs/heap_test.txt`). Restart after a kill in the middle of a leaf: tested, `logs/resume_test.txt`.
One streamed leaf (rank 332, cube `1,2,-3,-4,2:4`) will end as UNKNOWN, because no proof of it is stored; it needs a new solver run
(recorded size of the LRAT proof: 3.3 GB).

## 7. Files

```
data/c_56_14_3.cnf.xz     base formula
data/leaves.tsv.xz        the 18,760 leaves that are closed in the table of 24 November 2026: class, rank, cube, unit literals, SHA-256 of formula and
                          stored proof, public log row
data/cubes.tsv.xz         all 19,045 cubes (column status: closed or open in that table) with the SHA-256 of "base + cube"
data/results.tsv          one row per leaf that was run (sample and further leaves): verdict, SHA-256 of formula, stored proof and LRAT proof, output of cake_lpr
data/cover.json, cover_full.lrat.xz, cover_small.lrat.xz       cover
data/branches.json, branchK_full.lrat.xz, branchK_small.lrat.xz   covers of the four closed branches (K = 0..3)
certificates/*.tar        the stored proofs of the 347 sampled leaves as NNNNN.drat.xz or NNNNN.lrat.xz (NNNNN = column idx); the proofs of the further leaves
                          are not packed; these ten files are not in the public repository (see below)
src/                      certify56.py (pipeline), cover56.py, roots56.py, controls56.py, summary56.py, make_table.py, pack_proofs.py,
                          verify_package.py, cycenc.c (encoder, public source), third-party/drat-trim.c with its licence
logs/                     leaf_verdicts.jsonl (one line per run), summary.txt, cover.txt, branches.txt, negative_controls.txt,
                          make_table.txt, tools.txt, verify_package.txt, second_run.jsonl, resume_test.txt, heap_test.txt
```

The LRAT files that cake_lpr has read are not stored (16.6 GB for the sample); drat-trim makes them again with the recorded SHA-256.

The words "closed" and "open" in the data files, scripts and logs (for example in `data/cubes.tsv.xz`, `data/cover.json`, `logs/make_table.txt` and
`logs/verify_package.txt`) also mean the status in the table of 24 November 2026.

### Files that are not in the public repository

The files above 5 MB are not in the public repository. They are the ten tar files with the packed proofs:

| file | bytes |
|---|---|
| `certificates/proofs-00.tar` | 80,384,000 |
| `certificates/proofs-01.tar` | 88,760,320 |
| `certificates/proofs-02.tar` | 89,651,200 |
| `certificates/proofs-03.tar` | 25,692,160 |
| `certificates/proofs-04.tar` | 89,251,840 |
| `certificates/proofs-05.tar` | 86,149,120 |
| `certificates/proofs-06.tar` | 89,886,720 |
| `certificates/proofs-07.tar` | 46,807,040 |
| `certificates/proofs-08.tar` | 89,917,440 |
| `certificates/proofs-09.tar` | 40,908,800 |

Together 727,408,640 bytes. They are kept in the owner's private archive repository (release `mac-finish-2026-12-01`) and Drive archive. They are listed in
`SHA256SUMS`, so a download can be checked: with the ten files in `certificates/`, `shasum -a 256 -c SHA256SUMS` must report `OK` for all 49 files. Without them
it reports exactly these ten as missing (`FAILED open or read`); `shasum -a 256 --ignore-missing -c SHA256SUMS` checks the other 39 only.

Without the ten files the encoder step and cover56.py of section 8 can be run; verify_package.py stops at its first step (it requires every listed file), and
certify56.py with `--proofs` and controls56.py need the packed proofs. So the 347 leaf verdicts cannot be checked again from the public files alone.

## 8. Rebuild

Used: cake_lpr (SHA-256 of the binary `2fee767af4478ed817f8bdf6feea5866e5e59f1f67c2a4477e98ee961612881d`), drat-trim (compiled from
`src/third-party/drat-trim.c` with `cc -O2`), CaDiCaL 3.0.1 and lrat-trim (only to make the cover proofs; not needed below), Python 3, xz. DIR is a folder
with the executables `drat-trim` and `cake_lpr`. The ten files of section 7 must be in `certificates/`.

```
shasum -a 256 -c SHA256SUMS
cc -O2 -o DIR/drat-trim src/third-party/drat-trim.c
python3 -B src/verify_package.py --tools DIR --work EMPTY_DIR --cc --heap 1000 --stack 200      (everything; --step N: every N-th leaf; about 70 minutes of processor time)
```

Single steps, in a folder outside of the package (P = the package folder; the line with `certificates`, certify56.py and controls56.py need the ten files):

```
cc -O2 -std=c11 -o cycenc P/src/cycenc.c && ./cycenc 56 14 3 base.cnf && shasum -a 256 base.cnf
xz -dkc P/data/leaves.tsv.xz > leaves.tsv; xz -dkc P/data/cubes.tsv.xz > cubes.tsv
for f in cover_full cover_small branch0_full branch1_full branch2_full branch3_full; do xz -dkc P/data/$f.lrat.xz > $f.lrat; done; gzip -c cover_small.lrat > All.lrat.gz
mkdir proofs; for f in P/certificates/*.tar; do tar xf $f -C proofs; done
python3 -B P/src/certify56.py --base base.cnf --table leaves.tsv --tools DIR --work work --out again.jsonl --proofs proofs \
    --heap 1000 --stack 200 --select archive:0-299 --select streamed:0-29 --select extra:0-16
python3 -B P/src/cover56.py --base base.cnf --cubes cubes.tsv --recorded-lrat All.lrat.gz --full-lrat P/data/cover_full.lrat.xz --tools DIR \
    --work work --out cover.json --heap 1000 --stack 200
python3 -B P/src/controls56.py --base base.cnf --table leaves.tsv --cubes cubes.tsv --cover-lrat cover_full.lrat --cover-small-lrat cover_small.lrat \
    --branches . --tools DIR --work work --out controls.txt --proofs proofs --heap 1000 --stack 200 --leaves 10201,18647,3732,7725,10882,10903,14817
```

Without `--full-lrat`, cover56.py makes the proof of the full cover again (DIR then also needs `cadical` and `lrat-trim`). roots56.py made `data/branches.json` from
the local partition record of 24 November 2026, which is not part of this folder; the branch formulas and proofs are checked again by verify_package.py.

Not re-checkable from this folder alone: the further leaves (not in the sample). Their verdicts and digests are in `data/results.tsv` and
`logs/leaf_verdicts.jsonl`, but their proofs are not packed; certify56.py checks them with `--archive`, `--coverage` and `--kept`.

### Second run

The folder was checked from its own files with `verify_package.py --step 10 --cc` and a drat-trim that was compiled anew from `src/third-party/drat-trim.c`
(`logs/verify_package.txt`, `logs/second_run.jsonl`): checksums, base formula written again by the encoder, digests of all 19,045 formulas, split tree, order
of the sample, both cover proofs, and every tenth packed leaf: 35 of 35 accepted by cake_lpr, 35 of 35 LRAT files with the same SHA-256 as in the first run.
The other 312 packed leaves were checked once, before packing (the packed proofs have the SHA-256 that was checked then); they were run a second time in the
second check below. The negative controls in `logs/negative_controls.txt` were run from the packed proofs with the same newly compiled drat-trim.
After that run the following was changed or added: the results of the further leaves (`data/results.tsv`, `logs/leaf_verdicts.jsonl`, `logs/summary.txt`), the test of the
cubes without the base formula (`src/cover56.py`; `data/cover.json` written again, same digests), the check of the branch covers in `src/verify_package.py`,
`logs/resume_test.txt`, `logs/heap_test.txt`, this file and `SHA256SUMS`. Two packed proofs (00854 and 09068) were compressed again with another xz setting; their unpacked
SHA-256 is the recorded one. The other packed proofs were not changed, and the other scripts were not changed then (later changes: end of this section).

`src/pack_proofs.py` (xz preset 3) does not reproduce four members of the tar files byte for byte: 00854 and 09068 match preset 4, 07855 and 14766 have a
dictionary of 16 MiB. The unpacked SHA-256 is right in all 347.

### Second check

On 1 December 2026 (KST) the folder was checked once more by program, with separately written scripts (these scripts and their logs are not part of this
folder; same cake_lpr binary, drat-trim compiled anew from the same source). Every formula was rebuilt (base formula with the public encoder, cubes from the
original partition table), and all 404 leaves were run again: the 347 packed ones from the packed proofs, the 57 further ones from the archive folders. In all
404 cases the output of cake_lpr was exactly `s VERIFIED UNSAT`, the SHA-256 of formula, stored proof and LRAT file were those of `data/results.tsv`, and a
second LRAT checker written for this check (RUP steps only) accepted the proof too. So all 347 packed leaves have now been run a second time, outside this
folder. Both cover formulas and the eight branch cover formulas were rebuilt with equal digests, and both checkers accepted their proofs.
`verify_package.py --step 60 --first 11 --cc`, run from a copy of the folder, ended with exit code 0 (6 of 6 leaves, both covers and all branch covers
CERTIFIED). Not repeated: the restart after a kill with signal 9 (only the script and the log were read) and the full run of section 6, which has not been made.

### Changes after the second check

On 1 December 2026 (KST) the wording of this file and the comments (docstrings) of six scripts (cover56.py, roots56.py, controls56.py, make_table.py,
pack_proofs.py, verify_package.py) were corrected, and `SHA256SUMS` was written again. The code of the scripts is the same (equal syntax trees apart from the
docstrings). The data files, the packed proofs, the logs and the other sources were not changed.

## 9. Relation to public records

The leaf logs are public in the repository erdos-810-research (`bruteforce/results`: PUSH2/N56, RESUME_20261106, MAC_20261106, LINUX_20261108): 18,626 of the
18,743 rows carry a drat-trim verdict, 117 rows a cake_lpr verdict of a streamed run. The repository of the Erdos-Szekeres results (commit `c397989e9`)
contains nothing about this formula. The proofs, the partition table, the cake_lpr verdicts of this folder and the cover certificates were found
in neither repository (a search over all branches of the local clones, 1 December 2026 (KST)). This was confirmed only in the local clones (the
Erdos-Szekeres repository at `c397989e9`, all local refs of the 810 repository); nothing was fetched.
