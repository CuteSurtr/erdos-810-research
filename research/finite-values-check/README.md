# Finite computations for Erdős problem 810: a fresh check of the archive

1 December 2026 (KST). One machine; Python 3.14, Node 26, Apple clang, nauty 2.8.9, CaDiCaL 3.0.1, lrat-trim, cake_lpr.

`M_k(n)` is the largest number of edges of a graph on `n` vertices whose edges can be coloured with `k` colours so that every
4-cycle (four different vertices a, b, c, d with edges ab, bc, cd, da) has four different colours; `M(n) = M_n(n)`. The colouring
need not be proper. This is the definition of `maxRainbowC4Edges` in the Lean module `BruteForce.lean`. "Good" below means that such a
colouring exists.

## Results and labels

Only two labels are used. **EXACT**: an exact computation done by at least two separately written programs with equal results.
**CERTIFIED**: cake_lpr printed exactly the line `s VERIFIED UNSAT` for a formula and a proof whose SHA-256 is recorded here.
Nothing here is Lean-checked, nothing has been reviewed by a person, and no novelty or priority is claimed.

| | Statement | Label |
| --- | --- | --- |
| A | All 107,324 distinct witnesses of the November archive are valid: 103,543 cyclic colourings (12 to 100 vertices) and 3,781 edge lists (palette 6 to 512). Number of vertices, palette, number of edges and number of 4-cycles are as recorded; each of the 1,498,340,743 four-cycles has four different colours. No failure of any of these. Read as *proper* edge colourings (edges with a common vertex different, not required by the definition) all cyclic ones pass, and 582 of the 3,781 edge lists do not (keys in `witnesses/not_proper_edge_lists.txt`). | EXACT |
| B | The 127 graphs stored in Lean modules (packed rows, orbit lists, edge lists: the 83-order catalog, the saved graphs, the eight cyclic graphs, the small certificates and `cert4` to `cert12`) are valid and have exactly the number of edges that the theorem states. 120 of them are proper; `cert4` to `cert9` and `cert11` are not. | EXACT |
| C | 11,801 archived colourings of 11,461 graphs with 13 vertices and 47 edges, 164,923 colourings written in October, and four further graphs are valid (not proper: 652 of the 11,801, 154,461 of the 164,923, none of the four). The nested graphs (23 orders, 512 to 6,332 vertices) and the expanded products and block constructions (36 graphs, 256 to 10,000 vertices) have the tabulated numbers of edges, colours and 4-cycles, every 4-cycle has four different colours, and all of them are proper. | EXACT |
| D | `M(n) = 5, 7, 11, 14, 17, 23, 30, 34, 40` for `n = 4, ..., 12`, attained by 1, 1, 1, 5, 45, 3, 2, 131 and 3,330 graphs (up to isomorphism). `M(13) ≤ 47`; with a witness of 47 edges, `M(13) = 47`. | EXACT |
| E | `M_10(9) = 24`, `M_11(10) = 30`, `M_12(11) = 36` (4, 2 and 1 graphs). | EXACT |
| F | The three archived formulas for `(n, e, k)` = (9,24,9), (9,25,10), (10,31,10) are unsatisfiable, and so are the two archived formulas (10,31,11) and (10,32,11) that October left undecided. Two other encoders give the same verdicts. 30 formulas in all. | CERTIFIED |
| G | Each of the 11 graphs that the enumerations refute without a clique (1 at (7,15), 1 at (8,18), 7 at (9,23), 2 at (11,35)) has no colouring: 11 small formulas. | CERTIFIED |

**What is not claimed.** CERTIFIED covers "this formula is unsatisfiable" only. The step from the formulas of F to `M(9) ≤ 23`, `M_10(9) ≤ 24`,
`M(10) ≤ 30`, `M_11(10) ≤ 30` is the encoding argument written below (and tested), not a checked proof; the formulas of G are written by `xgraphs.py`.
The programs of parts A to E are not verified programs. Nothing is said about Erdős problem 810 itself.

**Already public** (repository of problem 810, `bruteforce/RESULTS.md` and `bruteforce/results`): the values `M(4), ..., M(12)` and `M(13) = 47`, the counts
2, 131 and 3,330, the 13-vertex colourings and the large graphs of C, formulas for n = 9, 10, 11 checked with drat-trim, and the Lean catalogs of B. A text search on 1 December found in neither public
repository (the one of problem 810 at 997db9e, the Erdős–Szekeres one at c397989e9) a cake_lpr verdict for the formulas of F or G or this re-check of the witness archive.
All 38 cyclic source files are in the public repository; of the 2,588 edge-list source files 459 are on its remote branches (compared by blob id) and 2,129 are
not, so `witnesses/edges.txt.xz` is the portable copy of that data.

## A. The witness archive

`witnesses/cyclic.txt.xz`: one line `key n d g d g ...` per colouring: edges `{i, i+d mod n}` with colour `i+g mod n`.
`witnesses/edges.txt.xz`: one line `key n k u v c ...`. `key` is the SHA-256 of the archive's binary form; every key was recomputed.

* Two decoders (`extract_a.py`, `extract_b.js`) read the 38 + 2,588 archived JSON files (all present, all with the recorded SHA-256) and
  wrote byte-identical files. 103,550 places hold 103,543 distinct orbit lists; 3,782 named entries hold 3,781 distinct edge lists; the set
  of keys equals the two catalogs.
* Two checkers: `check_a.py` (Python; colours on the paths between opposite vertices) and `check_b.cpp` (C++; every 4-cycle listed once
  from the definition, six comparisons). Outputs byte-identical, SHA-256 in `witnesses/results.sha256`.
* Vertices, palette, edges and the number of 4-cycles agree with both ledgers of 23 November for every entry (103,543 + 103,543 cyclic
  entries, 1,281 and 3,087 edge lists, 559 construction inputs): 0 differences.
* Ledger entries marked invalid: 27 in the first ledger and 21 in the second one are construction inputs that were read with `n` colours although they use colour `n`. All 48 were found again by their keys:
  with `n+1` colours each of them is one of the checked witnesses (`logs/construction-inputs.log`; also all 559 places, 322 graphs, of construction inputs in the first ledger). So no ledger entry is left unexplained. (Ledger 2 also holds 60 rows that point to no file, 21 marked invalid and 39 valid; all 60 are
  readings of published lists with n colours, k = n + 1.)
* Repetitions. Seven orbit lists occur twice in the sources (n = 38, 42, 43, 47, 54, 56, 60), one edge list occurs twice. Under colour
  translation and multiplication by units the 103,543 cyclic colourings form 103,542 classes (two at n = 40 are equivalent). The 3,781 edge
  lists contain 2,955 different sets of coloured edges (826 repeat a set with another palette or order), 2,937 after renaming colours and
  2,905 different graphs.
* The texts given to the earlier checker in November (203 + 164 group receipts, named by the SHA-256 of their text) were rebuilt from the witness files of
  this check (`bind_receipts.py`): the same 367 names and counts. So this check and those receipts are about the same data.
* Properness is not part of the definition: all cyclic colourings are proper, 3,199 of the 3,781 edge lists are, 582 are not.
* 925 edge lists have a palette `k > n` (918 with `k = n+1`, 7 others). They are statements about `M(k)` (add isolated vertices), not about
  `M(n)`, unless at most `n` colours are used, which is so for 867 of them.
* A sweep over all 21,502 JSON files of the problem's working folders (13,448 different contents) without any catalog meets all witnesses except the 42 that are stored
  as affine lists. It reports 49 other tables: 25 valid construction inputs (read with `n+1` colours), 23 tables of a file of triple systems, which are not graphs (misread as coloured edges 14 of them would pass and 9 fail), and one
  witness that is in no catalog (a file of the public repository with 15 vertices, 65 edges and 16 colours; 490 four-cycles, valid, in `extra.txt.xz`).
* Every lower bound in `RESULTS.md` (69), the two release lists (74 and 63), the Lean catalog (83), `paper/tables/lower_bounds.tex` (95), and
  the two tables of 21 November (9 rows with numbers of 4-cycles, 13 rows with palettes) is attained by a checked witness. The rows 320, 384, 448 are
  induced subgraphs of the 512-vertex graph, as their table says, and have the stated number of 4-cycles. `lists/best_lower_bounds.tsv` gives the best checked witness for each order.
* Controls: 3,600 damaged witnesses; the two outputs are identical, and all 780 damages that must fail are rejected by both programs.

## B, C. Other stored graphs

`lean_a.py` and `lean_b.js` decode the packed rows, neighbour masks, colour classes, orbit lists and edge lists of the modules
`PublishedGraphCatalog/*`, `SavedGraphBounds`, `SmallGraphCertificates`, `Certificate28/34/106/128`, `CyclicOrbitCertificate`,
`OvernightWitnesses`, `BruteForce` (public branch `research/810-finish-20261201`, commit 997db9e): byte-identical results, 127 graphs, every
number of edges equal to the bound in the theorem, 16 further statements are aliases. Neighbour masks and colour classes agree with the rows.

The large graphs of C were expanded with the public programs (their fingerprints agree with the public tables where these give one) and checked with `check_big.cpp` (new)
and with the public verifiers `audit.c` and `audit_proper.c`; numbers in `logs/nested-constructions.log` and `logs/products-and-blocks.log`. They are not part of `rebuild.sh`; in the folder
`bruteforce/results/2026-11-21-0600` of the public repository: `python3 large/witness.py ../2026-11-21/certs.json 512 N large/spokes-*.rows.xz | check_big N` and
`python3 products/recipe.py N | product --emit | check_big N` (with `product` built from `products/product.cpp`; for the block constructions `affine/recipe.py` and `affine/lift.cpp`).

## D, E. Exhaustive computations

A subgraph of a good graph is good, so `M_k(n) ≤ m` follows if no graph with exactly `m+1` edges is good. Two edges conflict if they lie on a common
4-cycle; a graph is good if its conflict graph has a proper colouring with `k` colours.

* **n ≤ 10, all graphs.** `geng` (built again from the archived nauty 2.8.9 tarball, SHA-256 c97ab42b...; the binary equals the archived one) gives
  lists identical to the October lists, and the archived program `m810` gives identical results. `decide2.cpp` (other construction of the conflict
  graph, other clique search, exhaustive search over colour classes) agrees on every count. `verify_certs.py` checks every certificate of both programs
  from the definition (cliques of `k+1` conflicting edges, colourings). The lists are complete without trusting nauty: the number of lines equals the
  exact Burnside count (`polya2.py`) and `isocheck.cpp` shows that no two lines are isomorphic (different values of an invariant function;
  2,336 relabelling controls; a list with 50 repeated graphs is rejected). All graphs with at most nine vertices were run as well: counts equal to October.
* **n = 11.** Pruned generation (two archived programs): 131, 0, 0 graphs with 34, 35, 36 edges, all counters equal to the logs. Unpruned, 35 edges: 64 of 64
  shards with logs equal to October; 15,108,047 graphs, 15,108,045 refuted by a clique, 2 by search, three deciders (archived A and B, `decide2`).
  Unpruned, 34 edges: 24,630,887 graphs, 131 good. Both totals equal the Burnside counts. The 35-edge list is complete without
  trusting nauty: 15,108,047 different invariant values (155,754 relabelling controls); for the 34-edge list only the number of lines was compared.
* **Level by level.** If a good graph on `j` vertices has at least `f_j` edges, deleting a vertex of smallest degree leaves a good graph with at least
  `f_j - floor(2 f_j / j)` edges. `ext.c` (archived, uses nauty) and `levels2.cpp` (new, without nauty; duplicates are dropped only after an explicit
  isomorphism) give the same numbers of parents, children, good children and classes at every level for (n,e) = (9,23), (9,24), (10,30), (10,31), (11,34), (11,35),
  (12,40), (12,41) with `k = n` and for part E, and the level files of `ext.c` are byte-identical to the October files. (12,41): 67,452 last children, 66,877 refuted by a clique,
  575 by search.
* **Complements.** `geng` generates the missing pairs, pruned by `prune3.c` (new): 0 graphs for (11,35), (12,41), (13,48); 131 and 3,330 for (11,34), (12,40). The public
  checker A of 21 November gives the same for (12,40), (12,41), (13,48). For (13,48) `levels2` was run as well, without nauty: 5,965,301 children with 12 vertices
  (28,158 classes), 2,380,882 last children, none good.
* The lists of optimal graphs (`lists/`) from all methods are equal up to isomorphism (`samelists.cpp`), and equal to the October lists; a shortened list is recognised.

Remarks on the October records. `logs/u_n11_e35.out` of the n = 11 run prints `A_good=15108045`; this is a wrong column of the summary command, the
shard logs say `good=0`. The file `py_n9_e23.txt` of the n = 10 run is incomplete (6,830 of 10,120 graphs, no disagreement). The October lists of coloured graphs with at most nine vertices were
written before the program printed its "DSAT" lines; the colourings are identical.

**Not reproduced:** the partial level enumeration for 13 vertices and 47 edges (the October run stopped at 11 vertices; the value 47 is reached here by a witness and (13,48) is excluded, but the
graphs with 47 edges were not enumerated), the October shards of the pruned generation for (12,41) with `geng` on the graphs themselves (4 of 512 existed; the complement runs replace them), the unpruned run
over the 2,411,961,516 graphs with 12 vertices and 41 edges (public, four checkers), the Python cross-check of October with an external SAT library, and the formulas (11,35), (12,40), (12,41) that October left
undecided: for (11,35) one run of CaDiCaL on the formula of `enc3.py --max` was stopped after 10 minutes, result UNKNOWN (a proof would be many gigabytes); (12,41) was not tried;
(12,40) is satisfiable, since a coloured graph with 40 edges exists, but no model was computed from the formula. The public recipes for products and block constructions with more than 10,000 vertices were not expanded.

## F, G. Certificates

`enc1.py` is the archived generator; its five formulas (with k = 9, 10, 11) are byte-identical to the archived files. `enc2.py` is a second archived generator, `enc3.py` a third one
written for this check. `certificates/verdicts.tsv`: kind, name, SHA-256 of formula and of (trimmed) proof, number of lines equal to `s VERIFIED UNSAT`.

| n, e, k | enc1 formula (SHA-256) | enc1 | enc2 | enc3 |
| --- | --- | --- | --- | --- |
| 9, 24, 9 | df37a2b53e9ee6e3b825b5e1575c2f76f1cba7d67c3c1d8667abe5d2b9459002 | CERTIFIED | CERTIFIED | CERTIFIED |
| 9, 25, 10 | ee4cae4c6791b38cba4cd8087a6fde87c5a588e4f6d7c889ff57c9ed91fb26ae | CERTIFIED | CERTIFIED | CERTIFIED |
| 10, 31, 10 | 3583d477e2886b192165ac27fc79fef3e47a93c5903b77526a98c457e0317b8a | CERTIFIED | CERTIFIED | CERTIFIED (`--max`) |
| 10, 31, 11 and 10, 32, 11 | in `certificates/cnf11.sha256` | CERTIFIED | CERTIFIED | CERTIFIED (`--max`) |
| (4,6,4) (5,8,5) (6,12,6) (7,15,7) (8,18,8) | in `certificates/cnf.sha256` | CERTIFIED | CERTIFIED | CERTIFIED |

41 verdicts (30 for F, 11 for G). Negative controls: 75, none accepted. F: for every formula with n ≥ 9 and k ≤ 10, for (10,32,11), and for every encoder, the proof without its last clause, with one hint removed, with one literal
negated, and the unchanged proof with a weakened formula (edge counter switched off without moving clause numbers; CaDiCaL: satisfiable); for (10,31,11) the proof without its last clause; two proofs offered
for other formulas. G: the proof without its last clause, and the unchanged proof with a weakened formula (no conflicts for colour 0; CaDiCaL: satisfiable).
Positive controls: with one edge less (for k = 11: (10,30,11)) all 27 formulas are satisfiable and the decoded graphs pass both witness checkers.

Encoding (why an unsatisfiable formula gives the bound). Suppose a graph on n vertices with at least e edges has such a colouring. Label it so that the
adjacency matrix, read row by row, is largest (enc1, enc2, enc3 with `--max`) or smallest (enc3). Exchanging two labels i < j cannot improve it, and the first place where the
exchanged matrix differs shows that row i is lexicographically at least (at most) row j outside columns i, j: the vertex clauses hold. Rename the colours by first use
along the fixed edge order: the colour clauses hold. Set the pair, colour and "lie on a common 4-cycle" variables accordingly and the counter variables to the
true counts: all clauses hold. `sbtest.py` confirms the labelling step on all 1,251 graphs with two to seven vertices. A second route to `M(10) ≤ 30`: a vertex of degree at most 6
of a graph with 10 vertices and 31 edges can be deleted, which leaves 25 edges on nine vertices with ten colours, excluded by (9,25,10).

## Comparison with the Lean file `BruteForce.lean`

Read only here (SHA-256 aa3ef0db275ec10a1ac1640c17bad35d19ed8e79111a7f23ee31641815323de3; the copies in the two checkouts are equal): this comparison is a
reading, not a computation. The independent check of 1 December 2026 compiled the file; its theorems use the standard axioms only.

| n | 0 to 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Lean theorem | 0, 0, 1, 3 | = 5 | = 7 | = 11 | ≥ 14 | ≥ 17 | ≥ 23 | ≥ 30 | ≥ 34 | ≥ 40 |
| here | not computed | 5 | 7 | 11 | 14 | 17 | 23 | 30 | 34 | 40 |

All consistent. The upper bounds for n = 7, ..., 12 have no Lean theorem in that file; they are EXACT here, and for n ≤ 10 also CERTIFIED at formula level.
The Lean file has no statement that corresponds to (9,25,10) or to the formulas with eleven colours.

## Rebuild

```sh
export NAUTY=<built nauty 2.8.9>  TOOLS=<folder with cadical, lrat-trim, cake_lpr>
bash rebuild.sh <work folder>                 # everything, one process at a time; about 45 minutes, 7 GB of disk
bash rebuild.sh <work folder> witnesses       # parts: witnesses small eleven levels complement sat sat11 xgraphs
shasum -a 256 -c SHA256SUMS
```

On macOS set `SDKROOT` to an installed SDK if the compiler does not find the system headers. `HEAP` and `STACK` (megabytes) set the memory of cake_lpr. The recorded verdicts come
from runs with 1000 and 300; 34 of the 41 accepted ones (all but the six formulas with eleven colours and `enc3` at (10,31,10)) were obtained before with 3000 and 600 on byte-identical files,
and the independent check of 1 December 2026 re-ran all 41 at 3000 and 600 with identical formula and proof hashes.
Too little memory can only make cake_lpr stop without a verdict. `SKIP_ISO=1` leaves out the ten-minute completeness check of the 15,108,047 graphs, `SKIP_13=1` the ten-minute level run for 13 vertices. All parts were run from a frozen copy of this folder
(`logs/rebuild-*.log`; these two long steps are logged in `logs/n11-against-october.log` and `logs/n13.log`). The hash of the damaged witnesses depends on the Python version and is only printed.

Tools used: cake_lpr 2fee767af4478ed817f8bdf6feea5866e5e59f1f67c2a4477e98ee961612881d, cadical e12ecc8ce8a489394a2b7411e3fa264f037e4ceb2e615bab534158e19d04ac01,
lrat-trim fcb4fef7d7572ee3e1e9907efc3c471919845f0718637f59cc8d556534cb3b5a. `src/extract_a.py`, `extract_b.js`, `compare_ledgers.py`, `construction_inputs.py`, `bind_receipts.py`, `sweep.py`, `claims_check.py`, `lean_a.py`, `lean_b.js` need
the original archive or the public repository; their outputs are in `logs/`. `archived/` holds the October programs that were compiled again.

## Files

`witnesses/` data of parts A to C (`edge_sources.tsv.xz`: key, SHA-256 of the source file, entry), `lists/` optimal graphs in graph6 (`optimal_n_k_e.g6`) and the best checked lower bounds, `certificates/` formulas,
the three proofs of the archived formulas of F with k ≤ 10, the formulas and proofs of G, all hashes and verdicts (the other proofs are rebuilt by `sat` and `sat11`), `logs/` raw output, `src/` programs of this check, `archived/` October programs.

## Independent check (1 December 2026, KST)

A separate check inside the project (not a review by a person) re-ran the witness checks with a third program, the exhaustive runs
for n = 4 to 12 with its own decider and a rebuilt geng (same counts), and all 41 cake_lpr verdicts at 3000 and 600 with identical hashes.
It rejected nothing. Not repeated there: the 103,542 classes under colour translation and units, and the November group receipts.

