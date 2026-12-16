# Erdős #810 Computational Discovery & Lean 4 Formalization Findings

Directory: `computational/` (Lean 4 formalizations, SAT/LRAT/DRAT proof manifests, and empirical probes).
Environment: Linux x86_64, 32 logical CPUs, 53 GiB available RAM, Lean 4.24.0, CaDiCaL, Kissat, `drat-trim`, `cake_lpr`.

## 1. Zero-`sorry` Pure Lean 4.24.0 Formalizations

All four modules are completely self-contained in pure Lean 4.24.0 (zero external dependencies, zero `sorry`/`admit`, zero `native_decide`, zero warnings, standard axioms only `{propext, Classical.choice, Quot.sound}`; 35 audited theorems/constructions total).

### 1.1 `computational/lean/AffineRainbowC4.lean` (8 proved theorems)
1. `BipartiteColoring.allC4Rainbow_iff_opposite`: For any proper bipartite coloring, every $C_4$ is rainbow iff opposite edges of every $C_4$ have distinct colors.
2. `BipartiteColoring.pair_inequality`: Formal proof of the `AFFARB` §4.4 pair inequality
   $$\mathrm{sharedColors}(x_1, x_2) + 2\,\mathrm{commonCols}(x_1, x_2) \le \deg(x_1) + \deg(x_2)$$
   for any proper rainbow-$C_4$ bipartite graph and distinct rows $x_1 \neq x_2$.
3. `BipartiteColoring.global_counting_bound`: Summing over all ordered pairs $x_1 \neq x_2$ yields
   $$\sum_c |E_c|(|E_c| - 1) + 2 \sum_y \deg(y)(\deg(y) - 1) \le 2(m - 1)|E|.$$
4. `AffineConfig.toBipartite_isProper`: Every simple affine partial-map coloring ($x \mapsto a x + \beta(a)$ over $\mathbb{F}_p$) is automatically proper.
5. `AffineConfig.rainbow_iff_four_clause`: Exact soundness & completeness of the 4-literal SAT/CP-SAT encoding (`AFFQ`, `AFFARB`, and our point-variable encoder).
6. `AffineConfig.symmetry_preserves_valid`: Exact soundness of the full affine symmetry group $(x, y) \mapsto (ux + v, sy + t)$, $a \mapsto (s/u)a$ (`AFFARB` §4.2), preserving simplicity, rainbow-$C_4$ validity, and incidence count $m$.
7. `betaZero_origin_isolated`: When $\beta \equiv 0$, row $0$ and column $0$ carry at most the single edge $(0, 0)$, which lies on no $C_4$.
8. `betaZero_iff_torusSquareFree`: Exact equivalence between simple $\beta \equiv 0$ affine rainbow-$C_4$ colorings on $\mathbb{F}_p$ (with primitive root $g$) and axis-parallel square-free subsets of the torus $\mathbb{Z}_{p-1}^2$ (`AFFQ` §6.1), establishing $m_{\max}(\beta \equiv 0, p) = 1 + \mathrm{sq}(p - 1)$.

### 1.2 `computational/lean/TorusAndDiamond.lean` (13 proved theorems / kernel witnesses)
1. `torusTranslate_preserves`: Torus translations $(i, j) \mapsto (i + a, j + b) \bmod n$ preserve `TorusSquareFree` and cardinality.
2. `torusScale_preserves`: Simultaneous unit scalings $(i, j) \mapsto (ui, uj) \bmod n$ ($\gcd(u, n) = 1$) preserve `TorusSquareFree` and cardinality.
3. `torusTranspose_preserves`: Torus transpose $(i, j) \mapsto (j, i)$ preserves `TorusSquareFree` and cardinality while swapping row and column weights.
4. `torusReflectV_preserves`: Vertical reflection $(i, j) \mapsto (-i \bmod n, j)$ preserves `TorusSquareFree`, cardinality, column weights, and fixes row $0$ pointwise.
5. `torus_exists_heavy_row0`: Formally certifies our orbit-cubing SAT reduction for $\mathrm{sq}(n)$ — any square-free $S \subseteq \mathbb{Z}_n^2$ of size $\ge t$ is equivalent to one whose row $0$ has weight $w \ge \lceil t/n \rceil$ and lies in the canonical orbit under the 1D affine group $j \mapsto u j + b \bmod n$.
6. `torus_exists_max_row_col_row0`: Formally certifies our strengthened max-row-and-column weight symmetry reduction (`solve_sq_maxrc.py`) — row $0$ achieves the global maximum weight $w$ across **all** rows and **all** columns simultaneously (`rowWeight ≤ w` and `colWeight ≤ w`), delivering a ~75× SAT speedup.
7. `torus_exists_stab_lex_max`: Formally certifies our stabilizer + vertical-reflection prefix lex-leader symmetry breaking (`solve_sq_maxrc_lex.py`) — choosing the lexicographically maximal completion in the finite orbit of $\mathrm{Stab}(\mathrm{row}_0) \times \{\pm 1\}$ enforces `bitVecLexGe` on every row prefix $1..K$ simultaneously (delivering an additional 2×–10× speedup on the hardest cubes).
8. `linearForm_fourAPFree_squareFree`: Proves that for any $n > 0$ and generalized 4-AP-free $D \subseteq \mathbb{Z}_n$ (avoiding $\{x - d, x, x + d, x + 2d\}$ for $d \neq 0$), the linear-form subset $S_D = \{(i, j) \in \mathbb{Z}_n^2 : (2j - i) \bmod n \in D\}$ is `TorusSquareFree` with exact cardinality $n \cdot |D|$ (tight at $n = 3, 7, 11$).
9. `sq11_lower_66`: Kernel-checked (`by decide`, zero `native_decide`) Lean proof of $\mathrm{sq}(11) \ge 66$ via $D = \{0, 2, 3, 4, 8, 10\} \subseteq \mathbb{Z}_{11}$.
10. `ColoredGraph.simultaneous_diamond_recoloring`: Formally proves the Boundary Lemma and simultaneous diamond-recoloring theorem from the 21 October 2026 audit (`research/local-progress/research-2026-10-21/repo-and-reduction-audit.md`) used in $M(n) \ge 3 g(n; 7, 4) - \lfloor n/4 \rfloor$. Depends ONLY on `[propext]`.
11. Kernel-checked (`by decide`, zero `native_decide`) finite witnesses: `diamond4_valid` (4 vertices, 5 edges, 4 colors), `block5_valid` (5 vertices, 7 edges, 5 colors), and `block7_valid` (7 vertices, 10 edges, 7 colors).

### 1.3 `computational/lean/CyclicOrbit.lean` (5 proved theorems)
Formalizes Section 5 of `paper/main.tex` (`paper/OUTLINE.md` Lemmas 2 & 3):
1. `CyclicOrbit.edgeColor_symm`, `CyclicOrbit.edgeColor_loopless`: Well-definedness, symmetry, and looplessness of cyclic orbit colorings.
2. `CyclicOrbit.allC4Rainbow_iff_zero_based` (Paper Lemma 2): Every 4-cycle is rainbow iff every 4-cycle based at vertex $0$ is rainbow (certifying `cycenc.c`).
3. `CyclicOrbit.multiplierTransform_edgeColor`, `CyclicOrbit.multiplierTransform_preserves` (Paper Lemma 3): Exact equivariance and preservation of validity and orbit count $|D|$ under unit multipliers $u \in \mathbb{Z}_n^\times$.

### 1.4 `computational/lean/CrossedInvolution.lean` (9 proved theorems / constructions; 5 zero-axiom)
Formalizes the exact finite-field algebraic & spectral-kernel identities underlying `AFFQ` (`1/a ≅ a²`) and `@e810-analytic` Rounds 1–3:
1. `tau_invol`, `tau_fixed_iff`, `tau_swaps_badC4` (zero axioms): Exact involution property of $\tau_a(x, y) = (a^{-1}(y - \beta(a)), a x + \beta(a))$, fixed-point characterization $y = ax + \beta(a)$, and exact off-diagonal $C_4$ swap property.
2. `hyperbolic_quadratic_iso` (zero axioms): Exact transpose-negation isomorphism $(x', y') = (-y, x), a' = -a^{-1}$ mapping $\beta(a) = c_2 a^2 + c_1 a + c_0$ bijectively onto $\beta'(a') = c_2 (a')^{-1} + c_0 a' - c_1$ (certifying `AFFQ` `1/a ≅ a²` and Round 3 Theorem 1).
3. `laurent_kernel_phase_duality` (zero axioms): Exact $(r, a) \mapsto (r^{-1}, a^{-1})$ phase duality for Laurent kernels $d = -k \le -1 \leftrightarrow D = k + 1 \ge 2$ (Round 3 Theorem 1 & Lemma 2).
4. `quadratic_complete_square_phase`: Exact completing-the-square phase identity $c_1(r - r') a + c_2(r^{-1} - r'^{-1}) a^2 = \alpha(a + \beta/(2\alpha))^2 + \gamma(r^2 r' - r r'^2)$ behind Round 1 Lemma 1 ($\|K\|_{2\to 2} \le 2\sqrt{p}$).
5. `hyperbola_fourth_moment_iff`: Exact Sidon-plus-antipodal characterization of $r_1 + r_2 = r_3 + r_4 \land r_1^{-1} + r_2^{-1} = r_3^{-1} + r_4^{-1}$ on $\{(r, r^{-1}) : r \in F^\times\}$, the algebraic core of Round 3 Proposition 6 (Weil-free $L^4$-restriction bound).
6. `finPrimeField`, `oddPrime_two_ne_zero`: Constructive `CommField (Fin p)` instance for every prime $p$ (with $1 + 1 \neq 0$ for odd $p > 2$), establishing complete non-vacuity over every prime field $\mathbb{F}_p$.

---

## 2. Certified Exact & Upper-Bound SAT Discoveries (Torus Square-Free `sq(n)` & `AFFQ` $\beta \equiv 0$)

Using the Lean-certified orbit-cubing reduction (`TorusAndDiamond.lean`) + Totalizer cardinality encoding + CaDiCaL LRAT proofs checked by `cake_lpr` (and dual-checked by `drat-trim` on $\mathrm{sq}(10) \ge 59$):

| $n$ | Exact $\mathrm{sq}(n)$ | Status | UNSAT Target & Proof | Lifted Affine $\beta \equiv 0$ ($p = n + 1$) |
|---:|---:|---|---|---|
| 2 | **3** | **proved** (witness + `cake_lpr`) | $\ge 4$: 1/1 LRAT cube | $p=3$: $m_{\max} = 4$ |
| 3 | **6** | **proved** (witness + `cake_lpr`) | $\ge 7$: 1/1 LRAT cube | — |
| 4 | **10** | **proved** (witness + `cake_lpr`) | $\ge 11$: 2/2 LRAT cubes | $p=5$: $m_{\max} = 11$ (matches `AFFQ`) |
| 5 | **16** | **proved** (witness + `cake_lpr`) | $\ge 17$: 2/2 LRAT cubes | — |
| 6 | **21** | **proved** (witness + `cake_lpr`) | $\ge 22$: 5/5 LRAT cubes | $p=7$: $m_{\max} = 22$ (matches `AFFQ`) |
| 7 | **28** | **proved** (witness + `cake_lpr`) | $\ge 29$: 3/3 LRAT cubes | — |
| 8 | **37** | **proved** (witness + `cake_lpr`) | $\ge 38$: 9/9 LRAT cubes | ($\mathbb{F}_9$: $m_{\max} = 38$) |
| 9 | **45** | **proved** (witness + `cake_lpr`) | $\ge 46$: 7/7 LRAT cubes | — |
| **10** | **58** | **proved** (witness + `cake_lpr` + `drat-trim`) | $\ge 59$: 18/18 LRAT & 18/18 DRAT cubes | **$p=11$: $m_{\max}(\beta \equiv 0, 11) = 59$** (**SETTLES** `AFFQ` open $[59, 65]$!) |
| **11** | **66** | **proved** (witness + Lean `sq11_lower_66` + `cake_lpr`) | $\ge 67$: 9/9 LRAT cubes | — (exact 6-regular 4-AP-free linear-form set!) |
| **12** | $\in [77, 80]$ | **UB proved** (`maxrc_lex` + `cake_lpr`) | $\ge 81$: 62/62 LRAT cubes (`sq12_t81_maxrc_lex_lrat/`) | **$p=13$: $m_{\max}(\beta \equiv 0, 13) \in [78, 81]$** (slashes `AFFQ` UB from $102 \to 84 \to 82 \to 81$!) |

- Witnesses for $n = 2..11$: `computational/sat/sq_table/sq_exact_2_to_11.json` (and `sq11_witness_66.json`).
- Note on exact linear-form lower bound: By our Lean-proved `linearForm_fourAPFree_squareFree`, $\mathrm{sq}(n) \ge n \cdot r_4^{\mathrm{mod}}(\mathbb{Z}_n)$, which is **exact** at $n = 3, 7, 11$ ($3 \times 2 = 6$, $7 \times 4 = 28$, $11 \times 6 = 66$). Meanwhile even $n$ enjoys a half-shift parity boost ($37/64 = 0.578$ vs $45/81 = 0.556$ vs $58/100 = 0.580$) because $d = n/2$ yields only $n^2/4$ distinct axis-parallel squares instead of $n^2$.

---

## 2B. Exact Settlement of `AFFQ` Open Case $\beta(a) = a^3, p = 13$: $m_{\max}(a^3, 13) = 77$

Previously open in `bruteforce/results/AFFQ/REPORT.md` as $77 \le m \le 78$ (unsettled after 3600 s CP-SAT + $6 \times 1500$ s shards + 30 min RC2).

- **Result:** **$m_{\max}(\beta = a^3, p = 13) = 77$** (**proved**, machine-checked UNSAT at $m \ge 78$ + verified $m = 77$ witness).
- **Method:**
  1. Point-variable $W[x, y]$ Totalizer CNF encoding (`computational/sat/solve_a3_p13_m78.py`, `solve_a3_orbits_lrat.py`): collapses $156$ incidences to $106$ distinct covered points ($K = 106 - 78 = 28$ missing points) and $336$ four-literal $C_4$ clauses (`784` vars, `3754` base clauses; soundness & completeness formally proved in `AffineRainbowC4.lean`, Theorem 5 `rainbow_iff_four_clause`).
  2. Exact row-$0$ orbit reduction under the order-$12$ affine symmetry $(x, y) \mapsto (r^2 x, r^3 y)$, $a \mapsto r a$ ($r \in \mathbb{F}_{13}^\times$, formally proved in `AffineRainbowC4.lean`, Theorem 6 `symmetry_preserves_valid`): on row $x = 0$, $y = a^3$ takes only the 4 nonzero cube values $\{1, 5, 8, 12\}$ (each with 3 cube-root slopes), giving $4^4 = 256$ valid row-$0$ assignments partitioning into **exactly 24 canonical orbits**.
  3. **24/24 orbits machine-checked UNSAT** (`computational/sat/a3_p13_m78_orbits/summary.json`):
     - 15 orbits verified by `drat-trim` (Kissat DRAT proofs in `computational/sat/a3_p13_m78/proofs/cube_*.{cnf,drat}`), with explicit multiplier $r \in \mathbb{F}_{13}^\times$ and exact clause-set verification recorded in `summary.json`.
     - 9 orbits (the hardest weight-3/4 orbits `orb 11, 16..23`) verified by `cake_lpr` (CaDiCaL LRAT proofs in `computational/sat/a3_p13_m78_orbits/proofs/orb_*.{cnf,lrat}`).
  4. **Lower-bound witness ($m = 77$)**: explicit 26-vertex bipartite graph in `summary.json` (matching `AFFQ/certs.json`), independently verified simple, properly 12-colored, on $y = ax + a^3 \pmod{13}$, with **189 unordered rainbow $C_4$s** (0 non-rainbow).

## 2C. Strict Verified `AFFQ` Lower-Bound Improvements (`computational/sat/affq_improved_witnesses.json`)

Multi-seed warm-started conflict-repair simulated annealing improved three entries in `bruteforce/results/AFFQ/REPORT.md` (each independently verified by direct $2p$-vertex 4-cycle enumeration in `verify_all.py`):
- **$\beta \equiv 0, p = 19$**: $157 \to \mathbf{158}$ (+1; equivalently $\mathrm{sq}(18) \ge 157$; 1010 unordered rainbow $C_4$s).
- **$\beta(a) = a^3, p = 19$**: $156 \to \mathbf{157}$ (+1; 803 unordered rainbow $C_4$s).
- **$\beta(a) = a^3, p = 29$**: $343 \to \mathbf{344}$ (+1; 3768 unordered rainbow $C_4$s; also improves `AFFARB` $p = 29$'s heuristic LB $343 \to 344$).

---

## 3. Empirical Operator-Norm & Support-Structure Diagnostics (for `@e810-analytic`)

- `computational/experiments/op_norm_probe.cpp` → `op_norm_probe_results.tsv`:
  Alternating optimization of $\max_{|w(a)|\le 1} \|C_{1,w}\|_{2\to 2}$ for $p = 5..101$ showed `opt / p^{3/4}` dropping monotonically from $1.17$ ($p=11$) to $0.879$ ($p=101$) and `opt / p^{7/8}` dropping from $0.869$ to $0.494$ (adversarial norm $\approx 2.79\sqrt{p}$ at $p=101$), indicating $O(p^{7/8})$ was not tight (subsequently broken to $O(p^{3/4})$ for $S_w$ by `@e810-analytic`).
- `computational/experiments/support_fourier_diag.cpp` → `support_fourier_diag_results.tsv`:
  On the repo's best `AFFQ` (`a2`, `a3`) and `AFFARB` configurations ($p = 5..61$), the support matrices $M(a, x) = \mathbf{1}_{x \in D_a}$ have Marchenko–Pastur pseudorandom spectra: $\sigma_1/p \approx m/p^2$, $\sigma_2/\sqrt{p} \in [0.85, 0.98]$, normalized nuclear norm $\|M\|_*/p^{3/2} \in [0.44, 0.52]$, and color-by-column Fourier envelope $V(F)/\sqrt{p} \in [1.00, 1.11]$ (far above the $o(p^{1/4})$ threshold of `quadratic-color-fourier.txt`).

---

## 4. Reproducibility & Honest Scope Caveat

Run `python3 computational/verify_all.py` to independently compile and axiom-audit all four Lean 4 files, verify all torus witnesses and their lifted $2p$-vertex bipartite graphs, verify all improved `AFFQ` witnesses, and check orbit coverage and SHA-256 digests for all LRAT/DRAT proof manifests (pass `--require-proofs` when the multi-GB `.cnf`/`.lrat`/`.drat` proof archives are present locally).

**Scope caveat:** The Lean modules formalize the algebraic, symmetry, counting, and recoloring theorems of the restricted models and hypergraph reduction, not unrestricted Erdős #810. The SAT/LRAT/DRAT proofs settle restricted finite cases ($\beta \equiv 0$ affine / torus square-free and $\beta(a) = a^3, p = 13$); historical priority and OEIS/literature novelty for $\mathrm{sq}(n)$ are not claimed without an external literature check.
