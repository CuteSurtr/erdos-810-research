# Affine rainbow-four-cycle colorings

Research notes on restricted cases of Erdős problem #810 and an
oscillatory affine-operator estimate over prime fields.

## Setting

Let $`p`$ tend to infinity through odd primes. A color $`a`$ is a partial
affine map $`x\mapsto ax+\beta(a)`$, with one color per nonzero slope.
Assume that the resulting bipartite graph is simple, properly colored,
and every four-cycle is rainbow. Write $`D_a`$ for the actual row domain
of color $`a`$, and $`m=\sum_a|D_a|`$.

## Main results

### Bounded-VC supports

If the family $`\{D_a\}`$ has uniformly bounded VC dimension, then
$`m=o(p^2)`$, with arbitrary intercepts $`\beta(a)`$. The same conclusion
holds when the color–row incidence bigraph omits a fixed induced
bipartite pattern.

### Nearly common supports and sharpened polynomial / monomial / quadratic operators

If $`D_a\subseteq X`$ and $`\sum_a|X\setminus D_a|=o(p^2)`$, then
$`m=o(p^2)`$. For arbitrary polynomial intercepts of fixed degree $`D\ge2`$,
`polynomial-affine-supports.md` establishes $`m\le C_Dp^{19/10}+\sqrt{2}\,p\sqrt{\sum_a|X\setminus D_a|}`$.

Sharp operator-norm bounds break the $`O_D(p^{7/8})`$ and $`O_D(p^{19/10})`$ barriers across **every** polynomial intercept of degree $`2\le D<p`$ as well as Laurent monomials:
- **Quadratic ($`d=2`$) and hyperbolic ($`d=-1`$, all odd $`p\ge3`$):** $`\|S_w-(\sum w)P\|_{2\to2}\le (5p)^{1/4}\|w\|_2\le 5^{1/4}p^{3/4}\|w\|_\infty`$, giving $`m\le (1+5^{1/4})p^{11/6}+\sqrt{2}\,p\sqrt R`$ ($`O_\delta(p^{7/4})`$ for dense palettes $`d_A\ge\delta p`$) and doubling all growing-complexity factorization/rank/trace/Fourier-majorant thresholds.
- **Arbitrary fixed-degree polynomials ($`\beta\in\mathbb F_p[T]`$, $`3\le D<p`$, arbitrary coefficients):** via a purely 1-dimensional $`\ell`$-adic curve proof (Kummer-cover tame local monodromy at $`r_3=r_1`$, Kloosterman-fiber Fubini + Grothendieck–Ogg–Shafarevich total Swan bound, and Deligne Weil II), $`\|S_w-(\sum w)P\|_{2\to2}\le C_D p^{5/16}\|w\|_2\le C_D p^{13/16}\|w\|_\infty`$ with explicit $`C_D<1.47\,D^{1/4}`$ ($`C_3<1.76, C_4<1.92, C_5<2.06`$), giving $`m\le (1+C_D)p^{15/8}+\sqrt{2}\,p\sqrt R`$ ($`O_{D,\delta}(p^{29/16})`$ for $`d_A\ge\delta p`$) and +50% exponent improvements across all growing-complexity factorization/rank/trace/Fourier-majorant thresholds.
- **Higher-degree Laurent monomials ($`d\ge3`$ or $`d\le-2`$, effective degree $`D=\max(d,1-d)\ge3`$, $`p\nmid D(D-1)`$):** via a 3-variable toric Newton-polyhedron bound (Adolphson–Sperber / Denef–Loeser / Deligne Weil II), $`\|S_w-(\sum w)P\|_{2\to2}\le \kappa_D p^{5/16}\|w\|_2\le \kappa_D p^{13/16}\|w\|_\infty`$ with $`\kappa_D<1.19\,D^{5/16}`$ ($`\kappa_3<1.63`$).
- **Weil-free $`L^4`$-restriction bound:** for arbitrary degree-$`D`$ polynomials, exact hyperbola fourth-moment algebra yields $`\|S_w-(\sum w)P\|_{2\to2}\le (1+\sqrt{3D})^{1/4}p^{3/8}\|w\|_2`$ with zero Weil/Kloosterman input.

### Oscillatory affine operators

For $`s\ne0`$ and arbitrary complex weights $`|w(a)|\le1`$, the operator

```math
C_{s,w}f(x)=\sum_{a\ne0}w(a)e_p\!\left(s(a^2x+a^3)\right)f(ax+a^2)
```

satisfies $`\|C_{s,w}\|_{2\to2}=O(p^{7/8})`$. A pure-Parseval $`\ell^2`$-weighted bound (extending to general degree $`2\le k<p`$ and arbitrary auxiliary phase $`\psi`$) strengthens this to $`\|C_{s,w}\|_{2\to2}\le 2p^{3/8}\|w\|_2`$ (strictly beating $`O(p^{7/8})`$ for all sparse palettes $`d=o(p)`$, nontrivial for $`d>4p^{3/4}`$). An exact decomposition gives the same bound for the corresponding two-dimensional crossed operator.

### Fixed-formula quadratic palettes or potential sets

For colors $`y=ax+a^2`$, suppose every color uses a common potential set
$`H`$ through $`ay\in H`$, and all eligible incidences are retained. If
either the palette or $`H\setminus\{0\}`$ is defined by one fixed
ring-language formula, then

```math
m=O_\varphi(p^{2-1/32}).
```

The other set is arbitrary. Parameter values may vary with the prime;
formula complexity and parameter count remain fixed. This includes
fixed-degree polynomial images and fixed-exponent residue conditions.
A fixed-index palette coset is a special case.

A robust version starts from a definable palette or support core of
size at least $`\delta p`$. It permits $`d`$ missing core elements and
$`R`$ omitted incidences in the designated core subsystem:

```math
m\ll_{\varphi,\delta}p^{63/32}+p^{4/3}(R+pd)^{1/3}.
```

All retained edges are counted, including those outside the core. The
precise omission domains and assumptions are in Theorem 5 of the note.
This concerns a specified support model, not unrestricted #810. The
analytic framework and exponent come from Tao's algebraic expansion
argument; the extension verifies compatibility of the specific finite
covers. Historical novelty remains unestablished.

For multiplicative cosets of index $`\ell`$ (on either the palette or potential side, with the other set arbitrary), an explicit Mellin fourth-moment and curve character-sum proof replaces the non-effective algebraic-regularity step and sharpens the exponent from $`O_L(p^{2-1/32})`$ to an explicit bound $`m\le 41\ell^{5/3}p^{23/12}+41\ell^{4/3}p^{4/3}(R+pD)^{1/3}`$, admitting growing index $`\ell=o(p^{1/20})`$. Upgrading this to a universal multiplicative-Wiener counting theorem paired with the exact unit-Wiener-norm self-convolution bump ($`W_\times=1`$) extends the same explicit $`p^{23/12}`$ power saving—with **zero $`\log p`$ loss** and the opposite set completely arbitrary—to **any $`4`$-fold ratio set** $`S=tB'(B')^{-1}B'(B')^{-1}`$ ($`\delta'=|B'|/(p-1)=\omega(p^{-1/20})`$), yielding one-sided $`p^{23/12}`$ bounds for **discrete-logarithm arcs / multiplicative intervals** of length $`L=\omega(p^{19/20})`$ and **multiplicative Bohr sets** $`tB(\Gamma,\eta)`$ of arbitrary character orders ($`\lceil 4/\eta\rceil^r=o(p^{1/20})`$), breaking past both fixed ring-language definability and two-sided Fourier hypotheses.

### Cyclic orbit rules, Lean 4 formalizations, and settled `AFFQ` / torus bounds

- **Cyclic orbit rules:** Arbitrary $`n`$-dependent piecewise-affine offset rules give $`|D|=o(n)`$, and $`K`$-invariant coset rules on $`\mathbb Z_p`$ ($`p\ge5`$) satisfy explicit power savings $`O(p^{5/6})`$ (general) and $`O(p^{3/4})`$ (even $`|K|`$ or $`b=2^{-1}`$).
- **Pure Lean 4.24.0 formalizations (`computational/lean/`):** 35 zero-`sorry`, zero-`native_decide`, standard-axiom-only theorems/constructions across 4 standalone modules (`AffineRainbowC4`, `TorusAndDiamond`, `CyclicOrbit`, `CrossedInvolution`) covering `AFFARB` pair/global counting bounds, 4-literal SAT encoding soundness, full affine symmetry group, $`m_{\max}(\beta\equiv0,p)=1+\mathrm{sq}(p-1)`$, orbit-cubing / `maxrc` / `maxrc_lex` SAT symmetry reductions, linear-form 4-AP-free torus lower bound (`sq11_lower_66`), simultaneous diamond recoloring, cyclic-orbit Lemmas 2–3, and the exact algebraic/spectral-kernel identities behind `AFFQ` (`1/a ≅ a²`) and the analytic operator bounds (plus constructive `finPrimeField`).
- **Machine-checked finite SAT settlements & improved witnesses (`computational/sat/`):**
  - Exact torus square-free values **`sq(2..11) = 3, 6, 10, 16, 21, 28, 37, 45, 58, 66`** (`cake_lpr` LRAT + explicit witnesses + Lean `sq11_lower_66`), settling `AFFQ` open $`\beta\equiv0, p=11`$ to **`m_max(β ≡ 0, 11) = 59`** (prior `[59, 65]`) and exactly settling **`sq(11) = 66`**.
  - Certified **`sq(12) ≤ 80`** (`maxrc_lex`, 62/62 `cake_lpr` LRAT cubes + Lean soundness), slashing `AFFQ` $`\beta\equiv0, p=13`$ from `[78, 102]` to **`[78, 81]`**.
  - Exact settlement of `AFFQ` open $`\beta(a)=a^3, p=13`$ to **`m_max(a^3, 13) = 77`** (prior `[77, 78]`, 24/24 canonical row-0 orbits verified UNSAT: 9 `cake_lpr` LRAT + 15 `drat-trim` DRAT, plus verified 26-vertex $`m=77`$ witness).
  - Three strict verified `AFFQ` lower-bound improvements (`affq_improved_witnesses.json`): `zero, p=19` (`157 → 158`, `sq(18) ≥ 157`), `a3, p=19` (`156 → 157`), and `a3, p=29` (`343 → 344`, also improving `AFFARB p=29`).

## Proofs and deliverables

| Note / Artifact | Contents |
|---|---|
| [Bounded-VC supports](bounded-vc-supports.md) | Thin limits, finite bracketing, and extraction of nearly complete support rectangles |
| [Common affine supports](common-affine-supports.md) | Arbitrary intercepts, the affine-energy estimate, group-table reduction, and an explicit common-support rate |
| [Polynomial affine supports](polynomial-affine-supports.md) | Crossed involutions, Fourier fourth moments, and a power saving |
| [Oscillatory affine operators](oscillatory-affine-operator.md) | Uniform weighted norm estimate and exact Fourier–character decomposition |
| [Quadratic palettes and potential sets](quadratic-coset-palettes.md) | A power saving when either set has fixed formula complexity, finite-cover compatibility, robust omission bounds, and comparisons with the primary literature |
| [Quadratic operator sharpening](analytic/quadratic-affine-operator-sharpening.md) | Sharp $`\|K\|_{2\to2}\le2\sqrt p`$, $`O(p^{3/4})`$ weighted $`S_w`$ bound, $`O(p^{11/6})`$ common support, and doubled factorization/rank/Fourier-majorant thresholds |
| [Arbitrary polynomial sharpening](analytic/general-polynomial-affine-operator-sharpening.md) | Purely 1D $`\ell`$-adic proof breaking $`O_D(p^{7/8})`$ and $`O_D(p^{19/10})`$ to $`O(D^{1/4}p^{13/16})`$ and $`O(D^{1/4}p^{15/8})`$ for **every** polynomial $`\beta\in\mathbb F_p[T]`$ ($`3\le D<p`$) via tame Kummer monodromy and Kloosterman-fiber GOS |
| [Higher-degree monomial sharpening](analytic/monomial-degree-d-operator-sharpening.md) | Newton-polyhedron $`O_D(p^{13/16})`$ weighted $`S_w`$ and $`O_D(p^{15/8})`$ common-support bounds for $`\beta(a)=ca^d+c_1a+c_0`$ ($`D\ge3`$), hyperbolic $`d=-1`$ $`O(p^{3/4})`$ duality, Weil-free $`L^4`$-restriction proof, and documented obstructions |
| [Explicit quadratic-coset power saving](analytic/quadratic-coset-explicit-power-saving.md) | Effective $`O(\ell^{5/3}p^{23/12})`$ coset-palette/potential bound via Mellin fourth moments and curve character sums (growing index $`\ell=o(p^{1/20})`$) |
| [One-sided ratio-set / interval / Bohr power saving](analytic/one-sided-productset-bohr-quadratic.md) | Universal multiplicative-Wiener counting bound and $`\log`$-free one-sided $`p^{23/12}`$ power savings for arbitrary $`4`$-fold ratio sets $`tB'(B')^{-1}B'(B')^{-1}`$, discrete-log arcs ($`L=\omega(p^{19/20})`$), and multiplicative Bohr sets of arbitrary character orders |
| [Oscillatory $`\ell^2`$ and higher-degree bound](analytic/oscillatory-operator-l2-and-higher-degree.md) | Pure-Parseval $`2p^{3/8}\|w\|_2`$ bound for $`C_{s,w}^{(k,\psi)}`$ ($`2\le k<p`$) beating $`O(p^{7/8})`$ on sparse palettes |
| [Cyclic orbit rules and cosets](analytic/cyclic-orbit-arbitrary-slopes-and-cosets.md) | Arbitrary $`n`$-dependent piecewise-affine cyclic rules ($`|D|=o(n)`$) and explicit $`O(p^{5/6})`$ / $`O(p^{3/4})`$ coset-rule power savings |
| [Computational & Lean 4 report](computational/REPORT.md) | 35 pure Lean 4.24.0 theorems across 4 modules (`computational/lean/`), settled `AFFQ`/`sq(n)` SAT manifests & improved witnesses (`computational/sat/`), and operator/support diagnostics (`computational/experiments/`) |

### Verification scripts

- Analytic sanity suites (pure Python 3 stdlib): `python3 analytic/verify_all.py`, `python3 analytic/verify_coset_power_saving.py`, `python3 analytic/verify_monomial_degree_d.py`, `python3 analytic/verify_general_polynomial.py`, `python3 analytic/verify_one_sided_productset.py`
- Computational & Lean 4 verification suite: `python3 computational/verify_all.py` (compiles & axiom-audits all 4 Lean 4.24.0 modules, verifies all `sq(2..11)` witnesses/lifted graphs and `AFFQ` improvements, and checks full orbit coverage & manifest SHA-256 records; multi-GB `.lrat`/`.drat`/`.cnf` proof archives are omitted from Git and SHA-256-pinned in the committed `summary.json` manifests).

The bounded-VC result uses the common-support theorem. Its spectral
calculation is expanded in the polynomial-support note. The oscillatory
operator proof is self-contained and uses elementary quadratic Gauss
sums. Published inputs and their precise roles are cited in the notes.

## Status

- **Analytic notes** (root `*.md` and `analytic/*.md`): analytic research proofs (unrefereed, not Lean-certified; numerical sanity scripts check identities and bounds on small primes).
- **Lean 4 modules** (`computational/lean/*.lean`): kernel-checked in pure Lean 4.24.0 with zero `sorry`, zero `native_decide`, and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), formalizing the restricted affine, torus, cyclic-orbit, and diamond-recoloring results.
- **SAT/LRAT/DRAT settlements** (`computational/sat/`): machine-checked (`cake_lpr` / `drat-trim`) finite bounds for restricted affine ($\beta\equiv0$, $\beta(a)=a^3$) and torus square-free models; external multi-GB proof archives are SHA-256-pinned in `summary.json` manifests and omitted from Git.

Historical novelty has not been established (including external/OEIS priority for $\mathrm{sq}(n)$), and external review is pending. No solution of unrestricted Erdős #810, universal $`o(N^2)`$ bound, or new unrestricted record is claimed.

The remaining obstacle is controlling arbitrary actual support sets.
A bound for each nonzero Fourier slice does not by itself justify
summing all slices without additional control of their coefficients.
