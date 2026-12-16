# Universal One-Sided $4$-Fold Ratio-Set, Multiplicative-Interval, and Bohr-Set Power Savings for Quadratic Common-Potential Colorings

**Status.** Analytic research note with complete proofs and accompanying finite-prime verification (`verify_one_sided_productset.py`). Not Lean-certified; historical priority and external review remain unverified. Concerns the quadratic common-potential affine model of `quadratic-coset-palettes.md`, not unrestricted Erdős problem #810.

---

## 1. Overview and main results

In the quadratic common-potential model of `quadratic-coset-palettes.md`, for a prime $p \ge 5$, a slope palette $A \subseteq \mathbb F_p^\times$, and a potential set $H \subseteq \mathbb F_p$, each *eligible incidence* $(a, h) \in A \times H$ represents color $a$ on the bipartite edge
$$(x, y) = \left(\frac{h}{a^2} - a,\; \frac{h}{a}\right), \qquad \text{equivalently } y = a x + a^2 \text{ and } a y = h. \tag{1}$$
A retained subset of eligible incidences forms a simple, properly colored bipartite graph with $m$ edges in which every four-cycle is rainbow (a **B-coloring**).

Earlier results on this model leave a wide structural gap between one-sided algebraic hypotheses and two-sided Fourier hypotheses:
- `quadratic-coset-palettes.md` Theorem 5 gives a non-effective $O_{\varphi,\delta}(p^{63/32})$ one-sided bound when either $A$ or $H \setminus \{0\}$ covers a fixed-complexity **ring-language definable** set, which cannot cover discrete-logarithm intervals, multiplicative Bohr sets of growing character order, or general combinatorial product/ratio sets.
- `quadratic-coset-explicit-power-saving.md` upgrades multiplicative cosets to an effective $O(\ell^{5/3} p^{23/12})$ bound for growing index $\ell = o(p^{1/20})$, but only for cosets of subgroups $C \le \mathbb F_p^\times$.
- `quadratic-color-fourier.txt` and `growing-index-wiener-palettes.md` cover Wiener-controlled sets, but require multiplicative Fourier $\ell^1$ control on **both** $A$ and $H$ simultaneously.

In this note we bridge that gap with **zero $\log p$ loss**:
1. **Theorem 1** upgrades the character-sum estimate of `quadratic-coset-explicit-power-saving.md` to a **universal multiplicative-Wiener counting theorem** for arbitrary weights $\varphi : \mathbb F_p^\times \to \mathbb C$ on $(K, G)$ and $(K, \kappa)$, with explicit error $14\, W_\times(\varphi)\, p^{3/8} \sqrt{|X||Y||Z|}$.
2. **Theorems 2 and 3** combine Theorem 1 with the exact unit-Wiener-norm self-convolution bump $\varphi_{E, \tau_0} = |E|^{-1}(\mathbf 1_{\tau_0 E} *_\times \mathbf 1_{E^{-1}})$ (which satisfies $W_\times(\varphi_{E, \tau_0}) = 1$ identically for *every* nonempty $E \subseteq \mathbb F_p^\times$) to prove an explicit **one-sided $p^{23/12}$ power saving** whenever *either* $A$ *or* $H \setminus \{0\}$ covers most of **any $4$-fold ratio set** $S = t \cdot B'(B')^{-1} B'(B')^{-1}$ for an **arbitrary** nonempty subset $B' \subseteq \mathbb F_p^\times$ of density $\delta' = |B'|/(p - 1) = \omega(p^{-1/20})$, with the opposite set completely arbitrary.
3. **Corollaries 4 and 5** deduce immediate, $\log$-free, **one-sided** $p^{23/12}$ power savings for:
   - **multiplicative intervals (discrete-logarithm arcs)** $I = \{g^j : L_0 \le j < L_0 + L\}$ of shrinking length $L = \omega(p^{19/20})$ (not definable by fixed ring-language formulas), and
   - **multiplicative Bohr sets** $t B(\Gamma, \eta)$ of rank $r = |\Gamma|$ and radius $\eta \in (0, 1/2]$ with completely arbitrary character orders and $\lceil 4/\eta \rceil^r = o(p^{1/20})$.

### Setup and notation
For a prime $p \ge 5$, recall from `quadratic-coset-explicit-power-saving.md` Section 1 the admissible ratio set
$$\mathcal Q_p := \bigl\{q \in \mathbb F_p^\times \setminus \{1, -1\} : (q^2 + 1)(q^2 + q + 1) \neq 0\bigr\}$$
(satisfying $|\mathcal Q_p| \ge p - 7$ and $q \in \mathcal Q_p \iff q^{-1} \in \mathcal Q_p$) and the rational maps on $\{(u, v) \in (\mathbb F_p^\times)^2 : v/u \in \mathcal Q_p\}$:
$$K(u, v) = \frac{u v (u + v)}{u^2 + v^2}, \qquad G(u, v) = -\frac{(u^2 + u v + v^2)(u^2 + v^2)}{u v(u + v)}, \qquad \kappa(u, v) = -\frac{u^2 + v^2}{u v(u + v)(u^2 + u v + v^2)}. \tag{2}$$
For any $\varphi : \mathbb F_p^\times \to \mathbb C$, define its multiplicative Fourier transform, mean, and multiplicative Wiener norm by
$$\widehat\varphi(\chi) := \sum_{x \in \mathbb F_p^\times} \overline{\chi(x)}\, \varphi(x), \qquad \mu(\varphi) := \frac{1}{p - 1}\sum_{x \in \mathbb F_p^\times} \varphi(x), \qquad W_\times(\varphi) := \frac{1}{p - 1}\sum_{\chi \in \widehat{\mathbb F_p^\times}} |\widehat\varphi(\chi)|. \tag{3}$$

---

### Theorem 1 (Universal multiplicative-Wiener counting bound for $(K, G)$ and $(K, \kappa)$)
For every prime $p \ge 5$, every function $\varphi : \mathbb F_p^\times \to \mathbb C$, all subsets $X, Y, Z \subseteq \mathbb F_p^\times$, and $\bullet \in \{G, \kappa\}$, the weighted count
$$T_\varphi^{(\bullet)}(X, Y, Z) := \sum_{\substack{(u, v) \in X \times Y \\ v/u \in \mathcal Q_p,\; K(u, v) \in Z}} \varphi\bigl(\bullet(u, v)\bigr)$$
satisfies
$$\left|T_\varphi^{(\bullet)}(X, Y, Z) - \frac{|\mathcal Q_p|\, \mu(\varphi)}{(p - 1)^2} |X||Y||Z|\right| \le 14\, W_\times(\varphi)\, p^{3/8} \sqrt{|X||Y||Z|}. \tag{4}$$

### Theorem 2 (Universal one-sided $4$-fold ratio-set bound — palette side)
Let $p \ge 5$ be a prime, let $B' \subseteq \mathbb F_p^\times$ be **any** nonempty subset of density $\delta' := |B'|/(p - 1) \in (0, 1]$, let $t \in \mathbb F_p^\times$, and set
$$S := t \cdot B'(B')^{-1} B'(B')^{-1} = \bigl\{t\, b_1 b_2^{-1} b_3 b_4^{-1} : b_1, b_2, b_3, b_4 \in B'\bigr\} \subseteq \mathbb F_p^\times.$$
Then for **any** slope palette $A \subseteq \mathbb F_p^\times$ and **any** potential set $H \subseteq \mathbb F_p$, any retained subset of (1) forming a simple B-colored graph with $m$ edges satisfies
$$m \le 41\, (\delta')^{-5/3} p^{23/12} + 7\, (\delta')^{-4/3} p^{4/3}(R + p D)^{1/3}, \tag{5}$$
where
$$D := |S \setminus A|, \qquad R := \#\bigl\{(a, h) \in (A \cap S) \times H : (a, h) \text{ is not retained}\bigr\}.$$
In particular, with $D = R = 0$, $m \le 41 (\delta')^{-5/3} p^{23/12}$, forcing $m = o(p^2)$ whenever $\delta' = \omega(p^{-1/20})$ (with $H$ completely arbitrary).

### Theorem 3 (Universal one-sided $4$-fold ratio-set bound — potential side)
Under the same hypotheses on $p \ge 5$, $B' \subseteq \mathbb F_p^\times$ ($\delta' = |B'|/(p - 1)$), $\lambda \in \mathbb F_p^\times$, and $S := \lambda \cdot B'(B')^{-1} B'(B')^{-1}$, for **any** slope palette $A \subseteq \mathbb F_p^\times$ and **any** potential set $H \subseteq \mathbb F_p$, any retained subset of (1) forming a simple B-colored graph with $m$ edges satisfies
$$m \le 20\, (\delta')^{-5/3} p^{23/12} + 5\, (\delta')^{-4/3} p^{4/3}(R + p D)^{1/3}, \tag{6}$$
where
$$D := |S \setminus H|, \qquad R := \#\bigl\{(a, h) \in A \times (H \cap S) : (a, h) \text{ is not retained}\bigr\}.$$
In particular, with $D = R = 0$, $m \le 20 (\delta')^{-5/3} p^{23/12}$, forcing $m = o(p^2)$ whenever $\delta' = \omega(p^{-1/20})$ (with $A$ completely arbitrary).

### Corollary 4 (One-sided multiplicative intervals / discrete-logarithm arcs, zero $\log p$ loss)
Let $p \ge 5$ be a prime, let $g$ be any primitive root modulo $p$, and let
$$I := \bigl\{g^j : L_0 \le j < L_0 + L\bigr\} \subseteq \mathbb F_p^\times$$
be any multiplicative interval of length $1 \le L \le p - 1$ and density $\delta := L / (p - 1)$.
1. **Palette side ($H$ arbitrary):** With $D = |I \setminus A|$ and $R = \#\{(a, h) \in (A \cap I) \times H : \text{not retained}\}$,
   $$m \le 414\, \delta^{-5/3} p^{23/12} + 45\, \delta^{-4/3} p^{4/3}(R + p D)^{1/3}. \tag{7}$$
2. **Potential side ($A$ arbitrary):** With $D = |I \setminus H|$ and $R = \#\{(a, h) \in A \times (H \cap I) : \text{not retained}\}$,
   $$m \le 202\, \delta^{-5/3} p^{23/12} + 32\, \delta^{-4/3} p^{4/3}(R + p D)^{1/3}. \tag{8}$$
In particular, when $D = R = 0$, any discrete-logarithm arc of length $L = \omega(p^{19/20})$ on either side forces $m = o(p^2)$ with the other side completely arbitrary and **no $\log p$ factor**.

### Corollary 5 (One-sided multiplicative Bohr sets of arbitrary character orders)
Let $p \ge 5$ be a prime, let $\Gamma \subseteq \widehat{\mathbb F_p^\times}$ be any finite set of $r := |\Gamma| \ge 1$ multiplicative characters (of arbitrary orders dividing $p - 1$), let $\eta \in (0, 1/2]$, and let $t \in \mathbb F_p^\times$. Writing $\chi(x) = e^{2\pi i \theta_\chi(x)}$ and $\|\theta\|_{\mathbb R/\mathbb Z} := \mathrm{dist}(\theta, \mathbb Z)$, define the translated multiplicative Bohr set
$$t B(\Gamma, \eta) := \bigl\{t x : x \in \mathbb F_p^\times,\; \|\theta_\chi(x)\|_{\mathbb R/\mathbb Z} \le \eta \;\forall \chi \in \Gamma\bigr\},$$
and set $K := \lceil 4/\eta \rceil$.
1. **Palette side ($H$ arbitrary):** With $D = |t B(\Gamma, \eta) \setminus A|$ and $R = \#\{(a, h) \in (A \cap t B(\Gamma, \eta)) \times H : \text{not retained}\}$,
   $$m \le 41\, K^{5 r/3} p^{23/12} + 7\, K^{4 r/3} p^{4/3}(R + p D)^{1/3}. \tag{9}$$
2. **Potential side ($A$ arbitrary):** With $D = |t B(\Gamma, \eta) \setminus H|$ and $R = \#\{(a, h) \in A \times (H \cap t B(\Gamma, \eta)) : \text{not retained}\}$,
   $$m \le 20\, K^{5 r/3} p^{23/12} + 5\, K^{4 r/3} p^{4/3}(R + p D)^{1/3}. \tag{10}$$
(For chordal-metric Bohr sets $t B_{\mathrm{ch}}(\Gamma, \rho) = \{t x : |\chi(x) - 1| \le \rho\;\forall \chi \in \Gamma\}$ with $\rho \in (0, 2]$, the same bounds hold with $K = \lceil 8\pi/\rho \rceil$ since $|e^{2\pi i \theta} - 1| \le 2\pi \|\theta\|_{\mathbb R/\mathbb Z}$.) In particular, when $D = R = 0$, any translated Bohr set with $K^r = o(p^{1/20})$ forces $m = o(p^2)$ on either side with the opposite side completely arbitrary.

---

## 2. Inputs and the unit-Wiener self-convolution lemma

We use two inputs proved in `quadratic-coset-explicit-power-saving.md` and `quadratic-coset-palettes.md`:

1. **Per-character bilinear bound (`quadratic-coset-explicit-power-saving.md` Section 5, Proof of Theorem 1):** For every prime $p \ge 5$, all subsets $X, Y, Z \subseteq \mathbb F_p^\times$ with reciprocals $R_0 = X^{-1}$, $S_0 = Y^{-1}$, $W_0 = Z^{-1}$, every $\bullet \in \{G, \kappa\}$, and every multiplicative character $\chi \in \widehat{\mathbb F_p^\times}$, the matrix $A_{\chi, W_0}^{(\bullet)}$ of `quadratic-coset-explicit-power-saving.md` eq. (11) satisfies:
   $$\left|\langle \mathbf 1_{R_0},\, A_{1, W_0}^{(\bullet)} \mathbf 1_{S_0} \rangle - \frac{|\mathcal Q_p|}{(p - 1)^2} |X||Y||Z|\right| \le 11\, p^{3/8}\sqrt{|X||Y||Z|}, \tag{11}$$
   $$\left|\langle \mathbf 1_{R_0},\, A_{\chi, W_0}^{(\bullet)} \mathbf 1_{S_0} \rangle\right| \le 14\, p^{3/8}\sqrt{|X||Y||Z|} \qquad (\forall \chi \neq 1). \tag{12}$$

2. **Three-color four-cycle configuration and multiplicity bounds (`quadratic-coset-palettes.md` Lemma 2 and Section 6.5 eqs. (28)–(29)):** Whenever $(u, v) \in (\mathbb F_p^\times)^2$ satisfies $v/u \in \mathcal Q_p$, $k = K(u, v)$, $a^3 = G(u, v)$, $b = a k / v$, and $c = a k / u$, the four incidences $(a, u), (a, v), (b, k), (c, k)$ form a nondegenerate four-cycle with three distinct colors $a, b, c$. Among all such ordered configurations, a fixed colored incidence occurs at most $16$ times, a fixed color occurs at most $3 p$ times, and a fixed potential value occurs at most $9 p$ times.

### Lemma 6 (Exact unit-Wiener-norm self-convolution bump)
Let $p \ge 5$ be a prime, let $E \subseteq \mathbb F_p^\times$ be **any** nonempty subset of density $\delta_E := |E|/(p - 1)$, and let $\tau_0 \in \mathbb F_p^\times$. Define $\varphi_{E, \tau_0} : \mathbb F_p^\times \to [0, 1]$ by
$$\varphi_{E, \tau_0}(x) := \frac{1}{|E|}\,\#\bigl\{(y, z) \in E \times E : \tau_0 y z^{-1} = x\bigr\}. \tag{13}$$
Then:
1. $0 \le \varphi_{E, \tau_0}(x) \le 1$ for all $x \in \mathbb F_p^\times$, with $\mathrm{supp}(\varphi_{E, \tau_0}) = \tau_0 E E^{-1}$;
2. $\mu(\varphi_{E, \tau_0}) = \delta_E$;
3. $W_\times(\varphi_{E, \tau_0}) = 1$.

**Proof.**
1. For fixed $x \in \mathbb F_p^\times$ and $y \in E$, there is at most one $z \in E$ satisfying $\tau_0 y z^{-1} = x$ (namely $z = \tau_0 y x^{-1}$), so $0 \le \varphi_{E, \tau_0}(x) \le |E|/|E| = 1$. Clearly $\varphi_{E, \tau_0}(x) > 0 \iff x \in \tau_0 E E^{-1}$.
2. Summing over all $x \in \mathbb F_p^\times$ counts all $|E|^2$ pairs $(y, z) \in E \times E$, so $\mu(\varphi_{E, \tau_0}) = \frac{1}{(p - 1)|E|}|E|^2 = \frac{|E|}{p - 1} = \delta_E$.
3. For every $\chi \in \widehat{\mathbb F_p^\times}$,
   $$\widehat{\varphi_{E, \tau_0}}(\chi) = \frac{1}{|E|} \sum_{y, z \in E} \overline{\chi(\tau_0 y z^{-1})} = \frac{\overline{\chi(\tau_0)}}{|E|} \left(\sum_{y \in E} \overline{\chi(y)}\right)\left(\sum_{z \in E} \chi(z)\right) = \frac{\overline{\chi(\tau_0)}}{|E|}\,\bigl|\widehat{\mathbf 1_E}(\chi)\bigr|^2.$$
   Taking moduli and applying Parseval on $\mathbb F_p^\times$ gives
   $$W_\times(\varphi_{E, \tau_0}) = \frac{1}{(p - 1)|E|} \sum_{\chi \in \widehat{\mathbb F_p^\times}} \bigl|\widehat{\mathbf 1_E}(\chi)\bigr|^2 = \frac{(p - 1)|E|}{(p - 1)|E|} = 1. \qquad \square$$

---

## 3. Proofs of Theorems 1, 2, and 3 and Corollaries 4 and 5

### Proof of Theorem 1
By multiplicative Fourier inversion on $\mathbb F_p^\times$, $\varphi(x) = \frac{1}{p - 1}\sum_{\chi \in \widehat{\mathbb F_p^\times}} \widehat\varphi(\chi)\,\chi(x)$ for every $x \in \mathbb F_p^\times$. Setting $R_0 = X^{-1}$, $S_0 = Y^{-1}$, $W_0 = Z^{-1}$ and substituting $u = r^{-1}$, $v = s^{-1}$ as in `quadratic-coset-explicit-power-saving.md` eqs. (7)–(11) yields
$$T_\varphi^{(\bullet)}(X, Y, Z) = \frac{1}{p - 1}\sum_{\chi \in \widehat{\mathbb F_p^\times}} \widehat\varphi(\chi)\,\langle \mathbf 1_{R_0},\, A_{\chi, W_0}^{(\bullet)} \mathbf 1_{S_0} \rangle.$$
Note that $\frac{\widehat\varphi(1)}{p - 1} = \mu(\varphi)$. Subtracting the $\chi = 1$ main term $\frac{|\mathcal Q_p|\mu(\varphi)}{(p - 1)^2}|X||Y||Z|$ and applying (11) (noting $11 \le 14$) together with (12) and the triangle inequality gives
$$\left|T_\varphi^{(\bullet)}(X, Y, Z) - \frac{|\mathcal Q_p|\mu(\varphi)}{(p - 1)^2}|X||Y||Z|\right| \le \frac{14\, p^{3/8}\sqrt{|X||Y||Z|}}{p - 1}\sum_{\chi \in \widehat{\mathbb F_p^\times}} |\widehat\varphi(\chi)| = 14\, W_\times(\varphi)\, p^{3/8}\sqrt{|X||Y||Z|}. \qquad \square$$

### Proof of Theorem 2 (palette side)
For $p \in \{5, 7\}$, the trivial bound $m \le p^2 \le 7^{1/12} p^{23/12} < 41 (\delta')^{-5/3} p^{23/12}$ holds since $\delta' \le 1$. Assume now $p \ge 11$, so $|\mathcal Q_p| \ge p - 7 \ge \frac{4}{11}(p - 1) > \frac{1}{3}(p - 1)$.

Let $h := |H \setminus \{0\}|$. Since
$$\sum_{\lambda \in \mathbb F_p^\times} \bigl|(H \setminus \{0\}) \cap \lambda B'\bigr| = \sum_{x \in H \setminus \{0\}} \sum_{\lambda \in \mathbb F_p^\times} \mathbf 1_{\lambda^{-1} x \in B'} = h\, |B'|,$$
there exists $\lambda \in \mathbb F_p^\times$ such that $H_0 := (H \setminus \{0\}) \cap \lambda B'$ has size $h_0 := |H_0| \ge \delta' h$.

Define the cubed set $B'_3 := \{b^3 : b \in B'\} \subseteq \mathbb F_p^\times$. Because $x \mapsto x^3$ is at most $3$-to-$1$ on $\mathbb F_p^\times$, $|B'_3| \ge |B'|/3$, so $\delta'_3 := |B'_3|/(p - 1) \ge \delta'/3$. Let $\varphi := \varphi_{B'_3, t^3}$ be the bump function of Lemma 6 for $E = B'_3$ and $\tau_0 = t^3$: then $0 \le \varphi \le 1$, $\mu(\varphi) = \delta'_3 \ge \delta'/3$, $W_\times(\varphi) = 1$, and
$$\mathrm{supp}(\varphi) = t^3 B'_3 (B'_3)^{-1} = \bigl\{(t b_1 b_2^{-1})^3 : b_1, b_2 \in B'\bigr\}.$$
Applying Theorem 1 with $\bullet = G$, $X = Y = Z = H_0$, and $\varphi = \varphi_{B'_3, t^3}$ yields
$$T_\varphi^{(G)}(H_0, H_0, H_0) \ge \frac{|\mathcal Q_p|\, \delta'_3}{(p - 1)^2} h_0^3 - 14\, p^{3/8} h_0^{3/2} \ge \frac{\delta'}{9 p} h_0^3 - 14\, p^{3/8} h_0^{3/2}.$$
Because $0 \le \varphi \le 1$, $T_\varphi^{(G)}(H_0, H_0, H_0)$ is a lower bound for the unweighted number $N$ of pairs $(u, v) \in H_0 \times H_0$ such that $v/u \in \mathcal Q_p$, $k := K(u, v) \in H_0$, and $G(u, v) \in t^3 B'_3(B'_3)^{-1}$.

For every such pair $(u, v)$, choose $b_1, b_2 \in B'$ with $G(u, v) = (t b_1 b_2^{-1})^3$, and set
$$a := t b_1 b_2^{-1}, \qquad b := a\frac{k}{v}, \qquad c := a\frac{k}{u}.$$
Since $B' \neq \emptyset$, $1 \in B'(B')^{-1}$ and therefore $a \in t B'(B')^{-1} \subseteq S$. Moreover, because $u, v, k \in H_0 \subseteq \lambda B'$, the ratios $k/v$ and $k/u$ both lie in $B'(B')^{-1}$, so $b, c \in t B'(B')^{-1} B'(B')^{-1} = S$. By Section 2 item 2 (`quadratic-coset-palettes.md` Lemma 2), $(a, b, c; u, v, k)$ gives a nondegenerate three-color four-cycle configuration with all three colors in $S$ and all three potentials in $H$, and distinct pairs $(u, v)$ yield distinct ordered configurations.

Since the retained graph is B-colored, every such configuration must lose either a color in $S \setminus A$ (at most $3 p$ configurations per missing color) or an incidence in $(A \cap S) \times H$ (at most $16$ configurations per omitted incidence). Therefore
$$\frac{\delta'}{9 p} h_0^3 - 14\, p^{3/8} h_0^{3/2} \le N \le 3 p D + 16 R \le 16(R + p D).$$
- If $14\, p^{3/8} h_0^{3/2} \ge \frac{\delta'}{18 p} h_0^3$, then $h_0 \le 252^{2/3} (\delta')^{-2/3} p^{11/12}$, so $h \le (\delta')^{-1} h_0 \le 252^{2/3} (\delta')^{-5/3} p^{11/12}$.
- Otherwise $\frac{\delta'}{18 p} h_0^3 \le 16(R + p D)$, so $h^3 \le (\delta')^{-3} h_0^3 \le 288 (\delta')^{-4} p(R + p D)$ and $h \le 288^{1/3} (\delta')^{-4/3} p^{1/3}(R + p D)^{1/3}$.

Since every potential value in $H$ accounts for at most $|A| < p$ incidences and potential $0$ contributes at most $p - 1$ incidences, $m \le p(h + 1)$. Using $252^{2/3} + 1 < 40.9 < 41$ and $288^{1/3} < 6.61 < 7$ (and $p \le (\delta')^{-5/3} p^{23/12}$) proves (5). $\square$

### Proof of Theorem 3 (potential side)
Again $p \in \{5, 7\}$ is trivial ($m \le p^2 < 20 (\delta')^{-5/3} p^{23/12}$); assume $p \ge 11$, so $|\mathcal Q_p| > \frac{1}{3}(p - 1)$.

Let $d := |A|$. Averaging $|A^{-1} \cap \mu B'|$ over $\mu \in \mathbb F_p^\times$ produces $\mu \in \mathbb F_p^\times$ such that $A_0^{-1} := A^{-1} \cap \mu B'$ has size $d_0 := |A_0^{-1}| \ge \delta' d$. Let $\varphi := \varphi_{B', \lambda}$ be the bump function of Lemma 6 for $E = B'$ and $\tau_0 = \lambda$: then $0 \le \varphi \le 1$, $\mu(\varphi) = \delta'$, $W_\times(\varphi) = 1$, and $\mathrm{supp}(\varphi) = \lambda B'(B')^{-1}$. Applying Theorem 1 with $\bullet = \kappa$, $X = Y = Z = A_0^{-1}$, and $\varphi = \varphi_{B', \lambda}$ yields
$$T_\varphi^{(\kappa)}(A_0^{-1}, A_0^{-1}, A_0^{-1}) \ge \frac{|\mathcal Q_p|\, \delta'}{(p - 1)^2} d_0^3 - 14\, p^{3/8} d_0^{3/2} \ge \frac{\delta'}{3 p} d_0^3 - 14\, p^{3/8} d_0^{3/2}.$$
Because $0 \le \varphi \le 1$, this lower-bounds the unweighted number $N$ of pairs $(s, t') \in (A_0^{-1})^2$ with $t'/s \in \mathcal Q_p$, $w := K(s, t') \in A_0^{-1}$, and $k_1 := \kappa(s, t') \in \lambda B'(B')^{-1}$.

For each such pair $(s, t')$, define
$$a := \frac{1}{w}, \qquad b := \frac{1}{s}, \qquad c := \frac{1}{t'}, \qquad k_1 := \kappa(s, t'), \qquad u := k_1\frac{t'}{w}, \qquad v := k_1\frac{s}{w}.$$
Direct substitution from (2) verifies $v/u = s/t' = (t'/s)^{-1} \in \mathcal Q_p$, $K(u, v) = (k_1/w) K(s, t') = k_1$, $G(u, v) = 1/w^3 = a^3$, $b = a k_1/v$, and $c = a k_1/u$. Moreover, $a, b, c \in A$ (since $s, t', w \in A_0^{-1} \subseteq A^{-1}$), $k_1 \in \lambda B'(B')^{-1} \subseteq S$, and $t'/w, s/w \in B'(B')^{-1}$ (since $s, t', w \in \mu B'$), so $u, v \in \lambda B'(B')^{-1} B'(B')^{-1} = S$. Distinct pairs $(s, t')$ yield distinct ordered configurations (as $b = 1/s, c = 1/t'$).

By Section 2 item 2 (`quadratic-coset-palettes.md` Section 6.5, eq. (29)), each missing potential in $S \setminus H$ destroys at most $9 p$ configurations and each omitted incidence in $A \times (H \cap S)$ destroys at most $16$ configurations, so
$$\frac{\delta'}{3 p} d_0^3 - 14\, p^{3/8} d_0^{3/2} \le N \le 9 p D + 16 R \le 16(R + p D).$$
Splitting cases exactly as in Theorem 2 gives $d \le (\delta')^{-1} d_0 \le 84^{2/3} (\delta')^{-5/3} p^{11/12} + 96^{1/3} (\delta')^{-4/3} p^{1/3}(R + p D)^{1/3}$. Since $m \le p d$, $84^{2/3} < 19.19 < 20$, and $96^{1/3} < 4.58 < 5$, this proves (6). $\square$

### Proof of Corollary 4 (multiplicative intervals)
Set $m_0 := \lfloor (L - 1)/4 \rfloor \ge 0$, $B' := \{g^j : 0 \le j \le m_0\}$, and $t := g^{L_0 + 2 m_0}$. Then
$$|B'| = m_0 + 1 = \left\lfloor\frac{L - 1}{4}\right\rfloor + 1 = \left\lceil\frac{L}{4}\right\rceil \ge \frac{L}{4}, \qquad \text{so} \qquad \delta' = \frac{|B'|}{p - 1} \ge \frac{\delta}{4}.$$
Every element of $S := t \cdot B'(B')^{-1} B'(B')^{-1}$ has the form $g^{L_0 + 2 m_0 + j_1 - j_2 + j_3 - j_4}$ with $0 \le j_1, j_2, j_3, j_4 \le m_0$, so its exponent lies in $[L_0, L_0 + 4 m_0] \subseteq [L_0, L_0 + L - 1]$, whence $S \subseteq I$. Consequently $D_S \le D$ and $R_S \le R$ on either side. Substituting $\delta' \ge \delta/4$ into Theorems 2 and 3 (using $41 \cdot 4^{5/3} < 413.3 < 414$, $7 \cdot 4^{4/3} < 44.5 < 45$, $20 \cdot 4^{5/3} < 201.6 < 202$, and $5 \cdot 4^{4/3} < 31.8 < 32$) gives (7) and (8). $\square$

### Proof of Corollary 5 (multiplicative Bohr sets)
Set $B' := B(\Gamma, \eta/4)$ and $S := t \cdot B'(B')^{-1} B'(B')^{-1}$. For any $b_1, b_2, b_3, b_4 \in B'$ and every $\chi \in \Gamma$, the triangle inequality on $\mathbb R/\mathbb Z$ gives
$$\bigl\|\theta_\chi(b_1 b_2^{-1} b_3 b_4^{-1})\bigr\|_{\mathbb R/\mathbb Z} \le \sum_{i=1}^4 \|\theta_\chi(b_i)\|_{\mathbb R/\mathbb Z} \le 4 \cdot \frac{\eta}{4} = \eta,$$
so $S \subseteq t B(\Gamma, \eta)$ (hence $D_S \le D$ and $R_S \le R$). To lower-bound $|B'|$, consider the map $\Phi_\Gamma : \mathbb F_p^\times \to [0, 1)^r$, $x \mapsto (\theta_\chi(x) \bmod 1)_{\chi \in \Gamma}$, and partition $[0, 1)^r$ into $K^r$ boxes of side $1/K \le \eta/4$ where $K = \lceil 4/\eta \rceil$. By the pigeonhole principle, some box $Q$ contains at least $(p - 1)/K^r$ elements of $\mathbb F_p^\times$. Fixing $x_0 \in \Phi_\Gamma^{-1}(Q)$, every $x \in \Phi_\Gamma^{-1}(Q)$ satisfies $\|\theta_\chi(x x_0^{-1})\|_{\mathbb R/\mathbb Z} < 1/K \le \eta/4$ for all $\chi \in \Gamma$, so $x x_0^{-1} \in B'$. Hence $\delta' = |B'|/(p - 1) \ge K^{-r}$. Substituting into Theorems 2 and 3 proves (9) and (10). (For chordal Bohr sets, setting $\eta = \rho/(2\pi)$ gives $B(\Gamma, \eta) \subseteq B_{\mathrm{ch}}(\Gamma, \rho)$ and $\lceil 4/\eta \rceil = \lceil 8\pi/\rho \rceil$.) $\square$

---

## 4. Scope, comparison, and honesty note

1. **Relationship to `quadratic-coset-explicit-power-saving.md`.** Taking $B' = C \le \mathbb F_p^\times$ (a subgroup of index $\ell$) gives $\delta' = 1/\ell$ and $S = t C$, recovering Theorems 2 and 3 of `quadratic-coset-explicit-power-saving.md` directly (with tightened constants $41, 7$ and $20, 5$).
2. **Beyond ring-language definability (`quadratic-coset-palettes.md` Theorem 5).** Fixed ring-language formulas in $\mathbb F_p$ cannot uniformly define discrete-logarithm arcs $I = \{g^j : L_0 \le j < L_0 + L\}$ or multiplicative Bohr sets of growing character order. Corollaries 4 and 5 establish explicit $\log$-free one-sided power savings $O(\delta^{-5/3} p^{23/12})$ for these non-algebraic families, with the opposite set completely arbitrary.
3. **Beyond two-sided Wiener/Fourier bounds (`quadratic-color-fourier.txt`, `growing-index-wiener-palettes.md`).** Those notes require multiplicative Fourier $\ell^1$ control on *both* $A$ and $H$ (and incur $\log p$ losses for intervals via the indicator's $W_\times(\mathbf 1_I) \asymp \log p$). Replacing $\mathbf 1_I$ by the self-convolution bump $\varphi_{B', t}$ inside $S \subseteq I$ eliminates the $\log p$ factor completely and requires **no** Fourier or structural hypothesis on the opposite set.
4. **Honest limitations.** An arbitrary positive-density subset $A \subseteq \mathbb F_p^\times$ (for instance a random subset of density $1/2$) does not contain a $4$-fold ratio set $t B'(B')^{-1} B'(B')^{-1}$ with $|B'| \gg p^{19/20}$, so Theorems 2 and 3 do not cover two arbitrary dense sets $A, H \subseteq \mathbb F_p^\times$ and do not resolve unrestricted Erdős problem #810.

---

## 5. Verification script

`analytic/verify_one_sided_productset.py` (pure Python 3 stdlib) directly checks:
1. Lemma 6 ($0 \le \varphi_{E, \tau_0} \le 1$, exact support $\tau_0 E E^{-1}$, $\mu(\varphi) = \delta_E$, and exact multiplicative Wiener norm $W_\times(\varphi_{E, \tau_0}) = 1$) across arbitrary random subsets $E$, cubed subsets $B'_3$, intervals, and Bohr sets.
2. Theorem 1 (eq. (4)) directly against the brute-force sum $T_\varphi^{(\bullet)}(X, Y, Z)$ using the original definitions (2) of $K, G, \kappa$ for primes $p = 11, 17, 23$ and both $\bullet \in \{G, \kappa\}$.
3. Explicit reconstruction of nondegenerate three-color four-cycle bipartite graphs (checked directly on vertex coordinates $(x, y) = (h/a^2 - a, h/a)$ from (1)!) from counted pairs in both Theorems 2 and 3 for arbitrary non-subgroup $B'$, multiplicative intervals $I$, and rank-$2$ Bohr sets $t B(\Gamma, \eta)$.
4. Corollary 4 interval containment $S \subseteq I$ and $|B'| \ge L/4$ across all residue classes $L \bmod 4$, plus Corollary 5 Bohr-set containment $S \subseteq t B(\Gamma, \eta)$ and pigeonhole density lower bound $|B(\Gamma, \eta/4)| \ge (p - 1)/\lceil 4/\eta \rceil^r$.
