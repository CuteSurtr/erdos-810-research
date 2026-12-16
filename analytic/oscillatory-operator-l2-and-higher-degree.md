# A Pure-Parseval $\ell^2$-Weight Bound and Higher-Degree Phase Extension for Oscillatory Affine Operators

**Status.** Analytic research note with complete self-contained proof and accompanying finite-prime numerical verification (`verify_all.py`). Uses no Gauss sums or Weil bounds—only finite Fourier inversion, Parseval, and Cauchy–Schwarz. Not Lean-certified; historical priority is unverified.

## 1. Statement and comparison with `oscillatory-affine-operator.md`

Let $p$ be an odd prime. In `oscillatory-affine-operator.md`, for $s \in \mathbb F_p^\times$ and complex weights $|w(a)| \le 1$, the operator
$$C_{s,w} f(x) = \sum_{a \in \mathbb F_p^\times} w(a)\, e_p\!\left(s(a^2 x + a^3)\right) f(a x + a^2)$$
is bounded by $\|C_{s,w}\|_{2\to 2} \le C p^{7/8}$ (and hence the 2D crossed operator $R_{s,v}$ satisfies $\|R_{s,v}\|_{2\to 2} \le C p^{7/8}$ for $|v(a)| \le 1$). That bound is uniform in $w$, but depends only on $\|w\|_\infty$: for a sparse palette $A \subseteq \mathbb F_p^\times$ of size $d \le p^{7/8}$ with $w = \mathbf 1_A$, the bound $O(p^{7/8})$ is no better than the trivial triangle-inequality bound $\|C_{s, \mathbf 1_A}\|_{2\to 2} \le d$.

We prove an explicit, elementary $\ell^2$-weighted bound that simultaneously:
1. improves $O(p^{7/8})\|w\|_\infty$ to $2 p^{3/8} \|w\|_2$ (nontrivial for palettes of size $d$ down to $d \gg p^{3/4}$),
2. generalizes the phase from $s(a^2 x + a^3)$ to $s a^k x + \psi(a)$ for any degree $2 \le k < p$ and any arbitrary function $\psi : \mathbb F_p^\times \to \mathbb F_p$, and
3. removes all quadratic Gauss sum inputs, using only Parseval and Cauchy–Schwarz.

### Theorem 1 ($\ell^2$-weighted higher-degree oscillatory affine operator)
Let $p \ge 3$ be an odd prime, $2 \le k < p$ an integer, $s \in \mathbb F_p^\times$, $\psi : \mathbb F_p^\times \to \mathbb F_p$ arbitrary, and $w : \mathbb F_p^\times \to \mathbb C$ arbitrary. On functions on $\mathbb F_p$ (in counting or normalized counting measure), define
$$\bigl(C_{s, w}^{(k, \psi)} f\bigr)(x) = \sum_{a \in \mathbb F_p^\times} w(a)\, e_p\!\left(s a^k x + \psi(a)\right) f(a x + a^2). \tag{1}$$
Then
$$\bigl\|C_{s, w}^{(k, \psi)}\bigr\|_{2 \to 2} \le \Bigl(k + (k p)^{1/4}\sqrt{p - 2}\Bigr)^{1/2} \|w\|_2, \tag{2}$$
where $\|w\|_2 = \bigl(\sum_{a \in \mathbb F_p^\times} |w(a)|^2\bigr)^{1/2}$.

### Corollary 2 (Specialization to $k = 2$ and the 2D crossed operator $R_{s,v}$)
For $k = 2$ and every odd prime $p \ge 3$ (including $C_{s,w}$ of `oscillatory-affine-operator.md`, where $\psi(a) = s a^3$),
$$\|C_{s,w}\|_{2 \to 2} \le \Bigl(2 + (2 p)^{1/4}\sqrt{p - 2}\Bigr)^{1/2} \|w\|_2 \le 2 p^{3/8} \|w\|_2. \tag{3}$$
In particular, for the 2D crossed operator
$$R_{s, v} = \sum_{a \in \mathbb F_p^\times} v(a)\, M_{e_p(s(a^2 x + a^3))} U_{\tau_a}, \qquad \tau_a(x, y) = \left(\frac{y}{a} - a,\; a x + a^2\right),$$
the exact Fourier–Mellin decomposition $\|R_{s,v}\|_{2\to 2} = \max_\chi \|C_{s, \chi v}\|_{2\to 2}$ (`oscillatory-affine-operator.md`, Section 5) and $\|\chi v\|_2 = \|v\|_2$ give, for every $v : \mathbb F_p^\times \to \mathbb C$ and $s \in \mathbb F_p^\times$,
$$\|R_{s, v}\|_{2 \to 2} \le 2 p^{3/8} \|v\|_2. \tag{4}$$
For $v = \mathbf 1_A$ with $|A| = d$, this gives $\|R_{s, \mathbf 1_A}\|_{2\to 2} \le 2 p^{3/8} d^{1/2}$, improving $O(p^{7/8})$ whenever $d = o(p)$ and beating the trivial bound $d$ whenever $d > 4 p^{3/4}$.

---

## 2. Proof of Theorem 1

### Step 1. Fourier conjugation and exact absorption of $\psi(a)$
Define the unitary discrete Fourier transform on counting-measure $\ell^2(\mathbb F_p)$ by
$$(\mathcal F f)(\xi) = \frac{1}{\sqrt{p}} \sum_{x \in \mathbb F_p} f(x) e_p(-\xi x), \qquad (\mathcal F^{-1} g)(y) = \frac{1}{\sqrt{p}} \sum_{\eta \in \mathbb F_p} g(\eta) e_p(\eta y).$$
Set $A := \mathcal F C_{s,w}^{(k,\psi)} \mathcal F^{-1}$, so $\|A\|_{2\to 2} = \|C_{s,w}^{(k,\psi)}\|_{2\to 2}$. For any $g : \mathbb F_p \to \mathbb C$ and $\xi \in \mathbb F_p$,
\begin{align*}
(A g)(\xi)
&= \frac{1}{p} \sum_{x \in \mathbb F_p} e_p(-\xi x) \sum_{a \in \mathbb F_p^\times} w(a) e_p(s a^k x + \psi(a)) \sum_{\eta \in \mathbb F_p} g(\eta) e_p(\eta(a x + a^2)) \\
&= \sum_{a \in \mathbb F_p^\times} w(a) e_p(\psi(a)) \sum_{\eta \in \mathbb F_p} g(\eta) e_p(\eta a^2) \left(\frac{1}{p} \sum_{x \in \mathbb F_p} e_p\bigl((s a^k + \eta a - \xi) x\bigr)\right).
\end{align*}
The inner orthogonality sum forces $s a^k + \eta a = \xi$, i.e., $\eta = a^{-1}\xi - s a^{k-1}$. Substituting $\eta a^2 = a \xi - s a^{k+1}$ gives
$$(A g)(\xi) = \sum_{a \in \mathbb F_p^\times} \tilde w(a)\, e_p(a \xi)\, g\!\left(a^{-1}\xi - s a^{k-1}\right), \tag{5}$$
where $\tilde w(a) := w(a)\, e_p(\psi(a) - s a^{k+1})$ satisfies $|\tilde w(a)| = |w(a)|$ for all $a \in \mathbb F_p^\times$. (Notice that for $k = 2$ and $\psi(a) = s a^3$, the factor $e_p(\psi(a) - s a^3) = 1$ cancels identically.)

### Step 2. Ratio decomposition of $A A^*$
Compute the adjoint $A^*$ on $\ell^2(\mathbb F_p)$. Setting $\eta = a^{-1}\xi - s a^{k-1}$ (equivalently $\xi = a \eta + s a^k$) in $\langle h, A g \rangle$ yields
$$(A^* h)(\eta) = \sum_{b \in \mathbb F_p^\times} \overline{\tilde w(b)}\, e_p\!\left(-b^2 \eta - s b^{k+1}\right) h(b \eta + s b^k).$$
Composing (5) with $A^*$ gives
$$(A A^* h)(\xi) = \sum_{a, b \in \mathbb F_p^\times} \tilde w(a)\overline{\tilde w(b)}\, e_p\!\left(a \xi - b^2(a^{-1}\xi - s a^{k-1}) - s b^{k+1}\right) h\!\left(b(a^{-1}\xi - s a^{k-1}) + s b^k\right).$$
Re-index by $q = b/a \in \mathbb F_p^\times$ ($b = q a$). Then
$$b(a^{-1}\xi - s a^{k-1}) + s b^k = q \xi + s q(q^{k-1} - 1) a^k,$$
$$a \xi - b^2(a^{-1}\xi - s a^{k-1}) - s b^{k+1} = (1 - q^2) a \xi + s q^2(1 - q^{k-1}) a^{k+1}.$$
Hence $A A^* = \sum_{q \in \mathbb F_p^\times} B_q$, where
$$(B_q h)(\xi) = \sum_{a \in \mathbb F_p^\times} u_q(a)\, e_p\!\left((1 - q^2) a \xi\right) h\!\left(q \xi + s q(q^{k-1} - 1) a^k\right), \tag{6}$$
with $u_q(a) := \tilde w(a)\overline{\tilde w(q a)}\, e_p(s q^2(1 - q^{k-1}) a^{k+1})$, so $|u_q(a)| = |w(a) w(qa)|$.

### Step 3. Degenerate ratios $q$
Call $q \in \mathbb F_p^\times$ *degenerate* if $q = -1$ or $q^{k-1} = 1$. Since $q^{k-1} = 1$ has $\gcd(k - 1, p - 1) \le k - 1$ solutions in $\mathbb F_p^\times$ (including $q = 1$), there are at most $k$ degenerate values of $q$ (and at least $2$ when $p \ge 3$, namely $q = 1$ and $q = -1$, so there are at most $p - 3 < p - 2$ nondegenerate values of $q$; for completeness, even if $q = 1$ alone is removed, there are at most $p - 2$ nondegenerate values).

For any $q \in \mathbb F_p^\times$ and any fixed $a \in \mathbb F_p^\times$, the map $h(\xi) \mapsto e_p((1-q^2)a\xi) h(q\xi + s q(q^{k-1}-1)a^k)$ is a unitary operator on $\ell^2(\mathbb F_p)$ (composition of a bijection of $\mathbb F_p$ with a unimodular multiplier). By the triangle inequality and Cauchy–Schwarz, every degenerate $q$ satisfies
$$\|B_q\|_{2 \to 2} \le \sum_{a \in \mathbb F_p^\times} |u_q(a)| = \sum_{a \in \mathbb F_p^\times} |w(a) w(qa)| \le \|w\|_2^2. \tag{7}$$

### Step 4. Fourth-moment Parseval bound for nondegenerate $q$
Fix a nondegenerate $q \in \mathbb F_p^\times$, so both
$$u := 1 - q^2 \in \mathbb F_p^\times \qquad \text{and} \qquad c := s q(q^{k-1} - 1) \in \mathbb F_p^\times$$
are nonzero. Extend $u_q$ by $u_q(0) = 0$. Conjugate $B_q$ back by $\mathcal F$: for $\widetilde B_q := \mathcal F B_q \mathcal F^{-1}$,
\begin{align*}
(\widetilde B_q f)(y)
&= \frac{1}{p} \sum_{\xi \in \mathbb F_p} e_p(-y \xi) \sum_{x \in \mathbb F_p} f(x) \sum_{a \in \mathbb F_p^\times} u_q(a)\, e_p\!\left((u a + q x)\xi + c x a^k\right) \\
&= \sum_{x \in \mathbb F_p} u_q\!\left(u^{-1}(y - q x)\right) e_p\!\left(c x u^{-k}(y - q x)^k\right) f(x),
\end{align*}
since the $\xi$-sum forces $y = q x + u a$, i.e. $a = u^{-1}(y - q x)$.

Re-index the column variable by the bijection $z = q x \in \mathbb F_p$ (a unitary permutation), and set
$$g(b) := u_q(u^{-1} b) \quad (b \in \mathbb F_p), \qquad \alpha := c q^{-1} u^{-k} \in \mathbb F_p^\times.$$
Then $\|g\|_2 = \|u_q\|_2$, and $\|B_q\|_{2\to 2} = \|\widetilde B_q\|_{2\to 2} = \|M\|_{2\to 2}$, where $M$ is the $p \times p$ matrix
$$M(y, z) = g(y - z)\, e_p\!\left(\alpha z(y - z)^k\right), \qquad y, z \in \mathbb F_p.$$

Compute the entries of $M M^*$ along each diagonal $y_2 = y_1 - d$ ($y_1, d \in \mathbb F_p$):
$$(M M^*)(y_1, y_1 - d) = \sum_{z \in \mathbb F_p} g(y_1 - z)\overline{g(y_1 - d - z)}\, e_p\!\left(\alpha z\bigl((y_1 - z)^k - (y_1 - d - z)^k\bigr)\right).$$
Substitute $a = y_1 - z$ (so $z = y_1 - a$ and $y_1 - d - z = a - d$):
$$(M M^*)(y_1, y_1 - d) = \sum_{a \in \mathbb F_p} F_d(a)\, e_p\!\left(\alpha y_1 P_d(a)\right), \tag{8}$$
where
$$P_d(a) := a^k - (a - d)^k, \qquad F_d(a) := g(a)\overline{g(a - d)}\, e_p\!\left(-\alpha a P_d(a)\right).$$

We bound $\mathrm{tr}\bigl((M M^*)^2\bigr) = \sum_{d \in \mathbb F_p} \sum_{y_1 \in \mathbb F_p} |(M M^*)(y_1, y_1 - d)|^2$:
- **$d = 0$:** Here $P_0 \equiv 0$, so $(M M^*)(y_1, y_1) = \|g\|_2^2$ for all $y_1 \in \mathbb F_p$, contributing $p \|g\|_2^4$.
- **$d \neq 0$:** Expanding $P_d(a) = a^k - (a - d)^k = k d a^{k-1} + \text{(lower degree)}$ shows that $\deg P_d = k - 1 \ge 1$ because $2 \le k < p$ and $d \neq 0$ imply $k d \not\equiv 0 \pmod p$. Consequently, for every $v \in \mathbb F_p$, the polynomial equation $P_d(a) = v$ has at most $k - 1$ solutions $a \in \mathbb F_p$.

Grouping (8) by $v = P_d(a)$ gives
$$(M M^*)(y_1, y_1 - d) = \sum_{v \in \mathbb F_p} \left(\sum_{\substack{a \in \mathbb F_p \\ P_d(a) = v}} F_d(a)\right) e_p(\alpha y_1 v).$$
Since $\alpha \neq 0$, exact Parseval in $y_1 \in \mathbb F_p$ followed by Cauchy–Schwarz on each fiber $\{a : P_d(a) = v\}$ (of size at most $k - 1$) yields
\begin{align*}
\sum_{y_1 \in \mathbb F_p} \bigl|(M M^*)(y_1, y_1 - d)\bigr|^2
&= p \sum_{v \in \mathbb F_p} \left|\sum_{\substack{a \in \mathbb F_p \\ P_d(a) = v}} F_d(a)\right|^2 \\
&\le (k - 1) p \sum_{v \in \mathbb F_p} \sum_{\substack{a \in \mathbb F_p \\ P_d(a) = v}} |F_d(a)|^2 \\
&= (k - 1) p \sum_{a \in \mathbb F_p} |g(a)|^2 |g(a - d)|^2.
\end{align*}

Summing over all $d \in \mathbb F_p$,
$$\mathrm{tr}\bigl((M M^*)^2\bigr) \le p \|g\|_2^4 + (k - 1) p \sum_{d \neq 0} \sum_{a \in \mathbb F_p} |g(a)|^2 |g(a - d)|^2 = p \|g\|_2^4 + (k - 1) p \bigl(\|g\|_2^4 - \|g\|_4^4\bigr) \le k p \|g\|_2^4.$$
Therefore, for every nondegenerate $q \in \mathbb F_p^\times$,
$$\|B_q\|_{2 \to 2} = \|M\|_{2 \to 2} \le \bigl(\mathrm{tr}\bigl((M M^*)^2\bigr)\bigr)^{1/4} \le (k p)^{1/4} \|u_q\|_2. \tag{9}$$

### Step 5. Summing over $q$
By the triangle inequality, (7), (9), and Cauchy–Schwarz over the at most $p - 2$ nondegenerate values of $q$ (using $q = 1, -1$ are degenerate, so in fact at most $p - 3$ when $p \ge 3$),
\begin{align*}
\bigl\|C_{s,w}^{(k,\psi)}\bigr\|_{2 \to 2}^2
= \|A A^*\|_{2 \to 2}
&\le \sum_{q \text{ degen.}} \|B_q\|_{2 \to 2} + \sum_{q \text{ nondeg.}} \|B_q\|_{2 \to 2} \\
&\le k \|w\|_2^2 + (k p)^{1/4} \sqrt{p - 2} \left(\sum_{q \in \mathbb F_p^\times} \|u_q\|_2^2\right)^{1/2}.
\end{align*}
Finally,
$$\sum_{q \in \mathbb F_p^\times} \|u_q\|_2^2 = \sum_{q \in \mathbb F_p^\times} \sum_{a \in \mathbb F_p^\times} |w(a)|^2 |w(qa)|^2 = \|w\|_2^4,$$
so taking square roots gives (2).

For Corollary 2 ($k = 2$): for every $p \ge 3$,
$$2 + (2p)^{1/4}\sqrt{p - 2} \le 2 + 2^{1/4} p^{3/4} \le (2 \cdot 3^{-3/4} + 2^{1/4}) p^{3/4} < 2.07\, p^{3/4} < 4 p^{3/4},$$
taking square roots gives $\|C_{s,w}\|_{2\to 2} \le 2 p^{3/8} \|w\|_2$, and the Mellin decomposition of `oscillatory-affine-operator.md` Section 5 immediately yields (4). $\square$

---

## 3. Scope and open exponent bottleneck

1. **Dense-weight exponent.** When $|w(a)| \equiv 1$ on $\mathbb F_p^\times$ ($\|w\|_2 = \sqrt{p-1}$), Corollary 2 gives $\|C_{s,w}\|_{2\to 2} \le 2 p^{7/8}$, matching the $O(p^{7/8})$ exponent of `oscillatory-affine-operator.md` (while making the constant explicit and improving all sparse regimes $d = o(p)$).
2. **Where a further exponent improvement would come from.** Numerical alternating optimization (both ours and `@e810-comp`'s probe up to $p = 127$) finds $\sup_{|w|=1} \|C_{1,w}\|_{2\to 2} \approx 2.74\sqrt{p}$ at $p = 127$, and $\sup_{|g|=1} \|M\|_{2\to 2} \approx 2.42\sqrt{p}$ at $p = 127$ for the single-$q$ kernel $M(y, z) = g(y-z) e_p(\alpha z(y-z)^2)$ (which, for $p > 3$, is unitarily equivalent to $h(y-z) e_p(-\alpha y^2 z)$ via the cubic identity $\frac{2\alpha}{3}(y-z)^3 + \alpha z(y-z)^2 = \frac{2\alpha}{3} y^3 + \frac{\alpha}{3} z^3 - \alpha y^2 z$). Any improvement of the single-$q$ bound $\|M\|_{2\to 2} \le C p^\theta$ ($\theta < 3/4$) for $|g| \le 1$ would immediately improve $\|C_{s,w}\|_{2\to 2}$ to $O(p^{(1+\theta)/2})$ (in particular, $\theta = 1/2$ would give $O(p^{3/4})$). Proving $\theta < 3/4$ for the finite-field quadratic Carleson-type kernel $h(y-z) e_p(-\alpha y^2 z)$ remains an attractive open analytic problem.
3. **Relation to Erdős #810.** As noted in `oscillatory-affine-operator.md`, bounds on individual nonzero Fourier slices $R_{s,v}$ do not by themselves control the full sum over $s$ for arbitrary potential sets $H$.
