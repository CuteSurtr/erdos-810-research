# Sharp $2\sqrt{p}$ Kernel Norm and $O(p^{3/4})$ Weighted Crossed-Involution Bound for Quadratic Affine Colorings

**Status.** Analytic research note with complete line-by-line proofs and accompanying finite-prime numerical verification (`verify_all.py`). Not Lean-certified; historical priority and external peer review remain unverified. All results concern restricted bipartite affine rainbow-$C_4$ colorings with quadratic intercepts over prime fields, not unrestricted Erdős problem #810.

## 1. Overview and main results

Let $p \ge 3$ be an odd prime, $A \subseteq \mathbb F_p^\times$ a slope palette of size $d = |A|$, and $\beta(a) = c_2 a^2 + c_1 a + c_0 \in \mathbb F_p[a]$ a quadratic polynomial with $c_2 \neq 0$. Consider the bipartite graph on $\mathbb F_p \times \mathbb F_p$ whose color-$a$ edges are
$$x \longmapsto \sigma_a(x) = ax + \beta(a), \qquad x \in D_a \subseteq \mathbb F_p,$$
assumed simple, properly colored, and $C_4$-rainbow (condition B), with $m = \sum_{a \in A} |D_a|$.

On counting-measure $\ell^2(\mathbb F_p^2)$, define the crossed involutions
$$\tau_a(x, y) = \left(\frac{y - \beta(a)}{a},\; ax + \beta(a)\right), \qquad (U_{\tau_a} f)(x, y) = f(\tau_a(x, y)),$$
and the orthogonal projection onto constants $P f = p^{-2}\bigl(\sum_{x, y \in \mathbb F_p} f(x, y)\bigr)\mathbf 1$. For any complex weight function $w : \mathbb F_p^\times \to \mathbb C$, put $S_w = \sum_{a \in \mathbb F_p^\times} w(a) U_{\tau_a}$ and $\|w\|_2 = \bigl(\sum_{a \in \mathbb F_p^\times} |w(a)|^2\bigr)^{1/2}$.

In the existing repository notes (`polynomial-affine-supports.md`, `research/local-progress/overnight-2026-10-15/pass5-fourier-majorant-support-theorem.txt`, and `bruteforce/results/LINUX_20261108/analytic/factorization-and-defects.txt`), the best uniform operator norm bound for arbitrary bounded weights $w$ supported on $A$ is
$$\Bigl\|S_w - \Bigl(\sum_{a \neq 0} w(a)\Bigr) P\Bigr\|_{2 \to 2} \ll \bigl(p^{1/4} d^{1/2} + p^{1/8} d^{3/4}\bigr)\|w\|_\infty \le C p^{7/8} \|w\|_\infty,$$
yielding $m \le C p^{19/10} + \sqrt{2}\,p\sqrt{R}$ for near-common supports (and $O_\delta(p^{15/8})$ when $d \ge \delta p$), $m \ll p^{47/24} \gamma_2(F)^{2/3}$ for $\gamma_2$-bounded supports, and $m \ll p^{47/24} W^{2/3}$ for joint additive Fourier majorants. (The separate note `bruteforce/results/LINUX_20261108/analytic/quadratic-color-fourier.txt` obtains $2\sqrt{p}$ for single multiplicative characters summed over all of $\mathbb F_p^\times$, and explicitly remarks that Mellin inversion loses $\sqrt{p}$ and does not improve the $O(p^{7/8})$ bound for arbitrary bounded weights.)

We break the $O(p^{7/8})$ barrier for arbitrary complex weights on quadratic affine palettes by proving a sharp $2\sqrt{p}$ norm bound on the oscillatory kernel appearing inside $(M_{w,t} M_{w,t}^*)$.

### Lemma 1 (Sharp kernel norm)
Let $p \ge 3$ be an odd prime and $c_1, c_2 \in \mathbb F_p^\times$. Define the $(p-1)\times(p-1)$ matrix $K$ indexed by $r, a \in \mathbb F_p^\times$ by
$$K(r, a) = e_p\!\left(c_1 r a + c_2 r^{-1} a^2\right), \qquad e_p(z) := e^{2\pi i z / p}.$$
Then, in counting-measure operator norm,
$$\|K\|_{2 \to 2} \le 2\sqrt{p}. \tag{1}$$
*(Remark: Using only Weil's 1948 pure additive polynomial bound rather than Schmidt's hybrid bound yields $\|K\|_{2\to 2} \le 2\sqrt{2}\sqrt{p}$ for $p > 5$, giving the same exponents below with $(9p)^{1/4}$ in place of $(5p)^{1/4}$. Numerically, $\|K\|_{2\to 2}/\sqrt{p} \approx 1.991$ at $p = 701$, so the constant $2$ in (1) is asymptotically sharp.)*

### Theorem 2 (Sharp fourth-moment weighted crossed-involution bound)
Let $p \ge 3$ be an odd prime and $\beta(a) = c_2 a^2 + c_1 a + c_0 \in \mathbb F_p[a]$ with $c_2 \neq 0$. For every complex weight function $w : \mathbb F_p^\times \to \mathbb C$,
$$\Bigl\|S_w - \Bigl(\sum_{a \in \mathbb F_p^\times} w(a)\Bigr) P\Bigr\|_{2 \to 2} \le (5 p)^{1/4} \|w\|_2. \tag{2}$$
In particular, if $w$ is supported on a palette $A \subseteq \mathbb F_p^\times$ of size $d = |A|$, then
$$\Bigl\|S_w - \Bigl(\sum_{a \in A} w(a)\Bigr) P\Bigr\|_{2 \to 2} \le 5^{1/4} p^{1/4} d^{1/2} \|w\|_\infty \le 5^{1/4} p^{3/4} \|w\|_\infty. \tag{3}$$

Note that $(5p)^{1/4} \|w\|_2$ achieves the exact optimal order of the fourth singular moment: the diagonal of $M_{w,t} M_{w,t}^*$ alone forces $\mathrm{tr}((M_{w,t} M_{w,t}^*)^2) \ge (p-1)\|w\|_2^4$, so the fourth root can never be smaller than $(p-1)^{1/4}\|w\|_2$.

### Theorem 3 (Sharpened near-common-support bound for quadratic intercepts)
Let $p \ge 3$ be an odd prime, $\beta(a) = c_2 a^2 + c_1 a + c_0$ with $c_2 \neq 0$, $A \subseteq \mathbb F_p^\times$ of size $d$, and $D_a \subseteq X \subseteq \mathbb F_p$ for each $a \in A$. Suppose the selected colored graph is simple, proper, and $C_4$-rainbow. Put $m = \sum_{a \in A} |D_a|$ and $R = \sum_{a \in A}(|X| - |D_a|)$. Then for $d > 0$,
$$m \le \frac{p^2}{d} + 5^{1/4} p^{9/4} d^{-1/2} + \sqrt{2}\, p \sqrt{R}, \tag{4}$$
and unconditionally over all palettes $A$ (including $d = 0$),
$$m \le \bigl(1 + 5^{1/4}\bigr) p^{11/6} + \sqrt{2}\, p \sqrt{R} < 2.50\, p^{11/6} + \sqrt{2}\, p \sqrt{R}. \tag{5}$$
In particular:
- Common support ($R = 0$) gives $m = O(p^{11/6})$ (improving $O(p^{19/10})$ in `polynomial-affine-supports.md`).
- Common support with a dense palette $d \ge \delta p$ gives $m \le (\delta^{-1} + 5^{1/4}\delta^{-1/2}) p^{7/4}$ (improving $O_\delta(p^{15/8})$).

### Corollary 4 (Systematic sharpening of factorization, rank, discrepancy, trace-norm, Fourier-majorant, and $N_3$-counting bounds)
Let $p \ge 3$ be an odd prime, $\beta(a) = c_2 a^2 + c_1 a + c_0$ ($c_2 \neq 0$), and $F \in \{0, 1\}^{d \times p}$ the actual color–row support matrix $F(a, x) = \mathbf 1_{x \in D_a}$ of a simple, properly colored bipartite graph with $m$ edges. Substituting $\Lambda = 5^{1/4} p^{3/4}$ (from (3)) into the framework of `factorization-and-defects.txt` and `pass5-fourier-majorant-support-theorem.txt` yields the following improvements (all implied constants absolute):
1. **Three-color $C_4$ counting and supersaturation:** Writing $C(F) = p^{-2} \sum_{a \in A}\bigl(\sum_x F(a,x) \rho_x\bigr)^2$ where $\rho_x = \sum_a F(a,x)$, the number $N_3$ of unordered three-color $C_4$'s satisfies
   $$N_3 = \frac{1}{2} C(F) + O\!\left(p^{11/4} \gamma_2(F)^2\right), \tag{6}$$
   improving the error $O(p^{23/8} \gamma_2(F)^2)$ to $O(p^{11/4} \gamma_2(F)^2)$.
2. **Factorization norm ($\gamma_2$) and degree-weighted robustness:** If every $C_4$ is rainbow, then for any $B \in [0, 1]^{d \times p}$ with $W_{\mathrm{deg}} = \sum_x \rho_x \sum_a |F(a,x) - B(a,x)|$,
   $$m \ll p^{23/12} \max\{1, \gamma_2(B)\}^{2/3} + p^{5/4} W_{\mathrm{deg}}^{1/4}, \tag{7}$$
   and in particular $m \ll p^{23/12} \gamma_2(F)^{2/3}$. Thus $\gamma_2(F) = o(p^{1/8})$ forces $m = o(p^2)$ (doubling the threshold exponent from $1/16$ to $1/8$).
3. **Real rank:** Since $\gamma_2(F) \le \sqrt{\mathrm{rank}_{\mathbb R}(F)}$,
   $$m \ll p^{23/12} \bigl(\mathrm{rank}_{\mathbb R}(F)\bigr)^{1/3}, \tag{8}$$
   so $\mathrm{rank}_{\mathbb R}(F) = o(p^{1/4})$ forces $m = o(p^2)$ (doubling the threshold from $o(p^{1/8})$ to $o(p^{1/4})$).
4. **Normalized trace norm:** For $d \ge 1$ (the case $d = 0$ being trivial with $m = 0$), with $t = \|F\|_{\mathrm{tr}} / \sqrt{dp}$,
   $$m \ll p^{39/20} t^{2/5}, \tag{9}$$
   so $t = o(p^{1/8})$ forces $m = o(p^2)$ (improving $p^{79/40} t^{2/5}$ and doubling the threshold from $o(p^{1/16})$ to $o(p^{1/8})$).
5. **Hereditary discrepancy:** For $m \ge \delta p^2$, $h(F) \gg_\delta p^{1/8} / \log(2p)$ (improving $p^{1/16}/\log(2p)$).
6. **Multiple orderings and growing-dimension boxes:** With $L = 1 + \lceil \log_2 p \rceil$, supports given by $q$ color classes each with unions of at most $k$ intervals in a class-specific ordering satisfy $m \ll p^{23/12}(kq)^{1/3} L^{2/3}$ ($kq L^2 = o(p^{1/4})$ suffices), and $s$-dimensional boxes in arbitrary shared coordinate maps satisfy $m \ll p^{23/12}(\sqrt{2} L)^{2s/3}$ ($\limsup s \log\log p / \log p < 1/8$ suffices).
7. **$\ell^4$-averaged additive Fourier majorant (strictly strengthening `pass5`):** Setting $\widehat{D}_a(k) = p^{-1}\sum_{x \in D_a} e_p(-kx)$ and
   $$W_4 := \sum_{k \in \mathbb F_p} \left(\sum_{a \in A} |\widehat{D}_a(k)|^4\right)^{1/4} \le d^{1/4} W, \qquad W := \sum_{k \in \mathbb F_p} \sup_{a \in A} |\widehat{D}_a(k)|,$$
   the $\ell^2$-weighted bound (2) directly yields
   $$m^3 \le d p^4 \bigl(1 + (5 p)^{1/4} W_4^2\bigr), \qquad m \ll p^{23/12} W^{2/3} \tag{10}$$
   (improving $p^{47/24} W^{2/3}$ and doubling the threshold from $W = o(p^{1/16})$ to $W = o(p^{1/8})$, or $W_4 = o(p^{3/8})$).

---

## 2. Published exponential-sum inputs

1. **W. M. Schmidt, _Equations over Finite Fields: An Elementary Approach_, Lecture Notes in Mathematics Vol. 536, Springer (1976), Chapter II, Theorem 2G (p. 45).**
   Let $\eta$ be a nontrivial multiplicative character of $\mathbb F_p^\times$ of order $d > 1$, $\psi$ a nontrivial additive character of $\mathbb F_p$, and $f, g \in \mathbb F_p[x]$ polynomials such that $f$ has $m$ distinct roots in $\overline{\mathbb F}_p$ and is not of the form $\alpha h(x)^d$ in $\overline{\mathbb F}_p[x]$, and $\deg g = n$ with $\gcd(n, p) = 1$. Then
   $$\left|\sum_{\substack{x \in \mathbb F_p \\ f(x) \neq 0}} \eta(f(x)) \psi(g(x))\right| \le (m + n - 1)\sqrt{p}.$$
   We apply this only to $\eta(h) = \bigl(\frac{h}{p}\bigr)$ (order $d = 2$), linear $f(h) = h$ ($m = 1$, clearly not a square in $\overline{\mathbb F}_p[h]$), and $g(h) = \alpha h^3 - \xi h$ with $\alpha \neq 0$ and $p > 3$ ($n = 3$, so $\gcd(3, p) = 1$), giving the bound $(1 + 3 - 1)\sqrt{p} = 3\sqrt{p}$.

2. *(Optional pure-additive fallback)* **A. Weil, _On some exponential sums_, PNAS 34 (1948), 204–207** (also E. Kowalski, _Exponential sums over finite fields: elementary methods_, Theorem 3.2): for $g \in \mathbb F_p[x]$ of degree $n$ with $1 \le n < p$ and $p \nmid n$, $|\sum_{x \in \mathbb F_p} e_p(g(x))| \le (n - 1)\sqrt{p}$.

---

## 3. Proof of Lemma 1

**Case $p = 3$.** The matrix $K$ is $2 \times 2$ with entries of modulus $1$, so $\|K\|_{2\to 2} \le \|K\|_F = 2 < 2\sqrt{3}$.

**Case $p > 3$.** Compute the Gram matrix $K K^*$ indexed by $r, r' \in \mathbb F_p^\times$:
$$(K K^*)(r, r') = \sum_{a \in \mathbb F_p^\times} e_p\!\left(c_1(r - r') a + c_2(r^{-1} - r'^{-1}) a^2\right).$$
For $r = r'$, every summand is $1$, so $(K K^*)(r, r) = p - 1$.

For $r \neq r'$, set
$$\alpha := c_2(r^{-1} - r'^{-1}) = c_2 \frac{r' - r}{r r'} \in \mathbb F_p^\times, \qquad \beta := c_1(r - r') \in \mathbb F_p^\times.$$
Adding and subtracting the $a = 0$ term ($= 1$) and completing the square (valid since $p$ is odd) gives
$$\alpha a^2 + \beta a = \alpha\left(a + \frac{\beta}{2\alpha}\right)^2 - \frac{\beta^2}{4\alpha}.$$
Compute the constant term:
$$-\frac{\beta^2}{4\alpha} = -\frac{c_1^2(r - r')^2}{4 c_2 (r' - r)/(r r')} = \frac{c_1^2}{4 c_2} r r'(r - r') = \gamma(r^2 r' - r r'^2),$$
where $\gamma := c_1^2 / (4 c_2) \in \mathbb F_p^\times$.

Let $G_p := \sum_{u \in \mathbb F_p} e_p(u^2)$ be the standard quadratic Gauss sum. Since $p$ is odd, $|G_p| = \sqrt{p}$ and for every $\alpha \in \mathbb F_p^\times$,
$$\sum_{u \in \mathbb F_p} e_p(\alpha u^2) = \left(\frac{\alpha}{p}\right) G_p.$$
Since $(r r')^{-1}$ and $r r'$ lie in the same square class of $\mathbb F_p^\times$, the Legendre symbol factors as
$$\left(\frac{\alpha}{p}\right) = \left(\frac{c_2}{p}\right)\left(\frac{r}{p}\right)\left(\frac{r'}{p}\right)\left(\frac{r' - r}{p}\right).$$
Because $\bigl(\frac{0}{p}\bigr) = 0$, the resulting formula holds for $r = r'$ as well: for all $r, r' \in \mathbb F_p^\times$,
$$(K K^*)(r, r') = p \delta_{r, r'} - 1 + G_p \left(\frac{c_2}{p}\right) \left(\frac{r}{p}\right)\left(\frac{r'}{p}\right)\left(\frac{r' - r}{p}\right) e_p\!\left(\gamma(r^2 r' - r r'^2)\right).$$
In matrix form,
$$K K^* = p I - J + G_p \left(\frac{c_2}{p}\right) D U D, \tag{11}$$
where $I$ and $J$ are the $(p-1)\times(p-1)$ identity and all-ones matrices, $D = \mathrm{diag}\bigl((\frac{r}{p})\bigr)_{r \in \mathbb F_p^\times}$ is unitary, and
$$U(r, r') = \left(\frac{r' - r}{p}\right) e_p\!\left(\gamma(r^2 r' - r r'^2)\right), \qquad r, r' \in \mathbb F_p^\times.$$

Extend $U$ to the $p \times p$ matrix $\widetilde U$ indexed by $r, r' \in \mathbb F_p$ with the same formula. Since $U$ is a principal submatrix of $\widetilde U$, $\|U\|_{2\to 2} \le \|\widetilde U\|_{2\to 2}$. Because $p > 3$, $3$ is invertible in $\mathbb F_p$, and the polynomial identity
$$(r' - r)^3 = r'^3 - 3 r'^2 r + 3 r' r^2 - r^3$$
yields
$$r^2 r' - r r'^2 = \frac{1}{3} r^3 - \frac{1}{3} r'^3 + \frac{1}{3}(r' - r)^3.$$
Define the $p \times p$ diagonal unitary matrix $W = \mathrm{diag}\bigl(e_p(\frac{\gamma}{3} r^3)\bigr)_{r \in \mathbb F_p}$ and the $p \times p$ circulant matrix $T(r, r') = f(r' - r)$, where
$$f(h) := \left(\frac{h}{p}\right) e_p\!\left(\frac{\gamma}{3} h^3\right), \qquad h \in \mathbb F_p.$$
Then $\widetilde U = W T W^*$. Because $W$ is unitary and $T$ is diagonalized by the discrete Fourier transform on $\mathbb F_p$,
$$\|U\|_{2\to 2} \le \|\widetilde U\|_{2\to 2} = \|T\|_{2\to 2} = \max_{\xi \in \mathbb F_p} |\widehat f(\xi)|,$$
where
$$\widehat f(\xi) = \sum_{h \in \mathbb F_p} \left(\frac{h}{p}\right) e_p\!\left(\frac{\gamma}{3} h^3 - \xi h\right) = \sum_{h \in \mathbb F_p^\times} \left(\frac{h}{p}\right) e_p\!\left(\frac{\gamma}{3} h^3 - \xi h\right).$$
Since $\gamma / 3 \neq 0$ and $p > 3$, Schmidt's Theorem 2G (Section 2, with $d = 2, m = 1, n = 3$) gives $|\widehat f(\xi)| \le 3\sqrt{p}$ for every $\xi \in \mathbb F_p$. Therefore $\|U\|_{2\to 2} \le 3\sqrt{p}$.

Finally, $J$ is Hermitian positive semidefinite with eigenvalues $p-1$ (multiplicity $1$) and $0$ (multiplicity $p-2$), so $pI - J$ has eigenvalues $1$ and $p$, giving $\|p I - J\|_{2\to 2} = p$. From (11), the triangle inequality, $|G_p| = \sqrt{p}$, and unitarity of $D$,
$$\|K\|_{2\to 2}^2 = \|K K^*\|_{2\to 2} \le \|p I - J\|_{2\to 2} + \sqrt{p}\, \|U\|_{2\to 2} \le p + 3p = 4p.$$
Taking square roots proves (1). $\square$

*Pure-additive-Weil fallback remark.* For every $h \in \mathbb F_p$, $1 + \bigl(\frac{h}{p}\bigr) = \#\{t \in \mathbb F_p : t^2 = h\}$, whence
$$\widehat f(\xi) = \sum_{t \in \mathbb F_p} e_p\!\left(\frac{\gamma}{3} t^6 - \xi t^2\right) - \sum_{h \in \mathbb F_p} e_p\!\left(\frac{\gamma}{3} h^3 - \xi h\right).$$
For $p > 5$, Weil's pure additive polynomial bound gives $|\widehat f(\xi)| \le 5\sqrt{p} + 2\sqrt{p} = 7\sqrt{p}$, hence $\|K K^*\|_{2\to 2} \le 8p$ and $\|K\|_{2\to 2} \le 2\sqrt{2}\sqrt{p}$ (and for $p = 5$, direct evaluation gives $\|K\|_{2\to 2} < 2\sqrt{5} < 2\sqrt{2}\sqrt{5}$).

---

## 4. Proof of Theorem 2

**Case $p = 3$.** Each $U_{\tau_a} - P$ is a contraction on $\ell^2(\mathbb F_3^2)$ (it vanishes on constants and acts unitarily on mean-zero functions). Since $|\mathbb F_3^\times| = 2$, Cauchy–Schwarz gives
$$\Bigl\|S_w - \Bigl(\sum_{a \neq 0} w(a)\Bigr) P\Bigr\|_{2\to 2} \le \sum_{a \in \mathbb F_3^\times} |w(a)| \le \sqrt{2}\, \|w\|_2 < 15^{1/4} \|w\|_2.$$

**Case $p > 3$.** Work in the orthonormal additive Fourier basis $\psi_{\xi, \eta}(x, y) = p^{-1} e_p(\xi x + \eta y)$ of $\ell^2(\mathbb F_p^2)$. Direct substitution gives
$$U_{\tau_a} \psi_{\xi, \eta} = e_p\!\left(\beta(a)\left(\eta - \frac{\xi}{a}\right)\right) \psi_{a\eta, \xi/a}. \tag{12}$$
Thus the operator $S_w - \bigl(\sum_{a\neq 0} w(a)\bigr) P$ decomposes into orthogonal invariant subspaces:
- the one-dimensional constant subspace $\mathrm{span}\{\psi_{0,0}\}$, on which it acts as $0$;
- for each $t \in \mathbb F_p^\times$, the $(p-1)$-dimensional hyperbolic block $V_t = \mathrm{span}\{\psi_{r, t/r} : r \in \mathbb F_p^\times\}$;
- the $2(p-1)$-dimensional coordinate-axis subspace $V_X \oplus V_Y$, where $V_X = \mathrm{span}\{\psi_{r, 0} : r \neq 0\}$ and $V_Y = \mathrm{span}\{\psi_{0, s} : s \neq 0\}$.

### Step 4.1. Nonzero product blocks $V_t$ ($t \in \mathbb F_p^\times$)
In the basis $\phi_r = \psi_{r, t/r}$, the transition $(s, t/s) \mapsto (r, t/r)$ occurs uniquely at $a = rs/t$, where $\eta - \xi/a = t/s - t/r = (r - s)/a$. Writing $F(a) := \beta(a)/a = c_2 a + c_1 + c_0/a$, the block matrix $M_{w, t}$ has entries
$$M_{w, t}(r, s) = w\!\left(\frac{rs}{t}\right) e_p\!\left((r - s) F\!\left(\frac{rs}{t}\right)\right), \qquad r, s \in \mathbb F_p^\times.$$
For $r, q \in \mathbb F_p^\times$, compute $(M_{w, t} M_{w, t}^*)(r, qr)$:
$$(M_{w, t} M_{w, t}^*)(r, qr) = \sum_{s \in \mathbb F_p^\times} w\!\left(\frac{rs}{t}\right) \overline{w\!\left(\frac{qrs}{t}\right)} \, e_p\!\left((r - s) F\!\left(\frac{rs}{t}\right) - (qr - s) F\!\left(\frac{qrs}{t}\right)\right).$$
Make the bijective change of variable $a = rs/t \in \mathbb F_p^\times$ (so $s = ta/r$ and $qrs/t = qa$). The phase is
$$(r - s) F(a) - (qr - s) F(qa) = r\bigl(F(a) - q F(qa)\bigr) + \frac{ta}{r}\bigl(F(qa) - F(a)\bigr).$$
Using $F(a) = c_2 a + c_1 + c_0/a$:
$$F(a) - q F(qa) = c_2(1 - q^2) a + c_1(1 - q),$$
$$a\bigl(F(qa) - F(a)\bigr) = c_2(q - 1) a^2 + c_0(q^{-1} - 1).$$
The terms $c_1(1 - q)r$ and $c_0 t(q^{-1} - 1)r^{-1}$ are independent of $a$ and pull outside the sum with modulus $1$. Putting $v_q(a) := w(a)\overline{w(qa)}$, we obtain for every $r, q \in \mathbb F_p^\times$,
$$\bigl|(M_{w, t} M_{w, t}^*)(r, qr)\bigr| = \left|\sum_{a \in \mathbb F_p^\times} v_q(a) \, e_p\!\left(c_2(1 - q^2) r a + c_2 t(q - 1) r^{-1} a^2\right)\right|. \tag{13}$$

We sum the square of (13) over $r \in \mathbb F_p^\times$ according to the value of $q \in \mathbb F_p^\times$:
- **$q = 1$:** Each diagonal entry equals $\|w\|_2^2$, so
  $$\sum_{r \in \mathbb F_p^\times} \bigl|(M_{w, t} M_{w, t}^*)(r, r)\bigr|^2 = (p - 1)\|w\|_2^4.$$
- **$q = -1$:** Here $1 - q^2 = 0$ and $-2 c_2 t \neq 0$ (since $p$ is odd). Extending the $r^{-1}$-sum to all of $\mathbb F_p$ (adding the nonnegative $r^{-1} = 0$ term) and applying Parseval on $\mathbb F_p$ gives
  $$\sum_{r \in \mathbb F_p^\times} \bigl|(M_{w, t} M_{w, t}^*)(r, -r)\bigr|^2 \le p \sum_{\substack{a, b \in \mathbb F_p^\times \\ a^2 = b^2}} v_{-1}(a)\overline{v_{-1}(b)} = p \sum_{a \in \mathbb F_p^\times} \bigl(|v_{-1}(a)|^2 + v_{-1}(a)\overline{v_{-1}(-a)}\bigr) \le 2p \|v_{-1}\|_2^2,$$
  where the final step uses $2\operatorname{Re}(v_{-1}(a)\overline{v_{-1}(-a)}) \le |v_{-1}(a)|^2 + |v_{-1}(-a)|^2$.
- **$q \in \mathbb F_p^\times \setminus \{1, -1\}$:** Both $c_2(1 - q^2)$ and $c_2 t(q - 1)$ are nonzero in $\mathbb F_p$. Lemma 1 applied to the kernel $K_q(r, a) = e_p(c_2(1 - q^2) r a + c_2 t(q - 1) r^{-1} a^2)$ gives
  $$\sum_{r \in \mathbb F_p^\times} \bigl|(M_{w, t} M_{w, t}^*)(r, qr)\bigr|^2 = \|K_q v_q\|_2^2 \le 4p \|v_q\|_2^2.$$

Note that
$$\sum_{q \in \mathbb F_p^\times \setminus \{1\}} \|v_q\|_2^2 = \sum_{q \neq 0} \sum_{a \neq 0} |w(a)|^2 |w(qa)|^2 - \|v_1\|_2^2 = \|w\|_2^4 - \|w\|_4^4 \le \|w\|_2^4.$$
Summing over all $q \in \mathbb F_p^\times$ therefore yields
$$\mathrm{tr}\bigl((M_{w, t} M_{w, t}^*)^2\bigr) = \sum_{q \in \mathbb F_p^\times} \sum_{r \in \mathbb F_p^\times} \bigl|(M_{w, t} M_{w, t}^*)(r, qr)\bigr|^2 \le (p - 1)\|w\|_2^4 + 4p \|w\|_2^4 \le 5p \|w\|_2^4.$$
Since $\|M_{w, t}\|_{2\to 2}^4 \le \mathrm{tr}\bigl((M_{w, t} M_{w, t}^*)^2\bigr)$, we conclude $\|M_{w, t}\|_{2\to 2} \le (5p)^{1/4} \|w\|_2$.

### Step 4.2. The coordinate-axis blocks $V_X \oplus V_Y$
By (12), $S_w$ maps $V_X$ into $V_Y$ and $V_Y$ into $V_X$, so on $V_X \oplus V_Y$ it has block form $\begin{pmatrix} 0 & N_2 \\ N_1 & 0 \end{pmatrix}$ with operator norm $\max\{\|N_1\|_{2\to 2}, \|N_2\|_{2\to 2}\}$. Specifically, for $r, s \in \mathbb F_p^\times$:
$$N_1(s, r) = w(r/s)\, e_p(-s \beta(r/s)) = e_p(-c_0 s)\, w(r/s) e_p(-c_2 r^2 s^{-1})\, e_p(-c_1 r),$$
$$N_2(r, s) = w(r/s)\, e_p(s \beta(r/s)) = e_p(c_1 r)\, w(r/s) e_p(c_2 r^2 s^{-1})\, e_p(c_0 s).$$
Dropping diagonal unitary factors (and taking the transpose of $N_1$, which preserves operator norm), both $\|N_1\|_{2\to 2}$ and $\|N_2\|_{2\to 2}$ equal $\|\widetilde N_\pm\|_{2\to 2}$, where $\widetilde N_\pm(r, s) = w(r/s)\, e_p(\pm c_2 r^2 s^{-1})$.

Compute $(\widetilde N_\pm \widetilde N_\pm^*)(r, qr)$ for $r, q \in \mathbb F_p^\times$ via the bijection $a = r/s \in \mathbb F_p^\times$ (so $r^2 s^{-1} = r a$ and $qr/s = qa$):
$$(\widetilde N_\pm \widetilde N_\pm^*)(r, qr) = \sum_{s \in \mathbb F_p^\times} w(r/s)\overline{w(qr/s)}\, e_p\!\left(\pm c_2 r^2(1 - q^2) s^{-1}\right) = \sum_{a \in \mathbb F_p^\times} v_q(a)\, e_p\!\left(\pm c_2(1 - q^2) r a\right).$$
Summing the squared modulus over $r \in \mathbb F_p^\times$:
- For $q = 1$: $(p - 1)\|w\|_2^4$.
- For $q = -1$: $(p - 1)\bigl|\sum_{a \neq 0} w(a)\overline{w(-a)}\bigr|^2 \le (p - 1)\|w\|_2^4$ by Cauchy–Schwarz.
- For $q \in \mathbb F_p^\times \setminus \{1, -1\}$: $\pm c_2(1 - q^2) \neq 0$, so adding the nonnegative $r = 0$ term and applying Parseval on $\mathbb F_p$ gives at most $p \|v_q\|_2^2$.

Summing over all $q \in \mathbb F_p^\times$ gives
$$\mathrm{tr}\bigl((\widetilde N_\pm \widetilde N_\pm^*)^2\bigr) \le 2(p - 1)\|w\|_2^4 + p \sum_{q \neq 0, \pm 1} \|v_q\|_2^2 \le 3p \|w\|_2^4 < 5p \|w\|_2^4.$$
Hence $\|N_1\|_{2\to 2}, \|N_2\|_{2\to 2} \le (3p)^{1/4} \|w\|_2 < (5p)^{1/4} \|w\|_2$.

Combining all orthogonal blocks proves (2), and $\|w\|_2 \le d^{1/2} \|w\|_\infty \le p^{1/2} \|w\|_\infty$ proves (3). $\square$

---

## 5. Proof of Theorem 3 and Corollary 4

### Proof of Theorem 3
If $d = 0$, then $m = 0$ and (5) is trivial. Assume $d > 0$ and take $w = \mathbf 1_A$ in Theorem 2, so $\|w\|_2 = d^{1/2}$ and $\lambda := \|S_A - d P\|_{2\to 2} \le (5p)^{1/4} d^{1/2}$.

Recall from `polynomial-affine-supports.md` Section 2 (eq. (2)) and Section 6 (eqs. (11)–(12)) that for any simple, proper, $C_4$-rainbow affine graph with $D_a \subseteq X$ and $R = \sum_{a \in A}(|X| - |D_a|)$, the missing-incidence charging inequality $\langle \mathbf 1_E, S_A \mathbf 1_E \rangle \le m + 2 d R$ together with centering $\mathbf 1_E$ gives
$$\frac{(d + \lambda) m^2}{p^2} \le (1 + \lambda) m + 2 d R.$$
Completing the square (or using $(a + b)^2 \le \dots$: if $u^2 \le A u + B$ with $u, A, B \ge 0$, then $u \le A + \sqrt{B}$): here with $u = m$,
$$m^2 \le \frac{p^2(1 + \lambda)}{d + \lambda} m + \frac{2 d p^2 R}{d + \lambda} \le \frac{p^2(1 + \lambda)}{d} m + 2 p^2 R,$$
whence
$$m \le \frac{p^2(1 + \lambda)}{d} + \sqrt{2}\, p \sqrt{R} \le \frac{p^2}{d} + 5^{1/4} p^{9/4} d^{-1/2} + \sqrt{2}\, p \sqrt{R}.$$
This proves (4).

For (5): if $d \le p^{5/6}$, then trivially $m \le d p \le p^{11/6}$. If $d > p^{5/6}$, then $p^2/d < p^{7/6} \le p^{11/6}$ and $5^{1/4} p^{9/4} d^{-1/2} < 5^{1/4} p^{11/6}$, so (4) gives
$$m \le (1 + 5^{1/4}) p^{11/6} + \sqrt{2}\, p \sqrt{R}.$$
Since $5^{1/4} \approx 1.49535$, $1 + 5^{1/4} < 2.50$. When $d \ge \delta p$ and $R = 0$, (4) gives $m \le \delta^{-1} p + 5^{1/4} \delta^{-1/2} p^{7/4} \le (\delta^{-1} + 5^{1/4} \delta^{-1/2}) p^{7/4}$. $\square$

### Proof of Corollary 4
Items 1–6 follow immediately by substituting $\Lambda = 5^{1/4} p^{3/4}$ from (3) in place of $\Lambda = C_D p^{7/8}$ in eqs. (1)–(19) of `bruteforce/results/LINUX_20261108/analytic/factorization-and-defects.txt`:
- **Item 1:** In `factorization-and-defects.txt` eq. (10a), the error is $O(p^2 \Lambda \gamma_2(F)^2) = O(p^{11/4} \gamma_2(F)^2)$ (absorbing $m/2 + 2 N_2 = O(p^2)$ via $\gamma_2(F) \ge 1$ for nonempty binary $F$).
- **Item 2:** In `factorization-and-defects.txt` eq. (12), $H = 1 + K^2 \Lambda \gamma_2(B)^2 \ll p^{3/4} \max\{1, \gamma_2(B)\}^2$, so $p^{5/3} H^{1/3} \ll p^{5/3 + 1/4} \max\{1, \gamma_2(B)\}^{2/3} = p^{23/12} \max\{1, \gamma_2(B)\}^{2/3}$, proving (7).
- **Item 3:** Apply $\gamma_2(F) \le \sqrt{\mathrm{rank}_{\mathbb R}(F)}\,\|F\|_\infty \le \sqrt{\mathrm{rank}_{\mathbb R}(F)}$ to (7) with $B = F$ ($W_{\mathrm{deg}} = 0$).
- **Item 4:** Apply the SVD trimming argument of `factorization-and-defects.txt` Section 5(b) (citing Balla–Hambardzumyan–Tomon Lemma 5.1): setting $\eta = m/(dp)$ and $\epsilon = \eta/4$ yields a valid subgraph with $m' \ge m/2$ edges and $\gamma_2(F') \le 4 t d p / m$. Applying (7) gives
  $$\frac{m}{2} \ll p^{23/12} \left(\frac{4 t d p}{m}\right)^{2/3} \implies m^5 \ll p^{23/4 + 2} d^2 t^2 = p^{31/4} d^2 t^2 \le p^{39/4} t^2 \implies m \ll p^{39/20} t^{2/5}.$$
- **Item 5:** By Matoušek–Nikolov–Talwar Theorem 3.1, $\gamma_2(F) \ll \log(2p)\, h(F)$; substituting into $m \ll p^{23/12} \gamma_2(F)^{2/3}$ with $m \ge \delta p^2$ yields $h(F) \gg_\delta p^{1/8}/\log(2p)$.
- **Item 6:** Substitute $\gamma_2(F) \le \sqrt{2kq}\, L$ and $\gamma_2(F) \le (\sqrt{2} L)^s$ from `factorization-and-defects.txt` Section 6 into $m \ll p^{23/12} \gamma_2(F)^{2/3}$.
- **Item 7:** Using the masked operator $T_D = \sum_{a \in A} M_{\mathbf 1_{D_a}} U_{\tau_a} M_{\mathbf 1_{D_a}}$ and positive main term $T_0 = p^{-2}\sum_{a \in A} |v_a\rangle\langle v_a|$ ($v_a(x,y) = \mathbf 1_{D_a}(x)$) from `pass5-fourier-majorant-support-theorem.txt` Sections 3–4, finite Fourier inversion gives
  $$T_D - T_0 = \sum_{k, l \in \mathbb F_p} M_k \Bigl(S_{w_{kl}} - \Bigl(\sum_{a \in A} w_{kl}(a)\Bigr) P\Bigr) M_l, \qquad w_{kl}(a) = \widehat{D}_a(k)\widehat{D}_a(l).$$
  Since each $M_k$ is unitary, Theorem 2 (eq. (2)) and Cauchy–Schwarz over $a \in A$ give
  $$\|T_D - T_0\|_{2\to 2} \le (5 p)^{1/4} \sum_{k, l \in \mathbb F_p} \|w_{kl}\|_2 \le (5 p)^{1/4} \sum_{k, l \in \mathbb F_p} \left(\sum_{a \in A} |\widehat{D}_a(k)|^4\right)^{1/4}\left(\sum_{a \in A} |\widehat{D}_a(l)|^4\right)^{1/4} = (5p)^{1/4} W_4^2.$$
  Combining with $\langle \mathbf 1_E, T_D \mathbf 1_E \rangle = m$, $\langle \mathbf 1_E, T_0 \mathbf 1_E \rangle \ge m^4/(d p^4)$, and $\|\mathbf 1_E\|_2^2 = m$ gives
  $$\frac{m^4}{d p^4} \le m + (5 p)^{1/4} W_4^2 m \implies m^3 \le d p^4\bigl(1 + (5 p)^{1/4} W_4^2\bigr).$$
  Using $W_4 \le d^{1/4} W$, $d \le p$, and $W \ge 1$ (for $m > 0$) yields $m \ll p^{23/12} W^{2/3}$. $\square$

---

## 6. Scope, limitations, and honesty note

1. **Quadratic specificity.** Lemma 1 relies crucially on the exact quadratic Gauss sum evaluation of $K K^*$ and the cubic identity $r^2 r' - r r'^2 = \frac{1}{3} r^3 - \frac{1}{3} r'^3 + \frac{1}{3}(r' - r)^3$. For polynomials $\beta$ of degree $D \ge 3$, numerical experiments at $D = 3$ still show $\|K_q\|_{2\to 2} \approx 2\sqrt{p}$, so an analogous $O_D(p^{3/4})$ bound may be true for higher degrees, but the proof above does not extend to $D \ge 3$ because the corresponding inner sum is an Airy/higher-degree exponential sum without closed-form evaluation.
2. **Restricted model.** Everything here applies only to simple proper bipartite affine colorings with one color per nonzero slope and quadratic $\beta(a)$. It does not resolve arbitrary row supports $D_a$ without complexity/majorant hypotheses (recall `@e810-comp`'s empirical finding that extremal finite-prime `AFFQ` supports have $\sigma_2 \approx 0.9\sqrt{p}$ and $\|F\|_{\mathrm{tr}} \approx 0.48 p^{3/2}$, i.e., $t \approx 0.48 \sqrt{p} \gg p^{1/8}$), nor unrestricted Erdős problem #810.
3. **Novelty.** The individual exponential-sum inputs (quadratic Gauss sums and Schmidt's Theorem 2G) and the factorization framework (`factorization-and-defects.txt`) are classical/existing. The new mathematical ingredient here is the exact $K K^* \to$ circulant reduction proving $\|K\|_{2\to 2} \le 2\sqrt{p}$ and the resulting optimal fourth-moment $\ell^2$-weighted bound (2) breaking the $p^{7/8}$ barrier for arbitrary complex weights.
