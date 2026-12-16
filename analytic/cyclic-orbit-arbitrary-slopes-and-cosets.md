# Arbitrary-Slope Piecewise-Affine and Coset-Rule Upper Bounds for Cyclic Orbit $C_4$-Rainbow Colourings

**Status.** Analytic research note with complete proofs and accompanying finite-modulus verification (`verify_all.py`). Directly resolves two open scope gaps noted in `paper/main.tex` Section 5.2 (arbitrary $n$-dependent affine slopes and the experimental failure of fixed-index coset rules). Not Lean-certified; historical priority is unverified. Does not resolve general cyclic orbit colourings $\kmax(n) = o(n)$ or unrestricted Erdős problem #810.

## 1. Setting and results

Recall the cyclic orbit colouring family $\Gamma(n, D, g)$ from `paper/main.tex` Section 5. For an integer $n \ge 3$, let $H = \lceil n/2 \rceil - 1$, $D \subseteq \{1, \dots, H\}$, and $g : D \to \mathbb Z_n$. The graph $\Gamma(n, D, g)$ on vertex set $\mathbb Z_n$ has:
- edges $\{i, i + d\}$ for $i \in \mathbb Z_n$ and $d \in D$;
- edge colour $i + g(d) \in \mathbb Z_n$ on $\{i, i + d\}$.

In `paper/main.tex`, Proposition 4 proves $|D| = o(n)$ when $g$ is affine (or piecewise affine on boundedly many pieces) with **fixed rational slopes** $b = u/v \notin \{0, 1\}$ independent of $n$ (requiring $\gcd(n, v) = 1$). The accompanying remarks explicitly note two open directions:
1. *(Scope, `paper/main.tex` line 571)*: "Slopes that depend on $n$, such as those of the coset rules below, are not covered."
2. *(Experiments, `paper/main.tex` lines 578–587)*: Coset rules $D = (\pm c K) \cap \{1, \dots, (p-1)/2\}$ for an odd-order subgroup $K \le \mathbb F_p^\times$ with a $K$-invariant colouring stopped working beyond a finite prime for every index $r \le 12$ tested ($p = 61, 643, 1993, 4271$ for $r = 4, 6, 8, 10$), with the best surviving $|K|$ growing roughly like $p^{3/4}$.

We prove two theorems resolving both questions: Theorem 1 removes the fixed-rational-slope and coprimality hypotheses completely for arbitrary moduli $n$; Theorem 2 gives an explicit power-saving upper bound $O(p^{5/6})$ (and $O(p^{3/4})$ for even-order subgroups or $b = 2^{-1}$) for $K$-invariant coset rules on $\mathbb Z_p$.

### Theorem 1 (Arbitrary $n$-dependent piecewise-affine offset rules)
For every integer $K \ge 1$ and real $\delta > 0$, there exists $n_0(K, \delta)$ such that the following holds for **every** integer $n \ge n_0$ (prime or composite). Let $D \subseteq \{1, \dots, \lceil n/2 \rceil - 1\}$ and $g : D \to \mathbb Z_n$. Suppose $D = D_1 \cup \dots \cup D_K$ where, on each piece $D_j$,
$$g(d) \equiv b_j d + c_j \pmod n$$
for **arbitrary** $n$-dependent residues $b_j, c_j \in \mathbb Z_n$. If $\Gamma(n, D, g)$ is $C_4$-rainbow, then $|D| < \delta n$.

### Theorem 2 (Explicit power saving for $K$-invariant coset rules on $\mathbb Z_p$)
Let $p \ge 5$ be a prime, let $K \le \mathbb F_p^\times$ be a multiplicative subgroup of index $r = (p - 1)/|K|$, and let $c \in \mathbb F_p^\times$. Put
$$D = (\pm c K) \cap \{1, \dots, (p - 1)/2\},$$
and suppose $g : D \to \mathbb F_p$ is $K$-invariant under the multiplier action of `paper/main.tex` Lemma 3 (even allowing arbitrary colour translations $t(u) \in \mathbb F_p$ depending on $u \in K$). If $\Gamma(p, D, g)$ is $C_4$-rainbow, then:
1. If $|K|$ is **odd** (so $|D| = |K|$), then
   $$r \ge \left(\frac{p}{2\sqrt{p} + 5/2}\right)^{1/3}, \qquad |D| = |K| \le (p - 1)\left(\frac{2\sqrt{p} + 5/2}{p}\right)^{1/3} = O(p^{5/6}). \tag{1}$$
   More sharply, no $K$-invariant $C_4$-rainbow coset rule of index $r \ge 2$ exists whenever
   $$p > (2 r^3 - 3 r^2 + 1)\sqrt{p} + \left(1 + \frac{3}{r}\right) r^3$$
   (in particular whenever $p > 2 r^3 \sqrt{p} + (1 + 3/r) r^3$; for $r = 4$, the sharper inequality holds for all primes $p \ge 6{,}784$, and the simplified one for all $p \ge 16{,}608$).
2. If $|K|$ is **even** (so $-1 \in K$ and $|D| = |K|/2$), or if the colouring has slope $b = 2^{-1}$, then
   $$r \ge \left(\frac{p}{\sqrt{p} + 2}\right)^{1/2}, \qquad |K| \le (p - 1)\left(\frac{\sqrt{p} + 2}{p}\right)^{1/2} = O(p^{3/4}). \tag{2}$$

---

## 2. Published inputs

1. **J. Solymosi, _The (7,4)-conjecture in finite groups_, Combinatorics, Probability and Computing 24 (2015), 680–686 (arXiv:1309.0133), Theorem 5.**
   For every $\kappa > 0$, there exists $N_0(\kappa)$ such that for every finite group $G$ of order $|G| \ge N_0(\kappa)$ and every subset $E' \subseteq G \times G$ with $|E'| \ge \kappa |G|^2$, there exist $u_1 \neq u_2$ and $v_1 \neq v_2$ in $G$ such that all four pairs $(u_1, v_1), (u_1, v_2), (u_2, v_1), (u_2, v_2)$ lie in $E'$ and $u_1 v_1 = u_2 v_2$ (written additively in $G = \mathbb Z_n$: $u_1 + v_1 = u_2 + v_2$). This is the exact same input audited in `common-affine-supports.md` and `pass4-affine-published-input-audit.md`.

2. **H. Iwaniec and E. Kowalski, _Analytic Number Theory_, AMS Colloquium Publications Vol. 53 (2004), Theorem 11.23 (Weil bound for multiplicative character sums).**
   Let $\chi$ be a nontrivial multiplicative character of $\mathbb F_p^\times$ of order $r > 1$, and let $f \in \mathbb F_p[x]$ be a polynomial with $m$ distinct roots in $\overline{\mathbb F}_p$ that is not of the form $\alpha h(x)^r$ in $\overline{\mathbb F}_p[x]$. Then
   $$\left|\sum_{x \in \mathbb F_p} \chi(f(x))\right| \le (m - 1)\sqrt{p},$$
   with the convention $\chi(0) = 0$.

---

## 3. Proof of Theorem 1

We first record an elementary injectivity property valid for every cyclic orbit colouring (with arbitrary $g$).

### Lemma 3 (Injectivity of $g$ and $g - \mathrm{id}$)
Let $n \ge 3$, $D \subseteq \{1, \dots, \lceil n/2 \rceil - 1\}$, and $g : D \to \mathbb Z_n$. If $\Gamma(n, D, g)$ is $C_4$-rainbow, then both $d \mapsto g(d)$ and $d \mapsto g(d) - d$ are injective on $D$.

*Proof.* Let $d_1, d_2 \in D$ be distinct. Since $1 \le d_1, d_2 \le \lceil n/2 \rceil - 1$, we have:
- if $n$ is even, $d_1, d_2 \le n/2 - 1$, so $2 \le d_1 + d_2 \le n - 2$;
- if $n$ is odd, $d_1, d_2 \le (n-1)/2$ and $d_1 \neq d_2$, so $2 \le d_1 + d_2 \le \frac{n-1}{2} + \frac{n-3}{2} = n - 2$.

Hence in both parities $d_1 + d_2 \not\equiv 0 \pmod n$. The four vertices $0, d_1, d_1 + d_2, d_2 \in \mathbb Z_n$ are therefore pairwise distinct (their six pairwise differences are $\pm d_1, \pm d_2, \pm(d_1 - d_2), \pm(d_1 + d_2)$, all nonzero mod $n$). They form a $4$-cycle $0 - d_1 - (d_1 + d_2) - d_2 - 0$ in $\Gamma(n, D, g)$ whose four edges are:
- $\{0, d_1\}$ of colour $g(d_1)$,
- $\{d_1, d_1 + d_2\}$ of colour $d_1 + g(d_2)$,
- $\{d_2, d_1 + d_2\}$ of colour $d_2 + g(d_1)$,
- $\{0, d_2\}$ of colour $g(d_2)$.

Because the $4$-cycle is rainbow, $g(d_1) \neq g(d_2)$ and $d_1 + g(d_2) \neq d_2 + g(d_1)$, i.e., $g(d_1) - d_1 \neq g(d_2) - d_2$. $\square$

### Proof of Theorem 1
Suppose for contradiction that $|D| \ge \delta n$. By pigeonhole, some piece $D' = D_j$ has $|D'| \ge \eta n$, where $\eta := \delta / K > 0$. Write $b = b_j$ and $c = c_j$, so $g(d) \equiv b d + c \pmod n$ for all $d \in D'$.

Set $g_0 := \gcd(b, n)$ and $g_1 := \gcd(b - 1, n)$. On $\mathbb Z_n$, the map $d \mapsto b d + c$ takes exactly $n / g_0$ values, and $d \mapsto (b - 1)d + c$ takes exactly $n / g_1$ values. By Lemma 3,
$$\eta n \le |D'| \le \min\!\left(\frac{n}{g_0}, \frac{n}{g_1}\right),$$
so $g_0 \le \eta^{-1}$ and $g_1 \le \eta^{-1}$. (In particular, $b \equiv 0$ or $b \equiv 1 \pmod n$ is impossible as soon as $n > \eta^{-1}$.)

Consider the bipartite incidence set
$$E := \{(x, y) \in \mathbb Z_n \times \mathbb Z_n : y - x \in D'\}.$$
Then $|E| = n |D'| \ge \eta n^2$. For every $(x, y) \in E$, since $d := y - x \in D' \subseteq \{1, \dots, \lceil n/2 \rceil - 1\}$, the undirected edge $\{x, y\} = \{x, x + d\}$ has unique representation with step $d \in D$ and colour
$$\mathrm{col}\{x, y\} = x + g(y - x) = x + b(y - x) + c = (1 - b) x + b y + c \pmod n. \tag{3}$$

The kernel of $x \mapsto (1 - b) x$ on $\mathbb Z_n$ is $(n / g_1)\mathbb Z_n$, so the $g_1$ disjoint sets
$$S_1^{(i)} := \left\{r + i \frac{n}{g_1} \bmod n : 0 \le r < \frac{n}{g_1}\right\} \qquad (0 \le i < g_1)$$
partition $\mathbb Z_n$, and $x \mapsto (1 - b) x$ is injective on each $S_1^{(i)}$. Likewise, the $g_0$ disjoint sets
$$S_2^{(j)} := \left\{r + j \frac{n}{g_0} \bmod n : 0 \le r < \frac{n}{g_0}\right\} \qquad (0 \le j < g_0)$$
partition $\mathbb Z_n$, and $y \mapsto b y$ is injective on each $S_2^{(j)}$.

Since the $g_0 g_1$ products $S_1^{(i)} \times S_2^{(j)}$ partition $\mathbb Z_n \times \mathbb Z_n$, averaging yields a pair $(S_1, S_2) = (S_1^{(i)}, S_2^{(j)})$ such that
$$|E \cap (S_1 \times S_2)| \ge \frac{|E|}{g_0 g_1} \ge \frac{\eta n^2}{\eta^{-2}} = \eta^3 n^2.$$
The map $\Phi(x, y) := ((1 - b)x, b y)$ is injective on $S_1 \times S_2$, so $E' := \Phi(E \cap (S_1 \times S_2)) \subseteq \mathbb Z_n \times \mathbb Z_n$ has size $|E'| \ge \eta^3 n^2$.

Take $n_0(K, \delta) := \max\{\lfloor \eta^{-1} \rfloor + 1, N_0(\eta^3)\}$, where $N_0(\cdot)$ is the threshold from Solymosi's Theorem 5 (Section 2). For $n \ge n_0$, $E'$ contains a nondegenerate rectangle $(u_1, v_1), (u_1, v_2), (u_2, v_1), (u_2, v_2) \in E'$ with $u_1 \neq u_2$, $v_1 \neq v_2$, and $u_1 + v_1 \equiv u_2 + v_2 \pmod n$. Let $(x_a, y_b) \in E \cap (S_1 \times S_2)$ ($a, b \in \{1, 2\}$) be their unique preimages under $\Phi$. Then:
- $x_1 \neq x_2$ (since $u_1 \neq u_2$) and $y_1 \neq y_2$ (since $v_1 \neq v_2$);
- for all $a, b \in \{1, 2\}$, $y_b - x_a \in D' \not\ni 0$, so $x_a \neq y_b$.

Thus $x_1, y_1, x_2, y_2$ are four pairwise distinct vertices of $\mathbb Z_n$, forming a $4$-cycle $x_1 - y_1 - x_2 - y_2 - x_1$ in $\Gamma(n, D, g)$. By (3), the opposite edges $\{x_1, y_1\}$ and $\{x_2, y_2\}$ receive colours
$$(1 - b)x_1 + b y_1 + c = u_1 + v_1 + c \equiv u_2 + v_2 + c = (1 - b)x_2 + b y_2 + c \pmod n,$$
contradicting that $\Gamma(n, D, g)$ is $C_4$-rainbow. $\square$

---

## 4. Proof of Theorem 2

### Lemma 4 (Structure of $K$-invariant coset colourings)
Let $p \ge 5$ be prime, $K \le \mathbb F_p^\times$ a subgroup with $|K| \ge 2$, $c \in \mathbb F_p^\times$, and $D = (\pm c K) \cap \{1, \dots, (p-1)/2\}$. Suppose $g : D \to \mathbb F_p$ is invariant under an action $u \mapsto (u, t(u)) \in K \ltimes \mathbb F_p$ via `paper/main.tex` Lemma 3, i.e., for every $u \in K$ and $d \in D$, writing $u d \equiv \sigma e \pmod p$ with $e \in D$ and $\sigma \in \{+1, -1\}$,
$$g(e) \equiv \begin{cases} u g(d) + t(u) & \text{if } \sigma = +1, \\ e + u g(d) + t(u) & \text{if } \sigma = -1. \end{cases} \tag{4}$$
Then there exist $b, c_0 \in \mathbb F_p$ such that for every undirected edge $\{x, y\}$ of $\Gamma(p, D, g)$ with $y - x \in c K$,
$$\mathrm{col}\{x, y\} \equiv (1 - b) x + b y + c_0 \pmod p. \tag{5}$$
Moreover, if $|K|$ is even, then $b = 2^{-1}$ in $\mathbb F_p$.

*Proof.* First, since $|K| \ge 2$ we have $D \neq \emptyset$. Fixing any $d \in D$ in (4) shows that $t(u) \in \mathbb F_p$ is uniquely determined by $u \in K$. Moreover, in the action of $\mathbb F_p^\times \ltimes \mathbb F_p$ on colourings (`paper/main.tex` Section 5: vertex map $i \mapsto u i$, colour map $c \mapsto u c + t$), composing $(v, t(v))$ followed by $(u, t(u))$ produces $(u v,\, t(u) + u t(v))$, which also preserves $(D, g)$. By uniqueness of the shift for multiplier $u v$, we automatically obtain the cocycle identity $t(uv) = t(u) + u t(v)$ for all $u, v \in K$. Since $K$ is abelian and $|K| \ge 2$, pick $u_0 \in K \setminus \{1\}$ and put $c_0 := t(u_0) / (1 - u_0) \in \mathbb F_p$. Then for every $u \in K$,
$$t(u) + u t(u_0) = t(u u_0) = t(u_0 u) = t(u_0) + u_0 t(u) \implies t(u) = (1 - u) c_0.$$
Put $\tilde g(d) := g(d) - c_0$. Then (4) becomes the homogeneous relation $\tilde g(e) = u \tilde g(d)$ if $\sigma = +1$, and $\tilde g(e) = e + u \tilde g(d)$ if $\sigma = -1$.

Choose any element $d_0 \in D$, and define $b \in \mathbb F_p$ by
$$b := \begin{cases} \tilde g(d_0)/d_0 & \text{if } d_0 \in c K, \\ 1 - \tilde g(d_0)/d_0 & \text{if } d_0 \in -c K \end{cases}$$
(if $d_0 \in c K \cap (-c K)$, either formula works once we verify $2b = 1$ below; specifically, pick $b := \tilde g(d_0)/d_0$). Let $d \in D$ be arbitrary:
- If $d_0 \in c K$: for $d \in c K$, $u := d/d_0 \in K$ has $u d_0 = +d$, so $\tilde g(d) = u \tilde g(d_0) = b d$; for $d \in -c K$, $u := -d/d_0 \in K$ has $u d_0 = -d$ ($\sigma = -1$), so $\tilde g(d) = d + u \tilde g(d_0) = d - b d = (1 - b) d$.
- If $d_0 \in -c K$: then $\tilde g(d_0) = (1 - b) d_0$. For $d \in -c K$, $u := d/d_0 \in K$ has $u d_0 = +d$, so $\tilde g(d) = (1 - b) d$; for $d \in c K$, $u := -d/d_0 \in K$ has $u d_0 = -d$ ($\sigma = -1$), so $\tilde g(d) = d + (-d/d_0)(1 - b) d_0 = b d$.

Hence in both cases $g(d) = b d + c_0$ for all $d \in D \cap c K$ and $g(d) = (1 - b) d + c_0$ for all $d \in D \cap (-c K)$.

Now let $\{x, y\}$ be any edge with $y - x \in c K$.
- If $y - x \in \{1, \dots, (p-1)/2\}$, then $d := y - x \in D \cap c K$ and $\{x, y\} = \{x, x + d\}$ has colour $x + g(d) = x + b(y - x) + c_0 = (1 - b)x + b y + c_0$.
- If $y - x \in \{(p+1)/2, \dots, p-1\}$, then $d := x - y = -(y - x) \in D \cap (-c K)$ and $\{x, y\} = \{y, y + d\}$ has colour $y + g(d) = y + (1 - b)(x - y) + c_0 = (1 - b)x + b y + c_0$.

Thus (5) holds in both cases. Finally, if $|K|$ is even, then $-1 \in K$, so $d_0 \in c K \cap (-c K)$, forcing $b d_0 = (1 - b) d_0$ and hence $2 b = 1$, i.e., $b = 2^{-1}$. $\square$

### Proof of Theorem 2
If $|K| \le 2$, then for $p \ge 5$ both (1) and (2) hold trivially: $(p-1)\bigl(\frac{\sqrt{p}+2}{p}\bigr)^{1/2} \ge 4 \cdot (\frac{\sqrt{5}+2}{5})^{1/2} > 3.68 > 2$. Assume henceforth $|K| \ge 2$, and apply Lemma 4 to obtain $b, c_0 \in \mathbb F_p$ satisfying (5).

If $b \in \{0, 1\}$, then on $D_+ := D \cap c K$ and $D_- := D \cap (-c K)$, Lemma 3 forces $|D_+| \le 1$ and $|D_-| \le 1$, hence $|D| \le 2$; for odd $|K|$ this gives $|K| \le 2$, and for even $|K|$ we already have $b = 2^{-1} \notin \{0, 1\}$. Thus we may assume $b \in \mathbb F_p \setminus \{0, 1\}$.

**Step 1. Reduction to a subgroup intersection count.**
We claim that there is **no** $x \in K \setminus \{1\}$ satisfying simultaneously
$$L_2(x) := b x + (1 - b) \in K \qquad \text{and} \qquad L_3(x) := (1 - b) x + b \in K. \tag{6}$$
Indeed, suppose such $x \in K \setminus \{1\}$ exists. Define four elements of $c K$:
$$d_1 := c x, \qquad d_3 := c, \qquad d_2 := c L_3(x) = (1 - b) d_1 + b d_3, \qquad d_4 := c L_2(x) = b d_1 + (1 - b) d_3.$$
Consider the four vertices in $\mathbb F_p$:
$$v_0 := 0, \qquad v_1 := d_1, \qquad v_2 := d_1 - d_2 = b(d_1 - d_3), \qquad v_3 := d_4.$$
Check that all six pairwise differences are nonzero in $\mathbb F_p$:
- $v_1 - v_0 = d_1 \in c K \not\ni 0$,
- $v_2 - v_0 = b c(x - 1) \neq 0$ (since $b \neq 0, x \neq 1$),
- $v_3 - v_0 = d_4 \in c K \not\ni 0$,
- $v_1 - v_2 = d_2 \in c K \not\ni 0$,
- $v_3 - v_2 = d_4 - (d_1 - d_2) = (d_2 + d_4) - d_1 = (d_1 + d_3) - d_1 = d_3 = c \neq 0$,
- $v_3 - v_1 = d_4 - d_1 = (b - 1) c(x - 1) \neq 0$ (since $b \neq 1, x \neq 1$).

Moreover, $v_1 - v_0 = d_1$, $v_1 - v_2 = d_2$, $v_3 - v_2 = d_3$, and $v_3 - v_0 = d_4$ all lie in $c K$, so $v_0 - v_1 - v_2 - v_3 - v_0$ is a valid $4$-cycle in $\Gamma(p, D, g)$. By (5), its two opposite edges $\{v_0, v_1\}$ and $\{v_2, v_3\}$ receive colours
$$\mathrm{col}\{v_0, v_1\} = (1 - b) v_0 + b v_1 + c_0 = b d_1 + c_0,$$
$$\mathrm{col}\{v_2, v_3\} = (1 - b) v_2 + b v_3 + c_0 = v_2 + b(v_3 - v_2) + c_0 = b(d_1 - d_3) + b d_3 + c_0 = b d_1 + c_0,$$
contradicting that $\Gamma(p, D, g)$ is $C_4$-rainbow. Hence the number $N$ of solutions $x \in K \setminus \{1\}$ to (6) must equal $0$.

**Step 2. Character-sum lower bound when $b \neq 2^{-1}$.**
Since $\mathbb F_p^\times$ is cyclic and $K$ has index $r$, the orthogonal group $K^\perp$ of multiplicative characters trivial on $K$ is cyclic of order $r$; let $\chi$ generate $K^\perp$. For every $u \in \mathbb F_p^\times$, $\mathbf 1_K(u) = \frac{1}{r}\sum_{e=0}^{r-1} \chi^e(u)$.

Put $L_1(x) := x$. The roots of $L_1, L_2, L_3$ are $0, \frac{b-1}{b}, \frac{-b}{1-b}$. Since $b \notin \{0, 1, 2^{-1}\}$, these three roots are pairwise distinct in $\mathbb F_p$ (indeed $\frac{b-1}{b} = \frac{-b}{1-b} \iff -(b-1)^2 = -b^2 \iff 2b = 1$). Let $S := \mathbb F_p \setminus \{0, \frac{b-1}{b}, \frac{-b}{1-b}\}$; note $1 \in S$ and $L_1(1) = L_2(1) = L_3(1) = 1 \in K$. Thus
$$0 = N = \sum_{x \in S} \mathbf 1_K(L_1(x)) \mathbf 1_K(L_2(x)) \mathbf 1_K(L_3(x)) - 1 = \frac{1}{r^3} \sum_{e_1, e_2, e_3 = 0}^{r-1} \sum_{x \in S} \chi\!\left(L_1(x)^{e_1} L_2(x)^{e_2} L_3(x)^{e_3}\right) - 1.$$
Estimate the inner sum $T(e_1, e_2, e_3) := \sum_{x \in S} \chi(L_1(x)^{e_1} L_2(x)^{e_2} L_3(x)^{e_3})$ by the number $w$ of nonzero indices among $(e_1, e_2, e_3)$:
- **$w = 0$ ($1$ triple):** $T(0, 0, 0) = |S| = p - 3$.
- **$w = 1$ ($3(r - 1)$ triples):** Say $e_1 \neq 0, e_2 = e_3 = 0$. Then $\sum_{x \in \mathbb F_p} \chi^{e_1}(L_1(x)) = 0$, and $S$ omits two points outside $\{0\}$, each of modulus $1$, so $|T| \le 2$.
- **$w = 2$ ($3(r - 1)^2$ triples):** Say $e_1, e_2 \neq 0, e_3 = 0$. The polynomial $f(x) = L_1(x)^{e_1} L_2(x)^{e_2}$ has $2$ distinct roots with multiplicities $e_1, e_2 \in \{1, \dots, r-1\}$, so $f$ is not an $r$-th power in $\overline{\mathbb F}_p[x]$. By Iwaniec–Kowalski Theorem 11.23, $|\sum_{x \in \mathbb F_p} \chi(f(x))| \le \sqrt{p}$. Omitting the third root (where $|\chi(f)| = 1$) gives $|T| \le \sqrt{p} + 1$.
- **$w = 3$ ($(r - 1)^3$ triples):** The polynomial $f(x) = L_1(x)^{e_1} L_2(x)^{e_2} L_3(x)^{e_3}$ has $3$ distinct roots of multiplicities $e_i \in \{1, \dots, r-1\}$, hence is not an $r$-th power in $\overline{\mathbb F}_p[x]$. All three omitted points are roots of $f$ (where $\chi(0) = 0$), so $T = \sum_{x \in \mathbb F_p} \chi(f(x))$, and Theorem 11.23 gives $|T| \le 2\sqrt{p}$.

Therefore,
$$0 = N \ge \frac{p - 3}{r^3} - 1 - \frac{2(r - 1)^3 \sqrt{p} + 3(r - 1)^2(\sqrt{p} + 1) + 6(r - 1)}{r^3}.$$
Use the exact identities
$$2(r - 1)^3 + 3(r - 1)^2 = 2 r^3 - 3 r^2 + 1 < 2 r^3,$$
$$3 + 3(r - 1)^2 + 6(r - 1) = 3 r^2.$$
Thus $0 \ge \frac{p}{r^3} - \frac{2 r^3 - 3 r^2 + 1}{r^3}\sqrt{p} - 1 - \frac{3}{r}$, which gives the sharper cutoff $p \le (2 r^3 - 3 r^2 + 1)\sqrt{p} + (1 + 3/r) r^3$. Using $2 r^3 - 3 r^2 + 1 < 2 r^3$ and $r \ge 2$ (as $|K| \le (p-1)/2$ for odd $|K|$), so $1 + \frac{3}{r} \le \frac{5}{2}$, we obtain
$$p \le r^3\bigl(2\sqrt{p} + 5/2\bigr) \implies r \ge \left(\frac{p}{2\sqrt{p} + 5/2}\right)^{1/3},$$
proving (1).

**Step 3. Sharper bound when $b = 2^{-1}$ (including all even-order subgroups $K$).**
When $b = 2^{-1}$, $L_2(x) = L_3(x) = (x + 1)/2$, so (6) reduces to the single condition $(x + 1)/2 \in K$ for $x \in K \setminus \{1\}$. Put $S_0 := \mathbb F_p \setminus \{0, -1\}$ (note $1 \in S_0$). Expanding over $K^\perp$:
$$0 = N = \frac{1}{r^2} \sum_{e_1, e_2 = 0}^{r-1} \sum_{x \in S_0} \chi\!\left(x^{e_1} \left(\frac{x + 1}{2}\right)^{e_2}\right) - 1.$$
- $w = 0$: $p - 2$.
- $w = 1$ ($2(r-1)$ pairs): $|T| \le 1$.
- $w = 2$ ($(r-1)^2$ pairs): $|T| \le \sqrt{p}$ by Theorem 11.23 ($m = 2$).

Hence
$$0 \ge \frac{p - 2}{r^2} - 1 - \frac{(r - 1)^2 \sqrt{p} + 2(r - 1)}{r^2} = \frac{p}{r^2} - \frac{(r - 1)^2}{r^2}\sqrt{p} - 1 - \frac{2}{r}.$$
If $r = 1$, then $K = \mathbb F_p^\times$, so $x = 2 \in K \setminus \{1\}$ already gives $(x+1)/2 \in K$ (for $p \ge 5$), contradiction. Thus $r \ge 2$, so $1 + 2/r \le 2$ and $(r-1)^2/r^2 < 1$, yielding
$$p \le r^2(\sqrt{p} + 2) \implies r \ge \left(\frac{p}{\sqrt{p} + 2}\right)^{1/2},$$
proving (2). (Note that (2) is strictly stronger than (1) for all $p \ge 5$, so (1) holds for all odd-order subgroups regardless of whether $b = 2^{-1}$ or $b \neq 2^{-1}$.) $\square$

---

## 5. Scope and limitations

1. **Relationship to `paper/main.tex` Proposition 4.** Theorem 1 strictly generalizes Proposition 4 and its piecewise-affine remark by dropping both the fixed-rational-slope restriction and the coprimality condition $\gcd(n, v) = 1$. The trade-off is that Solymosi's Theorem 5 uses the 3-uniform hypergraph removal lemma rather than Szemerédi's theorem, so no explicit rate is supplied in Theorem 1 (whereas for $b = 2$, Proposition 4 gives $r_4(H)$ via Green–Tao).
2. **Comparison with coset-rule experiments.** Theorem 2 explains the finite-prime cutoff observed in `paper/main.tex` (lines 584–586) for every fixed index $r$, and gives a power saving $O(p^{5/6})$ for odd-order subgroups and $O(p^{3/4})$ for even-order subgroups. Heuristically, a random $b$ expects $\sim |K|^3/p^2$ solutions to (6), suggesting the true threshold for odd-order subgroups may lie near $p^{2/3}(\log p)^{1/3}$ or $p^{3/4}$ rather than $p^{5/6}$.
3. **General cyclic orbit colourings.** Neither theorem addresses unrestricted offset functions $g : D \to \mathbb Z_n$ (the open question $\kmax(n) = o(n)$ in `paper/main.tex` Section 7).
