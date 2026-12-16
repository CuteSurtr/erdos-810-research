# Explicit $O(\ell^{5/3} p^{23/12})$ Power Saving and Growing-Index Bounds for Quadratic Coset Palettes and Potential Sets

**Status.** Analytic research note with complete proofs and accompanying finite-prime verification (`verify_coset_power_saving.py`). Not Lean-certified; historical priority and external review remain unverified. Concerns the quadratic common-potential affine model of `quadratic-coset-palettes.md`, not unrestricted Erdős problem #810.

## 1. Overview and main results

Recall the quadratic common-potential model of `quadratic-coset-palettes.md`. For a prime $p \ge 5$, a slope palette $A \subseteq \mathbb F_p^\times$, and a potential set $H \subseteq \mathbb F_p$, an *eligible incidence* is a pair $(a, h) \in A \times H$, representing color $a$ on the bipartite edge
$$(x, y) = \left(\frac{h}{a^2} - a,\; \frac{h}{a}\right), \qquad \text{equivalently } y = a x + a^2 \text{ and } a y = h. \tag{1}$$
A subset of eligible incidences is retained to form a simple, properly colored bipartite graph with $m$ edges in which every four-cycle is rainbow (a **B-coloring**).

In `quadratic-coset-palettes.md`:
- **Theorem 1** proves that when $A$ covers most of a multiplicative coset $t C$ of bounded index $\ell \le L$ (with arbitrary $H$),
  $$m \le B_L p^{63/32} + B_L p^{4/3}(R + p D)^{1/3},$$
  where $63/32 = 2 - 1/32$.
- **Theorem 5** proves the same $O_{\varphi,\delta}(p^{63/32}) + O_{\varphi,\delta}(p^{4/3}(R + p D)^{1/3})$ bound when either $A$ or $H \setminus \{0\}$ has a definable core (in particular, a fixed-index multiplicative coset).

Both proofs in `quadratic-coset-palettes.md` rely on Tao's four-variable definable regularity lemma over a characteristic-zero ultraproduct, which fixes the saving at $1/32$ (from Tao's $q^{15/4}$ four-grid error), produces non-effective constants $B_L, p_L$, and cannot accommodate a growing coset index $\ell = \ell(p)$.

In this note we replace Tao's algebraic regularity step for multiplicative power-residue constraints by an exact Mellin-space fourth-moment analysis of the two-variable rational maps $(K, G)$ and $(K, \kappa)$, combined with an elementary geometric irreducibility proof (via $\mathrm{GL}_2$-covariance of the cubic discriminant) and Weil's bound for multiplicative character sums on smooth projective curves of genus $\le 4$. This yields:
1. a sharp **$O(p^{3/8}\sqrt{|X||Y||Z|})$** counting error (replacing $O_n(p^{15/16}\sqrt{|X||Y|})$),
2. **nearly triple the power saving** ($p^{23/12} = p^{2 - 1/12}$ in place of $p^{63/32} = p^{2 - 1/32}$),
3. **completely effective absolute constants** with explicit polynomial dependence on the coset index $\ell$, valid even for **growing index $\ell = o(p^{1/20})$**, and
4. a unified proof covering both **coset palettes** and **coset potential sets**.

### Setup for the counting maps
For a prime $p \ge 5$, define the admissible ratio set
$$\mathcal Q_p := \bigl\{q \in \mathbb F_p^\times \setminus \{1, -1\} : (q^2 + 1)(q^2 + q + 1) \neq 0\bigr\},$$
so $|\mathcal Q_p| \ge p - 7$ (and $q \in \mathcal Q_p \iff q^{-1} \in \mathcal Q_p$). For $(u, v) \in (\mathbb F_p^\times)^2$ with $v/u \in \mathcal Q_p$, recall from `quadratic-coset-palettes.md` Sections 2 and 6.4 the rational maps
$$K(u, v) = \frac{u v (u + v)}{u^2 + v^2}, \qquad G(u, v) = -\frac{(u^2 + u v + v^2)(u^2 + v^2)}{u v(u + v)}, \qquad \kappa(u, v) = -\frac{u^2 + v^2}{u v(u + v)(u^2 + u v + v^2)}. \tag{2}$$

### Theorem 1 (Explicit character-sum counting estimate for $(K, G)$ and $(K, \kappa)$)
There exists an explicit absolute constant $C_0 > 0$ such that for every prime $p \ge 5$, every integer $n \ge 1$, every $\eta \in \mathbb F_p^\times$, and all subsets $X, Y, Z \subseteq \mathbb F_p^\times$, setting $d_n := \gcd(n, p - 1) \le n$,
$$T_{n, \eta}^{(G)}(X, Y, Z) := \#\bigl\{(u, v) \in X \times Y : v/u \in \mathcal Q_p,\; K(u, v) \in Z,\; G(u, v)/\eta \in (\mathbb F_p^\times)^n\bigr\}$$
and
$$T_{n, \eta}^{(\kappa)}(X, Y, Z) := \#\bigl\{(u, v) \in X \times Y : v/u \in \mathcal Q_p,\; K(u, v) \in Z,\; \kappa(u, v)/\eta \in (\mathbb F_p^\times)^n\bigr\}$$
both satisfy
$$\left|T_{n, \eta}^{(\bullet)}(X, Y, Z) - \frac{|\mathcal Q_p|}{d_n (p - 1)^2} |X| |Y| |Z|\right| \le C_0\, p^{3/8} \sqrt{|X| |Y| |Z|}. \tag{3}$$

### Theorem 2 (Explicit growing-index power saving for quadratic coset palettes)
There exists an explicit absolute constant $B > 0$ such that for every prime $p \ge 5$, every multiplicative subgroup $C \le \mathbb F_p^\times$ of index $\ell = (p - 1)/|C|$, every $t \in \mathbb F_p^\times$, and arbitrary $A \subseteq \mathbb F_p^\times$, $H \subseteq \mathbb F_p$, any retained subset of (1) forming a simple B-colored graph with $m$ edges satisfies
$$m \le B\, \ell^{5/3} p^{23/12} + B\, \ell^{4/3} p^{4/3} (R + p D)^{1/3}, \tag{4}$$
where
$$D = |t C \setminus A|, \qquad R = \#\bigl\{(a, h) \in (A \cap t C) \times H : (a, h) \text{ is not retained}\bigr\}.$$
In particular, with $D = R = 0$, $m \le B \ell^{5/3} p^{23/12}$, so any coset palette of index $\ell = o(p^{1/20})$ forces $m = o(p^2)$ with arbitrary potential set $H$.

### Theorem 3 (Explicit growing-index power saving for quadratic coset potential sets)
With the same absolute constant $B > 0$ (e.g. $B = 41$), for every prime $p \ge 5$, every subgroup $C \le \mathbb F_p^\times$ of index $\ell$, every $\lambda \in \mathbb F_p^\times$, and arbitrary $A \subseteq \mathbb F_p^\times$, $H \subseteq \mathbb F_p$, any retained subset of (1) forming a simple B-colored graph with $m$ edges satisfies
$$m \le B\, \ell^{5/3} p^{23/12} + B\, \ell^{4/3} p^{4/3} (R + p D)^{1/3}, \tag{5}$$
where
$$D = |\lambda C \setminus H|, \qquad R = \#\bigl\{(a, h) \in A \times (H \cap \lambda C) : (a, h) \text{ is not retained}\bigr\}.$$
In particular, with $D = R = 0$, any coset potential set of index $\ell = o(p^{1/20})$ forces $m = o(p^2)$ with arbitrary palette $A$.

---

## 2. Published inputs

1. **A. Weil, _Sur les courbes algébriques et les variétés qui s'en déduisent_, Hermann, Paris (1948); E. Bombieri, _On exponential sums in finite fields_, Amer. J. Math. 88 (1966), 71–105, Theorem 6; G. I. Perel'muter, _On certain character sums_, Uspekhi Mat. Nauk 18 (1963), 145–149.**
   Let $\widetilde C$ be a smooth, projective, geometrically irreducible curve of genus $g$ over $\mathbb F_p$.
   - *(Point count)* $|\#\widetilde C(\mathbb F_p) - (p + 1)| \le 2 g \sqrt{p}$.
   - *(Multiplicative character sum on $\widetilde C$)* Let $\eta_d$ be a multiplicative character of $\mathbb F_p^\times$ of order $d > 1$, and let $F \in \mathbb F_p(\widetilde C)^\times$ be a rational function not of the form $\lambda h^m$ in $\overline{\mathbb F}_p(\widetilde C)$ for any divisor $m \mid d$ with $m > 1$. Let $S_F \subset \widetilde C(\overline{\mathbb F}_p)$ be the set of points where $d \nmid \mathrm{ord}_P(F)$ (so $S_F$ is contained in the set of zeros and poles of $F$). If $S_F \neq \emptyset$, then the associated Kummer $L$-function is a polynomial of degree $2 g - 2 + |S_F|$ whose reciprocal roots all have modulus $\sqrt{p}$, whence
     $$\left|\sum_{P \in \widetilde C(\mathbb F_p) \setminus S_F} \eta_d(F(P))\right| \le \bigl(2 g - 2 + |S_F|\bigr)\sqrt{p}. \tag{6}$$

2. **H. Iwaniec and E. Kowalski, _Analytic Number Theory_, AMS Colloq. Publ. Vol. 53 (2004), Theorem 11.23.**
   Special case $g = 0$ ($\widetilde C = \mathbb P^1$) of (6): for a nontrivial multiplicative character $\chi$ of order $r > 1$ and $f \in \mathbb F_p[q]$ with $m$ distinct roots in $\overline{\mathbb F}_p$ not an $r$-th power, $|\sum_{q \in \mathbb F_p} \chi(f(q))| \le (m - 1)\sqrt{p}$.

3. **`quadratic-coset-palettes.md`, Lemma 2 and Section 6.5 (eqs. (28)–(29)).**
   The three-color four-cycle configuration and its elementary incidence/color/potential multiplicity bounds ($3p$, $9p$, and $16$).

---

## 3. Exact Mellin reduction of the fourth moment

Pass to reciprocals $r = 1/u$, $s = 1/v$, $w = 1/z$, and write $R_0 = X^{-1}$, $S_0 = Y^{-1}$, $W_0 = Z^{-1} \subseteq \mathbb F_p^\times$. Since $v/u \in \mathcal Q_p \iff s/r \in \mathcal Q_p$, setting $q = s/r \in \mathcal Q_p$ gives
$$\frac{1}{K(r^{-1}, s^{-1})} = \frac{r^2 + s^2}{r + s} = r\, \phi_1(q), \qquad \phi_1(q) := \frac{1 + q^2}{1 + q}, \tag{7}$$
$$G(r^{-1}, s^{-1}) = r^{-1} \phi_2(q), \qquad \phi_2(q) := -\frac{(1 + q + q^2)(1 + q^2)}{q^2(1 + q)}, \tag{8}$$
$$\kappa(r^{-1}, s^{-1}) = r^3 \phi_3(q), \qquad \phi_3(q) := -\frac{q^2(1 + q^2)}{(1 + q)(1 + q + q^2)}. \tag{9}$$

For $\bullet \in \{G, \kappa\}$, let $\epsilon_G = -1$, $\epsilon_\kappa = 3$, $\phi_G = \phi_2$, $\phi_\kappa = \phi_3$. Expanding $\mathbf 1_{(\mathbb F_p^\times)^n}(x) = \frac{1}{d_n}\sum_{\chi^{d_n} = 1} \chi(x)$ gives
$$T_{n, \eta}^{(\bullet)}(X, Y, Z) = \frac{1}{d_n} \sum_{\chi^{d_n} = 1} \overline{\chi(\eta)}\, \langle \mathbf 1_{R_0},\, A_{\chi, W_0}^{(\bullet)} \mathbf 1_{S_0} \rangle, \tag{10}$$
where $A_{\chi, f}^{(\bullet)}$ is the $(p - 1)\times(p - 1)$ matrix indexed by $r, s \in \mathbb F_p^\times$:
$$A_{\chi, f}^{(\bullet)}(r, s) := \mathbf 1_{\mathcal Q_p}(s/r)\, f\!\left(\frac{r^2 + s^2}{r + s}\right) \chi\!\left(r^{\epsilon_\bullet} \phi_\bullet(s/r)\right). \tag{11}$$

### Lemma 4 (Exact Mellin fourth-moment identity)
Let $p \ge 5$ be prime, $\chi \in \widehat{\mathbb F_p^\times}$, and $f : \mathbb F_p^\times \to \mathbb C$ any function with $\sum_{w \in \mathbb F_p^\times} f(w) = 0$. Write $\widehat f(\theta) := \sum_{w \in \mathbb F_p^\times} \overline{\theta(w)} f(w)$ (so $\widehat f(1) = 0$). Define
$$R(q) := \frac{\phi_1(q)}{q} = \frac{1 + q^2}{q(1 + q)}, \qquad \Phi_G(q) := q \phi_2(q) = -(1 + q + q^2) R(q), \qquad \Phi_\kappa(q) := q^{-3}\phi_3(q) = -\frac{R(q)}{1 + q + q^2}. \tag{12}$$
For each $\tau \in \widehat{\mathbb F_p^\times}$, $h \in \mathbb F_p^\times$, and $\theta \in \widehat{\mathbb F_p^\times}$, put
$$W_{\tau}^{(\bullet)}(h, \theta) := \sum_{\substack{q \in \mathcal Q_p \\ h q \in \mathcal Q_p}} \theta\!\left(\frac{R(h q)}{R(q)}\right) \chi\!\left(\frac{\Phi_\bullet(h q)}{\Phi_\bullet(q)}\right) \overline{\tau(\phi_1(q))}. \tag{13}$$
Then, setting $B = A_{\chi, f}^{(\bullet)}$ and $v_\tau(\theta) := \widehat f(\theta)\overline{\widehat f(\tau \theta)}$, we have the exact identity
$$\mathrm{tr}\bigl((B B^*)^2\bigr) = \frac{1}{(p - 1)^3} \sum_{\tau \in \widehat{\mathbb F_p^\times}} \sum_{h \in \mathbb F_p^\times} \left|\sum_{\theta \in \widehat{\mathbb F_p^\times} \setminus \{1\}} v_\tau(\theta)\, W_\tau^{(\bullet)}(h, \theta)\right|^2. \tag{14}$$

*Proof.* Let $M(r, \psi) = (p - 1)^{-1/2} \psi(r)$ be the unitary Mellin matrix on $\mathbb F_p^\times$. Setting $s = q r$ and then $w = r \phi_1(q)$ gives
\begin{align*}
\widehat B(\psi_1, \psi_2) := (M^* B M)(\psi_1, \psi_2)
&= \frac{1}{p - 1} \sum_{q \in \mathcal Q_p} \psi_2(q) \chi(\phi_\bullet(q)) \sum_{r \in \mathbb F_p^\times} (\overline{\psi_1} \psi_2 \chi^{\epsilon_\bullet})(r)\, f(r \phi_1(q)) \\
&= \frac{1}{p - 1} \widehat f(\theta) \sum_{q \in \mathcal Q_p} \psi_2(q)\, \theta(\phi_1(q))\, \chi(\phi_\bullet(q)),
\end{align*}
where $\theta := \psi_1 \overline{\psi_2} \overline{\chi}^{\epsilon_\bullet}$ (so $\psi_2 = \psi_1 \overline{\theta} \overline{\chi}^{\epsilon_\bullet}$). Notice that in both cases $\bullet \in \{G, \kappa\}$, $\overline{\chi}^{\epsilon_\bullet}(q) \chi(\phi_\bullet(q)) = \chi(q^{-\epsilon_\bullet}\phi_\bullet(q)) = \chi(\Phi_\bullet(q))$, while $\overline{\theta}(q) \theta(\phi_1(q)) = \theta(R(q))$. Thus
$$\widehat B(\psi_1, \psi_1 \overline{\theta} \overline{\chi}^{\epsilon_\bullet}) = \frac{1}{p - 1} \widehat f(\theta) \sum_{q \in \mathcal Q_p} \psi_1(q)\, \theta(R(q))\, \chi(\Phi_\bullet(q)).$$
For a shifted row $\tau \psi_1$ with the same column $\psi_2 = \psi_1 \overline{\theta} \overline{\chi}^{\epsilon_\bullet}$, we have $(\tau \psi_1)\overline{\psi_2}\overline{\chi}^{\epsilon_\bullet} = \tau \theta$, so
$$\widehat B(\tau \psi_1, \psi_2) = \frac{1}{p - 1} \widehat f(\tau \theta) \sum_{q_2 \in \mathcal Q_p} \psi_1(q_2)\, \theta(R(q_2))\, \tau(\phi_1(q_2))\, \chi(\Phi_\bullet(q_2)).$$
Summing $\widehat B(\psi_1, \psi_2)\overline{\widehat B(\tau\psi_1, \psi_2)}$ over $\psi_2$ (equivalently over $\theta$) yields
$$(\widehat B \widehat B^*)(\psi_1, \tau \psi_1) = \frac{1}{(p - 1)^2} \sum_{\theta \in \widehat{\mathbb F_p^\times}} v_\tau(\theta) \sum_{q_1, q_2 \in \mathcal Q_p} \psi_1(q_1/q_2)\, \theta\!\left(\frac{R(q_1)}{R(q_2)}\right) \chi\!\left(\frac{\Phi_\bullet(q_1)}{\Phi_\bullet(q_2)}\right) \overline{\tau(\phi_1(q_2))}.$$
Re-indexing by $h = q_1/q_2 \in \mathbb F_p^\times$ ($q_1 = h q_2$) expresses $(\widehat B \widehat B^*)(\psi_1, \tau \psi_1)$ as a multiplicative Fourier series in $\psi_1(h)$. Applying exact Parseval over $\psi_1 \in \widehat{\mathbb F_p^\times}$, summing over $\tau \in \widehat{\mathbb F_p^\times}$, and omitting $\theta = 1$ (since $v_\tau(1) = \widehat f(1)\overline{\widehat f(\tau)} = 0$) proves (14). $\square$

---

## 4. Geometric irreducibility and curve character-sum cancellation

For $h \in \mathbb F_p^\times \setminus \{1\}$, define the rational function
$$U_h(q) := \frac{R(h q)}{R(q)} = \frac{1}{h} \cdot \frac{(1 + h^2 q^2)(1 + q)}{(1 + q^2)(1 + h q)} =: \frac{N_h(q)}{h D_h(q)}, \tag{15}$$
where $N_h(q) = (1 + h^2 q^2)(1 + q)$ and $D_h(q) = (1 + q^2)(1 + h q)$.

### Lemma 5 (Exact geometric irreducibility of $C_{h_1, h_2}$)
Let $p \ge 5$ be a prime and let $h_1, h_2 \in \mathbb F_p^\times \setminus \{1\}$ be distinct. Then the curve
$$C_{h_1, h_2} : \quad U_{h_1}(q_1) = U_{h_2}(q_2)$$
in $\mathbb P^1 \times \mathbb P^1$ is geometrically irreducible over $\overline{\mathbb F}_p$ and its smooth projective normalization $\widetilde C_{h_1, h_2}$ has genus $g(\widetilde C_{h_1, h_2}) \le 4$.

*Proof.* First suppose $h_2 = -1$ (the case $h_1 = -1$ is symmetric). Then $U_{-1}(q_2) = -(1 + q_2)/(1 - q_2)$ has degree $1$, so $q_2 = (U_{h_1}(q_1) + 1)/(U_{h_1}(q_1) - 1)$ identifies $C_{h_1, -1}$ birationally with $\mathbb P^1$, which is geometrically irreducible of genus $0$.

Assume now $h_1, h_2 \in \mathbb F_p^\times \setminus \{1, -1\}$ with $h_1 \neq h_2$. For any $h \in \mathbb F_p^\times \setminus \{1, -1\}$, the roots of $N_h(q)$ are $\{-1, \pm i/h\}$ and the roots of $D_h(q)$ are $\{-1/h, \pm i\}$ (where $i^2 = -1$ in $\overline{\mathbb F}_p$). Since $p$ is odd and $h \notin \{0, 1, -1\}$, these two sets are disjoint (check: $-1 \neq -1/h$; $(-1)^2 + 1 = 2 \neq 0$; $\pm i/h \neq \pm i$ since $h \neq \pm 1$; $(-1/h)^2 \cdot h^2 + 1 = 2 \neq 0$). Hence $U_h : \mathbb P^1 \to \mathbb P^1$ has exact degree $3$, and $C_{h_1, h_2}$ is defined by the bidegree-$(3, 3)$ equation $h_2 N_{h_1}(q_1) D_{h_2}(q_2) - h_1 N_{h_2}(q_2) D_{h_1}(q_1) = 0$, which has arithmetic genus $(3 - 1)(3 - 1) = 4$, so every smooth projective component has genus $\le 4$.

Suppose for contradiction that $C_{h_1, h_2}$ is reducible over $\overline{\mathbb F}_p$. Since $N_{h_j}$ and $D_{h_j}$ are coprime, $C_{h_1, h_2}$ has no vertical or horizontal components. The degrees of the projections of its irreducible components to $\mathbb P^1_{q_2}$ sum to $3$, so at least one component $Z$ projects with degree $1$ onto $\mathbb P^1_{q_2}$. Thus on $Z$, $q_1 = M(q_2)$ is a rational function of $q_2$ satisfying $U_{h_1}(M(q_2)) = U_{h_2}(q_2)$ identically. Comparing degrees gives $3 \deg(M) = 3$, so $M \in \mathrm{PGL}_2(\overline{\mathbb F}_p)$ is a Möbius transformation.

- **Case $h_1^2 = -1$ or $h_2^2 = -1$:** When $h^2 = -1$, $N_h(q) = (1 - q)(1 + q)^2$ has a double zero at $-1$ and a simple zero at $1$, whereas when $h^2 \neq -1$, $N_h(q)$ has three simple zeros. Since $M$ must preserve zero multiplicities of $U_h$, either both or neither satisfy $h^2 = -1$. If both do, then $\{h_1, h_2\} = \{i, -i\}$; without loss of generality $h_1 = i, h_2 = -i$. Then $M$ must fix the double zero $-1$ and simple zero $1$ and map the double pole $-i$ of $U_{-i}$ to the double pole $i$ of $U_i$, uniquely forcing $M(q) = 1/q$. Direct substitution gives
  $$U_i(1/q) = -i \frac{(1 - q^{-1})(1 + q^{-1})^2}{(1 - i q^{-1})(1 + i q^{-1})^2} = \frac{(1 - q)(1 + q)^2}{(1 + i q)(1 - i q)^2} = -i\, U_{-i}(q) \neq U_{-i}(q),$$
  a contradiction.

- **Case $h_1^2 \neq -1$ and $h_2^2 \neq -1$:** Write $M(q) = (\alpha q + \beta)/(\gamma q + \delta)$ with $\Delta_M = \alpha\delta - \beta\gamma \neq 0$. The identity $U_{h_1}(M(q)) = U_{h_2}(q)$ implies that for a nonzero scalar $\lambda \in \overline{\mathbb F}_p^\times$ independent of $v$,
  $$(\gamma q + \delta)^3 \bigl(N_{h_1}(M(q)) - h_1 v D_{h_1}(M(q))\bigr) = \lambda \bigl(N_{h_2}(q) - h_2 v D_{h_2}(q)\bigr)$$
  identically in $(q, v)$. Let $\Delta_h(v)$ be the cubic discriminant with respect to $q$ of
  $$N_h(q) - h v D_h(q) = h^2(1 - v) q^3 + h(h - v) q^2 + (1 - h^2 v) q + (1 - h v).$$
  By $\mathrm{GL}_2$-covariance of the binary cubic discriminant ($\mathrm{Disc}(P \circ M) = \Delta_M^6 \mathrm{Disc}(P)$), we have $\Delta_M^6 \Delta_{h_1}(v) = \lambda^4 \Delta_{h_2}(v)$ identically as polynomials in $v$. Direct expansion gives:
  \begin{align*}
  [v^4]\,\Delta_h(v) &= -4 h^4(1 + h^2)^2, \\
  [v^0]\,\Delta_h(v) &= -4 h^2(1 + h^2)^2, \\
  [v^3]\,\Delta_h(v) &= h\, P_1(h), \qquad [v^1]\,\Delta_h(v) = P_1(h),
  \end{align*}
  where $P_1(h) := 4 h^2(1 - 5 h + 12 h^2 + 12 h^3 - 5 h^4 + h^5)$.
  Since $h_j^2 \neq -1$, both $[v^4]\Delta_{h_j}$ and $[v^0]\Delta_{h_j}$ are nonzero, so comparing their ratio yields $h_1^{-2} = h_2^{-2}$. Since $h_1 \neq h_2$, this forces $h_2 = -h_1$.
  Next, comparing $[v^3]\Delta_h$ and $[v^1]\Delta_h$ gives $h_1 P_1(h_2) = h_2 P_1(h_1) = -h_1 P_1(h_1)$, and comparing $[v^1]\Delta_h / [v^4]\Delta_h$ gives $P_1(h_1) = P_1(-h_1)$ (since $[v^4]\Delta_h$ is even in $h$). Thus $P_1(h_1) = P_1(-h_1) = 0$. Taking even and odd parts of $P_1(h) / (4 h^2)$ at $t = h_1^2 \neq 0$ forces both
  $$t^2 + 12 t - 5 = 0 \qquad \text{and} \qquad 5 t^2 - 12 t - 1 = 0.$$
  Adding gives $6(t^2 - 1) = 0$. Since $p \ge 5$, $t = \pm 1$. Neither is possible: $t = -1$ contradicts $h_1^2 \neq -1$, while $t = 1$ gives $1 + 12 - 5 = 8 \neq 0$ in $\mathbb F_p$. Contradiction. $\square$

### Lemma 6 (Uniform curve-sum bound on $\widetilde W_\tau^{(\bullet)}$)
Let $p \ge 5$ be a prime and let $\widetilde W_\tau^{(\bullet)}$ be the $(p - 2) \times (p - 2)$ matrix with entries $W_\tau^{(\bullet)}(h, \theta)$ indexed by $h \in \mathbb F_p^\times \setminus \{1\}$ and $\theta \in \widehat{\mathbb F_p^\times} \setminus \{1\}$. Then there is an explicit absolute constant $C_2 > 0$ (independent of $p, \chi, \tau$) such that for every $\chi, \tau \in \widehat{\mathbb F_p^\times}$ and both $\bullet \in \{G, \kappa\}$,
$$\bigl\|\widetilde W_\tau^{(\bullet)}\bigr\|_{2 \to 2}^2 \le C_2\, p^{5/2}. \tag{16}$$

*Proof.* Write $\mathcal Q_h := \{q \in \mathcal Q_p : h q \in \mathcal Q_p\}$ and $c_{\tau, h}^{(\bullet)}(q) := \chi(\Phi_\bullet(h q)/\Phi_\bullet(q)) \overline{\tau(\phi_1(q))}$. By orthogonality of multiplicative characters $\theta \in \widehat{\mathbb F_p^\times}$, for any $h_1, h_2 \in \mathbb F_p^\times \setminus \{1\}$,
$$\bigl(\widetilde W_\tau^{(\bullet)} (\widetilde W_\tau^{(\bullet)})^*\bigr)(h_1, h_2) = (p - 1) \sum_{\substack{(q_1, q_2) \in \mathcal Q_{h_1} \times \mathcal Q_{h_2} \\ U_{h_1}(q_1) = U_{h_2}(q_2)}} c_{\tau, h_1}^{(\bullet)}(q_1) \overline{c_{\tau, h_2}^{(\bullet)}(q_2)} - W_\tau^{(\bullet)}(h_1, 1) \overline{W_\tau^{(\bullet)}(h_2, 1)}. \tag{17}$$

**Step 1. Universal trivial bound (for exceptional pairs).**
For any $h \in \mathbb F_p^\times \setminus \{1\}$, $U_h(q)$ has degree at most $3$ (degree $1$ if $h = -1$, degree $3$ otherwise), so every fiber $U_h^{-1}(v)$ has size at most $3$. By Parseval over $\theta \in \widehat{\mathbb F_p^\times}$ and Cauchy–Schwarz on each fiber,
$$\sum_{\theta \neq 1} |W_\tau^{(\bullet)}(h, \theta)|^2 \le \sum_{\theta \in \widehat{\mathbb F_p^\times}} |W_\tau^{(\bullet)}(h, \theta)|^2 = (p - 1) \sum_{v \in \mathbb F_p^\times} \left|\sum_{\substack{q \in \mathcal Q_h \\ U_h(q) = v}} c_{\tau, h}^{(\bullet)}(q)\right|^2 \le 3(p - 1)^2.$$
Hence by Cauchy–Schwarz, for **every** pair $(h_1, h_2) \in (\mathbb F_p^\times \setminus \{1\})^2$,
$$\bigl|\bigl(\widetilde W_\tau^{(\bullet)} (\widetilde W_\tau^{(\bullet)})^*\bigr)(h_1, h_2)\bigr| \le 3(p - 1)^2 < 3 p^2. \tag{18}$$

**Step 2. Explicit exceptional locus $\mathcal E_p$ of size $O(p)$.**
Fix a primitive cube root of unity $\omega \in \overline{\mathbb F}_p$ (valid since $p \ge 5$). Call $h_1 \in \mathbb F_p^\times \setminus \{1\}$ *bad* if any of the following hold:
1. $h_1 = -1$, $h_1^2 = -1$, or $h_1^2 + h_1 + 1 = 0$ (at most $5$ values);
2. $v_1 := U_{h_1}(\omega) = \frac{\omega(1 + h_1^2 \omega^2)}{h_1(1 + h_1 \omega)}$ satisfies $v_1 \in \{0, \infty, 1\}$ or $4 v_1^2 - 4 v_1 - 1 = 0$ (since $h_1 \mapsto v_1$ has degree $2$ in $h_1$, at most $2 + 1 + 2 + 4 = 9$ values);
3. $N_{h_1}'(\omega) D_{h_1}(\omega) - N_{h_1}(\omega) D_{h_1}'(\omega) = 0$. Direct expansion in $\mathbb Z[\omega][h_1]$ gives
   $$(2 - \omega) + 3\omega\, h_1 - 3 h_1^2 + (1 - 2\omega) h_1^3,$$
   whose $h_1^2$ coefficient $-3$ is nonzero in $\mathbb F_p$ for all $p \ge 5$ (at most $3$ values).

Thus at most $17$ values of $h_1$ are bad. For each non-bad $h_1$, call $h_2 \in \mathbb F_p^\times \setminus \{1\}$ *bad for $h_1$* if any of the following hold:
1. $h_2 \in \{-1, h_1\}$, $h_2^2 + h_2 + 1 = 0$, $1 + h_2 \omega = 0$, or $1 + h_2^2 \omega^2 = 0$ (at most $7$ values; ensuring $U_{h_2}(\omega) \notin \{0, \infty\}$ as well);
2. $\Delta_{h_2}(v_1) = 0$: as a polynomial in $h_2$, its $h_2^8$ coefficient is $-4 v_1^4 + 4 v_1^3 + v_1^2 = -v_1^2(4 v_1^2 - 4 v_1 - 1) \neq 0$, so at most $8$ values of $h_2$;
3. $U_{h_2}(\alpha) = v_1$ for some $\alpha \in \{\omega, \omega^2, \omega/h_2, \omega^2/h_2\}$: each of $U_{h_2}(\omega) = \frac{\omega(1+h_2^2\omega^2)}{h_2(1+h_2\omega)}$ and $U_{h_2}(\omega/h_2) = \frac{\omega^2(h_2+\omega)}{h_2^2+\omega^2}$ (and conjugates) is nonconstant of degree $2$ in $h_2$, giving at most $8$ values of $h_2$;
4. $h_2^2 + 6 h_2 + 1 = 0$ (at most $2$ values);
5. a root $q_2$ of $h_2 q_2^2 - (h_2 + 1) q_2 - 1 = 0$ lies in $\{\omega, \omega^2, \omega/h_2, \omega^2/h_2\}$: substituting $q_2 = \omega$ gives $h_2(\omega^2 - \omega) = -\omega^2$ and substituting $q_2 = \omega/h_2$ gives $h_2(-\omega^2) = \omega(\omega - 1)$, each linear in $h_2$ with nonzero coefficient since $p \ge 5$ (at most $4$ values).

Let $\mathcal E_p \subset (\mathbb F_p^\times \setminus \{1\})^2$ be the set of all pairs where $h_1$ is bad or $h_2$ is bad for $h_1$. Then
$$|\mathcal E_p| \le 17 p + 29 p = 46 p. \tag{19}$$

**Step 3. Curve-sum bound for all $(h_1, h_2) \notin \mathcal E_p$.**
Fix $(h_1, h_2) \notin \mathcal E_p$. By Lemma 5, $\widetilde C_{h_1, h_2}$ is geometrically irreducible of genus $g \le 4$.

From (12) and $U_{h_1}(q_1) = U_{h_2}(q_2)$ on $C_{h_1, h_2}$, the factors $U_{h_1}(q_1)$ and $U_{h_2}(q_2)$ cancel in the $\chi$-argument:
$$\frac{\Phi_G(h_1 q_1)/\Phi_G(q_1)}{\Phi_G(h_2 q_2)/\Phi_G(q_2)} = \frac{1 + h_1 q_1 + h_1^2 q_1^2}{1 + q_1 + q_1^2} \cdot \frac{1 + q_2 + q_2^2}{1 + h_2 q_2 + h_2^2 q_2^2},$$
$$\frac{\Phi_\kappa(h_1 q_1)/\Phi_\kappa(q_1)}{\Phi_\kappa(h_2 q_2)/\Phi_\kappa(q_2)} = \left(\frac{1 + h_1 q_1 + h_1^2 q_1^2}{1 + q_1 + q_1^2} \cdot \frac{1 + q_2 + q_2^2}{1 + h_2 q_2 + h_2^2 q_2^2}\right)^{-1}.$$
(Indeed, $\Phi_\kappa(h q)/\Phi_\kappa(q) = U_h(q) \frac{1 + q + q^2}{1 + h q + h^2 q^2}$.)
Let $\eta$ generate $\widehat{\mathbb F_p^\times}$, write $\chi = \eta^a$ and $\tau = \eta^b$, and set $\sigma_G = +1, \sigma_\kappa = -1$. Then on $C_{h_1, h_2}$,
$$c_{\tau, h_1}^{(\bullet)}(q_1)\overline{c_{\tau, h_2}^{(\bullet)}(q_2)} = \eta\bigl(F(q_1, q_2)\bigr), \qquad F(q_1, q_2) := \left(\frac{1 + h_1 q_1 + h_1^2 q_1^2}{1 + q_1 + q_1^2} \cdot \frac{1 + q_2 + q_2^2}{1 + h_2 q_2 + h_2^2 q_2^2}\right)^{\sigma_\bullet a} \left(\frac{\phi_1(q_2)}{\phi_1(q_1)}\right)^b.$$

- **Case $(\chi, \tau) = (1, 1)$:** By Weil's bound on $\widetilde C_{h_1, h_2}$ ($g \le 4$), $|\#\widetilde C_{h_1, h_2}(\mathbb F_p) - (p + 1)| \le 8\sqrt{p}$. Passing from $\widetilde C_{h_1, h_2}(\mathbb F_p)$ to the affine admissible set $(C_{h_1, h_2} \cap (\mathcal Q_{h_1} \times \mathcal Q_{h_2}))(\mathbb F_p)$ removes at most $16$ values of $q_1$ (each with $\le 3$ points), at most $16$ values of $q_2$ ($\le 3$ points each), and at most $p_a = 4$ singular points of $C_{h_1, h_2}$ ($\le 3$ branches each), hence at most $108$ points. Also $|\mathcal Q_{h_j}| \in [\max(0, p - 13), p - 1]$, so $|(p^2 - 1) - |\mathcal Q_{h_1}||\mathcal Q_{h_2}|| \le 26 p$ for all $p \ge 5$ (for $p \le 13$ trivially $\le p^2 \le 13 p$; for $p > 13$ at most $(p^2 - 1) - (p - 13)^2 < 26 p$). Substituting into (17) gives
  $$\bigl|\bigl(\widetilde W_1^{(\bullet)} (\widetilde W_1^{(\bullet)})^*\bigr)(h_1, h_2)\bigr| \le (p - 1)(8\sqrt{p} + 108) + 26 p \le 149 p^{3/2}.$$

- **Case $(\chi, \tau) \neq (1, 1)$:** Put $g_0 = \gcd(p - 1, a, b)$, $d = (p - 1)/g_0 \ge 2$, $a' = a/g_0$, $b' = b/g_0$, and $\eta_d = \eta^{g_0}$ (order $d$, with $\gcd(a', b', d) = 1$). Then $\eta(F) = \eta_d(F')$, where $F'$ has exponents $(\sigma_\bullet a', b')$. We compute $\mathrm{ord}(F')$ at two explicit smooth points of $C_{h_1, h_2}$:
  1. **Point $P = (\omega, q_2)$:** Since $h_1$ is non-bad, $U_{h_1}$ is unramified at $\omega$, $v_1 = U_{h_1}(\omega) \notin \{0, \infty, 1\}$, and $1 + h_1 \omega + h_1^2 \omega^2 \neq 0$, while $\phi_1(\omega) = \omega^2 \notin \{0, \infty\}$. Since $h_2$ is non-bad for $h_1$, $\Delta_{h_2}(v_1) \neq 0$, so $U_{h_2}(q_2) = v_1$ has three simple finite roots $q_2 \notin \{-1, \pm i, \omega, \omega^2, \omega/h_2, \omega^2/h_2\}$. Choosing any such root gives a smooth point $P = (\omega, q_2)$ where $q_1 - \omega$ is a local uniformizer, $1 + q_1 + q_1^2$ has a simple zero, and all other factors of $F'$ are units. Hence $\mathrm{ord}_P(F') = -\sigma_\bullet a'$.
  2. **Point $P' = (\infty, q_2')$:** Near $q_1 = \infty$ ($t = 1/q_1$), $U_{h_1}(1/t) = 1 + (1 - h_1^{-1})t + O(t^2)$ is unramified since $h_1 \neq 1$, $\phi_1(q_1)$ has a simple pole, and $(1 + h_1 q_1 + h_1^2 q_1^2)/(1 + q_1 + q_1^2) \to h_1^2 \neq 0$. The equation $U_{h_2}(q_2) = 1$ factors as $q_2 = \infty$ and $h_2 q_2^2 - (h_2 + 1) q_2 - 1 = 0$, whose discriminant $h_2^2 + 6 h_2 + 1 \neq 0$ yields two simple finite roots $q_2' \notin \{-1, \pm i, \omega, \omega^2, \omega/h_2, \omega^2/h_2\}$ (at $-1$ the quadratic equals $2 h_2 \neq 0$; at $\pm i$ it equals $-(h_2 + 1)(1 \pm i) \neq 0$). Choosing either root gives a smooth point $P' = (\infty, q_2')$ where $1/q_1$ is a local uniformizer, $\phi_1(q_1)$ has a simple pole, and all other factors of $F'$ are units. Hence $\mathrm{ord}_{P'}(F') = +b'$.

  If $F' = \lambda h^m$ in $\overline{\mathbb F}_p(\widetilde C_{h_1, h_2})$ for some $m \mid d$, then $m \mid \mathrm{ord}_P(F') = -\sigma_\bullet a'$ and $m \mid \mathrm{ord}_{P'}(F') = b'$, contradicting $\gcd(a', b', d) = 1$ unless $m = 1$. Moreover, at least one of $P, P'$ lies in $S_{F'}$ (since $d$ cannot divide both $a'$ and $b'$), so $S_{F'} \neq \emptyset$. Every zero or pole of $F'$ lies over the $8$ values $\{\omega, \omega^2, \omega/h_1, \omega^2/h_1, \pm i, -1, \infty\}$ of $q_1$ or the corresponding $8$ values of $q_2$, giving $|S_{F'}| \le 48$. By Weil–Bombieri (eq. (6), with $g \le 4$) and the $\le 108$ boundary/singularity discrepancy,
  $$\left|\sum_{\substack{(q_1, q_2) \in \mathcal Q_{h_1} \times \mathcal Q_{h_2} \\ U_{h_1}(q_1) = U_{h_2}(q_2)}} c_{\tau, h_1}^{(\bullet)}(q_1) \overline{c_{\tau, h_2}^{(\bullet)}(q_2)}\right| \le (2 \cdot 4 - 2 + 48)\sqrt{p} + 108 = 54\sqrt{p} + 108.$$

  For the second term $W_\tau^{(\bullet)}(h_1, 1)\overline{W_\tau^{(\bullet)}(h_2, 1)}$ in (17): for both $h \in \{h_1, h_2\}$, Step 2 excludes $h^2 + h + 1 = 0$, $1 + h \omega = 0$, and $1 + h^2 \omega^2 = 0$, so $U_h(\omega) \notin \{0, \infty\}$ and $1 + h\omega + h^2\omega^2 \neq 0$. Consequently, the one-variable rational function $(\Phi_\bullet(hq)/\Phi_\bullet(q))^{a'} \phi_1(q)^{-b'}$ on $\mathbb P^1_q$ has valuation $-\sigma_\bullet a'$ at $q = \omega$ and $+b'$ at $q = \infty$, hence is not an $m$-th power for any $m \mid d$, $m > 1$, and has at most $10$ finite zeros/poles (writing $f_1/f_2$ as the polynomial $f_1 f_2^{d-1}$ for $\eta_d$). By Iwaniec–Kowalski Theorem 11.23 (and $\le 13 \le 16$ excluded points of $\mathbb F_p \setminus \mathcal Q_h$), $|W_\tau^{(\bullet)}(h, 1)| \le 9\sqrt{p} + 16$. Therefore, for all $p \ge 5$,
  $$\bigl|\bigl(\widetilde W_\tau^{(\bullet)} (\widetilde W_\tau^{(\bullet)})^*\bigr)(h_1, h_2)\bigr| \le (p - 1)(54\sqrt{p} + 108) + (9\sqrt{p} + 16)^2 \le 250 p^{3/2}.$$

**Step 4. Frobenius norm conclusion.**
Combining (18), (19), and Step 3 gives, for every $\chi, \tau \in \widehat{\mathbb F_p^\times}$ and $p \ge 5$,
$$\mathrm{tr}\Bigl(\bigl(\widetilde W_\tau^{(\bullet)} (\widetilde W_\tau^{(\bullet)})^*\bigr)^2\Bigr) \le 46 p \cdot 9 p^4 + p^2 \cdot (250 p^{3/2})^2 = 62{,}914\, p^5.$$
Taking square roots yields $\|\widetilde W_\tau^{(\bullet)}\|_{2\to 2}^2 \le 251\, p^{5/2}$, proving (16) with $C_2 = 251$. $\square$

---

## 5. Proofs of Theorems 1, 2, and 3

### Proof of Theorem 1
First let $f : \mathbb F_p^\times \to \mathbb C$ have mean zero ($\sum_{w \neq 0} f(w) = 0$) and $\chi \in \widehat{\mathbb F_p^\times}$. Estimate the right-hand side of Lemma 4 (eq. (14)):
- **$h = 1$:** Here $W_\tau^{(\bullet)}(1, \theta) = \sum_{q \in \mathcal Q_p} \overline{\tau(\phi_1(q))}$ is independent of $\theta$.
  - For $\tau = 1$: $|W_1^{(\bullet)}(1, \theta)| = |\mathcal Q_p| \le p - 1$ and $\sum_{\theta \neq 1} v_1(\theta) = (p - 1)\|f\|_2^2$, contributing at most $\frac{(p-1)^2}{(p-1)^3}((p-1)\|f\|_2^2)^2 = (p - 1)\|f\|_2^4$.
  - For $\tau \neq 1$: $\phi_1(q) = (1 + q^2)/(1 + q)$ has three distinct roots/poles $\{\pm i, -1\}$ in $\overline{\mathbb F}_p$ (not a power of a rational function), so by Iwaniec–Kowalski Theorem 11.23, $|\sum_{q \in \mathcal Q_p} \overline{\tau(\phi_1(q))}| \le 2\sqrt{p} + 7$. Since $\sum_{\theta} \widehat f(\theta)\overline{\widehat f(\tau\theta)} = (p - 1)\sum_{w \neq 0} |f(w)|^2 \overline{\tau(w)}$, Parseval in $\tau$ gives
    $$\sum_{\tau \neq 1} \left|\sum_{\theta \neq 1} v_\tau(\theta)\right|^2 \le (p - 1)^3 \|f\|_4^4 \le (p - 1)^3 \|f\|_2^4.$$
    Thus the $h = 1, \tau \neq 1$ terms contribute at most $(2\sqrt{p} + 7)^2 \|f\|_2^4$.
- **$h \neq 1$:** By Lemma 6 and $\sum_{\tau} \sum_{\theta \neq 1} |v_\tau(\theta)|^2 = (p - 1)^2 \|f\|_2^4$,
  $$\frac{1}{(p - 1)^3} \sum_{\tau} \sum_{h \neq 1} \left|\sum_{\theta \neq 1} v_\tau(\theta) W_\tau^{(\bullet)}(h, \theta)\right|^2 \le \frac{C_2 p^{5/2}}{(p - 1)^3} \cdot (p - 1)^2 \|f\|_2^4 \le \frac{5}{4} C_2 p^{3/2} \|f\|_2^4$$
  (using $p - 1 \ge \frac{4}{5} p$ for $p \ge 5$).

Combining both parts gives $\mathrm{tr}((A_{\chi, f}^{(\bullet)} (A_{\chi, f}^{(\bullet)})^*)^2) \le C_3 p^{3/2} \|f\|_2^4$ (with $C_3 = \frac{5}{4} C_2 + 30 \le 344$), whence
$$\bigl\|A_{\chi, f}^{(\bullet)}\bigr\|_{2 \to 2} \le C_3^{1/4} p^{3/8} \|f\|_2 \le 4.4\, p^{3/8} \|f\|_2. \tag{20}$$

Now take $f = \mathbf 1_{W_0} - \frac{|W_0|}{p - 1}\mathbf 1_{\mathbb F_p^\times}$, so $\sum_{w \neq 0} f(w) = 0$ and $\|f\|_2^2 = |W_0|(1 - |W_0|/(p - 1)) \le |W_0| = |Z|$. Write $A_{\chi, W_0}^{(\bullet)} = \frac{|W_0|}{p - 1} A_{\chi, \mathbf 1}^{(\bullet)} + A_{\chi, f}^{(\bullet)}$.
- For $\chi = 1$: in the Mellin basis, $A_{1, \mathbf 1}^{(\bullet)}$ is diagonal with entry $|\mathcal Q_p|$ at $\psi = 1$ and entries $\sum_{q \in \mathcal Q_p} \psi(q)$ at $\psi \neq 1$. Since $|\mathbb F_p^\times \setminus \mathcal Q_p| \le 6$, $|\sum_{q \in \mathcal Q_p} \psi(q)| \le 6$, so $\|A_{1, \mathbf 1}^{(\bullet)} - \frac{|\mathcal Q_p|}{p - 1} J\|_{2\to 2} \le 6$. Hence
  $$\left|\langle \mathbf 1_{R_0}, A_{1, W_0}^{(\bullet)} \mathbf 1_{S_0} \rangle - \frac{|\mathcal Q_p|}{(p - 1)^2} |X| |Y| |Z|\right| \le \left(\frac{6 |Z|}{p - 1} + 4.4\, p^{3/8} \sqrt{|Z|}\right)\sqrt{|X| |Y|} \le 11\, p^{3/8}\sqrt{|X| |Y| |Z|}.$$
- For $\chi \neq 1$: in the Mellin basis, $A_{\chi, \mathbf 1}^{(\bullet)}$ has a single nonzero shifted diagonal $\psi_1 = \psi_2 \chi^{\epsilon_\bullet}$ with entries $\sum_{q \in \mathcal Q_p} \psi_2(q) \chi(\phi_\bullet(q))$. Since $\chi \neq 1$, the factor $1 + q + q^2$ carries nontrivial character $\chi$ (with at most $6$ distinct roots/poles total in $\phi_\bullet$), so Iwaniec–Kowalski Theorem 11.23 gives $\|A_{\chi, \mathbf 1}^{(\bullet)}\|_{2\to 2} \le 5\sqrt{p} + 6$. Using $|Z|/(p - 1) \le \sqrt{|Z|}/\sqrt{p - 1}$ and $p \ge 5$,
  $$\left|\frac{|Z|}{p - 1} \langle \mathbf 1_{R_0}, A_{\chi, \mathbf 1}^{(\bullet)} \mathbf 1_{S_0} \rangle\right| \le \frac{5\sqrt{p} + 6}{\sqrt{p - 1}}\sqrt{|X| |Y| |Z|} \le 9\sqrt{|X| |Y| |Z|} \le 9\, p^{3/8} \sqrt{|X| |Y| |Z|}.$$
  Adding $\|A_{\chi, f}^{(\bullet)}\|_{2\to 2} \sqrt{|X||Y|} \le 4.4\, p^{3/8}\sqrt{|X||Y||Z|}$ gives $|\langle \mathbf 1_{R_0}, A_{\chi, W_0}^{(\bullet)} \mathbf 1_{S_0} \rangle| \le 14\, p^{3/8}\sqrt{|X||Y||Z|}$.

Averaging over the $d_n$ characters $\chi^{d_n} = 1$ in (10) proves (3) with $C_0 = 14$. $\square$

### Proof of Theorem 2 (coset palette)
For $p \in \{5, 7\}$, the trivial bound $m \le p^2 \le 7^{1/12} p^{23/12}$ holds for any $B \ge 2$. Assume $p \ge 11$, so $|\mathcal Q_p| \ge p - 7 \ge \frac{4}{11}(p - 1) > \frac{1}{3}(p - 1)$.

Let $h = |H \setminus \{0\}|$. Since $C = (\mathbb F_p^\times)^\ell$ has index $\ell$, choose a coset $\lambda C$ such that $H_0 := H \cap \lambda C$ has size $h_0 \ge h / \ell$. Apply Theorem 1 with $\bullet = G$, $X = Y = Z = H_0$, $n = 3\ell$ ($d_n = \gcd(3\ell, p - 1) \le 3\ell$), and $\eta = t^3$:
$$T_{3\ell, t^3}^{(G)}(H_0, H_0, H_0) \ge \frac{h_0^3}{9 \ell p} - C_0 p^{3/8} h_0^{3/2}.$$
Every counted pair $(u, v) \in H_0^2$ has $v/u \in \mathcal Q_p$ (in particular $u \neq v$ and $(u, v)$ lies in the admissible open set of `quadratic-coset-palettes.md` Section 2), $k = K(u, v) \in H_0$, and $G(u, v)/t^3 = s^{3\ell}$ for some $s \in \mathbb F_p^\times$. Setting $a = t s^\ell \in t C$, $b = a k/v \in t C$, and $c = a k/u \in t C$ produces a nondegenerate three-color four-cycle configuration of `quadratic-coset-palettes.md` Lemma 2 (at least one configuration per counted pair).

Since the retained graph is B-colored, every such configuration must lose either a color in $t C \setminus A$ (at most $3p$ configurations per missing color) or an incidence in $(A \cap t C) \times H$ (at most $16$ configurations per omitted incidence, by Lemma 2). Thus
$$\frac{h_0^3}{9 \ell p} - C_0 p^{3/8} h_0^{3/2} \le 3 p D + 16 R.$$
- If $C_0 p^{3/8} h_0^{3/2} \ge \frac{h_0^3}{18 \ell p}$, then $h_0 \le (18 C_0)^{2/3} \ell^{2/3} p^{11/12}$, so $h \le \ell h_0 \le (18 C_0)^{2/3} \ell^{5/3} p^{11/12}$.
- Otherwise $\frac{h_0^3}{18 \ell p} \le 16(R + p D)$, so $h^3 \le \ell^3 h_0^3 \le 288 \ell^4 p(R + p D)$, giving $h \le 288^{1/3} \ell^{4/3} p^{1/3}(R + p D)^{1/3}$.

Since every potential value $h' \in H$ accounts for at most $|A| < p$ incidences and potential $0$ contributes at most $p - 1$ incidences, $m \le p(h + 1) \le B \ell^{5/3} p^{23/12} + B \ell^{4/3} p^{4/3}(R + p D)^{1/3}$ with an explicit absolute constant $B$ (e.g. $B = (18 C_0)^{2/3} + 1 < 41$). $\square$

### Proof of Theorem 3 (coset potential set)
Again $p \in \{5, 7\}$ is trivial; assume $p \ge 11$, so $|\mathcal Q_p| > \frac{1}{3}(p - 1)$. Let $d = |A|$, and choose a coset $\mu C$ such that $A_0^{-1} := A^{-1} \cap \mu C$ has size $d_0 \ge d / \ell$. Apply Theorem 1 with $\bullet = \kappa$, $X = Y = Z = A_0^{-1}$, $n = \ell$ ($d_n = \ell$), and $\eta = \lambda$:
$$T_{\ell, \lambda}^{(\kappa)}(A_0^{-1}, A_0^{-1}, A_0^{-1}) \ge \frac{d_0^3}{3 \ell p} - C_0 p^{3/8} d_0^{3/2}.$$
Each counted pair $(s, t) \in (A_0^{-1})^2$ with $w = K(s, t) \in A_0^{-1}$ and $\kappa(s, t)/\lambda \in C$ defines $a = 1/w, b = 1/s, c = 1/t \in A$ and potentials $k_1 = \kappa(s, t) \in \lambda C$, $u = k_1 t/w \in \lambda C$, $v = k_1 s/w \in \lambda C$ (since $s/w, t/w \in C$). Because $t/s \in \mathcal Q_p$, these form a nondegenerate three-color four-cycle configuration (`quadratic-coset-palettes.md` Section 6.4), and distinct pairs $(s, t)$ yield distinct ordered configurations. By `quadratic-coset-palettes.md` Section 6.5 (eq. (29)), each missing potential in $\lambda C \setminus H$ destroys at most $9p$ configurations and each omitted incidence in $A \times (H \cap \lambda C)$ destroys at most $16$ configurations, so
$$\frac{d_0^3}{3 \ell p} - C_0 p^{3/8} d_0^{3/2} \le 9 p D + 16 R.$$
Splitting cases exactly as in Theorem 2 gives $d \le \ell d_0 \le (6 C_0)^{2/3} \ell^{5/3} p^{11/12} + 96^{1/3} \ell^{4/3} p^{1/3}(R + p D)^{1/3}$. Since $m \le p d$, this proves (5). $\square$

---

## 6. Scope, limitations, and comparison

1. **Relationship to `quadratic-coset-palettes.md`.** Theorems 2 and 3 strictly sharpen `quadratic-coset-palettes.md` Theorem 1 (and the coset case of Theorem 5) from $O_L(p^{63/32}) + O_L(p^{4/3}(R + pD)^{1/3})$ to explicit $O(\ell^{5/3} p^{23/12}) + O(\ell^{4/3} p^{4/3}(R + pD)^{1/3})$, removing both Tao's algebraic regularity lemma and the ultraproduct compactness step, and extending the result to growing index $\ell = o(p^{1/20})$.
2. **What remains exclusive to `quadratic-coset-palettes.md`.** Theorem 5 of `quadratic-coset-palettes.md` also handles arbitrary fixed-complexity ring-language definable palettes/potentials beyond multiplicative cosets (e.g., general polynomial images and non-Kummer covers), where finite-cover compatibility and Tao's regularity lemma are still used.
3. **Comparison with `quadratic-color-fourier.txt`.** That note proves $m \le C p^{11/6} M_A^{1/3} M_H^{2/3}$, which requires a multiplicative Fourier $\ell^1$ bound on *both* $A$ and $H$ (for a coset $A$ of index $\ell$, $M_A = 1$, but for arbitrary $H$, $M_H$ can be $\Theta(\sqrt{p})$, making $p^{11/6} M_H^{2/3} \sim p^{13/6}$ trivial). Theorems 2 and 3 require **no** Fourier hypothesis on the arbitrary side $H$ (or $A$).
4. **Unrestricted #810.** As in `quadratic-coset-palettes.md`, these theorems apply only to the specified common-potential model when one side is (nearly) a multiplicative coset of index $o(p^{1/20})$, not to two arbitrary sets or unrestricted Erdős problem #810.
