# Breaking the $O_D(p^{7/8})$ and $O_D(p^{19/10})$ barriers for higher-degree monomial and Laurent-monomial intercepts

This note establishes a sub-$p^{7/8}$ weighted spectral bound and a sub-$p^{19/10}$ common-support edge bound for the affine crossed-involution operator $S_w$ for all higher-degree monomial intercepts $\beta(a) = c a^d + c_1 a + c_0$ ($d \ge 3$) and Laurent-monomial intercepts ($d \le -1$), complementing our quadratic sharpening (`quadratic-affine-operator-sharpening.md`) and improving `polynomial-affine-supports.md` on this family. We also record a short, completely Weil-free elementary $L^4$-restriction proof of the $O_D(p^{3/8}\|w\|_2)$ bound for arbitrary degree-$D$ polynomials $\beta$, and document the exact structural boundaries where toric Newton nondegeneracy fails (non-monomial $\beta$, higher moments $m \ge 3$) as well as the exact finite-field bilinear oscillatory-integral obstruction behind the dense $O(p^{7/8})$ barrier for $C_{s,w}$.

This is a restricted-class theorem for proper $B$-colorings, not a solution of unrestricted Erdős problem #810.

---

## 1. Setup and main results

Let $p$ be a prime and let $\beta : \mathbb F_p^\times \to \mathbb F_p$ be an intercept function. For each $a \in \mathbb F_p^\times$, let $\sigma_a(x) = a x + \beta(a)$ and let
$$\tau_a(x, y) = \left(\frac{y - \beta(a)}{a},\; a x + \beta(a)\right)$$
be the crossed involution on $V = \mathbb F_p^2$. For any complex weight $w : \mathbb F_p^\times \to \mathbb C$ with support size $d_w := |\mathrm{supp}(w)|$, define the weighted operator
$$(S_w f)(x, y) = \sum_{a \in \mathbb F_p^\times} w(a)\, f\bigl(\tau_a(x, y)\bigr), \qquad (P f)(x, y) = \frac{1}{p^2} \sum_{u, v \in \mathbb F_p} f(u, v).$$
As in `polynomial-affine-supports.md`, for a palette $A \subseteq \mathbb F_p^\times$ of size $d = |A|$ and supports $D_a \subseteq X \subseteq \mathbb F_p$ forming a simple, proper, $C_4$-rainbow ($B$-colored) graph of edges $(x, \sigma_a(x))$ ($x \in D_a$, color $a \in A$), set
$$m = \sum_{a \in A} |D_a|, \qquad R = \sum_{a \in A} \bigl(|X| - |D_a|\bigr).$$

We consider Laurent-monomial intercepts with arbitrary affine term:
$$\beta(a) = c a^d + c_1 a + c_0 \qquad (c \in \mathbb F_p^\times,\; c_1, c_0 \in \mathbb F_p,\; d \in \mathbb Z \setminus \{0, 1\}), \tag{1}$$
and define the **effective degree**
$$D := \begin{cases} d & \text{if } d \ge 2, \\ 1 - d & \text{if } d \le -1. \end{cases}$$
Thus $D = 2$ corresponds to $d \in \{2, -1\}$ (quadratic and hyperbolic intercepts), and $D \ge 3$ corresponds to $d \ge 3$ or $d \le -2$.

### Theorem 1 (Hyperbolic intercept $d = -1$: $O(p^{3/4})$ bound)
Let $p \ge 3$ be an odd prime, let $\beta(a) = c a^{-1} + c_1 a + c_0$ with $c \in \mathbb F_p^\times$ and $c_1, c_0 \in \mathbb F_p$, and let $w : \mathbb F_p^\times \to \mathbb C$ be any complex weight. Then
$$\left\|S_w - \Bigl(\sum_{a \in \mathbb F_p^\times} w(a)\Bigr) P\right\|_{2\to 2} \le (5 p)^{1/4} \|w\|_2 \le 5^{1/4} p^{1/4} d_w^{1/2} \|w\|_\infty \le 5^{1/4} p^{3/4} \|w\|_\infty. \tag{2}$$
Consequently, every proper $B$-coloring with intercept $\beta(a) = c a^{-1} + c_1 a + c_0$ satisfies
$$m \le (1 + 5^{1/4}) p^{11/6} + \sqrt{2}\, p \sqrt{R}, \tag{3}$$
and $m \le (\delta^{-1} + 5^{1/4} \delta^{-1/2}) p^{7/4}$ when $R = 0$ and $|A| \ge \delta p$.

### Lemma 2 (Newton-polyhedron fourth-moment bound for monomial kernels, $D \ge 3$)
Let $D \ge 3$ be an integer, let $p$ be a prime with $p \nmid D(D - 1)$ (in particular $p \ge 3$, and $p \ge 5$ for $D = 3, 4$), and let $\alpha, \gamma \in \mathbb F_p^\times$. Define the $(p - 1) \times (p - 1)$ matrix
$$K(r, a) := e_p\bigl(\alpha r a^{D-1} + \gamma r^{-1} a^D\bigr) \qquad (r, a \in \mathbb F_p^\times). \tag{4}$$
Then:
1. For all $r_1, r_2 \in \mathbb F_p^\times$ with $(r_2 / r_1)^{D-1} \neq 1$,
   $$\bigl|((K K^*)^2)(r_1, r_2)\bigr| \le D(4 D - 1)\, p^{3/2}. \tag{5}$$
2. For all $r_1, r_2 \in \mathbb F_p^\times$,
   $$\bigl|((K K^*)^2)(r_1, r_2)\bigr| < (D^2 + 1)\, p^2. \tag{6}$$
3. Consequently, with $C_1(D) := (D - 1)(D^2 + 1)^2 + D^2(4 D - 1)^2$,
   $$\|K\|_{2\to 2}^2 = \|K K^*\|_{2\to 2} < C_1(D)^{1/4}\, p^{5/4}. \tag{7}$$

### Theorem 3 (Sub-$p^{7/8}$ weighted spectral bound for $D \ge 3$)
Let $\beta(a) = c a^d + c_1 a + c_0$ be as in (1) with $d \ge 3$ or $d \le -2$ (so $D \ge 3$), and let $p$ be any prime with $p \nmid D(D - 1)$. Put
$$\kappa_D := \bigl(C_1(D)^{1/4} + 1\bigr)^{1/4}.$$
Then for every complex weight $w : \mathbb F_p^\times \to \mathbb C$,
$$\left\|S_w - \Bigl(\sum_{a \in \mathbb F_p^\times} w(a)\Bigr) P\right\|_{2\to 2} \le \kappa_D\, p^{5/16}\, \|w\|_2 \le \kappa_D\, p^{5/16}\, d_w^{1/2}\, \|w\|_\infty \le \kappa_D\, p^{13/16}\, \|w\|_\infty. \tag{8}$$
Explicitly, $\kappa_D \le 2^{1/4} D^{5/16} < 1.19\, D^{5/16}$ for all $D \ge 3$; in the cubic case $D = 3$ ($\beta(a) = c_3 a^3 + c_1 a + c_0$ or $c a^{-2} + c_1 a + c_0$, valid for **every** prime $p \ge 5$), $C_1(3) = 1289$ and $\kappa_3 < 1.63$.

### Theorem 4 (Sharpened common and near-common support bound for $D \ge 3$)
Under the hypotheses of Theorem 3, for any simple, proper, $C_4$-rainbow affine graph with intercept $\beta(a) = c a^d + c_1 a + c_0$, palette $A \subseteq \mathbb F_p^\times$ of size $d_A > 0$, and $D_a \subseteq X$:
$$m \le \frac{p^2}{d_A} + \kappa_D\, p^{37/16} d_A^{-1/2} + \sqrt{2}\, p \sqrt{R}. \tag{9}$$
Optimizing over all $A \subseteq \mathbb F_p^\times$ yields
$$m \le (1 + \kappa_D)\, p^{15/8} + \sqrt{2}\, p \sqrt{R}. \tag{10}$$
In particular:
- Common support ($R = 0$) gives $m \le (1 + \kappa_D) p^{15/8}$ (for $D = 3$ and all $p \ge 5$: $m \le 2.63\, p^{15/8}$), improving `polynomial-affine-supports.md`'s $O_D(p^{19/10})$ by $p^{1/40}$.
- Common support with a dense palette $d_A \ge \delta p$ gives $m \le (\delta^{-1} + \kappa_D \delta^{-1/2}) p^{29/16} = O_{D, \delta}(p^{29/16})$, improving `polynomial-affine-supports.md`'s $O_{D,\delta}(p^{15/8})$ by $p^{1/16}$.

### Corollary 5 (Sharpened factorization, rank, trace, and Fourier-majorant thresholds for $D \ge 3$)
Under the hypotheses of Theorem 3, let $F \in \{0, 1\}^{A \times \mathbb F_p}$ be the support indicator matrix $F(a, x) = \mathbf 1_{D_a}(x)$ of a proper $B$-coloring with $m$ edges and palette size $d_A = |A|$. Substituting $\Lambda = \kappa_D p^{13/16}$ (and the $\ell^2$-weighted bound (8)) into `bruteforce/results/LINUX_20261108/analytic/factorization-and-defects.txt` and `research/local-progress/overnight-2026-10-15/pass5-fourier-majorant-support-theorem.txt` improves every growing-complexity threshold by 50% in the exponent:
1. **$N_3$ count:** Writing $C(F) = p^{-2} \sum_{a \in A}(\sum_{x \in \mathbb F_p} F(a, x)\rho_x)^2$ where $\rho_x = \sum_{a \in A} F(a, x)$, the number $N_3$ of unordered three-color $C_4$'s satisfies $N_3(E) = \frac{1}{2} C(F) + O_D\bigl(p^{45/16}\, \gamma_2(F)^2\bigr)$ (up from $O_D(p^{23/8} \gamma_2(F)^2)$).
2. **Factorization norm with degree-weighted defect:** For any matrix $B \in [0, 1]^{A \times \mathbb F_p}$ with degree-weighted defect $W_{\mathrm{deg}} := \sum_{x \in \mathbb F_p} \rho_x \sum_{a \in A} |F(a, x) - B(a, x)|$,
   $$m \ll_D p^{31/16} \max\{1, \gamma_2(B)\}^{2/3} + p^{5/4} W_{\mathrm{deg}}^{1/4}. \tag{11}$$
   In particular $m \ll_D p^{31/16} \gamma_2(F)^{2/3}$, so $m = o(p^2)$ whenever $\gamma_2(F) = o_D(p^{3/32})$ (up from $o_D(p^{1/16})$).
3. **Real rank:** $m \ll_D p^{31/16}\, \mathrm{rank}_{\mathbb R}(F)^{1/3}$, giving $m = o(p^2)$ for $\mathrm{rank}_{\mathbb R}(F) = o_D(p^{3/16})$ (up from $o_D(p^{1/8})$).
4. **Trace-norm complexity:** With $t := \|F\|_{\mathrm{tr}} / (d_A p)^{1/2}$ ($d_A \ge 1$), $m \ll_D p^{157/80}\, t^{2/5}$, giving $m = o(p^2)$ for $t = o_D(p^{3/32})$ (up from $o_D(p^{1/16})$).
5. **Hereditary discrepancy:** If $m \ge \delta p^2$, then $h(F) \gg_{D,\delta} p^{3/32}/\log(2p)$ (up from $p^{1/16}/\log(2p)$).
6. **$\ell^4$-averaged additive Fourier majorant:** With $\widehat D_a(k) = p^{-1}\sum_{x \in D_a} e_p(-kx)$, $W_4 := \sum_{k \in \mathbb F_p} (\sum_{a \in A} |\widehat D_a(k)|^4)^{1/4}$, and the joint Fourier majorant $W := \sum_{k \in \mathbb F_p} \sup_{a \in A} |\widehat D_a(k)|$ (so $W_4 \le d_A^{1/4} W$),
   $$m^3 \le d_A p^4 \bigl(1 + \kappa_D p^{5/16} W_4^2\bigr), \qquad m \ll_D p^{31/16} W^{2/3} \quad (m > 0), \tag{12}$$
   giving $m = o(p^2)$ for $W_4 = o_D(p^{11/32})$ or $W = o_D(p^{3/32})$ (up from $o_D(p^{1/16})$).

### Proposition 6 (Weil-free elementary $L^4$-restriction proof for arbitrary degree-$D$ polynomials)
Let $p \ge 3$ be an odd prime, let $\beta \in \mathbb F_p[T]$ be **any** polynomial of degree $2 \le D < p$ (not necessarily monomial), and let $w : \mathbb F_p^\times \to \mathbb C$ be any complex weight. Using **only** exact fourth-moment algebra on the hyperbola $\{(r, r^{-1}) : r \in \mathbb F_p^\times\} \subset \mathbb F_p^2$ and Parseval's identity (with **no** Weil bound, Kloosterman sums, or algebraic geometry):
$$\left\|S_w - \Bigl(\sum_{a \in \mathbb F_p^\times} w(a)\Bigr) P\right\|_{2\to 2} \le \bigl(1 + \sqrt{3 D}\bigr)^{1/4} p^{3/8} \|w\|_2 \le \bigl(1 + \sqrt{3 D}\bigr)^{1/4} p^{7/8} \|w\|_\infty, \tag{13}$$
and consequently $m \le \bigl(1 + (1 + \sqrt{3 D})^{1/4}\bigr) p^{23/12} + \sqrt{2}\, p \sqrt{R}$.

---

## 2. External mathematical inputs for Lemma 2

Lemma 2 uses two classical published theorems on exponential sums over finite fields:

1. **One-variable Weil bound for polynomials:** For any prime $p$ and any $h \in \mathbb F_p[T]$ of degree $D \ge 1$ with $p \nmid D$,
   $$\left|\sum_{a \in \mathbb F_p} e_p\bigl(h(a)\bigr)\right| \le (D - 1)\sqrt{p}.$$
   *Citation:* W. M. Schmidt, *Equations over Finite Fields: An Elementary Approach*, Lecture Notes in Math. 536, Springer, 1976, Chapter II, Theorem 2E (see also H. Iwaniec and E. Kowalski, *Analytic Number Theory*, AMS Colloq. Publ. 53, 2004, Theorem 11.23). Note that $p \nmid D$ ensures $h$ is not of the form $g^p - g + c$ for any $g \in \overline{\mathbb F}_p[T]$, so the bound holds without requiring $D < p$.

2. **Toric exponential sums and Newton polyhedra (Adolphson–Sperber / Denef–Loeser + Deligne Weil II):**
   Let $F \in \mathbb F_p[x_1^{\pm 1}, \dots, x_n^{\pm 1}]$ be a Laurent polynomial in $n$ variables, and let $\Delta_\infty(F) := \mathrm{conv}(\{0\} \cup \mathrm{supp}(F)) \subset \mathbb R^n$ be its Newton polyhedron at infinity. For each closed face $\tau \subseteq \Delta_\infty(F)$, let $F_\tau$ denote the sum of the terms of $F$ whose exponent vectors lie in $\tau$. Say that $F$ is **nondegenerate with respect to $\Delta_\infty(F)$** over $\overline{\mathbb F}_p$ if for every closed face $\tau \subseteq \Delta_\infty(F)$ **not containing the origin $0$**, the system
   $$x_1 \frac{\partial F_\tau}{\partial x_1} = \cdots = x_n \frac{\partial F_\tau}{\partial x_n} = 0$$
   has no solution in $(\overline{\mathbb F}_p^\times)^n$.

   **Theorem (Adolphson–Sperber 1989; Denef–Loeser 1991, Theorem 1.3; Deligne 1980, Theorem 3.3.1).** *Assume that $\dim \Delta_\infty(F) = n$ and that $F$ is nondegenerate with respect to $\Delta_\infty(F)$ over $\overline{\mathbb F}_p$. (It is **not** required that $0$ lie in the interior of $\Delta_\infty(F)$.) Then:*
   - *$H_c^i(\mathbb G_{m, \overline{\mathbb F}_p}^n, \mathcal L_{\psi(F)}) = 0$ for all $i \neq n$,*
   - *$\dim H_c^n(\mathbb G_{m, \overline{\mathbb F}_p}^n, \mathcal L_{\psi(F)}) = n!\,\mathrm{Vol}_n(\Delta_\infty(F))$,*
   - *every eigenvalue of geometric Frobenius $\mathrm{Frob}_p$ on $H_c^n(\mathbb G_{m, \overline{\mathbb F}_p}^n, \mathcal L_{\psi(F)})$ has complex absolute value at most $p^{n/2}$ (mixed of weights $\le n$ by Deligne's Weil II, Théorème 3.3.1).*

   *Hence, by the Grothendieck–Lefschetz trace formula,*
   $$\left|\sum_{x \in (\mathbb F_p^\times)^n} e_p\bigl(F(x)\bigr)\right| \le n!\,\mathrm{Vol}_n\bigl(\Delta_\infty(F)\bigr)\, p^{n/2}. \tag{14}$$
   *Citations:* A. Adolphson and S. Sperber, *Exponential sums and Newton polyhedra: cohomology and estimates*, Ann. of Math. (2) **130** (1989), 367–406; J. Denef and F. Loeser, *Weights of exponential sums, intersection cohomology, and Newton polyhedra*, Invent. Math. **106** (1991), 275–294, Theorem 1.3; P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS **52** (1980), 137–252, Théorème 3.3.1.

   *Remark on $0 \in \partial \Delta_\infty(F)$:* In our application $n = 3$, the origin $O = (0, 0, 0)$ lies on the boundary of $\Delta_\infty(F)$ ($e_1 \ge 0, e_2 \ge 0$). The hypothesis $0 \in \mathrm{int}(\Delta_\infty(F))$ is needed only for *purity* (all Frobenius eigenvalues having weight exactly $n$); Denef–Loeser (1991, Theorem 1.3) explicitly handles arbitrary $n$-dimensional $\Delta_\infty(F)$ with $0 \in \partial\Delta_\infty(F)$, establishing $H_c^i = 0$ for $i \neq n$ and $\dim H_c^n = n!\,\mathrm{Vol}_n(\Delta_\infty(F))$, while Deligne's Weil II gives weight $\le n$ on $H_c^n$ (indeed Denef–Loeser Theorem 1.3 computes the exact weight distribution $0 \le w \le n$). Thus (14) holds verbatim with no interior-origin requirement.

---

## 3. Proof of Lemma 2

Fix $D \ge 3$, a prime $p \nmid D(D - 1)$, and $\alpha, \gamma \in \mathbb F_p^\times$. For $r_1, r_2 \in \mathbb F_p^\times$, expand the entry $((K K^*)^2)(r_1, r_2)$:
$$((K K^*)^2)(r_1, r_2) = \sum_{r_3 \in \mathbb F_p^\times} (K K^*)(r_1, r_3)\, (K K^*)(r_3, r_2) = \sum_{r_3, a_1, a_2 \in \mathbb F_p^\times} e_p\bigl(F_{r_1, r_2}(r_3, a_1, a_2)\bigr), \tag{15}$$
where $F_{r_1, r_2} \in \mathbb F_p[r_3^{\pm 1}, a_1^{\pm 1}, a_2^{\pm 1}]$ is the 3-variable Laurent polynomial
$$F_{r_1, r_2}(r_3, a_1, a_2) = \alpha(r_1 - r_3) a_1^{D-1} + \gamma(r_1^{-1} - r_3^{-1}) a_1^D + \alpha(r_3 - r_2) a_2^{D-1} + \gamma(r_3^{-1} - r_2^{-1}) a_2^D. \tag{16}$$

### Step 3.1. Proof of (5): Exact Newton polyhedron, volume, and face-by-face nondegeneracy
Assume $(r_2 / r_1)^{D-1} \neq 1$; in particular $r_1 \neq r_2$. Because $\alpha, \gamma, r_1, r_2 \in \mathbb F_p^\times$, all eight monomials of $F_{r_1, r_2}$ have nonzero coefficients. Writing exponent vectors as $(e_3, e_1, e_2)$ corresponding to $r_3^{e_3} a_1^{e_1} a_2^{e_2}$, the support $\mathrm{supp}(F_{r_1, r_2})$ together with the origin $O = (0, 0, 0)$ consists of the nine lattice points:
$$\begin{aligned}
O &= (0, 0, 0), & P_1 &= (0, D-1, 0), & P_2 &= (0, 0, D-1), \\
A &= (1, D-1, 0), & B &= (1, 0, D-1), & C &= (0, D, 0), \\
E &= (0, 0, D), & F &= (-1, D, 0), & G &= (-1, 0, D).
\end{aligned}$$
Observe that $P_1 = \frac{D-1}{D} C + \frac{1}{D} O$ and $P_2 = \frac{D-1}{D} E + \frac{1}{D} O$ lie on the line segments $OC$ and $OE$, respectively. Hence $\Delta_\infty := \Delta_\infty(F_{r_1, r_2}) = \mathrm{conv}\{O, A, B, C, E, F, G\}$.

**Exact half-space description of $\Delta_\infty$.** Let $\mathcal P \subset \mathbb R^3$ be the convex polytope defined by the six linear inequalities
$$\begin{aligned}
\text{(H1)}\;& e_1 \ge 0, & \text{(H2)}\;& e_2 \ge 0, \\
\text{(H3)}\;& (D - 1) e_3 - e_1 - e_2 \le 0, & \text{(H4)}\;& -D e_3 - e_1 - e_2 \le 0, \\
\text{(H5)}\;& e_1 + e_2 \le D, & \text{(H6)}\;& e_3 + e_1 + e_2 \le D.
\end{aligned}$$
Direct substitution verifies that all seven vertices $O, A, B, C, E, F, G$ satisfy (H1)–(H6), so $\Delta_\infty \subseteq \mathcal P$:
- $O=(0,0,0)$: $(0, 0, 0, 0, 0, 0) \le (\cdot, \cdot, 0, 0, D, D)$ (equality in H1–H4, strict in H5–H6).
- $A=(1, D-1, 0)$: $e_1 = D-1 > 0$, $e_2 = 0$, H3 $= 0$, H4 $= -2D+1 < 0$, H5 $= D-1 < D$, H6 $= D$.
- $B=(1, 0, D-1)$: $e_1 = 0$, $e_2 = D-1 > 0$, H3 $= 0$, H4 $= -2D+1 < 0$, H5 $= D-1 < D$, H6 $= D$.
- $C=(0, D, 0)$: $e_1 = D > 0$, $e_2 = 0$, H3 $= -D < 0$, H4 $= -D < 0$, H5 $= D$, H6 $= D$.
- $E=(0, 0, D)$: $e_1 = 0$, $e_2 = D > 0$, H3 $= -D < 0$, H4 $= -D < 0$, H5 $= D$, H6 $= D$.
- $F=(-1, D, 0)$: $e_1 = D > 0$, $e_2 = 0$, H3 $= -2D+1 < 0$, H4 $= 0$, H5 $= D$, H6 $= D-1 < D$.
- $G=(-1, 0, D)$: $e_1 = 0$, $e_2 = D > 0$, H3 $= -2D+1 < 0$, H4 $= 0$, H5 $= D$, H6 $= D-1 < D$.

Conversely, we prove $\mathcal P \subseteq \mathrm{conv}(O, \tau_1) \cup \mathrm{conv}(O, \tau_2) \subseteq \Delta_\infty$, where $\tau_1 := \mathrm{conv}(C, E, F, G)$ (the rectangle on H5) and $\tau_2 := \mathrm{conv}(A, B, C, E)$ (the trapezoid on H6). Let $x = (e_3, e_1, e_2) \in \mathcal P$:
- If $e_3 \le 0$: set $t := (e_1 + e_2)/D \in [0, 1]$ (using H1, H2, H5). If $t = 0$, then $e_1 = e_2 = 0$, so H4 gives $-D e_3 \le 0$, hence $e_3 = 0$ and $x = O \in \Delta_\infty$. If $t > 0$, then $x/t = (e_3/t, e_1/t, e_2/t)$ satisfies $e_1/t \ge 0$, $e_2/t \ge 0$, $e_1/t + e_2/t = D$, and (by H4) $-1 \le e_3/t \le 0$. Putting $\lambda := -e_3/t \in [0, 1]$ and $\mu := e_1/(t D) \in [0, 1]$, we have
  $$\frac{x}{t} = (1 - \lambda)\mu\, C + (1 - \lambda)(1 - \mu)\, E + \lambda \mu\, F + \lambda(1 - \mu)\, G \in \tau_1,$$
  so $x = (1 - t) O + t(x/t) \in \mathrm{conv}(O, \tau_1) \subseteq \Delta_\infty$.
- If $e_3 \ge 0$: set $t := (e_3 + e_1 + e_2)/D \in [0, 1]$ (using H1, H2, H6). If $t = 0$, then $x = O \in \Delta_\infty$. If $t > 0$, then H3 gives $(D - 1)e_3 \le e_1 + e_2$, hence $D e_3 \le e_3 + e_1 + e_2 = D t$, so $\lambda := e_3/t \in [0, 1]$. Then $e_1/t + e_2/t = D - \lambda > 0$; setting $\mu := e_1 / (t(D - \lambda)) \in [0, 1]$ gives
  $$\frac{x}{t} = \lambda \mu\, A + \lambda(1 - \mu)\, B + (1 - \lambda)\mu\, C + (1 - \lambda)(1 - \mu)\, E \in \tau_2,$$
  since $\lambda(D - 1) + (1 - \lambda) D = D - \lambda$. Thus $x = (1 - t) O + t(x/t) \in \mathrm{conv}(O, \tau_2) \subseteq \Delta_\infty$.

Therefore $\Delta_\infty = \mathcal P$, and the two pyramids $\mathrm{conv}(O, \tau_1)$ (lying in $e_3 \le 0$) and $\mathrm{conv}(O, \tau_2)$ (lying in $e_3 \ge 0$) intersect only along the 2-dimensional triangle $\mathrm{conv}(O, C, E)$ in $e_3 = 0$.

**Dimension and exact volume.** Splitting the rectangle $\tau_1 = CEGF$ into triangles $CEF$ and $EGF$, and the trapezoid $\tau_2 = ABEC$ into triangles $EBA$ and $EAC$:
$$\begin{aligned}
3!\,\mathrm{Vol}_3\bigl(\mathrm{conv}(O, \tau_1)\bigr) &= |\det(C, E, F)| + |\det(E, G, F)| \\
&= \left|\det\!\begin{pmatrix} 0 & 0 & -1 \\ D & 0 & D \\ 0 & D & 0 \end{pmatrix}\right| + \left|\det\!\begin{pmatrix} 0 & -1 & -1 \\ 0 & 0 & D \\ D & D & 0 \end{pmatrix}\right| = D^2 + D^2 = 2 D^2, \\
3!\,\mathrm{Vol}_3\bigl(\mathrm{conv}(O, \tau_2)\bigr) &= |\det(E, B, A)| + |\det(E, A, C)| \\
&= \left|\det\!\begin{pmatrix} 0 & 1 & 1 \\ 0 & 0 & D-1 \\ D & D-1 & 0 \end{pmatrix}\right| + \left|\det\!\begin{pmatrix} 0 & 1 & 0 \\ 0 & D-1 & D \\ D & 0 & 0 \end{pmatrix}\right| = D(D - 1) + D^2 = 2 D^2 - D.
\end{aligned}$$
Hence $\dim \Delta_\infty = 3$ and
$$3!\,\mathrm{Vol}_3(\Delta_\infty) = 2 D^2 + (2 D^2 - D) = D(4 D - 1). \tag{17}$$

**Complete list of faces not containing $O$ and verification of nondegeneracy.** Since H1–H4 are tight at $O$ while H5–H6 are strict at $O$, every closed face $\tau \subseteq \Delta_\infty$ not containing $O$ is a face of $\tau_1$ (on H5) or $\tau_2$ (on H6). These consist of exactly 15 faces: 2 facets ($\tau_1, \tau_2$), 7 edges ($CE, FG, CF, EG, AB, AC, BE$), and 6 vertices ($A, B, C, E, F, G$). Write $\theta_{r_3} = r_3 \partial_{r_3}$, $\theta_{a_1} = a_1 \partial_{a_1}$, $\theta_{a_2} = a_2 \partial_{a_2}$, and recall $p \nmid D(D - 1)$, $\alpha, \gamma \in \mathbb F_p^\times$, and $(r_2 / r_1)^{D-1} \neq 1$ (so $r_1 \neq r_2$). We check every face on $(\overline{\mathbb F}_p^\times)^3$:

1. **Facet $\tau_1 = CEGF$ ($e_1 + e_2 = D$):**
   $$F_{\tau_1} = \gamma(r_1^{-1} - r_3^{-1}) a_1^D + \gamma(r_3^{-1} - r_2^{-1}) a_2^D.$$
   Setting $\theta_{a_1} F_{\tau_1} = D\gamma(r_1^{-1} - r_3^{-1}) a_1^D = 0$ and $\theta_{a_2} F_{\tau_1} = D\gamma(r_3^{-1} - r_2^{-1}) a_2^D = 0$ forces $r_3^{-1} = r_1^{-1}$ and $r_3^{-1} = r_2^{-1}$ (as $p \nmid D$, $\gamma \neq 0$, $a_1, a_2 \neq 0$), contradicting $r_1 \neq r_2$.

2. **Facet $\tau_2 = ABEC$ ($e_3 + e_1 + e_2 = D$):**
   $$F_{\tau_2} = -\alpha r_3 a_1^{D-1} + \alpha r_3 a_2^{D-1} + \gamma r_1^{-1} a_1^D - \gamma r_2^{-1} a_2^D.$$
   Suppose $\theta_{r_3} F_{\tau_2} = \theta_{a_1} F_{\tau_2} = \theta_{a_2} F_{\tau_2} = 0$ on $(\overline{\mathbb F}_p^\times)^3$:
   - $\theta_{r_3} F_{\tau_2} = \alpha r_3(a_2^{D-1} - a_1^{D-1}) = 0 \implies a_1^{D-1} = a_2^{D-1}$.
   - $\theta_{a_1} F_{\tau_2} = -(D-1)\alpha r_3 a_1^{D-1} + D\gamma r_1^{-1} a_1^D = 0 \implies D\gamma r_1^{-1} a_1 = (D-1)\alpha r_3$.
   - $\theta_{a_2} F_{\tau_2} = (D-1)\alpha r_3 a_2^{D-1} - D\gamma r_2^{-1} a_2^D = 0 \implies D\gamma r_2^{-1} a_2 = (D-1)\alpha r_3$.
   Since $p \nmid D(D-1)$ and $\gamma \neq 0$, the last two equations give $r_1^{-1} a_1 = r_2^{-1} a_2$, i.e. $a_2 / a_1 = r_2 / r_1$. Raising to the $(D-1)$-th power and using $a_1^{D-1} = a_2^{D-1}$ yields $(r_2 / r_1)^{D-1} = 1$, a contradiction.

3. **All seven edges:**
   - $CE$: $F_{CE} = \gamma r_1^{-1} a_1^D - \gamma r_2^{-1} a_2^D \implies \theta_{a_1} F_{CE} = D\gamma r_1^{-1} a_1^D \neq 0$.
   - $FG$: $F_{FG} = -\gamma r_3^{-1} a_1^D + \gamma r_3^{-1} a_2^D \implies \theta_{a_1} F_{FG} = -D\gamma r_3^{-1} a_1^D \neq 0$.
   - $CF$: $F_{CF} = \gamma(r_1^{-1} - r_3^{-1}) a_1^D \implies \theta_{r_3} F_{CF} = \gamma r_3^{-1} a_1^D \neq 0$.
   - $EG$: $F_{EG} = \gamma(r_3^{-1} - r_2^{-1}) a_2^D \implies \theta_{r_3} F_{EG} = -\gamma r_3^{-1} a_2^D \neq 0$.
   - $AB$: $F_{AB} = -\alpha r_3 a_1^{D-1} + \alpha r_3 a_2^{D-1} \implies \theta_{a_1} F_{AB} = -(D-1)\alpha r_3 a_1^{D-1} \neq 0$.
   - $AC$: $F_{AC} = -\alpha r_3 a_1^{D-1} + \gamma r_1^{-1} a_1^D \implies \theta_{r_3} F_{AC} = -\alpha r_3 a_1^{D-1} \neq 0$.
   - $BE$: $F_{BE} = \alpha r_3 a_2^{D-1} - \gamma r_2^{-1} a_2^D \implies \theta_{r_3} F_{BE} = \alpha r_3 a_2^{D-1} \neq 0$.

4. **All six vertices ($A, B, C, E, F, G$):**
   Each vertex face $F_v$ is a single nonzero monomial $c_v r_3^{e_3} a_1^{e_1} a_2^{e_2}$ with at least one exponent in $\{\pm 1, D-1, D\}$; since $p \nmid D(D-1)$, the corresponding $\theta$-derivative is nowhere zero on $(\overline{\mathbb F}_p^\times)^3$.

Thus $F_{r_1, r_2}$ is nondegenerate with respect to $\Delta_\infty(F_{r_1, r_2})$ over $\overline{\mathbb F}_p$. Applying (14) with $n = 3$ and (17) gives
$$\bigl|((K K^*)^2)(r_1, r_2)\bigr| \le D(4 D - 1)\, p^{3/2},$$
proving (5).

### Step 3.2. Proof of (6) and (7)
For any $r_1, r_3 \in \mathbb F_p^\times$ with $r_1 \neq r_3$,
$$(K K^*)(r_1, r_3) = \sum_{a \in \mathbb F_p^\times} e_p\bigl(\alpha(r_1 - r_3) a^{D-1} + \gamma(r_1^{-1} - r_3^{-1}) a^D\bigr) = -1 + \sum_{a \in \mathbb F_p} e_p\bigl(h_{r_1, r_3}(a)\bigr),$$
where $h_{r_1, r_3}(T) = \gamma(r_1^{-1} - r_3^{-1}) T^D + \alpha(r_1 - r_3) T^{D-1}$ has degree $D$ and $p \nmid D$. By Weil's 1-variable polynomial bound (Section 2, item 1),
$$\bigl|(K K^*)(r_1, r_3)\bigr| \le (D - 1)\sqrt{p} + 1 \le D\sqrt{p} \qquad (r_1 \neq r_3).$$
On the diagonal, $(K K^*)(r_1, r_1) = p - 1$, so for every $r_1 \in \mathbb F_p^\times$,
$$((K K^*)^2)(r_1, r_1) = (p - 1)^2 + \sum_{r_3 \in \mathbb F_p^\times \setminus \{r_1\}} |(K K^*)(r_1, r_3)|^2 \le (p - 1)^2 + (p - 2) D^2 p < (D^2 + 1) p^2.$$
Because $K K^*$ is Hermitian, $((K K^*)^2)(r_1, r_2) = \langle (K K^*) e_{r_2}, (K K^*) e_{r_1} \rangle$, so Cauchy–Schwarz gives for **all** $r_1, r_2 \in \mathbb F_p^\times$:
$$\bigl|((K K^*)^2)(r_1, r_2)\bigr| \le \sqrt{((K K^*)^2)(r_1, r_1)\, ((K K^*)^2)(r_2, r_2)} < (D^2 + 1) p^2,$$
proving (6).

Finally, there are $(p - 1)\gcd(D - 1, p - 1) \le (D - 1)(p - 1) < (D - 1) p$ pairs $(r_1, r_2) \in (\mathbb F_p^\times)^2$ with $(r_2 / r_1)^{D-1} = 1$, and at most $(p - 1)^2 < p^2$ remaining pairs. Summing the squared moduli using (5) and (6) yields
$$\begin{aligned}
\|K\|_{2\to 2}^8 = \|K K^*\|_{2\to 2}^4 \le \mathrm{tr}\bigl((K K^*)^4\bigr) &= \sum_{r_1, r_2 \in \mathbb F_p^\times} \bigl|((K K^*)^2)(r_1, r_2)\bigr|^2 \\
&< (D - 1) p \cdot (D^2 + 1)^2 p^4 + p^2 \cdot D^2(4 D - 1)^2 p^3 = C_1(D)\, p^5.
\end{aligned}$$
Taking fourth roots gives $\|K\|_{2\to 2}^2 = \|K K^*\|_{2\to 2} < C_1(D)^{1/4} p^{5/4}$, proving (7). $\square$

---

## 4. Proofs of Theorems 1, 3, 4 and Corollary 5

### Fourier block decomposition of $S_w$
For any intercept $\beta : \mathbb F_p^\times \to \mathbb F_p$ and weight $w : \mathbb F_p^\times \to \mathbb C$, the Fourier action of $P_{\tau_a} f = f \circ \tau_a$ on $\chi_{\xi, \eta}(x, y) = e_p(\xi x + \eta y)$ is
$$P_{\tau_a} \chi_{\xi, \eta} = e_p\!\left(\beta(a)\left(\eta - \frac{\xi}{a}\right)\right) \chi_{a\eta, \xi/a}. \tag{18}$$
Thus $S_w - (\sum_{a \neq 0} w(a)) P$ decomposes orthogonally into:
1. The **coordinate-axis block** $V_X \oplus V_Y$ ($\xi \eta = 0, (\xi, \eta) \neq (0, 0)$), where $S_w$ swaps $V_X$ and $V_Y$ via matrices $N_1(s, r) = w(r/s) e_p(-s \beta(r/s))$ and $N_2(r, s) = w(r/s) e_p(s \beta(r/s))$ ($r, s \in \mathbb F_p^\times$). Taking adjoint/transpose, $\|S_w|_{V_X \oplus V_Y}\|_{2\to 2} = \max\{\|N_1\|_{2\to 2}, \|N_2\|_{2\to 2}\}$, where $N_1^T$ and $N_2$ both have the form $N_\pm(r, s) = w(r/s) e_p(\pm s \beta(r/s))$.
2. The **nonzero product blocks** $V_t = \mathrm{span}\{\chi_{r, t/r} : r \in \mathbb F_p^\times\}$ ($t \in \mathbb F_p^\times$), on which $S_w$ acts by the $(p - 1) \times (p - 1)$ matrix
   $$M_{w, t}(r, s) = w\!\left(\frac{rs}{t}\right) e_p\!\left((r - s)\,\frac{\beta(rs/t)}{rs/t}\right) \qquad (r, s \in \mathbb F_p^\times). \tag{19}$$

For any $r, q \in \mathbb F_p^\times$, put $v_q(a) := w(a)\overline{w(qa)}$, noting that $\sum_{q \in \mathbb F_p^\times} \|v_q\|_2^2 = \|w\|_2^4$.
- In the **axis block**, substituting $a = r/s \in \mathbb F_p^\times$ gives
  $$(N_\pm N_\pm^*)(r, qr) = \sum_{a \in \mathbb F_p^\times} v_q(a)\, e_p\!\left(\pm r\, \frac{\beta(a) - \beta(qa)}{a}\right). \tag{20}$$
- In a **nonzero product block** $V_t$, substituting $a = rs/t \in \mathbb F_p^\times$ (so $s = t a r^{-1}$ and $qrs/t = qa$) gives
  $$(M_{w, t} M_{w, t}^*)(r, qr) = \sum_{a \in \mathbb F_p^\times} v_q(a)\, e_p\!\left(r\, \frac{\beta(a) - \beta(qa)}{a} + t r^{-1}\left(\frac{\beta(qa)}{q} - \beta(a)\right)\right). \tag{21}$$

### Proof of Theorem 3
Let $\beta(a) = c a^d + c_1 a + c_0$ with $c \in \mathbb F_p^\times$, $d \ge 3$ or $d \le -2$, effective degree $D \ge 3$, and $p \nmid D(D - 1)$.

**Case A: $d = D \ge 3$.** Then
$$\frac{\beta(a) - \beta(qa)}{a} = c(1 - q^D) a^{D-1} + c_1(1 - q), \qquad \frac{\beta(qa)}{q} - \beta(a) = c(q^{D-1} - 1) a^D + c_0(q^{-1} - 1).$$
The $a$-independent terms $c_1(1 - q)r$ and $c_0 t(q^{-1} - 1) r^{-1}$ pull out with modulus $1$.

- *Axis block (20):* For $q^D = 1$ (at most $D$ values of $q \in \mathbb F_p^\times$), $|(N_\pm N_\pm^*)(r, qr)| \le \sum_{a \neq 0} |w(a)||w(qa)| \le \|w\|_2^2$, contributing at most $D(p - 1)\|w\|_2^4$. For $q^D \neq 1$, $c(1 - q^D) \neq 0$, and $a \mapsto a^{D-1}$ is at most $(D - 1)$-to-1 on $\mathbb F_p^\times$. Adding the nonnegative $r = 0$ term and applying Parseval on $\mathbb F_p$ gives
  $$\sum_{r \in \mathbb F_p^\times} \bigl|(N_\pm N_\pm^*)(r, qr)\bigr|^2 \le p \sum_{y \in \mathbb F_p} \left|\sum_{\substack{a \in \mathbb F_p^\times \\ a^{D-1} = y}} v_q(a)\right|^2 \le (D - 1) p \|v_q\|_2^2.$$
  Summing over $q \in \mathbb F_p^\times$ yields $\mathrm{tr}((N_\pm N_\pm^*)^2) \le D(p - 1)\|w\|_2^4 + (D - 1) p \|w\|_2^4 < (2 D - 1) p \|w\|_2^4$.

- *Product block $M_{w, t}$ (21):* Set $\alpha_q := c(1 - q^D)$ and $\gamma_q := c t(q^{D-1} - 1)$. Then
  $$\bigl|(M_{w, t} M_{w, t}^*)(r, qr)\bigr| = \left|\sum_{a \in \mathbb F_p^\times} v_q(a)\, e_p\bigl(\alpha_q r a^{D-1} + \gamma_q r^{-1} a^D\bigr)\right|.$$
  We split $q \in \mathbb F_p^\times$ into four disjoint cases:
  1. $q = 1$: each diagonal entry is $\|w\|_2^2$, contributing $(p - 1)\|w\|_2^4$.
  2. $q \neq 1$ and $q^D = 1$: then $\alpha_q = 0$ while $q^{D-1} = q^{-1} \neq 1$, so $\gamma_q \neq 0$. Since $a \mapsto a^D$ is at most $D$-to-1 on $\mathbb F_p^\times$, Parseval in $r^{-1} \in \mathbb F_p$ gives $\sum_{r \neq 0} |(M_{w, t} M_{w, t}^*)(r, qr)|^2 \le D p \|v_q\|_2^2$.
  3. $q \neq 1$ and $q^{D-1} = 1$: then $\gamma_q = 0$ while $q^D = q \neq 1$, so $\alpha_q \neq 0$. Since $a \mapsto a^{D-1}$ is at most $(D - 1)$-to-1, Parseval in $r \in \mathbb F_p$ gives $\le (D - 1) p \|v_q\|_2^2$.
  4. $q^D \neq 1$ and $q^{D-1} \neq 1$: both $\alpha_q, \gamma_q \in \mathbb F_p^\times$, so Lemma 2 (eq. (7)) gives $\sum_{r \neq 0} |(M_{w, t} M_{w, t}^*)(r, qr)|^2 = \|K_q v_q\|_2^2 \le C_1(D)^{1/4} p^{5/4} \|v_q\|_2^2$.

  Since $C_1(D) > D^2(4 D - 1)^2 \ge (11 D^2 / 3)^2 > 13 D^4$ for all $D \ge 3$, we have $C_1(D)^{1/4} > 1.89 D > D$, so $D p < C_1(D)^{1/4} p^{5/4}$ and $(2 D - 1) p < 2 D p < C_1(D)^{1/4} p^{5/4}$ for all $p \ge 3$ (as $1.89 \cdot 3^{1/4} > 2.48 > 2$). Summing over $q \in \mathbb F_p^\times$ therefore gives
  $$\mathrm{tr}\bigl((M_{w, t} M_{w, t}^*)^2\bigr) \le (p - 1)\|w\|_2^4 + C_1(D)^{1/4} p^{5/4} \sum_{q \neq 1} \|v_q\|_2^2 < \bigl(C_1(D)^{1/4} + 1\bigr) p^{5/4} \|w\|_2^4.$$

**Case B: $d = -(D - 1) \le -2$ ($D \ge 3$).** Then
$$\frac{\beta(a) - \beta(qa)}{a} = c(1 - q^{-(D-1)}) a^{-D} + c_1(1 - q), \qquad \frac{\beta(qa)}{q} - \beta(a) = c(q^{-D} - 1) a^{-(D-1)} + c_0(q^{-1} - 1).$$
- *Axis block:* For $q^{D-1} = 1$ (at most $D - 1$ values), each contributes $\le (p - 1)\|w\|_2^4$; for $q^{D-1} \neq 1$, $a \mapsto a^{-D}$ is at most $D$-to-1, so Parseval gives $\le D p \|v_q\|_2^2$. Total: $\mathrm{tr}((N_\pm N_\pm^*)^2) < (2 D - 1) p \|w\|_2^4 < (C_1(D)^{1/4} + 1) p^{5/4} \|w\|_2^4$.
- *Product block $M_{w, t}$:* Set $\tilde\alpha_q := c t(q^{-D} - 1)$ and $\tilde\gamma_q := c(1 - q^{-(D-1)})$. For $q = 1$, contribution is $(p - 1)\|w\|_2^4$; for $q \neq 1$ with $q^{D-1} = 1$, $\tilde\gamma_q = 0, \tilde\alpha_q \neq 0$, Parseval gives $\le (D - 1) p \|v_q\|_2^2$; for $q \neq 1$ with $q^D = 1$, $\tilde\alpha_q = 0, \tilde\gamma_q \neq 0$, Parseval gives $\le D p \|v_q\|_2^2$. For $q^D \neq 1$ and $q^{D-1} \neq 1$, both $\tilde\alpha_q, \tilde\gamma_q \in \mathbb F_p^\times$, and the row/column permutation $(r, a) \mapsto (r^{-1}, a^{-1})$ is unitary and transforms the kernel $e_p(\tilde\gamma_q r a^{-D} + \tilde\alpha_q r^{-1} a^{-(D-1)})$ into $K(s, b) = e_p(\tilde\alpha_q s b^{D-1} + \tilde\gamma_q s^{-1} b^D)$, which has $\|K\|_{2\to 2}^2 < C_1(D)^{1/4} p^{5/4}$ by Lemma 2. Summing over $q$ yields the identical trace bound $\mathrm{tr}((M_{w, t} M_{w, t}^*)^2) < (C_1(D)^{1/4} + 1) p^{5/4} \|w\|_2^4$.

In both cases, taking fourth roots over every orthogonal block proves (8). To verify the explicit upper bound on $\kappa_D$: for all $D \ge 3$,
$$C_1(D) = D^5 + 15 D^4 - 6 D^3 - D^2 + D - 1 \le D^5 + 5 D^5 = 6 D^5,$$
so $C_1(D)^{1/4} + 1 \le 6^{1/4} D^{5/4} + 1 < 2 D^{5/4}$ (since $6^{1/4} < 1.566$ and $1/3^{5/4} < 0.254$, $1.566 + 0.254 = 1.82 < 2$), hence $\kappa_D < 2^{1/4} D^{5/16} < 1.19\, D^{5/16}$. At $D = 3$, $C_1(3) = 2 \cdot 10^2 + 9 \cdot 11^2 = 1289$ and $\kappa_3 = (1289^{1/4} + 1)^{1/4} \approx 1.626 < 1.63$. $\square$

### Proof of Theorem 1
Apply Case B above at $D = 2$ ($d = -1$, $\beta(a) = c a^{-1} + c_1 a + c_0$, odd prime $p \ge 3$):
- *Axis block:* $q = 1$ gives $(p - 1)\|w\|_2^4$; for $q \neq 1$, $a \mapsto a^{-2}$ is 2-to-1, so Parseval gives $\le 2 p \|v_q\|_2^2$; total $\mathrm{tr}((N_\pm N_\pm^*)^2) < 3 p \|w\|_2^4 < 5 p \|w\|_2^4$.
- *Product block $M_{w, t}$:* $q = 1$ gives $(p - 1)\|w\|_2^4$; $q = -1$ has $q^{-2} = 1$, $\tilde\alpha_{-1} = 0$, $\tilde\gamma_{-1} = 2 c \neq 0$, and 2-to-1 Parseval gives $\le 2 p \|v_{-1}\|_2^2$; for $q \in \mathbb F_p^\times \setminus \{1, -1\}$, the unitary permutation $(r, a) \mapsto (r^{-1}, a^{-1})$ transforms the kernel into $e_p(\tilde\alpha_q s b + \tilde\gamma_q s^{-1} b^2)$ with $\tilde\alpha_q, \tilde\gamma_q \neq 0$, which has operator norm $\le 2\sqrt{p}$ by Lemma 1 of `quadratic-affine-operator-sharpening.md`. Summing over $q$ yields $\mathrm{tr}((M_{w, t} M_{w, t}^*)^2) \le (p - 1)\|w\|_2^4 + 4 p \sum_{q \neq 1} \|v_q\|_2^2 < 5 p \|w\|_2^4$, proving (2). Equation (3) follows identically to Theorem 3 of `quadratic-affine-operator-sharpening.md`. $\square$

### Proof of Theorem 4 and Corollary 5
For Theorem 4, set $w = \mathbf 1_A$ in (8), so $\lambda := \|S_A - d_A P\|_{2\to 2} \le \kappa_D p^{5/16} d_A^{1/2}$. By the exact centering inequality in `polynomial-affine-supports.md` Section 2 (eq. (2)) and Section 6 (eqs. (11)–(12)), for $d_A > 0$,
$$m \le \frac{p^2(1 + \lambda)}{d_A} + \sqrt{2}\, p \sqrt{R} \le \frac{p^2}{d_A} + \kappa_D\, p^{37/16} d_A^{-1/2} + \sqrt{2}\, p \sqrt{R},$$
giving (9). If $d_A \le p^{7/8}$, then trivially $m \le d_A p \le p^{15/8}$; if $d_A > p^{7/8}$, then $p^2/d_A < p^{9/8} < p^{15/8}$ and $\kappa_D p^{37/16} d_A^{-1/2} < \kappa_D p^{15/8}$, giving (10). When $R = 0$ and $d_A \ge \delta p$, (9) yields $m \le \delta^{-1} p + \kappa_D \delta^{-1/2} p^{29/16} \le (\delta^{-1} + \kappa_D \delta^{-1/2}) p^{29/16}$.

For Corollary 5, substitute $\Lambda = \kappa_D p^{13/16}$ from (8) into `factorization-and-defects.txt` (identical steps to Corollary 4 of `quadratic-affine-operator-sharpening.md`):
- Item 1: $p^2 \Lambda \gamma_2(F)^2 = O_D(p^{45/16} \gamma_2(F)^2)$.
- Item 2: In `factorization-and-defects.txt` eq. (12), $H = 1 + K^2 \Lambda \gamma_2(B)^2 \ll_D p^{13/16} \max\{1, \gamma_2(B)\}^2$, so $p^{5/3} H^{1/3} + p^{5/4} W_{\mathrm{deg}}^{1/4} \ll_D p^{31/16} \max\{1, \gamma_2(B)\}^{2/3} + p^{5/4} W_{\mathrm{deg}}^{1/4}$.
- Item 3: apply $\gamma_2(F) \le \sqrt{\mathrm{rank}_{\mathbb R}(F)}$ to (11) with $B = F$.
- Item 4: SVD trimming (`factorization-and-defects.txt` Section 5(b)) gives $m/2 \ll_D p^{31/16}(4 t d_A p / m)^{2/3} \implies m^5 \ll_D p^{125/16} d_A^2 t^2 \le p^{157/16} t^2 \implies m \ll_D p^{157/80} t^{2/5}$.
- Item 5: Matoušek–Nikolov–Talwar $\gamma_2(F) \ll \log(2p)\, h(F)$ in (11) with $m \ge \delta p^2$ yields $h(F) \gg_{D,\delta} p^{3/32}/\log(2p)$.
- Item 6: In `pass5-fourier-majorant-support-theorem.txt`, $T_D - T_0 = \sum_{k, l \in \mathbb F_p} M_k (S_{w_{kl}} - (\sum_a w_{kl}(a)) P) M_l$ with $w_{kl}(a) = \widehat D_a(k) \widehat D_a(l)$. Applying (8) and Cauchy–Schwarz over $a \in A$ gives $\|T_D - T_0\|_{2\to 2} \le \kappa_D p^{5/16} W_4^2$, whence $m^4/(d_A p^4) \le m + \kappa_D p^{5/16} W_4^2 m$, i.e. $m^3 \le d_A p^4(1 + \kappa_D p^{5/16} W_4^2)$. Using $W_4 \le d_A^{1/4} W$, $d_A \le p$, and $W \ge 1$ ($m > 0$) gives $m^3 \ll_D p^{93/16} W^2$, i.e. $m \ll_D p^{31/16} W^{2/3}$. $\square$

---

## 5. Proof of Proposition 6 (Weil-free elementary $L^4$-restriction bound)

Let $p \ge 3$ be odd and let $\beta \in \mathbb F_p[T]$ be **any** polynomial of degree $2 \le D < p$.

### Step 5.1. Exact $L^4$-restriction identity on the hyperbola
For any vector $u \in \mathbb C^{\mathbb F_p^\times}$, define its hyperbola Fourier extension
$$\widehat{\mu_u}(x, y) := \sum_{r \in \mathbb F_p^\times} u(r)\, e_p(-r x - r^{-1} y) \qquad (x, y \in \mathbb F_p).$$
By orthogonality on $\mathbb F_p^2$,
$$\sum_{x, y \in \mathbb F_p} |\widehat{\mu_u}(x, y)|^4 = p^2 \sum_{\substack{r_1, r_2, r_3, r_4 \in \mathbb F_p^\times \\ r_1 + r_2 = r_3 + r_4 \\ r_1^{-1} + r_2^{-1} = r_3^{-1} + r_4^{-1}}} u(r_1) u(r_2) \overline{u(r_3) u(r_4)}.$$
Classify all solutions in $(\mathbb F_p^\times)^4$:
- If $r_1 + r_2 \neq 0$, then $(r_1 + r_2)/(r_1 r_2) = r_1^{-1} + r_2^{-1} = r_3^{-1} + r_4^{-1} = (r_3 + r_4)/(r_3 r_4)$ forces $r_1 r_2 = r_3 r_4$, hence $\{r_1, r_2\} = \{r_3, r_4\}$, i.e. $(r_1, r_2) = (r_3, r_4)$ or $(r_1, r_2) = (r_4, r_3)$.
- If $r_1 + r_2 = 0$, then $r_2 = -r_1$ and $r_4 = -r_3$, and the inverse equation $0 = 0$ holds automatically.

Since $p$ is odd and $r_1 \neq 0$, $r_1 = -r_1$ is impossible, so the triple overlap is empty. Inclusion–exclusion over the three solution families $(r_1=r_3, r_2=r_4)$, $(r_1=r_4, r_2=r_3)$, and $(r_2=-r_1, r_4=-r_3)$ gives the **exact identity**
$$\sum_{x, y \in \mathbb F_p} |\widehat{\mu_u}(x, y)|^4 = p^2 \left(2\|u\|_2^4 - \|u\|_4^4 + \left|\sum_{r \in \mathbb F_p^\times} u(r) u(-r)\right|^2 - 2\sum_{r \in \mathbb F_p^\times} |u(r)|^2 |u(-r)|^2\right) \le 3 p^2 \|u\|_2^4, \tag{22}$$
where the inequality uses Cauchy–Schwarz $|\sum_r u(r) u(-r)| \le \|u\|_2^2$ and drops the nonpositive terms.

### Step 5.2. Application to $M_{w, t}$ and $N_\pm$
In (21), write $P_q(a) := (\beta(a) - \beta(qa))/a$ and $Q_q(a) := \beta(qa)/q - \beta(a)$, and define the $(p-1)\times(p-1)$ kernel $K_{q, t}(r, a) := e_p(r P_q(a) + t r^{-1} Q_q(a))$. For any $q \in \mathbb F_p^\times \setminus \{1\}$, the pair $(P_q(a), Q_q(a))$ uniquely determines the secant line through $(a, \beta(a))$ and $(qa, \beta(qa))$: its slope is $-P_q(a)/(q - 1)$ and its $y$-intercept is $-q Q_q(a)/(q - 1)$. Because $\beta$ has degree $2 \le D < p$, every affine line intersects the graph $\{(a, \beta(a)) : a \in \mathbb F_p^\times\}$ in at most $D$ points; hence the multiplicity $m_q(x, y) := \#\{a \in \mathbb F_p^\times : (P_q(a), Q_q(a)) = (x, y)\}$ satisfies $m_q(x, y) \le D$ for all $(x, y)$, and therefore
$$C_q(\beta) := \sum_{x, y \in \mathbb F_p} m_q(x, y)^2 \le D \sum_{x, y \in \mathbb F_p} m_q(x, y) = D(p - 1) < D p.$$
For any $u \in \mathbb C^{\mathbb F_p^\times}$, $(K_{q, t}^* u)(a) = \widehat{\mu_u}(P_q(a), t Q_q(a))$. Since $(x, y) \mapsto (x, t y)$ is a bijection on $\mathbb F_p^2$, Cauchy–Schwarz and (22) give
$$\|K_{q, t}^* u\|_2^2 = \sum_{x, y \in \mathbb F_p} m_q(x, y)\, |\widehat{\mu_u}(x, t y)|^2 \le C_q(\beta)^{1/2} \left(\sum_{x, y \in \mathbb F_p} |\widehat{\mu_u}(x, y)|^4\right)^{1/2} < \sqrt{3 D}\, p^{3/2} \|u\|_2^2.$$
Thus $\|K_{q, t}\|_{2\to 2}^2 < \sqrt{3 D}\, p^{3/2}$ for every $q \neq 1$. Summing (21) over all $q \in \mathbb F_p^\times$ gives
$$\mathrm{tr}\bigl((M_{w, t} M_{w, t}^*)^2\bigr) = (p - 1)\|w\|_2^4 + \sum_{q \neq 1} \|K_{q, t} v_q\|_2^2 < \bigl(1 + \sqrt{3 D}\bigr) p^{3/2} \|w\|_2^4.$$
For the axis block (20), $\Phi_q(a) = (\beta(a) - \beta(qa))/a$ is a polynomial of degree $D - 1$ whenever $q^D \neq 1$, so the exact same Parseval argument as in Section 4 gives $\mathrm{tr}((N_\pm N_\pm^*)^2) < (2 D - 1) p \|w\|_2^4$. We distinguish two ranges for $D \in [2, p - 1]$:
- If $D \le \frac{3}{4} p$, then $2 D - 1 < 2 D \le \sqrt{3 D p} < (1 + \sqrt{3 D})\sqrt{p}$, hence $(2 D - 1) p < (1 + \sqrt{3 D}) p^{3/2}$, so both the axis block and every nonzero product block have fourth-power Schatten norm strictly below $(1 + \sqrt{3 D}) p^{3/2} \|w\|_2^4$, proving (13).
- If $D > \frac{3}{4} p$, then $(1 + \sqrt{3 D})^{1/4} p^{3/8} > (3 D)^{1/8} p^{3/8} > (9/4)^{1/8} p^{1/2} > \sqrt{p - 1}$, so (13) holds automatically from the trivial bound (using that $S_w$ commutes with the orthogonal projection $P$, hence $S_w - (\sum w) P = S_w(I - P)$) $\|S_w - (\sum w) P\|_{2\to 2} \le \|S_w\|_{2\to 2} \le \sum_{a \neq 0} |w(a)| \le \sqrt{p - 1}\, \|w\|_2$.

Thus (13) holds for **every** odd prime $p$ and **every** $2 \le D < p$. Optimizing $m \le d_A p$ against $m \le p^2/d_A + (1 + \sqrt{3 D})^{1/4} p^{19/8} d_A^{-1/2} + \sqrt{2} p \sqrt{R}$ at $d_A = p^{11/12}$ yields $m \le (1 + (1 + \sqrt{3 D})^{1/4}) p^{23/12} + \sqrt{2}\, p \sqrt{R}$. $\square$

---

## 6. Exact scope, limitations, and documented obstructions

1. **Why toric Newton nondegeneracy stops at monomials $\beta(a) = c a^d + c_1 a + c_0$:**
   Suppose $\beta$ contains two nonlinear terms, e.g. $\beta(a) = c_3 a^3 + c_2 a^2$ ($c_3 c_2 \neq 0$). Then $P_q(a) = \alpha_2 a^2 + \alpha_1 a$ and $Q_q(a) = \gamma_3 a^3 + \gamma_2 a^2$ generically have nonzero lower terms $\alpha_1, \gamma_2$. In $\Delta_\infty(F_{r_1, r_2}) \subset \mathbb R^3$, this creates two additional outer facets $e_3 = 1$ and $e_3 = -1$ with face polynomials
   $$F_{e_3 = 1} = r_3\bigl(P_q(a_2) - P_q(a_1)\bigr), \qquad F_{e_3 = -1} = r_3^{-1}\bigl(Q_q(a_2) - Q_q(a_1)\bigr).$$
   On $e_3 = 1$, the partial derivatives vanish along the 1-dimensional curve $a_1 = a_2 = a_0 \in \overline{\mathbb F}_p^\times$ where $P_q'(a_0) = 2\alpha_2 a_0 + \alpha_1 = 0$ (and similarly at $Q_q'(a_0') = 0$ on $e_3 = -1$). Thus $F_{r_1, r_2}$ is **not** Newton-nondegenerate. Nevertheless, direct finite-prime computation for $\beta(a) = a^3 + a^2$ and $\beta(a) = a^4 + a^2$ ($p \le 173$) still shows $\|K_{q,t}\|_{2\to 2} / \sqrt{p} \le 2.00$ and $\max_{r_1 \neq r_2} |((K K^*)^2)(r_1, r_2)| / p^{3/2} \le 8.0$, suggesting that a sub-$p^{7/8}$ (or even $O_D(p^{3/4})$) bound remains true for general degree-$D$ polynomials, but requires a method beyond toric Newton nondegeneracy (such as sheaf-theoretic stratification / Fouvry–Katz).

2. **Why toric Newton nondegeneracy stops at the fourth moment $m = 2$ (yielding $p^{13/16}$ rather than $p^{3/4+\varepsilon}$):**
   For any integer $m \ge 3$, expanding $((K K^*)^m)(r_0, r_m)$ yields a $(2m - 1)$-variable Laurent polynomial $F^{(m)}_{r_0, r_m}(r_1, \dots, r_{m-1}, a_1, \dots, a_m)$ with interior block terms $\alpha(r_{j-1} - r_j) a_j^{D-1} + \gamma(r_{j-1}^{-1} - r_j^{-1}) a_j^D$ ($2 \le j \le m - 1$). For $m = 3$, $\Delta_\infty(F^{(3)})$ has an outer 2-face $\sigma$ spanned by the four exponents of the middle block $j = 2$, namely
   $$F_\sigma = \alpha(r_1 - r_2) a_2^{D-1} + \gamma(r_1^{-1} - r_2^{-1}) a_2^D,$$
   which is cut out by intersecting the outer facet $D(e_{r_1} + e_{r_2}) + (2D - 1)(e_{a_1} + e_{a_3}) + 2D e_{a_2} = D(2D - 1)$ (valid for all $D \ge 3$, e.g. $3(e_{r_1} + e_{r_2}) + 5 e_{a_1} + 6 e_{a_2} + 5 e_{a_3} = 15$ at $D = 3$) with the boundary faces $e_{a_1} = 0$ and $e_{a_3} = 0$. On $\sigma$, all partial derivatives vanish along the 1-dimensional locus $r_1 = r_2$, $a_2 = (\alpha / \gamma) r_1^2 \in (\overline{\mathbb F}_p^\times)^5$. Thus $m = 2$ is the unique moment where $F^{(m)}$ is Newton-nondegenerate. Empirically ($D = 3, 4, 5$, $p \le 173$), $\|K\|_{2\to 2} / \sqrt{p}$ stays below $2.0$, so the true exponent for monomials is likely $O_D(p^{1/4}\|w\|_2) \le O_D(p^{3/4}\|w\|_\infty)$ as in the quadratic case.

3. **Exact diagnostic of the dense $O(p^{7/8})$ barrier for the oscillatory affine operator $C_{s,w}$:**
   In `oscillatory-operator-l2-and-higher-degree.md`, we showed $\|C_{s,w}\|_{2\to 2}^2 \le \sum_{q \in \mathbb F_p^\times} \|B_q\|_{2\to 2}$, where each nondegenerate block $B_q$ ($q \neq \pm 1$) is unitarily equivalent to the matrix
   $$M_h(y, z) := h(y - z)\, e_p(-\alpha y^2 z) \qquad (\alpha \in \mathbb F_p^\times)$$
   with $\|h\|_2 \le \|w\|_2^2$ (for $w = \mathbf 1_{\mathbb F_p^\times}$, $\|h\|_\infty \approx p$ and $\|h\|_2 \approx p^{3/2}$, or normalized to $\|h\|_2 = \sqrt{p}$). By duality, $\sup_{\|h\|_2 = 1} \|M_h\|_{2\to 2} = \sup_{\|u\|_2 = \|v\|_2 = 1} \|T(u, v)\|_2$, where
   $$T(u, v)(a) := \sum_{z \in \mathbb F_p} u(z + a)\, v(z)\, e_p\bigl(-\alpha (z + a)^2 z\bigr)$$
   is the **finite-field quadratic bilinear oscillatory integral** (discrete analogue of the polynomial Carleson / Phong–Stein / Li–Lie bilinear operator). A single Cauchy–Schwarz + Parseval step gives $\|T(u, v)\|_2 \le p^{1/4} \|u\|_2 \|v\|_2$, which yields $\|C_{s,w}\|_{2\to 2} \le 2 p^{3/8} \|w\|_2$ and stalls at $O(p^{7/8})$ when $d_w \asymp p$. Any power-saving bound $\|T(u, v)\|_2 \ll p^{\beta} \|u\|_2 \|v\|_2$ with $\beta < 1/4$ would immediately beat dense $O(p^{7/8})$ for $C_{s,w}$ (giving $O(p^{3/4 + \beta/2})$). Finite-prime numerical optimization ($p \le 199$) indicates the sharp exponent is $\beta = 1/6$ (achieved on intervals of length $\sim p^{1/3}$, giving $\|M_h\|_{2\to 2} \approx 1.2\, p^{2/3}$ for $\|h\|_2 = \sqrt{p}$), which would yield $O(p^{5/6})$ for dense $C_{s,w}$. Proving $\beta < 1/4$ over $\mathbb F_p$ appears to require finite-field bilinear oscillatory / inverse-$U^3$ technology beyond elementary fourth-moment methods, and is left cleanly open.

4. **Restricted model and novelty:**
   All results apply only to proper bipartite affine $B$-colorings with one color per nonzero slope and monomial / Laurent-monomial $\beta$ (plus arbitrary degree-$D$ polynomials in Proposition 6). The exponential-sum theorems (Weil, Adolphson–Sperber, Denef–Loeser, Deligne) and the factorization framework (`factorization-and-defects.txt`) are classical/existing. The new contributions here are: (i) the exact 3-variable Newton-polyhedron characterization ($\Delta_\infty = \mathcal P$, $3!\,\mathrm{Vol}_3 = D(4D - 1)$) and 15-face nondegeneracy proof for $((K K^*)^2)(r_1, r_2)$, breaking the $O_D(p^{7/8})$ and $O_D(p^{19/10})$ barriers for all monomial/Laurent-monomial degrees $D \ge 3$; (ii) the hyperbolic $d = -1$ duality achieving the full $O(p^{3/4})$ and $O(p^{11/6})$ bounds; and (iii) the elementary Weil-free hyperbola $L^4$-restriction proof of $O_D(p^{3/8}\|w\|_2)$ for arbitrary degree-$D$ polynomials.

---

## 7. Verification script

`analytic/verify_monomial_degree_d.py` (pure Python 3 standard library) directly verifies:
1. Exact algebraic identities (18)–(21) for $S_w$, $N_\pm$, $M_{w, t}$, and the Laurent duality $(r, a) \mapsto (r^{-1}, a^{-1})$ for $d \in \{-1, -2, -3, 3, 4, 5\}$.
2. Exact half-space, vertex, 15-outer-face, and volume formula $3!\,\mathrm{Vol}_3(\Delta_\infty) = D(4D - 1)$ for $D = 3, 4, 5, 6, 7$.
3. Direct numerical verification of Lemma 2 inequalities (5), (6), (7) on exact matrices $K$ for $D = 3, 4, 5$ across primes $p \nmid D(D - 1)$ (including the edge case $D = 5, p = 3$).
4. Direct full-matrix spectral norm verification of Theorems 1 and 3 (eqs. (2) and (8)) on the $p^2 \times p^2$ operator $S_w - (\sum w) P$ for complex weights $w$ and $d \in \{-1, -2, 3, 4\}$.
5. Exact verification of the hyperbola $L^4$-restriction identity (22) and Proposition 6 (eq. (13)) on non-monomial polynomials $\beta(a) = a^3 + a^2 + 2a + 1$ and $\beta(a) = a^4 + 2a^2 + 3$.
6. Direct verification of the two documented obstructions (outer facets $e_3 = \pm 1$ for $a^3 + a^2$ and the degenerate 2-face $\sigma$ at $m = 3, D = 3$).
