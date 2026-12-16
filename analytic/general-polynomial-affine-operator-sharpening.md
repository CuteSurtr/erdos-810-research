# Breaking the $O_D(p^{7/8})$ and $O_D(p^{19/10})$ barriers for arbitrary fixed-degree polynomial intercepts

This note removes the monomial restriction from `monomial-degree-d-operator-sharpening.md` and unconditionally breaks the $O_D(p^{7/8})$ spectral barrier and the $O_D(p^{19/10})$ common-support barrier of `polynomial-affine-supports.md` for **every** polynomial intercept $\beta \in \mathbb F_p[T]$ of fixed degree $3 \le D < p$ (with completely arbitrary coefficients), with a tight explicit constant $C_D = O(D^{1/4})$ ($C_3 < 1.76$).

In `monomial-degree-d-operator-sharpening.md` §6.1 we observed that for non-monomial $\beta$ (such as $\beta(a) = c_3 a^3 + c_2 a^2$), the 3-variable fourth-moment Laurent polynomial $F_{r_1, r_2}(r_3, a_1, a_2)$ fails toric Newton nondegeneracy on the outer facets $e_3 = \pm 1$. Here we bypass Newton polyhedra and higher-dimensional $L$-function degree bounds entirely via a purely **1-dimensional $\ell$-adic sheaf** proof on curves:
1. Viewing $((K_{q,t} K_{q,t}^*)^2)(r_1, r_2)$ as the correlation of two Artin–Schreier families $\mathcal F_{r_1}, \widetilde{\mathcal F}_{r_2}$ over $r_3 \in \mathbb G_m$, we compute the exact tame local monodromy of $\mathcal F_{r_1}$ at its simple finite puncture $r_3 = r_1$ via an algebraic $M$-fold Kummer cover, proving $(\mathcal F_{r_1})_{I(r_1)} = 0$ while $\widetilde{\mathcal F}_{r_2}$ is lisse at $r_1$, hence $H_c^2(U_{\overline{\mathbb F}_p}, \mathcal F_{r_1}|_U \otimes \widetilde{\mathcal F}_{r_2}|_U) = 0$ for every non-exceptional pair $(r_1, r_2)$.
2. Computing $\chi_c((\mathbb G_m \times \mathbb A^1)_{\overline{\mathbb F}_p}, \mathcal L_{\psi(h_{r_1})})$ in two ways—pushing forward first to $\mathbb A^1_a$ (where the fiberwise sum in $r_3$ is the rank-$2$ Kloosterman sheaf $\mathrm{Kl}_2$) and then to $\mathbb G_{m, r_3}$—bounds the total Swan conductor $\sum_x \mathrm{Sw}_x(\mathcal F_{r_1}) \le 7 D - 13$ directly by Grothendieck–Ogg–Shafarevich.
3. Applying Grothendieck–Ogg–Shafarevich and Deligne's Weil II to $\mathcal F_{r_1}|_U \otimes \widetilde{\mathcal F}_{r_2}|_U$ yields $\dim H_c^1 \le (D - 1)(18 D - 30)$ and the explicit correlation bound $|((K_{q,t} K_{q,t}^*)^2)(r_1, r_2)| \le (18 D^2 - 42 D + 33) p^{3/2}$ across all four polynomial-degree cases.

This is a restricted-class theorem for proper $B$-colorings with fixed-degree polynomial intercepts, not a solution of unrestricted Erdős problem #810.

---

## 1. Setup and main results

Let $p$ be a prime and let $\beta \in \mathbb F_p[T]$ be **any** polynomial of degree $D$ with $3 \le D < p$ (in particular $p \ge 5$ and $p \nmid m$ for all $1 \le m \le D$). Write $\beta(T) = \sum_{k=0}^D c_k T^k$ with $c_D \in \mathbb F_p^\times$. For each $a \in \mathbb F_p^\times$, let $\sigma_a(x) = a x + \beta(a)$ and
$$\tau_a(x, y) = \left(\frac{y - \beta(a)}{a},\; a x + \beta(a)\right)$$
on $V = \mathbb F_p^2$. For any complex weight $w : \mathbb F_p^\times \to \mathbb C$ with support size $d_w := |\mathrm{supp}(w)|$, set
$$(S_w f)(x, y) = \sum_{a \in \mathbb F_p^\times} w(a)\, f\bigl(\tau_a(x, y)\bigr), \qquad (P f)(x, y) = \frac{1}{p^2} \sum_{u, v \in \mathbb F_p} f(u, v).$$
For a palette $A \subseteq \mathbb F_p^\times$ of size $d_A = |A|$ and supports $D_a \subseteq X \subseteq \mathbb F_p$ forming a simple, proper, $C_4$-rainbow ($B$-colored) graph of edges $(x, \sigma_a(x))$ ($x \in D_a, a \in A$), set $m = \sum_{a \in A} |D_a|$ and $R = \sum_{a \in A}(|X| - |D_a|)$.

### Lemma 1 (Fourth-moment kernel bound for arbitrary polynomial pairs $(P_q, Q_q)$)
Let $3 \le D < p$ be an integer and a prime, let $\beta \in \mathbb F_p[T]$ have degree $D$, and let $q \in \mathbb F_p^\times \setminus \{1\}$ and $t \in \mathbb F_p^\times$. Define
$$P_q(a) := \sum_{k=2}^D c_k(1 - q^k) a^{k-1}, \qquad Q_q(a) := t \sum_{k=2}^D c_k(q^{k-1} - 1) a^k, \tag{1}$$
and the $(p - 1) \times (p - 1)$ matrix
$$K_{q, t}(r, a) := e_p\bigl(r P_q(a) + r^{-1} Q_q(a)\bigr) \qquad (r, a \in \mathbb F_p^\times). \tag{2}$$
Set
$$B_D := 18 D^2 - 42 D + 33, \qquad C_1(D) := 4(D^2 + 2)^2 + B_D^2. \tag{3}$$
Then
$$\|K_{q, t}\|_{2\to 2}^2 = \|K_{q, t} K_{q, t}^*\|_{2\to 2} < C_1(D)^{1/4}\, p^{5/4}. \tag{4}$$

### Theorem 2 (Sub-$p^{7/8}$ weighted spectral bound for all polynomials of degree $3 \le D < p$)
Let $p$ be a prime, let $\beta \in \mathbb F_p[T]$ be **any** polynomial of degree $3 \le D < p$, and set
$$C_D := \bigl(C_1(D)^{1/4} + 1\bigr)^{1/4} < 1.47\, D^{1/4} \qquad (C_3 < 1.76,\; C_4 < 1.92,\; C_5 < 2.06).$$
Then for every complex weight $w : \mathbb F_p^\times \to \mathbb C$,
$$\left\|S_w - \Bigl(\sum_{a \in \mathbb F_p^\times} w(a)\Bigr) P\right\|_{2\to 2} \le C_D\, p^{5/16}\, \|w\|_2 \le C_D\, p^{5/16}\, d_w^{1/2}\, \|w\|_\infty \le C_D\, p^{13/16}\, \|w\|_\infty. \tag{5}$$

### Theorem 3 (Sharpened common and near-common support bound for all degree-$D$ polynomials)
Under the hypotheses of Theorem 2, for any simple, proper, $C_4$-rainbow affine graph with intercept $\beta$, palette $A \subseteq \mathbb F_p^\times$ of size $d_A > 0$, and $D_a \subseteq X$:
$$m \le \frac{p^2}{d_A} + C_D\, p^{37/16} d_A^{-1/2} + \sqrt{2}\, p \sqrt{R}. \tag{6}$$
Optimizing over all palettes $A \subseteq \mathbb F_p^\times$ (including $d_A = 0$) yields
$$m \le (1 + C_D)\, p^{15/8} + \sqrt{2}\, p \sqrt{R}. \tag{7}$$
In particular, directly improving the main theorem of `polynomial-affine-supports.md` for **every** polynomial $\beta \in \mathbb F_p[T]$ of fixed degree $D \ge 3$:
- Common support ($R = 0$) gives $m \le (1 + C_D) p^{15/8}$ (improving $O_D(p^{19/10})$ by $p^{1/40}$).
- Common support with a dense palette $d_A \ge \delta p$ gives $m \le (\delta^{-1} + C_D \delta^{-1/2}) p^{29/16} = O_{D,\delta}(p^{29/16})$ (improving $O_{D,\delta}(p^{15/8})$ by $p^{1/16}$).

### Corollary 4 (Sharpened factorization, rank, trace, and Fourier-majorant thresholds for all degree-$D$ polynomials)
Under the hypotheses of Theorem 2, let $F \in \{0, 1\}^{A \times \mathbb F_p}$ be the support matrix $F(a, x) = \mathbf 1_{D_a}(x)$ of a proper $B$-coloring with $m$ edges and palette size $d_A = |A|$. Substituting $\Lambda = C_D p^{13/16}$ and (5) into `bruteforce/results/LINUX_20261108/analytic/factorization-and-defects.txt` and `research/local-progress/overnight-2026-10-15/pass5-fourier-majorant-support-theorem.txt` improves every growing-complexity threshold by 50% in the exponent for **all** fixed-degree polynomials $\beta$:
1. **$N_3$ count:** With $\rho_x = \sum_{a \in A} F(a, x)$ and $C(F) = p^{-2}\sum_{a \in A}(\sum_x F(a, x)\rho_x)^2$, $N_3(E) = \frac{1}{2} C(F) + O(D^{1/4} p^{45/16} \gamma_2(F)^2)$.
2. **Factorization norm with degree-weighted defect:** For any $B \in [0, 1]^{A \times \mathbb F_p}$ with $W_{\mathrm{deg}} := \sum_{x \in \mathbb F_p} \rho_x \sum_{a \in A} |F(a, x) - B(a, x)|$,
   $$m \ll D^{1/12} p^{31/16} \max\{1, \gamma_2(B)\}^{2/3} + p^{5/4} W_{\mathrm{deg}}^{1/4}, \tag{8}$$
   giving $m = o(p^2)$ whenever $\gamma_2(F) = o(D^{-1/8} p^{3/32})$.
3. **Real rank:** $m \ll D^{1/12} p^{31/16} \mathrm{rank}_{\mathbb R}(F)^{1/3}$, giving $m = o(p^2)$ for $\mathrm{rank}_{\mathbb R}(F) = o(D^{-1/4} p^{3/16})$.
4. **Trace-norm complexity:** With $t := \|F\|_{\mathrm{tr}} / (d_A p)^{1/2}$ ($d_A \ge 1$), $m \ll D^{1/20} p^{157/80} t^{2/5}$, giving $m = o(p^2)$ for $t = o(D^{-1/8} p^{3/32})$.
5. **Hereditary discrepancy:** If $m \ge \delta p^2$, then $h(F) \gg_\delta D^{-1/8} p^{3/32}/\log(2p)$.
6. **$\ell^4$-averaged additive Fourier majorant:** With $\widehat D_a(k) = p^{-1}\sum_{x \in D_a} e_p(-k x)$, $W_4 := \sum_{k \in \mathbb F_p}(\sum_{a \in A} |\widehat D_a(k)|^4)^{1/4}$, and the joint Fourier majorant $W := \sum_{k \in \mathbb F_p} \sup_{a \in A} |\widehat D_a(k)|$,
   $$m^3 \le d_A p^4\bigl(1 + C_D p^{5/16} W_4^2\bigr), \qquad m \ll D^{1/12} p^{31/16} W^{2/3} \quad (m > 0), \tag{9}$$
   giving $m = o(p^2)$ for $W_4 = o(D^{-1/8} p^{11/32})$ or $W = o(D^{-1/8} p^{3/32})$.

---

## 2. Published 1-dimensional $\ell$-adic inputs

Fix a prime $\ell \neq p$ and a nontrivial additive character $\psi : \mathbb F_p \to \overline{\mathbb Q}_\ell^\times$ corresponding to $e_p(x) = e^{2\pi i x/p}$ via a fixed embedding $\overline{\mathbb Q}_\ell \hookrightarrow \mathbb C$. We use five classical published results on curves:

1. **One-variable Weil bound for polynomials:** For any $h \in \mathbb F_p[a]$ of degree $M \ge 1$ with $p \nmid M$,
   $$\left|\sum_{a \in \mathbb F_p} e_p\bigl(h(a)\bigr)\right| \le (M - 1)\sqrt{p}.$$
   *Citation:* W. M. Schmidt, *Equations over Finite Fields: An Elementary Approach*, Lecture Notes in Math. 536, Springer (1976), Ch. II, Theorem 2E (or Iwaniec–Kowalski, Theorem 11.23).

2. **Lisse-ness, rank, and purity of constant-degree Artin–Schreier families:** Let $S$ be a smooth connected curve over $\mathbb F_p$ (or over $\overline{\mathbb F}_p$), let $\pi : S \times \mathbb A^1_a \to S$ be the projection, and let $H(s, a) = \sum_{k=0}^M c_k(s) a^k \in \mathcal O(S)[a]$ be a polynomial of constant degree $M \ge 1$ with $p \nmid M$ and leading coefficient $c_M \in \mathcal O(S)^\times$ nowhere vanishing on $S$. Then:
   - $R^j \pi_! \mathcal L_{\psi(H)} = 0$ for all $j \neq 1$;
   - $\mathcal F := R^1 \pi_! \mathcal L_{\psi(H)}$ is a **lisse** $\overline{\mathbb Q}_\ell$-sheaf of rank $M - 1$ on $S$, pure of weight $1$ (when $S$ is defined over $\mathbb F_p$);
   - the formation of $R^1 \pi_! \mathcal L_{\psi(H)}$ commutes with arbitrary base change $S' \to S$.
   *Citations:* P. Deligne, *Applications de la formule des traces aux sommes trigonométriques*, in SGA 4½ (*Cohomologie étale*), Lecture Notes in Math. 569, Springer (1977), Corollaire 3.7\* & Proposition 3.5; G. Laumon, *Semi-continuité du conducteur de Swan (d'après P. Deligne)*, Astérisque **82–83** (1981), 173–219, Corollaire 2.1.2.

3. **Rank-$2$ Kloosterman sheaf $\mathrm{Kl}_2$:** Let $\pi_{\mathrm{Kl}} : \mathbb G_{m, u} \times \mathbb G_{m, z} \to \mathbb G_{m, z}$ be the projection. Then $R^j \pi_{\mathrm{Kl}!} \mathcal L_{\psi(u + z u^{-1})} = 0$ for $j \neq 1$, and $\mathrm{Kl}_2 := R^1 \pi_{\mathrm{Kl}!} \mathcal L_{\psi(u + z u^{-1})}$ is a lisse $\overline{\mathbb Q}_\ell$-sheaf of rank $2$ on $\mathbb G_{m, z}$ which is:
   - **tamely ramified** at $z = 0$ ($\mathrm{Sw}_0(\mathrm{Kl}_2) = 0$);
   - wildly ramified at $z = \infty$ with both breaks equal to $1/2$; in particular, for $p \neq 2$, after pulling back along the Kummer double cover $[2] : w \mapsto z = w^2$, its restriction to the formal punctured neighborhood $\eta_\infty$ of $w = \infty$ decomposes as
     $$[2]^* \mathrm{Kl}_2|_{\eta_\infty} \cong \mathcal L_{\chi_2} \otimes \bigl(\mathcal L_{\psi(2 w)} \oplus \mathcal L_{\psi(-2 w)}\bigr),$$
     where $\mathcal L_{\chi_2}$ is the tame rank-$1$ Kummer sheaf attached to the quadratic character $\chi_2$.
   *Citations:* P. Deligne, SGA 4½ (*Sommes trig.*), Théorème 7.4; N. M. Katz, *Gauss Sums, Kloosterman Sums, and Monodromy Groups*, Ann. of Math. Stud. 116, Princeton (1988), Theorem 4.1.1 & §7.4 (Proposition 7.4.1 / Lemma 7.4.2).

4. **Grothendieck–Ogg–Shafarevich formula and tensor-product Swan bound:** For any smooth connected open curve $U \subset \mathbb P^1_{\overline{\mathbb F}_p}$ and any lisse $\overline{\mathbb Q}_\ell$-sheaf $\mathcal E$ on $U$,
   $$\chi_c(U, \mathcal E) = \mathrm{rank}(\mathcal E)\,\chi_c(U) - \sum_{x \in \mathbb P^1 \setminus U} \mathrm{Sw}_x(\mathcal E). \tag{10}$$
   Moreover, for any two lisse $\overline{\mathbb Q}_\ell$-sheaves $\mathcal E_1, \mathcal E_2$ on $U$ and every puncture $x \in \mathbb P^1 \setminus U$, decomposing into upper-numbering break isotypic components (where every break of a tensor product $\mathcal E_{1,i} \otimes \mathcal E_{2,j}$ is at most $\max(\lambda_i, \mu_j) \le \lambda_i + \mu_j$) yields
   $$\mathrm{Sw}_x(\mathcal E_1 \otimes \mathcal E_2) \le \mathrm{rank}(\mathcal E_2)\,\mathrm{Sw}_x(\mathcal E_1) + \mathrm{rank}(\mathcal E_1)\,\mathrm{Sw}_x(\mathcal E_2). \tag{11}$$
   *Citations:* A. Grothendieck, SGA 5 Exposé X, Théorème 7.1 (M. Raynaud, *Caractéristique d'Euler–Poincaré d'un faisceau et cohomologie des variétés abéliennes*, Sém. Bourbaki 286, 1965); N. M. Katz, *Gauss Sums, Kloosterman Sums, and Monodromy Groups* (1988), §1.1–1.2.

5. **Deligne's Weil II:** For any smooth curve $U$ over $\mathbb F_p$ and any lisse $\overline{\mathbb Q}_\ell$-sheaf $\mathcal G$ on $U$ pure of weight $w$, $H_c^i(U_{\overline{\mathbb F}_p}, \mathcal G)$ is mixed of weights $\le w + i$; that is, every eigenvalue $\lambda$ of geometric Frobenius $\mathrm{Frob}_p$ on $H_c^i(U_{\overline{\mathbb F}_p}, \mathcal G)$ satisfies $|\lambda| \le p^{(w + i)/2}$.
   *Citation:* P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS **52** (1980), 137–252, Théorème 3.3.1.

---

## 3. Proof of Lemma 1

Fix $3 \le D < p$ (so $p \ge 5$), $\beta(T) = \sum_{k=0}^D c_k T^k$ with $c_D \neq 0$, $q \in \mathbb F_p^\times \setminus \{1\}$, and $t \in \mathbb F_p^\times$. Write $\alpha_k := c_k(1 - q^k)$ and $\gamma_k := t c_k(q^{k-1} - 1)$ for $2 \le k \le D$, so
$$P_q(a) = \sum_{k=2}^D \alpha_k a^{k-1}, \qquad Q_q(a) = \sum_{k=2}^D \gamma_k a^k.$$
Note that $a \mid P_q(a)$ and $a^2 \mid Q_q(a)$, so $P_q(0) = Q_q(0) = 0$.

Because $c_D t \neq 0$ and $q \neq 1$, we cannot have both $1 - q^D = 0$ and $q^{D-1} - 1 = 0$ (which would force $q = q^D / q^{D-1} = 1$). We partition into four exhaustive cases:

### Step 3.1. Degenerate cases (i) and (ii) (pure Parseval)
- **Case (i): $Q_q \equiv 0$.** Then $\gamma_D = 0 \implies q^{D-1} = 1$, hence $q^D = q \neq 1$ and $\alpha_D = c_D(1 - q) \neq 0$, so $\deg P_q = D - 1 \ge 2$. Every fiber $P_q(a) = y$ has size at most $D - 1$. Adding the nonnegative $r = 0$ term and applying Parseval on $\mathbb F_p$, for every $v \in \mathbb C^{\mathbb F_p^\times}$,
  $$\|K_{q, t} v\|_2^2 \le \sum_{r \in \mathbb F_p} \left|\sum_{a \in \mathbb F_p^\times} v(a) e_p(r P_q(a))\right|^2 = p \sum_{y \in \mathbb F_p} \left|\sum_{P_q(a) = y} v(a)\right|^2 \le (D - 1) p \|v\|_2^2.$$
  Thus $\|K_{q, t}\|_{2\to 2}^2 \le (D - 1) p < C_1(D)^{1/4} p^{5/4}$ (since $C_1(D)^{1/4} > B_D^{1/2} > 2 D > D - 1$ for all $D \ge 3$).
- **Case (ii): $P_q \equiv 0$.** Then $\alpha_D = 0 \implies q^D = 1$, hence $q^{D-1} = q^{-1} \neq 1$ and $\gamma_D = t c_D(q^{-1} - 1) \neq 0$, so $\deg Q_q = D \ge 3$. Parseval in $r^{-1} \in \mathbb F_p$ gives $\|K_{q, t}\|_{2\to 2}^2 \le D p < C_1(D)^{1/4} p^{5/4}$.

### Step 3.2. Nondegenerate cases (iii) and (iv): setup and universal entry bound
Assume now $P_q \not\equiv 0$ and $Q_q \not\equiv 0$. For $r_1, r_3 \in \mathbb F_p^\times$, define
$$h_{r_1}(r_3, a) := (r_1 - r_3) P_q(a) + (r_1^{-1} - r_3^{-1}) Q_q(a), \qquad \Phi_{r_1}(r_3) := \sum_{a \in \mathbb F_p} e_p\bigl(h_{r_1}(r_3, a)\bigr). \tag{12}$$
Since $h_{r_1}(r_3, 0) = 0$, we have $(K_{q, t} K_{q, t}^*)(r_1, r_3) = \Phi_{r_1}(r_3) - 1$.

Let $M := \max(\deg P_q, \deg Q_q)$. Consider the two remaining cases:
- **Case (iii): $\deg P_q \neq \deg Q_q$.**
  - If $q^{D-1} \neq 1$, then $\gamma_D \neq 0$, so $\deg Q_q = D > D - 1 \ge \deg P_q$, giving $M = D \ge 3$, and the leading $a^M$-coefficient of $h_{r_1}(r_3, a)$ is $L_{r_1}(r_3) = \gamma_D(r_1^{-1} - r_3^{-1}) = -\gamma_D \frac{r_1 - r_3}{r_1 r_3}$.
  - If $q^{D-1} = 1$, then $q^D = q \neq 1$, so $\deg P_q = D - 1 > \deg Q_q$, giving $M = D - 1 \ge 2$, and $L_{r_1}(r_3) = \alpha_D(r_1 - r_3)$.
  In both subcases, $2 \le M \le D < p$ (so $p \nmid M$), and the zero locus of $L_{r_1}$ in $\mathbb G_m$ is $Z_{r_1} := \{r_1\}$, with $r_1$ a simple zero. Define the exceptional pair set $\mathcal E := \{(r_1, r_1) : r_1 \in \mathbb F_p^\times\}$, of size $p - 1 < 4 p$.
- **Case (iv): $\deg P_q = \deg Q_q$.**
  Since $\deg P_q \le D - 1$, we must have $\gamma_D = 0$ (so $q^{D-1} = 1$, $q^D = q \neq 1$, $\alpha_D \neq 0$, $\deg P_q = D - 1 \ge 2$) and $\gamma_{D-1} \neq 0$ (so $\deg Q_q = D - 1$). Thus $M = D - 1 \in [2, D - 1]$ ($p \nmid M$), and the leading $a^M$-coefficient of $h_{r_1}(r_3, a)$ is
  $$L_{r_1}(r_3) = \alpha_D(r_1 - r_3) + \gamma_{D-1}(r_1^{-1} - r_3^{-1}) = (r_1 - r_3)\left(\alpha_D - \frac{\gamma_{D-1}}{r_1 r_3}\right).$$
  Set $\rho_* := \gamma_{D-1}/\alpha_D \in \mathbb F_p^\times$ and $r_1^* := \rho_* / r_1 \in \mathbb F_p^\times$. The zero locus of $L_{r_1}$ in $\mathbb G_m$ is $Z_{r_1} := \{r_1, r_1^*\}$ (size $\le 2$). Define the exceptional pair set
  $$\mathcal E := \bigl\{(r_1, r_2) \in (\mathbb F_p^\times)^2 : r_1 = r_2 \;\text{ or }\; r_1 r_2 = \rho_* \;\text{ or }\; r_1^2 = \rho_*\bigr\}.$$
  Counting solutions: $r_1 = r_2$ gives $p - 1$ pairs, $r_1 r_2 = \rho_*$ gives $p - 1$ pairs, and $r_1^2 = \rho_*$ gives at most $2(p - 1)$ pairs; hence $|\mathcal E| \le 4(p - 1) < 4 p$.

Observe that in **both** Cases (iii) and (iv), for every $(r_1, r_2) \notin \mathcal E$:
- $r_1$ is a **simple zero** of $L_{r_1}(r_3)$ (since $r_1 \neq r_1^*$ in Case (iv)),
- $r_1 \notin Z_{r_2}$ (since $r_1 \neq r_2$ and $r_1 r_2 \neq \rho_*$), and
- $Z_{r_1} \cap Z_{r_2} = \emptyset$ (in Case (iv), $r_1^* = r_2^* \iff r_1 = r_2$, and $r_1^* = r_2 \iff r_1 = r_2^* \iff r_1 r_2 = \rho_*$).

**Universal entry bound for all $(r_1, r_2) \in (\mathbb F_p^\times)^2$.** Fix any $r_1 \in \mathbb F_p^\times$. For every $r_3 \in \mathbb F_p^\times \setminus Z_{r_1}$, $h_{r_1}(r_3, a)$ has exact degree $M \in [2, D]$ with $p \nmid M$, so Weil's 1-variable bound gives $|\Phi_{r_1}(r_3)| \le (M - 1)\sqrt{p}$ and hence $|(K_{q, t} K_{q, t}^*)(r_1, r_3)| \le (M - 1)\sqrt{p} + 1 \le D\sqrt{p}$. For the at most $2$ values $r_3 \in Z_{r_1}$, trivially $|(K_{q, t} K_{q, t}^*)(r_1, r_3)| \le p - 1$. Therefore, on the diagonal,
$$((K_{q, t} K_{q, t}^*)^2)(r_1, r_1) = \sum_{r_3 \in \mathbb F_p^\times} |(K_{q, t} K_{q, t}^*)(r_1, r_3)|^2 \le 2(p - 1)^2 + (p - 1) D^2 p < (D^2 + 2) p^2.$$
Because $K_{q, t} K_{q, t}^*$ is Hermitian, $((K_{q, t} K_{q, t}^*)^2)(r_1, r_2) = \langle (K_{q, t} K_{q, t}^*) e_{r_2}, (K_{q, t} K_{q, t}^*) e_{r_1} \rangle$, so Cauchy–Schwarz yields for **all** $r_1, r_2 \in \mathbb F_p^\times$:
$$\bigl|((K_{q, t} K_{q, t}^*)^2)(r_1, r_2)\bigr| < (D^2 + 2) p^2. \tag{13}$$

### Step 3.3. Vanishing of $H_c^2$ via tame local monodromy at $r_3 = r_1$
Fix any non-exceptional pair $(r_1, r_2) \notin \mathcal E$. For $j \in \{1, 2\}$, let $U_{r_j} := \mathbb G_{m, \mathbb F_p} \setminus Z_{r_j}$, let $\pi : U_{r_j} \times \mathbb A^1_a \to U_{r_j}$ be the projection, and set $U := U_{r_1} \cap U_{r_2} = \mathbb G_{m, \mathbb F_p} \setminus (Z_{r_1} \cup Z_{r_2})$.

1. **Lisse-ness and Frobenius traces.** On $U_{r_1}$, $h_{r_1}(r_3, a)$ has constant degree $M$ prime to $p$ with nowhere-vanishing leading coefficient $L_{r_1}(r_3)$, so Section 2 item 2 implies $R^i \pi_! \mathcal L_{\psi(h_{r_1})} = 0$ for $i \neq 1$, and $\mathcal F_{r_1} := R^1 \pi_! \mathcal L_{\psi(h_{r_1})}$ is a lisse $\overline{\mathbb Q}_\ell$-sheaf on $U_{r_1}$ of rank $M - 1$, pure of weight $1$, with Frobenius trace $-\Phi_{r_1}(r_3)$ at $r_3 \in U_{r_1}(\mathbb F_p)$. Applying Section 2 item 2 identically to $-h_{r_2}$ on $U_{r_2}$ yields a lisse $\overline{\mathbb Q}_\ell$-sheaf $\widetilde{\mathcal F}_{r_2} := R^1 \pi_! \mathcal L_{\psi(-h_{r_2})}$ on $U_{r_2}$ of rank $M - 1$, pure of weight $1$, with Frobenius trace $-\overline{\Phi_{r_2}(r_3)}$ at $r_3 \in U_{r_2}(\mathbb F_p)$. Hence on $U$, the tensor product
   $$\mathcal G := \mathcal F_{r_1}|_U \otimes \widetilde{\mathcal F}_{r_2}|_U$$
   is lisse of rank $(M - 1)^2$, pure of weight $2$, with Frobenius trace $(-\Phi_{r_1}(r_3))(-\overline{\Phi_{r_2}(r_3)}) = \Phi_{r_1}(r_3)\overline{\Phi_{r_2}(r_3)}$ at every $r_3 \in U(\mathbb F_p)$. Since $U$ is a smooth affine curve and $\mathcal G$ is lisse, $H_c^0(U_{\overline{\mathbb F}_p}, \mathcal G) = 0$.

2. **Exact tame local monodromy of $\mathcal F_{r_1}$ at $r_3 = r_1$.** Put $u := r_1 - r_3$, so $u = 0$ is the puncture $r_3 = r_1$. Factoring out $u$ from $r_1 - r_3 = u$ and $r_1^{-1} - r_3^{-1} = -u / (r_1(r_1 - u))$, we obtain
   $$h_{r_1}(r_1 - u,\, a) = u \left(P_q(a) - \frac{Q_q(a)}{r_1(r_1 - u)}\right) = u \sum_{k=1}^M c_k(u)\, a^k,$$
   where each $c_k(u)$ is a rational function regular away from $u = r_1$ (i.e., $r_3 = 0$), and $c_M(u) = L_{r_1}(r_1 - u) / u$ satisfies $c_M(0) \neq 0$ because $r_1$ is a simple zero of $L_{r_1}(r_3)$.

   Consider the smooth affine curve over $\overline{\mathbb F}_p$
   $$C := \bigl\{t \in \mathbb A^1_{\overline{\mathbb F}_p} : r_1 - t^M \neq 0 \text{ and } c_M(t^M) \neq 0\bigr\},$$
   which contains $t = 0$, together with the finite Kummer morphism $\kappa_M : C \to \mathbb A^1_u$, $t \mapsto u = t^M$. Because $p \nmid M$, the restriction $\kappa_M : C \setminus \{0\} \to U_{r_1, \overline{\mathbb F}_p}$ is a finite étale $\mu_M$-torsor with $\zeta \in \mu_M(\overline{\mathbb F}_p)$ acting by $t \mapsto \zeta t$. Over $C \setminus \{0\}$, the fiberwise automorphism $a = t^{-1} b$ (i.e., $b = t a$) transforms $h_{r_1}(r_1 - t^M, a)$ into the regular polynomial
   $$H(t, b) := h_{r_1}(r_1 - t^M,\, t^{-1} b) = c_M(t^M)\, b^M + \sum_{k=1}^{M-1} c_k(t^M)\, t^{M - k} b^k \in \mathcal O(C)[b].$$
   The group $\mu_M$ acts on $C \times \mathbb A^1_b$ by $(t, b) \mapsto (\zeta t, \zeta b)$ (corresponding to $t \mapsto \zeta t$ with $a$ fixed), fixing $t = 0$ and leaving $H(t, b)$ invariant (since $\zeta^M = 1$). Because $c_M(t^M) \in \mathcal O(C)^\times$ is nowhere vanishing on $C$ and $p \nmid M$, Section 2 item 2 applies over the smooth curve $C$: $\mathcal H := R^1\pi_{C!} \mathcal L_{\psi(H)}$ is a $\mu_M$-equivariant **lisse** $\overline{\mathbb Q}_\ell$-sheaf of rank $M - 1$ on $C$, whose restriction to $C \setminus \{0\}$ is $\mu_M$-equivariantly isomorphic to $\kappa_M^*(\mathcal F_{r_1}|_{U_{r_1}})$.

   Passing to the strict Henselization $S = \mathrm{Spec}(\mathcal O_{C, 0}^h)$ at $t = 0$, the lisse sheaf $\mathcal H|_S$ is constant, giving a canonical $\mu_M$-equivariant specialization isomorphism between its generic fiber and its fiber at $t = 0$. Consequently:
   - $\mathcal F_{r_1}$ is **tamely ramified** at $r_3 = r_1$, with the inertia group $I(r_1)$ acting through its finite quotient $\mu_M$;
   - as an $I(r_1)$-module, $\mathcal F_{r_1}|_{I(r_1)}$ is isomorphic to the $\mu_M$-module
     $$V_0 := H_c^1\bigl(\mathbb A^1_{b, \overline{\mathbb F}_p},\; \mathcal L_{\psi(c_M(0) b^M)}\bigr),$$
     with $\zeta \in \mu_M$ acting via $b \mapsto \zeta b$.
   - In the $\mu_M$-equivariant excision sequence for $\mathbb G_{m, b} \hookrightarrow \mathbb A^1_b \hookleftarrow \{0\}$,
     $$0 \longrightarrow H_c^0(\{0\}, \overline{\mathbb Q}_\ell) \longrightarrow H_c^1\bigl(\mathbb G_{m, b}, \mathcal L_{\psi(c_M(0) b^M)}\bigr) \longrightarrow V_0 \longrightarrow 0$$
     (using $H_c^0(\mathbb A^1_b, \mathcal L_{\psi(c_M(0) b^M)}) = H_c^1(\{0\}, \overline{\mathbb Q}_\ell) = 0$), let $f_M : \mathbb G_{m, b} \to \mathbb G_{m, z}$, $b \mapsto z = b^M$, be the finite étale $\mu_M$-torsor. By the projection formula,
     $$f_{M!} \mathcal L_{\psi(c_M(0) b^M)} \cong \bigoplus_{\chi \in \widehat{\mu_M}} \mathcal L_{\psi(c_M(0) z)} \otimes \mathcal L_\chi,$$
     giving the $\mu_M$-isotypic decomposition of $H_c^1(\mathbb G_{m, b}, \mathcal L_{\psi(c_M(0) b^M)})$. Its trivial ($\chi = 1$) isotypic component is $H_c^1(\mathbb G_{m, z}, \mathcal L_{\psi(c_M(0) z)})$, which has dimension $1$ (by excision on $\mathbb G_{m, z} \hookrightarrow \mathbb A^1_z \hookleftarrow \{0\}$, since $c_M(0) \neq 0 \implies H_c^i(\mathbb A^1_z, \mathcal L_{\psi(c_M(0) z)}) = 0$ for all $i$). Because $H_c^0(\{0\}, \overline{\mathbb Q}_\ell)$ is $1$-dimensional with trivial $\mu_M$-action and injects $\mu_M$-equivariantly into $H_c^1(\mathbb G_{m, b}, \mathcal L_{\psi(c_M(0) b^M)})$, its image exhausts the entire $\chi = 1$ summand. Therefore $V_0$ contains no trivial $\mu_M$-constituent:
     $$(\mathcal F_{r_1})_{I(r_1)} = (V_0)_{\mu_M} = 0.$$
   - Meanwhile, since $r_1 \notin Z_{r_2}$, $\widetilde{\mathcal F}_{r_2}$ is **lisse** on $U_{r_2} \ni r_1$, so $I(r_1)$ acts **trivially** on $\widetilde{\mathcal F}_{r_2}$. Hence
     $$\mathcal G_{I(r_1)} \cong (\mathcal F_{r_1})_{I(r_1)} \otimes \widetilde{\mathcal F}_{r_2} = 0.$$
   - Since the coinvariants under $\pi_1^{\mathrm{geom}}(U)$ form a quotient of $\mathcal G_{I(r_1)}$, Poincaré duality on the smooth curve $U_{\overline{\mathbb F}_p}$ gives
     $$H_c^2(U_{\overline{\mathbb F}_p}, \mathcal G) \cong \mathcal G_{\pi_1^{\mathrm{geom}}(U)}(-1) = 0. \tag{14}$$

### Step 3.4. Total Swan conductor via Kloosterman Fubini and $O(D^2 p^{3/2})$ correlation bound
We now bound $\sum_{x \in \mathbb P^1 \setminus U_{r_1}} \mathrm{Sw}_x(\mathcal F_{r_1})$ by computing $\chi_c((\mathbb G_m \times \mathbb A^1)_{\overline{\mathbb F}_p}, \mathcal L_{\psi(h_{r_1})})$ along both projections of $\mathbb G_{m, r_3} \times \mathbb A^1_a$.

1. **Second projection $\mathrm{pr}_2 : \mathbb G_{m, r_3} \times \mathbb A^1_a \to \mathbb A^1_a$ (Kloosterman fibers).** Set $f(a) := P_q(a) Q_q(a)$, $g(a) := r_1 P_q(a) + r_1^{-1} Q_q(a)$, and $S_0 := \{a \in \overline{\mathbb F}_p : f(a) = 0\}$. Because $a \mid P_q(a)$ ($\deg P_q \le D - 1$) and $a^2 \mid Q_q(a)$ ($\deg Q_q \le D$), $P_q$ has at most $D - 2$ nonzero roots and $Q_q$ has at most $D - 2$ nonzero roots; including $a = 0$ gives
   $$1 \le |S_0| \le 2 D - 3.$$
   Put $W := \mathbb A^1_a \setminus S_0$. On $\mathbb G_{m, r_3} \times W$, $P_q(a)$ and $Q_q(a)$ are nowhere vanishing, and the $W$-automorphism $r_3 = -P_q(a)^{-1} u$ transforms $h_{r_1}(r_3, a)$ into
   $$h_{r_1}\bigl(-P_q(a)^{-1} u,\; a\bigr) = g(a) + u + f(a) u^{-1}.$$
   By the projection formula and Section 2 item 3, $R^j \mathrm{pr}_{2!} \mathcal L_{\psi(h_{r_1})} = 0$ for $j \neq 1$, and
   $$\mathcal K := R^1 \mathrm{pr}_{2!} \mathcal L_{\psi(h_{r_1})} \cong \mathcal L_{\psi(g(a))} \otimes f^* \mathrm{Kl}_2$$
   is lisse of rank $2$ on $W$. By Leray degeneration and Grothendieck–Ogg–Shafarevich (eq. (10)) on $W = \mathbb P^1 \setminus (S_0 \cup \{\infty\})$ (where $\chi_c(W) = 1 - |S_0|$),
   $$\chi_c\bigl((\mathbb G_m \times W)_{\overline{\mathbb F}_p},\; \mathcal L_{\psi(h_{r_1})}\bigr) = -\chi_c(W, \mathcal K) = 2\bigl(|S_0| - 1\bigr) + \sum_{x \in S_0 \cup \{\infty\}} \mathrm{Sw}_x(\mathcal K).$$
   We bound $\mathrm{Sw}_x(\mathcal K)$ at every puncture:
   - **Finite punctures $a_0 \in S_0$:** $g(a)$ is regular at $a_0$ (so $\mathcal L_{\psi(g)}$ is lisse at $a_0$), while $f(a_0) = 0$ and $\mathrm{Kl}_2$ is tamely ramified at $z = 0$ (Section 2 item 3). Any pullback of a tame sheaf along a finite morphism of curves (factoring into Frobenius powers, which preserve Swan conductors, and a separable map sending wild inertia into wild inertia) remains tame; hence $\mathrm{Sw}_{a_0}(\mathcal K) = 0$.
   - **Infinity $a = \infty$:** Let $v = a^{-1}$ and pass to the tame quadratic cover $v = y^2$ (étale since $p \ge 5 \implies p \neq 2$). Since $f(a) = P_q(a) Q_q(a)$ has a pole of order $N := \deg P_q + \deg Q_q \le 2 D - 1$ at $v = 0$, we have $f(y^{-2}) = c y^{-2 N}(1 + O(y^2)) = w(y)^2$ for a Laurent series $w(y) \in \overline{\mathbb F}_p((y))$ of pole order $N$. By Section 2 item 3, the pullback of $\mathcal K$ to $\mathrm{Spec}(\overline{\mathbb F}_p((y)))$ is isomorphic to
     $$\mathcal L_{\chi_2(w(y))} \otimes \Bigl(\mathcal L_{\psi(g(y^{-2}) + 2 w(y))} \oplus \mathcal L_{\psi(g(y^{-2}) - 2 w(y))}\Bigr).$$
     Since $\deg g \le D$, both $g(y^{-2}) \pm 2 w(y) \in \overline{\mathbb F}_p((y))$ have pole order at most $\max(2 D, N) = 2 D$ in $y$. Because Artin–Schreier reduction of $p$-th powers can only lower pole orders, each rank-$1$ Artin–Schreier summand has Swan conductor at most $2 D$ in $y$ (and the tame twist $\mathcal L_{\chi_2(w(y))}$ does not change Swan conductors). Dividing by the tame ramification degree $2$ yields
     $$\mathrm{Sw}_\infty(\mathcal K) = \frac{1}{2} \mathrm{Sw}_y(\mathcal K) \le \frac{1}{2}(2 D + 2 D) = 2 D.$$
   Hence $\chi_c((\mathbb G_m \times W)_{\overline{\mathbb F}_p}, \mathcal L_{\psi(h_{r_1})}) \le 2(2 D - 4) + 2 D = 6 D - 8$. For each excised fiber $\mathbb G_m \times \{a_0\}$ ($a_0 \in S_0$), $h_{r_1}(r_3, a_0)$ is either constant in $r_3$ ($\chi_c = 0$) or a nonzero linear function of $r_3$ or $r_3^{-1}$ ($\chi_c = -1$); in either case $\chi_c \le 0$. By additivity of $\chi_c$,
   $$\chi_c\bigl((\mathbb G_m \times \mathbb A^1)_{\overline{\mathbb F}_p},\; \mathcal L_{\psi(h_{r_1})}\bigr) \le 6 D - 8.$$

2. **First projection $\pi : \mathbb G_{m, r_3} \times \mathbb A^1_a \to \mathbb G_{m, r_3}$ (total Swan bound for $\mathcal F_{r_1}$).** Excising the fibers $\{z\} \times \mathbb A^1$ ($z \in Z_{r_1}$):
   - At $z = r_1$, $h_{r_1}(r_1, a) \equiv 0$, so $\chi_c(\{r_1\} \times \mathbb A^1, \overline{\mathbb Q}_\ell) = +1$.
   - At $z = r_1^*$ (Case (iv) only, where $M = D - 1$), $h_{r_1}(r_1^*, a)$ is a polynomial of degree $k \in \{0, 1, \dots, M - 1\}$ with $p > D > k$, whose compactly supported Euler characteristic on $\mathbb A^1$ is $1$ ($k = 0$), $0$ ($k = 1$), or $-(k - 1)$ ($k \ge 2$); in every case $\chi_c \ge -(M - 2) = 3 - D$.
   Thus $\sum_{z \in Z_{r_1}} \chi_c(\{z\} \times \mathbb A^1, \mathcal L_{\psi(h_{r_1})}) \ge 1 + \min(0, 3 - D) = 4 - D$ in both Cases (iii) and (iv) (as $D \ge 3$). On $U_{r_1} = \mathbb P^1 \setminus (\{0, \infty\} \cup Z_{r_1})$ (where $\chi_c(U_{r_1}) = -|Z_{r_1}|$), Leray degeneration and eq. (10) give
   $$(M - 1)|Z_{r_1}| + \sum_{x \in \mathbb P^1 \setminus U_{r_1}} \mathrm{Sw}_x(\mathcal F_{r_1}) = -\chi_c(U_{r_1}, \mathcal F_{r_1}) = \chi_c(\mathbb G_m \times \mathbb A^1, \mathcal L_{\psi(h_{r_1})}) - \sum_{z \in Z_{r_1}} \chi_c(\{z\} \times \mathbb A^1, \mathcal L_{\psi(h_{r_1})}) \le 7 D - 12.$$
   Since $(M - 1)|Z_{r_1}| \ge 1$, we obtain
   $$\sum_{x \in \mathbb P^1 \setminus U_{r_1}} \mathrm{Sw}_x(\mathcal F_{r_1}) \le 7 D - 13, \qquad \text{and symmetrically} \qquad \sum_{x \in \mathbb P^1 \setminus U_{r_2}} \mathrm{Sw}_x(\widetilde{\mathcal F}_{r_2}) \le 7 D - 13. \tag{15}$$

3. **Betti bound and Weil II for $\mathcal G = \mathcal F_{r_1}|_U \otimes \widetilde{\mathcal F}_{r_2}|_U$.** Because $H_c^0(U_{\overline{\mathbb F}_p}, \mathcal G) = H_c^2(U_{\overline{\mathbb F}_p}, \mathcal G) = 0$ (Step 3.3, eq. (14)), Grothendieck–Ogg–Shafarevich (eq. (10)) on $U = \mathbb P^1 \setminus (\{0, \infty\} \cup Z_{r_1} \cup Z_{r_2})$ together with eqs. (11) and (15) yields
   \begin{align*}
   \dim H_c^1(U_{\overline{\mathbb F}_p}, \mathcal G) = -\chi_c(U_{\overline{\mathbb F}_p}, \mathcal G)
   &= (M - 1)^2\bigl(|Z_{r_1}| + |Z_{r_2}|\bigr) + \sum_{x \in \mathbb P^1 \setminus U} \mathrm{Sw}_x(\mathcal G) \\
   &\le 4(M - 1)^2 + (M - 1)\sum_{x \in \mathbb P^1 \setminus U}\bigl(\mathrm{Sw}_x(\mathcal F_{r_1}) + \mathrm{Sw}_x(\widetilde{\mathcal F}_{r_2})\bigr) \\
   &\le 4(D - 1)^2 + 2(D - 1)(7 D - 13) = (D - 1)(18 D - 30).
   \end{align*}
   (Note that $\mathrm{Sw}_x(\mathcal F_{r_1}) = 0$ for $x \in Z_{r_2} \setminus Z_{r_1}$, and symmetrically for $x \in Z_{r_1} \setminus Z_{r_2}$.)

   Since $\mathcal G$ is pure of weight $2$, Deligne's Weil II (Section 2 item 5) implies that every eigenvalue of $\mathrm{Frob}_p$ on $H_c^1(U_{\overline{\mathbb F}_p}, \mathcal G)$ has modulus at most $p^{3/2}$. By the Grothendieck–Lefschetz trace formula on $U$,
   $$\left|\sum_{r_3 \in U(\mathbb F_p)} \Phi_{r_1}(r_3)\, \overline{\Phi_{r_2}(r_3)}\right| = \left|\mathrm{tr}\bigl(\mathrm{Frob}_p \mid H_c^1(U_{\overline{\mathbb F}_p}, \mathcal G)\bigr)\right| \le (D - 1)(18 D - 30)\, p^{3/2}. \tag{16}$$

4. **Restoring omitted points and fourth moment.** Pass from (16) to $((K_{q, t} K_{q, t}^*)^2)(r_1, r_2) = \sum_{r_3 \in \mathbb F_p^\times} (\Phi_{r_1}(r_3) - 1)(\overline{\Phi_{r_2}(r_3)} - 1)$:
   - For each $z \in Z_{r_1}$ (at most $2$ points), $z \notin Z_{r_2}$ (as $Z_{r_1} \cap Z_{r_2} = \emptyset$), so $|\Phi_{r_1}(z)| \le p$ and $|\Phi_{r_2}(z)| \le (M - 1)\sqrt{p} < D\sqrt{p}$, contributing at most $D p^{3/2}$ each; symmetrically for $z \in Z_{r_2}$. Total over $Z_{r_1} \cup Z_{r_2}$: at most $4 D p^{3/2}$.
   - The $a_1 = 0$ / $a_2 = 0$ difference is $\sum_{r_3 \in \mathbb F_p^\times} (-\Phi_{r_1}(r_3) - \overline{\Phi_{r_2}(r_3)} + 1)$. Since $|\Phi_{r_j}(r_3)| \le p$ for $r_3 \in Z_{r_j}$ ($|Z_{r_j}| \le 2$) and $|\Phi_{r_j}(r_3)| \le \min(p, (D - 1)\sqrt{p})$ for $r_3 \notin Z_{r_j}$, each $\sum_{r_3 \neq 0} |\Phi_{r_j}(r_3)| \le 2 p + (p - 3)(D - 1)\sqrt{p}$. Hence the total difference has modulus at most $4 p + 2(p - 3)(D - 1)\sqrt{p} + (p - 1) < (2 D + 3) p^{3/2}$ (using $5 p < 3 p^{3/2}$ for $p \ge 5$).

   Adding these to (16) proves that for **every** $(r_1, r_2) \notin \mathcal E$,
   $$\bigl|((K_{q, t} K_{q, t}^*)^2)(r_1, r_2)\bigr| \le \Bigl((D - 1)(18 D - 30) + 6 D + 3\Bigr) p^{3/2} = (18 D^2 - 42 D + 33)\, p^{3/2} = B_D\, p^{3/2}. \tag{17}$$

   Finally, combining (13) on $|\mathcal E| < 4 p$ exceptional pairs with (17) on the remaining $< p^2$ pairs yields
   $$\|K_{q, t}\|_{2\to 2}^8 = \|K_{q, t} K_{q, t}^*\|_{2\to 2}^4 \le \mathrm{tr}\bigl((K_{q, t} K_{q, t}^*)^4\bigr) < 4 p \cdot (D^2 + 2)^2 p^4 + p^2 \cdot B_D^2 p^3 = C_1(D)\, p^5.$$
   Taking fourth roots proves (4). $\square$

---

## 4. Proofs of Theorems 2, 3 and Corollary 4

### Proof of Theorem 2
As in `monomial-degree-d-operator-sharpening.md` Section 4 (eqs. (18)–(21)), $S_w - (\sum_{a \neq 0} w(a)) P$ decomposes orthogonally into the coordinate-axis block $V_X \oplus V_Y$ (with operator norm $\max\{\|N_+\|_{2\to 2}, \|N_-\|_{2\to 2}\}$) and the nonzero product blocks $M_{w, t}$ ($t \in \mathbb F_p^\times$). Put $v_q(a) := w(a)\overline{w(qa)}$, so $\sum_{q \in \mathbb F_p^\times} \|v_q\|_2^2 = \|w\|_2^4$.

1. **Axis block:** For every $r, q \in \mathbb F_p^\times$, $(N_\pm N_\pm^*)(r, qr) = \sum_{a \neq 0} v_q(a) e_p(\pm r \Phi_q(a))$, where $\Phi_q(a) = (\beta(a) - \beta(qa))/a = \sum_{k=1}^D c_k(1 - q^k) a^{k-1}$. For $q^D = 1$ (at most $D$ values), $|(N_\pm N_\pm^*)(r, qr)| \le \|w\|_2^2$, contributing $\le D(p - 1)\|w\|_2^4$. For $q^D \neq 1$, $\deg \Phi_q = D - 1 \ge 2$, so Parseval gives $\sum_{r \neq 0} |(N_\pm N_\pm^*)(r, qr)|^2 \le (D - 1) p \|v_q\|_2^2$. Since $B_D - 4 D^2 = 14 D^2 - 42 D + 33 = 14(D - 3/2)^2 + 3/2 > 0$ for all $D$, we have $C_1(D)^{1/4} > B_D^{1/2} > 2 D > 2 D - 1$, and hence
   $$\mathrm{tr}\bigl((N_\pm N_\pm^*)^2\bigr) < (2 D - 1) p \|w\|_2^4 < \bigl(C_1(D)^{1/4} + 1\bigr) p^{5/4} \|w\|_2^4.$$

2. **Nonzero product blocks $M_{w, t}$ ($t \in \mathbb F_p^\times$):** For every $r, q \in \mathbb F_p^\times$, dropping the $a$-independent phases $c_1(1 - q)r$ and $c_0 t(q^{-1} - 1) r^{-1}$ in eq. (21) of `monomial-degree-d-operator-sharpening.md` gives $|(M_{w, t} M_{w, t}^*)(r, qr)| = |(K_{q, t} v_q)(r)|$.
   - For $q = 1$: diagonal $(p - 1)\|w\|_2^4$.
   - For every $q \in \mathbb F_p^\times \setminus \{1\}$: Lemma 1 (eq. (4)) gives $\sum_{r \neq 0} |(M_{w, t} M_{w, t}^*)(r, qr)|^2 = \|K_{q, t} v_q\|_2^2 < C_1(D)^{1/4} p^{5/4} \|v_q\|_2^2$.
   Summing over all $q \in \mathbb F_p^\times$ gives
   $$\mathrm{tr}\bigl((M_{w, t} M_{w, t}^*)^2\bigr) \le (p - 1)\|w\|_2^4 + C_1(D)^{1/4} p^{5/4} \sum_{q \neq 1} \|v_q\|_2^2 < \bigl(C_1(D)^{1/4} + 1\bigr) p^{5/4} \|w\|_2^4.$$

Taking fourth roots across all orthogonal blocks proves (5). To verify $C_D < 1.47 D^{1/4}$ for all $D \ge 3$: $B_D < 18 D^2$ and $D^2 + 2 \le \frac{11}{9} D^2$, so $C_1(D) < (4 \cdot \frac{121}{81} + 324) D^4 < 330 D^4$, $C_1(D)^{1/4} < 4.263 D$, and $C_1(D)^{1/4} + 1 < (4.263 + \frac{1}{3}) D < 4.60 D$, giving $C_D < 4.60^{1/4} D^{1/4} < 1.47 D^{1/4}$ (explicitly, $C_3 \approx 1.756 < 1.76$, $C_4 \approx 1.918 < 1.92$, $C_5 \approx 2.051 < 2.06$). $\square$

### Proof of Theorem 3 and Corollary 4
Identical to Theorem 4 and Corollary 5 of `monomial-degree-d-operator-sharpening.md`, replacing $\kappa_D$ by $C_D$:
- With $w = \mathbf 1_A$, $\lambda := \|S_A - d_A P\|_{2\to 2} \le C_D p^{5/16} d_A^{1/2}$ plugged into `polynomial-affine-supports.md` eqs. (11)–(12) yields (6). Balancing $m \le d_A p$ against (6) at $d_A = p^{7/8}$ gives (7), and $d_A \ge \delta p$ with $R = 0$ gives $m \le (\delta^{-1} + C_D \delta^{-1/2}) p^{29/16}$.
- Substituting $\Lambda = C_D p^{13/16}$ (which enters linearly in `factorization-and-defects.txt` eq. (4)) and (5) into `factorization-and-defects.txt` (eqs. (1)–(19)) and `pass5-fourier-majorant-support-theorem.txt` yields items 1–6 of Corollary 4 verbatim (with $D$-dependence $C_D = O(D^{1/4})$, $C_D^{1/3} = O(D^{1/12})$, $C_D^{1/5} = O(D^{1/20})$). $\square$

---

## 5. Scope, comparison, and honesty note

1. **Relationship to `polynomial-affine-supports.md` and `monomial-degree-d-operator-sharpening.md`.**
   - This note strictly improves the main theorem of `polynomial-affine-supports.md` for **every** polynomial $\beta \in \mathbb F_p[T]$ of fixed degree $3 \le D < p$ (arbitrary coefficients, no monomial restriction), sharpening $O_D(p^{7/8})$ to $O(D^{1/4} p^{13/16})$ (and $O(D^{1/4} p^{5/16})\|w\|_2$), $O_D(p^{19/10})$ to $O(D^{1/4} p^{15/8})$, and dense palettes from $O_{D,\delta}(p^{15/8})$ to $O_{D,\delta}(p^{29/16})$.
   - Compared with `monomial-degree-d-operator-sharpening.md`: the present theorem removes the monomial hypothesis completely, avoids 3-variable Newton polyhedra, and even improves the asymptotic degree dependence from $\kappa_D < 1.19 D^{5/16}$ to $C_D < 1.47 D^{1/4}$ (while at $D = 3$, $\kappa_3 < 1.63$ vs $C_3 < 1.76$ are nearly identical). On the other hand, `monomial-degree-d-operator-sharpening.md` also covers negative Laurent exponents $d \le -1$ (including $O(p^{3/4})$ for $d = -1$) and the Weil-free $L^4$-restriction bound, whereas the proof here uses polynomial $\beta \in \mathbb F_p[T]$ on $\mathbb A^1_a$.
2. **Why the $p$-exponent stops at $p^{5/16}\|w\|_2$ ($p^{13/16}\|w\|_\infty$).** Empirical computation (`verify_general_polynomial.py`) shows $\|K_{q, t}\|_{2\to 2} / \sqrt{p} \le 2.0$ for non-monomial cubics and quartics, suggesting $O_D(p^{1/4}\|w\|_2) \le O_D(p^{3/4}\|w\|_\infty)$ may hold for all degree-$D$ polynomials; reaching $\|K_{q,t}\|_{2\to 2} = O_D(\sqrt{p})$ would require cancelling higher moments $\mathrm{tr}((K_{q,t} K_{q,t}^*)^{2m})$ ($m \ge 3$) or a direct diagonalization beyond $m = 2$.
3. **Restricted model and novelty.** Applies only to proper bipartite affine $B$-colorings with fixed-degree polynomial intercepts and near-common or low-complexity supports, not unrestricted Erdős #810. All $\ell$-adic inputs (Deligne SGA 4½, Laumon 1981, Katz 1988, Grothendieck–Ogg–Shafarevich, Deligne Weil II) are classical; the new contribution is the combination of the tame-monodromy vanishing proof (Step 3.3) and the Kloosterman-fiber Fubini Swan-conductor bound (Step 3.4) across all four polynomial-degree cases (i)–(iv).

---

## 6. Verification script

`analytic/verify_general_polynomial.py` (pure Python 3 stdlib) directly checks:
1. Exact classification of Cases (i)–(iv) and exact $(M_{w,t} M_{w,t}^*)(r, qr)$ phase reduction for non-monomial cubics, quartics, and quintics (including Case (iv) equal-degree $q^{D-1} = 1$).
2. Direct computation of $((K_{q,t} K_{q,t}^*)^2)(r_1, r_2)$ verifying eqs. (13), (17), (4), and $|\mathcal E| < 4 p$ across Cases (i)–(iv) (explicitly testing $r_1 = r_2$, $r_1 r_2 = \rho_*$, and $r_1^2 = \rho_*$ in Case (iv)).
3. Local tame monodromy verification at $r_3 = r_1$ (algebraic identity $H(t, b)$ with $c_M(0) \neq 0$, zero trivial character component in $\sum_b e_p(c b^M)$) and direct numerical verification of the Kloosterman identity $\sum_{r_3 \neq 0} e_p(h_{r_1}(r_3, a)) = e_p(g(a)) \mathrm{Kl}_2(f(a); p)$.
4. Full $p^2 \times p^2$ operator norm verification of Theorem 2 (eq. (5)) with the sharp constant $C_D$ for arbitrary complex weights $w$ and non-monomial degree-$3, 4, 5$ polynomials $\beta$.
