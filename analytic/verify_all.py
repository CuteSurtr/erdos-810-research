#!/usr/bin/env python3
"""
Independent numerical & exact-algebraic sanity verification for all three
analytic findings in analytic/:
  1. quadratic-affine-operator-sharpening.md
  2. oscillatory-operator-l2-and-higher-degree.md
  3. cyclic-orbit-arbitrary-slopes-and-cosets.md

Uses only the Python 3 standard library.
"""
import cmath
import math
import random

TWO_PI = 2.0 * math.pi


def ep(z, p):
    return cmath.exp(1j * TWO_PI * (z % p) / p)


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def mat_mul(A, B):
    m, k = len(A), len(A[0])
    n = len(B[0])
    C = [[0j] * n for _ in range(m)]
    for i in range(m):
        Ai = A[i]
        Ci = C[i]
        for t in range(k):
            a = Ai[t]
            if a != 0:
                Bt = B[t]
                for j in range(n):
                    Ci[j] += a * Bt[j]
    return C


def mat_adj(A):
    m, n = len(A), len(A[0])
    return [[A[i][j].conjugate() for i in range(m)] for j in range(n)]


def spectral_norm(A, iters=250, restarts=5, seed=42):
    """Power iteration on A^* A for operator 2->2 norm."""
    m, n = len(A), len(A[0])
    rng = random.Random(seed)
    best = 0.0
    for _ in range(restarts):
        v = [complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(n)]
        nm = math.sqrt(sum(abs(x) ** 2 for x in v))
        v = [x / nm for x in v]
        est = 0.0
        for _ in range(iters):
            w = [sum(A[i][j] * v[j] for j in range(n)) for i in range(m)]
            wnm = math.sqrt(sum(abs(x) ** 2 for x in w))
            est = wnm
            if wnm < 1e-15:
                break
            u = [x / wnm for x in w]
            v_new = [sum(A[i][j].conjugate() * u[i] for i in range(m)) for j in range(n)]
            vnm = math.sqrt(sum(abs(x) ** 2 for x in v_new))
            if vnm < 1e-15:
                break
            v = [x / vnm for x in v_new]
        if est > best:
            best = est
    return best


def frob_sq(A):
    return sum(abs(x) ** 2 for row in A for x in row)


# =====================================================================
# TEST SUITE 1: quadratic-affine-operator-sharpening.md
# =====================================================================
def test_finding_1():
    print("=== SUITE 1: Quadratic Affine Operator Sharpening ===")

    # 1a. Exact identity K K^* = p I - J + G_p (c2/p) D U D and ||K|| <= 2 sqrt(p)
    for p in [3, 5, 7, 11, 13, 17, 19, 23]:
        Gp = sum(ep(u * u, p) for u in range(p))
        assert abs(abs(Gp) - math.sqrt(p)) < 1e-11
        inv4 = pow(4, p - 2, p)
        inv3 = pow(3, p - 2, p) if p > 3 else None

        test_pairs = [(1, 1), (2 % p or 1, 3 % p or 1), (p - 1, (p - 2) or 1)]
        for c1, c2 in test_pairs:
            c1 %= p
            c2 %= p
            if c1 == 0 or c2 == 0:
                continue
            n = p - 1
            K = [[ep((c1 * r * a + c2 * pow(r, p - 2, p) * a * a) % p, p)
                  for a in range(1, p)] for r in range(1, p)]
            KKs = mat_mul(K, mat_adj(K))

            gamma = (c1 * c1 * inv4 * pow(c2, p - 2, p)) % p
            leg_c2 = legendre(c2, p)
            max_err = 0.0
            for i, r in enumerate(range(1, p)):
                for j, rp in enumerate(range(1, p)):
                    u_val = legendre(rp - r, p) * ep((gamma * (r * r * rp - r * rp * rp)) % p, p)
                    rhs = (p if i == j else 0) - 1 + Gp * leg_c2 * legendre(r, p) * legendre(rp, p) * u_val
                    max_err = max(max_err, abs(KKs[i][j] - rhs))
            assert max_err < 1e-10, f"KK^* identity failed at p={p}, err={max_err}"

            if p > 3:
                # Verify U_tilde = W T W^* and ||T|| <= 3 sqrt(p)
                a3 = (gamma * inv3) % p
                f = [legendre(h, p) * ep((a3 * h * h * h) % p, p) for h in range(p)]
                max_fhat = max(abs(sum(f[h] * ep((-xi * h) % p, p) for h in range(p))) for xi in range(p))
                assert max_fhat <= 3.0 * math.sqrt(p) + 1e-10
                # Check U_tilde = W T W^* entrywise
                for r in range(p):
                    for rp in range(p):
                        lhs = legendre(rp - r, p) * ep((gamma * (r * r * rp - r * rp * rp)) % p, p)
                        rhs = ep((a3 * r * r * r) % p, p) * f[(rp - r) % p] * ep((-a3 * rp * rp * rp) % p, p)
                        assert abs(lhs - rhs) < 1e-11
                # Check pure additive Weil fallback identity for p > 5
                if p > 5:
                    for xi in range(p):
                        s_leg = sum(legendre(h, p) * ep((a3 * h ** 3 - xi * h) % p, p) for h in range(p))
                        s_add = (sum(ep((a3 * t ** 6 - xi * t ** 2) % p, p) for t in range(p))
                                 - sum(ep((a3 * h ** 3 - xi * h) % p, p) for h in range(p)))
                        assert abs(s_leg - s_add) < 1e-10

            nmK = spectral_norm(K)
            assert nmK <= 2.0 * math.sqrt(p) + 1e-9, f"||K||={nmK} > 2*sqrt({p})"
    print("  [PASS] Lemma 1: Exact KK^* identity, circulant factorization, and ||K|| <= 2*sqrt(p) for p=3..23.")

    # 1b. Theorem 2: ||S_w - (sum w) P|| <= (5p)^{1/4} ||w||_2 on full p^2 space and Fourier blocks
    rng = random.Random(101)
    for p in [3, 5, 7, 11, 13, 17]:
        c2, c1, c0 = 2 % p or 1, 3 % p, 4 % p
        beta = lambda a, c2=c2, c1=c1, c0=c0, p=p: (c2 * a * a + c1 * a + c0) % p
        # Test 3 weight profiles: indicator of random subset, arbitrary complex weights, sparse 2-element support
        weight_cases = []
        A = rng.sample(range(1, p), max(1, (p - 1) // 2))
        weight_cases.append({a: (1.0 + 0j if a in A else 0j) for a in range(1, p)})
        weight_cases.append({a: complex(rng.gauss(0, 1), rng.gauss(0, 1)) for a in range(1, p)})
        weight_cases.append({a: (complex(1, -2) if a == 1 else (complex(-0.5, 1.5) if a == p - 1 else 0j))
                             for a in range(1, p)})

        for w in weight_cases:
            w2 = math.sqrt(sum(abs(v) ** 2 for v in w.values()))
            bound = (5.0 * p) ** 0.25 * w2
            # Check all nonzero product blocks t and axis blocks N1, N2
            max_blk = 0.0
            for t in range(1, p):
                tinv = pow(t, p - 2, p)
                M = []
                for r in range(1, p):
                    row = []
                    for s in range(1, p):
                        a = (r * s * tinv) % p
                        ph = ((r - s) * beta(a) * pow(a, p - 2, p)) % p
                        row.append(w[a] * ep(ph, p))
                    M.append(row)
                # Verify tr((M M^*)^2) <= 5 p ||w||_2^4
                MMs = mat_mul(M, mat_adj(M))
                tr4 = frob_sq(MMs)
                assert tr4 <= 5.0 * p * (w2 ** 4) + 1e-8, f"tr4={tr4} > 5p||w||^4 at p={p}, t={t}"
                nm = spectral_norm(M)
                max_blk = max(max_blk, nm)
            # Axis blocks N1, N2
            N1 = [[w[(r * pow(s, p - 2, p)) % p] * ep((-s * beta((r * pow(s, p - 2, p)) % p)) % p, p)
                   for r in range(1, p)] for s in range(1, p)]
            N2 = [[w[(r * pow(s, p - 2, p)) % p] * ep((s * beta((r * pow(s, p - 2, p)) % p)) % p, p)
                   for s in range(1, p)] for r in range(1, p)]
            for N in (N1, N2):
                tr4_N = frob_sq(mat_mul(N, mat_adj(N)))
                assert tr4_N <= 3.0 * p * (w2 ** 4) + 1e-8
                max_blk = max(max_blk, spectral_norm(N))
            assert max_blk <= bound + 1e-8, f"Block norm {max_blk} > {bound} at p={p}"

            # For small p <= 7, also verify the full p^2 x p^2 matrix S_w - (sum w) P directly
            # AND check exact entrywise Fourier block-diagonalization!
            if p <= 7:
                N2_sz = p * p
                sumw = sum(w.values())
                Full = [[-sumw / N2_sz for _ in range(N2_sz)] for _ in range(N2_sz)]
                for x in range(p):
                    for y in range(p):
                        idx = x * p + y
                        for a in range(1, p):
                            ba = beta(a)
                            nx = ((y - ba) * pow(a, p - 2, p)) % p
                            ny = (a * x + ba) % p
                            Full[idx][nx * p + ny] += w[a]
                # Exact 2D unitary Fourier transform check
                F2 = [[ep((-xi * x - eta * y) % p, p) / p
                       for x in range(p) for y in range(p)]
                      for xi in range(p) for eta in range(p)]
                Fhat = mat_mul(mat_mul(F2, Full), mat_adj(F2))
                # Verify (0,0) row/col vanish and every entry matches M_{w,t}, N1, N2
                for xi1 in range(p):
                    for eta1 in range(p):
                        i1 = xi1 * p + eta1
                        for xi2 in range(p):
                            for eta2 in range(p):
                                i2 = xi2 * p + eta2
                                expected = 0j
                                if xi1 == 0 and eta1 == 0:
                                    expected = 0j
                                elif xi1 != 0 and eta1 != 0:
                                    t1 = (xi1 * eta1) % p
                                    if xi2 != 0 and eta2 != 0 and (xi2 * eta2) % p == t1:
                                        a = (xi1 * xi2 * pow(t1, p - 2, p)) % p
                                        ph = ((xi1 - xi2) * beta(a) * pow(a, p - 2, p)) % p
                                        expected = w[a] * ep(ph, p)
                                elif xi1 == 0 and eta1 != 0 and xi2 != 0 and eta2 == 0:
                                    a = (xi2 * pow(eta1, p - 2, p)) % p
                                    expected = w[a] * ep((-eta1 * beta(a)) % p, p)
                                elif xi1 != 0 and eta1 == 0 and xi2 == 0 and eta2 != 0:
                                    a = (xi1 * pow(eta2, p - 2, p)) % p
                                    expected = w[a] * ep((eta2 * beta(a)) % p, p)
                                assert abs(Fhat[i1][i2] - expected) < 1e-10, \
                                    f"2D Fourier block mismatch at p={p}, ({xi1},{eta1}),({xi2},{eta2}): " \
                                    f"got {Fhat[i1][i2]} vs {expected}"
                nm_full = spectral_norm(Full)
                assert nm_full <= max_blk + 1e-6 and nm_full >= max_blk - 1e-3, \
                    f"Full norm {nm_full} vs block max {max_blk} at p={p}"
                assert nm_full <= bound + 1e-8
    print("  [PASS] Theorem 2: Exact Fourier block decomposition, tr((M M^*)^2) <= 5p||w||_2^4, "
          "axis tr <= 3p||w||_2^4, and ||S_w - (sum w)P|| <= (5p)^{1/4}||w||_2 for p=3..17.")


# =====================================================================
# TEST SUITE 2: oscillatory-operator-l2-and-higher-degree.md
# =====================================================================
def test_finding_2():
    print("=== SUITE 2: Oscillatory Operator L2-Weight & Higher-Degree Phase ===")
    rng = random.Random(202)
    for p in [3, 5, 7, 11, 13, 17]:
        for k in range(2, min(p, 6)):
            s = rng.randrange(1, p)
            psi = {a: rng.randrange(0, p) for a in range(1, p)}
            w_cases = [
                {a: complex(rng.gauss(0, 1), rng.gauss(0, 1)) for a in range(1, p)},
                {a: (1.0 + 0j if a <= max(1, (p - 1) // 3) else 0j) for a in range(1, p)},
            ]
            for w in w_cases:
                w2 = math.sqrt(sum(abs(v) ** 2 for v in w.values()))
                # Build physical-space matrix C_{s,w}^{(k,psi)}
                C = [[0j] * p for _ in range(p)]
                for x in range(p):
                    for a in range(1, p):
                        y = (a * x + a * a) % p
                        ph = (s * pow(a, k, p) * x + psi[a]) % p
                        C[x][y] += w[a] * ep(ph, p)
                # Build Fourier-space matrix A from eq. (5)
                F = [[ep((-xi * x) % p, p) / math.sqrt(p) for x in range(p)] for xi in range(p)]
                Finv = mat_adj(F)
                FCF = mat_mul(mat_mul(F, C), Finv)

                A = [[0j] * p for _ in range(p)]
                for xi in range(p):
                    for a in range(1, p):
                        tw = w[a] * ep((psi[a] - s * pow(a, k + 1, p)) % p, p)
                        eta = (xi * pow(a, p - 2, p) - s * pow(a, k - 1, p)) % p
                        A[xi][eta] += tw * ep((a * xi) % p, p)

                max_err = max(abs(FCF[i][j] - A[i][j]) for i in range(p) for j in range(p))
                assert max_err < 1e-10, f"Fourier conjugation eq (5) failed at p={p}, k={k}: {max_err}"

                # Verify A A^* = sum_q B_q and tr((B_q B_q^*)^2) <= k p ||u_q||_2^4 for nondeg q
                AAs = mat_mul(A, mat_adj(A))
                sum_Bq = [[0j] * p for _ in range(p)]
                for q in range(1, p):
                    Bq = [[0j] * p for _ in range(p)]
                    uq_sq = 0.0
                    for a in range(1, p):
                        qa = (q * a) % p
                        tw_a = w[a] * ep((psi[a] - s * pow(a, k + 1, p)) % p, p)
                        tw_qa = w[qa] * ep((psi[qa] - s * pow(qa, k + 1, p)) % p, p)
                        uq_a = tw_a * tw_qa.conjugate() * ep((s * q * q * (1 - pow(q, k - 1, p)) * pow(a, k + 1, p)) % p, p)
                        uq_sq += abs(uq_a) ** 2
                        for xi in range(p):
                            eta = (q * xi + s * q * (pow(q, k - 1, p) - 1) * pow(a, k, p)) % p
                            Bq[xi][eta] += uq_a * ep(((1 - q * q) * a * xi) % p, p)
                    for i in range(p):
                        for j in range(p):
                            sum_Bq[i][j] += Bq[i][j]
                    if q != p - 1 and pow(q, k - 1, p) != 1:
                        tr4_Bq = frob_sq(mat_mul(Bq, mat_adj(Bq)))
                        assert tr4_Bq <= k * p * (uq_sq ** 2) + 1e-7, \
                            f"tr4(B_q)={tr4_Bq} > {k*p*uq_sq**2} at p={p}, k={k}, q={q}"
                err_sum = max(abs(AAs[i][j] - sum_Bq[i][j]) for i in range(p) for j in range(p))
                assert err_sum < 1e-9, f"A A^* = sum B_q failed at p={p}, k={k}: {err_sum}"

                nmC = spectral_norm(C)
                bound = math.sqrt(k + (k * p) ** 0.25 * math.sqrt(p - 2)) * w2
                assert nmC <= bound + 1e-8, f"||C||={nmC} > {bound} at p={p}, k={k}"
                if k == 2:
                    assert nmC <= 2.0 * (p ** 0.375) * w2 + 1e-8
    print("  [PASS] Theorem 1 & Corollary 2: Exact Fourier conjugation, A A^* = sum B_q, "
          "tr((B_q B_q^*)^2) <= k p ||u_q||_2^4, and norm bounds for p=3..17, k=2..5.")


# =====================================================================
# TEST SUITE 3: cyclic-orbit-arbitrary-slopes-and-cosets.md
# =====================================================================
def is_cyclic_c4_rainbow(n, D, g):
    """Exact check of C4-rainbowness of Gamma(n, D, g) via closed 4-walks through 0."""
    # Build adjacency with colours on Z_n
    adj = [{} for _ in range(n)]
    for i in range(n):
        for d in D:
            j = (i + d) % n
            col = (i + g[d]) % n
            adj[i][j] = col
            adj[j][i] = col
    # Check all 4-cycles through 0
    for v1, c01 in adj[0].items():
        for v2, c12 in adj[v1].items():
            if v2 == 0:
                continue
            for v3, c23 in adj[v2].items():
                if v3 == 0 or v3 == v1:
                    continue
                if v3 in adj[0]:
                    c30 = adj[0][v3]
                    if len({c01, c12, c23, c30}) < 4:
                        return False
    return True


def test_finding_3():
    print("=== SUITE 3: Cyclic Orbit Arbitrary Slopes & Coset Rules ===")

    # 3a. Verify Lemma 3 (injectivity of g and g - id) on all valid small cyclic colourings
    for n in [6, 7, 8, 9, 10, 11, 12]:
        H = (n + 1) // 2 - 1
        # Test random D, g
        rng = random.Random(300 + n)
        for _ in range(200):
            sz = rng.randint(2, H)
            D = sorted(rng.sample(range(1, H + 1), sz))
            g = {d: rng.randrange(0, n) for d in D}
            if is_cyclic_c4_rainbow(n, D, g):
                assert len({g[d] % n for d in D}) == len(D)
                assert len({(g[d] - d) % n for d in D}) == len(D)
    print("  [PASS] Lemma 3: Injectivity of g and g - id verified on random C4-rainbow cyclic graphs (n=6..12).")

    # 3b. Verify Lemma 4 and Theorem 2 (Step 1 explicit 4-cycle witness + character-sum lower bound)
    primes = [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 61, 67, 73, 89, 97]
    witness_checks = 0
    even_checks = 0
    odd_checks = 0
    for p in primes:
        # Find primitive root
        prim = None
        for cand in range(2, p):
            if len({pow(cand, e, p) for e in range(1, p)}) == p - 1:
                prim = cand
                break
        # Test every divisor r of p - 1 with r >= 2 and |K| = (p-1)/r >= 2
        for r in range(2, p - 1):
            if (p - 1) % r != 0:
                continue
            k_ord = (p - 1) // r
            if k_ord < 2:
                continue
            K = {pow(prim, r * j, p) for j in range(k_ord)}
            c = pow(prim, 1, p)  # nontrivial coset shift
            cK = {(c * x) % p for x in K}
            D = sorted(x for x in range(1, (p - 1) // 2 + 1) if (x in cK) or ((p - x) in cK))
            is_odd = (k_ord % 2 == 1)
            assert len(D) == (k_ord if is_odd else k_ord // 2)

            inv2 = (p + 1) // 2
            b_list = [inv2] if not is_odd else [b for b in range(2, p) if b != 1]
            if len(b_list) > 15:
                b_list = [inv2] + random.Random(p * 100 + r).sample([b for b in range(2, p) if b != inv2], 14)

            for b in b_list:
                c0 = 3 % p
                # Construct the K-invariant colouring g from Lemma 4
                g = {}
                for d in D:
                    if d in cK:
                        g[d] = (b * d + c0) % p
                    else:
                        g[d] = ((1 - b) * d + c0) % p

                # Verify eq. (5) for EVERY edge {x, y} with y - x in cK
                if p <= 23:
                    for x in range(p):
                        for diff in cK:
                            y = (x + diff) % p
                            if diff <= (p - 1) // 2:
                                col = (x + g[diff]) % p
                            else:
                                col = (y + g[p - diff]) % p
                            assert col == ((1 - b) * x + b * y + c0) % p

                # Count solutions N to eq. (6)
                sols = [x for x in K if x != 1 and ((b * x + 1 - b) % p in K) and (((1 - b) * x + b) % p in K)]
                N = len(sols)

                # Verify explicit lower bound in Theorem 2!
                if b != inv2:
                    lb_sharp = p / (r ** 3) - (2 * r ** 3 - 3 * r ** 2 + 1) / (r ** 3) * math.sqrt(p) - 1.0 - 3.0 / r
                    lb = p / (r ** 3) - 2.0 * math.sqrt(p) - 1.0 - 3.0 / r
                    assert N >= lb_sharp - 1e-9, f"N={N} < lb_sharp={lb_sharp} at p={p}, r={r}, b={b}"
                    assert lb_sharp >= lb - 1e-12
                    odd_checks += 1
                else:
                    lb = p / (r ** 2) - math.sqrt(p) - 1.0 - 2.0 / r
                    assert N >= lb - 1e-9, f"N={N} < lb={lb} at p={p}, r={r}, b=1/2"
                    even_checks += 1

                # Whenever N > 0, explicitly verify our constructed 4-cycle is a genuine non-rainbow C4 in Gamma(p, D, g)!
                if N > 0:
                    x = sols[0]
                    d1 = (c * x) % p
                    d3 = c
                    d2 = ((1 - b) * d1 + b * d3) % p
                    d4 = (b * d1 + (1 - b) * d3) % p
                    v0, v1, v2, v3 = 0, d1, (d1 - d2) % p, d4
                    assert len({v0, v1, v2, v3}) == 4
                    # Check each of the 4 edges is in Gamma(p, D, g) and compute its colour directly from (D, g)
                    def edge_col(u, v):
                        diff = (v - u) % p
                        if diff <= (p - 1) // 2:
                            assert diff in g
                            return (u + g[diff]) % p
                        else:
                            d_rev = p - diff
                            assert d_rev in g
                            return (v + g[d_rev]) % p

                    c01 = edge_col(v0, v1)
                    c12 = edge_col(v1, v2)
                    c23 = edge_col(v2, v3)
                    c30 = edge_col(v3, v0)
                    assert c01 == c23, f"Opposite edges did not collide: {c01} != {c23}"
                    witness_checks += 1
                    if p <= 23:
                        assert not is_cyclic_c4_rainbow(p, D, g)

    # Also verify Theorem 2 numerical consistency with paper/main.tex line 585 (r=4 at p=61 has |K|=15)
    # and exact r=4 cutoffs (sharper: p >= 6784, simplified: p >= 16608).
    assert 15 <= 60 * ((2 * math.sqrt(61) + 2.5) / 61.0) ** (1 / 3)
    assert 6783 <= 81 * math.sqrt(6783) + 112 and 6784 > 81 * math.sqrt(6784) + 112
    assert 16607 <= 128 * math.sqrt(16607) + 112 and 16608 > 128 * math.sqrt(16608) + 112
    print(f"  [PASS] Lemma 4 & Theorem 2: Verified {odd_checks} odd-slope bounds, {even_checks} b=1/2 bounds, "
          f"and {witness_checks} explicit non-rainbow 4-cycle witnesses across primes p=5..97.")


if __name__ == "__main__":
    test_finding_1()
    test_finding_2()
    test_finding_3()
    print("\nALL SANITY CHECKS PASSED.")
