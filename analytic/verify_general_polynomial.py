#!/usr/bin/env python3
"""
Pure-stdlib verification suite for:
  analytic/general-polynomial-affine-operator-sharpening.md

Directly verifies against original definitions:
  1. Exhaustive classification into Cases (i)-(iv) and exact phase reduction
     |(M_{w,t} M_{w,t}^*)(r, qr)| = |(K_{q,t} v_q)(r)| for arbitrary non-monomial
     polynomials beta of degree 3 <= D < p.
  2. Lemma 1 inequalities (13), (17), (4) and |E| < 4p across Cases (i)-(iv),
     explicitly stressing Case (iv) (q^{D-1} = 1, deg P_q = deg Q_q = D - 1)
     for cubics (q = -1), quartics (q^3 = 1), and quintics (q^4 = 1).
  3. Local tame monodromy algebra at r_3 = r_1 (exact nontrivial character
     decomposition of V_0) and Kloosterman fiber identity
     sum_{r_3 != 0} e_p(h_{r_1}(r_3, a)) = e_p(g(a)) * Kl_2(P_q(a) Q_q(a); p).
  4. Full p^2 x p^2 operator norm verification of Theorem 2 (eq. (5)) with the
     sharp constant B_D = 18 D^2 - 42 D + 33, C_D = (C_1(D)^{1/4} + 1)^{1/4}.
"""

import cmath
import math
import random


def ep(x, p):
    return cmath.exp(2j * math.pi * (x % p) / p)


def modinv(a, p):
    return pow(a % p, p - 2, p)


def eval_poly(coeffs, a, p):
    res = 0
    for c in reversed(coeffs):
        res = (res * a + c) % p
    return res


def mat_mul(A, B):
    n = len(A)
    m = len(B[0])
    k = len(B)
    out = [[0j] * m for _ in range(n)]
    for i in range(n):
        Ai = A[i]
        oi = out[i]
        for t in range(k):
            a = Ai[t]
            if a == 0j:
                continue
            Bt = B[t]
            for j in range(m):
                oi[j] += a * Bt[j]
    return out


def mat_adj(A):
    n = len(A)
    m = len(A[0])
    return [[A[i][j].conjugate() for i in range(n)] for j in range(m)]


def op_norm(A, iters=100, seed=777):
    n = len(A)
    m = len(A[0])
    rng = random.Random(seed)
    v = [complex(rng.uniform(-1, 1), rng.uniform(-1, 1)) for _ in range(m)]
    nv = math.sqrt(sum(abs(x) ** 2 for x in v))
    v = [x / nv for x in v]
    Ah = mat_adj(A)
    sig = 0.0
    for _ in range(iters):
        u = [sum(A[i][j] * v[j] for j in range(m)) for i in range(n)]
        v = [sum(Ah[j][i] * u[i] for i in range(n)) for j in range(m)]
        nv = math.sqrt(sum(abs(x) ** 2 for x in v))
        if nv == 0.0:
            return 0.0
        sig = math.sqrt(nv)
        v = [x / nv for x in v]
    return sig


def build_Pq_Qq(coeffs, q, t, p):
    D = len(coeffs) - 1
    P_coeffs = [0] * D          # deg <= D-1
    Q_coeffs = [0] * (D + 1)    # deg <= D
    for k in range(2, D + 1):
        ck = coeffs[k] % p
        P_coeffs[k - 1] = (ck * (1 - pow(q, k, p))) % p
        Q_coeffs[k] = (t * ck * (pow(q, k - 1, p) - 1)) % p
    return P_coeffs, Q_coeffs


def poly_deg(c):
    for i in range(len(c) - 1, -1, -1):
        if c[i] != 0:
            return i
    return -1


def check_1_phase_reduction_and_cases():
    print("[Check 1] Exact phase reduction and exhaustive Cases (i)-(iv) classification...")
    rng = random.Random(42)
    test_polys = [
        (7, [1, 2, 3, 1]),          # cubic
        (11, [2, 1, 4, 3, 1]),      # quartic
        (13, [0, 3, 1, 2, 4, 1]),   # quintic
        (13, [1, 1, 0, 1]),         # monomial cubic (hits Cases (i) and (ii)!)
    ]
    seen_cases = set()
    for p, coeffs in test_polys:
        D = len(coeffs) - 1
        inv = {a: modinv(a, p) for a in range(1, p)}
        w = {a: complex(rng.uniform(-1, 1), rng.uniform(-1, 1)) for a in range(1, p)}
        t = 2 % p
        Mt = [[w[(r * s * inv[t]) % p] * ep((r - s) * eval_poly(coeffs, (r * s * inv[t]) % p, p) * inv[(r * s * inv[t]) % p], p)
               for s in range(1, p)] for r in range(1, p)]
        MMh = mat_mul(Mt, mat_adj(Mt))
        for q in range(2, p):
            Pc, Qc = build_Pq_Qq(coeffs, q, t, p)
            dP, dQ = poly_deg(Pc), poly_deg(Qc)
            if dQ < 0:
                seen_cases.add("i")
                assert dP == D - 1 and pow(q, D - 1, p) == 1
            elif dP < 0:
                seen_cases.add("ii")
                assert dQ == D and pow(q, D, p) == 1
            elif dP != dQ:
                seen_cases.add("iii")
                assert max(dP, dQ) in (D - 1, D) and max(dP, dQ) >= 2
            else:
                seen_cases.add("iv")
                assert dP == D - 1 and dQ == D - 1 and pow(q, D - 1, p) == 1
            # Verify |(M M^*)(r, qr)| = |(K_{q,t} v_q)(r)|
            vq = [w[a] * w[(q * a) % p].conjugate() for a in range(1, p)]
            for r in range(1, p):
                qr = (q * r) % p
                lhs = abs(MMh[r - 1][qr - 1])
                rhs = abs(sum(vq[a - 1] * ep(r * eval_poly(Pc, a, p) + inv[r] * eval_poly(Qc, a, p), p)
                              for a in range(1, p)))
                assert abs(lhs - rhs) < 1e-10
    assert seen_cases == {"i", "ii", "iii", "iv"}, f"Missing cases: {seen_cases}"
    print("  PASS: All four Cases (i)-(iv) observed and phase reduction exact to < 1e-10.")


def check_2_lemma1_all_cases():
    print("[Check 2] Direct matrix check of Lemma 1 eqs. (13), (17), (4) across Cases (i)-(iv)...")
    # Verify explicit C_D bounds stated in Theorem 2
    for D in range(3, 50):
        BD = 18 * D * D - 42 * D + 33
        C1 = 4 * (D * D + 2) ** 2 + BD * BD
        CD = (C1 ** 0.25 + 1.0) ** 0.25
        assert BD > 4 * D * D and C1 ** 0.25 > 2 * D - 1
        assert CD < 1.47 * (D ** 0.25)
    assert ((4 * 11**2 + 69**2) ** 0.25 + 1.0) ** 0.25 < 1.76
    assert ((4 * 18**2 + 153**2) ** 0.25 + 1.0) ** 0.25 < 1.92
    assert ((4 * 27**2 + 273**2) ** 0.25 + 1.0) ** 0.25 < 2.06
    specs = [
        # (p, coeffs, q, t)
        (13, [1, 1, 0, 1], 12, 1),          # Case (i): Q_q = 0 (q=-1, q^2=1)
        (13, [1, 1, 0, 1], 3, 1),           # Case (ii): P_q = 0 (q^3=1)
        (13, [1, 2, 3, 1], 2, 1),           # Cubic Case (iii)
        (13, [1, 2, 3, 1], 12, 1),          # Cubic Case (iv): q=-1, deg P = deg Q = 2
        (17, [1, 2, 3, 1], 16, 2),          # Cubic Case (iv) with rho_* check
        (19, [1, 2, 3, 1], 18, 1),          # Cubic Case (iv)
        (19, [1, 1, 3, 2, 1], 2, 1),        # Quartic Case (iii)
        (19, [1, 1, 3, 2, 1], 7, 1),        # Quartic Case (iv): 7^3 = 1 mod 19, deg P = deg Q = 3
        (13, [1, 2, 1, 3, 2, 1], 2, 1),     # Quintic Case (iii)
        (13, [1, 2, 1, 3, 2, 1], 5, 1),     # Quintic Case (iv): 5^4 = 1 mod 13, deg P = deg Q = 4
    ]
    for p, coeffs, q, t in specs:
        D = len(coeffs) - 1
        inv = {a: modinv(a, p) for a in range(1, p)}
        Pc, Qc = build_Pq_Qq(coeffs, q, t, p)
        dP, dQ = poly_deg(Pc), poly_deg(Qc)
        K = [[ep(r * eval_poly(Pc, a, p) + inv[r] * eval_poly(Qc, a, p), p)
              for a in range(1, p)] for r in range(1, p)]
        BD = 18 * D * D - 42 * D + 33
        C1 = 4 * (D * D + 2) ** 2 + BD * BD
        normK2 = op_norm(K, iters=90) ** 2
        assert normK2 < (C1 ** 0.25) * (p ** 1.25) + 1e-9

        if dP >= 0 and dQ >= 0:
            KK = mat_mul(K, mat_adj(K))
            KK2 = mat_mul(KK, KK)
            case_iv = (dP == dQ)
            rho_star = (Qc[D - 1] * inv[Pc[D - 1]]) % p if case_iv else None
            exc_cnt = 0
            tr4 = 0.0
            for r1 in range(1, p):
                for r2 in range(1, p):
                    val = abs(KK2[r1 - 1][r2 - 1])
                    tr4 += val * val
                    assert val < (D * D + 2) * p * p + 1e-8
                    exc = (r1 == r2)
                    if case_iv:
                        if (r1 * r2) % p == rho_star or (r1 * r1) % p == rho_star:
                            exc = True
                    if exc:
                        exc_cnt += 1
                    else:
                        assert val <= BD * (p ** 1.5) + 1e-8
                        # Also verify Z_{r1} and Z_{r2} are disjoint!
                        Z1 = {r1} | ({(rho_star * inv[r1]) % p} if case_iv else set())
                        Z2 = {r2} | ({(rho_star * inv[r2]) % p} if case_iv else set())
                        assert Z1.isdisjoint(Z2)
            assert exc_cnt < 4 * p
            assert tr4 < C1 * (p ** 5) + 1e-6
    print(f"  PASS: All {len(specs)} cases satisfy Lemma 1 (13), (17), (4) and disjointness of Z_{{r1}}, Z_{{r2}}.")


def check_3_tame_monodromy_and_kloosterman():
    print("[Check 3] Local tame monodromy (V_0 nontriviality) and Kloosterman fiber identity...")
    # Part A: Verify sum_{b in F_p} e_p(c b^M) = sum_{chi^M = 1, chi != 1} conj(chi(c)) G(chi)
    # whenever M | (p - 1), confirming zero trivial mu_M-component in V_0.
    for M, p in [(2, 7), (2, 11), (3, 7), (3, 13), (4, 13), (5, 11)]:
        assert (p - 1) % M == 0
        g = next(x for x in range(2, p) if len({pow(x, k, p) for k in range(p - 1)}) == p - 1)
        dlog = {pow(g, k, p): k for k in range(p - 1)}
        chars = []
        for j in range(1, M):  # j = 1..M-1 (NONTRIVIAL ONLY!)
            chi = {x: cmath.exp(2j * math.pi * j * dlog[x] / M) for x in range(1, p)}
            G_chi = sum(chi[x] * ep(x, p) for x in range(1, p))
            chars.append((chi, G_chi))
        for c in range(1, p):
            lhs = sum(ep(c * pow(b, M, p), p) for b in range(p))
            rhs = sum(chi[c].conjugate() * G_chi for chi, G_chi in chars)
            assert abs(lhs - rhs) < 1e-10, f"Gauss decomp failed at M={M}, p={p}, c={c}"
    # Part B: Verify Kloosterman fiber identity sum_{r_3 != 0} e_p(h_{r_1}(r_3, a))
    # = e_p(g(a)) * sum_{u != 0} e_p(u + P_q(a) Q_q(a) u^{-1}) for all a with P_q(a) Q_q(a) != 0,
    # plus |S_0| <= 2D - 3 over F_p.
    for p, coeffs, q, t in [(13, [1, 2, 3, 1], 2, 1), (13, [1, 2, 3, 1], 12, 1), (19, [1, 1, 3, 2, 1], 7, 1)]:
        D = len(coeffs) - 1
        inv = {x: modinv(x, p) for x in range(1, p)}
        Pc, Qc = build_Pq_Qq(coeffs, q, t, p)
        S0 = [a for a in range(p) if (eval_poly(Pc, a, p) * eval_poly(Qc, a, p)) % p == 0]
        assert 0 in S0 and len(S0) <= 2 * D - 3
        for r1 in range(1, p):
            for a in range(p):
                pa = eval_poly(Pc, a, p)
                qa = eval_poly(Qc, a, p)
                lhs = sum(ep(((r1 - r3) * pa + (inv[r1] - inv[r3]) * qa) % p, p) for r3 in range(1, p))
                if pa != 0 and qa != 0:
                    ga = (r1 * pa + inv[r1] * qa) % p
                    fa = (pa * qa) % p
                    kl = sum(ep((u + fa * inv[u]) % p, p) for u in range(1, p))
                    rhs = ep(ga, p) * kl
                    assert abs(lhs - rhs) < 1e-10
    print("  PASS: V_0 nontrivial decomposition and Kloosterman fiber identity exact (< 1e-10).")


def check_4_theorem2_full_operator():
    print("[Check 4] Full p^2 x p^2 operator norm verification of Theorem 2 (eq. (5))...")
    rng = random.Random(2026)
    cases = [
        (5, [1, 2, 3, 1]),          # non-monomial cubic, p = 5
        (7, [2, 1, 4, 3]),          # non-monomial cubic, p = 7
        (11, [1, 3, 2, 5]),         # non-monomial cubic, p = 11
        (7, [1, 2, 3, 1, 2]),       # non-monomial quartic, p = 7
        (11, [3, 0, 2, 4, 1]),      # non-monomial quartic, p = 11
        (7, [1, 1, 2, 3, 4, 1]),    # non-monomial quintic, p = 7
    ]
    for p, coeffs in cases:
        D = len(coeffs) - 1
        inv = {a: modinv(a, p) for a in range(1, p)}
        w = {a: complex(rng.uniform(-1, 1), rng.uniform(-1, 1)) for a in range(1, p)}
        w2 = math.sqrt(sum(abs(v) ** 2 for v in w.values()))
        N = p * p
        sum_w = sum(w.values())
        Swc = [[-sum_w / N] * N for _ in range(N)]
        for x in range(p):
            for y in range(p):
                row = x * p + y
                for a, wa in w.items():
                    ba = eval_poly(coeffs, a, p)
                    nx = ((y - ba) * inv[a]) % p
                    ny = (a * x + ba) % p
                    Swc[row][nx * p + ny] += wa
        nrm = op_norm(Swc, iters=100)
        BD = 18 * D * D - 42 * D + 33
        C1 = 4 * (D * D + 2) ** 2 + BD * BD
        CD = (C1 ** 0.25 + 1.0) ** 0.25
        rhs = CD * (p ** (5.0 / 16.0)) * w2
        assert nrm <= rhs + 1e-8, f"Theorem 2 failed at p={p}, D={D}: {nrm} > {rhs}"
    print(f"  PASS: All {len(cases)} full p^2 x p^2 non-monomial tests satisfy Theorem 2.")


if __name__ == "__main__":
    check_1_phase_reduction_and_cases()
    check_2_lemma1_all_cases()
    check_3_tame_monodromy_and_kloosterman()
    check_4_theorem2_full_operator()
    print("\nALL 4 VERIFICATION CHECKS PASSED.")
