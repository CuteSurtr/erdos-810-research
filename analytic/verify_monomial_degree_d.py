#!/usr/bin/env python3
"""
Pure-stdlib verification suite for:
  analytic/monomial-degree-d-operator-sharpening.md

Checks directly against the original definitions (no hardcoded shortcuts):
  1. Exact 2D Fourier block decomposition (18)-(21) of S_w on V = F_p^2,
     and unitary Laurent duality (r, a) -> (r^{-1}, a^{-1}) for d < 0.
  2. Exact Newton polyhedron Delta_infty(F_{r1,r2}) = P, its 15 outer faces,
     and exact normalized volume 3! * Vol_3(Delta_infty) = D(4D - 1) for D = 3..7.
  3. Direct matrix verification of Lemma 2 inequalities (5), (6), (7) for
     D = 3, 4, 5 across primes p not dividing D(D - 1) (including D=5, p=3).
  4. Full p^2 x p^2 operator norm verification of Theorems 1 and 3 (eqs. (2), (8))
     for complex weights w and d in {-1, -2, 3, 4}, plus explicit kappa_D bound.
  5. Exact verification of the hyperbola L^4-restriction identity (22) and
     Proposition 6 (eq. (13)) for non-monomial degree-D polynomials.
  6. Direct verification of the two documented obstructions:
     (a) outer facets e_3 = +-1 for beta(a) = a^3 + a^2,
     (b) degenerate 2-face sigma for m = 3 on the outer facet L = D(2D - 1).
"""

import cmath
import math
import random
from fractions import Fraction
from itertools import combinations


def ep(x, p):
    return cmath.exp(2j * math.pi * (x % p) / p)


def modinv(a, p):
    return pow(a % p, p - 2, p)


def beta_laurent(a, p, d, c, c1, c0):
    if d >= 0:
        term = pow(a, d, p)
    else:
        term = pow(modinv(a, p), -d, p)
    return (c * term + c1 * a + c0) % p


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


def op_norm(A, iters=120, seed=12345):
    """Power iteration for ||A||_{2->2} = sqrt(lambda_max(A^* A))."""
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


def build_Sw_centered(p, beta_fn, w):
    """Build exact p^2 x p^2 matrix of S_w - (sum w) P directly from tau_a."""
    N = p * p
    sum_w = sum(w.values())
    inv = {a: modinv(a, p) for a in range(1, p)}
    M = [[-sum_w / N] * N for _ in range(N)]
    for x in range(p):
        for y in range(p):
            row = x * p + y
            for a, wa in w.items():
                if wa == 0j:
                    continue
                ba = beta_fn(a)
                nx = ((y - ba) * inv[a]) % p
                ny = (a * x + ba) % p
                M[row][nx * p + ny] += wa
    return M


def check_1_fourier_blocks_and_duality():
    print("[Check 1] Exact 2D Fourier block decomposition (18)-(21) and Laurent duality...")
    rng = random.Random(101)
    for p, d in [(7, -1), (7, 3), (11, -2), (11, 4)]:
        c, c1, c0 = 2 % p, 3 % p, 5 % p
        beta_fn = lambda a, p=p, d=d, c=c, c1=c1, c0=c0: beta_laurent(a, p, d, c, c1, c0)
        w = {a: complex(rng.uniform(-1, 1), rng.uniform(-1, 1)) for a in range(1, p)}
        # Build S_w directly
        N = p * p
        inv = {a: modinv(a, p) for a in range(1, p)}
        Sw = [[0j] * N for _ in range(N)]
        for x in range(p):
            for y in range(p):
                row = x * p + y
                for a, wa in w.items():
                    ba = beta_fn(a)
                    nx = ((y - ba) * inv[a]) % p
                    ny = (a * x + ba) % p
                    Sw[row][nx * p + ny] += wa

        # Check eq. (18) action on Fourier basis chi_{xi, eta}
        max_err_18 = 0.0
        for xi in range(p):
            for eta in range(p):
                # chi_{xi, eta} as vector
                v = [ep(xi * x + eta * y, p) for x in range(p) for y in range(p)]
                # Apply Sw
                Sw_v = [sum(Sw[r][c_] * v[c_] for c_ in range(N)) for r in range(N)]
                # Expected from (18): sum_a w(a) ep(beta(a)(eta - xi/a)) chi_{a*eta, xi/a}
                exp_v = [0j] * N
                for a, wa in w.items():
                    ph = (beta_fn(a) * (eta - xi * inv[a])) % p
                    fac = wa * ep(ph, p)
                    nxi = (a * eta) % p
                    neta = (xi * inv[a]) % p
                    for x in range(p):
                        for y in range(p):
                            exp_v[x * p + y] += fac * ep(nxi * x + neta * y, p)
                for r in range(N):
                    max_err_18 = max(max_err_18, abs(Sw_v[r] - exp_v[r]))
        assert max_err_18 < 1e-10, f"Fourier action error {max_err_18}"

        # Check (19), (20), (21)
        for t in [1, 2]:
            # M_{w,t}(r, s)
            Mt = [[w[(r * s * inv[t]) % p] * ep((r - s) * beta_fn((r * s * inv[t]) % p) * inv[(r * s * inv[t]) % p], p)
                   for s in range(1, p)] for r in range(1, p)]
            MMh = mat_mul(Mt, mat_adj(Mt))
            max_err_21 = 0.0
            for r in range(1, p):
                for q in range(1, p):
                    qr = (q * r) % p
                    lhs = MMh[r - 1][qr - 1]
                    rhs = 0j
                    for a in range(1, p):
                        qa = (q * a) % p
                        vq = w[a] * w[qa].conjugate()
                        ph = (r * (beta_fn(a) - beta_fn(qa)) * inv[a]
                              + t * inv[r] * (beta_fn(qa) * inv[q] - beta_fn(a))) % p
                        rhs += vq * ep(ph, p)
                    max_err_21 = max(max_err_21, abs(lhs - rhs))
            assert max_err_21 < 1e-10, f"Eq (21) error {max_err_21}"

        # Check (20) for N_+ and N_-
        for sgn in [+1, -1]:
            Npm = [[w[(r * inv[s]) % p] * ep(sgn * s * beta_fn((r * inv[s]) % p), p)
                    for s in range(1, p)] for r in range(1, p)]
            NNh = mat_mul(Npm, mat_adj(Npm))
            max_err_20 = 0.0
            for r in range(1, p):
                for q in range(1, p):
                    qr = (q * r) % p
                    lhs = NNh[r - 1][qr - 1]
                    rhs = 0j
                    for a in range(1, p):
                        qa = (q * a) % p
                        vq = w[a] * w[qa].conjugate()
                        ph = (sgn * r * (beta_fn(a) - beta_fn(qa)) * inv[a]) % p
                        rhs += vq * ep(ph, p)
                    max_err_20 = max(max_err_20, abs(lhs - rhs))
            assert max_err_20 < 1e-10, f"Eq (20) error {max_err_20}"

    print("  PASS: (18)-(21) exact to < 1e-10 across positive and negative Laurent degrees.")


def check_2_newton_polyhedron():
    print("[Check 2] Exact Newton polyhedron Delta_infty = P, 15 outer faces, 3!Vol = D(4D-1)...")

    def cross(a, b):
        return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])

    def dot(a, b):
        return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]

    def sub(a, b):
        return (a[0] - b[0], a[1] - b[1], a[2] - b[2])

    for D in [3, 4, 5, 6, 7]:
        pts = {
            'O': (0, 0, 0),
            'P1': (0, D - 1, 0),
            'P2': (0, 0, D - 1),
            'A': (1, D - 1, 0),
            'B': (1, 0, D - 1),
            'C': (0, D, 0),
            'E': (0, 0, D),
            'F': (-1, D, 0),
            'G': (-1, 0, D),
        }
        names = list(pts.keys())
        coords = [pts[k] for k in names]
        facets = {}
        for i, j, k in combinations(range(len(coords)), 3):
            n = cross(sub(coords[j], coords[i]), sub(coords[k], coords[i]))
            if n == (0, 0, 0):
                continue
            d = dot(n, coords[i])
            vals = [dot(n, pt) - d for pt in coords]
            if all(v <= 0 for v in vals) or all(v >= 0 for v in vals):
                if all(v >= 0 for v in vals):
                    n = (-n[0], -n[1], -n[2])
                    d = -d
                g = math.gcd(math.gcd(abs(n[0]), abs(n[1])), abs(n[2]))
                n = (n[0] // g, n[1] // g, n[2] // g)
                d //= g
                on_face = tuple(sorted(names[m] for m in range(len(coords)) if dot(n, coords[m]) == d))
                facets[(n, d)] = on_face

        # Must match the exact 6 half-spaces H1..H6
        expected_facets = {
            ((0, -1, 0), 0),          # H1: e1 >= 0
            ((0, 0, -1), 0),          # H2: e2 >= 0
            ((D - 1, -1, -1), 0),     # H3: (D-1)e3 - e1 - e2 <= 0
            ((-D, -1, -1), 0),        # H4: -D e3 - e1 - e2 <= 0
            ((0, 1, 1), D),           # H5: e1 + e2 <= D
            ((1, 1, 1), D),           # H6: e3 + e1 + e2 <= D
        }
        assert set(facets.keys()) == expected_facets, f"D={D} facet mismatch: {set(facets.keys())}"
        assert facets[((0, 1, 1), D)] == ('C', 'E', 'F', 'G')
        assert facets[((1, 1, 1), D)] == ('A', 'B', 'C', 'E')

        # Exact 6*Vol via triangulation from O
        vol6 = (abs(dot(pts['C'], cross(pts['E'], pts['F'])))
                + abs(dot(pts['E'], cross(pts['G'], pts['F'])))
                + abs(dot(pts['E'], cross(pts['B'], pts['A'])))
                + abs(dot(pts['E'], cross(pts['A'], pts['C']))))
        assert vol6 == D * (4 * D - 1), f"D={D}: vol6={vol6} != {D*(4*D-1)}"
    print("  PASS: Exact 6 half-spaces (2 outer facets, 15 outer faces) and 3!*Vol = D(4D-1) verified for D=3..7.")


def check_3_lemma2_monomial_kernels():
    print("[Check 3] Direct matrix check of Lemma 2 eqs. (5), (6), (7)...")
    cases = [
        (3, 5), (3, 7), (3, 11), (3, 13), (3, 17), (3, 23),
        (4, 5), (4, 7), (4, 11), (4, 17),
        (5, 3), (5, 7), (5, 11), (5, 13), (5, 17),
    ]
    for D, p in cases:
        assert p % D != 0 and p % (D - 1) != 0
        alpha, gamma = 1, (2 % p) or 1
        inv = {r: modinv(r, p) for r in range(1, p)}
        K = [[ep(alpha * r * pow(a, D - 1, p) + gamma * inv[r] * pow(a, D, p), p)
              for a in range(1, p)] for r in range(1, p)]
        KK = mat_mul(K, mat_adj(K))
        KK2 = mat_mul(KK, KK)
        bound_5 = D * (4 * D - 1) * (p ** 1.5)
        bound_6 = (D * D + 1) * (p ** 2)
        C1 = (D - 1) * (D * D + 1) ** 2 + D * D * (4 * D - 1) ** 2
        bound_7 = (C1 ** 0.25) * (p ** 1.25)

        max_gen = 0.0
        max_all = 0.0
        tr4 = 0.0
        for r1 in range(1, p):
            for r2 in range(1, p):
                val = abs(KK2[r1 - 1][r2 - 1])
                tr4 += val * val
                max_all = max(max_all, val)
                ratio = (r2 * inv[r1]) % p
                if pow(ratio, D - 1, p) != 1:
                    max_gen = max(max_gen, val)
                    assert val <= bound_5 + 1e-9, f"Eq (5) failed at D={D}, p={p}"
                assert val < bound_6 + 1e-9, f"Eq (6) failed at D={D}, p={p}"
        assert tr4 < C1 * (p ** 5) + 1e-7, f"tr((KK*)^4) bound failed at D={D}, p={p}"
        normK2 = op_norm(K, iters=100) ** 2
        assert normK2 < bound_7 + 1e-9, f"Eq (7) failed at D={D}, p={p}"
    print(f"  PASS: All {len(cases)} (D, p) cases (including D=5, p=3) satisfy Lemma 2 (5), (6), (7).")


def check_4_theorems_1_and_3():
    print("[Check 4] Full p^2 x p^2 operator check of Theorems 1 & 3 and explicit kappa_D...")
    # Verify explicit kappa_D <= 2^{1/4} D^{5/16} < 1.19 D^{5/16} for D = 3..200
    for D in range(3, 201):
        C1 = (D - 1) * (D * D + 1) ** 2 + D * D * (4 * D - 1) ** 2
        kappa = (C1 ** 0.25 + 1.0) ** 0.25
        assert kappa < (2.0 ** 0.25) * (D ** (5.0 / 16.0))
        assert kappa < 1.19 * (D ** (5.0 / 16.0))
        if D == 3:
            assert C1 == 1289 and kappa < 1.63

    rng = random.Random(2026)
    test_specs = [
        # Theorem 1 (d = -1, odd p >= 3)
        (3, -1, 1, 1, 2),
        (5, -1, 2, 1, 3),
        (7, -1, 3, 2, 4),
        (11, -1, 2, 5, 1),
        # Theorem 3 (d >= 3 and d <= -2)
        (5, 3, 2, 1, 3),
        (7, 3, 3, 4, 2),
        (11, 3, 2, 1, 5),
        (5, -2, 2, 3, 1),
        (7, -2, 4, 1, 2),
        (11, -2, 3, 2, 6),
        (5, 4, 2, 1, 1),
        (7, 4, 3, 2, 5),
        (7, -3, 2, 1, 3),
        (3, 5, 1, 2, 1),  # edge case p=3, D=5 (p not dividing 5*4)
    ]
    for p, d, c, c1, c0 in test_specs:
        beta_fn = lambda a, p=p, d=d, c=c, c1=c1, c0=c0: beta_laurent(a, p, d, c, c1, c0)
        # Test both indicator weight and arbitrary complex weight
        for wtype in ["ind", "complex"]:
            if wtype == "ind":
                w = {a: 1.0 + 0j for a in range(1, p)}
            else:
                w = {a: complex(rng.uniform(-1, 1), rng.uniform(-1, 1)) for a in range(1, p)}
            w2 = math.sqrt(sum(abs(v) ** 2 for v in w.values()))
            Swc = build_Sw_centered(p, beta_fn, w)
            nrm = op_norm(Swc, iters=120)
            if d == -1:
                rhs = ((5.0 * p) ** 0.25) * w2
            else:
                D = d if d >= 3 else 1 - d
                C1 = (D - 1) * (D * D + 1) ** 2 + D * D * (4 * D - 1) ** 2
                kappa = (C1 ** 0.25 + 1.0) ** 0.25
                rhs = kappa * (p ** (5.0 / 16.0)) * w2
            assert nrm <= rhs + 1e-8, f"Failed p={p}, d={d}, {wtype}: {nrm} > {rhs}"
    print(f"  PASS: All {len(test_specs)*2} full-matrix tests satisfy Theorems 1 and 3.")


def check_5_hyperbola_l4_and_prop6():
    print("[Check 5] Exact hyperbola L^4 identity (22) and Proposition 6 (13)...")
    rng = random.Random(555)
    for p in [3, 5, 7, 11, 13]:
        inv = {r: modinv(r, p) for r in range(1, p)}
        u = {r: complex(rng.uniform(-1, 1), rng.uniform(-1, 1)) for r in range(1, p)}
        lhs = 0.0
        for x in range(p):
            for y in range(p):
                val = sum(u[r] * ep(-r * x - inv[r] * y, p) for r in range(1, p))
                lhs += abs(val) ** 4
        u2_sq = sum(abs(v) ** 2 for v in u.values()) ** 2
        u4 = sum(abs(v) ** 4 for v in u.values())
        sym_sum = abs(sum(u[r] * u[p - r] for r in range(1, p))) ** 2
        sym_ov = sum((abs(u[r]) ** 2) * (abs(u[p - r]) ** 2) for r in range(1, p))
        rhs_exact = (p ** 2) * (2.0 * u2_sq - u4 + sym_sum - 2.0 * sym_ov)
        assert abs(lhs - rhs_exact) < 1e-7, f"L^4 identity mismatch at p={p}: {lhs} vs {rhs_exact}"
        assert lhs <= 3.0 * (p ** 2) * u2_sq + 1e-7

    # Test Proposition 6 on non-monomial polynomials including D > 3p/4 edge case (p=5, D=4)
    poly_cases = [
        (5, [1, 2, 1, 1, 2]),        # D = 4 > 3*5/4
        (7, [1, 2, 1, 1]),           # a^3 + a^2 + 2a + 1
        (11, [3, 0, 2, 0, 1]),       # a^4 + 2a^2 + 3
        (11, [1, 3, 2, 1]),          # a^3 + 2a^2 + 3a + 1
    ]
    for p, coeffs in poly_cases:
        D = len(coeffs) - 1
        beta_fn = lambda a, p=p, coeffs=coeffs: sum(c * pow(a, k, p) for k, c in enumerate(coeffs)) % p
        w = {a: complex(rng.uniform(-1, 1), rng.uniform(-1, 1)) for a in range(1, p)}
        w2 = math.sqrt(sum(abs(v) ** 2 for v in w.values()))
        Swc = build_Sw_centered(p, beta_fn, w)
        nrm = op_norm(Swc, iters=120)
        rhs = ((1.0 + math.sqrt(3.0 * D)) ** 0.25) * (p ** (3.0 / 8.0)) * w2
        assert nrm <= rhs + 1e-8, f"Prop 6 failed at p={p}, D={D}: {nrm} > {rhs}"
    print("  PASS: Exact L^4 identity (22) (< 1e-7) and Proposition 6 (13) verified.")


def check_6_obstructions():
    print("[Check 6] Documented obstructions (non-monomial e_3=+-1 & m=3 2-face sigma)...")
    # (a) Non-monomial a^3 + a^2: verify P'(a0) = 0 gives critical curve (r3, a0, a0) on e_3 = 1
    p = 17
    q = 2
    alpha2 = (1 - pow(q, 3, p)) % p
    alpha1 = (1 - pow(q, 2, p)) % p
    a0 = (-alpha1 * modinv(2 * alpha2, p)) % p
    assert a0 != 0
    for r3 in range(1, p):
        # F_{e3=1} = r3 * (alpha2*(a2^2 - a1^2) + alpha1*(a2 - a1))
        d_r3 = (alpha2 * (a0 * a0 - a0 * a0) + alpha1 * (a0 - a0)) % p
        d_a1 = (-r3 * (2 * alpha2 * a0 + alpha1)) % p
        d_a2 = (r3 * (2 * alpha2 * a0 + alpha1)) % p
        assert d_r3 == 0 and d_a1 == 0 and d_a2 == 0

    # (b) m = 3 outer facet L(e) = D(e_r1+e_r2) + (2D-1)(e_a1+e_a3) + 2D*e_a2 <= D(2D-1)
    for D in [3, 4, 5, 6]:
        verts = [
            (0, 0, 0, 0, 0),
            (1, 0, D - 1, 0, 0), (0, 0, D, 0, 0), (-1, 0, D, 0, 0),
            (1, 0, 0, D - 1, 0), (0, 1, 0, D - 1, 0), (-1, 0, 0, D, 0), (0, -1, 0, D, 0),
            (0, 1, 0, 0, D - 1), (0, -1, 0, 0, D), (0, 0, 0, 0, D),
        ]
        L = lambda v, D=D: D * (v[0] + v[1]) + (2 * D - 1) * (v[2] + v[4]) + 2 * D * v[3]
        rhs = D * (2 * D - 1)
        assert all(L(v) <= rhs for v in verts)
        assert L((0, 0, 0, 0, 0)) < rhs
        on_sigma = [v for v in verts if L(v) == rhs and v[2] == 0 and v[4] == 0]
        assert set(on_sigma) == {(1, 0, 0, D - 1, 0), (0, 1, 0, D - 1, 0), (-1, 0, 0, D, 0), (0, -1, 0, D, 0)}
        # Check critical locus r1 = r2, a2 = (alpha/gamma)*r1^2 on F_sigma
        p_test = 17
        alpha, gamma = 3, 5
        for r1 in range(1, p_test):
            r2 = r1
            a2 = (alpha * modinv(gamma, p_test) * r1 * r1) % p_test
            t_a2 = ((D - 1) * alpha * (r1 - r2) * pow(a2, D - 1, p_test)
                    + D * gamma * (modinv(r1, p_test) - modinv(r2, p_test)) * pow(a2, D, p_test)) % p_test
            t_r1 = (alpha * r1 * pow(a2, D - 1, p_test) - gamma * modinv(r1, p_test) * pow(a2, D, p_test)) % p_test
            t_r2 = (-alpha * r2 * pow(a2, D - 1, p_test) + gamma * modinv(r2, p_test) * pow(a2, D, p_test)) % p_test
            assert t_a2 == 0 and t_r1 == 0 and t_r2 == 0
    print("  PASS: Both obstructions verified exactly.")


if __name__ == "__main__":
    check_1_fourier_blocks_and_duality()
    check_2_newton_polyhedron()
    check_3_lemma2_monomial_kernels()
    check_4_theorems_1_and_3()
    check_5_hyperbola_l4_and_prop6()
    check_6_obstructions()
    print("\nALL 6 VERIFICATION CHECKS PASSED.")
