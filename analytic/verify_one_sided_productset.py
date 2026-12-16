#!/usr/bin/env python3
"""
Pure-stdlib verification suite for:
  analytic/one-sided-productset-bohr-quadratic.md

Directly checks against original definitions:
  1. Lemma 6: 0 <= phi_{E, tau0} <= 1, exact support tau0 * E * E^{-1},
     mean mu(phi) = |E|/(p-1), and exact multiplicative Wiener norm W_x(phi) = 1
     for arbitrary random sets E, cubed sets B'_3, intervals, and Bohr sets.
  2. Theorem 1 (eq. (4)): brute-force computation of T_phi^{(bullet)}(X, Y, Z)
     from original rational maps (K, G, kappa) for both bullet in {G, kappa},
     p in {11, 17, 23}, verifying the explicit error 14 * W_x(phi) * p^{3/8} sqrt(|X||Y||Z|).
  3. Theorems 2 and 3: explicit reconstruction of nondegenerate 3-color C_4
     bipartite edges (x, y) = (h/a^2 - a, h/a) with colors in S (Theorem 2) or
     potentials in S (Theorem 3) for arbitrary non-subgroup B', intervals I,
     and rank-2 Bohr sets t*B(Gamma, eta).
  4. Corollaries 4 and 5: interval containment S <= I and |B'| >= L/4 for all
     L mod 4, Bohr-set containment S <= t*B(Gamma, eta), pigeonhole density
     bound |B(Gamma, eta/4)| >= (p-1)/ceil(4/eta)^r, and numerical constants.
"""

import cmath
import math
import random


def modinv(a, p):
    return pow(a % p, p - 2, p)


def primitive_root(p):
    for g in range(2, p):
        if len({pow(g, k, p) for k in range(p - 1)}) == p - 1:
            return g
    raise RuntimeError(f"No primitive root for p={p}")


def admissible_Q(p):
    return {q for q in range(1, p)
            if q not in (1, p - 1)
            and (q * q + 1) % p != 0
            and (q * q + q + 1) % p != 0}


def K_map(u, v, p):
    num = (u * v * (u + v)) % p
    den = (u * u + v * v) % p
    return (num * modinv(den, p)) % p


def G_map(u, v, p):
    num = (-(u * u + u * v + v * v) * (u * u + v * v)) % p
    den = (u * v * (u + v)) % p
    return (num * modinv(den, p)) % p


def kappa_map(u, v, p):
    num = (-(u * u + v * v)) % p
    den = (u * v * (u + v) * (u * u + u * v + v * v)) % p
    return (num * modinv(den, p)) % p


def build_bump(E, tau0, p):
    """Build phi_{E, tau0}(x) = (1/|E|) #{(y,z) in E x E : tau0 * y / z = x}."""
    inv = {x: modinv(x, p) for x in range(1, p)}
    counts = {x: 0 for x in range(1, p)}
    for y in E:
        for z in E:
            x = (tau0 * y * inv[z]) % p
            counts[x] += 1
    m = len(E)
    return {x: counts[x] / m for x in range(1, p)}


def mult_wiener_norm(phi, p):
    g = primitive_root(p)
    dlog = {pow(g, k, p): k for k in range(p - 1)}
    total = 0.0
    for j in range(p - 1):
        # chi_j(x) = exp(2 pi i j dlog(x) / (p-1))
        hat = sum(cmath.exp(-2j * math.pi * j * dlog[x] / (p - 1)) * phi[x] for x in range(1, p))
        total += abs(hat)
    return total / (p - 1)


def ratio4(B, t, p):
    inv = {x: modinv(x, p) for x in range(1, p)}
    r2 = {(x * inv[y]) % p for x in B for y in B}
    return {(t * a * b) % p for a in r2 for b in r2}


def torus_dist(theta):
    frac = theta - math.floor(theta)
    return min(frac, 1.0 - frac)


def bohr_set(p, char_exps, eta, dlog):
    """B(Gamma, eta) where Gamma = {chi_j : j in char_exps}."""
    out = set()
    for x in range(1, p):
        k = dlog[x]
        if all(torus_dist((j * k) / (p - 1)) <= eta + 1e-12 for j in char_exps):
            out.add(x)
    return out


def verify_c4_bipartite(a, b, c, u, v, k, p):
    """Verify (a,u), (a,v), (b,k), (c,k) form a nondegenerate 3-color C_4 in (1)."""
    assert len({a, b, c}) == 3, "Colors not distinct"
    def edge(col, pot):
        inv_c = modinv(col, p)
        x = (pot * inv_c * inv_c - col) % p
        y = (pot * inv_c) % p
        # Check y = col * x + col^2 and col * y = pot
        assert y == (col * x + col * col) % p
        assert (col * y) % p == pot % p
        return (x, y)

    e_au = edge(a, u)
    e_av = edge(a, v)
    e_bk = edge(b, k)
    e_ck = edge(c, k)
    x1, y1 = e_au
    x2, y2 = e_av
    assert x1 != x2 and y1 != y2, "Degenerate rectangle"
    # Cross edges must be (x1, y2) and (x2, y1) (in some order)
    assert {e_bk, e_ck} == {(x1, y2), (x2, y1)}, (
        f"Cross edges mismatch: {(e_bk, e_ck)} vs {((x1, y2), (x2, y1))}"
    )


def check_1_lemma6_bump():
    print("[Check 1] Lemma 6: exact range, support, mean, and W_x(phi_{E, tau0}) = 1...")
    rng = random.Random(101)
    for p in (11, 17, 23, 29):
        g = primitive_root(p)
        dlog = {pow(g, k, p): k for k in range(p - 1)}
        inv = {x: modinv(x, p) for x in range(1, p)}
        test_sets = [
            set(rng.sample(range(1, p), max(1, (p - 1) // 3))),
            set(rng.sample(range(1, p), max(1, (p - 1) // 2))),
            {pow(g, j, p) for j in range(max(1, (p - 1) // 4))},  # interval
            bohr_set(p, [1, 3], 0.2, dlog),                       # rank-2 Bohr set
        ]
        # Also include cubed set B'_3
        B = test_sets[0]
        B3 = {pow(b, 3, p) for b in B}
        assert len(B3) * 3 >= len(B)
        test_sets.append(B3)

        for E in test_sets:
            tau0 = rng.randrange(1, p)
            phi = build_bump(E, tau0, p)
            supp_expected = {(tau0 * y * inv[z]) % p for y in E for z in E}
            supp_actual = {x for x, val in phi.items() if val > 0}
            assert supp_actual == supp_expected
            assert all(0.0 <= val <= 1.0 + 1e-12 for val in phi.values())
            assert abs(phi[tau0] - 1.0) < 1e-12
            mu = sum(phi.values()) / (p - 1)
            assert abs(mu - len(E) / (p - 1)) < 1e-12
            wx = mult_wiener_norm(phi, p)
            assert abs(wx - 1.0) < 1e-10, f"W_x != 1: got {wx}"
    print("  PASS: Lemma 6 exact (W_x = 1 to < 1e-10 across random, cubed, interval, and Bohr sets).")


def check_2_theorem1_counting():
    print("[Check 2] Theorem 1: brute-force check of eq. (4) for (K, G) and (K, kappa)...")
    rng = random.Random(202)
    max_ratio = 0.0
    for p in (11, 17, 23):
        Q = admissible_Q(p)
        inv = {x: modinv(x, p) for x in range(1, p)}
        for trial in range(4):
            X = set(rng.sample(range(1, p), rng.randrange(3, p)))
            Y = set(rng.sample(range(1, p), rng.randrange(3, p)))
            Z = set(rng.sample(range(1, p), rng.randrange(3, p)))
            if trial < 2:
                E = set(rng.sample(range(1, p), rng.randrange(2, p - 1)))
                phi = build_bump(E, rng.randrange(1, p), p)
            else:
                # Arbitrary complex-valued function phi!
                phi = {x: complex(rng.uniform(-1, 1), rng.uniform(-1, 1)) for x in range(1, p)}
            mu = sum(phi.values()) / (p - 1)
            wx = mult_wiener_norm(phi, p)
            main = (len(Q) * mu / ((p - 1) ** 2)) * len(X) * len(Y) * len(Z)
            err_cap = 14.0 * wx * (p ** 0.375) * math.sqrt(len(X) * len(Y) * len(Z))
            for name, fmap in (("G", G_map), ("kappa", kappa_map)):
                T_val = 0j
                for u in X:
                    for v in Y:
                        if (v * inv[u]) % p in Q:
                            if K_map(u, v, p) in Z:
                                T_val += phi[fmap(u, v, p)]
                diff = abs(T_val - main)
                assert diff <= err_cap + 1e-9, f"Thm 1 failed at p={p}, {name}: {diff} > {err_cap}"
                if err_cap > 0:
                    max_ratio = max(max_ratio, diff / err_cap)
    print(f"  PASS: Theorem 1 verified for p=11,17,23 (both G and kappa; max err/bound = {max_ratio:.4f}).")


def check_3_reconstructions_theorems_2_3():
    print("[Check 3] Theorems 2 & 3: explicit nondegenerate 3-color C_4 reconstructions...")
    rng = random.Random(303)
    p = 53
    Q = admissible_Q(p)
    g = primitive_root(p)
    dlog = {pow(g, k, p): k for k in range(p - 1)}
    inv = {x: modinv(x, p) for x in range(1, p)}

    # Three non-subgroup seed sets B': arbitrary random set, interval seed, rank-2 Bohr seed
    seeds = [
        ("random_non_subgroup", set(rng.sample(range(1, p), 18))),
        ("interval_seed", {pow(g, j, p) for j in range(14)}),
        ("bohr_seed", bohr_set(p, [1, 5], 0.32, dlog)),
    ]
    total_pal_c4 = 0
    total_pot_c4 = 0

    for label, Bp in seeds:
        t = rng.randrange(1, p)
        S = ratio4(Bp, t, p)
        # --- Palette side (Theorem 2): take H = arbitrary set containing a shift lam*Bp ---
        lam = rng.randrange(1, p)
        H0 = {(lam * b) % p for b in Bp}
        Bp3 = {pow(b, 3, p) for b in Bp}
        # Map each value in t^3 * Bp3 * Bp3^{-1} to a representative a = t * b1 / b2
        cube_rep = {}
        for b1 in Bp:
            for b2 in Bp:
                a = (t * b1 * inv[b2]) % p
                cube_rep[pow(a, 3, p)] = a
        cnt_pal = 0
        for u in H0:
            for v in H0:
                if (v * inv[u]) % p in Q:
                    k = K_map(u, v, p)
                    if k in H0:
                        gval = G_map(u, v, p)
                        if gval in cube_rep:
                            a = cube_rep[gval]
                            b = (a * k * inv[v]) % p
                            c = (a * k * inv[u]) % p
                            assert a in S and b in S and c in S
                            verify_c4_bipartite(a, b, c, u, v, k, p)
                            cnt_pal += 1
        assert cnt_pal > 0, f"No palette C_4 found for {label}"
        total_pal_c4 += cnt_pal

        # --- Potential side (Theorem 3): take A^{-1} containing mu*Bp ---
        mu = rng.randrange(1, p)
        A0_inv = {(mu * b) % p for b in Bp}
        A = {inv[x] for x in A0_inv}
        k1_supp = {(t * b1 * inv[b2]) % p for b1 in Bp for b2 in Bp}
        cnt_pot = 0
        for s in A0_inv:
            for tp in A0_inv:
                if (tp * inv[s]) % p in Q:
                    w = K_map(s, tp, p)
                    if w in A0_inv:
                        k1 = kappa_map(s, tp, p)
                        if k1 in k1_supp:
                            a = inv[w]
                            b = inv[s]
                            c = inv[tp]
                            u = (k1 * tp * inv[w]) % p
                            v = (k1 * s * inv[w]) % p
                            assert a in A and b in A and c in A
                            assert k1 in S and u in S and v in S
                            verify_c4_bipartite(a, b, c, u, v, k1, p)
                            cnt_pot += 1
        assert cnt_pot > 0, f"No potential C_4 found for {label}"
        total_pot_c4 += cnt_pot

    print(f"  PASS: Verified {total_pal_c4} palette-side and {total_pot_c4} potential-side nondegenerate 3-color C_4s in S.")


def check_4_corollaries_intervals_bohr_and_constants():
    print("[Check 4] Corollaries 4 & 5: interval/Bohr containments, density bounds, and constants...")
    # Numerical constants in Theorems 2-3 and Corollaries 4-5
    assert (252 ** (2 / 3)) + 1.0 < 41.0
    assert (288 ** (1 / 3)) < 7.0
    assert (84 ** (2 / 3)) < 20.0
    assert (96 ** (1 / 3)) < 5.0
    assert 41.0 * (4 ** (5 / 3)) < 414.0
    assert 7.0 * (4 ** (4 / 3)) < 45.0
    assert 20.0 * (4 ** (5 / 3)) < 202.0
    assert 5.0 * (4 ** (4 / 3)) < 32.0

    # Corollary 4: test ALL L in [1, p-1] (all residue classes mod 4) for p = 17, 29
    for p in (17, 29):
        g = primitive_root(p)
        for L0 in (0, 3, p - 4):
            for L in range(1, p):
                I = {pow(g, (L0 + j) % (p - 1), p) for j in range(L)}
                m0 = (L - 1) // 4
                Bp = {pow(g, j, p) for j in range(m0 + 1)}
                t = pow(g, (L0 + 2 * m0) % (p - 1), p)
                assert len(Bp) * 4 >= L, f"|B'| < L/4 at p={p}, L={L}"
                S = ratio4(Bp, t, p)
                assert S.issubset(I), f"S not subset of I at p={p}, L0={L0}, L={L}"

    # Corollary 5: test rank 1, 2, 3 Bohr sets across several radii eta
    for p in (19, 29, 41):
        g = primitive_root(p)
        dlog = {pow(g, k, p): k for k in range(p - 1)}
        for char_exps in ([1], [1, 3], [2, 5, 7]):
            r = len(char_exps)
            for eta in (0.45, 0.3, 0.2, 0.12):
                K = math.ceil(4.0 / eta)
                t = pow(g, 3, p)
                B_full = bohr_set(p, char_exps, eta, dlog)
                tB_full = {(t * x) % p for x in B_full}
                Bp = bohr_set(p, char_exps, eta / 4.0, dlog)
                assert len(Bp) * (K ** r) >= (p - 1), (
                    f"Pigeonhole bound failed: |B'|={len(Bp)}, (p-1)/K^r={(p-1)/(K**r)}"
                )
                S = ratio4(Bp, t, p)
                assert S.issubset(tB_full), f"Bohr S not subset of tB at p={p}, r={r}, eta={eta}"

    print("  PASS: All Corollary 4 interval and Corollary 5 Bohr containments, densities, and constants verified.")


if __name__ == "__main__":
    check_1_lemma6_bump()
    check_2_theorem1_counting()
    check_3_reconstructions_theorems_2_3()
    check_4_corollaries_intervals_bohr_and_constants()
    print("\nALL 4 VERIFICATION CHECKS PASSED.")
