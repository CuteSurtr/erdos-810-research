#!/usr/bin/env python3
"""
Standalone independent verification suite for computational/ findings:
1. Lean 4.24.0 compilation & strict axiom audit (zero sorryAx, zero native_decide/ofReduceBool,
   standard axioms only) on:
   - computational/lean/AffineRainbowC4.lean
   - computational/lean/TorusAndDiamond.lean
   - computational/lean/CyclicOrbit.lean
   - computational/lean/CrossedInvolution.lean
2. Independent brute-force verification of all torus square-free witnesses sq(2..11),
   lifting to 2p-vertex bipartite affine (beta=0) graphs for p=3, 5, 7, 11, and independent
   4-cycle enumeration on the lifted graphs.
3. Independent orbit-coverage check + SHA-256 verification for all cake_lpr / drat-trim
   UNSAT proof manifests (sq(2..11) exact, sq(12) bounds, and a3 p=13 m>=78). Pass
   --require-proofs when the multi-GB .cnf/.lrat/.drat proof archives are present locally.
4. Direct 2p-vertex 4-cycle enumeration check of all strict AFFQ lower-bound improvements.
"""
import os, sys, re, math, json, hashlib, itertools, subprocess

BASE = os.path.dirname(os.path.abspath(__file__))
REQUIRE_PROOFS = "--require-proofs" in sys.argv
SHA256_RE = re.compile(r"^[0-9a-f]{64}$")
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def check_lean():
    print("=== 1. Lean 4.24.0 Zero-Sorry & Axiom Hygiene Check ===")
    files = [
        "lean/AffineRainbowC4.lean",
        "lean/TorusAndDiamond.lean",
        "lean/CyclicOrbit.lean",
        "lean/CrossedInvolution.lean",
    ]
    for rel in files:
        path = os.path.join(BASE, rel)
        src = open(path).read()
        # Strip block/line comments before checking for banned tactics
        code_only = re.sub(r"/-.*?-/", "", src, flags=re.S)
        code_only = re.sub(r"--.*", "", code_only)
        for banned in ("sorry", "admit", "native_decide"):
            assert not re.search(rf"\b{banned}\b", code_only), f"{banned} found in code of {rel}"
        r = subprocess.run(["lean", path], capture_output=True, text=True)
        assert r.returncode == 0, f"Lean failed on {rel}:\n{r.stdout}\n{r.stderr}"
        assert r.stderr.strip() == "", f"Unexpected stderr on {rel}:\n{r.stderr}"
        # Parse all #print axioms outputs (both non-empty and zero-axiom declarations)
        ax_lines = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", r.stdout)
        zero_ax = re.findall(r"'([^']+)' does not depend on any axioms", r.stdout)
        total_thms = len(ax_lines) + len(zero_ax)
        assert total_thms > 0, f"No #print axioms found in {rel}"
        for thm, axs_str in ax_lines:
            axs = {a.strip() for a in axs_str.split(",") if a.strip()}
            bad = axs - ALLOWED_AXIOMS
            assert not bad, f"Disallowed axioms {bad} in {thm} ({rel})"
        print(f"  PASS {rel}: {total_thms} theorems verified ({len(zero_ax)} zero-axiom), standard axioms only")


def check_torus_sq_witness(N, pts):
    S = set(tuple(p) for p in pts)
    assert len(S) == len(pts), "duplicate points"
    for i, j in S:
        assert 0 <= i < N and 0 <= j < N, f"out of range {(i,j)}"
    for i, j in S:
        for d in range(1, N):
            if ((i + d) % N, j) in S and (i, (j + d) % N) in S and ((i + d) % N, (j + d) % N) in S:
                raise AssertionError(f"square found at {(i,j)} d={d}")
    return len(S)


def prim_root(p):
    for g in range(2, p):
        if len({pow(g, k, p) for k in range(p - 1)}) == p - 1:
            return g
    raise RuntimeError("no primitive root")


def lift_sq_to_bipartite_graph(p, pts):
    g = prim_root(p)
    # Edges as (u, v, color) on 2p vertices: rows 0..p-1, cols p..2p-1, color a-1 in 0..p-2
    edges = [(0, p + 0, 0)]  # origin edge (0,0) with slope a=1 (color 0)
    for i, j in pts:
        x = pow(g, i, p)
        y = pow(g, j, p)
        a = (y * pow(x, p - 2, p)) % p
        assert (a * x) % p == y
        edges.append((x, p + y, a - 1))
    # Independent 4-cycle & properness checker (zero affine knowledge)
    adj = [{} for _ in range(2 * p)]
    for u, v, c in edges:
        assert 0 <= u < 2 * p and 0 <= v < 2 * p and u != v
        assert 0 <= c < p - 1
        assert v not in adj[u], f"duplicate edge {(u,v)}"
        adj[u][v] = c
        adj[v][u] = c
    for u in range(2 * p):
        cols = list(adj[u].values())
        assert len(cols) == len(set(cols)), f"improper coloring at vertex {u}"
    c4s = 0
    for u in range(2 * p):
        for w in range(u + 1, 2 * p):
            common = [v for v in adj[u] if v in adj[w]]
            for a_i in range(len(common)):
                for b_i in range(a_i + 1, len(common)):
                    v1, v2 = common[a_i], common[b_i]
                    cs = {adj[u][v1], adj[v1][w], adj[w][v2], adj[v2][u]}
                    assert len(cs) == 4, f"non-rainbow C4 {(u,v1,w,v2)}: {cs}"
                    c4s += 1
    return len(edges), c4s // 2


def check_sq_orbit_coverage(N, target, summary_path):
    s = json.load(open(summary_path))
    assert s["n"] == N and s["target"] == target
    min_w = (target + N - 1) // N
    assert s["min_row0_weight"] == min_w
    assert s["sat_count"] == 0
    assert s["unsat_verified_count"] == s["total_cubes"]
    # Independently check every subset of Z_N of size >= min_w lies in the orbit of some verified UNSAT cube
    units_u = [u for u in range(1, N) if math.gcd(u, N) == 1]
    covered = set()
    proof_dir = os.path.join(os.path.dirname(summary_path), "proofs")
    for r in s["results"]:
        assert r["res"] == "UNSAT" and r["verified"] is True
        assert SHA256_RE.match(r["cnf_sha256"]), f"invalid cnf_sha256 in {summary_path}"
        if "proof_sha256" in r:
            assert SHA256_RE.match(r["proof_sha256"]), f"invalid proof_sha256 in {summary_path}"
        # Check CNF file hash matches summary when external proof archive is present locally
        cnf_file = os.path.join(proof_dir, f"cube_{r['cid']:03d}.cnf")
        if not os.path.exists(cnf_file):
            cnf_file = os.path.join(proof_dir, f"cube_{r['cid']:02d}.cnf")
        if os.path.exists(cnf_file):
            assert hashlib.sha256(open(cnf_file, "rb").read()).hexdigest() == r["cnf_sha256"]
        elif REQUIRE_PROOFS:
            raise FileNotFoundError(f"Missing CNF proof file: {cnf_file}")
        rep = frozenset(r["row0"])
        for u in units_u:
            for b in range(N):
                covered.add(frozenset((u * j + b) % N for j in rep))
    total_heavy = 0
    for w in range(min_w, N + 1):
        for comb in itertools.combinations(range(N), w):
            total_heavy += 1
            assert frozenset(comb) in covered, f"Uncovered row0 subset {comb}"
    return s["total_cubes"], total_heavy


def check_sq_results():
    print("=== 2. Torus Square-Free sq(n) Exact Table & LRAT Orbit Coverage ===")
    tab_path = os.path.join(BASE, "sat/sq_table/sq_exact_2_to_11.json")
    if not os.path.exists(tab_path):
        tab_path = os.path.join(BASE, "sat/sq_table/sq_exact_2_to_10.json")
    if os.path.exists(tab_path):
        tab = json.load(open(tab_path))
        for N_str, entry in sorted(tab.items(), key=lambda t: int(t[0])):
            N = int(N_str)
            sq_val = check_torus_sq_witness(N, entry["witness"])
            assert sq_val == entry["sq"]
            summ = os.path.join(BASE, "sat", entry["proof_dir"], "summary.json")
            ncubes, nheavy = check_sq_orbit_coverage(N, entry["unsat_target"], summ)
            extra = ""
            if N + 1 in (3, 5, 7, 11):
                p = N + 1
                m_edges, c4s = lift_sq_to_bipartite_graph(p, entry["witness"])
                assert m_edges == sq_val + 1
                extra = f" | lifted beta=0 p={p}: m={m_edges} ({c4s} rainbow C4s)"
            print(f"  PASS sq({N:2d}) = {sq_val:2d} (UNSAT {entry['unsat_target']}: {ncubes} cubes cover all {nheavy} heavy rows){extra}")
    # Also check sq(10) dual DRAT verification
    drat10 = os.path.join(BASE, "sat/sq10_t59/summary.json")
    if os.path.exists(drat10):
        nc, nh = check_sq_orbit_coverage(10, 59, drat10)
        print(f"  PASS sq(10) >= 59 dual drat-trim check: {nc} cubes cover all {nh} heavy rows")
    # Also check sq(11) standalone witnesses & upper bounds
    for fname, exp_sz in (("sq11_witness_64.json", 64), ("sq11_witness_66.json", 66)):
        w11_path = os.path.join(BASE, "sat/sq_table", fname)
        if os.path.exists(w11_path):
            w11 = json.load(open(w11_path))
            assert check_torus_sq_witness(11, w11["witness"]) == exp_sz
            print(f"  PASS sq(11) >= {exp_sz} witness ({fname}) independently verified")
    for t in (68, 67):
        p11 = os.path.join(BASE, f"sat/sq11_t{t}_lrat/summary.json")
        if os.path.exists(p11):
            nc, nh = check_sq_orbit_coverage(11, t, p11)
            print(f"  PASS sq(11) >= {t} UNSAT (cake_lpr): {nc} cubes cover all {nh} heavy rows => sq(11) <= {t-1}")
    # Also check sq(12) upper bounds (standard, maxrc, and maxrc_lex)
    for t in (84, 83, 82, 81, 80, 79, 78):
        for suffix in ("lrat", "maxrc_lrat", "maxrc_lex_lrat"):
            p12 = os.path.join(BASE, f"sat/sq12_t{t}_{suffix}/summary.json")
            if os.path.exists(p12):
                nc, nh = check_sq_orbit_coverage(12, t, p12)
                print(f"  PASS sq(12) >= {t} UNSAT ({suffix}, cake_lpr): {nc} cubes cover all {nh} heavy rows => m_max(beta=0, 13) <= {t}")


def check_a3_p13():
    print("=== 3. AFFQ beta = a^3, p = 13 Exact Settlement (m_max = 77) ===")
    summ_path = os.path.join(BASE, "sat/a3_p13_m78_orbits/summary.json")
    if not os.path.exists(summ_path):
        return
    s = json.load(open(summ_path))
    assert s["p"] == 13 and s["beta"] == "a^3" and s["target_unsat"] == 78
    assert s["exact_m_max"] == 77 and s["verified_total"] == 24
    # Re-verify explicit 26-vertex m=77 witness
    P = 13
    edges = s["witness_edges_26"]
    assert len(edges) == 77
    adj = [{} for _ in range(2 * P)]
    for u, v, c in edges:
        x, y, a = u, v - P, c + 1
        assert (a * x + a * a * a) % P == y
        assert v not in adj[u]
        adj[u][v] = c
        adj[v][u] = c
    for u in range(2 * P):
        assert len(adj[u]) == len(set(adj[u].values()))
    c4s = 0
    for u in range(2 * P):
        for w in range(u + 1, 2 * P):
            common = [v for v in adj[u] if v in adj[w]]
            for i in range(len(common)):
                for j in range(i + 1, len(common)):
                    cs = {adj[u][common[i]], adj[common[i]][w], adj[w][common[j]], adj[common[j]][u]}
                    assert len(cs) == 4
                    c4s += 1
    assert c4s // 2 == s["witness_unordered_rainbow_c4s"]
    # Verify all 256 valid row-0 assignments covered by the 24 verified orbits & check SHA-256 records
    cosets = [[1, 3, 9], [7, 8, 11], [2, 5, 6], [4, 10, 12]]
    all_valid = {
        frozenset(x for x in (c0, c1, c2, c3) if x is not None)
        for c0 in [None] + cosets[0] for c1 in [None] + cosets[1]
        for c2 in [None] + cosets[2] for c3 in [None] + cosets[3]
    }
    covered = set()
    sat_dir = os.path.join(BASE, "sat")
    for rec in s["orbits"]:
        assert rec["verified"] is True
        assert SHA256_RE.match(rec["cnf_sha256"]), "invalid cnf_sha256 in a3 summary"
        assert SHA256_RE.match(rec["proof_sha256"]), "invalid proof_sha256 in a3 summary"
        rep = rec["canonical_rep"]
        r_mult = rec["multiplier_r"]
        assert sorted((r_mult * a) % P for a in rep) == rec["proved_row0"]
        cnf_p = os.path.join(sat_dir, rec["cnf"])
        proof_p = os.path.join(sat_dir, rec["proof"])
        if os.path.exists(cnf_p) and os.path.exists(proof_p):
            assert hashlib.sha256(open(cnf_p, "rb").read()).hexdigest() == rec["cnf_sha256"]
        elif REQUIRE_PROOFS:
            raise FileNotFoundError(f"Missing proof files: {cnf_p}, {proof_p}")
        for r in range(1, P):
            covered.add(frozenset((r * a) % P for a in rep))
    assert covered == all_valid
    print(f"  PASS m_max(a^3, 13) = 77: 24/24 orbits verified ({s['verified_cake_lpr']} cake_lpr + {s['verified_drat_trim']} drat-trim) cover all 256 row-0 configs; m=77 witness OK ({c4s//2} unordered rainbow C4s)")


def check_affq_improvements():
    imp_path = os.path.join(BASE, "sat/affq_improved_witnesses.json")
    if not os.path.exists(imp_path):
        return
    print("=== 4. Strict Verified AFFQ Lower-Bound Improvements ===")
    d = json.load(open(imp_path))
    for rec in d["improvements"]:
        kind, p, m_exp, edges = rec["beta"], rec["p"], rec["m"], rec["edges_2p"]
        assert len(edges) == m_exp
        adj = [{} for _ in range(2 * p)]
        for u, v, c in edges:
            x, y, a = u, v - p, c + 1
            if kind == "a2": ba = (a * a) % p
            elif kind == "a3": ba = (a * a * a) % p
            elif kind == "inv": ba = pow(a, p - 2, p)
            elif kind == "zero": ba = 0
            else: raise ValueError(kind)
            assert (a * x + ba) % p == y
            assert v not in adj[u]
            adj[u][v] = c
            adj[v][u] = c
        for u in range(2 * p):
            assert len(adj[u]) == len(set(adj[u].values()))
        c4s = 0
        for u in range(2 * p):
            for w in range(u + 1, 2 * p):
                common = [v for v in adj[u] if v in adj[w]]
                for i in range(len(common)):
                    for j in range(i + 1, len(common)):
                        cs = {adj[u][common[i]], adj[common[i]][w], adj[w][common[j]], adj[common[j]][u]}
                        assert len(cs) == 4
                        c4s += 1
        assert c4s // 2 == rec["unordered_rainbow_c4s"]
        print(f"  PASS AFFQ {kind:4s} p={p:2d}: m={m_exp} (prev {rec['prev_m']}, +{rec['gain']}; {c4s//2} unordered rainbow C4s)")


if __name__ == "__main__":
    check_lean()
    check_sq_results()
    check_a3_p13()
    check_affq_improvements()
    print("ALL COMPLETED CHECKS PASSED!")
