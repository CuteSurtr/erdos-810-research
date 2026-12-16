#!/usr/bin/env python3
"""
Assemble and independently verify the complete 24-orbit proof of:
  m_max(beta = a^3, p = 13) = 77
Combining:
  1. Explicit m = 77 witness (from AFFQ certs.json, independently checked as a 26-vertex
     simple proper rainbow-C4 bipartite graph on y = a*x + a^3 mod 13).
  2. Complete 24/24 canonical row-0 orbits under the Lean-proved order-12 affine symmetry
     (x, y) -> (r^2 x, r^3 y), a -> r a (AffineConfig.symmetry_preserves_valid in AffineRainbowC4.lean):
     - Checks that all 256 valid row-0 incidence assignments are covered by the 24 orbits.
     - Records the exact verified proof (cake_lpr LRAT or drat-trim DRAT), exact clause-set
       match, explicit multiplier r in F_13^* mapping the canonical rep to the proved cube,
       and exact CNF/proof SHA-256 hashes for every one of the 24 orbits.
"""
import os, sys, re, json, hashlib
SAT_DIR = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, SAT_DIR)
from solve_a3_p13_m78 import build_base, P, TARGET
from solve_a3_orbits_lrat import canonical_orbits, units_for_row0, OUT_DIR

def check_graph_26(edges):
    """Independent 26-vertex graph checker (zero affine knowledge)."""
    adj = [{} for _ in range(2 * P)]
    for u, v, c in edges:
        assert 0 <= u < 2 * P and 0 <= v < 2 * P and u != v
        assert 0 <= c < P - 1
        assert v not in adj[u], f"duplicate edge {(u,v)}"
        adj[u][v] = c
        adj[v][u] = c
    for u in range(2 * P):
        cols = list(adj[u].values())
        assert len(cols) == len(set(cols)), f"improper coloring at {u}"
    c4s = 0
    for u in range(2 * P):
        for w in range(u + 1, 2 * P):
            common = [v for v in adj[u] if v in adj[w]]
            for i in range(len(common)):
                for j in range(i + 1, len(common)):
                    v1, v2 = common[i], common[j]
                    cs = {adj[u][v1], adj[v1][w], adj[w][v2], adj[v2][u]}
                    assert len(cs) == 4, f"non-rainbow C4 {(u,v1,w,v2)}: {cs}"
                    c4s += 1
    return len(edges), c4s // 2

def main():
    B, through, W, nvars, base_clauses = build_base()
    orbits = canonical_orbits()

    # 1. Verify complete coverage of all 256 valid row-0 assignments
    cosets = [[1, 3, 9], [7, 8, 11], [2, 5, 6], [4, 10, 12]]
    all_valid = {
        frozenset(x for x in (c0, c1, c2, c3) if x is not None)
        for c0 in [None] + cosets[0] for c1 in [None] + cosets[1]
        for c2 in [None] + cosets[2] for c3 in [None] + cosets[3]
    }
    assert len(all_valid) == 256
    covered = set()
    for rep, osz in orbits:
        orb = {frozenset((r * a) % P for a in rep) for r in range(1, P)}
        assert len(orb) == osz
        covered.update(orb)
    assert covered == all_valid, f"Missing {len(all_valid - covered)} row0 assignments!"

    # 2. Load drat-trim verified cubes from prior run
    drat_log_path = sys.argv[1] if len(sys.argv) > 1 else ""
    drat_by_rep = {}
    if os.path.exists(drat_log_path):
        log = open(drat_log_path).read()
        for m in re.finditer(r"cube (\d+) \((.+)\): UNSAT solve=([\d.]+)s drat_ok=True \(([\d.]+)s\)", log):
            cid = int(m.group(1))
            desc = m.group(2)
            R = frozenset() if desc == "row0_empty" else frozenset([1] + [int(x) for x in re.findall(r"a=(\d+)", desc)])
            drat_by_rep[R] = {
                "cube_id": cid,
                "row0": sorted(R),
                "cnf": f"a3_p13_m78/proofs/cube_{cid:02d}.cnf",
                "proof": f"a3_p13_m78/proofs/cube_{cid:02d}.drat",
                "solver": "kissat",
                "checker": "drat-trim",
                "solve_secs": float(m.group(3)),
                "check_secs": float(m.group(4)),
            }

    # 3. Check each of the 24 canonical orbits
    records = []
    lrat_ok = 0
    drat_ok = 0
    either_ok = 0
    for oid, (rep, osz) in enumerate(orbits):
        done_path = os.path.join(OUT_DIR, "done", f"orb_{oid:02d}.json")
        if os.path.exists(done_path):
            d = json.load(open(done_path))
            assert d.get("res") == "UNSAT" and d.get("verified") is True
            cnf_rel = f"a3_p13_m78_orbits/proofs/orb_{oid:02d}.cnf"
            proof_rel = f"a3_p13_m78_orbits/proofs/orb_{oid:02d}.lrat"
            cnf_abs = os.path.join(SAT_DIR, cnf_rel)
            proof_abs = os.path.join(SAT_DIR, proof_rel)
            units = units_for_row0(rep, through, W)
            expected_bytes = (f"p cnf {nvars} {len(base_clauses) + len(units)}\n" +
                              "".join(" ".join(map(str, cl)) + " 0\n" for cl in base_clauses + [[u] for u in units])).encode()
            actual_bytes = open(cnf_abs, "rb").read()
            assert actual_bytes == expected_bytes, f"Byte mismatch on orb {oid}"
            cnf_sha = hashlib.sha256(actual_bytes).hexdigest()
            assert cnf_sha == d["cnf_sha256"]
            proof_sha = hashlib.sha256(open(proof_abs, "rb").read()).hexdigest()
            assert proof_sha == d["proof_sha256"]
            lrat_ok += 1
            either_ok += 1
            records.append({
                "oid": oid, "canonical_rep": rep, "orbit_size": osz,
                "proved_row0": rep, "multiplier_r": 1,
                "cnf": cnf_rel, "proof": proof_rel,
                "solver": "cadical", "checker": "cake_lpr",
                "cnf_sha256": cnf_sha, "proof_sha256": proof_sha,
                "proof_bytes": os.path.getsize(proof_abs),
                "solve_secs": d["solve_secs"], "check_secs": d["check_secs"],
                "verified": True,
            })
        else:
            # Find verified drat-trim cube in this orbit and record exact multiplier r
            matched = None
            for r_mult in range(1, P):
                S = frozenset((r_mult * a) % P for a in rep)
                if S in drat_by_rep:
                    matched = (r_mult, S, drat_by_rep[S])
                    break
            assert matched is not None, f"No verified proof for orbit {oid} {rep}"
            r_mult, S, d = matched
            cnf_abs = os.path.join(SAT_DIR, d["cnf"])
            proof_abs = os.path.join(SAT_DIR, d["proof"])
            cnf_bytes = open(cnf_abs, "rb").read()
            # Verify exact clause-set equality against base_clauses + units_for_row0(S)
            units = units_for_row0(sorted(S), through, W)
            ref_cls = set(tuple(cl) for cl in base_clauses + [[u] for u in units])
            file_lines = cnf_bytes.decode().splitlines()
            assert file_lines[0] == f"p cnf {nvars} {len(base_clauses) + len(units)}"
            file_cls = set(tuple(map(int, ln.split()[:-1])) for ln in file_lines[1:])
            assert ref_cls == file_cls, f"Clause set mismatch on orb {oid} ({d['cnf']})"
            cnf_sha = hashlib.sha256(cnf_bytes).hexdigest()
            proof_sha = hashlib.sha256(open(proof_abs, "rb").read()).hexdigest()
            drat_ok += 1
            either_ok += 1
            records.append({
                "oid": oid, "canonical_rep": rep, "orbit_size": osz,
                "proved_row0": sorted(S), "multiplier_r": r_mult,
                "cnf": d["cnf"], "proof": d["proof"],
                "solver": "kissat", "checker": "drat-trim",
                "cnf_sha256": cnf_sha, "proof_sha256": proof_sha,
                "proof_bytes": os.path.getsize(proof_abs),
                "solve_secs": d["solve_secs"], "check_secs": d["check_secs"],
                "verified": True,
            })

    # 4. Extract & verify explicit m = 77 witness from AFFQ repo
    wit_src = os.path.join(SAT_DIR, "..", "..", "bruteforce", "results", "AFFQ", "certs.json")
    certs = json.load(open(wit_src))
    edges_77 = certs["a3"]["26"]
    for u, v, c in edges_77:
        x, y, a = u, v - P, c + 1
        assert 0 <= x < P and 0 <= y < P and 1 <= a < P
        assert (a * x + a * a * a) % P == y, f"not on a^3 line: {(x,y,a)}"
    m77, c4_77 = check_graph_26(edges_77)
    assert m77 == 77

    summary = {
        "p": P, "beta": "a^3", "target_unsat": TARGET, "exact_m_max": 77,
        "witness_m": m77, "witness_unordered_rainbow_c4s": c4_77,
        "witness_edges_26": edges_77,
        "total_canonical_orbits": 24,
        "total_valid_row0_configs": 256,
        "verified_total": either_ok,
        "verified_cake_lpr": lrat_ok,
        "verified_drat_trim": drat_ok,
        "orbits": records,
    }
    out_path = os.path.join(OUT_DIR, "summary.json")
    json.dump(summary, open(out_path, "w"), indent=2)
    print(f"VERIFIED m_max(a^3, 13) = 77: {either_ok}/24 orbits ({lrat_ok} cake_lpr + {drat_ok} drat-trim); "
          f"m=77 witness OK ({c4_77} unordered rainbow C4s). Wrote {out_path}")

if __name__ == "__main__":
    main()
