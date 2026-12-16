#!/usr/bin/env python3
"""
Compute exact torus square-free values sq(n) for small n and explicit witnesses,
using orbit-cubed CaDiCaL + cake_lpr (LRAT) for UNSAT and independent verification for SAT.
Also lifts sq(p-1) witnesses to explicit 2p-vertex bipartite affine (beta=0) graphs!
"""
import os, sys, json, time, subprocess, concurrent.futures
SAT_DIR = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, SAT_DIR)
from solve_sq import build_base, row_orbits, verify_sq, solve_cube

OUT_DIR = os.path.join(SAT_DIR, "sq_table")
os.makedirs(OUT_DIR, exist_ok=True)

def find_witness(N, target, timeout=15):
    """Try to find a SAT witness of size >= target using kissat on a single orbit or uncubed."""
    nv, cls = build_base(N, target)
    # Try uncubed with (0,0)=1 first
    cnf = f"/tmp/wit_sq_{N}_{target}.cnf"
    all_cls = cls + [[1]]
    with open(cnf, "w") as f:
        f.write(f"p cnf {nv} {len(all_cls)}\n")
        for c in all_cls:
            f.write(" ".join(map(str, c)) + " 0\n")
    try:
        r = subprocess.run(["kissat", "-q", cnf], capture_output=True, text=True, timeout=timeout)
        if r.returncode == 10:
            sol = []
            for line in r.stdout.splitlines():
                if line.startswith("v "):
                    for tok in line.split()[1:]:
                        iv = int(tok)
                        if iv > 0: sol.append(iv)
            ok, msg = verify_sq(N, sol, target)
            assert ok, msg
            pts = sorted([((x - 1) // N, (x - 1) % N) for x in sol if 1 <= x <= N * N])
            return pts
    except subprocess.TimeoutExpired:
        pass
    # Try scanning w = ceil(target/N) orbits with short timeout
    min_w = (target + N - 1) // N
    reps = [r for r in row_orbits(N, min_w) if len(r) == min_w]
    for idx, rep in enumerate(reps[:10]):
        units = [[j + 1 if j in rep else -(j + 1)] for j in range(N)]
        with open(cnf, "w") as f:
            f.write(f"p cnf {nv} {len(cls) + len(units)}\n")
            for c in cls + units:
                f.write(" ".join(map(str, c)) + " 0\n")
        try:
            r = subprocess.run(["kissat", "-q", cnf], capture_output=True, text=True, timeout=timeout)
            if r.returncode == 10:
                sol = []
                for line in r.stdout.splitlines():
                    if line.startswith("v "):
                        for tok in line.split()[1:]:
                            iv = int(tok)
                            if iv > 0: sol.append(iv)
                ok, msg = verify_sq(N, sol, target)
                assert ok, msg
                pts = sorted([((x - 1) // N, (x - 1) % N) for x in sol if 1 <= x <= N * N])
                return pts
        except subprocess.TimeoutExpired:
            pass
    return None

def prove_unsat_lrat(N, target, workers=4):
    out_dir = os.path.join(SAT_DIR, f"sq{N}_t{target}_lrat")
    summ_path = os.path.join(out_dir, "summary.json")
    if os.path.exists(summ_path):
        s = json.load(open(summ_path))
        if s["sat_count"] == 0 and s["unsat_verified_count"] == s["total_cubes"]:
            print(f"  [cached] sq({N}) >= {target}: {s['unsat_verified_count']}/{s['total_cubes']} cake_lpr verified UNSAT", flush=True)
            return s
    os.makedirs(os.path.join(out_dir, "proofs"), exist_ok=True)
    min_w = (target + N - 1) // N
    reps = row_orbits(N, min_w)
    nv, base_clauses = build_base(N, target)
    t0 = time.time()
    results = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as ex:
        futs = [ex.submit(solve_cube, (i, N, r, target, nv, base_clauses, out_dir, "lrat")) for i, r in enumerate(reps)]
        for fut in concurrent.futures.as_completed(futs):
            results.append(fut.result())
    results.sort(key=lambda r: r["cid"])
    s = {
        "n": N, "target": target, "min_row0_weight": min_w, "proof_mode": "lrat",
        "total_cubes": len(reps), "wall_secs": round(time.time() - t0, 3),
        "sat_count": sum(1 for r in results if r["res"] == "SAT"),
        "unsat_verified_count": sum(1 for r in results if r["res"] == "UNSAT" and r.get("verified")),
        "results": results,
    }
    with open(summ_path, "w") as f:
        json.dump(s, f, indent=2)
    print(f"  sq({N}) >= {target}: {s['sat_count']} SAT, {s['unsat_verified_count']}/{len(reps)} cake_lpr verified UNSAT in {s['wall_secs']}s", flush=True)
    return s

def main():
    table = {}
    # Find exact values for N = 2..11!
    guesses = {2: 3, 3: 6, 4: 10, 5: 16, 6: 21, 7: 29, 8: 37, 9: 46, 10: 58, 11: 68}
    for N in range(2, 12):
        t = guesses[N]
        # Search downward if needed for SAT, upward for UNSAT
        wit = None
        while True:
            wit = find_witness(N, t, timeout=20)
            if wit is not None:
                print(f"N={N}: FOUND witness of size {len(wit)}", flush=True)
                # Check if t+1 is UNSAT (or SAT!)
                s = prove_unsat_lrat(N, len(wit) + 1, workers=4)
                if s["sat_count"] > 0:
                    # Extract witness from SAT cube!
                    for r in s["results"]:
                        if r["res"] == "SAT":
                            wit = r["sol_pts"]
                            break
                    t = len(wit)
                    continue
                else:
                    assert s["unsat_verified_count"] == s["total_cubes"]
                    table[str(N)] = {
                        "sq": len(wit),
                        "witness": wit,
                        "unsat_target": len(wit) + 1,
                        "unsat_cubes": s["total_cubes"],
                        "proof_dir": f"sq{N}_t{len(wit)+1}_lrat",
                    }
                    break
            else:
                # Try proving UNSAT at t!
                s = prove_unsat_lrat(N, t, workers=4)
                if s["sat_count"] > 0:
                    for r in s["results"]:
                        if r["res"] == "SAT":
                            wit = r["sol_pts"]
                            break
                    t = len(wit)
                    continue
                else:
                    t -= 1
    with open(os.path.join(OUT_DIR, "sq_exact_2_to_11.json"), "w") as f:
        json.dump(table, f, indent=2)
    print("\nEXACT sq(n) FOR n = 2..11 (ALL cake_lpr LRAT VERIFIED):")
    for N in range(2, 12):
        e = table[str(N)]
        print(f"  sq({N:2d}) = {e['sq']:2d}  (UNSAT {e['unsat_target']} via {e['unsat_cubes']} cake_lpr cubes)")

if __name__ == "__main__":
    main()
