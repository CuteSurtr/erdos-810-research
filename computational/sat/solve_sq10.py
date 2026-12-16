#!/usr/bin/env python3
"""
Exact DRAT-verified SAT solver for sq(10) (max axis-parallel square-free subset of Z_10^2),
which by the proved theorem m_max(beta=0, p=11) = 1 + sq(10) settles AFFQ beta=0, p=11.

Symmetry decomposition (100% elementary, zero complex symmetry clauses):
  Group G on Z_10^2: translations (i, j) -> (i + a, j + b) and simultaneous scaling
  (i, j) -> (u*i, u*j) for u in {1, 3, 7, 9} = (Z_10)^x.
  Every map in G is a bijection of Z_10^2 preserving axis-parallel squares
  {(i,j), (i+d,j), (i,j+d), (i+d,j+d)} (since (u*i + u*d) = u*(i+d) and u*d != 0 mod 10).
  Note: horizontal-only scaling does NOT preserve squares, so we ONLY use simultaneous
  (u*i, u*j) together with independent translations (i+a, j+b) and transpose (i, j) -> (j, i)!
  In any subset S of Z_10^2 of size >= target:
    - Some row has weight >= ceil(target / 10).
    - Pick a row of MAXIMUM weight w = max_i |S_i| >= ceil(target / 10).
    - Translate vertically so that row is row 0 (so |S_0| = w >= ceil(target / 10)).
    - Now apply the 1D subgroup acting on row 0: horizontal shifts j -> j + b AND
      simultaneous scaling (i, j) -> (u*i, u*j) for u in {1, 3, 7, 9} (which fixes row 0
      as a set and acts on row 0 by j -> u*j!).
    - Therefore row 0 is equivalent to a canonical orbit representative R of size w >= ceil(target/10)
      under the 1D affine group {j -> u*j + b : u in {1,3,7,9}, b in Z_10} of order 40!
    - For each orbit representative R (only ~18 total for w >= 6!), we fix ALL 10 variables of
      row 0 to match R, and solve the resulting CNF with CaDiCaL + drat-trim!
    (We do NOT even need to enforce |S_i| <= w for i >= 1, because dropping that constraint
     only relaxes each cube, keeping UNSAT 100% sound and making the proof even simpler!)
"""
import os, sys, json, time, hashlib, itertools, subprocess, concurrent.futures

N = 10

def add_totalizer(lits, ub, clauses, nxt):
    if ub < 0:
        clauses.append([])
        return nxt
    if ub == 0:
        for l in lits:
            clauses.append([-l])
        return nxt
    nodes = [[l] for l in lits]
    while len(nodes) > 1:
        new_nodes = []
        for idx in range(0, len(nodes), 2):
            if idx + 1 == len(nodes):
                new_nodes.append(nodes[idx])
                continue
            A, B = nodes[idx], nodes[idx + 1]
            m = min(len(A) + len(B), ub + 1)
            C = list(range(nxt, nxt + m))
            nxt += m
            for i in range(min(len(A), m)):
                clauses.append([-A[i], C[i]])
            for j in range(min(len(B), m)):
                clauses.append([-B[j], C[j]])
            for i in range(len(A)):
                for j in range(len(B)):
                    k = i + j + 1
                    if k < m:
                        clauses.append([-A[i], -B[j], C[k]])
            new_nodes.append(C)
        nodes = new_nodes
    root = nodes[0]
    if len(root) > ub:
        clauses.append([-root[ub]])
    return nxt

def v(i, j):
    return i * N + j + 1

def build_base(target):
    clauses = []
    sq = set()
    for i in range(N):
        for j in range(N):
            for d in range(1, N):
                s = tuple(sorted({v(i, j), v((i + d) % N, j), v(i, (j + d) % N), v((i + d) % N, (j + d) % N)}))
                if len(s) == 4:
                    sq.add(s)
    for s in sorted(sq):
        clauses.append([-x for x in s])
    K = N * N - target
    lits = [-(x + 1) for x in range(N * N)]
    nxt = add_totalizer(lits, K, clauses, N * N + 1)
    return nxt - 1, clauses

def row_orbits(min_w):
    units_u = [u for u in range(1, N) if __import__('math').gcd(u, N) == 1]
    seen = set()
    reps = []
    for w in range(min_w, N + 1):
        for comb in itertools.combinations(range(N), w):
            S = frozenset(comb)
            if S in seen:
                continue
            # Generate full orbit under j -> (u*j + b) mod N
            orb = set()
            for u in units_u:
                for b in range(N):
                    img = frozenset((u * j + b) % N for j in S)
                    orb.add(img)
            seen.update(orb)
            canon = min(tuple(sorted(o)) for o in orb)
            reps.append(canon)
    return reps

def verify_sq(sol_vars, target):
    pts = set()
    for x in sol_vars:
        if 1 <= x <= N * N:
            idx = x - 1
            pts.add((idx // N, idx % N))
    if len(pts) < target:
        return False, f"only {len(pts)} < {target} pts"
    for i, j in pts:
        for d in range(1, N):
            if ((i + d) % N, j) in pts and (i, (j + d) % N) in pts and ((i + d) % N, (j + d) % N) in pts:
                return False, f"square at {(i,j)} d={d}"
    return True, f"OK |S|={len(pts)}"

def solve_cube(args):
    cid, rep, target, base_nvars, base_clauses, out_dir = args
    units = [v(0, j) if j in rep else -v(0, j) for j in range(N)]
    cnf_path = os.path.join(out_dir, "proofs", f"cube_{cid:02d}.cnf")
    drat_path = os.path.join(out_dir, "proofs", f"cube_{cid:02d}.drat")
    all_clauses = base_clauses + [[u] for u in units]
    cnf_bytes = (f"p cnf {base_nvars} {len(all_clauses)}\n" +
                 "".join(" ".join(map(str, cl)) + " 0\n" for cl in all_clauses)).encode()
    cnf_sha = hashlib.sha256(cnf_bytes).hexdigest()
    with open(cnf_path, "wb") as f:
        f.write(cnf_bytes)

    t0 = time.time()
    r = subprocess.run(["cadical", "-q", cnf_path, drat_path], capture_output=True, text=True)
    solve_t = time.time() - t0
    if r.returncode == 10:
        sol = []
        for line in r.stdout.splitlines():
            if line.startswith("v "):
                for tok in line.split()[1:]:
                    iv = int(tok)
                    if iv > 0:
                        sol.append(iv)
        ok, msg = verify_sq(sol, target)
        if os.path.exists(drat_path):
            os.remove(drat_path)
        return {
            "cid": cid, "row0": list(rep), "cnf_sha256": cnf_sha,
            "res": "SAT", "solve_secs": round(solve_t, 3), "check": msg, "ok": ok,
            "sol_pts": sorted([( (x-1)//N, (x-1)%N ) for x in sol if 1 <= x <= N*N]),
        }
    elif r.returncode == 20:
        t1 = time.time()
        chk = subprocess.run(["drat-trim", cnf_path, drat_path], capture_output=True, text=True)
        chk_t = time.time() - t1
        verified = (chk.returncode == 0 and "s VERIFIED" in chk.stdout)
        psize = os.path.getsize(drat_path)
        with open(drat_path, "rb") as pf:
            psha = hashlib.sha256(pf.read()).hexdigest()
        return {
            "cid": cid, "row0": list(rep), "cnf_sha256": cnf_sha,
            "res": "UNSAT", "solve_secs": round(solve_t, 3),
            "check_secs": round(chk_t, 3), "verified": verified,
            "proof_bytes": psize, "proof_sha256": psha,
        }
    else:
        return {"cid": cid, "row0": list(rep), "res": f"ERR_{r.returncode}", "solve_secs": round(solve_t, 3)}

def main():
    target = int(sys.argv[1])
    workers = int(sys.argv[2]) if len(sys.argv) > 2 else 20
    out_dir = os.path.join(os.path.dirname(os.path.abspath(__file__)), f"sq10_t{target}")
    os.makedirs(os.path.join(out_dir, "proofs"), exist_ok=True)
    min_w = (target + N - 1) // N
    reps = row_orbits(min_w)
    nvars, base_clauses = build_base(target)
    print(f"sq(10) >= {target}: min_row0_weight={min_w}, orbit_cubes={len(reps)}, vars={nvars}, cls={len(base_clauses)}", flush=True)
    for i, r in enumerate(reps):
        print(f"  orbit {i:02d} (w={len(r)}): {r}", flush=True)
    t_start = time.time()
    results = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as ex:
        futs = [ex.submit(solve_cube, (i, r, target, nvars, base_clauses, out_dir)) for i, r in enumerate(reps)]
        for fut in concurrent.futures.as_completed(futs):
            res = fut.result()
            results.append(res)
            print(f"[{len(results)}/{len(reps)}] cube {res['cid']:02d} (w={len(res['row0'])}, {res['row0']}): "
                  f"{res['res']} solve={res['solve_secs']}s "
                  + (f"drat_ok={res['verified']} ({res['check_secs']}s)" if res['res']=='UNSAT' else str(res.get('check',''))),
                  flush=True)
    results.sort(key=lambda r: r["cid"])
    summary = {
        "n": N, "target": target, "min_row0_weight": min_w,
        "total_cubes": len(reps), "wall_secs": round(time.time() - t_start, 3),
        "sat_count": sum(1 for r in results if r["res"] == "SAT"),
        "unsat_verified_count": sum(1 for r in results if r["res"] == "UNSAT" and r.get("verified")),
        "results": results,
    }
    with open(os.path.join(out_dir, "summary.json"), "w") as f:
        json.dump(summary, f, indent=2)
    print(f"DONE sq(10) >= {target}: {summary['sat_count']} SAT, {summary['unsat_verified_count']}/{len(reps)} verified UNSAT in {summary['wall_secs']}s", flush=True)

if __name__ == "__main__":
    main()
