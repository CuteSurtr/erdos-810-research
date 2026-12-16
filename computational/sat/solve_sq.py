#!/usr/bin/env python3
"""
General orbit-cubed DRAT/LRAT-checked SAT solver for sq(N):
maximum size of an axis-parallel square-free subset of the torus Z_N^2.
By theorem `betaZero_iff_torusSquareFree`, for prime p = N + 1:
  m_max(beta = 0, p) = 1 + sq(p - 1).
"""
import os, sys, math, json, time, hashlib, itertools, subprocess, concurrent.futures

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

def build_base(N, target):
    def v(i, j): return i * N + j + 1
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

def row_orbits(N, min_w):
    units_u = [u for u in range(1, N) if math.gcd(u, N) == 1]
    seen = set()
    reps = []
    for w in range(min_w, N + 1):
        for comb in itertools.combinations(range(N), w):
            S = frozenset(comb)
            if S in seen:
                continue
            orb = set()
            for u in units_u:
                for b in range(N):
                    img = frozenset((u * j + b) % N for j in S)
                    orb.add(img)
            seen.update(orb)
            canon = min(tuple(sorted(o)) for o in orb)
            reps.append(canon)
    return reps

def verify_sq(N, sol_vars, target):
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
    cid, N, rep, target, base_nvars, base_clauses, out_dir, proof_mode = args
    units = [j + 1 if j in rep else -(j + 1) for j in range(N)]
    cnf_path = os.path.join(out_dir, "proofs", f"cube_{cid:03d}.cnf")
    proof_ext = "lrat" if proof_mode == "lrat" else "drat"
    proof_path = os.path.join(out_dir, "proofs", f"cube_{cid:03d}.{proof_ext}")
    all_clauses = base_clauses + [[u] for u in units]
    cnf_bytes = (f"p cnf {base_nvars} {len(all_clauses)}\n" +
                 "".join(" ".join(map(str, cl)) + " 0\n" for cl in all_clauses)).encode()
    cnf_sha = hashlib.sha256(cnf_bytes).hexdigest()
    with open(cnf_path, "wb") as f:
        f.write(cnf_bytes)

    t0 = time.time()
    if proof_mode == "lrat":
        cmd = ["cadical", "-q", "--lrat=true", "--binary=false", cnf_path, proof_path]
    else:
        cmd = ["cadical", "-q", cnf_path, proof_path]
    r = subprocess.run(cmd, capture_output=True, text=True)
    solve_t = time.time() - t0
    if r.returncode == 10:
        sol = []
        for line in r.stdout.splitlines():
            if line.startswith("v "):
                for tok in line.split()[1:]:
                    iv = int(tok)
                    if iv > 0:
                        sol.append(iv)
        ok, msg = verify_sq(N, sol, target)
        if os.path.exists(proof_path):
            os.remove(proof_path)
        return {
            "cid": cid, "row0": list(rep), "cnf_sha256": cnf_sha,
            "res": "SAT", "solve_secs": round(solve_t, 3), "check": msg, "ok": ok,
            "sol_pts": sorted([((x - 1) // N, (x - 1) % N) for x in sol if 1 <= x <= N * N]),
        }
    elif r.returncode == 20:
        t1 = time.time()
        if proof_mode == "lrat":
            chk = subprocess.run(["cake_lpr", cnf_path, proof_path], capture_output=True, text=True)
            verified = (chk.returncode == 0 and "s VERIFIED UNSAT" in chk.stdout)
        else:
            chk = subprocess.run(["drat-trim", cnf_path, proof_path], capture_output=True, text=True)
            verified = (chk.returncode == 0 and "s VERIFIED" in chk.stdout)
        chk_t = time.time() - t1
        psize = os.path.getsize(proof_path)
        with open(proof_path, "rb") as pf:
            psha = hashlib.sha256(pf.read()).hexdigest()
        return {
            "cid": cid, "row0": list(rep), "cnf_sha256": cnf_sha,
            "res": "UNSAT", "solve_secs": round(solve_t, 3),
            "check_secs": round(chk_t, 3), "verified": verified,
            "checker": "cake_lpr" if proof_mode == "lrat" else "drat-trim",
            "proof_bytes": psize, "proof_sha256": psha,
        }
    else:
        return {"cid": cid, "row0": list(rep), "res": f"ERR_{r.returncode}", "solve_secs": round(solve_t, 3)}

def main():
    N = int(sys.argv[1])
    target = int(sys.argv[2])
    workers = int(sys.argv[3]) if len(sys.argv) > 3 else 8
    proof_mode = sys.argv[4] if len(sys.argv) > 4 else "lrat"
    out_dir = os.path.join(os.path.dirname(os.path.abspath(__file__)), f"sq{N}_t{target}_{proof_mode}")
    os.makedirs(os.path.join(out_dir, "proofs"), exist_ok=True)
    min_w = (target + N - 1) // N
    reps = row_orbits(N, min_w)
    nvars, base_clauses = build_base(N, target)
    print(f"sq({N}) >= {target} ({proof_mode}): min_w={min_w}, cubes={len(reps)}, vars={nvars}, cls={len(base_clauses)}", flush=True)
    t_start = time.time()
    results = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as ex:
        futs = [ex.submit(solve_cube, (i, N, r, target, nvars, base_clauses, out_dir, proof_mode)) for i, r in enumerate(reps)]
        for fut in concurrent.futures.as_completed(futs):
            res = fut.result()
            results.append(res)
            print(f"[{len(results)}/{len(reps)}] cube {res['cid']:03d} (w={len(res['row0'])}): "
                  f"{res['res']} solve={res['solve_secs']}s "
                  + (f"{res['checker']}={res['verified']} ({res['check_secs']}s)" if res['res']=='UNSAT' else str(res.get('check',''))),
                  flush=True)
    results.sort(key=lambda r: r["cid"])
    summary = {
        "n": N, "target": target, "min_row0_weight": min_w, "proof_mode": proof_mode,
        "total_cubes": len(reps), "wall_secs": round(time.time() - t_start, 3),
        "sat_count": sum(1 for r in results if r["res"] == "SAT"),
        "unsat_verified_count": sum(1 for r in results if r["res"] == "UNSAT" and r.get("verified")),
        "results": results,
    }
    with open(os.path.join(out_dir, "summary.json"), "w") as f:
        json.dump(summary, f, indent=2)
    print(f"DONE sq({N}) >= {target}: {summary['sat_count']} SAT, {summary['unsat_verified_count']}/{len(reps)} verified UNSAT in {summary['wall_secs']}s", flush=True)

if __name__ == "__main__":
    main()
