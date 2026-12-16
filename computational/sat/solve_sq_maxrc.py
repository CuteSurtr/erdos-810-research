#!/usr/bin/env python3
"""
Strengthened orbit-cubed SAT/LRAT solver for sq(N):
maximum size of an axis-parallel square-free subset of the torus Z_N^2.

Symmetry reduction (proved sound in computational/lean/TorusAndDiamond.lean):
Any square-free S <= Z_N^2 of size >= target can be mapped via torus transpose,
vertical translation, simultaneous unit scaling (i,j) -> (u*i, u*j), and horizontal
translation (i,j) -> (i, j+b) to a square-free S' of the same size such that:
  1. row 0 has weight w = max(max_i rowWt(i), max_j colWt(j)) >= ceil(target / N),
  2. row 0's support is the canonical representative of its orbit under j -> u*j + b (mod N),
  3. every row i in 1..N-1 has weight <= w,
  4. every column j in 0..N-1 has weight <= w.

Modes:
  probe : fast SAT/UNSAT check without proof logging (stops early if SAT found? No, prints SAT witness immediately)
  lrat  : CaDiCaL --lrat=true + cake_lpr verification (strictly <= 2 concurrent cake_lpr via semaphore)
"""
import os, sys, math, json, time, hashlib, itertools, subprocess, threading, concurrent.futures

CAKE_SEM = threading.Semaphore(1)

def add_totalizer(lits, ub, clauses, nxt):
    if ub < 0:
        clauses.append([])
        return nxt
    if ub >= len(lits):
        return nxt
    if ub == 0:
        for l in lits:
            clauses.append([-l])
        return nxt
    if ub == len(lits) - 1:
        clauses.append([-l for l in lits])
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

def build_cube_cnf(N, target, rep):
    """Build CNF for a single canonical row-0 orbit representative `rep` with max row/col weight w = len(rep)."""
    def v(i, j): return i * N + j + 1
    w = len(rep)
    clauses = []
    # 1. Axis-parallel square-free clauses
    sq = set()
    for i in range(N):
        for j in range(N):
            for d in range(1, N):
                s = tuple(sorted({v(i, j), v((i + d) % N, j), v(i, (j + d) % N), v((i + d) % N, (j + d) % N)}))
                if len(s) == 4:
                    sq.add(s)
    for s in sorted(sq):
        clauses.append([-x for x in s])

    # 2. Global cardinality: |S| >= target  <=>  at most K = N*N - target false literals
    K = N * N - target
    nxt = N * N + 1
    nxt = add_totalizer([-(x + 1) for x in range(N * N)], K, clauses, nxt)

    # 3. Row-0 unit clauses fixing row 0 = rep
    rep_set = set(rep)
    for j in range(N):
        clauses.append([v(0, j)] if j in rep_set else [-v(0, j)])

    # 4. Max-row-weight constraints: for i = 1..N-1, rowWt(i) <= w
    for i in range(1, N):
        nxt = add_totalizer([v(i, j) for j in range(N)], w, clauses, nxt)

    # 5. Max-col-weight constraints: for j = 0..N-1, colWt(j) <= w
    # Note: v(0, j) is already fixed! Include all N literals so the encoding is uniform and clean.
    for j in range(N):
        nxt = add_totalizer([v(i, j) for i in range(N)], w, clauses, nxt)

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
    cid, N, rep, target, out_dir, proof_mode = args
    done_path = os.path.join(out_dir, "done", f"cube_{cid:03d}.json")
    if proof_mode == "lrat" and os.path.exists(done_path):
        rec = json.load(open(done_path))
        if rec.get("res") == "UNSAT" and rec.get("verified") is True:
            return rec

    nvars, all_clauses = build_cube_cnf(N, target, rep)
    cnf_path = os.path.join(out_dir, "proofs", f"cube_{cid:03d}.cnf")
    proof_path = os.path.join(out_dir, "proofs", f"cube_{cid:03d}.lrat")
    cnf_bytes = (f"p cnf {nvars} {len(all_clauses)}\n" +
                 "".join(" ".join(map(str, cl)) + " 0\n" for cl in all_clauses)).encode()
    cnf_sha = hashlib.sha256(cnf_bytes).hexdigest()
    with open(cnf_path, "wb") as f:
        f.write(cnf_bytes)

    t0 = time.time()
    if proof_mode == "lrat":
        cmd = ["cadical", "-q", "--lrat=true", "--binary=false", cnf_path, proof_path]
    else:
        cmd = ["cadical", "-q", cnf_path]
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
        rec = {
            "cid": cid, "row0": list(rep), "w": len(rep), "nvars": nvars, "ncls": len(all_clauses),
            "cnf_sha256": cnf_sha, "res": "SAT", "solve_secs": round(solve_t, 3),
            "check": msg, "ok": ok,
            "sol_pts": sorted([((x - 1) // N, (x - 1) % N) for x in sol if 1 <= x <= N * N]),
        }
    elif r.returncode == 20:
        if proof_mode == "lrat":
            with CAKE_SEM:
                t1 = time.time()
                chk = subprocess.run(["cake_lpr", cnf_path, proof_path], capture_output=True, text=True)
                chk_t = time.time() - t1
            verified = (chk.returncode == 0 and "s VERIFIED UNSAT" in chk.stdout)
            psize = os.path.getsize(proof_path)
            with open(proof_path, "rb") as pf:
                psha = hashlib.sha256(pf.read()).hexdigest()
            rec = {
                "cid": cid, "row0": list(rep), "w": len(rep), "nvars": nvars, "ncls": len(all_clauses),
                "cnf_sha256": cnf_sha, "res": "UNSAT", "solve_secs": round(solve_t, 3),
                "check_secs": round(chk_t, 3), "verified": verified, "checker": "cake_lpr",
                "proof_bytes": psize, "proof_sha256": psha,
            }
        else:
            os.remove(cnf_path)
            rec = {
                "cid": cid, "row0": list(rep), "w": len(rep), "nvars": nvars, "ncls": len(all_clauses),
                "cnf_sha256": cnf_sha, "res": "UNSAT", "solve_secs": round(solve_t, 3), "verified": False,
            }
    else:
        rec = {"cid": cid, "row0": list(rep), "w": len(rep), "res": f"ERR_{r.returncode}", "solve_secs": round(solve_t, 3)}

    if proof_mode == "lrat":
        with open(done_path, "w") as f:
            json.dump(rec, f, indent=2)
    return rec

def main():
    N = int(sys.argv[1])
    target = int(sys.argv[2])
    workers = min(int(sys.argv[3]) if len(sys.argv) > 3 else 4, 4)
    proof_mode = sys.argv[4] if len(sys.argv) > 4 else "probe"
    tag = f"sq{N}_t{target}_maxrc_{proof_mode}"
    out_dir = os.path.join(os.path.dirname(os.path.abspath(__file__)), tag)
    os.makedirs(os.path.join(out_dir, "proofs"), exist_ok=True)
    os.makedirs(os.path.join(out_dir, "done"), exist_ok=True)
    min_w = (target + N - 1) // N
    reps = row_orbits(N, min_w)
    print(f"sq({N}) >= {target} maxrc ({proof_mode}, workers={workers}): min_w={min_w}, cubes={len(reps)}", flush=True)
    t_start = time.time()
    results = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as ex:
        futs = [ex.submit(solve_cube, (i, N, r, target, out_dir, proof_mode)) for i, r in enumerate(reps)]
        for fut in concurrent.futures.as_completed(futs):
            res = fut.result()
            results.append(res)
            extra = f"{res['checker']}={res['verified']} ({res['check_secs']}s)" if res.get("checker") else str(res.get("check", ""))
            print(f"[{len(results)}/{len(reps)}] cube {res['cid']:03d} (w={res['w']}): {res['res']} solve={res['solve_secs']}s {extra}", flush=True)
    results.sort(key=lambda r: r["cid"])
    summary = {
        "n": N, "target": target, "encoding": "max_row_col_weight",
        "min_row0_weight": min_w, "proof_mode": proof_mode,
        "total_cubes": len(reps), "wall_secs": round(time.time() - t_start, 3),
        "sat_count": sum(1 for r in results if r["res"] == "SAT"),
        "unsat_count": sum(1 for r in results if r["res"] == "UNSAT"),
        "unsat_verified_count": sum(1 for r in results if r["res"] == "UNSAT" and r.get("verified")),
        "results": results,
    }
    with open(os.path.join(out_dir, "summary.json"), "w") as f:
        json.dump(summary, f, indent=2)
    print(f"DONE sq({N}) >= {target} ({proof_mode}): {summary['sat_count']} SAT, {summary['unsat_count']}/{len(reps)} UNSAT ({summary['unsat_verified_count']} verified) in {summary['wall_secs']}s", flush=True)

if __name__ == "__main__":
    main()
