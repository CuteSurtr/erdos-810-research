#!/usr/bin/env python3
"""
Exact SAT solver (with DRAT proof verification via drat-trim) for AFFQ:
  beta(a) = a^3, p = 13, target m >= 78.
Uses the point-variable W[x,y] Totalizer encoding + exact order-12 symmetry:
  (x, y) -> (r^2 x, r^3 y), a -> r a   for r in F_13^*.
Case 0: row x = 0 is completely empty (all 4 points absent).
Cases 1..64: row x = 0 is nonempty => WLOG z(1, 0) = 1 (applying r = a_0^{-1}
  for any active (a_0, 0)), then branch over the 4x4x4 = 64 mutually exclusive
  and exhaustive assignments to the remaining 3 points on row 0:
    (0, 5)  : empty or color in {2, 5, 6}   (since 2^3=8? wait: computed dynamically!)
    (0, 8)  : empty or color in cube roots of 8
    (0, 12) : empty or color in cube roots of 12
Every UNSAT cube is verified by drat-trim. If any cube is SAT, the witness is
decoded, independently checked by 4-cycle enumeration, and saved.
"""
import os, sys, json, time, hashlib, subprocess, concurrent.futures

P = 13
TARGET = 78
OUT_DIR = os.path.join(os.path.dirname(os.path.abspath(__file__)), "a3_p13_m78")
os.makedirs(OUT_DIR, exist_ok=True)
os.makedirs(os.path.join(OUT_DIR, "proofs"), exist_ok=True)

def var(a, x):
    return (a - 1) * P + x + 1  # 1-indexed

def unvar(v):
    v0 = v - 1
    return v0 // P + 1, v0 % P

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

def build_base():
    B = [None] + [(a * a * a) % P for a in range(1, P)]
    through = {}
    for a in range(1, P):
        for x in range(P):
            through.setdefault((x, (a * x + B[a]) % P), []).append(a)
    nvars = (P - 1) * P
    nxt = nvars + 1
    clauses = []
    W = {}
    for pt, cols in sorted(through.items()):
        x, y = pt
        if len(cols) == 1:
            W[pt] = var(cols[0], x)
        else:
            w = nxt; nxt += 1
            W[pt] = w
            clauses.append([-w] + [var(a, x) for a in cols])
            for a in cols:
                clauses.append([-var(a, x), w])
            for i in range(len(cols)):
                for j in range(i + 1, len(cols)):
                    clauses.append([-var(cols[i], x), -var(cols[j], x)])
    for a in range(1, P):
        for x1 in range(P):
            y1 = (a * x1 + B[a]) % P
            for x2 in range(x1 + 1, P):
                y2 = (a * x2 + B[a]) % P
                w1 = W.get((x2, y1))
                w2 = W.get((x1, y2))
                if w1 is not None and w2 is not None:
                    clauses.append([-var(a, x1), -var(a, x2), -w1, -w2])
    K = len(W) - TARGET
    lits = [-W[pt] for pt in sorted(W)]
    nxt = add_totalizer(lits, K, clauses, nxt)
    return B, through, W, nxt - 1, clauses

def verify_witness(sol_vars, B):
    # Independent 4-cycle checker on 2p-vertex bipartite graph
    edges = []
    pts = set()
    for v in sol_vars:
        if 1 <= v <= (P - 1) * P:
            a, x = unvar(v)
            y = (a * x + B[a]) % P
            if (x, y) in pts:
                return False, f"duplicate point {(x,y)}"
            pts.add((x, y))
            edges.append((x, P + y, a - 1))
    adj = [{} for _ in range(2 * P)]
    for u, v, c in edges:
        adj[u][v] = c
        adj[v][u] = c
    # check proper
    for u in range(2 * P):
        cols = list(adj[u].values())
        if len(cols) != len(set(cols)):
            return False, f"improper at vertex {u}"
    # check all 4-cycles
    c4s = 0
    for u in range(2 * P):
        for w in range(u + 1, 2 * P):
            common = [v for v in adj[u] if v in adj[w]]
            for i in range(len(common)):
                for j in range(i + 1, len(common)):
                    v1, v2 = common[i], common[j]
                    cs = {adj[u][v1], adj[v1][w], adj[w][v2], adj[v2][u]}
                    if len(cs) != 4:
                        return False, f"bad C4 {(u,v1,w,v2)} colors {cs}"
                    c4s += 1
    return True, f"OK edges={len(edges)} rainbow_C4s={c4s}"

def solve_cube(args):
    cid, desc, units, base_nvars, base_clauses, B = args
    cnf_path = os.path.join(OUT_DIR, "proofs", f"cube_{cid:02d}.cnf")
    drat_path = os.path.join(OUT_DIR, "proofs", f"cube_{cid:02d}.drat")
    all_clauses = base_clauses + [[u] for u in units]
    cnf_lines = [f"p cnf {base_nvars} {len(all_clauses)}\n"] + [
        " ".join(map(str, cl)) + " 0\n" for cl in all_clauses
    ]
    cnf_bytes = "".join(cnf_lines).encode()
    cnf_sha = hashlib.sha256(cnf_bytes).hexdigest()
    with open(cnf_path, "wb") as f:
        f.write(cnf_bytes)

    t0 = time.time()
    r = subprocess.run(["kissat", "-q", cnf_path, drat_path], capture_output=True, text=True)
    solve_t = time.time() - t0

    if r.returncode == 10:
        # SAT! Parse model
        sol = []
        for line in r.stdout.splitlines():
            if line.startswith("v "):
                for tok in line.split()[1:]:
                    iv = int(tok)
                    if iv > 0:
                        sol.append(iv)
        ok, msg = verify_witness(sol, B)
        if os.path.exists(drat_path):
            os.remove(drat_path)
        return {
            "cid": cid, "desc": desc, "units": units, "cnf_sha256": cnf_sha,
            "res": "SAT", "solve_secs": round(solve_t, 3), "check": msg, "ok": ok,
            "sol_vars": [v for v in sol if 1 <= v <= (P - 1) * P],
        }
    elif r.returncode == 20:
        t1 = time.time()
        chk = subprocess.run(["drat-trim", cnf_path, drat_path], capture_output=True, text=True)
        chk_t = time.time() - t1
        verified = (chk.returncode == 0 and "s VERIFIED" in chk.stdout)
        # Keep proof hash, delete huge drat if verified to save disk? Keep if < 50MB!
        proof_size = os.path.getsize(drat_path) if os.path.exists(drat_path) else 0
        with open(drat_path, "rb") as pf:
            proof_sha = hashlib.sha256(pf.read()).hexdigest()
        return {
            "cid": cid, "desc": desc, "units": units, "cnf_sha256": cnf_sha,
            "res": "UNSAT", "solve_secs": round(solve_t, 3),
            "check_secs": round(chk_t, 3), "verified": verified,
            "proof_bytes": proof_size, "proof_sha256": proof_sha,
        }
    else:
        return {"cid": cid, "desc": desc, "res": f"ERR_{r.returncode}", "solve_secs": round(solve_t, 3)}

def main():
    B, through, W, nvars, base_clauses = build_base()
    # Row 0 points
    row0_pts = sorted([pt for pt in through if pt[0] == 0])
    print("Row 0 points and colors:", [(pt, through[pt]) for pt in row0_pts], flush=True)
    # Build exhaustive cubes:
    # Cube 0: row 0 completely empty
    cubes = []
    cubes.append((0, "row0_empty", [-W[pt] for pt in row0_pts]))
    # Cubes 1..64: WLOG z(1, 0) = 1 (which occupies (0, 1)), branch over remaining 3 points
    other_pts = [pt for pt in row0_pts if pt != (0, 1)]
    assert len(other_pts) == 3
    choices = []
    for pt in other_pts:
        opts = [("0", [-W[pt]])]
        for a in through[pt]:
            opts.append((f"a={a}", [var(a, 0)]))
        choices.append(opts)
    cid = 1
    for d1, u1 in choices[0]:
        for d2, u2 in choices[1]:
            for d3, u3 in choices[2]:
                desc = f"z(1,0)=1|{other_pts[0]}:{d1}|{other_pts[1]}:{d2}|{other_pts[2]}:{d3}"
                cubes.append((cid, desc, [var(1, 0)] + u1 + u2 + u3))
                cid += 1

    print(f"Total cubes: {len(cubes)}, base vars={nvars}, base clauses={len(base_clauses)}", flush=True)
    results = []
    t_start = time.time()
    workers = int(sys.argv[1]) if len(sys.argv) > 1 else 24
    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as ex:
        futs = [ex.submit(solve_cube, (c[0], c[1], c[2], nvars, base_clauses, B)) for c in cubes]
        for fut in concurrent.futures.as_completed(futs):
            res = fut.result()
            results.append(res)
            print(f"[{len(results)}/{len(cubes)}] cube {res['cid']:02d} ({res['desc']}): {res['res']} "
                  f"solve={res['solve_secs']}s "
                  + (f"drat_ok={res['verified']} ({res['check_secs']}s)" if res['res']=='UNSAT' else str(res.get('check',''))),
                  flush=True)
            if res["res"] == "SAT":
                print("!!! FOUND SAT WITNESS OF SIZE 78 !!!", flush=True)
    results.sort(key=lambda r: r["cid"])
    summary = {
        "p": P, "beta": "a3", "target": TARGET,
        "total_cubes": len(cubes),
        "wall_secs": round(time.time() - t_start, 3),
        "sat_count": sum(1 for r in results if r["res"] == "SAT"),
        "unsat_verified_count": sum(1 for r in results if r["res"] == "UNSAT" and r.get("verified")),
        "results": results,
    }
    with open(os.path.join(OUT_DIR, "summary.json"), "w") as f:
        json.dump(summary, f, indent=2)
    print("SUMMARY:", summary["sat_count"], "SAT,", summary["unsat_verified_count"], "verified UNSAT out of", len(cubes),
          f"in {summary['wall_secs']}s", flush=True)

if __name__ == "__main__":
    main()
