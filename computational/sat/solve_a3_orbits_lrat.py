#!/usr/bin/env python3
"""
Memory-safe, resumable exact orbit-cubed SAT/LRAT solver for AFFQ:
  beta(a) = a^3, p = 13, target m >= 78.
Uses the exact 24 canonical orbits of row x = 0 under the order-12 affine symmetry
  (x, y) -> (r^2 x, r^3 y), a -> r a   (r in F_13^*),
whose soundness is formally proved in Lean 4 (`AffineConfig.symmetry_preserves_valid`).

Resource limits (strictly obeyed):
  - Max 4 concurrent `cadical` processes (default 3 to leave room for other jobs)
  - Max 1 concurrent `cake_lpr` process (via Semaphore(1)) to keep peak RSS low.
Resumable: saves each completed orbit immediately to `done/<orb_id>.json` and skips
orbits already verified either in `done/` or in the prior `drat-trim`-verified set.
"""
import os, sys, json, time, hashlib, threading, subprocess, concurrent.futures
SAT_DIR = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, SAT_DIR)
from solve_a3_p13_m78 import build_base, var, verify_witness, P, TARGET

OUT_DIR = os.path.join(SAT_DIR, "a3_p13_m78_orbits")
os.makedirs(os.path.join(OUT_DIR, "proofs"), exist_ok=True)
os.makedirs(os.path.join(OUT_DIR, "done"), exist_ok=True)

CHECK_SEM = threading.Semaphore(1)  # Strictly <= 1 concurrent cake_lpr!

def canonical_orbits():
    cosets = [[1, 3, 9], [7, 8, 11], [2, 5, 6], [4, 10, 12]]
    valid = [frozenset(x for x in (c0, c1, c2, c3) if x is not None)
             for c0 in [None] + cosets[0] for c1 in [None] + cosets[1]
             for c2 in [None] + cosets[2] for c3 in [None] + cosets[3]]
    seen = set()
    orbits = []
    for R in sorted(valid, key=lambda s: (len(s), sorted(s))):
        if R in seen:
            continue
        orb = set(frozenset((r * a) % P for a in R) for r in range(1, P))
        seen.update(orb)
        cands = [o for o in orb if (len(o) == 0 or 1 in o)]
        rep = sorted(min(cands, key=lambda s: sorted(s)))
        orbits.append((rep, len(orb)))
    assert len(orbits) == 24
    return orbits

def units_for_row0(R, through, W):
    row0_pts = sorted([pt for pt in through if pt[0] == 0])
    R_set = set(R)
    units = []
    for pt in row0_pts:
        hits = [a for a in through[pt] if a in R_set]
        assert len(hits) <= 1
        if len(hits) == 1:
            units.append(var(hits[0], 0))
        else:
            units.append(-W[pt])
    return units

def solve_one(args):
    oid, rep, orb_sz, units, nvars, base_clauses, B = args
    done_path = os.path.join(OUT_DIR, "done", f"orb_{oid:02d}.json")
    if os.path.exists(done_path):
        d = json.load(open(done_path))
        if d.get("res") == "UNSAT" and d.get("verified"):
            return d
    cnf_path = os.path.join(OUT_DIR, "proofs", f"orb_{oid:02d}.cnf")
    lrat_path = os.path.join(OUT_DIR, "proofs", f"orb_{oid:02d}.lrat")
    all_clauses = base_clauses + [[u] for u in units]
    cnf_bytes = (f"p cnf {nvars} {len(all_clauses)}\n" +
                 "".join(" ".join(map(str, cl)) + " 0\n" for cl in all_clauses)).encode()
    cnf_sha = hashlib.sha256(cnf_bytes).hexdigest()
    with open(cnf_path, "wb") as f:
        f.write(cnf_bytes)

    t0 = time.time()
    r = subprocess.run(["cadical", "-q", "--lrat=true", "--binary=false", cnf_path, lrat_path],
                       capture_output=True, text=True)
    solve_t = time.time() - t0
    if r.returncode == 10:
        sol = [int(tok) for line in r.stdout.splitlines() if line.startswith("v ")
               for tok in line.split()[1:] if int(tok) > 0]
        ok, msg = verify_witness(sol, B)
        if os.path.exists(lrat_path):
            os.remove(lrat_path)
        res = {
            "oid": oid, "rep": rep, "orbit_size": orb_sz, "units": units,
            "cnf_sha256": cnf_sha, "res": "SAT", "solve_secs": round(solve_t, 3),
            "check": msg, "ok": ok, "sol_vars": [v for v in sol if 1 <= v <= (P - 1) * P],
        }
    elif r.returncode == 20:
        with CHECK_SEM:
            t1 = time.time()
            chk = subprocess.run(["cake_lpr", cnf_path, lrat_path], capture_output=True, text=True)
            chk_t = time.time() - t1
        verified = (chk.returncode == 0 and "s VERIFIED UNSAT" in chk.stdout)
        psize = os.path.getsize(lrat_path) if os.path.exists(lrat_path) else 0
        with open(lrat_path, "rb") as pf:
            psha = hashlib.sha256(pf.read()).hexdigest()
        res = {
            "oid": oid, "rep": rep, "orbit_size": orb_sz, "units": units,
            "cnf_sha256": cnf_sha, "res": "UNSAT", "solver": "cadical",
            "checker": "cake_lpr", "solve_secs": round(solve_t, 3),
            "check_secs": round(chk_t, 3), "verified": verified,
            "proof_bytes": psize, "proof_sha256": psha,
        }
    else:
        res = {"oid": oid, "rep": rep, "res": f"ERR_{r.returncode}", "solve_secs": round(solve_t, 3)}
    with open(done_path, "w") as f:
        json.dump(res, f, indent=2)
    return res

def main():
    workers = min(4, int(sys.argv[1])) if len(sys.argv) > 1 else 3
    only_open = (len(sys.argv) > 2 and sys.argv[2] == "--open-only")
    B, through, W, nvars, base_clauses = build_base()
    orbits = canonical_orbits()

    # The 9 orbits NOT yet verified by drat-trim in computational/sat/a3_p13_m78/proofs/
    open_reps = {
        (1, 2, 12),
        (1, 2, 4, 7), (1, 2, 4, 11), (1, 2, 8, 10), (1, 2, 8, 12),
        (1, 2, 10, 11), (1, 2, 11, 12), (1, 4, 5, 11), (1, 5, 8, 12),
    }

    jobs = []
    for oid, (rep, osz) in enumerate(orbits):
        if only_open and tuple(rep) not in open_reps:
            continue
        units = units_for_row0(rep, through, W)
        jobs.append((oid, rep, osz, units, nvars, base_clauses, B))

    print(f"Launching {len(jobs)} canonical orbits with {workers} CaDiCaL workers & 1 cake_lpr slot", flush=True)
    t_start = time.time()
    results = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as ex:
        futs = [ex.submit(solve_one, j) for j in jobs]
        for fut in concurrent.futures.as_completed(futs):
            res = fut.result()
            results.append(res)
            print(f"[{len(results)}/{len(jobs)}] orb {res['oid']:02d} {res['rep']}: {res['res']} "
                  f"solve={res.get('solve_secs')}s "
                  + (f"cake_lpr={res.get('verified')} ({res.get('check_secs')}s)" if res['res']=='UNSAT' else str(res.get('check',''))),
                  flush=True)
    results.sort(key=lambda r: r["oid"])
    print(f"FINISHED {len(results)} orbits in {time.time() - t_start:.1f}s", flush=True)

if __name__ == "__main__":
    main()
