#!/usr/bin/env python3
"""Certify the 3,705 leaf formulas of the cyclic 43-point base formula with cake_lpr.

For every row of the leaf table
  1. rebuild the leaf CNF (base CNF, clause count raised, one unit clause per cube literal) and compare its
     SHA-256 with the table,
  2. turn the stored DRAT proof into LRAT with drat-trim (untrusted),
  3. run cake_lpr on the FULL leaf CNF and that LRAT file.
A leaf is CERTIFIED only when the standard output of cake_lpr is exactly the line "s VERIFIED UNSAT".
One JSON line per leaf is appended to the output file; finished leaves are skipped on a restart.

usage: certify.py --base c_43_11_3.cnf --table leaves.tsv --cores DIR --tools DIR --work DIR --out FILE.jsonl
                  [--workers 2] [--first 0] [--last 3704] [--step 1] [--expect FILE.jsonl]
--expect compares every regenerated LRAT SHA-256 with an earlier run."""
import argparse, concurrent.futures, hashlib, json, os, pathlib, shutil, subprocess, threading, time

BASE_SHA = "67c8465bc7bb834875a8f5fc599579e3e30c3f1946f0a82f5190990faa74b33e"
NV, NC = 11446, 410616
HEADER = b"p cnf %d %d\n" % (NV, NC)
GOOD = b"s VERIFIED UNSAT\n"

def sha_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while chunk := f.read(1 << 20):
            h.update(chunk)
    return h.hexdigest()

def read_table(path):
    with open(path) as f:
        names = f.readline().rstrip("\n").split("\t")
        return [dict(zip(names, line.rstrip("\n").split("\t"))) for line in f]

def leaf_cnf(base, units):
    return base.replace(HEADER, b"p cnf %d %d\n" % (NV, NC + len(units)), 1) + b"".join(b"%d 0\n" % u for u in units)

def one(row, base, opt, folder):
    idx = int(row["idx"])
    folder.mkdir(parents=True, exist_ok=True)
    cnf, drat, lrat = folder / "leaf.cnf", folder / "leaf.drat", folder / "leaf.lrat"
    units = [int(x) for x in row["units"].split()]
    rec = {"idx": idx, "cube": row["cube"], "verdict": "UNKNOWN"}
    cnf.write_bytes(leaf_cnf(base, units))
    rec["cnf_sha256"] = sha_file(cnf)
    if rec["cnf_sha256"] != row["cnf_sha256"]:
        rec["error"] = "leaf CNF differs from the table"
        return rec
    shutil.copyfile(pathlib.Path(opt.cores) / ("%04d.drat" % idx), drat)
    rec["drat_sha256"] = sha_file(drat)
    if rec["drat_sha256"] != row["drat_sha256"]:
        rec["error"] = "stored DRAT proof differs from the table"
        return rec
    if lrat.exists():
        lrat.unlink()
    t = time.time()
    p = subprocess.run([opt.tools + "/drat-trim", str(cnf), str(drat), "-L", str(lrat)], capture_output=True)
    rec["drat_trim_seconds"] = round(time.time() - t, 3)
    lines = [x.strip() for x in p.stdout.replace(b"\r", b"\n").split(b"\n")]
    rec["drat_trim"] = "s VERIFIED" if b"s VERIFIED" in lines and p.returncode == 0 else "NOT VERIFIED"
    for x in lines:
        if b"lemmas in core using" in x:
            rec["core_lemmas"] = int(x.split()[1])
        if b"RAT lemmas in core" in x:
            rec["rat_lemmas"] = int(x.split()[1])
    if not lrat.is_file():
        rec["error"] = "no LRAT file"
        return rec
    rec["lrat_sha256"], rec["lrat_bytes"] = sha_file(lrat), lrat.stat().st_size
    t = time.time()
    q = subprocess.run([opt.tools + "/cake_lpr", "--CML_HEAP_SIZE=2000", "--CML_STACK_SIZE=500", str(cnf), str(lrat)],
                       capture_output=True)
    rec["cake_lpr_seconds"] = round(time.time() - t, 3)
    rec["cake_lpr_stdout"] = q.stdout.decode("ascii", "replace")[:300]
    rec["cake_lpr_stderr"] = q.stderr.decode("ascii", "replace")[:300]
    # the files that cake_lpr has just read are hashed again
    if sha_file(cnf) != rec["cnf_sha256"] or sha_file(lrat) != rec["lrat_sha256"]:
        rec["error"] = "a file changed during the check"
        return rec
    if q.stdout == GOOD:
        rec["verdict"] = "CERTIFIED"
    return rec

def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    for name in ("base", "table", "cores", "tools", "work", "out"):
        p.add_argument("--" + name, required=True)
    p.add_argument("--workers", type=int, default=2)
    p.add_argument("--first", type=int, default=0)
    p.add_argument("--last", type=int, default=3704)
    p.add_argument("--step", type=int, default=1)
    p.add_argument("--expect")
    opt = p.parse_args()
    base = pathlib.Path(opt.base).read_bytes()
    assert hashlib.sha256(base).hexdigest() == BASE_SHA and base.count(HEADER) == 1
    rows = read_table(opt.table)
    assert [int(r["idx"]) for r in rows] == list(range(3705))
    done = set()
    if os.path.exists(opt.out):
        for line in open(opt.out):
            r = json.loads(line)
            if r["verdict"] == "CERTIFIED":
                done.add(r["idx"])
    expect = {r["idx"]: r for r in map(json.loads, open(opt.expect))} if opt.expect else {}
    todo = [r for r in rows if opt.first <= int(r["idx"]) <= opt.last and (int(r["idx"]) - opt.first) % opt.step == 0
            and int(r["idx"]) not in done]
    local, lock, counter, total = threading.local(), threading.Lock(), [0, 0], [0]
    def run(row):
        if not hasattr(local, "folder"):
            with lock:
                total[0] += 1
                local.folder = pathlib.Path(opt.work) / ("worker%d" % total[0])
        try:
            rec = one(row, base, opt, local.folder)
        except Exception as e:
            rec = {"idx": int(row["idx"]), "verdict": "UNKNOWN", "error": repr(e)[:300]}
        if expect:
            old = expect.get(rec["idx"], {})
            rec["same_lrat_as_first_run"] = rec.get("lrat_sha256") is not None and rec.get("lrat_sha256") == old.get("lrat_sha256")
        with lock, open(opt.out, "a") as f:
            f.write(json.dumps(rec) + "\n")
            f.flush()
            counter[0] += 1
            counter[1] += rec["verdict"] != "CERTIFIED"
            if counter[0] % 100 == 0 or rec["verdict"] != "CERTIFIED":
                print(counter[0], "of", len(todo), "checked,", counter[1], "not certified", flush=True)
    with concurrent.futures.ThreadPoolExecutor(max_workers=opt.workers) as pool:
        list(pool.map(run, todo))
    print("finished:", counter[0], "checked in this run,", counter[1], "not certified", flush=True)

if __name__ == "__main__":
    main()
