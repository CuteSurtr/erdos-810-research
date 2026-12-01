#!/usr/bin/env python3
"""Certify with cake_lpr that the cubes below the four closed top-level branches cover these branches.

"closed" and "open" mean the status in the partition table of 24 November 2026 only (README, "What is not claimed").
Branches: -1;  1,-2,-3,-4;  1,-2,-3,4;  1,-2,3,-4  (1, 1, 56 and 56 closed cubes, no open cube).  For every branch two formulas:
  full    base formula + unit clauses of the branch + clause of negated literals of every cube below it; proof made here
  small   the 27 clauses "orbit d present -> some offset", the unit clauses and the same clauses of negated literals, as in the
          recorded run of 24 November 2026; the recorded digest and LRAT proof are used
If full is unsatisfiable and every leaf below the branch is unsatisfiable, then base formula + branch is unsatisfiable.

usage: roots56.py --base base.cnf --cubes cubes.tsv --recorded DIR --tools DIR --work DIR --out FILE.json --keep DIR
DIR of --recorded: RootK.lrat.gz and "Partition verification.json"
"""
import argparse, gzip, json, pathlib, shutil
import cover56 as v
from certify56 import BASE_SHA, HEADER, NC, NV, run, sha

BRANCHES = [("-1",), ("1", "-2", "-3", "-4"), ("1", "-2", "-3", "4"), ("1", "-2", "3", "-4")]

def formulas(base, rows, branch):
    """(full, small) formula of a branch"""
    below = [r for r in rows if tuple(r["tokens"][:len(branch)]) == branch]
    assert below and all(r["status"] == "closed" for r in below)
    units = [(v.N * v.H + abs(int(t))) * (1 if int(t) > 0 else -1) for t in branch]
    tail = b"".join(b"%d 0\n" % u for u in units) + b"".join(v.clause([-l for l in r["lits"]]) for r in below)
    n = len(units) + len(below)
    g = v.guards(base)[1]
    full = base.replace(HEADER, b"p cnf %d %d\n" % (NV, NC + n), 1) + tail
    small = b"p cnf %d %d\n" % (NV, len(g) + n) + b"".join(x + b"\n" for x in g) + tail
    return full, small, below

def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    for name in ("base", "cubes", "recorded", "tools", "work", "out", "keep"):
        p.add_argument("--" + name, required=True, type=pathlib.Path)
    p.add_argument("--heap", type=int, default=3000)
    p.add_argument("--stack", type=int, default=600)
    opt = p.parse_args()
    opt.tools, opt.work = opt.tools.resolve(), opt.work.resolve()
    opt.work.mkdir(parents=True, exist_ok=True)
    opt.keep.mkdir(parents=True, exist_ok=True)
    base = opt.base.read_bytes()
    assert sha(base) == BASE_SHA
    rows = v.read_cubes(opt.cubes)
    record = {tuple(x["root"]): x for x in json.loads((opt.recorded / "Partition verification.json").read_text())["cases"]}
    res = []
    for k, branch in enumerate(BRANCHES):
        full, small, below = formulas(base, rows, branch)
        (opt.work / "full.cnf").write_bytes(full)
        (opt.work / "small.cnf").write_bytes(small)
        with gzip.open(opt.recorded / ("Root%d.lrat.gz" % k)) as i, open(opt.work / "small.lrat", "wb") as o:
            shutil.copyfileobj(i, o)
        s = v.check(opt, "small.cnf", "small.lrat")
        s["formula_equals_record"] = s["cnf_sha256"] == record[branch]["cover_formula_sha256"]
        s["proof_equals_record"] = s["lrat_sha256"] == record[branch]["lrat_sha256"]
        code, *_ = run([opt.tools / "cadical", "-q", "--lrat", "--binary=false", "full.cnf", "raw.lrat"], opt.work, 600, "cadical")
        assert code == 20
        run([opt.tools / "lrat-trim", "-a", "full.cnf", "raw.lrat", "full.lrat"], opt.work, 600, "lrat-trim")
        f = v.check(opt, "full.cnf", "full.lrat")
        shutil.copyfile(opt.work / "full.lrat", opt.keep / ("branch%d_full.lrat" % k))
        shutil.copyfile(opt.work / "small.lrat", opt.keep / ("branch%d_small.lrat" % k))
        res.append(dict(branch=",".join(branch), leaves=len(below), leaf_idx=[int(r["idx"]) for r in below], full=f, small=s))
        print(",".join(branch), len(below), "leaves; full:", f["verdict"], "small:", s["verdict"], s["formula_equals_record"], s["proof_equals_record"], flush=True)
    opt.out.write_text(json.dumps(res, indent=1) + "\n")

if __name__ == "__main__":
    main()
