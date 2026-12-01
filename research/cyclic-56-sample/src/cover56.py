#!/usr/bin/env python3
"""Certify with cake_lpr that the 19,045 cubes of the recorded partition cover everything.

In the partition table of 24 November 2026 18,760 of these cubes are closed and 285 are open; "closed" and "open" mean the status in
that table only (README, "What is not claimed").

Three formulas, all without any information about which cubes are closed:
  full    the base formula with the clause count raised and the clause of negated literals of every cube (order of cubes.tsv).
          It is unsatisfiable exactly when every model of the base formula satisfies at least one of the 19,045 cubes.
          The proof is made here with CaDiCaL and lrat-trim.
  small   only the 27 clauses "orbit d present -> some offset" of the base formula and the same clauses of negated cubes, in
          the order of the recorded run of 24 November 2026 (closed cubes first).  The recorded formula digest and the
          recorded LRAT proof are used; nothing is solved.  If it is unsatisfiable, so is "full".
  open-only is NOT formed: no statement about the 285 cubes that are open in that table is made or tried.
Besides, the trie of the cubes is examined by a script: at every inner node the next literals must be {d, -d} or, for an orbit d
that is present in the cube, {d:0, ..., d:55}; and an assignment is tested that satisfies no cube at all (it violates a clause
"orbit d present -> some offset"), so the cubes alone, without a clause of the base formula, are not a cover.

usage: cover56.py --base base.cnf --cubes cubes.tsv --recorded-lrat All.lrat.gz --tools DIR --work DIR --out FILE.json [--keep DIR]
"""
import argparse, csv, gzip, hashlib, json, pathlib, shutil
from certify56 import BASE_SHA, GOOD, HEADER, NC, NV, run, sha, sha_file

N, H = 56, 27
RECORDED_CNF = "d8de9883bf26fe48a56634f72d19a9092051a75e21eed85f5aaa02152856cde6"
RECORDED_LRAT = "bece0add5c74874a974445a295cb56ff027db9ee98434d247842f5ce374ba86c"

def trie(cubes):
    """complete split tree?  returns the numbers of leaves and inner nodes and the orbits whose offsets are split"""
    nodes, leaves = {}, {tuple(c) for c in cubes}
    assert len(leaves) == len(cubes)
    for c in leaves:
        for k in range(len(c)):
            nodes.setdefault(c[:k], set()).add(c[k])
    assert not leaves & set(nodes)
    orbits = set()
    for node, nxt in nodes.items():
        if all(":" in t for t in nxt):
            d = {t.split(":")[0] for t in nxt}
            assert len(d) == 1
            d = d.pop()
            assert d in node and nxt == {"%s:%d" % (d, g) for g in range(N)}, node
            assert not any(t.startswith(d + ":") for t in node)
            orbits.add(int(d))
        else:
            d = {t.lstrip("-") for t in nxt}
            assert len(d) == 1
            d = d.pop()
            assert nxt == {d, "-" + d} and not {d, "-" + d} & set(node), node
    return len(leaves), len(nodes), sorted(orbits)

def without_base(rows):
    """number of cubes that the assignment "orbits 1 to 4 present, every other variable false" satisfies (none: without clauses of
    the base formula the cubes are not a cover)"""
    true = {N * H + d for d in (1, 2, 3, 4)}
    return sum(all((abs(l) in true) == (l > 0) for l in r["lits"]) for r in rows)

def read_cubes(path):
    with open(path, newline="") as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    assert len(rows) == 19045
    for r in rows:
        r["lits"] = [int(x) for x in r["units"].split()]
        r["tokens"] = r["cube"].split(",")
    return rows

def clause(lits):
    return b"".join(b"%d " % l for l in lits) + b"0\n"

def full_cover(base, rows, drop=None):
    body = b"".join(clause([-l for l in r["lits"]]) for k, r in enumerate(rows) if k != drop)
    n = len(rows) - (drop is not None)
    return base.replace(HEADER, b"p cnf %d %d\n" % (NV, NC + n), 1) + body

def guards(base):
    """the 27 clauses "orbit d present -> some offset", with their positions (from 0) among the clauses of the base formula"""
    want = {clause([-(N * H + d)] + [1 + (d - 1) * N + g for g in range(N)]).rstrip(b"\n"): d for d in range(1, H + 1)}
    found, pos = {}, 0
    for line in base.splitlines():
        if not line or line[:1] in b"pc":
            continue
        if line in want:
            assert want[line] not in found
            found[want[line]] = pos
        pos += 1
    assert pos == NC and len(found) == H
    return [found[d] for d in range(1, H + 1)], list(want)

def small_cover(base, rows):
    g = guards(base)[1]
    order = [r for r in rows if r["status"] == "closed"] + [r for r in rows if r["status"] == "open"]
    return b"p cnf %d %d\n" % (NV, len(g) + len(order)) + b"".join(x + b"\n" for x in g) + b"".join(clause([-l for l in r["lits"]]) for r in order)

def check(opt, cnf, lrat):
    code, cpu, wall, peak = run([opt.tools / "cake_lpr", "--CML_HEAP_SIZE=%d" % opt.heap, "--CML_STACK_SIZE=%d" % opt.stack, cnf, lrat], opt.work, 3600, "cake")
    out, err = (opt.work / "cake.out").read_bytes(), (opt.work / "cake.err").read_bytes()
    return dict(cnf_sha256=sha_file(opt.work / cnf), cnf_bytes=(opt.work / cnf).stat().st_size, lrat_sha256=sha_file(opt.work / lrat),
                lrat_bytes=(opt.work / lrat).stat().st_size, cake_stdout=out.decode(), cake_stderr=err.decode()[:300], cake_cpu=cpu, cake_mb=peak,
                verdict="CERTIFIED" if out == GOOD else "NOT ACCEPTED")

def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    for name in ("base", "cubes", "recorded-lrat", "tools", "work", "out"):
        p.add_argument("--" + name, required=True, type=pathlib.Path)
    p.add_argument("--keep", type=pathlib.Path, help="folder for the LRAT proof of the full cover formula")
    p.add_argument("--heap", type=int, default=3000, help="MB, cake_lpr --CML_HEAP_SIZE")
    p.add_argument("--stack", type=int, default=600, help="MB, cake_lpr --CML_STACK_SIZE")
    p.add_argument("--full-lrat", type=pathlib.Path, help="use this proof (.lrat.xz) for the full cover formula, solve nothing")
    opt = p.parse_args()
    opt.tools, opt.work = opt.tools.resolve(), opt.work.resolve()
    opt.work.mkdir(parents=True, exist_ok=True)
    base = opt.base.read_bytes()
    assert sha(base) == BASE_SHA
    rows = read_cubes(opt.cubes)
    res = {"cubes": len(rows), "closed": sum(r["status"] == "closed" for r in rows), "open": sum(r["status"] == "open" for r in rows)}
    leaves, inner, orbits = trie([r["tokens"] for r in rows])
    res["trie"] = dict(leaves=leaves, inner_nodes=inner, orbits_with_offset_splits=orbits, complete=True)
    res["cubes_satisfied_by_orbits_1_to_4_present_and_all_else_false"] = without_base(rows)
    pos, _ = guards(base)
    res["guard_positions_from_0"] = pos
    # small formula and recorded proof
    (opt.work / "small.cnf").write_bytes(small_cover(base, rows))
    with gzip.open(opt.recorded_lrat) as i, open(opt.work / "small.lrat", "wb") as o:
        shutil.copyfileobj(i, o)
    res["small"] = check(opt, "small.cnf", "small.lrat")
    res["small"]["formula_equals_record"] = res["small"]["cnf_sha256"] == RECORDED_CNF
    res["small"]["proof_equals_record"] = res["small"]["lrat_sha256"] == RECORDED_LRAT
    print("small", res["small"], flush=True)
    # full formula
    (opt.work / "full.cnf").write_bytes(full_cover(base, rows))
    if opt.full_lrat:
        import lzma
        with lzma.open(opt.full_lrat) as i, open(opt.work / "full.lrat", "wb") as o:
            shutil.copyfileobj(i, o)
    else:
        code, cpu, wall, peak = run([opt.tools / "cadical", "-q", "--lrat", "--binary=false", "full.cnf", "raw.lrat"], opt.work, 3600, "cadical")
        res["full_solver"] = dict(exit=code, stdout=(opt.work / "cadical.out").read_text()[:200], cpu=cpu, mb=peak)
        print("solver", res["full_solver"], flush=True)
        assert code == 20
        code, cpu, wall, peak = run([opt.tools / "lrat-trim", "-a", "full.cnf", "raw.lrat", "full.lrat"], opt.work, 3600, "lrat-trim")
        res["full_trimmer"] = dict(exit=code, cpu=cpu, mb=peak, raw_bytes=(opt.work / "raw.lrat").stat().st_size)
        (opt.work / "raw.lrat").unlink()
    res["full"] = check(opt, "full.cnf", "full.lrat")
    print("full", res["full"], flush=True)
    opt.out.write_text(json.dumps(res, indent=1) + "\n")
    if opt.keep:
        opt.keep.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(opt.work / "full.lrat", opt.keep / "cover_full.lrat")

if __name__ == "__main__":
    main()
