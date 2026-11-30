#!/usr/bin/env python3
"""Write the cover formula: the base CNF with the clause count raised by 3,705 and, for every leaf cube in table
order, the clause of its negated literals (same literal order as the unit lines of the leaf).  The formula is
unsatisfiable exactly when every model of the base CNF satisfies at least one of the 3,705 cubes.

usage: make_cover.py --base c_43_11_3.cnf --table leaves.tsv --out cover.cnf [--cubes cubes.txt]
With --cubes the cubes are read from that file too and must be the same list (file used by the Lean side)."""
import argparse, hashlib, pathlib
from certify import BASE_SHA, HEADER, NC, NV, read_table

def main():
    p = argparse.ArgumentParser()
    for name in ("base", "table", "out"):
        p.add_argument("--" + name, required=True)
    p.add_argument("--cubes")
    opt = p.parse_args()
    base = pathlib.Path(opt.base).read_bytes()
    assert hashlib.sha256(base).hexdigest() == BASE_SHA and base.count(HEADER) == 1
    rows = read_table(opt.table)
    assert [int(r["idx"]) for r in rows] == list(range(3705))
    cubes = [[int(x) for x in r["units"].split()] for r in rows]
    if opt.cubes:
        listed = [[int(x) for x in l.split()] for l in open(opt.cubes)]
        assert all(l[-1] == 0 for l in listed) and [l[:-1] for l in listed] == cubes
    body = b"".join(b"".join(b"%d " % -u for u in c) + b"0\n" for c in cubes)
    data = base.replace(HEADER, b"p cnf %d %d\n" % (NV, NC + len(cubes)), 1) + body
    pathlib.Path(opt.out).write_bytes(data)
    print(hashlib.sha256(data).hexdigest(), len(data), "bytes")

if __name__ == "__main__":
    main()
