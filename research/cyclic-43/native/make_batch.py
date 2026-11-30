#!/usr/bin/env python3
"""Write one batch of leaf checks for Lean with native evaluation.

usage: make_batch.py A N --base c_43_11_3.cnf --table leaves.tsv --cores DIR --tools DIR --work DIR --out DIR
Writes OUT/Cyc43Native/BatchA.lean and, for the leaves A .. A+N-1, the files positions and proof that it includes."""
import argparse, hashlib, pathlib, subprocess, sys
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent.parent / "src"))
from certify import BASE_SHA, NC, leaf_cnf, read_table, sha_file

def restrict(lrat, total):
    """positions (0-based) of the used initial clauses, and the derivation renumbered without gaps or deletions"""
    used, steps = set(), []
    with open(lrat, "rb") as f:
        for line in f:
            t = line.split(None, 2)
            if not t or t[0] == b"c" or t[1] == b"d":
                continue
            v = list(map(int, line.split()))
            j = v.index(0, 1)
            assert v[-1] == 0
            hints = v[j + 1:-1]
            for h in hints:
                if 0 < h <= total: used.add(h)
                assert h > 0                       # RUP steps only
            steps.append((v[0], v[1:j], hints))
    order = sorted(used)
    new = {old: i for i, old in enumerate(order, 1)}
    out = []
    for ident, lits, hints in steps:
        assert ident > total and ident not in new
        new[ident] = len(new) + 1
        out.append(" ".join(map(str, [new[ident], *lits, 0, *[new[h] for h in hints], 0])))
    assert not steps[-1][1]                        # ends with the empty clause
    return [i - 1 for i in order], out

def main():
    p = argparse.ArgumentParser()
    p.add_argument("a", type=int); p.add_argument("n", type=int)
    for name in ("base", "table", "cores", "tools", "work", "out"):
        p.add_argument("--" + name, required=True)
    opt = p.parse_args()
    base = pathlib.Path(opt.base).read_bytes()
    assert hashlib.sha256(base).hexdigest() == BASE_SHA
    rows = read_table(opt.table)
    work = pathlib.Path(opt.work); work.mkdir(parents=True, exist_ok=True)
    out = pathlib.Path(opt.out) / "Cyc43Native"; out.mkdir(parents=True, exist_ok=True)
    names = []
    for i in range(opt.a, opt.a + opt.n):
        cnf, drat, lrat = work / "leaf.cnf", work / "leaf.drat", work / "leaf.lrat"
        units = [int(x) for x in rows[i]["units"].split()]
        cnf.write_bytes(leaf_cnf(base, units))
        assert sha_file(cnf) == rows[i]["cnf_sha256"]
        drat.write_bytes((pathlib.Path(opt.cores) / ("%04d.drat" % i)).read_bytes())
        assert sha_file(drat) == rows[i]["drat_sha256"]
        q = subprocess.run([opt.tools + "/drat-trim", str(cnf), str(drat), "-L", str(lrat)], capture_output=True)
        assert q.returncode == 0 and b"s VERIFIED" in q.stdout
        positions, steps = restrict(lrat, NC + len(units))
        (out / ("p%04d.txt" % i)).write_text(" ".join(map(str, positions)))
        (out / ("c%04d.lrat" % i)).write_text("\n".join(steps) + "\n")
        names.append(i)
    L = ["import Cyc43Native.Check", "", "set_option autoImplicit false", "", "namespace Cyc43.Batch%04d" % opt.a, ""]
    for i in names:
        L.append('private def e%04d : Evidence := ⟨%d, include_str "p%04d.txt", include_str "c%04d.lrat"⟩' % (i, i, i, i))
    L += ["", "private def ev : List Evidence := [" + ", ".join("e%04d" % i for i in names) + "]", "",
          "private theorem checked : ev.all accepted = true := by native_decide", "",
          "theorem unsat : ∀ i, %d ≤ i → i < %d → Std.Sat.CNF.Unsat (gen ++ units (cubeAt i)) :=" % (opt.a, opt.a + opt.n),
          "  batch_unsat ev %d %d rfl (by decide) checked" % (opt.a, opt.n), "", "end Cyc43.Batch%04d" % opt.a, "",
          "#print axioms Cyc43.Batch%04d.unsat" % opt.a]
    (out / ("Batch%04d.lean" % opt.a)).write_text("\n".join(L) + "\n")

if __name__ == "__main__":
    main()
