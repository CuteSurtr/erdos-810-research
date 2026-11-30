#!/usr/bin/env python3
"""Negative controls: damaged proofs, and proofs used with the wrong formula, must not be accepted by cake_lpr.

usage: controls.py --base c_43_11_3.cnf --table leaves.tsv --cores DIR --cover-cnf cover.cnf --cover-lrat cover.lrat
                   --tools DIR --work DIR --out FILE.txt
For some leaves the LRAT proof is made again with drat-trim; the undamaged proof must be accepted, every damaged one
must be refused.  The same is done for the cover proof.  The complete output of cake_lpr is written to the file."""
import argparse, hashlib, pathlib, subprocess, sys
from certify import BASE_SHA, GOOD, NC, leaf_cnf, read_table, sha_file

def additions(lines):
    """(position, id, hints) of the addition lines of an LRAT text"""
    out = []
    for i, l in enumerate(lines):
        t = l.split()
        if len(t) > 1 and t[1] != b"d" and t[0] != b"c":
            j = t.index(b"0", 1)
            out.append((i, t[0], t[j + 1:-1]))
    return out

def damaged(lrat):
    """name -> damaged LRAT text"""
    lines = lrat.split(b"\n")
    assert lines[-1] == b""
    lines = lines[:-1]
    add = additions(lines)
    last = add[-1]
    assert lines[last[0]].split()[1] == b"0"             # the last addition is the empty clause
    yield "last step (empty clause) removed", b"\n".join(l for i, l in enumerate(lines) if i != last[0]) + b"\n"
    ids = {a[1]: a for a in add}
    used = [h for a in add for h in a[2] if h in ids]
    if used:
        victim = ids[used[len(used) // 2]]
        yield "a used step removed (id %s)" % victim[1].decode(), b"\n".join(l for i, l in enumerate(lines) if i != victim[0]) + b"\n"
    t = lines[last[0]].split()
    changed = t[:2] + t[3:] if len(t) > 4 else t[:2] + [b"1", b"0"]
    yield "first hint of the last step removed", b"\n".join(l if i != last[0] else b" ".join(changed) for i, l in enumerate(lines)) + b"\n"
    if len(add) > 4:
        yield "first half of the steps only", b"\n".join(lines[:add[len(add) // 2][0]]) + b"\n"

def main():
    p = argparse.ArgumentParser()
    for name in ("base", "table", "cores", "cover-cnf", "cover-lrat", "tools", "work", "out"):
        p.add_argument("--" + name, required=True)
    opt = p.parse_args()
    base = pathlib.Path(opt.base).read_bytes()
    assert hashlib.sha256(base).hexdigest() == BASE_SHA
    rows = read_table(opt.table)
    work = pathlib.Path(opt.work); work.mkdir(parents=True, exist_ok=True)
    out = open(opt.out, "w")
    bad = [0]; count = [0, 0]
    def run(what, cnf, lrat, expect_good):
        q = subprocess.run([opt.tools + "/cake_lpr", "--CML_HEAP_SIZE=2000", "--CML_STACK_SIZE=500", str(cnf), str(lrat)], capture_output=True)
        accepted = q.stdout == GOOD
        count[expect_good] += 1
        ok = accepted == expect_good
        bad[0] += not ok
        out.write("== %s\n   cnf  sha256 %s\n   lrat sha256 %s\n   stdout %r\n   stderr %r\n   exit code %d (not used)\n   %s, as expected: %s\n"
                  % (what, sha_file(cnf), sha_file(lrat), q.stdout[:400], q.stderr[:400], q.returncode,
                     "ACCEPTED" if accepted else "NOT ACCEPTED", ok))
        print(("ok   " if ok else "BAD  ") + what, flush=True)
    def lrat_of(idx):
        cnf, drat, lrat = work / "leaf.cnf", work / "leaf.drat", work / "leaf.lrat"
        cnf.write_bytes(leaf_cnf(base, [int(x) for x in rows[idx]["units"].split()]))
        assert sha_file(cnf) == rows[idx]["cnf_sha256"]
        drat.write_bytes((pathlib.Path(opt.cores) / ("%04d.drat" % idx)).read_bytes())
        subprocess.run([opt.tools + "/drat-trim", str(cnf), str(drat), "-L", str(lrat)], capture_output=True, check=True)
        return cnf, lrat
    for idx in (0, 6, 575, 1856, 2600, 3704):
        cnf, lrat = lrat_of(idx)
        run("leaf %d: undamaged proof" % idx, cnf, lrat, True)
        for name, text in damaged(lrat.read_bytes()):
            d = work / "damaged.lrat"; d.write_bytes(text)
            run("leaf %d: %s" % (idx, name), cnf, d, False)
        b = work / "base.cnf"; b.write_bytes(base)
        run("leaf %d: proof used for the base formula without the cube" % idx, b, lrat, False)
        other = work / "other.cnf"; j = idx + 1 if idx < 3704 else idx - 1
        uj = [int(x) for x in rows[j]["units"].split()]
        ui = [int(x) for x in rows[idx]["units"].split()]
        other.write_bytes(leaf_cnf(base, uj))
        differ = {NC + 1 + k for k in range(max(len(ui), len(uj))) if ui[k:k + 1] != uj[k:k + 1]}
        hints = {int(h) for a in additions(lrat.read_bytes().split(b"\n")) for h in a[2]}
        if differ & hints:
            run("leaf %d: proof used for leaf %d" % (idx, j), other, lrat, False)
        else:
            note = "leaf %d: proof not tried for leaf %d, because it does not use the unit clause in which the two formulas differ" % (idx, j)
            out.write("== " + note + "\n"); print("skip " + note, flush=True)
    run("cover: undamaged proof", pathlib.Path(opt.cover_cnf), pathlib.Path(opt.cover_lrat), True)
    for name, text in damaged(pathlib.Path(opt.cover_lrat).read_bytes()):
        d = work / "damaged.lrat"; d.write_bytes(text)
        run("cover: %s" % name, pathlib.Path(opt.cover_cnf), d, False)
    b = work / "base.cnf"; b.write_bytes(base)
    run("cover: proof used for the base formula without the cubes", b, pathlib.Path(opt.cover_lrat), False)
    out.write("\n%d undamaged proofs accepted, %d damaged or misused proofs tested, unexpected outcomes: %d\n" % (count[1], count[0], bad[0]))
    print(count[1], "undamaged,", count[0], "damaged or misused; unexpected outcomes:", bad[0])
    sys.exit(1 if bad[0] else 0)

if __name__ == "__main__":
    main()
