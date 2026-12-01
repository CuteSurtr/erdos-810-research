#!/usr/bin/env python3
"""Negative controls: damaged proofs and weakened formulas must not be accepted by cake_lpr; undamaged ones must be.

For some leaves (one or two of every storage kind) the formula and the LRAT proof are made as in certify56.py; then
  damaged proofs     last step removed; a used step removed; first hint of the last step removed; first half only;
                     one literal of the last derived clause that is used in the last step is negated
  weakened formulas  without the cube; one clause of the cube part that the proof uses gets one more literal; one clause of the
                     base formula that the last step (or a step used by it) uses gets one more literal; the proof of one leaf
                     with the formula of another leaf
  the pipeline       a changed literal of the cube and a changed stored proof must end in MISMATCH; a truncated DRAT proof
                     with a matching recorded digest must not be CERTIFIED
and the same for the two cover formulas and the covers of the four closed branches (one clause of the cube part that the proof
uses is weakened).  Of the branch covers only the full formulas are tested here, not the four small ones; "closed" means the status
in the partition table of 24 November 2026.
No solver is run on any formula here.  The complete output of cake_lpr is written to the output file.

usage: controls56.py --base base.cnf --table leaves.tsv --cubes cubes.tsv --cover-lrat cover_full.lrat --tools DIR --work DIR --out FILE.txt
                     [--cover-small-lrat cover_small.lrat] [--branches DIR] --leaves IDX,IDX,... ( --proofs DIR | --archive DIR --coverage DIR --kept DIR )
"""
import argparse, copy, pathlib, shutil, sys, types
import certify56 as c
import cover56 as v
from certify56 import GOOD, NC, NV, leaf_cnf, read_table, run, sha, sha_file

def steps(lines):
    """(position, id, literals, hints) of the addition lines of an LRAT text"""
    out = []
    for i, l in enumerate(lines):
        head = l[:40].split(None, 2)
        if len(head) > 1 and head[1] != b"d" and head[0] != b"c":
            t = l.split()
            j = t.index(b"0", 1)
            out.append((i, t[0], t[1:j], t[j + 1:-1]))
    return out

def damaged(lines, add):
    last = add[-1]
    assert last[2] == []                                  # the last addition is the empty clause
    def without(pos):
        return b"\n".join(l for i, l in enumerate(lines) if i != pos) + b"\n"
    def changed(pos, new):
        return b"\n".join(new if i == pos else l for i, l in enumerate(lines)) + b"\n"
    yield "last step (empty clause) removed", without(last[0])
    ids = {a[1]: a for a in add}
    used = [h for a in add for h in a[3] if h in ids]
    if used:
        victim = ids[used[len(used) // 2]]
        yield "a used step removed (id %s)" % victim[1].decode(), without(victim[0])
    yield "first hint of the last step removed", changed(last[0], b" ".join([last[1], b"0", *last[3][1:], b"0"]))
    if len(add) > 4:
        yield "first half of the steps only", b"\n".join(lines[:add[len(add) // 2][0]]) + b"\n"
    inner = [ids[h] for h in last[3] if h in ids and ids[h][2]]
    if inner:
        a = inner[-1]
        flipped = [b"%d" % -int(a[2][0]), *a[2][1:]]
        yield "one literal of a step that the last step uses is negated (id %s)" % a[1].decode(), changed(a[0], b" ".join([a[1], *flipped, b"0", *a[3], b"0"]))

def clause_lines(cnf):
    """positions of the clause lines"""
    return [i for i, l in enumerate(cnf) if l and l[:1] not in b"cp"]

def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    for name in ("base", "table", "cubes", "cover-lrat", "tools", "work", "out"):
        p.add_argument("--" + name, required=True, type=pathlib.Path)
    for name in ("proofs", "archive", "coverage", "kept"):
        p.add_argument("--" + name, type=pathlib.Path)
    p.add_argument("--leaves", required=True)
    p.add_argument("--cover-small-lrat", type=pathlib.Path)
    p.add_argument("--branches", type=pathlib.Path, help="folder with branchK_full.lrat")
    p.add_argument("--heap", type=int, default=3000)
    p.add_argument("--stack", type=int, default=600)
    p.add_argument("--limit", type=int, default=1800)
    p.add_argument("--zstd", default="zstd")
    opt = p.parse_args()
    opt.tools, opt.work = opt.tools.resolve(), opt.work.resolve()
    opt.work.mkdir(parents=True, exist_ok=True)
    base = opt.base.read_bytes()
    assert sha(base) == c.BASE_SHA
    rows = {int(r["idx"]): r for r in read_table(opt.table)}
    decode, out = c.Decoder(base), open(opt.out, "w")
    bad, count = [0], [0, 0]
    def note(text):
        out.write(text + "\n"); out.flush()
        print(text.strip().split("\n")[0], flush=True)
    def tell(what, accepted, expect, detail):
        count[expect] += 1
        ok = accepted == expect
        bad[0] += not ok
        note("%s %s: %s\n%s" % ("ok  " if ok else "BAD ", what, "ACCEPTED" if accepted else "NOT ACCEPTED", detail))
    def cake(what, cnf, lrat, expect):
        code, cpu, wall, peak = run([opt.tools / "cake_lpr", "--CML_HEAP_SIZE=%d" % opt.heap, "--CML_STACK_SIZE=%d" % opt.stack, cnf, lrat], opt.work, opt.limit, "cake")
        so, se = (opt.work / "cake.out").read_bytes(), (opt.work / "cake.err").read_bytes()
        low = se.lower()
        why = "" if so == GOOD or not (b"heap" in low or b"stack" in low or code is None or code < 0) else "   NOT A REJECTION: memory, time or signal\n"
        if why and not expect:
            bad[0] += 1
        tell(what, so == GOOD, expect, "   cnf  sha256 %s\n   lrat sha256 %s\n   stdout %r\n   stderr %r\n   exit code %s (not used)\n%s" % (
            sha_file(opt.work / cnf), sha_file(opt.work / lrat), so[:300], se[:300], code, why))
    def controls(name, cnf_bytes, lrat_path, cube_ids, other):
        (opt.work / "good.cnf").write_bytes(cnf_bytes)
        if lrat_path != opt.work / "good.lrat":
            shutil.copyfile(lrat_path, opt.work / "good.lrat")
        cake("%s: undamaged proof, full formula" % name, "good.cnf", "good.lrat", True)
        lines = (opt.work / "good.lrat").read_bytes().split(b"\n")
        assert lines[-1] == b""
        lines = lines[:-1]
        add = steps(lines)
        for what, text in damaged(lines, add):
            (opt.work / "bad.lrat").write_bytes(text)
            cake("%s: %s" % (name, what), "good.cnf", "bad.lrat", False)
        hints = {int(h) for a in add for h in a[3]}
        cnf = cnf_bytes.split(b"\n")
        pos = clause_lines(cnf)
        text_of = {a[1]: a[2] for a in add}
        def weaken(k, a):
            """clause k of the formula, used by step a, gets one more literal, of a variable that does not occur in the step"""
            seen = {abs(int(x)) for x in a[2]}
            for h in a[3]:
                seen |= {abs(int(x)) for x in (cnf[pos[int(h) - 1]].split()[:-1] if int(h) <= len(pos) else text_of[h])}
            free = next(x for x in range(NV, 0, -1) if x not in seen)
            weak = list(cnf)
            weak[pos[k - 1]] = b" ".join(cnf[pos[k - 1]].split()[:-1] + [b"%d" % free, b"0"])
            (opt.work / "weak.cnf").write_bytes(b"\n".join(weak))
        last = add[-1]
        for a in [last] + [x for x in add if x[1] in last[3]]:
            ks = [int(h) for h in a[3] if int(h) <= len(pos) and int(h) not in cube_ids]
            if ks:
                weaken(ks[-1], a)
                cake("%s: clause %d of the formula (used in step %s) weakened by one more literal" % (name, ks[-1], a[1].decode()), "weak.cnf", "good.lrat", False)
                break
        else:
            note("skip %s: no original clause in the last steps" % name)
        used_cube = [k for k in cube_ids if k in hints]
        if used_cube:
            k = used_cube[-1]
            a = next(a for a in add if b"%d" % k in a[3])
            weaken(k, a)
            cake("%s: clause %d of the cube part (%s, used in step %s) weakened by one more literal" % (
                name, k, cnf[pos[k - 1]].decode(), a[1].decode()), "weak.cnf", "good.lrat", False)
            if len(pos) > NC:
                (opt.work / "weak.cnf").write_bytes(base)
                cake("%s: proof used for the base formula without the cube part" % name, "weak.cnf", "good.lrat", False)
        elif cube_ids:
            note("skip %s: the proof uses no clause of the cube part" % name)
        if other:
            what, text, differ = other
            if differ & hints:
                (opt.work / "weak.cnf").write_bytes(text)
                cake("%s: proof used for %s" % (name, what), "weak.cnf", "good.lrat", False)
            else:
                note("skip %s: the proof does not use a clause in which %s differs" % (name, what))
    idxs = [int(x) for x in opt.leaves.split(",")]
    for idx in idxs:
        row = rows[idx]
        name = "leaf %d (%s, %s)" % (idx, row["class"], row["kind"])
        units = [int(x) for x in row["units"].split()]
        cnf = leaf_cnf(base, units)
        assert sha(cnf) == row["cnf_sha256"]
        (opt.work / "leaf.cnf").write_bytes(cnf)
        proof = opt.work / ("leaf." + row["proof_format"].lower())
        c.write_proof(row, opt, decode, proof)
        if row["proof_format"] == "DRAT":
            run([opt.tools / "drat-trim", "leaf.cnf", "leaf.drat", "-L", "leaf.lrat"], opt.work, opt.limit, "drat-trim")
        j = next(i for i in (idx + 1, idx - 1, idx + 2, idx - 2) if i in rows and len(rows[i]["units"].split()) == len(units))
        uj = [int(x) for x in rows[j]["units"].split()]
        differ = {NC + 1 + k for k in range(len(units)) if units[k] != uj[k]}
        controls(name, cnf, opt.work / "leaf.lrat", [NC + 1 + k for k in range(len(units))], ("leaf %d" % j, leaf_cnf(base, uj), differ))
        # the pipeline itself
        sub = copy.copy(opt); sub.work = opt.work / "pipe"; sub.work.mkdir(exist_ok=True)
        flip = dict(row, units=" ".join(str(-u if k == len(units) - 1 else u) for k, u in enumerate(units)))
        r = c.one(flip, base, sub, decode)
        tell("%s: pipeline with the last cube literal negated" % name, r["verdict"] == "CERTIFIED", False, "   verdict %s (%s)" % (r["verdict"], r.get("error")))
        bad[0] += r["verdict"] != "MISMATCH"
        # changed stored proof: a folder in the layout of --proofs with one byte changed
        import lzma
        store = opt.work / "store"; store.mkdir(exist_ok=True)
        data = bytearray(proof.read_bytes()) if row["proof_format"] == "DRAT" else bytearray((opt.work / "leaf.lrat").read_bytes())
        data[len(data) // 2] ^= 1
        (store / ("%05d.%s.xz" % (idx, row["proof_format"].lower()))).write_bytes(lzma.compress(bytes(data), preset=0))
        sub.proofs = store
        r = c.one(row, base, sub, decode)
        tell("%s: pipeline with one bit of the stored proof changed" % name, r["verdict"] == "CERTIFIED", False, "   verdict %s (%s)" % (r["verdict"], (r.get("error") or "")[:60]))
        bad[0] += r["verdict"] != "MISMATCH"
        if row["proof_format"] == "DRAT" and len(data) > 100000:
            cut = proof.read_bytes()
            cut = cut[:len(cut) // 2]
            cut = cut[:cut.rfind(b"\0") + 1]
            (store / ("%05d.drat.xz" % idx)).write_bytes(lzma.compress(cut, preset=0))
            r = c.one(dict(row, proof_sha256=sha(cut)), base, sub, decode)
            tell("%s: pipeline with the first half of the DRAT proof (digest of the record replaced)" % name, r["verdict"] == "CERTIFIED", False,
                 "   verdict %s (%s; drat-trim: %s)" % (r["verdict"], r.get("error"), r.get("drat_trim")))
        for f in store.iterdir():
            f.unlink()
    # the cover formulas and the covers of the four closed branches
    cubes = v.read_cubes(opt.cubes)
    controls("cover (full formula)", v.full_cover(base, cubes), opt.cover_lrat, [NC + 1 + k for k in range(len(cubes))], None)
    if opt.cover_small_lrat:
        small = v.small_cover(base, cubes)
        controls("cover (27 clauses and the cubes)", small, opt.cover_small_lrat, [v.H + 1 + k for k in range(len(cubes))], None)
    if opt.branches:
        import roots56 as w
        for k, branch in enumerate(w.BRANCHES):
            full, small, below = w.formulas(base, cubes, branch)
            n = len(branch) + len(below)
            controls("branch %s (full formula)" % ",".join(branch), full, opt.branches / ("branch%d_full.lrat" % k), [NC + 1 + i for i in range(n)], None)
    note("\n%d undamaged proofs tested (all must be accepted), %d damaged proofs, weakened formulas or misused proofs tested (none may be accepted), unexpected outcomes: %d" % (count[1], count[0], bad[0]))
    sys.exit(1 if bad[0] else 0)

if __name__ == "__main__":
    main()
