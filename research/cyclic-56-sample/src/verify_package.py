#!/usr/bin/env python3
"""Check this folder again from its own files.

  1. SHA256SUMS: every listed file has the recorded SHA-256 and there is no other file (the ten files certificates/proofs-NN.tar, which
     are not in the public repository, must be in place)
  2. base formula: unpacked, SHA-256; with --cc also written again with the encoder src/cycenc.c
  3. cubes: the digests of all 19,045 formulas "base + cube" are computed again and compared with data/cubes.tsv.xz;
     the 18,760 closed ones must be exactly the rows of data/leaves.tsv.xz; the cubes form a complete split tree
     ("closed" and "open" mean the status in the partition table of 24 November 2026 only)
  4. sample: the order by SHA-256 of "SEED:formula digest" is computed again; the rows of data/results.tsv that belong to the
     sample must be the first 300, 30 and 17 of their classes
  5. cover: both cover formulas and the formulas of the four closed branches are written again, cake_lpr is run on them with the
     stored proofs
  6. leaves: for every packed proof (or every STEP-th) the formula is written again, the proof is unpacked, compared with its
     SHA-256, turned into LRAT with drat-trim, compared with the LRAT SHA-256 of data/results.tsv and checked with cake_lpr

usage: verify_package.py --tools DIR --work EMPTY_DIR [--step N] [--first N] [--cc] [--out FILE.jsonl] [--heap MB --stack MB]
DIR contains the executables drat-trim and cake_lpr.  The work folder needs about 3 GB (unpacked certificates, one leaf).
"""
import argparse, collections, csv, hashlib, json, lzma, os, pathlib, subprocess, sys, tarfile, time
HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(HERE))
import certify56 as c, cover56 as v, roots56 as w
from make_table import SEED, literal

def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--tools", required=True, type=pathlib.Path)
    p.add_argument("--work", required=True, type=pathlib.Path)
    p.add_argument("--step", type=int, default=1)
    p.add_argument("--first", type=int, default=0)
    p.add_argument("--cc", action="store_true")
    p.add_argument("--out", type=pathlib.Path)
    p.add_argument("--heap", type=int, default=3000)
    p.add_argument("--stack", type=int, default=600)
    p.add_argument("--limit", type=int, default=3600)
    opt = p.parse_args()
    opt.tools, opt.work = opt.tools.resolve(), opt.work.resolve()
    opt.work.mkdir(parents=True, exist_ok=True)
    # 1
    listed = {}
    for line in (ROOT / "SHA256SUMS").read_text().splitlines():
        h, name = line.split("  ", 1)
        listed[name] = h
    present = {str(f.relative_to(ROOT)) for f in ROOT.rglob("*") if f.is_file()} - {"SHA256SUMS"}
    assert present == set(listed), (sorted(present ^ set(listed))[:10])
    for name, h in listed.items():
        assert c.sha_file(ROOT / name) == h, name
    print("checksums of", len(listed), "files: ok", flush=True)
    # 2
    base = lzma.decompress((ROOT / "data/c_56_14_3.cnf.xz").read_bytes())
    assert c.sha(base) == c.BASE_SHA and base.count(c.HEADER) == 1
    if opt.cc:
        subprocess.run(["cc", "-O2", "-std=c11", "-o", opt.work / "cycenc", HERE / "cycenc.c"], check=True)
        subprocess.run([opt.work / "cycenc", "56", "14", "3", opt.work / "again.cnf"], check=True)
        assert (opt.work / "again.cnf").read_bytes() == base
        print("base formula written again with the encoder: equal", flush=True)
    (opt.work / "base.cnf").write_bytes(base)
    # 3
    for name in ("cubes.tsv", "leaves.tsv"):
        (opt.work / name).write_bytes(lzma.decompress((ROOT / "data" / (name + ".xz")).read_bytes()))
    cubes = v.read_cubes(opt.work / "cubes.tsv")
    prefix = {}
    for r in cubes:
        u = [literal(t) for t in r["tokens"]]
        assert u == r["lits"]
        n = len(u)
        if n not in prefix:
            prefix[n] = hashlib.sha256(base.replace(c.HEADER, b"p cnf %d %d\n" % (c.NV, c.NC + n), 1))
        h = prefix[n].copy()
        h.update(b"".join(b"%d 0\n" % x for x in u))
        assert h.hexdigest() == r["cnf_sha256"]
    print("cubes:", len(cubes), dict(collections.Counter(r["status"] for r in cubes)), "split tree (leaves, inner nodes, orbits):", v.trie([r["tokens"] for r in cubes]),
          "cubes satisfied by the assignment orbits 1-4 present, all else false:", v.without_base(cubes), flush=True)
    table = {int(r["idx"]): r for r in c.read_table(opt.work / "leaves.tsv")}
    assert {(i, r["cnf_sha256"]) for i, r in table.items()} == {(int(r["idx"]), r["cnf_sha256"]) for r in cubes if r["status"] == "closed"}
    # 4
    results = {int(r["idx"]): r for r in csv.DictReader(open(ROOT / "data/results.tsv", newline=""), delimiter="\t")}
    for cls, n in (("archive", 300), ("streamed", 30), ("extra", 17)):
        order = sorted((r for r in table.values() if r["class"] == cls), key=lambda r: c.sha(("%s:%s" % (SEED, r["cnf_sha256"])).encode()))
        assert [int(r["rank"]) for r in order] == list(range(len(order)))
        assert all(int(r["idx"]) in results for r in order[:n]), cls
        assert all(results[int(r["idx"])]["verdict"] == "CERTIFIED" for r in order[:n]) or print("not all of", cls, "CERTIFIED")
    print("results:", len(results), dict(collections.Counter((r["class"], r["verdict"]) for r in results.values())), flush=True)
    # 5
    for name in ("cover_small", "cover_full"):
        (opt.work / (name + ".lrat")).write_bytes(lzma.decompress((ROOT / "data" / (name + ".lrat.xz")).read_bytes()))
    (opt.work / "cover_small.cnf").write_bytes(v.small_cover(base, cubes))
    (opt.work / "cover_full.cnf").write_bytes(v.full_cover(base, cubes))
    recorded = json.loads((ROOT / "data/cover.json").read_text())
    for name in ("small", "full"):
        r = v.check(opt, "cover_%s.cnf" % name, "cover_%s.lrat" % name)
        assert (r["cnf_sha256"], r["lrat_sha256"]) == (recorded[name]["cnf_sha256"], recorded[name]["lrat_sha256"])
        print("cover", name, repr(r["cake_stdout"]), r["verdict"], flush=True)
    for k, (branch, b) in enumerate(zip(w.BRANCHES, json.loads((ROOT / "data/branches.json").read_text()))):
        full, small, below = w.formulas(base, cubes, branch)
        assert b["branch"] == ",".join(branch) and b["leaf_idx"] == [int(r["idx"]) for r in below]
        for name, text in (("full", full), ("small", small)):
            (opt.work / "branch.cnf").write_bytes(text)
            (opt.work / "branch.lrat").write_bytes(lzma.decompress((ROOT / ("data/branch%d_%s.lrat.xz" % (k, name))).read_bytes()))
            r = v.check(opt, "branch.cnf", "branch.lrat")
            assert (r["cnf_sha256"], r["lrat_sha256"]) == (b[name]["cnf_sha256"], b[name]["lrat_sha256"])
            print("branch", b["branch"], name, repr(r["cake_stdout"]), r["verdict"], flush=True)
        done = sum(results.get(i, {}).get("verdict") == "CERTIFIED" for i in b["leaf_idx"])
        print("branch", b["branch"], "leaves:", b["leaves"], "with the verdict CERTIFIED in data/results.tsv:", done, flush=True)
    # 6
    opt.proofs = opt.work / "proofs"
    opt.proofs.mkdir(exist_ok=True)
    names = []
    for part in sorted((ROOT / "certificates").glob("*.tar")):
        with tarfile.open(part) as t:
            for m in t.getmembers():
                assert m.isfile() and "/" not in m.name
                names.append(m.name)
                (opt.proofs / m.name).write_bytes(t.extractfile(m).read())
    packed = sorted(int(n.split(".")[0]) for n in names)
    assert len(packed) == len(set(packed)) and set(packed) <= set(results)
    print("packed proofs:", len(packed), "of", len(results), "results", flush=True)
    todo, count, same, start = packed[opt.first::opt.step], collections.Counter(), 0, time.time()
    c.one.cpu = sum(os.times()[:4])
    for k, idx in enumerate(todo, 1):
        rec = c.one(table[idx], base, opt, None)
        eq = rec.get("lrat_sha256") == results[idx]["lrat_sha256"]
        rec["same_lrat_as_recorded"] = eq
        count[rec["verdict"]] += 1
        same += eq
        if opt.out:
            with open(opt.out, "a") as f:
                f.write(json.dumps(rec) + "\n")
        if rec["verdict"] != "CERTIFIED" or not eq or k % 25 == 0:
            print(k, "of", len(todo), dict(count), "same LRAT digest:", same, "idx", idx, rec["verdict"], rec.get("error", ""), flush=True)
    print("leaves checked again:", len(todo), dict(count), "same LRAT digest as recorded:", same, "seconds:", round(time.time() - start), flush=True)
    sys.exit(0 if count["CERTIFIED"] == len(todo) == same else 1)

if __name__ == "__main__":
    main()
