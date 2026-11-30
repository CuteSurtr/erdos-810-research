#!/usr/bin/env python3
"""Check the whole package again from the packaged files.

usage (in the package folder):
  python3 src/verify_package.py --tools DIR --work EMPTY_DIR [--workers 2] [--step 1]
DIR must contain the executables drat-trim (from src/third-party/drat-trim.c) and cake_lpr.
  1. SHA256SUMS of all files,
  2. base formula: unpack, SHA-256,
  3. the table: 3,705 rows, the cubes are the list of cubes.txt, and the cubes cover every case,
  4. the stored DRAT proofs: unpack, SHA-256 of each,
  5. cover formula: rebuild, SHA-256, cake_lpr on the stored LRAT proof,
  6. leaves: rebuild every formula, DRAT -> LRAT with drat-trim, cake_lpr (with --step N only every N-th leaf),
     and compare the SHA-256 of every regenerated LRAT file with the table."""
import argparse, hashlib, json, lzma, os, pathlib, subprocess, sys, tarfile
HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from certify import BASE_SHA, GOOD, HEADER, NC, NV, read_table, sha_file

p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
p.add_argument("--tools", required=True)
p.add_argument("--work", required=True)
p.add_argument("--workers", type=int, default=2)
p.add_argument("--step", type=int, default=1)
opt = p.parse_args()
root, work = HERE.parent, pathlib.Path(opt.work)
work.mkdir(parents=True, exist_ok=True)

# 1
n = 0
for line in open(root / "SHA256SUMS"):
    h, name = line.rstrip("\n").split("  ", 1)
    assert sha_file(root / name) == h, name
    n += 1
listed = {l.rstrip("\n").split("  ", 1)[1] for l in open(root / "SHA256SUMS")}
present = {str(f.relative_to(root)) for f in root.rglob("*") if f.is_file() and ".lake" not in f.parts and "__pycache__" not in f.parts}
assert listed == present - {"SHA256SUMS"}, (sorted(listed ^ (present - {"SHA256SUMS"}))[:5])
print("1. SHA256SUMS:", n, "files as listed, no other file", flush=True)
# 2
base = lzma.decompress((root / "data/c_43_11_3.cnf.xz").read_bytes())
assert hashlib.sha256(base).hexdigest() == BASE_SHA and base.count(HEADER) == 1
(work / "c_43_11_3.cnf").write_bytes(base)
print("2. base formula: SHA-256", BASE_SHA, flush=True)
# 3
rows = read_table(root / "data/leaves.tsv")
assert [int(r["idx"]) for r in rows] == list(range(3705))
cubes = [tuple(int(x) for x in r["units"].split()) for r in rows]
listed = [tuple(int(x) for x in l.split()) for l in open(root / "data/cubes.txt")]
assert all(c[-1] == 0 for c in listed) and [c[:-1] for c in listed] == cubes and len(set(cubes)) == 3705
P, X = (lambda d: 903 + d), (lambda d, g: 1 + 43 * (d - 1) + g)
def covered(prefix):
    """every assignment that contains the prefix and satisfies the two presence clauses contains a cube"""
    if prefix in cubeset: return True
    if len(prefix) < 4: return all(covered(prefix + (s * P(len(prefix) + 1),)) for s in (1, -1))
    if prefix[1] == P(2) and prefix[2] == P(3):
        d = len(prefix) - 2                                   # orbit 2, then orbit 3
        return d <= 3 and all(covered(prefix + (X(d, g),)) for g in range(43))
    return False
cubeset = set(cubes)
assert covered(())
for d in (2, 3):
    assert (" ".join(map(str, [-P(d)] + [X(d, g) for g in range(43)] + [0])) + "\n").encode() in base
res = read_table(root / "data/certificates.tsv")
assert [int(r["idx"]) for r in res] == list(range(3705)) and all(r["verdict"] == "CERTIFIED" for r in res)
assert all(a["cnf_sha256"] == b["cnf_sha256"] and a["drat_sha256"] == b["drat_sha256"] for a, b in zip(rows, res))
print("3. table: 3705 rows, all marked CERTIFIED; the cubes cover every case", flush=True)
# 4
cores = work / "cores"
cores.mkdir(exist_ok=True)
for part in sorted((root / "certificates").glob("*.tar.xz")):
    with tarfile.open(part) as t:
        for m in t:
            assert m.isfile() and "/" not in m.name and m.name.endswith(".drat"), m.name
            (cores / m.name).write_bytes(t.extractfile(m).read())
names = sorted(f.name for f in cores.iterdir())
assert names == ["%04d.drat" % i for i in range(3705)]
for r in rows:
    f = cores / ("%04d.drat" % int(r["idx"]))
    assert sha_file(f) == r["drat_sha256"] and f.stat().st_size == int(r["drat_bytes"])
print("4. stored DRAT proofs: 3705 files with the SHA-256 of the table", flush=True)
# 5
subprocess.run([sys.executable, "-B", str(HERE / "make_cover.py"), "--base", str(work / "c_43_11_3.cnf"), "--table",
                str(root / "data/leaves.tsv"), "--cubes", str(root / "data/cubes.txt"), "--out", str(work / "cover.cnf")], check=True)
info = json.loads((root / "data/cover.json").read_text())
(work / "cover.lrat").write_bytes(lzma.decompress((root / "data/cover.lrat.xz").read_bytes()))
assert sha_file(work / "cover.cnf") == info["cnf_sha256"] and sha_file(work / "cover.lrat") == info["lrat_sha256"]
q = subprocess.run([opt.tools + "/cake_lpr", "--CML_HEAP_SIZE=2000", "--CML_STACK_SIZE=500", str(work / "cover.cnf"), str(work / "cover.lrat")], capture_output=True)
assert q.stdout == GOOD, q.stdout
print("5. cover formula: cake_lpr printed", q.stdout.decode().strip(), flush=True)
# 6
expect = work / "expect.jsonl"
with open(expect, "w") as f:
    for r in res:
        f.write(json.dumps({"idx": int(r["idx"]), "lrat_sha256": r["lrat_sha256"]}) + "\n")
out = work / "verdicts.jsonl"
subprocess.run([sys.executable, "-B", str(HERE / "certify.py"), "--base", str(work / "c_43_11_3.cnf"), "--table", str(root / "data/leaves.tsv"),
                "--cores", str(cores), "--tools", opt.tools, "--work", str(work / "run"), "--out", str(out), "--workers", str(opt.workers),
                "--step", str(opt.step), "--expect", str(expect)], check=True)
got = {}
for l in open(out):
    r = json.loads(l)
    got[r["idx"]] = r
todo = set(range(0, 3705, opt.step))
good = [i for i in todo if i in got and got[i]["verdict"] == "CERTIFIED"]
same = [i for i in todo if i in got and got[i].get("same_lrat_as_first_run")]
print("6. leaves: %d of %d accepted by cake_lpr, %d LRAT files with the SHA-256 of the table" % (len(good), len(todo), len(same)))
if len(good) != len(todo):
    sys.exit("NOT ALL LEAVES WERE ACCEPTED")
print("PACKAGE VERIFIED" if opt.step == 1 else "PACKAGE VERIFIED (sample of the leaves)")
