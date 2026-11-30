#!/usr/bin/env python3
"""Compare the DIMACS texts of the Lean statements with the certified files.

usage: check_texts.py --lean-dir lean --table leaves.tsv --cubes cubes.txt --cover-sha SHA256 [--first 0] [--last 3704]
Runs "lake env lean --run Render.lean KIND ..." in the Lean folder (after "lake build").  The texts are evaluated by
the Lean interpreter.  The SHA-256 of the base text, the cover text, the cube list and every leaf text is compared with
the recorded value, for the texts of Base.lean (KIND = included) and of Generator.lean (KIND = generated)."""
import argparse, hashlib, subprocess, sys
from certify import BASE_SHA, read_table

p = argparse.ArgumentParser()
for name in ("lean-dir", "table", "cubes", "cover-sha"):
    p.add_argument("--" + name, required=True)
p.add_argument("--first", type=int, default=0)
p.add_argument("--last", type=int, default=3704)
opt = p.parse_args()
rows = read_table(opt.table)
ok = True
def run(*args):
    return subprocess.Popen(["lake", "env", "lean", "--run", "Render.lean", *args], cwd=opt.lean_dir, stdout=subprocess.PIPE)
def whole(*args):
    r = run(*args)
    data = r.communicate()[0]
    assert r.returncode == 0, args
    return hashlib.sha256(data).hexdigest(), data
for kind in ("included", "generated"):
    h, _ = whole(kind, "base"); print(kind, "base text  ", h, h == BASE_SHA); ok &= h == BASE_SHA
    h, _ = whole(kind, "cover"); print(kind, "cover text ", h, h == opt.cover_sha); ok &= h == opt.cover_sha
    h, data = whole(kind, "cubes"); same = data == open(opt.cubes, "rb").read(); print(kind, "cube list  ", h, same); ok &= same
    r = run(kind, "leaves", str(opt.first), str(opt.last + 1)); n = good = 0
    for i in range(opt.first, opt.last + 1):
        tag, idx, size = r.stdout.readline().split()
        assert tag == b"LEAF" and int(idx) == i
        left, s = int(size), hashlib.sha256()
        while left:
            chunk = r.stdout.read(min(left, 1 << 22))
            assert chunk
            s.update(chunk); left -= len(chunk)
        n += 1; good += s.hexdigest() == rows[i]["cnf_sha256"]
    assert r.stdout.read() == b"" and r.wait() == 0
    print(kind, "leaf texts with the recorded SHA-256:", good, "of", n, flush=True)
    ok &= good == n
print("ALL EQUAL" if ok else "DIFFERENCE FOUND")
sys.exit(0 if ok else 1)
