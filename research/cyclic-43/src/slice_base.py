#!/usr/bin/env python3
"""Cut the base CNF into the three text pieces that the Lean files include.

usage: slice_base.py BASE.cnf OUTDIR
Clause lines 170 and 339 (the clauses "orbit 2 present -> some offset" and "orbit 3 present -> some offset") are
written by Lean itself; partA = clause lines 1-169, partB = 171-338, partC = 340-410616, each without its last
newline.  The script checks that the pieces put together give back the base CNF byte for byte."""
import hashlib, pathlib, sys
BASE_SHA = "67c8465bc7bb834875a8f5fc599579e3e30c3f1946f0a82f5190990faa74b33e"
raw = pathlib.Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(raw).hexdigest() == BASE_SHA
lines = raw.split(b"\n")
assert lines[-1] == b"" and len(lines) == 3 + 410616 + 1
head, cl = lines[:3], lines[3:-1]
assert head == [b"c map 43 21", b"c keys 17115 subsumed 16821 lex 21", b"p cnf 11446 410616"]
X = lambda d, g: 1 + (d - 1) * 43 + g
pres = lambda d: b" ".join(b"%d" % v for v in [-(903 + d)] + [X(d, g) for g in range(43)] + [0])
assert cl[169] == pres(2) and cl[338] == pres(3)
parts = {"partA.txt": cl[:169], "partB.txt": cl[170:338], "partC.txt": cl[339:]}
out = pathlib.Path(sys.argv[2])
for name, piece in parts.items():
    (out / name).write_bytes(b"\n".join(piece))
a, b, c = ((out / n).read_bytes() for n in ("partA.txt", "partB.txt", "partC.txt"))
again = b"\n".join(head) + b"\n" + a + b"\n" + pres(2) + b"\n" + b + b"\n" + pres(3) + b"\n" + c + b"\n"
assert hashlib.sha256(again).hexdigest() == BASE_SHA
# every clause line is a list of nonzero integers within the variable range, closed by 0
for l in cl:
    t = l.split(b" ")
    assert t[-1] == b"0" and all(0 < abs(int(x)) <= 11446 and x == b"%d" % int(x) for x in t[:-1]) and len(t) > 1
print("pieces written; reassembled SHA-256", BASE_SHA)
