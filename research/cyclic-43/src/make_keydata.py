#!/usr/bin/env python3
"""Read the base CNF clause by clause, check its structure and write the Lean data file KeyData.lean.

usage: make_keydata.py BASE.cnf OUT.lean
The script follows the encoder cycenc.c (n = 43, k = 11, sym = 3) and compares every one of the 410,616 clauses with
the clause that is expected there; only the forbidden differences themselves are read from the file.  For each of the
17,115 forbidden differences it looks for a four-cycle 0, v1, v2, v3 on Z_43 that produces it.  (The Lean side proves
again, in the kernel, that every listed four-cycle produces its difference.)"""
import collections, hashlib, sys
BASE_SHA = "67c8465bc7bb834875a8f5fc599579e3e30c3f1946f0a82f5190990faa74b33e"
N, H, K = 43, 21, 11
X = lambda d, g: 1 + (d - 1) * N + g % N
P = lambda d: H * N + d
raw = open(sys.argv[1], "rb").read()
assert hashlib.sha256(raw).hexdigest() == BASE_SHA
lines = raw.decode("ascii").split("\n")
cl = [tuple(int(x) for x in l.split()[:-1]) for l in lines[3:-1]]
assert len(cl) == 410616
pos, nv = 0, H * N + H
def take(c):
    global pos
    assert cl[pos] == tuple(c), (pos, cl[pos], c)
    pos += 1
def fresh():
    global nv
    nv += 1
    return nv
# 1. presence, at least one offset, at most one offset
for d in range(1, H + 1):
    take([-P(d)] + [X(d, g) for g in range(N)])
    for g in range(N):
        take([-X(d, g), P(d)])
    sp = 0
    for g in range(N):
        x = X(d, g)
        if g < N - 1:
            s = fresh(); take([-x, s])
            if sp:
                take([-sp, s]); take([-sp, -x])
            sp = s
        else:
            take([-sp, -x])
part = {"orbits": pos}
# 2. forbidden differences
Y0 = nv + 1
index, triple_of, keys = {}, [], []
while True:
    c = cl[pos]
    new = None
    if len(c) == 3 and c[2] == nv + 1 and c[0] < 0 and c[1] < 0 and -c[0] <= H * N and -c[1] <= H * N:
        a, b = -c[0] - 1, -c[1] - 1
        da, g0, db, h0 = a // N + 1, a % N, b // N + 1, b % N
        assert g0 == 0
        new = (da, db, -h0 % N)
        y = fresh()
        assert new not in index
        index[new] = len(triple_of); triple_of.append(new)
        for g in range(N):
            take([-X(da, g), -X(db, g - new[2]), y])
        c = cl[pos]
    if not (len(c) <= 3 and c[0] < 0 and Y0 <= -c[0] <= nv and all(x < 0 and H * N < -x <= H * N + H for x in c[1:])):
        break
    idx = -c[0] - Y0
    assert new is None or idx == index[new]
    o = [-x - H * N for x in c[1:]]
    o1, o2 = (0, 0) if not o else (0, o[0]) if len(o) == 1 else (o[0], o[1])
    keys.append(triple_of[idx] + (o1, o2, 1 if new else 0, idx))
    take(c)
part["forbidden differences"] = pos
# 3. at most H - K orbits are absent
m, sp = H - K, None
for i in range(1, H + 1):
    s = [None] + [fresh() for _ in range(m)]
    take([P(i), s[1]])
    if sp:
        for j in range(1, m + 1): take([-sp[j], s[j]])
        for j in range(2, m + 1): take([P(i), -sp[j - 1], s[j]])
        take([P(i), -sp[m]])
    sp = s
part["counter"] = pos
# 4. the first present orbit has offset 0
for d in range(1, H + 1):
    take([-P(d)] + [P(e) for e in range(1, d)] + [X(d, 0)])
part["first offset"] = pos
# 5. lex-leader clauses for the multipliers
done = set()
for u in range(2, N):
    if u in done: continue
    done |= {u, N - u}
    ui, prev = pow(u, -1, N), 0
    for e in range(1, H + 1):
        f = ui * e % N
        f = min(f, N - f)
        if f == e: continue
        pre = [-prev] if prev else []
        take(pre + [P(e), -P(f)])
        if e < H:
            a = fresh(); take(pre + [-P(e), -P(f), a]); take(pre + [P(e), P(f), a]); prev = a
part["lex-leader"] = pos
assert pos == len(cl) and nv == 11446
# four-cycle witnesses
def step(v, w):
    d = (w - v) % N
    return (d, v) if d <= H else (N - d, w)
want, wit = {k[:5] for k in keys}, {}
assert len(want) == len(keys) == 17115 and len(triple_of) == 9030
for v1 in range(1, N):
    for v2 in range(1, N):
        for v3 in range(1, N):
            if len({v1, v2, v3}) < 3: continue
            E = [step(0, v1), step(v1, v2), step(v2, v3), step(v3, 0)]
            for a in range(4):
                for b in range(4):
                    (da, oa), (db, ob) = E[a], E[b]
                    if da < db:
                        oth = sorted({e[0] for e in E} - {da, db})
                        o1, o2 = (0, 0) if not oth else (0, oth[0]) if len(oth) == 1 else (oth[0], oth[1])
                        k = (da, db, (ob - oa) % N, o1, o2)
                        if k in want and k not in wit:
                            wit[k] = (v1, v2, v3, a, b)
assert len(wit) == len(keys)
# Lean file
W = [5, 5, 6, 5, 5, 1, 14, 6, 6, 6, 2, 2]
def pack(k):
    n = s = 0
    for x, w in zip(k, W):
        assert 0 <= x < 2 ** w
        n |= x << s; s += w
    assert s == 63
    return n
nums = [pack(k + wit[k[:5]]) for k in keys]
chunks = [nums[i:i + 500] for i in range(0, len(nums), 500)]
table = 0
for i, (da, db, dl) in enumerate(triple_of):
    table |= (da | db << 5 | dl << 10) << (16 * i)
out = ["/-!\n# Data of the base formula: the forbidden differences in the order of the file\n\n"
       "Every entry packs twelve fields into one number below `2^63` (lowest bits first):\n"
       "`da` 5 bits, `db` 5, `dl` 6, `o1` 5, `o2` 5, `new` 1, `idx` 14, `v1` 6, `v2` 6, `v3` 6, `ea` 2, `eb` 2.\n"
       "Meaning: the offsets of the orbits `da < db` must not differ by `dl` (as `g(da) - g(db)`) when the orbits\n"
       "`o1`, `o2` (0 = none) are present too; `idx` is the number of the auxiliary variable of `(da, db, dl)`, `new`\n"
       "marks its first use; `0, v1, v2, v3` is a four-cycle and `ea`, `eb` are the numbers of its two edges that would\n"
       "get one colour.  Written by `make_keydata.py`.\n-/\n",
       "set_option autoImplicit false\n\nnamespace Cyc43\n"]
for i, c in enumerate(chunks):
    out.append("def keyChunk%d : List Nat := [\n  %s]\n" % (i, ",\n  ".join(", ".join(map(str, c[j:j + 6])) for j in range(0, len(c), 6))))
out.append("/-- The 17,115 forbidden differences. -/\ndef keys : List Nat :=\n  List.flatten [%s]\n"
           % ",\n    ".join(", ".join("keyChunk%d" % i for i in range(j, min(j + 8, len(chunks)))) for j in range(0, len(chunks), 8)))
out.append("/-- The triples `da + 32 db + 1024 dl` of the auxiliary variables, 16 bits each. -/\ndef tripleTable : Nat := 0x%x\n" % table)
out.append("end Cyc43\n")
open(sys.argv[2], "w").write("\n".join(out))
print("clauses accounted for, up to the end of each part:", part)
print("auxiliary triples", len(triple_of), "forbidden differences", len(keys), "four-cycle witnesses", len(wit))
print("with 0/1/2 further orbits:", dict(collections.Counter((k[3] > 0) + (k[4] > 0) for k in keys)))
