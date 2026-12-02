#!/usr/bin/env python3
"""duplicates.py CYCLIC.txt EDGES.txt RESULT : repeated witnesses under increasingly coarse notions of equality."""
import sys
from math import gcd
from collections import defaultdict, Counter
rows = [l.split() for l in open(sys.argv[1])]
norm = defaultdict(list); exact = defaultdict(list)
for w in rows:
    n = int(w[1]); v = list(map(int, w[2:])); o = list(zip(v[0::2], v[1::2]))
    f = sorted((d, g % n) if 2 * d < n else (n - d, (g - d) % n) for d, g in o)        # {i,i+d} with colour i+g is {j,j-d} with colour j+g-d
    exact[n, tuple(f)].append(w[0]); best = None
    for u in range(1, n):
        if gcd(u, n) > 1: continue
        t = sorted((u * d % n, u * g % n) if 2 * (u * d % n) < n else (n - u * d % n, (u * g - u * d) % n) for d, g in f)
        s = t[0][1]; t = tuple((d, (g - s) % n) for d, g in t)
        if best is None or t < best: best = t
    norm[n, best].append(w[0])
print('cyclic witnesses', len(rows), '; distinct coloured graphs', len(exact), '; classes under colour translation and multiplication by units', len(norm))
sz = Counter(len(x) for x in norm.values()); print('  class sizes (size: number of classes)', dict(sorted(sz.items())))
byn = Counter(); cls = Counter()
for (n, _), x in norm.items(): byn[n] += len(x); cls[n] += 1
print('  per n: witnesses / classes', {n: (byn[n], cls[n]) for n in sorted(byn)})
E = [l.split() for l in open(sys.argv[2])]
a, b, c, d = defaultdict(list), defaultdict(list), defaultdict(list), defaultdict(list)
for w in E:
    n, k = int(w[1]), int(w[2]); v = list(map(int, w[3:])); t = list(zip(v[0::3], v[1::3], v[2::3]))
    a[tuple(t)].append((w[0], n, k))
    ren = {}; r = tuple((x, y, ren.setdefault(z, len(ren))) for x, y, z in t); b[n, r].append(w[0])
    c[tuple((x, y) for x, y, z in t)].append(w[0]); d[n, tuple((x, y) for x, y, z in t)].append(w[0])
print('edge lists', len(E), '; distinct sets of coloured edges (n and k ignored)', len(a), '; distinct after renaming colours by first use (same n)', len(b), '; distinct edge sets without colours (same n)', len(d), ', (n ignored)', len(c))
print('  same coloured edges under several keys:', [(len(x), sorted((n, k) for _, n, k in x)) for x in a.values() if len(x) > 1][:40])
