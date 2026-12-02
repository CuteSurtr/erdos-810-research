#!/usr/bin/env python3
"""check_a.py CYCLIC.txt EDGES.txt OUT   first checker (Python), method: common neighbours of opposite vertices.
For every witness: simple graph on 0..n-1, colours in 0..k-1; for every pair {a,c} of vertices with t >= 2 common neighbours b the 2t colours
of the edges ab, bc are pairwise different (equivalent to: every 4-cycle a-b-c-d has four different colours). Number of 4-cycles =
half of the sum of t(t-1)/2 over the pairs. One output line per witness:
   key n k m colours_used four_cycles rainbow(1/0) proper(1/0)      proper = edges with a common vertex have different colours"""
import sys
def cyclic(p):                                                    # key n d g d g ...
    key, n = p[0], int(p[1]); v = list(map(int, p[2:])); E = []
    if len(v) % 2 or not v: raise ValueError(key)
    for j in range(0, len(v), 2):
        d, g = v[j], v[j + 1]
        if not (0 < d < n and 0 <= g < n): raise ValueError(key)
        E += [(i, (i + d) % n, (i + g) % n) for i in range(n)]
    return key, n, n, E
def edges(p):                                                     # key n k u v c ...
    key, n, k = p[0], int(p[1]), int(p[2]); v = list(map(int, p[3:]))
    if len(v) % 3: raise ValueError(key)
    return key, n, k, list(zip(v[0::3], v[1::3], v[2::3]))
def check(n, k, E):
    adj = [{} for _ in range(n)]
    for u, v, c in E:
        if not (0 <= u < n and 0 <= v < n) or u == v: return None, 'bad vertex'
        if not 0 <= c < k: return None, 'bad colour'
        if v in adj[u]: return None, 'edge listed twice'
        adj[u][v] = c; adj[v][u] = c
    nb = [list(a.items()) for a in adj]; twice = 0; rainbow = 1
    for a in range(n):
        through = {}
        for b, x in nb[a]:
            for c, y in nb[b]:
                if c > a: through.setdefault(c, []).extend((x, y))
        for l in through.values():
            t = len(l) // 2
            if t >= 2:
                twice += t * (t - 1) // 2
                if len(set(l)) != len(l): rainbow = 0
    if twice % 2: raise ArithmeticError('odd')
    proper = int(all(len(set(a.values())) == len(a) for a in adj))
    return (len(E), len({c for _, _, c in E}), twice // 2, rainbow, proper), None
out = open(sys.argv[3], 'w'); stat = {}
for f, dec in ((sys.argv[1], cyclic), (sys.argv[2], edges)):
    for line in open(f):
        key, n, k, E = dec(line.split()); r, why = check(n, k, E)
        out.write(f'{key} {n} {k} ' + (' '.join(map(str, r)) if r else 'INVALID ' + why) + '\n')
        s = stat.setdefault(dec.__name__, dict(total=0, invalid=0, not_rainbow=0, proper=0)); s['total'] += 1
        if r is None: s['invalid'] += 1
        else: s['not_rainbow'] += 1 - r[3]; s['proper'] += r[4]
print(stat)
