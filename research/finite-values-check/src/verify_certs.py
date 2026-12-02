#!/usr/bin/env python3
"""verify_certs.py k LIST.g6 RESULT [RESULT2 ...]   checks every certificate written by m810 -a or decide2 -c, from the definition.
 CLIQUE / K   k+1 different edges of the graph, each two of them on a common 4-cycle (looked up by trying the possible 4-cycles);
 GOOD / C     a colour 0..k-1 for exactly the edges of the graph; every 4-cycle (listed from the definition) has four different colours;
 NOCOL / X    no certificate: the graph is printed, to be refuted separately.
Every graph of the list must occur exactly once in each result file."""
import sys, ast
from itertools import combinations
def g6(s):
    n = ord(s[0]) - 63; v = 0; L = 0
    for ch in s[1:]: v = v << 6 | (ord(ch) - 63); L += 6
    N = [set() for _ in range(n)]; E = []; p = L - 1
    for j in range(n):
        for i in range(j):
            if v >> p & 1: N[i].add(j); N[j].add(i); E.append((i, j))
            p -= 1
    return n, N, E
def together(N, e, f):                                            # is there a 4-cycle containing both edges?
    (a, b), (c, d) = e, f
    if len({a, b, c, d}) == 4: return (d in N[b] and c in N[a]) or (c in N[b] and d in N[a])      # a-b..: cycle a b d c or a b c d
    if a in (c, d): o, x, y = a, b, (d if a == c else c)
    else: o, x, y = b, a, (d if b == c else c)
    return any(z != o for z in N[x] & N[y])
def rainbow(n, N, col):
    for a in range(n):
        for c in range(a + 1, n):
            for b, d in combinations(sorted(N[a] & N[c]), 2):
                if len({col[min(p, q), max(p, q)] for p, q in ((a, b), (b, c), (c, d), (d, a))}) != 4: return False
    return True
k = int(sys.argv[1]); want = [l.strip() for l in open(sys.argv[2]) if l.strip()]; assert len(set(want)) == len(want)
for fn in sys.argv[3:]:
    cnt = dict(clique=0, colouring=0, none=0); seen = set(); none = []
    for line in open(fn):
        w = line.split(); g, kind = w[0], w[1]; assert g not in seen; seen.add(g); n, N, E = g6(g); ES = set(E)
        if kind in ('CLIQUE', 'K'):
            C = [tuple(sorted(map(int, x.split(',')))) for x in w[2:]] if kind == 'K' else [tuple(sorted(x)) for x in ast.literal_eval(w[2])]
            assert len(C) == k + 1 == len(set(C)) and all(e in ES for e in C) and all(together(N, e, f) for e, f in combinations(C, 2)), line; cnt['clique'] += 1
        elif kind in ('GOOD', 'C'):
            T = [tuple(map(int, x.split(','))) for x in w[2:]] if kind == 'C' else [tuple(x) for x in ast.literal_eval(w[2])]
            col = {(min(u, v), max(u, v)): c for u, v, c in T}; assert len(T) == len(col) == len(E) and set(col) == ES and all(0 <= c < k for c in col.values()) and rainbow(n, N, col), line; cnt['colouring'] += 1
        elif kind in ('NOCOL', 'X'): cnt['none'] += 1; none.append(g)
        else: sys.exit('unknown ' + line)
    assert seen == set(want), 'list not covered'
    print(fn.rsplit('/', 1)[-1], 'k', k, 'graphs', len(seen), cnt, 'without certificate:', none)
