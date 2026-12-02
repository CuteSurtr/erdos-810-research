#!/usr/bin/env python3
"""xgraphs.py OUTDIR : for the graphs that have no clique certificate (11 of them) a formula "the edges can be coloured with k colours so that every
4-cycle has four colours", with a largest set of pairwise conflicting edges coloured 0, 1, 2, ... (allowed, colours can be renamed), and its proof."""
import os, sys, subprocess
from itertools import combinations
O = sys.argv[1]; os.makedirs(O, exist_ok=True); T = os.environ['TOOLS']
L = [(7, 'FUxvw'), (8, 'GUZurw')] + [(9, g) for g in ('HEjvVp}', 'HEh~fV{', 'HEnffX}', 'HEnfbzm', 'HQjuvp}', 'HQjurzy', 'HQyurzu')] + [(11, 'JCpVvY}|Z}?'), (11, 'JCpVvjmnrz?')]
def g6(s):
    n = ord(s[0]) - 63; bits = ''.join(format(ord(c) - 63, '06b') for c in s[1:]); p = 0; A = [[0] * n for _ in range(n)]; E = []
    for j in range(n):
        for i in range(j):
            if bits[p] == '1': A[i][j] = A[j][i] = 1; E.append((i, j))
            p += 1
    return n, A, E
for num, (k, s) in enumerate(L):
    n, A, E = g6(s); ix = {e: i for i, e in enumerate(E)}; m = len(E); C = [set() for _ in E]
    for a, b, c, d in ((a, b, c, d) for a in range(n) for b in range(n) if A[a][b] for c in range(n) if c != a and A[b][c] for d in range(n) if d not in (a, b) and A[c][d] and A[d][a]):
        q = [ix[min(x, y), max(x, y)] for x, y in ((a, b), (b, c), (c, d), (d, a))]
        for x, y in combinations(q, 2): C[x].add(y); C[y].add(x)
    best = []
    def bk(R, P, X):
        global best
        if len(R) > len(best): best = R[:]
        if len(R) + len(P) <= len(best): return
        u = max(P | X, key=lambda w: len(C[w] & P), default=None)
        for v in sorted(P - (C[u] if u is not None else set())): bk(R + [v], P & C[v], X & C[v]); P = P - {v}; X = X | {v}
    bk([], set(range(m)), set())
    assert len(best) <= k
    cl = [[v * k + c + 1 for c in range(k)] for v in range(m)]
    for x in range(m):
        for y in C[x]:
            if x < y: cl += [[-(x * k + c + 1), -(y * k + c + 1)] for c in range(k)]
    cl += [[v * k + c + 1] for c, v in enumerate(sorted(best))]
    f = f'{O}/x{num:02d}_n{n}_e{m}_k{k}.cnf'
    open(f, 'w').write(f'p cnf {m * k} {len(cl)}\n' + ''.join(' '.join(map(str, c)) + ' 0\n' for c in cl))
    r = subprocess.run([T + '/cadical', '-q', '--lrat', '--binary=false', f, f[:-4] + '.lrat'], capture_output=True, text=True); t = subprocess.run([T + '/lrat-trim', '-a', f, f[:-4] + '.lrat', f[:-4] + '.trim.lrat'], capture_output=True, text=True)
    print(f'{s} n={n} edges={m} k={k} largest clique {len(best)} clauses {len(cl)} cadical exit {r.returncode} trim exit {t.returncode} bytes {os.path.getsize(f[:-4] + ".trim.lrat") if os.path.exists(f[:-4] + ".trim.lrat") else 0}', flush=True)
