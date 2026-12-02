#!/usr/bin/env python3
"""usage: controls.py CYCENC CADICAL MAXN
For n = 3 .. MAXN and every k: is the formula that the Lean program prints satisfiable exactly when k <= kmax(n)?
kmax(n) is found here by an exhaustive search over all sets D of differences and all g with g(min D) = 0 that uses
nothing but the definition: the edges {i, i+d} get the colours i + g(d), and every four-cycle (all a, b, c, d) must have
four different colours.  sym = 0, 1, 2, 3 are all tested."""
import itertools, subprocess, sys
prog, cadical, maxn = sys.argv[1], sys.argv[2], int(sys.argv[3])

def valid(n, D, g):
    col = {}
    for d in D:
        for i in range(n):
            a, b = i, (i + d) % n
            col[(min(a, b), max(a, b))] = (i + g[d]) % n
    assert len(col) == n * len(D)
    nb = {v: set() for v in range(n)}
    for a, b in col: nb[a].add(b); nb[b].add(a)
    c = lambda a, b: col[(min(a, b), max(a, b))]
    for a in range(n):
        for b in nb[a]:
            for x in nb[b]:
                if x == a: continue
                for y in nb[x] & nb[a]:
                    if y == b: continue
                    if len({c(a, b), c(b, x), c(x, y), c(y, a)}) < 4: return False
    return True

def exists(n, k):
    H = (n + 1) // 2 - 1
    if k == 0: return True
    for D in itertools.combinations(range(1, H + 1), k):
        for rest in itertools.product(range(n), repeat=k - 1):
            g = dict(zip(D, (0,) + rest))
            if valid(n, D, g): return True
    return False

def status(n, k, sym):
    subprocess.run([prog, str(n), str(k), str(sym), 'ctl.cnf'], check=True)
    r = subprocess.run([cadical, '-q', 'ctl.cnf'], stdout=subprocess.PIPE).returncode
    assert r in (10, 20)
    return r == 10

bad = 0
for n in range(3, maxn + 1):
    H = (n + 1) // 2 - 1
    kmax = max(k for k in range(H + 1) if exists(n, k))
    for sym in range(4):
        got = [status(n, k, sym) for k in range(H + 2)]
        want = [k <= kmax for k in range(H + 2)]
        ok = got == want
        bad += not ok
        print(f'n={n} H={H} kmax={kmax} sym={sym} satisfiable for k in {[k for k in range(H+2) if got[k]]}', 'ok' if ok else 'WRONG', flush=True)
print('all agree' if bad == 0 else f'{bad} disagreements')
sys.exit(bad != 0)
