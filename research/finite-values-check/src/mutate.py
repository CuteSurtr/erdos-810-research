#!/usr/bin/env python3
"""mutate.py CYCLIC.txt EDGES.txt OUT_CYC OUT_EDGES : damaged witnesses for the two checkers (seeded, reproducible).
Every damaged edge list has a name  <kind>:<key>:  same4 = one edge of a 4-cycle, found by plain search over four nested loops, takes the colour of
another edge of that 4-cycle (must fail); twice = an edge is listed a second time (must fail); range = a colour k (must fail); vertex = a vertex n
(must fail); recolour = one edge gets a random colour (may or may not fail).  Cyclic: shift = one g is changed at random (may or may not fail);
same = the orbit list gets the translate (d, g) and (d, g+1) of one orbit (must fail, edge defined twice)."""
import sys, random
random.seed(20261201)
cyc = [l.split() for l in open(sys.argv[1])]; ed = [l.split() for l in open(sys.argv[2])]
out = open(sys.argv[3], 'w')
for i in range(3000):
    w = random.choice(cyc); n = int(w[1]); v = list(map(int, w[2:])); kind = 'same' if i % 10 == 0 else 'shift'
    if kind == 'shift': j = 2 * random.randrange(len(v) // 2) + 1; v[j] = (v[j] + random.randrange(1, n)) % n
    else: j = 2 * random.randrange(len(v) // 2); v += [v[j], (v[j + 1] + 1) % n]
    out.write(f'{kind}:{i}:{w[0]} {n} ' + ' '.join(map(str, v)) + '\n')
out = open(sys.argv[4], 'w'); small = [w for w in ed if int(w[1]) <= 128]
for i in range(600):
    w = random.choice(small); n, k = int(w[1]), int(w[2]); v = list(map(int, w[3:])); t = [list(x) for x in zip(v[0::3], v[1::3], v[2::3])]
    kind = ('same4', 'twice', 'range', 'vertex', 'recolour')[i % 5]
    if kind == 'same4':
        col = {}
        for a, b, c in t: col[a, b] = col[b, a] = c
        hit = None; verts = list(range(n)); random.shuffle(verts)
        for a in verts:
            for b in verts:
                if hit: break
                if (a, b) not in col: continue
                for c in verts:
                    if c == a or (b, c) not in col: continue
                    for d in verts:
                        if d != b and d != a and (c, d) in col and (d, a) in col: hit = [(a, b), (b, c), (c, d), (d, a)]; break
                    if hit: break
            if hit: break
        if not hit: kind = 'twice'; t.append(t[0])
        else:
            e, f = random.sample(hit, 2)
            for r in t:
                if {r[0], r[1]} == set(e): r[2] = col[f]
    elif kind == 'twice': r = random.choice(t); t.append([r[1], r[0], r[2]])
    elif kind == 'range': random.choice(t)[2] = k
    elif kind == 'vertex': random.choice(t)[1] = n
    else: random.choice(t)[2] = random.randrange(k)
    out.write(f'{kind}:{i}:{w[0]} {n} {k} ' + ' '.join(' '.join(map(str, r)) for r in t) + '\n')
