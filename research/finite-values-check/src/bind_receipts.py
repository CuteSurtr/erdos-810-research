#!/usr/bin/env python3
"""bind_receipts.py CYCLIC.txt EDGES.txt GROUPDIR_CYCLIC GROUPDIR_EDGES : the group receipts of 25 November are named by the SHA-256 of the text given to the
earlier checker. Rebuild these texts from the witness files of this check and compare: same groups, same numbers of witnesses."""
import sys, os, json, hashlib
sha = lambda s: hashlib.sha256(s.encode()).hexdigest()
fc, fe, gc, ge = sys.argv[1:5]
rows = []
for l in open(fc):
    w = l.split(); n = int(w[1]); rows.append(f'{w[0]} {n} {n * ((len(w) - 2) // 2)} ' + ' '.join(w[2:]))
rows.sort(); got = {}
for i in range(0, len(rows), 512): got[sha('\n'.join(rows[i:i + 512]) + '\n')] = len(rows[i:i + 512])
have = {f[:-5]: json.load(open(os.path.join(gc, f))) for f in os.listdir(gc) if f.endswith('.json')}
print('cyclic groups rebuilt', len(got), 'receipts', len(have), 'equal names', set(got) == set(have), 'equal counts', all(have[k]['count'] == got[k] for k in got if k in have), 'witnesses', sum(got.values()))
items = []
for l in open(fe):
    w = l.split(); key, n, k = w[0], int(w[1]), int(w[2]); v = list(map(int, w[3:])); t = list(zip(v[0::3], v[1::3], v[2::3])); wd = k.bit_length(); mat = [0] * k; mask = [0] * k; code = []
    for a, b, c in t: mat[a] |= (c + 1) << (b * wd); mask[a] |= 1 << b; mask[b] |= 1 << a; code.append((a * k + b) * k + c)
    items.append((k, len(t), key, f'{key} {n} {k} {len(t)}|' + '|'.join(' '.join(map(str, x)) for x in (mat, mask, code))))
items.sort(); groups = []; g = []; cost = 0
for k, m, key, line in items:
    x = k * k + 8 * m
    if g and (cost + x > 600000 or len(g) >= 64): groups.append(g); g = []; cost = 0
    g.append(line); cost += x
if g: groups.append(g)
got = {sha('\n'.join(g) + '\n'): len(g) for g in groups}
have = {f[:-5]: json.load(open(os.path.join(ge, f))) for f in os.listdir(ge) if f.endswith('.json')}
print('edge-list groups rebuilt', len(got), 'receipts', len(have), 'equal names', set(got) == set(have), 'equal counts', all(have[k]['count'] == got[k] for k in got if k in have), 'witnesses', sum(got.values()))
