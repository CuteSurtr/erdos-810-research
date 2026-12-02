#!/usr/bin/env python3
"""sweep.py KNOWN_CYCLIC KNOWN_EDGES OUTPREFIX DIR... : independent sweep of every JSON file below the given folders, without using any catalog.
Every nonempty table of integer triples whose order n is known (a decimal key of its dictionary, or the number "n" next to it) is taken as an edge
list (u, v, colour); every table of integer pairs under a decimal key, or in a list called
normal_forms, as a list of orbits (d, g). The palette is n, or "k" when the document has
the same "n" and a larger "k", or n+1 for an extension input (file name input.json). Distinct tables that are not among the known witnesses are
written to OUTPREFIX_edges.txt and OUTPREFIX_cyclic.txt together with one place each (OUTPREFIX_places.tsv)."""
import sys, os, json, hashlib, struct
from collections import Counter
kc, ke, pre, *dirs = sys.argv[1:]
known = {l.split(' ', 1)[0] for f in (kc, ke) for l in open(f)}
sha = lambda b: hashlib.sha256(b).hexdigest()
seen = set(); cnt = Counter(); new_e, new_c, place = {}, {}, {}; foundkeys = set(); byk = Counter()
def rows_ok(v, w): return v and all(type(r) is list and len(r) == w and all(type(z) is int for z in r) for r in v)
def walk(doc, v, at, name):
    if type(v) is list:
        if v and type(v[0]) is list:
            if rows_ok(v, 3): table(doc, v, at, name, 3); return
            if rows_ok(v, 2): table(doc, v, at, name, 2); return
        for i, x in enumerate(v):
            if type(x) in (list, dict): walk(doc, x, at + [i], name)
    else:
        for q, x in v.items():
            if type(x) in (list, dict): walk(v, x, at + [q], name)
def table(par, v, at, name, w):
    cnt[f'tables{w}'] += 1
    last = at[-1] if at else None; n = None
    if type(last) is str and last.isdecimal(): n = int(last)
    elif type(par) is dict and type(par.get('n')) is int: n = par['n']
    if n is None or not 0 < n <= 512: cnt[f'tables{w} without order'] += 1; return
    if w == 3:
        k = n
        if type(par) is dict and par.get('n') == n and type(par.get('k')) is int and par['k'] > n: k = par['k']
        if name == 'input.json': k = max(k, n + 1)
        t = sorted((min(a, b), max(a, b), c) for a, b, c in v)
        try: key = sha(struct.pack('<IB', n, 0) + b''.join(struct.pack('<iii', *r) for r in t) + (struct.pack('<I', k) if k != n else b''))
        except struct.error: cnt['triples out of range'] += 1; return
        cnt['edge tables'] += 1; foundkeys.add(key)
        if key not in known: new_e.setdefault(key, f'{key} {n} {k} ' + ' '.join(f'{a} {b} {c}' for a, b, c in t)); place.setdefault(key, (cur, '/'.join(map(str, at))))
    else:
        if not (type(last) is str and last.isdecimal()) and not (len(at) >= 2 and at[-2] == 'normal_forms'): cnt['pairs that are not orbit lists (other tables)'] += 1; return
        t = sorted((a, b) for a, b in v)
        if any(not 0 < d < n or not 0 <= g < n for d, g in t): cnt['pairs that are not orbits'] += 1; return
        key = sha(struct.pack('<IB', n, 1) + b''.join(struct.pack('<ii', *r) for r in t)); cnt['orbit tables'] += 1; foundkeys.add(key)
        if key not in known: new_c.setdefault(key, f'{key} {n} ' + ' '.join(f'{d} {g}' for d, g in t)); place.setdefault(key, (cur, '/'.join(map(str, at))))
for base in dirs:
    for p, ds, fs in os.walk(base):
        ds[:] = [d for d in ds if d not in ('.lake', '.git', 'venv', '__pycache__', 'node_modules')]
        for f in fs:
            if not f.endswith('.json'): continue
            cur = os.path.join(p, f)
            try: raw = open(cur, 'rb').read()
            except OSError: cnt['unreadable'] += 1; continue
            cnt['files'] += 1; h = sha(raw) + ('|input' if f == 'input.json' else '')
            if h in seen: continue
            seen.add(h); cnt['distinct contents'] += 1
            try: doc = json.loads(raw)
            except ValueError: cnt['not JSON'] += 1; continue
            if type(doc) in (list, dict): walk(doc, doc, [], f)
open(pre + '_edges.txt', 'w').write(''.join(new_e[k] + '\n' for k in sorted(new_e)))
open(pre + '_cyclic.txt', 'w').write(''.join(new_c[k] + '\n' for k in sorted(new_c)))
open(pre + '_places.tsv', 'w').write(''.join(f'{k}\t{a}\t{b}\n' for k, (a, b) in sorted(place.items())))
print(dict(cnt)); print('distinct keys found', len(foundkeys), 'of which known', len(foundkeys & known), '; new edge lists', len(new_e), 'new orbit lists', len(new_c), '; known keys not met by the sweep', len(known - foundkeys))
