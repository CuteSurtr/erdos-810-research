#!/usr/bin/env python3
"""extract_a.py CYCLIC_CATALOG CYCLIC_ROOT EDGE_CATALOG OUT_CYCLIC OUT_EDGES
Reads the archived JSON files named by the two catalogs, checks their SHA-256, decodes every named witness and writes one line per
distinct witness, sorted by key:
   cyclic:  key n d1 g1 d2 g2 ...            (edges {i, i+d mod n} with colour i+g mod n, colours 0..n-1)
   edges:   key n k u v c u v c ...          (u < v, sorted; colours 0..k-1, vertices 0..n-1)
key = SHA-256 of the archive's binary form, recomputed here and compared with the catalog."""
import sys, json, hashlib, struct, os, re
cat_c, root_c, cat_e, out_c, out_e = sys.argv[1:6]
sha = lambda b: hashlib.sha256(b).hexdigest()
def load(path, want):
    raw = open(path, 'rb').read()
    if sha(raw) != want: sys.exit('hash differs: ' + path)
    return json.loads(raw)
isint = lambda x: type(x) is int
def is_rows(v, w): return isinstance(v, list) and len(v) > 0 and all(isinstance(r, list) and len(r) == w and all(isint(z) for z in r) for r in v)

# ---- cyclic orbit lists: dictionaries whose keys are decimal numbers, values lists of pairs; "normal_forms" lists next to an "n" ----
C = json.load(open(cat_c)); cyc = {}; places = 0; perfile = []
for s in C['sources']:
    doc = load(os.path.join(root_c, s['path']), s['sha256']); found = []
    def numbered(d):
        for key, v in d.items():
            if key.isdecimal() and is_rows(v, 2): found.append((int(key), v))
    if isinstance(doc, dict):
        numbered(doc)
        if s['path'].rsplit('/', 1)[-1] in ('certs.json', 'solutions.json'):
            for v in doc.values():
                if isinstance(v, dict): numbered(v)
        if isint(doc.get('n')):
            for f in doc.get('normal_forms', []):
                if is_rows(f, 2): found.append((doc['n'], f))
    if len(found) != s['orbit_locations']: sys.exit(f"{s['path']}: {len(found)} orbit lists, catalog says {s['orbit_locations']}")
    for n, v in found:
        v = sorted((d, g) for d, g in v)
        key = sha(struct.pack('<IB', n, 1) + b''.join(struct.pack('<ii', d, g) for d, g in v))
        line = f'{key} {n} ' + ' '.join(f'{d} {g}' for d, g in v)
        if cyc.setdefault(key, line) != line: sys.exit('key clash')
    places += len(found); perfile.append((s['path'], len(found)))
assert len(cyc) == C['unique_witnesses'], (len(cyc), C['unique_witnesses'])
assert sha(('\n'.join(sorted(cyc)) + '\n').encode()) == C['order_sha256']
open(out_c, 'w').write('\n'.join(cyc[k] for k in sorted(cyc)) + '\n')
print(f'cyclic: files {len(perfile)}, places {places}, distinct {len(cyc)}, repeated places {places - len(cyc)}; set of keys equals the catalog')

# ---- edge lists ----
def affine(p, beta, sel):           # colour a-1 is the partial map x -> a x + beta(a) from {0..p-1} to {p..2p-1}
    b = {'a2': lambda a: a * a, 'a3': lambda a: a ** 3, 'inv': lambda a: pow(a, p - 2, p), 'zero': lambda a: 0}[beta] if isinstance(beta, str) else (lambda a: beta[a - 1])
    return [[x, p + (a * x + b(a)) % p, a - 1] for a, x in sel]
def fetch(doc, role, label):
    if label == 'sol': return 2 * doc['p'], affine(doc['p'], doc['beta'], [(v // doc['p'] + 1, v % doc['p']) for v in doc['sol']])
    if label in ('edges', 'cert'): return doc['n'], doc[label]
    part = label.split('/'); v = doc
    for q in part: v = v[q]
    return int(part[-1]), v
E = json.load(open(cat_e)); ed = {}; entries = 0; rep = []
for s in E['sources']:
    doc = load(s['path'], s['sha256'])
    for label, want in s['entries'].items():
        entries += 1
        n, v = fetch(doc, s['role'], label)
        if not is_rows(v, 3): sys.exit('not an edge list: ' + s['path'] + ' ' + label)
        k = n
        if s['role'] == 'extension': k = n + 1
        elif not s['role'].startswith('primary:') and doc.get('n') == n and isint(doc.get('k')): k = max(n, doc['k'])
        t = sorted((min(u, w), max(u, w), c) for u, w, c in v)
        key = sha(struct.pack('<IB', n, 0) + b''.join(struct.pack('<iii', *r) for r in t) + (struct.pack('<I', k) if k != n else b''))
        if key != want: sys.exit(f"key differs: {s['path']} {label}")
        line = f'{key} {n} {k} ' + ' '.join(f'{a} {b} {c}' for a, b, c in t)
        if key in ed: rep.append(key)
        if ed.setdefault(key, line) != line: sys.exit('key clash')
assert len(ed) == E['inventory']['unique']
open(out_e, 'w').write('\n'.join(ed[k] for k in sorted(ed)) + '\n')
print(f"edge lists: files {len(E['sources'])}, named entries {entries}, distinct {len(ed)}, repeated {entries - len(ed)}; every key recomputed and equal to the catalog")
