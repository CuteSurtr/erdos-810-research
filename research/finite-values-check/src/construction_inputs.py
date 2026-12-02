#!/usr/bin/env python3
"""construction_inputs.py RESULT EDGES.txt LEDGER1.sqlite LEDGER2.sqlite RESULTS_ROOT : the construction inputs of the first ledger (palette n+1), and the
entries that the two ledgers mark as invalid (negative number of 4-cycles), against the checked witnesses. Keys are rebuilt from the edge lists."""
import sys, sqlite3, json, hashlib, struct
res, edges, l1, l2, root = sys.argv[1:6]; sha = lambda b: hashlib.sha256(b).hexdigest(); op = lambda f: sqlite3.connect(f'file:{f}?mode=ro&immutable=1', uri=True)
R = {l.split(' ', 1)[0]: l for l in open(res)}; a, b = op(l1), op(l2)
neg1 = {h for h, in a.execute("select hash from witnesses where cycles<0")}; neg2 = {h for h, in b.execute("select hash from enc where cycles<0")}
places = 0; keys = set(); hit1 = set()
for path, bn, tn, m, c in a.execute("select path,base_n,target_n,edges,cycles from extension_inputs"):
    d = json.load(open(root + '/' + path)); t = sorted((min(u, v), max(u, v), x) for u, v, x in d['edges'])
    body = struct.pack('<IB', d['n'], 0) + b''.join(struct.pack('<iii', *r) for r in t); key = sha(body + struct.pack('<I', d['n'] + 1))
    if sha(body) in neg1: hit1.add(sha(body))
    w = R[key].split(); assert (int(w[1]), int(w[2]), int(w[3]), int(w[5]), w[6]) == (bn, tn, m, c, '1'); keys.add(key); places += 1
print('construction input places', places, 'distinct graphs', len(keys), '; all present among the checked witnesses with palette n+1, equal numbers of edges and 4-cycles, all rainbow; flagged base entries covered', len(hit1), 'of', len(neg1))
hit2 = set()
for l in open(edges):
    w = l.split(); n, k = int(w[1]), int(w[2])
    if k == n + 1:
        v = list(map(int, w[3:])); h = sha(struct.pack('<IB', n, 0) + struct.pack('<%di' % len(v), *v))
        if h in neg2: hit2.add(h)
print('second ledger: entries marked invalid', len(neg2), '; equal to a checked construction input when read with n+1 colours', len(hit2))
