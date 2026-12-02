#!/usr/bin/env python3
"""make_controls.py CNFDIR OUTDIR : negative controls for the LRAT certificates (for every formula with n >= 9 and every encoder).
 *_cut      the last added clause (the empty clause) is removed from the proof
 *_flip     one literal of the last non-empty added clause that the final step uses is negated
 *_hint     the hint list of the final step loses its last hint
 *_weak     the proof is unchanged, the formula is weakened without moving any clause number:
            enc1, enc3: the unit clause of the edge counter is replaced by a copy of clause 1; enc2: every clause of the counter is replaced
            by a copy of clause 1 (the counter is the last block of the file)"""
import os, sys, re, subprocess
D, O = sys.argv[1], sys.argv[2]; os.makedirs(O, exist_ok=True)
H = os.path.dirname(os.path.abspath(__file__))
TOOLS = os.environ['TOOLS']
for f in sorted(os.listdir(D)):
    m = re.fullmatch(r'(enc[123])_n(\d+)_e(\d+)_k(\d+)\.cnf', f)
    if not m or int(m[2]) < 9: continue
    enc, n, e, k = m[1], int(m[2]), int(m[3]), int(m[4]); b = f[:-4]
    prf = f'{D}/{b}.trim.lrat'
    if not os.path.exists(prf): continue
    L = open(prf).read().split('\n')
    while L and not L[-1]: L.pop()
    last = max(i for i, l in enumerate(L) if l.split()[1:2] == ['0'])              # "id 0 hints 0": the empty clause
    hints = L[last].split()[2:-1]
    open(f'{O}/{b}_cut.lrat', 'w').write('\n'.join(L[:last] + L[last + 1:]) + '\n')
    X = L[:]; w = X[last].split(); del w[-2]; X[last] = ' '.join(w)
    open(f'{O}/{b}_hint.lrat', 'w').write('\n'.join(X) + '\n')
    X = L[:]; use = set(hints); done = False
    for i in range(last - 1, -1, -1):
        w = X[i].split()
        if w[0] in use and w[1] != 'd' and w[1] != '0':
            w[1] = str(-int(w[1])); X[i] = ' '.join(w); done = True; break
    assert done, b
    open(f'{O}/{b}_flip.lrat', 'w').write('\n'.join(X) + '\n')
    C = open(f'{D}/{f}').read().split('\n')
    p = next(i for i, l in enumerate(C) if l.startswith('p ')); first = p + 1; ncl = int(C[p].split()[3])
    if enc == 'enc3':
        info = open(f'{D}/{b}.info').read(); z = int(re.search(r'cardinality_clause_number=(\d+)', info)[1]); target = [first + z - 1]
    elif enc == 'enc1':
        units = [first + i for i in range(ncl) if len(C[first + i].split()) == 2]   # the only unit clauses: the counter and the colour order of pair 0
        # the counter's unit clause is the only positive unit clause of the file
        target = [i for i in units if int(C[i].split()[0]) > 0]; assert len(target) == 1, (b, target)
    else:
        q = subprocess.run([sys.executable, '-B', '-I', f'{H}/enc2.py', str(n), str(k), str(e), '--nocard'], capture_output=True, text=True).stdout.split('\n')
        q = [l for l in q if l and l[0] not in 'cp']; assert q == C[first:first + len(q)]
        target = list(range(first + len(q), first + ncl))
    for i in target: C[i] = C[first]
    open(f'{O}/{b}_weak.cnf', 'w').write('\n'.join(C))
    rc = subprocess.run([TOOLS + '/cadical', '-q', f'{O}/{b}_weak.cnf'], capture_output=True).returncode
    print(b, 'weakened formula: clauses replaced', len(target), 'cadical exit', rc, '(10 = satisfiable)'); assert rc == 10
