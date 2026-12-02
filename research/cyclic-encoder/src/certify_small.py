#!/usr/bin/env python3
"""usage: certify_small.py CYCENC TOOLS OUT LO HI [HEAP_MB]
For n = LO .. HI: finds the largest k for which the text (n, k, 3) is satisfiable (solver), re-checks the model as an
explicit graph by enumeration of its four-cycles, and certifies the text (n, k + 1, 3): CaDiCaL --lrat, lrat-trim -a,
cake_lpr (the line "s VERIFIED UNSAT" must be printed, the exit code is not used).  Negative controls for every n:
the proof with one hint line removed and the proof used for the satisfiable text (n, k, 3) must not be accepted.
TOOLS is a folder with cadical, lrat-trim and cake_lpr; OUT gets results.tsv and the
proofs of at most 50 MB (xz)."""
import hashlib, lzma, os, subprocess, sys, time
prog, tools, out, lo, hi = sys.argv[1:6]
heap = sys.argv[6] if len(sys.argv) > 6 else '1500'
os.makedirs(out, exist_ok=True)
def sha(p):
    h = hashlib.sha256()
    with open(p, 'rb') as f:
        while True:
            b = f.read(1 << 22)
            if not b: return h.hexdigest()
            h.update(b)
def text(n, k, name):
    p = os.path.join(out, name)
    subprocess.run([prog, str(n), str(k), '3', p], check=True)
    return p
def solve(cnf, proof=None, want_model=False):
    cmd = [tools + '/cadical', '-q'] + (['--lrat', '--binary=false'] if proof else []) + [cnf] + ([proof] if proof else [])
    r = subprocess.run(cmd, stdout=subprocess.PIPE, timeout=3600)
    assert r.returncode in (10, 20)
    vals = [int(t) for l in r.stdout.decode().splitlines() if l.startswith('v ') for t in l.split()[1:]]
    return r.returncode == 10, vals
def verdict(cnf, proof):
    r = subprocess.run([tools + '/cake_lpr', '--CML_HEAP_SIZE=' + heap, '--CML_STACK_SIZE=300', cnf, proof],
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    lines = r.stdout.decode(errors='replace').splitlines()
    return 's VERIFIED UNSAT' in lines, ' | '.join(lines)[:120]
def check_graph(n, D):
    col = {}
    for d, g in D:
        for i in range(n):
            a, b = i, (i + d) % n
            col[(min(a, b), max(a, b))] = (i + g) % n
    assert len(col) == n * len(D)
    nb = {v: set() for v in range(n)}
    for a, b in col: nb[a].add(b); nb[b].add(a)
    c = lambda a, b: col[(min(a, b), max(a, b))]
    cnt = 0
    for a in range(n):
        for b in nb[a]:
            for x in nb[b]:
                if x == a: continue
                for y in nb[x] & nb[a]:
                    if y == b: continue
                    cnt += 1
                    if len({c(a, b), c(b, x), c(x, y), c(y, a)}) < 4: return None
    return cnt // 8
table = open(os.path.join(out, 'results.tsv'), 'a')
for n in range(int(lo), int(hi) + 1):
    t0 = time.time()
    H = (n + 1) // 2 - 1
    k, D = 0, []
    while k + 1 <= H:
        cnf = text(n, k + 1, 'sat.cnf')
        sat, vals = solve(cnf)
        if not sat: break
        k += 1
        true = {v for v in vals if v > 0}
        D = [(d, g) for d in range(1, H + 1) for g in range(n) if 1 + (d - 1) * n + g in true]
        assert len({d for d, _ in D}) == len(D) >= k
    cycles = check_graph(n, D)
    assert cycles is not None and len(D) >= k
    cnf = text(n, k + 1, f'c_{n}_{k + 1}_3.cnf')
    raw, trim = os.path.join(out, 'raw.lrat'), os.path.join(out, f'c_{n}_{k + 1}_3.lrat')
    sat, _ = solve(cnf, raw)
    assert not sat
    r = subprocess.run([tools + '/lrat-trim', '-a', cnf, raw, trim], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    assert r.returncode in (0, 20) and os.path.getsize(trim) > 0
    ok, line = verdict(cnf, trim)
    # negative controls
    neg1 = neg2 = None
    dam, removed, kept = os.path.join(out, 'damaged.lrat'), False, 0
    with open(trim, 'rb') as f, open(dam, 'wb') as g:
        for l in f:
            if not removed and b' d ' not in l:
                removed = True          # the first derived clause is left out
                continue
            kept += 1
            g.write(l)
    if kept: neg1 = verdict(cnf, dam)[0]
    os.remove(dam)
    weak = text(n, k, 'weak.cnf')
    neg2 = verdict(weak, trim)[0]
    row = [n, k, k + 1, sha(cnf), os.path.getsize(cnf), sha(trim), os.path.getsize(trim),
           'CERTIFIED' if ok else 'NOT', line, 'accepted' if neg1 else 'refused' if neg1 is False else 'trivial proof',
           'accepted' if neg2 else 'refused', len(D), cycles, ' '.join(f'{d}:{g}' for d, g in D), f'{time.time() - t0:.1f}s']
    table.write('\t'.join(map(str, row)) + '\n'); table.flush()
    print(*row, sep='\t', flush=True)
    if os.path.getsize(trim) < 50000000:
        with open(trim, 'rb') as f, lzma.open(trim + '.xz', 'wb', preset=6) as g:
            for b in iter(lambda: f.read(1 << 22), b''): g.write(b)
    for p in (raw, trim, cnf): os.remove(p)
for p in ('sat.cnf', 'weak.cnf'):
    if os.path.exists(os.path.join(out, p)): os.remove(os.path.join(out, p))
