#!/usr/bin/env python3
"""positive_controls.py OUTDIR OUT.txt : with one edge less every formula must be satisfiable, for each of the three encoders; the models are decoded
into coloured graphs (format of the edge list files) for the two witness checkers."""
import os, sys, subprocess
H = os.path.dirname(os.path.abspath(__file__)); T = os.environ['TOOLS']; O, OUT = sys.argv[1:3]; os.makedirs(O, exist_ok=True); lines = []
py = [sys.executable, '-B', '-I']
for n, e, k in ((4, 5, 4), (5, 7, 5), (6, 11, 6), (7, 14, 7), (8, 17, 8), (9, 23, 9), (9, 24, 10), (10, 30, 10), (10, 30, 11)):
    for enc in ('enc1', 'enc2', 'enc3'):
        c = f'{O}/{enc}_n{n}_e{e}_k{k}.cnf'
        if enc == 'enc1': subprocess.run(py + [f'{H}/enc1.py', str(n), str(e), '-k', str(k), '-o', c], check=True, capture_output=True)
        elif enc == 'enc2': open(c, 'w').write(subprocess.run(py + [f'{H}/enc2.py', str(n), str(k), str(e)], check=True, capture_output=True, text=True).stdout)
        else: subprocess.run(py + [f'{H}/enc3.py', str(n), str(e), str(k), c] + (['--max'] if n == 10 else []), check=True, capture_output=True)
        r = subprocess.run([T + '/cadical', '-q', c], capture_output=True, text=True); assert r.returncode == 10, (c, r.returncode)
        M = {int(x) for l in r.stdout.splitlines() if l.startswith('v ') for x in l.split()[1:]}
        N = n * (n - 1) // 2; lex = [(i, j) for i in range(n) for j in range(i + 1, n)]; cm = [(i, j) for j in range(n) for i in range(j)]; t = []
        for q, (u, v) in enumerate(cm if enc == 'enc3' else lex):
            if q + 1 in M:
                cs = [x for x in range(k) if (N + x * N + q + 1 if enc == 'enc3' else N + q * k + x + 1) in M]; t.append((u, v, cs[0]))
        assert len(t) >= e
        lines.append(f'{enc}_n{n}_e{e}_k{k} {n} {k} ' + ' '.join(f'{a} {b} {c}' for a, b, c in sorted(t)))
open(OUT, 'w').write('\n'.join(lines) + '\n'); print(len(lines), 'satisfiable formulas decoded')
