#!/usr/bin/env python3
"""usage: sweep.py CYCENC_C CYCENC_LEAN LO HI all|some
Compares the files of the C program and of the Lean program byte for byte, for n = LO .. HI.
all: k in {0, 1, H//2, n/4, H-1, H, H+1} and sym = 0, 1, 2, 3; some: five combinations for every n.
(The C program touches up to 1.4 GB of memory for large n.)"""
import os, subprocess, sys, tempfile
c, l, lo, hi, kind = sys.argv[1:6]
w = tempfile.mkdtemp()
a, b = os.path.join(w, 'c.cnf'), os.path.join(w, 'l.cnf')
bad = cnt = 0
for n in range(int(lo), int(hi) + 1):
    H = (n + 1) // 2 - 1
    q = (n + 3) // 4
    if kind == 'all':
        cases = [(k, s) for k in sorted({0, 1, max(H - 1, 0), H, H + 1, H // 2, max(q, 1)}) for s in range(4)]
    else:
        cases = [(q, 3), (q, 0), (H, 1), (0, 2), (q + 1, 3)]
    for k, s in cases:
        subprocess.run([c, str(n), str(k), str(s), a], check=True, stderr=subprocess.DEVNULL)
        subprocess.run([l, str(n), str(k), str(s), b], check=True)
        same = open(a, 'rb').read() == open(b, 'rb').read()
        cnt += 1
        bad += not same
        print(n, k, s, os.path.getsize(b), 'same' if same else 'DIFFERENT', flush=True)
print(f'{cnt} pairs of files, {bad} different')
sys.exit(bad != 0)
