#!/usr/bin/env python3
"""usage: check_texts.py CYCENC data/recorded.tsv [WORKDIR]
Runs the Lean program CYCENC for every row and compares the SHA-256 of the file that it writes (all bytes, nothing is
normalised) with the recorded value."""
import csv, hashlib, os, subprocess, sys, tempfile
prog, table = sys.argv[1:3]
work = sys.argv[3] if len(sys.argv) > 3 else tempfile.mkdtemp()
bad = 0
for r in csv.DictReader(open(table), delimiter='\t'):
    out = os.path.join(work, 'text.cnf')
    subprocess.run([prog, r['n'], r['k'], r['sym'], out], check=True)
    data = open(out, 'rb').read()
    h = hashlib.sha256(data).hexdigest()
    ok = h.startswith(r['sha256'])
    bad += not ok
    print(f"n={r['n']} k={r['k']} sym={r['sym']} {len(data)} bytes {h} {'same as recorded' if ok else 'DIFFERENT'}"
          + ('' if len(r['sha256']) == 64 else f" (recorded: {r['sha256']}...)"), flush=True)
    os.remove(out)
print('ALL SAME' if bad == 0 else f'{bad} DIFFERENT')
sys.exit(bad != 0)
