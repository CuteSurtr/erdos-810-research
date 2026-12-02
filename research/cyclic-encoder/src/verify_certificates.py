#!/usr/bin/env python3
"""usage: verify_certificates.py CYCENC CAKE_LPR data/small_n.tsv certificates WORKDIR
Checks the stored proofs of table F again: the formula is written by the Lean program and must have the recorded SHA-256, the
unpacked proof must have the recorded SHA-256, and cake_lpr must print the line "s VERIFIED UNSAT"."""
import csv, hashlib, lzma, os, subprocess, sys
prog, cake, table, certs, work = sys.argv[1:6]
good = n = skipped = 0
for r in csv.DictReader(open(table), delimiter='\t'):
    if r['proof_file'] == 'not stored':
        skipped += 1
        continue
    n += 1
    cnf, proof = os.path.join(work, 'f.cnf'), os.path.join(work, 'f.lrat')
    subprocess.run([prog, r['n'], r['k'], '3', cnf], check=True)
    open(proof, 'wb').write(lzma.open(os.path.join(certs, r['proof_file'])).read())
    a = hashlib.sha256(open(cnf, 'rb').read()).hexdigest() == r['cnf_sha256']
    b = hashlib.sha256(open(proof, 'rb').read()).hexdigest() == r['lrat_sha256']
    out = subprocess.run([cake, '--CML_HEAP_SIZE=1500', '--CML_STACK_SIZE=300', cnf, proof], stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT).stdout.decode(errors='replace').splitlines()
    ok = a and b and 's VERIFIED UNSAT' in out
    good += ok
    print(r['n'], r['k'], 'formula' if a else 'FORMULA DIFFERS', 'proof' if b else 'PROOF DIFFERS', ' | '.join(out), flush=True)
    os.remove(cnf); os.remove(proof)
print(f'{good} of {n} stored certificates accepted; {skipped} without a stored proof')
sys.exit(good != n)
