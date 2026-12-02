#!/usr/bin/env python3
"""usage: make_colourings.py data/colourings.tsv OUT_LEAN
Writes Colourings.lean (n <= 36) and ColouringsBig.lean from the table of colourings."""
import csv, os, sys
table, out = sys.argv[1:3]
rows = [(int(r['n']), int(r['orbits']), [tuple(map(int, t.split(':'))) for t in r['colouring'].split()])
        for r in csv.DictReader(open(table), delimiter='\t')]
def lst(w): return '[' + ', '.join(f'({d}, {g})' for d, g in w) + ']'
def wrap(prefix, s):
    out, cur = [], prefix
    for t in s.split(' '):
        if len(cur) + len(t) > 118: out.append(cur.rstrip()); cur = '    '
        cur += t + ' '
    return '\n'.join(out + [cur.rstrip()])
def module(title, rows, imp, small):
    t = f'import {imp}\n\n/-!\n# {title}\n\nMade by `src/make_colourings.py` from `data/colourings.tsv`.  Every list is checked in the kernel.\n-/\n\nset_option autoImplicit false\n\nnamespace CycEnc\n\n'
    for n, k, w in rows:
        t += wrap(f'def colouring{n} : List (Nat × Nat) :=\n  ', lst(w)) + '\n\n'
        t += f'theorem colouring{n}_ok : witnessOK {n} {k} colouring{n} = true := by decide +kernel\n\n'
    if small:
        ns = [n for n, _, _ in rows]
        assert ns == list(range(ns[0], ns[-1] + 1))
        t += '/-- The number of orbits of the colourings. -/\ndef kmax : Nat → Nat\n' + ''.join(f'  | {n} => {k}\n' for n, k, _ in rows) + '  | _ => 0\n\n'
        t += '/-- The colourings. -/\ndef colouring : Nat → List (Nat × Nat)\n' + ''.join(f'  | {n} => colouring{n}\n' for n in ns) + '  | _ => []\n\n'
        t += f'theorem colouring_ok : ∀ n, {ns[0]} ≤ n → n ≤ {ns[-1]} → witnessOK n (kmax n) (colouring n) = true := by\n  intro n h1 h2\n'
        t += wrap('  have h : ', ' ∨ '.join(f'n = {n}' for n in ns) + ' := by omega') + '\n'
        t += wrap('  rcases h with ', ' | '.join('rfl' for _ in ns)) + '\n'
        t += ''.join(f'  · exact colouring{n}_ok\n' for n in ns) + '\n'
    t += 'end CycEnc\n\n' + ('#print axioms CycEnc.colouring_ok\n' if small else ''.join(f'#print axioms CycEnc.colouring{n}_ok\n' for n, _, _ in rows))
    return t
lo = [r for r in rows if r[0] <= 36]
hi = [r for r in rows if r[0] > 36]
open(os.path.join(out, 'Colourings.lean'), 'w').write(module(f'Colourings for {lo[0][0]} to {lo[-1][0]} vertices', lo, 'CycEnc.Witness', True))
open(os.path.join(out, 'ColouringsBig.lean'), 'w').write(module('Colourings for ' + ', '.join(str(r[0]) for r in hi) + ' vertices', hi, 'CycEnc.Witness', False))
