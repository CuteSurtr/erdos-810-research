#!/usr/bin/env python3
"""claims_check.py REPO RESULT... : every lower bound of the public tables needs a checked witness (the same n, palette at most n, at least as many
edges; for tables with a palette or a number of 4-cycles the same values)."""
import sys, re
repo = sys.argv[1]; R = []
for f in sys.argv[2:]:
    for l in open(f):
        w = l.split()
        if 'INVALID' in l or w[6] != '1': continue
        R.append(tuple(map(int, w[1:6])))                          # n k m used cycles
best = {}
for n, k, m, u, c in R:
    if u <= n: best[n] = max(best.get(n, 0), m)                    # colours can be renumbered 0..used-1, so used <= n is enough
    N = max(n, u); best[N] = max(best.get(N, 0), m)
def report(name, claims):
    miss = [(n, m, best.get(n)) for n, m in claims if best.get(n, 0) < m]; more = [(n, m, best[n]) for n, m in claims if best.get(n, 0) > m]
    print(f'{name}: {len(claims)} bounds, without witness {miss}, of these {len(more)} are exceeded by a checked witness of the same order')
t = open(f'{repo}/bruteforce/RESULTS.md').read()
report('RESULTS.md, October table', [(int(a), int(b)) for a, b in re.findall(r'^\| (\d+) \| [^|]* \| (\d+) \| [\d.]+ \|', t, re.M)])
t = open(f'{repo}/research/hall-reduction/PublishedGraphCatalog.lean').read()
for nm in ('middayBounds', 'eveningBounds'):
    s = re.search(r'def ' + nm + r'[^=]*:=\s*\[([^\]]*)\]', t)[1]; report('Lean list ' + nm, [(int(a), int(b)) for a, b in re.findall(r'\((\d+), (\d+)\)', s)])
s = re.search(r'private def best[^=]*:=\s*\[([^\]]*)\]', t)[1]; report('Lean catalog (83 orders)', [(int(a), int(b)) for a, b in re.findall(r'⟨(\d+), (\d+),', s)])
t = open(f'{repo}/paper/tables/lower_bounds.tex').read(); report('paper/tables/lower_bounds.tex', [(int(a), int(b)) for a, b in re.findall(r'^(\d+) & [^&]* & (\d+) &', t, re.M)])
S = {(n, u, m, c) for n, k, m, u, c in R} | {(n, k, m, c) for n, k, m, u, c in R}; num = lambda x: int(x.replace(',', ''))
t = open(f'{repo}/bruteforce/results/2026-11-21/README.md').read(); q = [tuple(map(num, x)) for x in re.findall(r'^\| (\d+) \| [^|]* \| ([\d,]+) \| (\d+) \| ([\d,]+) \|', t, re.M)]
print('2026-11-21 table (n, edges, colours, 4-cycles):', len(q), 'rows, without witness', [x for x in q if (x[0], x[2], x[1], x[3]) not in S])
t = open(f'{repo}/bruteforce/results/2026-11-21-0600/README.md').read(); q = [tuple(map(num, x)) for x in re.findall(r'^\| (\d+) \| (\d+) \| (\d+) \| ([\d,]+) \|', t, re.M)]
print('2026-11-21-0600 table (n, palette, edges, 4-cycles):', len(q), 'rows, without witness', [x for x in q if x not in S])
print('largest number of edges over the checked witnesses, by order n (palette at most n):'); print(' '.join(f'{n}:{best[n]}' for n in sorted(best)))
