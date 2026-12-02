#!/usr/bin/env python3
"""lean_a.py LEANDIR OUT CLAIMS : decodes every graph witness stored in the Lean modules (packed rows, orbit lists, edge lists).
OUT: "name n k u v c ..." (the format of the edge list file); CLAIMS: "name n bound kind" from the theorem statements.
Packed rows: entry(a,b) for a<b is (rows[a] >> (w b)) mod 2^w; 0 = no edge, x > 0 = colour (x-1) mod n, as in the Lean definition."""
import os, re, sys
D, OUT, CL = sys.argv[1:4]; recs = []; claims = []; notes = []
def files():
    for p, _, fs in sorted(os.walk(D)):
        for f in sorted(fs):
            if f.endswith('.lean'): yield os.path.relpath(os.path.join(p, f), D), open(os.path.join(p, f), encoding='utf8').read()
for rel, s in files():
    mod = rel[:-5].replace(os.sep, '.')
    arrays = {m[1]: [int(x) for x in re.findall(r'\d+', m[2])] for m in re.finditer(r'(?:private )?def (rows\d+|neighbors\d+)\s*:\s*Array ℕ\s*:=\s*#\[([0-9,\s]*)\]', s)}
    classes = {}
    for m in re.finditer(r'(?:private )?def (classes\d+)\s*:[^=]*:=\s*#?\[', s):
        i = m.end() - 1; depth = 0; j = i
        while True:
            ch = s[j]; depth += ch == '['; depth -= ch == ']'; j += 1
            if depth == 0: break
        body = s[i:j]; parts = re.findall(r'\[([^\[\]]*)\]', body)
        classes[m[1]] = [[tuple(map(int, q)) for q in re.findall(r'\((\d+),\s*(\d+)\)', t)] for t in parts]
    for m in re.finditer(r'theorem (\w+)\s*:\s*(\d+) ≤ (?:Erdos810\.)?maxRainbowC4Edges (\d+)\s*:=\s*(by\s+apply ([\w.]+) ([^\n]*)|by\s+certify_orbits (\d+), (\d+),\s*\[([^\]]*)\]|([\w.]+)\s)', s):
        name, M, n = f'{mod}.{m[1]}', int(m[2]), int(m[3])
        if m[5]:
            arg = m[6].split(); w = int(arg[-1]); rows = arrays[arg[0]]; g = []; over = 0
            for a in range(n):
                r = rows[a] if a < len(rows) else 0
                for b in range(a + 1, n):
                    x = (r >> (w * b)) % 2 ** w
                    if x: g.append((a, b, (x - 1) % n)); over += x > n
                stray = r & ((1 << (w * (a + 1))) - 1) or r >> (w * n)
                if stray: notes.append(f'{name}: stray bits in row {a}')
            if over: notes.append(f'{name}: {over} entries above n')
            if len(rows) != n: notes.append(f'{name}: {len(rows)} rows')
            if 'Bitset' in m[5] or 'ColorClass' in m[5]:
                mask = [0] * n
                for a, b, c in g: mask[a] |= 1 << b; mask[b] |= 1 << a
                if arrays[arg[1]] != mask: notes.append(f'{name}: neighbour masks differ from the rows')
            if 'ColorClass' in m[5]:
                cl = [set() for _ in range(n)]
                for a, b, c in g: cl[c] |= {(a, b), (b, a)}
                got = classes[arg[2]]
                if len(got) != n or any(set(x) != y or len(x) != len(y) for x, y in zip(got, cl)): notes.append(f'{name}: colour classes differ from the rows')
            recs.append((name, n, n, g)); claims.append((name, n, M, m[5].split('.')[-2] if '.' in m[5] else m[5]))
        elif m[7]:
            assert int(m[7]) == n; o = re.findall(r'\((\d+),\s*(\d+)\)', m[9]); g = []
            for d, c in o:
                for i in range(n): x, y = i, (i + int(d)) % n; g.append((min(x, y), max(x, y), (i + int(c)) % n))
            recs.append((name, n, n, sorted(g))); claims.append((name, n, M, 'orbits'))
        else: claims.append((name, n, M, 'alias of ' + m[10]))
    for m in re.finditer(r'def (cert(\d+)) : List [^\n]*:=\n((?:.|\n)*?)\]\n', s):
        g = [tuple(map(int, t)) for t in re.findall(r'\(\((\d+), (\d+)\), (\d+)\)', m[3])]; recs.append((f'{mod}.{m[1]}', int(m[2]), int(m[2]), sorted(g)))
        claims.append((f'{mod}.{m[1]}', int(m[2]), len(g), 'list'))
with open(OUT, 'w') as f:
    for name, n, k, g in sorted(recs): f.write(f'{name} {n} {k} ' + ' '.join(f'{a} {b} {c}' for a, b, c in sorted(g)) + '\n')
with open(CL, 'w') as f:
    for c in sorted(claims): f.write(' '.join(map(str, c)) + '\n')
print('witnesses', len(recs), 'theorem statements', len(claims), 'aliases', sum(c[3].startswith('alias') for c in claims), 'notes', notes)
