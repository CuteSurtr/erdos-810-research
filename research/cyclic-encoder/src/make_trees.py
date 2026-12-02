#!/usr/bin/env python3
"""usage: make_trees.py RESULTS OUT_LEAN OUT_DATA
RESULTS is the folder bruteforce/results of the repository.  Reads the public leaf records of the refutations for 44, 47, 48
and 52 vertices, checks that the cubes form a tree, writes the trees as Lean data (TreesSmall.lean, Tree48.lean, Tree52.lean)
and the tables leaves44.tsv, leaves47.tsv, leaves48.tsv, leaves52.tsv (unit literals, recorded SHA-256, variant of the text)."""
import json, os, sys
R, OUT, DATA = sys.argv[1:4]
def load(p): return json.load(open(os.path.join(R, p)))
def walk(node, out):
    if node.get('children'):
        for c in node['children']: walk(c, out)
    else: out.append(([str(x) for x in node.get('cube', node.get('assumptions'))], node))
def load44():
    a, b = [], []
    walk(load('PUSH/N44A/tree.json')['tree'], a)
    walk(load('PUSH/N44B/tree.json')['root'], b)
    a = [(c, v) for c, v in a if 'DELEGATED' not in str(v.get('result'))]
    return [(c, v, 'no comment lines') for c, v in a] + [(c, v, 'comment line with the cube') for c, v in b]
def load48():
    l = []
    for t in load('PUSH2/N48M/tree.json')['tree']: walk(t, l)
    return [(c, v, '') for c, v in l]
def load52():
    l = []
    for t in load('RESUME_20261106/logs/n52-tree.json')['tree']: walk(t, l)
    return [(c, v, '') for c, v in l]
def load47():
    l = []
    for line in open(os.path.join(R, 'PUSH/CERT/logs/proofs.jsonl')):
        r = json.loads(line)
        if r['tag'].startswith('n47C1_cube_') and r['result'].startswith('UNSAT'):
            l.append((r['tag'][len('n47C1_cube_'):].replace('m', '-').split('_'), r, ''))
    return l
def build(n, prefix, cubes):
    if len(cubes) == 1 and cubes[0] == prefix: return [0]
    k = len(prefix)
    assert all(c[:k] == prefix and len(c) > k for c in cubes)
    nx = {c[k] for c in cubes}
    if all(':' in x for x in nx):
        d, = {int(x.split(':')[0]) for x in nx}
        out = [2 * d]
        for g in range(n): out += build(n, prefix + [f'{d}:{g}'], [c for c in cubes if c[k] == f'{d}:{g}'])
        return out
    d, = {abs(int(x)) for x in nx}
    return [2 * d - 1] + build(n, prefix + [str(-d)], [c for c in cubes if c[k] == str(-d)]) \
        + build(n, prefix + [str(d)], [c for c in cubes if c[k] == str(d)])
def lean_list(name, toks, n):
    cs = [toks[i:i + 400] for i in range(0, len(toks), 400)]
    out = []
    for i, c in enumerate(cs):
        lines, cur = [], ''
        for t in c:
            s = f'{t}, '
            if len(cur) + len(s) > 112: lines.append(cur.rstrip()); cur = ''
            cur += s
        lines.append(cur.rstrip().rstrip(','))
        out.append(f'def {name}_{i} : List Nat := [\n  ' + '\n  '.join(lines) + ']\n')
    body = ' ++ ('.join(f'{name}_{i}' for i in range(len(cs))) + ')' * (len(cs) - 1)
    out.append(f'/-- The tree for {n} vertices. -/\ndef {name} : List Nat := {body}\n')
    return '\n'.join(out)
HEAD = '''import CycEnc.Trees

/-!
# %s

Made by `src/make_trees.py` from the public leaf records (bruteforce/results/%s).  The encoding is that of `expand`.
-/

set_option autoImplicit false

namespace CycEnc

'''
def var(n, x):
    if ':' in x:
        d, g = map(int, x.split(':'))
        return 1 + (d - 1) * n + g
    v = int(x)
    return (((n + 1) // 2 - 1) * n + abs(v)) * (1 if v > 0 else -1)
files = {44: ('TreesSmall', load44), 47: ('TreesSmall', load47), 48: ('Tree48', load48), 52: ('Tree52', load52)}
src = {'TreesSmall': ('Trees of the public refutations for 44 and 47 vertices', 'PUSH/N44A/tree.json, PUSH/N44B/tree.json, PUSH/CERT/logs/proofs.jsonl'),
       'Tree48': ('Tree of the public refutation for 48 vertices', 'PUSH2/N48M/tree.json'),
       'Tree52': ('Tree of the public refutation for 52 vertices', 'RESUME_20261106/logs/n52-tree.json')}
text, ends = {}, {}
for n, (f, fun) in files.items():
    L = fun()
    cubes = [c for c, _, _ in L]
    toks = build(n, [], cubes)
    assert toks.count(0) == len(cubes) == len({tuple(c) for c in cubes})
    assert all(v.get('checker_verdict', v.get('verdict')) == 's VERIFIED UNSAT' for _, v, _ in L)
    text[f] = text.get(f, HEAD % src[f]) + lean_list(f'tree{n}', toks, n) + '\n'
    ends.setdefault(f, []).append(n)
    with open(os.path.join(DATA, f'leaves{n}.tsv'), 'w') as g:
        g.write('units\tcnf_sha256\tvariant\n')
        for c, v, var_ in L:
            g.write(' '.join(str(var(n, x)) for x in c) + '\t' + v['cnf_sha256'] + '\t' + var_ + '\n')
    print(n, len(cubes), 'leaves', len(toks), 'numbers', 'longest cube', max(map(len, cubes)))
for f, t in text.items():
    t += ''.join(f'theorem tree{n}_ok : treeOK {n} 12 tree{n} = true := by decide +kernel\n\n' for n in ends[f])
    t += 'end CycEnc\n\n' + ''.join(f'#print axioms CycEnc.tree{n}_ok\n' for n in ends[f])
    open(os.path.join(OUT, f + '.lean'), 'w').write(t)
