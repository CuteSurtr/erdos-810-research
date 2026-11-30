"""Annotate each compact DIMACS clause with its combinatorial justification.

Usage: python3 sixteen/annotate.py
The Lean soundness proof independently checks both generated tables against core.cnf.
"""
from itertools import combinations
from pathlib import Path


HERE = Path(__file__).resolve().parent


def mask(points):
    return sum(1 << point for point in points)


def size(value):
    return bin(value).count('1')


fixed = [mask((0, i + 1, i + 9)) for i in range(4)]
options = [mask(t) for t in combinations(range(1, 16), 3) if t[-1] >= 9]
options = [t for t in options if all(size(t & f) <= 1 for f in fixed)
           and all(size(t | a | b | c) > 7 for a, b, c in combinations(fixed, 3))]
assert len(options) == 319
lookup = {t: i + 1 for i, t in enumerate(options)}
atoms = [(2, i) for i in range(len(options))]
rules = {}


def fresh(*meaning):
    atoms.append(meaning)
    return len(atoms)


def emit(rule, *lits):
    rules[tuple(lits)] = rule


for v in range(1, 16):
    row = [lookup[m] for m in options if (m >> v) & 1]
    wanted = (4 if v < 9 else 3) - sum((m >> v) & 1 for m in fixed)
    zero, one = fresh(0), fresh(1)
    emit((0, 0), -zero)
    emit((0, 1), one)
    prev = [one] + [zero] * (wanted + 1)
    for i, x in enumerate(row):
        after = [one]
        for b in range(1, wanted + 2):
            c = fresh(3, v, i + 1, b)
            for mode, clause in enumerate([(-prev[b], c), (-x, -prev[b - 1], c),
                                           (-c, prev[b], x), (-c, prev[b], prev[b - 1])]):
                emit((1, v, i, b - 1, mode), *clause)
            after.append(c)
        prev = after
    emit((2, v, 0), prev[wanted])
    emit((2, v, 1), -prev[wanted + 1])

k = 0
for start, width in [(1, 4), (5, 4), (13, 3)]:
    for a in range(width):
        for b in range(a):
            p = list(range(16))
            x, y = start + a, start + b
            p[x], p[y] = p[y], p[x]
            if start == 1:
                p[x + 8], p[y + 8] = p[y + 8], p[x + 8]
            guard, lower = (), 0
            for i, t in enumerate(options):
                x, y = i + 1, lookup[mask(p[v] for v in range(16) if (t >> v) & 1)]
                if x == y:
                    continue
                emit((3, k, lower, i, 0), *guard, x, -y)
                marker = fresh(4, k, i + 1)
                emit((3, k, lower, i, 1), *guard, x, y, marker)
                emit((3, k, lower, i, 2), *guard, -x, -y, marker)
                guard, lower = (-marker,), i + 1
            k += 1
assert k == 15 and len(atoms) == 6433


def geometry(ids):
    candidates = [(i + 4, options[i]) for i in ids] + list(enumerate(fixed))
    for (i, s), (j, t) in combinations(candidates, 2):
        if size(s & t) > 1:
            return i, j
    for (i, a), (j, b), (k, c), (l, d) in combinations(candidates, 4):
        if size(a | b | c | d) <= 7:
            return i, j, k, l
    raise ValueError(f'No geometric obstruction in {ids}')


def lines(path, data):
    path.write_text(''.join(' '.join(map(str, values)) + '\n' for values in data))


witnesses = []
with (HERE / 'core.cnf').open() as formula:
    assert formula.readline().split() == ['p', 'cnf', '6433', '21430']
    for line in formula:
        values = tuple(map(int, line.split()))
        assert values[-1] == 0
        lits = values[:-1]
        if lits in rules:
            witnesses.append(rules[lits])
        else:
            assert 2 <= len(lits) <= 4 and all(-319 <= x < 0 for x in lits)
            ids = [-x - 1 for x in lits]
            witnesses.append((4, len(ids), *ids, *geometry(ids)))
assert len(witnesses) == 21430
lines(HERE / 'atoms.txt', atoms)
lines(HERE / 'rules.txt', witnesses)
print(f'{len(atoms)} variable meanings and {len(witnesses)} clause witnesses')
