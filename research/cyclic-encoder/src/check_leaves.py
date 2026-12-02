#!/usr/bin/env python3
"""usage: check_leaves.py TABLE COVER_SHA256|- COMMAND...
COMMAND (for example: lean/leaves_lean 43) prints the pieces of the leaf texts.  Every leaf text of the table must be among them
with the recorded SHA-256, and no other.  Variants (44 vertices): the recorded file has no comment lines, or it has a
comment line "c cube ..." in front of the p line; the clause lines and the p line are the same."""
import csv, hashlib, re, subprocess, sys
table, cover, cmd = sys.argv[1], sys.argv[2], sys.argv[3:]
rows = {r['units']: r for r in csv.DictReader(open(table), delimiter='\t')}
p = subprocess.Popen(cmd, stdout=subprocess.PIPE)
def need(k):
    b = p.stdout.read(k)
    assert len(b) == k
    return b
tag, size, count = p.stdout.readline().split()
assert tag == b'BODY'
body = need(int(size))
state = {}
def sha(head, tail):
    if head not in state:
        h = hashlib.sha256(head); h.update(body); state[head] = h
    h = state[head].copy(); h.update(tail)
    return h.hexdigest()
good, seen = {}, set()
for i in range(int(count)):
    tag, a, b = p.stdout.readline().split()
    assert tag == b'LEAF'
    head, tail = need(int(a)), need(int(b))
    units = ' '.join(l[:-2] for l in tail.decode().splitlines())
    r = rows[units]
    assert units not in seen
    seen.add(units)
    if r['variant'] == 'no comment lines':
        head = b''.join(l for l in head.splitlines(keepends=True) if not l.startswith(b'c'))
    elif r['variant']:
        n, H = map(int, re.match(rb'c map (\d+) (\d+)\n', head).groups())
        cube = ' '.join(str(abs(v) - n * H) if v > 0 else str(n * H - abs(v)) for v in map(int, units.split()))
        head = head.replace(b'p cnf', b'c cube ' + cube.encode() + b'\np cnf')
    ok = sha(head, tail) == r['cnf_sha256']
    good[(r['variant'], ok)] = good.get((r['variant'], ok), 0) + 1
ok = seen == set(rows) and all(k[1] for k in good)
for (v, o), c in sorted(good.items()):
    print(f"{c} leaf texts: {'recorded SHA-256' if o else 'DIFFERENT'}{' (variant: ' + v + ')' if v else ''}")
print('leaves in the table:', len(rows), '- all found' if seen == set(rows) else '- NOT ALL FOUND')
if cover != '-':
    tag, a, b = p.stdout.readline().split()
    assert tag == b'COVER'
    h = sha(need(int(a)), need(int(b)))
    print('cover text', h, 'recorded SHA-256' if h == cover else 'DIFFERENT')
    ok &= h == cover
assert p.stdout.read() == b'' and p.wait() == 0
sys.exit(0 if ok else 1)
