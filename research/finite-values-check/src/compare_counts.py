#!/usr/bin/env python3
"""compare_counts.py LEVELS2.log EXT.log : parents, children, good children and classes of the two level enumerations must agree at every level."""
import re, sys
a = {int(m[1]): tuple(map(int, m.groups()[1:])) for m in re.finditer(r'^level (\d+): .*?parents (\d+), children (\d+), .*?good (\d+), classes (\d+)', open(sys.argv[1]).read(), re.M)}
b = {int(m[1]): tuple(map(int, m.groups()[1:])) for m in re.finditer(r'^level (\d+)(?: FINAL)?: .*?parents=(\d+) cand=(\d+) good=(\d+) unique=(\d+)', open(sys.argv[2]).read(), re.M)}
assert a and a == b, (a, b)
print('   counts (parents, children, good, classes) equal at all', len(a), 'levels; last levels', {j: a[j] for j in sorted(a)[-2:]})
