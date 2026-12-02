#!/usr/bin/env python3
"""sbtest.py LIST.g6 ... : for every graph of the lists there is a labelling that satisfies all row comparisons of enc1/enc2 (for all i<j the row of i
is lexicographically at least the row of j, columns i and j left out) and one that satisfies those of enc3 (at most). Plain search over permutations."""
import sys
from itertools import permutations
def g6(s):
    n = ord(s[0]) - 63; b = ''.join(format(ord(c) - 63, '06b') for c in s[1:]); A = [[0] * n for _ in range(n)]; p = 0
    for j in range(n):
        for i in range(j): A[i][j] = A[j][i] = int(b[p]); p += 1
    return n, A
def ok(A, n, sign):
    for i in range(n):
        for j in range(i + 1, n):
            for c in range(n):
                if c != i and c != j and A[i][c] != A[j][c]:
                    if (A[i][c] - A[j][c]) * sign < 0: return False
                    break
    return True
for f in sys.argv[1:]:
    cnt = bad = 0
    for l in open(f):
        n, A = g6(l.strip()); cnt += 1; need = {1, -1}
        for p in permutations(range(n)):
            B = [[A[p[i]][p[j]] for j in range(n)] for i in range(n)]
            need -= {s for s in need if ok(B, n, s)}
            if not need: break
        bad += bool(need)
    print(f.rsplit('/', 1)[-1], 'graphs', cnt, 'without a suitable labelling', bad)
