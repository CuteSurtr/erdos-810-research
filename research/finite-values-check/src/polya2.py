#!/usr/bin/env python3
"""polya2.py n e [e ...] : number of graphs with n vertices and e edges up to isomorphism, by Burnside over the cycle types of S_n (exact integers).
A permutation with cycle lengths l_1, l_2, ... acts on the pairs of vertices with, for each cycle of length l, (l-1)//2 cycles of length l and,
if l is even, one more of length l/2, and for each two cycles gcd(l,l') cycles of length lcm(l,l')."""
import sys
from math import gcd, factorial
def types(n, big):
    if n == 0: yield (); return
    for p in range(min(n, big), 0, -1):
        for r in types(n - p, p): yield (p,) + r
def counts(n):
    N = n * (n - 1) // 2; total = [0] * (N + 1)
    for t in types(n, n):
        z = 1
        for l in set(t): z *= l ** t.count(l) * factorial(t.count(l))
        size = factorial(n) // z
        poly = [1] + [0] * N
        def times(L, mult):
            for _ in range(mult):
                for i in range(N, L - 1, -1): poly[i] += poly[i - L]
        for i, l in enumerate(t):
            times(l, (l - 1) // 2)
            if l % 2 == 0: times(l // 2, 1)
            for l2 in t[i + 1:]: times(l * l2 // gcd(l, l2), gcd(l, l2))
        for i in range(N + 1): total[i] += size * poly[i]
    assert all(x % factorial(n) == 0 for x in total)
    return [x // factorial(n) for x in total]
if __name__ == '__main__':
    n = int(sys.argv[1]); c = counts(n)
    for e in map(int, sys.argv[2:]): print(n, e, c[e])
