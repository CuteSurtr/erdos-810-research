#!/usr/bin/env python3
"""enc3.py n e k OUT.cnf [--nosym] [--max]   third encoder, written separately from enc1.py and enc2.py.

Question: is there a graph on the vertices 0..n-1 with at least e edges and a map from its edges to k colours such that
every 4-cycle of the graph (four distinct vertices a,b,c,d with ab, bc, cd, da edges) has four distinct colours?

Variables   P(u,v) the pair is an edge;  Y(u,v,t) the pair is an edge and colour t is allowed for it;  S(i,j) counter;
            E(i,j,r) auxiliary of the row comparisons;  U(i,t) colour t occurs among the first i pairs of the colour order.
Clauses     P -> some Y;  Y -> P;
            for each 4-cycle of K_n, each two of its four pairs f,g and each colour t:  other two pairs present -> not (Y(f,t) and Y(g,t));
            at least e of the P are true (S(i,j) -> at least j of the first i, only this direction);
            vertex order: for all i<j the row of i is lexicographically at most the row of j, columns i and j left out, columns increasing;
            colour order: pairs in decreasing order; a pair may use colour t>0 only if an earlier pair uses colour t-1.
Soundness (a coloured graph gives a model): take the labelling whose adjacency matrix, read row by row, is smallest. Exchanging i and j
cannot make it smaller, and the first place where the exchanged matrix differs shows row_i <= row_j off the columns i, j. Then rename the
colours in the order of first use along the colour order, give every edge exactly its colour. With --max the largest adjacency matrix is taken
(row of i at least the row of j) and the colour order runs through the pairs in increasing order; this variant is used for ten vertices, where the
other one needs a proof of more than 1 GB."""
import sys
from itertools import combinations

def build(n, e, k, sym=True, largest=False):
    nv, cl = 0, []
    def new():
        nonlocal nv
        nv += 1
        return nv
    pairs = [(u, v) for v in range(n) for u in range(v)]            # column by column, unlike enc1 and enc2
    P = {q: new() for q in pairs}
    p = lambda a, b: P[(a, b) if a < b else (b, a)]
    Y = {(q, t): new() for t in range(k) for q in pairs}
    for q in pairs:
        cl.append([-P[q]] + [Y[q, t] for t in range(k)])
        for t in range(k): cl.append([P[q], -Y[q, t]])
    key = lambda a, b: (a, b) if a < b else (b, a)
    for w in combinations(range(n), 4):                               # the three 4-cycles on w: choose the two missing diagonals
        a, b, c, d = w
        for diag in (((a, b), (c, d)), ((a, c), (b, d)), ((a, d), (b, c))):
            cyc = [q for q in combinations(w, 2) if q not in diag]
            assert len(cyc) == 4
            for f, g in combinations(cyc, 2):
                o = [q for q in cyc if q != f and q != g]
                for t in range(k): cl.append([-P[o[0]], -P[o[1]], -Y[f, t], -Y[g, t]])
    m = len(pairs)                                                    # S[i][j]: at least j among the first i
    S = [[None] * (e + 1) for _ in range(m + 1)]
    for i in range(1, m + 1):
        for j in range(1, min(i, e) + 1): S[i][j] = new()
    card = None
    if e > 0:
        if e > m: cl.append([])
        else:
            for i in range(1, m + 1):
                for j in range(1, min(i, e) + 1):
                    # S(i,j) -> S(i-1,j) or pair i ; S(i,j) -> S(i-1,j) or S(i-1,j-1)
                    old = [S[i - 1][j]] if j <= i - 1 else []
                    cl.append([-S[i][j]] + old + [P[pairs[i - 1]]])
                    if j > 1: cl.append([-S[i][j]] + old + [S[i - 1][j - 1]])
            card = len(cl); cl.append([S[m][e]])
    if sym:
        for i in range(n):
            for j in range(i + 1, n):
                same = None                                           # literal: rows agree so far (None = true)
                cols = [c for c in range(n) if c not in (i, j)]
                for pos, c in enumerate(cols):
                    x, y = (p(j, c), p(i, c)) if largest else (p(i, c), p(j, c))
                    pre = [] if same is None else [-same]
                    cl.append(pre + [-x, y])                          # agree so far -> x <= y
                    if pos + 1 < len(cols):
                        nxt = new()                                   # agree so far and x = y -> nxt  (with x <= y: both or neither)
                        cl.append(pre + [-x, nxt]); cl.append(pre + [y, nxt])
                        same = nxt
        order = sorted(pairs, reverse=not largest)
        U = {}
        for i, q in enumerate(order):
            for t in range(k):
                U[i, t] = new()
                cl.append([-U[i, t], Y[q, t]] + ([U[i - 1, t]] if i else []))
                if t > 0: cl.append([-Y[q, t]] + ([U[i - 1, t - 1]] if i else []))
    return nv, cl, P, Y, pairs, card

def write(path, nv, cl, card):
    with open(path, 'w') as f:
        f.write(f"p cnf {nv} {len(cl)}\n")
        for c in cl: f.write(" ".join(map(str, c + [0])) + "\n")

if __name__ == '__main__':
    n, e, k = map(int, sys.argv[1:4])
    nv, cl, P, Y, pairs, card = build(n, e, k, '--nosym' not in sys.argv, '--max' in sys.argv)
    write(sys.argv[4], nv, cl, card)
    print(f"n={n} e={e} k={k} vars={nv} clauses={len(cl)} cardinality_clause_number={None if card is None else card + 1}")
