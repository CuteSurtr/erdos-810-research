#!/usr/bin/env python3
"""CNF: exists a graph on n vertices with >= emin edges whose 4-cycle
conflict graph Q is k-colourable?  (UNSAT => M_k(n) < emin)
Variables: x_{ij} edge present; c_{e,t} edge e has colour t (=> x_e);
q_{ef} edges e,f lie on a common 4-cycle (forced by x's of the other two edges).
Symmetry breaking (sound):
  vertices: Codish et al. sb_lex = lex-leader for every transposition (i j):
            row_i >=_lex row_j (columns in increasing order, skipping i,j), i<j.
  colours:  value precedence along the fixed edge order (rename colours by first use).
usage: mkcnf.py n k emin [--nosym] [--nocol] [--nocard] > out.cnf"""
import sys, itertools

def build(n, k, emin, sym=True, colour=True, card=True):
    nv = [0]; cls = []
    def new():
        nv[0] += 1; return nv[0]
    X = {}
    for i in range(n):
        for j in range(i + 1, n):
            X[(i, j)] = X[(j, i)] = new()
    edges = [(i, j) for i in range(n) for j in range(i + 1, n)]
    eidx = {e: t for t, e in enumerate(edges)}
    if colour:
        C = {(e, t): new() for e in edges for t in range(k)}
        for e in edges:
            cls.append([-X[e]] + [C[(e, t)] for t in range(k)])      # present -> some colour
            for t in range(k):
                cls.append([-C[(e, t)], X[e]])                        # colour -> present
        # conflicts: for every 4-cycle a-b-c-d-a, every pair of its edges
        Qv = {}
        def key(e, f):
            return (e, f) if eidx[e] < eidx[f] else (f, e)
        for a, b, c, d in itertools.combinations(range(n), 4):
            for cyc in ((a, b, c, d), (a, b, d, c), (a, c, b, d)):
                es = [tuple(sorted((cyc[p], cyc[(p + 1) % 4]))) for p in range(4)]
                for p, r in itertools.combinations(range(4), 2):
                    others = [es[s] for s in range(4) if s not in (p, r)]
                    kk = key(es[p], es[r])
                    if kk not in Qv:
                        Qv[kk] = new()
                    cls.append([-X[others[0]], -X[others[1]], Qv[kk]])
        for (e, f), q in Qv.items():
            for t in range(k):
                cls.append([-q, -C[(e, t)], -C[(f, t)]])
        if sym:  # value precedence
            for idx, e in enumerate(edges):
                for t in range(1, k):
                    cls.append([-C[(e, t)]] + [C[(f, t - 1)] for f in edges[:idx]])
    if sym:  # sb_lex: row_i >=_lex row_j over columns != i,j
        for i in range(n):
            for j in range(i + 1, n):
                cols = [c for c in range(n) if c != i and c != j]
                eq = new(); cls.append([eq])
                for c in cols:
                    a, b = X[(i, c)], X[(j, c)]
                    cls.append([-eq, a, -b])                  # eq-prefix -> a >= b
                    nxt = new()
                    cls.append([-eq, -a, -b, nxt]); cls.append([-eq, a, b, nxt])
                    eq = nxt
    if card:  # at most (m - emin) of the 45 edges absent: sequential counter (Sinz)
        lits = [-X[e] for e in edges]; m = len(lits); r = m - emin
        if r < 0:
            cls.append([])
        elif r == 0:
            for l in lits: cls.append([-l])
        else:
            s = [[new() for _ in range(r)] for _ in range(m)]
            cls.append([-lits[0], s[0][0]])
            for jj in range(1, r): cls.append([-s[0][jj]])
            for i in range(1, m):
                cls.append([-lits[i], s[i][0]]); cls.append([-s[i - 1][0], s[i][0]])
                for jj in range(1, r):
                    cls.append([-lits[i], -s[i - 1][jj - 1], s[i][jj]])
                    cls.append([-s[i - 1][jj], s[i][jj]])
                cls.append([-lits[i], -s[i - 1][r - 1]])
    return nv[0], cls, X, edges

if __name__ == "__main__":
    n, k, emin = map(int, sys.argv[1:4])
    fl = sys.argv[4:]
    nvar, cls, X, edges = build(n, k, emin, '--nosym' not in fl, '--nocol' not in fl, '--nocard' not in fl)
    out = sys.stdout
    out.write(f"c n={n} k={k} emin={emin} xvars=1..{len(edges)} order={edges}\n")
    out.write(f"p cnf {nvar} {len(cls)}\n")
    for c in cls:
        out.write(" ".join(map(str, c)) + " 0\n")
