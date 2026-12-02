#!/usr/bin/env python3
r"""CNF generator for Erdos #810: graph on n vertices, >= e edges, valid k-colouring
(every 4-cycle of G gets 4 distinct colours).

Variables
  x[u,v]   edge uv present (u<v)
  y[uv,c]  edge uv has colour c
  z[e,f]   edges e,f lie on a common 4-cycle of G (only the direction
           "4-cycle present -> z" is encoded; that is all soundness needs)
Constraints
  x_e -> OR_c y_{e,c}; y_{e,c} -> x_e; AMO_c y_{e,c}
  z_{ef} & y_{e,c} & y_{f,c} -> false
  for each 4-cycle through e,f with other edges g,h:  x_g & x_h -> z_{ef}
  sum x >= e (totalizer); optionally sum x <= e (--exact)
Symmetry breaking (each optional)
  --vsb lex : for all i<j, row_i \ {i,j}  >=lex  row_j \ {i,j}   (lex-max leader
              for every transposition, Codish et al.)
  --csb     : colours appear in first-occurrence order along the edge order
              (01,02,...,0(n-1),12,...)
  --mindeg d: every vertex has degree >= d (only sound with --exact and when
              justified externally, e.g. by f(n-1,k) <= e-d)
"""
import argparse, itertools, sys

class CNF:
    def __init__(self):
        self.nv = 0
        self.cl = []
    def new(self):
        self.nv += 1
        return self.nv
    def add(self, c):
        self.cl.append(c)

def totalizer(F, lits, ub):
    """unary counter: returns outs with outs[t] <-> (sum lits >= t+1), t < ub.
    Both directions encoded. ub caps the output width."""
    if len(lits) == 1:
        return [lits[0]]
    mid = len(lits) // 2
    a = totalizer(F, lits[:mid], ub)
    b = totalizer(F, lits[mid:], ub)
    w = min(len(a) + len(b), ub)
    o = [F.new() for _ in range(w)]
    # upward: a_i & b_j -> o_{i+j}
    for i in range(len(a) + 1):
        for j in range(len(b) + 1):
            s = i + j
            if s == 0 or s > w:
                continue
            c = [o[s - 1]]
            if i: c.append(-a[i - 1])
            if j: c.append(-b[j - 1])
            F.add(c)
    # downward: o_{i+j+1} -> a_{i+1} | b_{j+1}
    for i in range(len(a) + 1):
        for j in range(len(b) + 1):
            s = i + j + 1
            if s > w:
                continue
            c = [-o[s - 1]]
            if i < len(a): c.append(a[i])
            if j < len(b): c.append(b[j])
            F.add(c)
    return o

def build(n, e, k, vsb='none', csb=True, exact=False, mindeg=0, amo=True,
          maxdeg=None):
    F = CNF()
    V = range(n)
    edges = [(u, v) for u in V for v in V if u < v]
    eid = {}
    X = {}
    for (u, v) in edges:
        X[(u, v)] = X[(v, u)] = F.new()
        eid[(u, v)] = eid[(v, u)] = (u, v)
    Y = {}
    for ed in edges:
        for c in range(k):
            Y[(ed, c)] = F.new()
    def x(u, v): return X[(u, v)]
    # colouring of present edges
    for ed in edges:
        F.add([-X[ed]] + [Y[(ed, c)] for c in range(k)])
        for c in range(k):
            F.add([-Y[(ed, c)], X[ed]])
        if amo:
            for c in range(k):
                for d in range(c + 1, k):
                    F.add([-Y[(ed, c)], -Y[(ed, d)]])
    # conflict variables
    Z = {}
    def zvar(e1, e2):
        key = (min(e1, e2), max(e1, e2))
        if key not in Z:
            Z[key] = F.new()
            for c in range(k):
                F.add([-Z[key], -Y[(key[0], c)], -Y[(key[1], c)]])
        return Z[key]
    # every 4-cycle a-b-c-d-a, as unordered set: enumerate each once
    ncyc = 0
    for a, b, c, d in itertools.permutations(V, 4):
        # canonical: a smallest, b < d
        if a != min(a, b, c, d) or b > d:
            continue
        ncyc += 1
        cyc = [eid[(a, b)], eid[(b, c)], eid[(c, d)], eid[(d, a)]]
        for i in range(4):
            for j in range(i + 1, 4):
                others = [cyc[t] for t in range(4) if t != i and t != j]
                zz = zvar(cyc[i], cyc[j])
                F.add([-X[others[0]], -X[others[1]], zz])
    # cardinality
    xs = [X[ed] for ed in edges]
    tot = totalizer(F, xs, e + 1)
    F.add([tot[e - 1]])
    if exact and len(tot) > e:
        F.add([-tot[e]])
    # degrees
    if mindeg > 0 or maxdeg is not None:
        for v in V:
            inc = [x(v, w) for w in V if w != v]
            ub = max(mindeg, (maxdeg or 0) + 1)
            dt = totalizer(F, inc, min(ub, n - 1))
            if mindeg > 0:
                F.add([dt[mindeg - 1]])
            if maxdeg is not None and maxdeg < n - 1:
                F.add([-dt[maxdeg]])
    # vertex symmetry breaking: lex-max leader for transpositions
    if vsb == 'lex':
        for i in range(n):
            for j in range(i + 1, n):
                ks = [t for t in V if t != i and t != j]
                # row_i[ks] >=lex row_j[ks]
                eq = None  # literal "equal so far" (None = true)
                for idx, t in enumerate(ks):
                    a, b = x(i, t), x(j, t)
                    # if equal so far: a >= b, i.e. not(b and not a)
                    c = [-b, a]
                    if eq is not None: c.append(-eq)
                    F.add(c)
                    if idx == len(ks) - 1:
                        break
                    # new eq: eq_prev & (a == b)
                    ne = F.new()
                    # ne -> eq_prev, ne -> (a==b); and eq_prev & a==b -> ne
                    if eq is not None:
                        F.add([-ne, eq])
                    F.add([-ne, -a, b]); F.add([-ne, a, -b])
                    base = [] if eq is None else [-eq]
                    F.add(base + [ne, -a, -b]); F.add(base + [ne, a, b])
                    eq = ne
    # colour symmetry breaking: first-occurrence order along edge order
    if csb:
        U = {}  # U[i,c]: colour c used among edges[0..i]
        for i, ed in enumerate(edges):
            for c in range(k):
                U[(i, c)] = F.new()
                F.add([-Y[(ed, c)], U[(i, c)]])
                if i > 0:
                    F.add([-U[(i - 1, c)], U[(i, c)]])
                    F.add([-U[(i, c)], U[(i - 1, c)], Y[(ed, c)]])
                else:
                    F.add([-U[(i, c)], Y[(ed, c)]])
                if c > 0:
                    if i == 0:
                        F.add([-Y[(ed, c)]])
                    else:
                        F.add([-Y[(ed, c)], U[(i - 1, c - 1)]])
    return F, X, Y, edges, ncyc

def write(F, f, extra=()):
    f.write("p cnf %d %d\n" % (F.nv, len(F.cl) + len(extra)))
    for c in F.cl:
        f.write(" ".join(map(str, c)) + " 0\n")
    for c in extra:
        f.write(" ".join(map(str, c)) + " 0\n")

def decode(model, n, k, X, Y, edges):
    pos = set(l for l in model if l > 0)
    out = []
    for ed in edges:
        if X[ed] in pos:
            cs = [c for c in range(k) if Y[(ed, c)] in pos]
            out.append((ed[0], ed[1], cs[0]))
    return out

if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('n', type=int); ap.add_argument('e', type=int)
    ap.add_argument('-k', type=int, default=None)
    ap.add_argument('--vsb', default='lex', choices=['none', 'lex'])
    ap.add_argument('--nocsb', action='store_true')
    ap.add_argument('--exact', action='store_true')
    ap.add_argument('--mindeg', type=int, default=0)
    ap.add_argument('--maxdeg', type=int, default=None)
    ap.add_argument('-o', default=None)
    a = ap.parse_args()
    k = a.k if a.k else a.n
    F, X, Y, edges, ncyc = build(a.n, a.e, k, a.vsb, not a.nocsb, a.exact,
                                 a.mindeg, maxdeg=a.maxdeg)
    out = open(a.o, 'w') if a.o else sys.stdout
    write(F, out)
    sys.stderr.write("n=%d e=%d k=%d vars=%d clauses=%d 4cycles=%d\n" %
                     (a.n, a.e, k, F.nv, len(F.cl), ncyc))
