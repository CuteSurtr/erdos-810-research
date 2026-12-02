#!/usr/bin/env python3
"""compare_ledgers.py RESULT LEDGER1.sqlite LEDGER2.sqlite EDGE_CATALOG : fresh results against the two ledgers of 23 November (vertices, palette,
number of edges, number of 4-cycles), and the inventory counts."""
import sys, sqlite3, json
from collections import Counter
R = {}
for l in open(sys.argv[1]):
    w = l.split(); assert 'INVALID' not in l; R[w[0]] = tuple(map(int, w[1:]))      # n k m used cycles rainbow proper
op = lambda f: sqlite3.connect(f'file:{f}?mode=ro&immutable=1', uri=True)
a, b = op(sys.argv[2]), op(sys.argv[3])
c1 = {h: (n, m, c) for h, n, m, c in a.execute("select hash,n,m,cycles from witnesses where kind='cyclic'")}
c2 = {h: (n, m, c) for h, n, m, c in b.execute("select hash,n,edges,cycles from enc where kind='orbit' and k=n")}
bad = 0
for name, L in (('first', c1), ('second', c2)):
    miss = [h for h in L if h not in R]; diff = [h for h in L if h in R and (R[h][0], R[h][2], R[h][4]) != L[h]]
    print(name, 'ledger: cyclic entries', len(L), 'missing here', len(miss), 'n, edges or cycles different', len(diff)); bad += len(miss) + len(diff)
cyc = set(c1)
e1 = {h: (n, m, c) for h, n, m, c in a.execute("select distinct w.hash,w.n,w.m,w.cycles from locations l join witnesses w using(hash) where w.kind='edge list' and l.path not like '%/constructions/%/input.json'")}
e2 = {h: (n, k, m, c) for h, n, k, m, c in b.execute("select distinct e.hash,e.n,e.k,e.edges,e.cycles from files f join refs r using(sha,role) join enc e using(hash) where e.kind!='orbit'")}
d1 = [h for h in e1 if h not in R or (R[h][0], R[h][2], R[h][4]) != e1[h] or R[h][1] != R[h][0]]
d2 = [h for h in e2 if h not in R or (R[h][0], R[h][1], R[h][2], R[h][4]) != e2[h]]
print('first ledger: edge lists', len(e1), 'missing or different', len(d1)); print('second ledger: edge lists', len(e2), 'missing or different', len(d2)); bad += len(d1) + len(d2)
ext = a.execute("select base_n,target_n,edges,cycles from extension_inputs").fetchall()
E = {h for h in R if h not in cyc}
rest = E - set(e1) - set(e2)
print('edge lists here', len(E), '; in both ledgers', len(set(e1) & set(e2)), '; in neither (construction inputs of the first ledger)', len(rest))
have = Counter((R[h][0], R[h][1], R[h][2], R[h][4]) for h in E if R[h][1] == R[h][0] + 1)
print('extension input places in the first ledger', len(ext), '; with no matching (n, k, edges, cycles) here', sum(1 for x in ext if (x[0], x[1], x[2], x[3]) not in have))
print('cyclic: palette k = n in all', all(R[h][0] == R[h][1] for h in cyc), '; all colours used in all', all(R[h][3] == R[h][1] for h in cyc), '; n from', min(R[h][0] for h in cyc), 'to', max(R[h][0] for h in cyc))
print('edge lists: k = n', sum(R[h][0] == R[h][1] for h in E), ', k = n+1', sum(R[h][1] == R[h][0] + 1 for h in E), ', other k > n', sum(R[h][1] > R[h][0] + 1 for h in E), '; k from', min(R[h][1] for h in E), 'to', max(R[h][1] for h in E))
print('edge lists with k > n: smallest and largest colours used minus n', min((R[h][3] - R[h][0] for h in E if R[h][1] > R[h][0])), max((R[h][3] - R[h][0] for h in E if R[h][1] > R[h][0])))
print('proper colourings: cyclic', sum(R[h][6] for h in cyc), 'of', len(cyc), '; edge lists', sum(R[h][6] for h in E), 'of', len(E))
print('rainbow: cyclic', sum(R[h][5] for h in cyc), '; edge lists', sum(R[h][5] for h in E), '; total 4-cycles checked', sum(R[h][4] for h in R))
print('DIFFERENCES', bad)
