#!/usr/bin/env python3
"""weaken_x.py IN.cnf OUT.cnf k : for a formula of xgraphs.py every conflict clause of colour 0 is replaced by a copy of clause 1 (no clause number moves).
Then all edges outside the precoloured clique can take colour 0, so the weakened formula is satisfiable and no proof for IN may be accepted for OUT."""
import sys
L = open(sys.argv[1]).read().split('\n'); k = int(sys.argv[3]); first = L[1]; n = 0
for i in range(2, len(L)):
    w = L[i].split()
    if len(w) == 3 and w[0][0] == w[1][0] == '-' and (-int(w[0])) % k == 1 % k and (-int(w[1])) % k == 1 % k: L[i] = first; n += 1
open(sys.argv[2], 'w').write('\n'.join(L)); print(sys.argv[1].rsplit('/', 1)[-1], 'conflict clauses replaced', n)
