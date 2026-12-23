"""Check the certificates in this directory. Standard library only: python3 check.py"""
import itertools, json, pathlib
from collections import defaultdict

HERE = pathlib.Path(__file__).parent

def adjacency(edges):
    adj = defaultdict(dict)
    for u, v, c in edges:
        assert u != v and v not in adj[u], "loop or repeated edge"
        adj[u][v] = adj[v][u] = c
    assert all(len(set(n.values())) == len(n) for n in adj.values()), "not proper"
    return adj

def bad_four_cycles(adj):
    """4-cycles a-b-c-d without four distinct colours, each seen once per choice of diagonal {b, d}."""
    bad = 0
    for a, b, d in ((a, b, d) for a in adj for b, d in itertools.combinations(adj[a], 2)):
        for c in adj[b].keys() & adj[d].keys():
            bad += c != a and len({adj[a][b], adj[b][c], adj[c][d], adj[d][a]}) < 4
    return bad

def two_coloured_paths(adj):
    """2-coloured 4-edge paths or 4-cycles v0 v1 v2 v3 v4 (v4 = v0 allowed)."""
    bad = 0
    for v2 in adj:
        for v1, v3 in itertools.permutations(adj[v2], 2):
            x, y = adj[v2][v1], adj[v2][v3]
            bad += any(k == y for v0, k in adj[v1].items() if v0 != v2) and any(k == x for v4, k in adj[v3].items() if v4 != v2)
    return bad

def load_lift(path):
    d = json.loads(path.read_text()); m = d["m"]
    assert sorted((min(e[:2]), max(e[:2])) for e in d["edges"]) == list(itertools.combinations(range(m), 2)), "base is not K_m"
    return m, [((u, i), (v, i ^ p), c) for u, v, c, p in d["edges"] for i in (0, 1)]

def main():
    # A checker that cannot fail proves nothing: C4 with two alternating colours must be rejected by both tests.
    c4 = adjacency([(0, 1, 0), (1, 2, 1), (2, 3, 0), (3, 0, 1)])
    assert bad_four_cycles(c4) and two_coloured_paths(c4)
    for path in sorted((HERE / "two_lifts").glob("*.json")):
        m, edges = load_lift(path)
        adj, colours = adjacency(edges), len({c for *_, c in edges})
        assert len(adj) == 2 * m and len(edges) == m * (m - 1) and colours <= 2 * m and not bad_four_cycles(adj), path.name
        print(f"{path.name}: n = {2*m}, {len(edges)} edges, {colours} colours, every 4-cycle rainbow")
    M = json.loads((HERE / "star_k16_16.json").read_text())
    adj = adjacency([(("r", x), ("c", y), M[x][y]) for x in range(16) for y in range(16)])
    colours = len({c for row in M for c in row})
    assert colours == 32 and not two_coloured_paths(adj)
    print(f"star_k16_16.json: star edge-colouring of K_16,16 with {colours} colours")

if __name__ == "__main__":
    main()
