// levels2 n k T [-v]   second level-by-level enumeration, written separately from the archived ext.c and without nauty.
// Question: is there a graph with n vertices and T edges whose edges can be coloured with k colours so that every 4-cycle has four colours ("good")?
// Thresholds f(n) = T, f(j-1) = f(j) - floor(2 f(j) / j). If G is good on j vertices with e >= f(j) edges, a vertex of smallest degree has degree at most
// floor(2e/j); deleting it leaves a good graph with at least e - floor(2e/j) >= f(j-1) edges (e - floor(2e/j) does not decrease when e grows, j >= 2).
// Level j = all good graphs on j vertices with at least f(j) edges up to isomorphism (last level: exactly T edges, enough because deleting edges keeps
// a graph good). Children: every neighbourhood S of the new vertex such that the new vertex has smallest degree in the child.
// A child is dropped as a duplicate only after an explicit isomorphism to a stored graph has been found.
#include "gutil.hpp"
#include <map>
static int K;
// ---- decision: same question as decide2.cpp, written again for neighbour masks ----
static int m, eu[64], ev[64], idx[16][16]; static U Q[64]; static int colr[64], clq[64];
static bool clique(U P, int size, int want) {
    if (size >= want) return true;
    while (size + __builtin_popcountll(P) >= want && P) {
        int best = -1, bd = -1; for (U t = P; t; t &= t - 1) { int v = __builtin_ctzll(t), d = __builtin_popcountll(Q[v] & P); if (d > bd) { bd = d; best = v; } }
        clq[size] = best; if (size + 1 + bd >= want && clique(P & Q[best], size + 1, want)) return true;
        P &= ~(1ULL << best);
    }
    return false;
}
static U cls[32];
static bool colour(U left, int used) {                                  // most constrained edge first; a new colour only once
    if (!left) return true;
    int bv = -1, bf = -1; unsigned bm = 0;
    for (U t = left; t; t &= t - 1) { int v = __builtin_ctzll(t); unsigned f = 0; for (int c = 0; c < used; c++) if (Q[v] & cls[c]) f |= 1u << c; int p = __builtin_popcount(f); if (p == K) return false; if (p > bf || (p == bf && __builtin_popcountll(Q[v] & left) > __builtin_popcountll(Q[bv] & left))) { bf = p; bv = v; bm = f; } }
    U b = 1ULL << bv;
    for (int c = 0; c < used; c++) if (!(bm >> c & 1)) { cls[c] |= b; colr[bv] = c; if (colour(left & ~b, used)) return true; cls[c] &= ~b; }
    if (used < K) { cls[used] = b; colr[bv] = used; if (colour(left & ~b, used + 1)) return true; cls[used] = 0; }
    return false;
}
static int good(const Gr &g) {                                          // 0: clique of K+1, 1: exhaustive search failed, 2: good
    m = 0; for (int i = 0; i < g.n; i++) for (int j = i + 1; j < g.n; j++) if (g.a[i] >> j & 1) { if (m == 64) { fprintf(stderr, "too many edges\n"); exit(1); } idx[i][j] = idx[j][i] = m; eu[m] = i; ev[m++] = j; }
    for (int e = 0; e < m; e++) Q[e] = 0;
    for (int a = 0; a < g.n; a++) for (int c = a + 1; c < g.n; c++) { W w = g.a[a] & g.a[c]; if (!(w & (w - 1))) continue; U S = 0; for (W t = w; t; t &= t - 1) { int b = __builtin_ctz(t); S |= 1ULL << idx[a][b] | 1ULL << idx[c][b]; } for (U t = S; t; t &= t - 1) Q[__builtin_ctzll(t)] |= S; }
    for (int e = 0; e < m; e++) Q[e] &= ~(1ULL << e);
    U all = m == 64 ? ~0ULL : (1ULL << m) - 1;
    if (clique(all, 0, K + 1)) return 0;
    for (int c = 0; c < 32; c++) cls[c] = 0;
    if (!colour(all, 0)) return 1;
    for (int e = 0; e < m; e++) { if (colr[e] < 0 || colr[e] >= K) exit(2); for (U t = Q[e]; t; t &= t - 1) if (colr[__builtin_ctzll(t)] == colr[e]) exit(3); }
    return 2;
}
static void g6(const Gr &g) { putchar(63 + g.n); int x = 0, k = 0; for (int j = 1; j < g.n; j++) for (int i = 0; i < j; i++) { x = x << 1 | (g.a[i] >> j & 1); if (++k == 6) { putchar(63 + x); x = k = 0; } } if (k) putchar(63 + (x << (6 - k))); putchar('\n'); }
int main(int argc, char **argv) {
    int n = atoi(argv[1]); K = atoi(argv[2]); int T = atoi(argv[3]); bool verbose = argc > 4;
    std::vector<int> f(n + 1); f[n] = T; for (int j = n; j > 1; j--) { f[j - 1] = f[j] - 2 * f[j] / j; if (f[j - 1] < 0) f[j - 1] = 0; }
    Gr one; one.n = 1; one.a[0] = 0; std::vector<Gr> L{one};
    for (int j = 2; j <= n; j++) {
        std::map<H, std::vector<uint32_t>> seen; std::vector<Gr> N; long cand = 0, r0 = 0, r1 = 0, gd = 0;
        for (const Gr &p : L) { int e = edges(p), q = j - 1;
            for (W S = 0; S < 1u << q; S++) { int d = __builtin_popcount(S); if (j == n ? e + d != T : e + d < f[j]) continue;
                bool ok = true; for (int u = 0; u < q && ok; u++) ok = __builtin_popcount(p.a[u]) + (S >> u & 1) >= (unsigned)d; if (!ok) continue;
                Gr c = p; c.n = j; c.a[q] = S; for (int u = 0; u < q; u++) if (S >> u & 1) c.a[u] |= 1u << q;
                cand++; int r = good(c); if (r == 0) { r0++; continue; } if (r == 1) { r1++; continue; } gd++;
                H h = invariant(c); auto &v = seen[h]; bool dup = false; for (uint32_t i : v) if (isomorphic(N[i], c)) { dup = true; break; }
                if (!dup) { v.push_back(N.size()); N.push_back(c); } } }
        fprintf(stderr, "level %d: at least %d edges%s, parents %zu, children %ld, refuted by a clique %ld, by search %ld, good %ld, classes %zu\n", j, f[j], j == n ? " (exactly)" : "", L.size(), cand, r0, r1, gd, N.size());
        L.swap(N);
    }
    for (const Gr &g : L) if (verbose) g6(g);
    fprintf(stderr, "n=%d k=%d T=%d: %zu good graphs with exactly T edges\n", n, K, T, L.size());
}
