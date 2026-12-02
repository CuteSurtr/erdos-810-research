/* prune3.c   pruning hook for geng (nauty 2.8.9), written separately from the archived prune810.c and prune.c. The generated graph H lists the MISSING
   pairs: it is kept only if its complement G on the same vertices is k-good (k = environment variable P3_K), that is, the edges of G can be coloured
   with k colours so that every 4-cycle has four colours. Every later graph restricted to the present vertices has the same G, and an induced subgraph
   of a good graph is good, so no good final graph is lost. Conflicts: for two vertices with at least two common neighbours the edges from them to the
   common neighbours pairwise conflict. Test: clique of k+1 conflicting edges, then exhaustive colouring, most constrained edge first.
   Build: cc -O3 -DMAXN=WORDSIZE -DWORDSIZE=32 -DPRUNE=prune3 -DSUMMARY=summary3 geng.c prune3.c gtoolsW.o nautyW1.o nautilW1.o naugraphW1.o schreier.o naurng.o */
#include "gtools.h"
#include <stdint.h>
#include <stdlib.h>
typedef uint64_t U;
static int K = -1, m, id[32][32]; static U Q[64], cls[32]; static long long calls[33], rcl[33], rse[33], big;
static int clique(U P, int size)
{
    while (size + __builtin_popcountll(P) > K && P) {
        int best = -1, bd = -1; U t;
        for (t = P; t; t &= t - 1) { int v = __builtin_ctzll(t), d = __builtin_popcountll(Q[v] & P); if (d > bd) { bd = d; best = v; } }
        if (size + 1 > K) return 1;
        if (size + 1 + bd > K && clique(P & Q[best], size + 1)) return 1;
        P &= ~(1ULL << best);
    }
    return size > K;
}
static int colour(U left, int used)
{
    U t; int bv = -1, bf = -1, bd = -1, c; unsigned bm = 0;
    if (!left) return 1;
    for (t = left; t; t &= t - 1) {
        int v = __builtin_ctzll(t), p, d; unsigned f = 0;
        for (c = 0; c < used; c++) if (Q[v] & cls[c]) f |= 1u << c;
        p = __builtin_popcount(f); if (p == K) return 0;
        d = __builtin_popcountll(Q[v] & left);
        if (p > bf || (p == bf && d > bd)) { bf = p; bd = d; bv = v; bm = f; }
    }
    t = 1ULL << bv;
    for (c = 0; c < used; c++) if (!(bm >> c & 1)) { cls[c] |= t; if (colour(left & ~t, used)) return 1; cls[c] &= ~t; }
    if (used < K) { cls[used] = t; if (colour(left & ~t, used + 1)) return 1; cls[used] = 0; }
    return 0;
}
int prune3(graph *g, int n, int maxn)
{
    uint32_t a[32]; int i, j; U all;
    if (K < 0) { const char *s = getenv("P3_K"); if (!s) { fprintf(stderr, "set P3_K\n"); exit(1); } K = atoi(s); }
    if (n < 5) return 0;
    for (i = 0; i < n; i++) { a[i] = 0; for (j = 0; j < n; j++) if (j != i && !ISELEMENT(GRAPHROW(g, i, 1), j)) a[i] |= 1u << j; }
    m = 0; for (j = 1; j < n; j++) for (i = 0; i < j; i++) if (a[i] >> j & 1) { if (m == 64) { big++; return 0; } id[i][j] = id[j][i] = m++; }
    for (i = 0; i < m; i++) Q[i] = 0;
    for (i = 0; i < n; i++) for (j = i + 1; j < n; j++) {
        uint32_t w = a[i] & a[j], t; U S = 0; if (!(w & (w - 1))) continue;
        for (t = w; t; t &= t - 1) { int b = __builtin_ctz(t); S |= 1ULL << id[i][b] | 1ULL << id[j][b]; }
        { U x; for (x = S; x; x &= x - 1) Q[__builtin_ctzll(x)] |= S; }
    }
    for (i = 0; i < m; i++) Q[i] &= ~(1ULL << i);
    all = m == 64 ? ~0ULL : (1ULL << m) - 1; calls[n]++;
    if (clique(all, 0)) { rcl[n]++; return 1; }
    for (i = 0; i < 32; i++) cls[i] = 0;
    if (!colour(all, 0)) { rse[n]++; return 1; }
    return 0;
}
void summary3(nauty_counter nout, double cpu)
{
    int n; fprintf(stderr, "prune3 k=%d graphs kept at the end %llu, not tested because of more than 64 edges %lld\n", K, (unsigned long long)nout, big);
    for (n = 1; n <= 32; n++) if (calls[n]) fprintf(stderr, "  vertices %2d tested %lld clique %lld search %lld\n", n, calls[n], rcl[n], rse[n]);
}
