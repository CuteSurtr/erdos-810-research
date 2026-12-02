// colour3 k   reads graph6 lines and prints "g6 C u,v,c ..." (a colouring found by most-constrained-edge-first search) or "g6 X" (search exhausted).
// Only the printed colourings are used; they are checked by verify_certs.py and by the two witness checkers.
#include "gutil.hpp"
static int K, m, eu[128], ev[128], idx[16][16], colr[128]; static H Q[128], cls[32];
static inline int pc(H x) { return __builtin_popcountll((U)x) + __builtin_popcountll((U)(x >> 64)); }
static inline int lo(H x) { return (U)x ? __builtin_ctzll((U)x) : 64 + __builtin_ctzll((U)(x >> 64)); }
static long nodes, limit;
static int colour(H left, int used) {
    if (!left) return 1;
    if (++nodes > limit) return -1;
    int bv = -1, bf = -1, bd = -1; unsigned bm = 0;
    for (H t = left; t; t &= t - 1) { int v = lo(t); unsigned f = 0; for (int c = 0; c < used; c++) if (Q[v] & cls[c]) f |= 1u << c; int p = __builtin_popcount(f); if (p == K) return 0; int d = pc(Q[v] & left); if (p > bf || (p == bf && d > bd)) { bf = p; bd = d; bv = v; bm = f; } }
    H b = (H)1 << bv; int r;
    for (int c = 0; c < used; c++) if (!(bm >> c & 1)) { cls[c] |= b; colr[bv] = c; if ((r = colour(left & ~b, used))) return r; cls[c] &= ~b; }
    if (used < K) { cls[used] = b; colr[bv] = used; if ((r = colour(left & ~b, used + 1))) return r; cls[used] = 0; }
    return 0;
}
int main(int argc, char **argv) {
    K = atoi(argv[1]); limit = 20000000; char line[256]; long nc = 0, nx = 0, nu = 0;
    while (fgets(line, sizeof line, stdin)) {
        line[strcspn(line, "\r\n ")] = 0; if (!line[0]) continue; Gr g; if (!g6read(line, g)) return 2;
        m = 0; for (int j = 0; j < g.n; j++) for (int i = 0; i < j; i++) if (g.a[i] >> j & 1) { idx[i][j] = idx[j][i] = m; eu[m] = i; ev[m++] = j; Q[m - 1] = 0; }
        for (int a = 0; a < g.n; a++) for (int c = a + 1; c < g.n; c++) { W w = g.a[a] & g.a[c]; if (!(w & (w - 1))) continue; H S = 0; for (W t = w; t; t &= t - 1) { int b = __builtin_ctz(t); S |= (H)1 << idx[a][b] | (H)1 << idx[c][b]; } for (H t = S; t; t &= t - 1) Q[lo(t)] |= S; }
        for (int e = 0; e < m; e++) Q[e] &= ~((H)1 << e);
        for (int c = 0; c < 32; c++) cls[c] = 0; nodes = 0;
        int r = colour(((H)1 << m) - 1, 0);
        if (r == 1) { nc++; printf("%s C", line); for (int e = 0; e < m; e++) printf(" %d,%d,%d", eu[e], ev[e], colr[e]); printf("\n"); }
        else if (r == 0) { nx++; printf("%s X\n", line); } else { nu++; printf("%s UNKNOWN\n", line); }
    }
    fprintf(stderr, "k=%d coloured=%ld none=%ld undecided=%ld\n", K, nc, nx, nu); return 0;
}
