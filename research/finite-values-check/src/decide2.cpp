// decide2 k [-c]   second decision program, written separately from the archived ones (m810.c, filt810.c).
// Reads graph6 lines (n <= 20, at most 64 edges). For each graph decides whether its edges can be coloured with k colours so that every 4-cycle
// has four different colours. Two edges conflict iff they lie on a common 4-cycle. The conflict graph is built as a union of cliques: for every
// two vertices a, c with t >= 2 common neighbours the 2t edges from a and c to them lie pairwise on common 4-cycles, and every 4-cycle arises so.
// Verdict per graph:  K  k+1 pairwise conflicting edges were found;  C  a colouring was found;  X  exhaustive search over colour classes found none.
// The exhaustive search gives the uncoloured edge with most conflicts a class that is a maximal conflict-free set of uncoloured edges containing it.
// With -c every graph is printed with its certificate (edges as pairs u,v; colours). Summary on standard error.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>
typedef uint64_t U;
static int n, m, K; static U nb[20]; static int id_[20][20], eu[64], ev[64]; static U Q[64];
static bool parse(const char *s) {
    n = s[0] - 63; if (n < 1 || n > 20) return false;
    for (int i = 0; i < n; i++) nb[i] = 0;
    int pos = 1, bit = 5;
    for (int j = 1; j < n; j++) for (int i = 0; i < j; i++) {
        int x = s[pos] - 63; if (x < 0 || x > 63) return false;
        if (x >> bit & 1) { nb[i] |= 1ULL << j; nb[j] |= 1ULL << i; }
        if (--bit < 0) { bit = 5; pos++; }
    }
    if (bit < 5) pos++;                                             // the last, partly used byte
    if (s[pos] != 0) return false;                                  // exact length
    m = 0;
    for (int j = 0; j < n; j++) for (int i = 0; i < j; i++) if (nb[i] >> j & 1) { if (m == 64) return false; id_[i][j] = id_[j][i] = m; eu[m] = i; ev[m] = j; m++; }
    return true;
}
static void conflicts() {
    for (int e = 0; e < m; e++) Q[e] = 0;
    for (int a = 0; a < n; a++) for (int c = a + 1; c < n; c++) {
        U w = nb[a] & nb[c]; if (__builtin_popcountll(w) < 2) continue;
        U S = 0; for (U t = w; t; t &= t - 1) { int b = __builtin_ctzll(t); S |= 1ULL << id_[a][b] | 1ULL << id_[c][b]; }
        for (U t = S; t; t &= t - 1) Q[__builtin_ctzll(t)] |= S;
    }
    for (int e = 0; e < m; e++) Q[e] &= ~(1ULL << e);
}
// ---- clique of k+1: branch on the candidate with fewest non-neighbours left, degree bound ----
static int cl[64];
static bool clique(U P, int size, int want) {
    for (;;) {                                                       // drop candidates with too few neighbours inside P
        if (size + __builtin_popcountll(P) < want) return false;
        U drop = 0; for (U t = P; t; t &= t - 1) { int v = __builtin_ctzll(t); if (size + 1 + __builtin_popcountll(Q[v] & P) < want) drop |= 1ULL << v; }
        if (!drop) break; P &= ~drop;
    }
    if (size >= want) return true;
    while (P) {
        if (size + __builtin_popcountll(P) < want) return false;
        int best = -1, bd = -1; for (U t = P; t; t &= t - 1) { int v = __builtin_ctzll(t), d = __builtin_popcountll(Q[v] & P); if (d > bd) { bd = d; best = v; } }
        cl[size] = best; if (clique(P & Q[best], size + 1, want)) return true;
        P &= ~(1ULL << best);
    }
    return false;
}
// ---- exhaustive: cover the edges by at most k conflict-free sets ----
static int col[64]; static long long nodes;
static bool cover(U left, int c);
static bool grow(U left, U cls, U cand, U excl, int c) {            // cls: class so far, cand: can still join, excl: deliberately left out but could join
    nodes++;
    if (!cand) {
        for (U t = excl; t; t &= t - 1) if (!(Q[__builtin_ctzll(t)] & cls)) return false;   // not maximal: another branch covers it
        for (U t = cls; t; t &= t - 1) col[__builtin_ctzll(t)] = c;
        return cover(left & ~cls, c + 1);
    }
    int v = __builtin_ctzll(cand); U b = 1ULL << v;
    if (grow(left, cls | b, cand & ~b & ~Q[v], excl & ~Q[v], c)) return true;
    if (Q[v] & cand) return grow(left, cls, cand & ~b, excl | b, c);  // leaving v out can only help if it conflicts with a remaining candidate
    return false;
}
static bool cover(U left, int c) {
    if (!left) return true;
    int r = K - c;                                                   // classes still available
    if (r <= 0) return false;
    U P = left; int size = 0, first = -1, fd = -1;                   // a greedy clique larger than r: no cover; else start with the edge with most conflicts
    for (U t = left; t; t &= t - 1) { int v = __builtin_ctzll(t), d = __builtin_popcountll(Q[v] & left); if (d > fd) { fd = d; first = v; } }
    for (int v = first; P; ) { size++; P &= Q[v]; int bd = -1; for (U t = P; t; t &= t - 1) { int w = __builtin_ctzll(t), d = __builtin_popcountll(Q[w] & P); if (d > bd) { bd = d; v = w; } } }
    if (size > r) return false;
    U b = 1ULL << first;
    return grow(left, b, left & ~b & ~Q[first], 0, c);
}
int main(int argc, char **argv) {
    if (argc < 2) return 2; K = atoi(argv[1]); bool pr = argc > 2 && !strcmp(argv[2], "-c");
    char line[512]; long long tot = 0, nK = 0, nC = 0, nX = 0, sumnodes = 0; int mmin = 99, mmax = -1;
    while (fgets(line, sizeof line, stdin)) {
        line[strcspn(line, "\r\n")] = 0; if (!line[0]) continue;
        if (!parse(line)) { fprintf(stderr, "bad line %s\n", line); return 3; }
        tot++; if (m < mmin) mmin = m; if (m > mmax) mmax = m; conflicts(); nodes = 0; char v;
        U all = m == 64 ? ~0ULL : (1ULL << m) - 1;
        if (clique(all, 0, K + 1)) v = 'K';
        else { memset(col, -1, sizeof col); v = cover(all, 0) ? 'C' : 'X'; sumnodes += nodes; }
        if (v == 'K') { nK++; for (int i = 0; i <= K; i++) for (int j = 0; j < i; j++) if (!(Q[cl[i]] >> cl[j] & 1)) return 4; }
        if (v == 'C') { nC++; for (int e = 0; e < m; e++) { if (col[e] < 0 || col[e] >= K) return 5; for (U t = Q[e]; t; t &= t - 1) if (col[__builtin_ctzll(t)] == col[e]) return 6; } }
        if (v == 'X') nX++;
        if (pr) {
            printf("%s %c", line, v);
            if (v == 'K') for (int i = 0; i <= K; i++) printf(" %d,%d", eu[cl[i]], ev[cl[i]]);
            if (v == 'C') for (int e = 0; e < m; e++) printf(" %d,%d,%d", eu[e], ev[e], col[e]);
            printf("\n");
        } else if (v != 'K') { printf("%s %c", line, v); if (v == 'C') for (int e = 0; e < m; e++) printf(" %d,%d,%d", eu[e], ev[e], col[e]); printf("\n"); }
    }
    fprintf(stderr, "k=%d total=%lld clique=%lld coloured=%lld none=%lld edges=%d..%d cover_nodes=%lld\n", K, tot, nK, nC, nX, mmin, mmax, sumnodes);
    return 0;
}
