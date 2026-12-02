/* good.h -- k-goodness test for Erdos #810.
 *
 * G: simple graph on n <= 16 vertices, adjacency bitmasks A[0..n-1] (uint32).
 * Q(G): conflict graph on E(G).  Two distinct edges conflict iff they lie on a
 * common 4-cycle of G.  Equivalent local rule (used here):
 *   adjacent edges vu, vw (u != w) conflict iff N(u) & N(w) contains some x != v
 *   disjoint edges ab, cd conflict iff (a~c and b~d) or (a~d and b~c)
 * G is k-good iff chi(Q(G)) <= k.
 *
 * Exact test: clique pre-check (a (k+1)-clique in Q => not k-good), then
 * DSATUR-ordered backtracking with forward checking and colour-symmetry
 * breaking (a vertex may use only colours 0..maxused+1).
 * Requires |E(G)| <= 64.
 */
#ifndef GOOD_H
#define GOOD_H
#include <stdint.h>
#include <string.h>

typedef uint64_t u64;
#define POP(x) __builtin_popcountll(x)
#define CTZ(x) __builtin_ctzll(x)

typedef struct {
    int m;            /* number of edges */
    int eu[64], ev[64];
    u64 Q[64];        /* conflict adjacency */
} qgraph;

/* build Q; returns 0 if more than 64 edges */
static inline int build_q(const uint32_t *A, int n, qgraph *q)
{
    int m = 0;
    for (int v = 1; v < n; ++v)
        for (int u = 0; u < v; ++u)
            if (A[u] >> v & 1) {
                if (m >= 64) return 0;
                q->eu[m] = u; q->ev[m] = v; ++m;
            }
    q->m = m;
    for (int i = 0; i < m; ++i) q->Q[i] = 0;
    for (int i = 0; i < m; ++i) {
        int a = q->eu[i], b = q->ev[i];
        for (int j = i + 1; j < m; ++j) {
            int c = q->eu[j], d = q->ev[j];
            int conf;
            if (a == c)      conf = (A[b] & A[d] & ~(1u << a)) != 0;
            else if (a == d) conf = (A[b] & A[c] & ~(1u << a)) != 0;
            else if (b == c) conf = (A[a] & A[d] & ~(1u << b)) != 0;
            else if (b == d) conf = (A[a] & A[c] & ~(1u << b)) != 0;
            else conf = ((A[a] >> c & 1) && (A[b] >> d & 1)) ||
                        ((A[a] >> d & 1) && (A[b] >> c & 1));
            if (conf) { q->Q[i] |= 1ULL << j; q->Q[j] |= 1ULL << i; }
        }
    }
    return 1;
}

/* ---- clique test: does Q contain a clique of size >= need ? ---- */
static int clq_rec(const u64 *Q, u64 P, int size, int need)
{
    if (size >= need) return 1;
    while (P) {
        if (size + POP(P) < need) return 0;
        int v = CTZ(P);
        P &= P - 1;
        if (clq_rec(Q, P & Q[v], size + 1, need)) return 1;
    }
    return 0;
}

/* ---- exact colouring ---- */
typedef struct {
    const u64 *Q;
    int K;
    uint32_t forb[64];
    int col[64];
    long nodes;
    long nodelimit;   /* 0 = unlimited */
    int aborted;
} cstate;

static int dsat_rec(cstate *s, u64 U, int maxc)
{
    if (!U) return 1;
    if (s->nodelimit && ++s->nodes > s->nodelimit) { s->aborted = 1; return 0; }
    int best = -1, bs = -1, bd = -1;
    for (u64 t = U; t; t &= t - 1) {
        int v = CTZ(t);
        int sat = __builtin_popcount(s->forb[v]);
        int dg = POP(s->Q[v] & U);
        if (sat > bs || (sat == bs && dg > bd)) { best = v; bs = sat; bd = dg; }
    }
    int v = best;
    U &= ~(1ULL << v);
    int lim = maxc + 2; if (lim > s->K) lim = s->K;
    uint32_t allowed = ~s->forb[v] & ((1u << lim) - 1);
    u64 nb = s->Q[v] & U;
    while (allowed) {
        int c = __builtin_ctz(allowed); allowed &= allowed - 1;
        uint32_t bit = 1u << c;
        u64 changed = 0; int fail = 0;
        for (u64 t = nb; t; t &= t - 1) {
            int w = CTZ(t);
            if (!(s->forb[w] & bit)) {
                s->forb[w] |= bit; changed |= 1ULL << w;
                if (__builtin_popcount(s->forb[w]) >= s->K) fail = 1;
            }
        }
        if (!fail) {
            s->col[v] = c;
            if (dsat_rec(s, U, c > maxc ? c : maxc)) return 1;
            if (s->aborted) return 0;
        }
        for (u64 t = changed; t; t &= t - 1) s->forb[CTZ(t)] &= ~bit;
    }
    return 0;
}

/* returns 1 if chi(Q) <= K (colouring left in col[]), 0 otherwise */
static int colourable(const qgraph *q, int K, int *col)
{
    int m = q->m;
    if (m == 0) return 1;
    if (K <= 0) return 0;
    u64 all = (m == 64) ? ~0ULL : ((1ULL << m) - 1);
    if (clq_rec(q->Q, all, 0, K + 1)) return 0;
    cstate s;
    s.Q = q->Q; s.K = K; s.nodes = 0; s.nodelimit = 0; s.aborted = 0;
    for (int i = 0; i < m; ++i) { s.forb[i] = 0; s.col[i] = -1; }
    int r = dsat_rec(&s, all, -1);
    if (r && col) for (int i = 0; i < m; ++i) col[i] = s.col[i];
    return r;
}

static inline int is_good(const uint32_t *A, int n, int K, int *col)
{
    qgraph q;
    if (!build_q(A, n, &q)) return -1;
    return colourable(&q, K, col);
}

#endif
