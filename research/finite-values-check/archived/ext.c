/* ext.c -- level-by-level extension of k-good graphs (Erdos #810, M(n)).
 *
 * L_j := set of isomorphism classes of k-good graphs on j vertices with
 *        at least f_j edges   (f given on the command line).
 * extend: reads L_{j-1} (canonical codes), writes L_j.
 *
 * Child generation: parent P on p=j-1 vertices, new vertex p with
 * neighbourhood S, |S| = d, subject to
 *   (a) the new vertex has MINIMUM degree in the child:
 *         d <= deg_P(u) for u not in S,  d <= deg_P(u)+1 for u in S;
 *   (b) e(P) + d >= f_j   (or == T in exact mode -x T);
 *   (c) child is k-good (exact test in good.h).
 * Soundness (see report): every k-good G on j vertices with e(G) >= f_j,
 * where f_{j-1} = f_j - floor(2 f_j / j), is obtained from G - v (v a
 * minimum-degree vertex), and G - v lies in L_{j-1}.
 *
 * Usage:
 *   ext -k K -j J -f F [-x T] -i in.bin -o out.bin [-r res -m mod] [-c]
 *     -x T : exact mode, child must have exactly T edges (final level)
 *     -c   : in exact mode, still canonicalise and dedup the output
 *   ext -M out.bin in1.bin in2.bin ...      (merge: sort + unique)
 *   ext -S out.bin                           (write the 1-vertex seed)
 * File format: raw array of 16-byte codes (unsigned __int128, little endian);
 * bit (j*(j-1)/2 + i) set iff i~j (i<j) in the canonical labelling.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <sys/time.h>
#include "nauty.h"
#include "good.h"

typedef unsigned __int128 u128;

static double now(void) { struct timeval tv; gettimeofday(&tv, 0); return tv.tv_sec + 1e-6 * tv.tv_usec; }

static void decode(u128 c, int n, uint32_t *A)
{
    for (int i = 0; i < n; ++i) A[i] = 0;
    int b = 0;
    for (int j = 1; j < n; ++j)
        for (int i = 0; i < j; ++i, ++b)
            if ((c >> b) & 1) { A[i] |= 1u << j; A[j] |= 1u << i; }
}

static u128 encode_raw(const uint32_t *A, int n)
{
    u128 c = 0; int b = 0;
    for (int j = 1; j < n; ++j)
        for (int i = 0; i < j; ++i, ++b)
            if (A[i] >> j & 1) c |= ((u128)1) << b;
    return c;
}

static u128 canon_code(const uint32_t *A, int n)
{
    int m = SETWORDSNEEDED(n);
    graph g[16 * 1], cg[16 * 1];
    int lab[16], ptn[16], orbits[16];
    DEFAULTOPTIONS_GRAPH(options);
    statsblk stats;
    options.getcanon = TRUE;
    EMPTYGRAPH(g, m, n);
    for (int j = 1; j < n; ++j)
        for (int i = 0; i < j; ++i)
            if (A[i] >> j & 1) ADDONEEDGE(g, i, j, m);
    densenauty(g, lab, ptn, orbits, &options, &stats, m, n, cg);
    u128 c = 0; int b = 0;
    for (int j = 1; j < n; ++j)
        for (int i = 0; i < j; ++i, ++b)
            if (ISELEMENT(GRAPHROW(cg, i, m), j)) c |= ((u128)1) << b;
    return c;
}

/* ---- hash set of u128 (code+1 stored, 0 = empty) ---- */
typedef struct { u128 *t; size_t cap, cnt; } hset;
static void hs_init(hset *h, size_t cap) { h->cap = cap; h->cnt = 0; h->t = calloc(cap, sizeof(u128)); if (!h->t) { perror("calloc"); exit(1); } }
static inline size_t hs_hash(u128 x) { uint64_t a = (uint64_t)x, b = (uint64_t)(x >> 64); uint64_t z = a * 0x9E3779B97F4A7C15ULL ^ (b + 0x632BE59BD9B4E019ULL) * 0xC2B2AE3D27D4EB4FULL; z ^= z >> 31; return (size_t)z; }
static void hs_insert(hset *h, u128 x);
static void hs_grow(hset *h)
{
    hset g; hs_init(&g, h->cap * 2);
    for (size_t i = 0; i < h->cap; ++i) if (h->t[i]) hs_insert(&g, h->t[i] - 1);
    free(h->t); *h = g;
}
static void hs_insert(hset *h, u128 x)
{
    if (2 * (h->cnt + 1) > h->cap) hs_grow(h);
    u128 key = x + 1;
    size_t i = hs_hash(x) & (h->cap - 1);
    while (h->t[i]) { if (h->t[i] == key) return; i = (i + 1) & (h->cap - 1); }
    h->t[i] = key; h->cnt++;
}

static int cmp128(const void *a, const void *b)
{
    u128 x = *(const u128 *)a, y = *(const u128 *)b;
    return x < y ? -1 : x > y ? 1 : 0;
}

static u128 *read_file(const char *fn, size_t *cnt)
{
    FILE *f = fopen(fn, "rb");
    if (!f) { perror(fn); exit(1); }
    fseek(f, 0, SEEK_END); long sz = ftell(f); fseek(f, 0, SEEK_SET);
    if (sz % 16) { fprintf(stderr, "bad size %s\n", fn); exit(1); }
    *cnt = sz / 16;
    u128 *a = malloc(sz ? sz : 16);
    if (*cnt && fread(a, 16, *cnt, f) != *cnt) { perror("fread"); exit(1); }
    fclose(f);
    return a;
}

static void write_file(const char *fn, u128 *a, size_t cnt)
{
    char tmp[4096]; snprintf(tmp, sizeof tmp, "%s.tmp", fn);
    FILE *f = fopen(tmp, "wb");
    if (!f) { perror(tmp); exit(1); }
    if (cnt && fwrite(a, 16, cnt, f) != cnt) { perror("fwrite"); exit(1); }
    fclose(f);
    if (rename(tmp, fn)) { perror("rename"); exit(1); }
}

static size_t sort_unique(u128 *a, size_t cnt)
{
    if (!cnt) return 0;
    qsort(a, cnt, sizeof(u128), cmp128);
    size_t k = 1;
    for (size_t i = 1; i < cnt; ++i) if (a[i] != a[k - 1]) a[k++] = a[i];
    return k;
}

int main(int argc, char **argv)
{
    int K = -1, J = -1, F = 0, T = -1, res = 0, mod = 1, canon_final = 0;
    int LN = 0, LT = -1;   /* optional lookahead: final order LN, final target LT */
    const char *in = 0, *out = 0, *dump = 0;
    if (argc >= 3 && !strcmp(argv[1], "-M")) {
        size_t tot = 0, cap = 1024; u128 *all = malloc(cap * 16);
        for (int a = 3; a < argc; ++a) {
            size_t c; u128 *x = read_file(argv[a], &c);
            if (tot + c > cap) { while (tot + c > cap) cap *= 2; all = realloc(all, cap * 16); }
            memcpy(all + tot, x, c * 16); tot += c; free(x);
        }
        size_t u = sort_unique(all, tot);
        write_file(argv[2], all, u);
        printf("merged %zu -> %zu unique\n", tot, u);
        return 0;
    }
    if (argc >= 3 && !strcmp(argv[1], "-S")) {
        u128 z = 0; write_file(argv[2], &z, 1); return 0;
    }
    for (int a = 1; a < argc; ++a) {
        if (!strcmp(argv[a], "-k")) K = atoi(argv[++a]);
        else if (!strcmp(argv[a], "-j")) J = atoi(argv[++a]);
        else if (!strcmp(argv[a], "-f")) F = atoi(argv[++a]);
        else if (!strcmp(argv[a], "-x")) T = atoi(argv[++a]);
        else if (!strcmp(argv[a], "-r")) res = atoi(argv[++a]);
        else if (!strcmp(argv[a], "-m")) mod = atoi(argv[++a]);
        else if (!strcmp(argv[a], "-i")) in = argv[++a];
        else if (!strcmp(argv[a], "-o")) out = argv[++a];
        else if (!strcmp(argv[a], "-c")) canon_final = 1;
        else if (!strcmp(argv[a], "-N")) LN = atoi(argv[++a]);
        else if (!strcmp(argv[a], "-t")) LT = atoi(argv[++a]);
        else if (!strcmp(argv[a], "-D")) dump = argv[++a];
        else { fprintf(stderr, "bad arg %s\n", argv[a]); return 1; }
    }
    if (K < 0 || J < 2 || J > 16 || !in || !out) { fprintf(stderr, "usage\n"); return 1; }
    int p = J - 1;
    size_t npar; u128 *par = read_file(in, &npar);
    FILE *df = 0;
    if (dump) { df = fopen(dump, "wb"); if (!df) { perror(dump); exit(1); } }
    hset hs; hs_init(&hs, 1 << 16);
    size_t nfinal_raw = 0;
    long ncand = 0, ngood = 0, nproc = 0;
    long ncert = 0;
    double t0 = now();
    for (size_t idx = 0; idx < npar; ++idx) {
        if ((long)(idx % mod) != res) continue;
        ++nproc;
        uint32_t A[16];
        decode(par[idx], p, A);
        int deg[16], e = 0, mindeg = 99;
        for (int u = 0; u < p; ++u) { deg[u] = __builtin_popcount(A[u]); e += deg[u]; if (deg[u] < mindeg) mindeg = deg[u]; }
        e /= 2;
        int dlo, dhi;
        if (T >= 0) { dlo = dhi = T - e; }
        else { dlo = F - e; if (dlo < 0) dlo = 0; dhi = p; }
        if (p > 0 && dhi > mindeg + 1) dhi = mindeg + 1;
        if (dhi > p) dhi = p;
        for (int d = dlo; d <= dhi; ++d) {
            if (d < 0) continue;
            /* lookahead: child has e(P)+d edges and min degree d; along a
               min-degree deletion chain delta grows by <= 1 per level, so the
               order-LN descendant has <= e + (LN-J)d + C(LN-J+1,2) edges */
            if (LT >= 0 && LN > J) {
                int r0 = LN - J;
                if (e + d + r0 * d + r0 * (r0 + 1) / 2 < LT) continue;
            }
            uint32_t must = 0, fre = 0;
            int ok = 1;
            for (int u = 0; u < p; ++u) {
                if (deg[u] < d - 1) { ok = 0; break; }
                if (deg[u] == d - 1) must |= 1u << u; else fre |= 1u << u;
            }
            if (!ok) continue;
            int r = d - __builtin_popcount(must);
            int nf = __builtin_popcount(fre);
            if (r < 0 || r > nf) continue;
            int fidx[16], q = 0;
            for (int u = 0; u < p; ++u) if (fre >> u & 1) fidx[q++] = u;
            /* enumerate r-subsets of {0..nf-1} via Gosper */
            uint32_t comb = (r == 0) ? 0 : ((1u << r) - 1);
            uint32_t limit = 1u << nf;
            while (1) {
                uint32_t S = must;
                for (uint32_t t = comb; t; t &= t - 1) S |= 1u << fidx[__builtin_ctz(t)];
                uint32_t B[16];
                for (int u = 0; u < p; ++u) B[u] = A[u] | ((S >> u & 1) ? (1u << p) : 0);
                B[p] = S;
                ++ncand;
                int col[64];
                int g = is_good(B, J, K, col);
                if (g < 0) { fprintf(stderr, "too many edges\n"); exit(1); }
                if (df) {
                    /* record: raw code (16 bytes) + verdict byte padded to 16:
                       0 = rejected by (K+1)-clique, 1 = rejected by search, 2 = good */
                    u128 rc = encode_raw(B, J);
                    unsigned char rec[32]; memset(rec, 0, 32);
                    memcpy(rec, &rc, 16);
                    if (g) rec[16] = 2;
                    else {
                        qgraph qq; build_q(B, J, &qq);
                        u64 all = (qq.m == 64) ? ~0ULL : ((1ULL << qq.m) - 1);
                        rec[16] = clq_rec(qq.Q, all, 0, K + 1) ? 0 : 1;
                    }
                    fwrite(rec, 32, 1, df);
                }
                if (g) {
                    ++ngood;
                    if (T >= 0 && !canon_final) {
                        ++nfinal_raw;
                        hs_insert(&hs, encode_raw(B, J));
                    } else hs_insert(&hs, canon_code(B, J));
                    if (T >= 0 && ncert < 3) {
                        qgraph qq; build_q(B, J, &qq);
                        printf("CERT n=%d e=%d K=%d:", J, qq.m, K);
                        for (int i = 0; i < qq.m; ++i) printf(" (%d,%d,%d)", qq.eu[i], qq.ev[i], col[i]);
                        printf("\n");
                        ++ncert;
                    }
                }
                if (r == 0) break;
                uint32_t c0 = comb & -comb, rr = comb + c0;
                comb = (((rr ^ comb) >> 2) / c0) | rr;
                if (comb >= limit) break;
            }
        }
    }
    if (df) fclose(df);
    size_t cnt = 0;
    u128 *outa = malloc((hs.cnt ? hs.cnt : 1) * 16);
    for (size_t i = 0; i < hs.cap; ++i) if (hs.t[i]) outa[cnt++] = hs.t[i] - 1;
    cnt = sort_unique(outa, cnt);
    write_file(out, outa, cnt);
    /* edge-count histogram of output */
    long hist[130] = {0};
    for (size_t i = 0; i < cnt; ++i) {
        uint64_t lo = (uint64_t)outa[i], hi = (uint64_t)(outa[i] >> 64);
        hist[POP(lo) + POP(hi)]++;
    }
    printf("ext K=%d J=%d F=%d T=%d shard %d/%d: parents %ld cand %ld good %ld out %zu time %.2fs\n",
           K, J, F, T, res, mod, nproc, ncand, ngood, cnt, now() - t0);
    printf("hist:");
    for (int e = 0; e < 130; ++e) if (hist[e]) printf(" %d:%ld", e, hist[e]);
    printf("\n");
    return 0;
}
