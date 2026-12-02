/* m810.c -- decide chi(Q(G)) <= k for graphs read as graph6 on stdin.
   Q(G): vertices = edges of G; two edges adjacent iff they lie on a common
   4-cycle of G (built by enumerating every 4-cycle directly).
   Outcome per graph: CLIQUE (Q has K_{k+1}, verified), GOOD (explicit
   k-colouring found, verified), NOCOL (exhaustive DSATUR found none).
   usage: m810 k [-g]   (-g: print good graphs with colouring to stdout)
          m810 k -a     (print every graph with its outcome)            */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint64_t u64;
#define MAXN 16
#define MAXM 64
static int n, m, K;
static int eid[MAXN][MAXN], eu[MAXM], ev[MAXM];
static u64 Q[MAXM];
static int col[MAXM];
static long long nodes;

static int parse_g6(const char *s) {
    int i, j, k = 0, b = 0, x = 0;
    n = s[0] - 63; s++;
    if (n < 0 || n > MAXN) return 0;
    m = 0;
    for (i = 0; i < n; i++) for (j = 0; j < n; j++) eid[i][j] = -1;
    for (j = 1; j < n; j++) for (i = 0; i < j; i++) {
        if (k == 0) { x = (*s++) - 63; k = 6; }
        k--; b = (x >> k) & 1;
        if (b) { eid[i][j] = eid[j][i] = 1; }
    }
    /* number edges in lexicographic (i<j) order */
    for (i = 0; i < n; i++) for (j = i + 1; j < n; j++)
        if (eid[i][j] == 1) { if (m >= MAXM) return 0; eu[m] = i; ev[m] = j; eid[i][j] = eid[j][i] = m++; }
        else eid[i][j] = eid[j][i] = -1;
    return 1;
}

static void mark4(int a, int b, int c, int d) {  /* cycle a-b-c-d-a */
    int e[4] = {eid[a][b], eid[b][c], eid[c][d], eid[d][a]};
    if (e[0] < 0 || e[1] < 0 || e[2] < 0 || e[3] < 0) return;
    for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++)
        if (i != j) Q[e[i]] |= 1ULL << e[j];
}
static void buildQ(void) {
    memset(Q, 0, sizeof Q);
    for (int a = 0; a < n; a++) for (int b = a + 1; b < n; b++)
        for (int c = b + 1; c < n; c++) for (int d = c + 1; d < n; d++) {
            mark4(a, b, c, d); mark4(a, b, d, c); mark4(a, c, b, d);
        }
}

/* clique of size >= target? simple B&B with greedy-colouring bound */
static int target, best[MAXM], cur[MAXM], found;
static void clq(u64 P, int sz) {
    if (found) return;
    if (sz >= target) { found = 1; memcpy(best, cur, sizeof(int) * sz); return; }
    /* greedy colour bound */
    u64 U = P; int ncls = 0; int order[MAXM], bound[MAXM], cnt = 0;
    while (U) {
        ncls++; u64 A = U;
        while (A) { int v = __builtin_ctzll(A); A &= ~(1ULL << v); A &= ~Q[v]; U &= ~(1ULL << v); order[cnt] = v; bound[cnt++] = ncls; }
    }
    for (int i = cnt - 1; i >= 0; i--) {
        if (sz + bound[i] < target) return;
        int v = order[i];
        cur[sz] = v;
        clq(P & Q[v], sz + 1);
        if (found) return;
        P &= ~(1ULL << v);
    }
}
static int has_clique(int t) {
    target = t; found = 0;
    u64 all = (m == 64) ? ~0ULL : ((1ULL << m) - 1);
    clq(all, 0);
    if (found) { /* verify */
        for (int i = 0; i < t; i++) for (int j = i + 1; j < t; j++)
            if (!((Q[best[i]] >> best[j]) & 1)) { fprintf(stderr, "clique verify FAIL\n"); exit(2); }
    }
    return found;
}

/* exact k-colourability: DSATUR backtracking */
static int dsat(int ncol, int maxc) {
    nodes++;
    int bv = -1, bs = -1, bd = -1; u64 bforb = 0;
    for (int v = 0; v < m; v++) if (col[v] < 0) {
        u64 forb = 0; int deg = 0;
        for (u64 A = Q[v]; A; A &= A - 1) { int w = __builtin_ctzll(A); if (col[w] >= 0) forb |= 1ULL << col[w]; else deg++; }
        int s = __builtin_popcountll(forb);
        if (s > bs || (s == bs && deg > bd)) { bv = v; bs = s; bd = deg; bforb = forb; }
    }
    if (bv < 0) return 1;
    int lim = maxc + 1 < K ? maxc + 1 : K - 1;  /* new colour at most maxc+1 */
    for (int c = 0; c <= lim; c++) if (!((bforb >> c) & 1)) {
        col[bv] = c;
        if (dsat(ncol + 1, c > maxc ? c : maxc)) return 1;
    }
    col[bv] = -1;
    return 0;
}

int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "usage: m810 k [-g|-a]\n"); return 1; }
    K = atoi(argv[1]);
    int pg = argc > 2 && !strcmp(argv[2], "-g"), pa = argc > 2 && !strcmp(argv[2], "-a");
    char line[256];
    long long tot = 0, ncl = 0, ngood = 0, nnocol = 0;
    while (fgets(line, sizeof line, stdin)) {
        line[strcspn(line, "\r\n")] = 0;
        if (!line[0] || line[0] == '>') continue;
        if (!parse_g6(line)) { fprintf(stderr, "parse fail %s\n", line); return 2; }
        tot++;
        buildQ();
        const char *out;
        if (m > 0 && has_clique(K + 1)) { ncl++; out = "CLIQUE"; }
        else {
            for (int i = 0; i < m; i++) col[i] = -1;
            if (dsat(0, -1)) {
                /* verify colouring against Q */
                for (int i = 0; i < m; i++) {
                    if (col[i] < 0 || col[i] >= K) { fprintf(stderr, "col range FAIL\n"); return 2; }
                    for (u64 A = Q[i]; A; A &= A - 1) if (col[__builtin_ctzll(A)] == col[i]) { fprintf(stderr, "col verify FAIL\n"); return 2; }
                }
                ngood++; out = "GOOD";
                if (pg) {
                    printf("%s %d: [", line, n);
                    for (int i = 0; i < m; i++) printf("%s(%d,%d,%d)", i ? "," : "", eu[i], ev[i], col[i]);
                    printf("]\n");
                }
            } else { nnocol++; out = "NOCOL"; }
        }
        if (pa) {  /* certificate: clique edges, or colouring, or nothing */
            printf("%s %s [", line, out);
            if (out[0] == 'C') for (int i = 0; i < K + 1; i++) printf("%s(%d,%d)", i ? "," : "", eu[best[i]], ev[best[i]]);
            if (out[0] == 'G') for (int i = 0; i < m; i++) printf("%s(%d,%d,%d)", i ? "," : "", eu[i], ev[i], col[i]);
            printf("]\n");
        }
    }
    fprintf(stderr, "k=%d total=%lld clique=%lld good=%lld nocol=%lld dsatur_nodes=%lld\n", K, tot, ncl, ngood, nnocol, nodes);
    return 0;
}
