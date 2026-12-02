/* prune.c -- PRUNE hook for geng: reject intermediate graphs that are not K-good.
 * K is read from the environment variable M810K.
 * Soundness: geng's intermediate graphs are induced subgraphs (on vertices
 * 0..n-1) of every final output graph built from them, and K-goodness is
 * hereditary under vertex deletion, so no K-good output graph is lost.
 * Built with WORDSIZE=32, MAXN=32 (geng default W1 flags), m = 1. */
#include <stdlib.h>
#include "gtools.h"
#include "good.h"

static int KB = -1;
static long long ncalls = 0, nrej = 0;

int m810prune(graph *g, int n, int maxn)
{
    if (KB < 0) {
        const char *s = getenv("M810K");
        KB = s ? atoi(s) : 0;
        if (KB <= 0) { fprintf(stderr, "set M810K\n"); exit(1); }
    }
    uint32_t A[32];
    for (int i = 0; i < n; ++i) {
        A[i] = 0;
        for (int j = 0; j < n; ++j) if (ISELEMENT(g + i, j)) A[i] |= 1u << j;
    }
    ++ncalls;
    int r = is_good(A, n, KB, NULL);
    if (r < 0) { fprintf(stderr, "too many edges\n"); exit(1); }
    if (!r) { ++nrej; return 1; }
    return 0;
}

void m810summary(nauty_counter nout, double cpu)
{
    fprintf(stderr, ">PRUNE calls=%lld rejected=%lld\n", ncalls, nrej);
}
