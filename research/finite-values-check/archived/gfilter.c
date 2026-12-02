/* gfilter.c -- read graph6 (from geng) on stdin, keep K-good graphs,
 * write their nauty canonical codes (same encoding as ext.c) to a file.
 * Usage: gfilter K out.bin   (or K - to only count)
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "nauty.h"
#include "good.h"

typedef unsigned __int128 u128;

static u128 canon_code(const uint32_t *A, int n)
{
    int m = SETWORDSNEEDED(n);
    graph g[16], cg[16];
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

int main(int argc, char **argv)
{
    if (argc < 3) { fprintf(stderr, "usage: gfilter K out.bin|-\n"); return 1; }
    int K = atoi(argv[1]);
    FILE *of = strcmp(argv[2], "-") ? fopen(argv[2], "wb") : NULL;
    char line[256];
    long nin = 0, ngood = 0, hist[130] = {0};
    while (fgets(line, sizeof line, stdin)) {
        if (line[0] == '>' || line[0] == '\n') continue;
        int n = line[0] - 63;
        if (n < 1 || n > 16) { fprintf(stderr, "bad n\n"); return 1; }
        uint32_t A[16] = {0};
        int b = 0, e = 0;
        for (int j = 1; j < n; ++j)
            for (int i = 0; i < j; ++i, ++b) {
                int ch = line[1 + b / 6] - 63;
                if (ch >> (5 - b % 6) & 1) { A[i] |= 1u << j; A[j] |= 1u << i; ++e; }
            }
        ++nin;
        int g = is_good(A, n, K, NULL);
        if (g < 0) { fprintf(stderr, "too many edges\n"); return 1; }
        if (g) {
            ++ngood; hist[e]++;
            if (of) { u128 c = canon_code(A, n); fwrite(&c, 16, 1, of); }
        }
    }
    if (of) fclose(of);
    printf("gfilter K=%d in=%ld good=%ld hist:", K, nin, ngood);
    for (int e = 0; e < 130; ++e) if (hist[e]) printf(" %d:%ld", e, hist[e]);
    printf("\n");
    return 0;
}
