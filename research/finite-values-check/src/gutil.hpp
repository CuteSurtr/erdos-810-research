// gutil.hpp  small graphs (n <= 16) as neighbour bit masks: graph6, isomorphism-invariant 128-bit value, explicit isomorphism test.
#pragma once
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
typedef uint32_t W; typedef uint64_t U; typedef unsigned __int128 H;
struct Gr { int n; W a[16]; };
static inline U mix(U x) { x += 0x9E3779B97F4A7C15ULL; x = (x ^ (x >> 30)) * 0xBF58476D1CE4E5B9ULL; x = (x ^ (x >> 27)) * 0x94D049BB133111EBULL; return x ^ (x >> 31); }
static inline bool g6read(const char *s, Gr &g) {
    g.n = s[0] - 63; if (g.n < 1 || g.n > 16) return false; for (int i = 0; i < g.n; i++) g.a[i] = 0;
    int pos = 1, bit = 5;
    for (int j = 1; j < g.n; j++) for (int i = 0; i < j; i++) { int x = s[pos] - 63; if (x < 0 || x > 63) return false; if (x >> bit & 1) { g.a[i] |= 1u << j; g.a[j] |= 1u << i; } if (--bit < 0) { bit = 5; pos++; } }
    if (bit < 5) pos++;
    return s[pos] == 0;
}
static inline int edges(const Gr &g) { int s = 0; for (int i = 0; i < g.n; i++) s += __builtin_popcount(g.a[i]); return s / 2; }
// colour refinement with the vertices x, y made special (x == y or x < 0: fewer). All operations are symmetric in the labels, so the result
// depends on the isomorphism class of (graph, x, y) only.
static inline void refine(const Gr &g, int x, int y, int rounds, U *c) {
    for (int v = 0; v < g.n; v++) { c[v] = mix(__builtin_popcount(g.a[v])); if (v == x) c[v] = mix(c[v] ^ 0x1111); if (v == y) c[v] = mix(c[v] ^ 0x2222); }
    U d[16];
    for (int r = 0; r < rounds; r++) {
        for (int v = 0; v < g.n; v++) { U s = 0, t = 0; for (W w = g.a[v]; w; w &= w - 1) { U m = mix(c[__builtin_ctz(w)]); s += m; t += m * m ^ (m >> 7); } d[v] = mix(c[v] * 3 + mix(s) + mix(t ^ 0x55)); }
        memcpy(c, d, sizeof(U) * g.n);
    }
}
static inline H invariant(const Gr &g) {
    U A = 0, B = 0, c[16];
    for (int x = 0; x < g.n; x++) for (int y = 0; y < g.n; y++) {
        if (x == y) continue;
        refine(g, x, y, 3, c); U s = 0, t = 0; for (int v = 0; v < g.n; v++) { U m = mix(c[v]); s += m; t += mix(m ^ 0x77); }
        U e = g.a[x] >> y & 1; A += mix(s + e * 0x1234567); B += mix(t ^ mix(s + e));
    }
    return (H)A << 64 | B;
}
// explicit search for an isomorphism g -> h (exhaustive backtracking; refined colours only restrict the candidates, which no isomorphism violates)
static bool isoRec(const Gr &g, const Gr &h, const U *cg, const U *ch, const int *ord, int i, int *map, W used) {
    if (i == g.n) return true;
    int v = ord[i];
    for (int w = 0; w < h.n; w++) {
        if (used >> w & 1 || cg[v] != ch[w]) continue;
        bool ok = true; for (int j = 0; j < i && ok; j++) ok = (g.a[v] >> ord[j] & 1) == (h.a[w] >> map[ord[j]] & 1);
        if (!ok) continue;
        map[v] = w; if (isoRec(g, h, cg, ch, ord, i + 1, map, used | 1u << w)) return true;
    }
    return false;
}
static inline bool isomorphic(const Gr &g, const Gr &h) {
    if (g.n != h.n || edges(g) != edges(h)) return false;
    U cg[16], ch[16]; refine(g, -1, -1, 4, cg); refine(h, -1, -1, 4, ch);
    int ord[16], map[16]; for (int i = 0; i < g.n; i++) ord[i] = i;
    auto mult = [&](int v) { int s = 0; for (int w = 0; w < g.n; w++) s += cg[w] == cg[v]; return s; };
    std::sort(ord, ord + g.n, [&](int x, int y) { int mx = mult(x), my = mult(y); return mx != my ? mx < my : x < y; });
    return isoRec(g, h, cg, ch, ord, 0, map, 0);
}
