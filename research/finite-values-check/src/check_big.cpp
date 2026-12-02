// check_big ORDERS   third witness checker, for large graphs given as "n m" and lines "u v c" on standard input (nested constructions, expanded products).
// Every 4-cycle is met once, at its largest vertex v: opposite vertex w < v and two common neighbours a, b < v. For fixed v and w the colours of the
// edges va, aw over all common neighbours a < v must be pairwise different as soon as there are two of them.
// Because only vertices up to v are used, one run gives the results for all prefixes; ORDERS is a comma separated list of orders to print.
// Output per order: n edges colours_used four_cycles rainbow(1/0) proper(1/0). Colours must be below the order for the printed order to be a witness with palette n.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
int main(int argc, char **argv) {
    if (argc < 2) return 2; vector<int> want; for (char *p = argv[1]; *p; p++) { want.push_back(strtol(p, &p, 10)); if (!*p) break; }
    int n; long m; if (scanf("%d %ld", &n, &m) != 2 || n < 1 || n > 20000) return 2;
    vector<vector<pair<int, int>>> nb(n); long cnt = 0; int cmax = -1; int u, v, c;
    while (scanf("%d %d %d", &u, &v, &c) == 3) { if (u < 0 || v < 0 || u >= n || v >= n || u == v || c < 0) return 3; nb[u].push_back({v, c}); nb[v].push_back({u, c}); cnt++; cmax = max(cmax, c); }
    if (cnt != m) return 4;
    for (auto &x : nb) { sort(x.begin(), x.end()); for (size_t i = 1; i < x.size(); i++) if (x[i].first == x[i - 1].first) return 5; }
    int W = cmax / 64 + 1; vector<uint64_t> seen((size_t)n * W, 0); vector<int> stamp(n, -1), t(n, 0), first1(n), first2(n); vector<char> used(cmax + 1, 0), bad(n, 0);
    long edges = 0; unsigned long long cyc = 0; int colours = 0; bool rainbow = true, proper = true; size_t wi = 0; sort(want.begin(), want.end()); vector<int> touched; int maxcol = -1;
    vector<vector<uint64_t>> inc(n);
    for (int x = 0; x < n; x++) {
        touched.clear(); vector<int> cs;
        for (auto &[a, p] : nb[x]) { if (a >= x) break; edges++; maxcol = max(maxcol, p); if (!used[p]) { used[p] = 1; colours++; } cs.push_back(p); }
        if (inc[x].empty()) inc[x].assign(W, 0);
        for (auto &[a, p] : nb[x]) { if (a >= x) break; if (inc[a][p >> 6] >> (p & 63) & 1 || inc[x][p >> 6] >> (p & 63) & 1) proper = false; inc[a][p >> 6] |= 1ULL << (p & 63); inc[x][p >> 6] |= 1ULL << (p & 63); }
        for (auto &[a, p] : nb[x]) { if (a >= x) break;
            for (auto &[w, q] : nb[a]) { if (w >= x) break;
                if (stamp[w] != x) { stamp[w] = x; t[w] = 1; first1[w] = p; first2[w] = q; bad[w] = p == q; touched.push_back(w); continue; }
                uint64_t *s = &seen[(size_t)w * W];
                if (t[w] == 1) { for (int i = 0; i < W; i++) s[i] = 0; if (bad[w]) rainbow = false; s[first1[w] >> 6] |= 1ULL << (first1[w] & 63); s[first2[w] >> 6] |= 1ULL << (first2[w] & 63); }
                t[w]++; if (p == q || s[p >> 6] >> (p & 63) & 1 || s[q >> 6] >> (q & 63) & 1) rainbow = false;
                s[p >> 6] |= 1ULL << (p & 63); s[q >> 6] |= 1ULL << (q & 63); } }
        for (int w : touched) cyc += (unsigned long long)t[w] * (t[w] - 1) / 2;
        while (wi < want.size() && want[wi] == x + 1) { printf("%d %ld %d %llu %d %d%s\n", x + 1, edges, colours, cyc, rainbow, proper, maxcol < x + 1 ? "" : " (a colour is not below the order)"); fflush(stdout); wi++; }
    }
    return 0;
}
