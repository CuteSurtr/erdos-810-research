// isocheck n e [-t]   reads graph6 lines; every graph must have n vertices and e edges. Counts the lines and proves that they are pairwise
// non-isomorphic: different values of an isomorphism-invariant function, and an exhaustive isomorphism search inside every group of equal values.
// With -t every 97th graph is also relabelled at random: the value must not change and the isomorphism search must succeed.
#include "gutil.hpp"
#include <random>
#include <string>
int main(int argc, char **argv) {
    int n = atoi(argv[1]), e = atoi(argv[2]); bool test = argc > 3; char line[256]; struct R { H inv, adj; }; std::vector<R> v; long bad = 0; std::mt19937 rng(810);
    long tested = 0;
    while (fgets(line, sizeof line, stdin)) {
        line[strcspn(line, "\r\n")] = 0; if (!line[0]) continue; Gr g;
        if (!g6read(line, g) || g.n != n || edges(g) != e) { bad++; continue; }
        { H p = 0; int b = 0; for (int j = 1; j < n; j++) for (int i = 0; i < j; i++, b++) if (g.a[j] >> i & 1) p |= (H)1 << b; v.push_back({invariant(g), p}); }
        if (test && v.size() % 97 == 1) { int p[16]; for (int i = 0; i < n; i++) p[i] = i; std::shuffle(p, p + n, rng); Gr h; h.n = n; for (int i = 0; i < n; i++) h.a[i] = 0;
            for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) if (g.a[i] >> j & 1) h.a[p[i]] |= 1u << p[j];
            if (invariant(h) != v.back().inv || !isomorphic(g, h)) { printf("CONTROL FAILED\n"); return 1; } tested++; }
    }
    std::sort(v.begin(), v.end(), [](const R &x, const R &y) { return x.inv < y.inv; }); long groups = 0, shared = 0, pairs = 0, iso = 0;
    auto get = [&](size_t i) { Gr g; g.n = n; for (int j = 0; j < n; j++) g.a[j] = 0; int b = 0; for (int j = 1; j < n; j++) for (int k = 0; k < j; k++, b++) if (v[i].adj >> b & 1) { g.a[j] |= 1u << k; g.a[k] |= 1u << j; } return g; };
    for (size_t i = 0; i < v.size();) { size_t j = i; while (j < v.size() && v[j].inv == v[i].inv) j++; groups++; if (j - i > 1) { shared++; for (size_t x = i; x < j; x++) for (size_t y = x + 1; y < j; y++) { pairs++; iso += isomorphic(get(x), get(y)); } } i = j; }
    printf("n=%d e=%d lines=%zu wrong_size=%ld invariant_values=%ld groups_with_equal_value=%ld pairs_searched=%ld isomorphic_pairs=%ld relabel_controls=%ld\n", n, e, v.size(), bad, groups, shared, pairs, iso, tested);
    return bad || iso;
}
