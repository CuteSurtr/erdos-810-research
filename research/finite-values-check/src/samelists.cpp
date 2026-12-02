// samelists A.g6 B.g6 [-c]   are the two lists equal up to isomorphism?  (-c: take the complement of every graph of B first)
// Every graph of A must be isomorphic (explicit search) to exactly one graph of B and the lists must have no two isomorphic members.
#include "gutil.hpp"
#include <map>
static std::vector<Gr> rd(const char *f, bool comp) { std::vector<Gr> v; FILE *h = fopen(f, "r"); char l[256]; if (!h) exit(3); while (fgets(l, sizeof l, h)) { l[strcspn(l, "\r\n ")] = 0; if (!l[0]) continue; Gr g; if (!g6read(l, g)) exit(4); if (comp) for (int i = 0; i < g.n; i++) g.a[i] = ~g.a[i] & ((1u << g.n) - 1) & ~(1u << i); v.push_back(g); } fclose(h); return v; }
int main(int argc, char **argv) {
    auto A = rd(argv[1], false), B = rd(argv[2], argc > 3); std::map<H, std::vector<int>> ib, ia; long bad = 0;
    for (size_t i = 0; i < B.size(); i++) { for (int j : ib[invariant(B[i])]) bad += isomorphic(B[j], B[i]); ib[invariant(B[i])].push_back(i); }
    for (size_t i = 0; i < A.size(); i++) { for (int j : ia[invariant(A[i])]) bad += isomorphic(A[j], A[i]); ia[invariant(A[i])].push_back(i); int hit = 0; for (int j : ib[invariant(A[i])]) hit += isomorphic(A[i], B[j]); bad += hit != 1; }
    printf("%s (%zu) and %s (%zu): %s\n", argv[1], A.size(), argv[2], B.size(), !bad && A.size() == B.size() ? "EQUAL up to isomorphism" : "DIFFERENT"); return bad || A.size() != B.size();
}
