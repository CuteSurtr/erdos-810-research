// check_b CYCLIC.txt EDGES.txt OUT   second checker (C++), written separately from check_a.py, method: list every 4-cycle once from the definition.
// A 4-cycle is written a-b-c-d with a the smallest vertex and b < d; all four edges must be present; its four colours are compared pairwise (six tests).
// Output line per witness: key n k m colours_used four_cycles rainbow proper
// Build: c++ -O2 -std=c++17 -o check_b check_b.cpp
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
struct G { int n, k; vector<vector<int>> col; string err; long m = 0; };   // col[u][v] = colour, -1 = no edge
static void put(G &g, long u, long v, long c) {
    if (!g.err.empty()) return;
    if (u < 0 || v < 0 || u >= g.n || v >= g.n || u == v) { g.err = "bad vertex"; return; }
    if (c < 0 || c >= g.k) { g.err = "bad colour"; return; }
    if (g.col[u][v] != -1) { g.err = "edge listed twice"; return; }
    g.col[u][v] = g.col[v][u] = (int)c; g.m++;
}
static string verdict(const G &g) {
    if (!g.err.empty()) return "INVALID " + g.err;
    int n = g.n; vector<vector<int>> nb(n);
    set<int> used; bool proper = true, rainbow = true; long long cyc = 0;
    for (int u = 0; u < n; u++) {
        vector<char> seen(g.k, 0);
        for (int v = 0; v < n; v++) if (g.col[u][v] >= 0) { nb[u].push_back(v); int c = g.col[u][v]; used.insert(c); if (seen[c]) proper = false; seen[c] = 1; }
    }
    for (int a = 0; a < n; a++)
        for (size_t i = 0; i < nb[a].size(); i++) { int b = nb[a][i]; if (b < a) continue;
            for (size_t j = i + 1; j < nb[a].size(); j++) { int d = nb[a][j]; if (d < a) continue;      // a < b < d
                int p = g.col[a][b], q = g.col[a][d];
                for (int c : nb[b]) { if (c <= a || c == d) continue; int s = g.col[c][d]; if (s < 0) continue;
                    int r = g.col[b][c]; cyc++;
                    if (p == q || p == r || p == s || q == r || q == s || r == s) rainbow = false; } } }
    ostringstream o; o << g.m << ' ' << used.size() << ' ' << cyc << ' ' << (rainbow ? 1 : 0) << ' ' << (proper ? 1 : 0); return o.str();
}
int main(int argc, char **argv) {
    if (argc < 4) return 2;
    ofstream out(argv[3]); string line; long tot[2] = {0, 0}, bad[2] = {0, 0}, nr[2] = {0, 0}, pr[2] = {0, 0};
    for (int f = 0; f < 2; f++) {
        ifstream in(argv[1 + f]); if (!in) return 3;
        while (getline(in, line)) {
            istringstream s(line); string key; s >> key; G g; vector<long> w; long x;
            s >> g.n; if (f == 0) g.k = g.n; else s >> g.k;
            while (s >> x) w.push_back(x);
            g.col.assign(g.n, vector<int>(g.n, -1));
            if (f == 0) {                                                 // orbits (d, g): walk each orbit by repeated addition of one
                if (w.size() % 2 || w.empty()) return 4;
                for (size_t j = 0; j < w.size(); j += 2) {
                    long d = w[j], c0 = w[j + 1]; if (d <= 0 || d >= g.n || c0 < 0 || c0 >= g.n) return 5;
                    long u = 0, v = d, c = c0;
                    for (int i = 0; i < g.n; i++) { put(g, u, v, c); if (++u == g.n) u = 0; if (++v == g.n) v = 0; if (++c == g.n) c = 0; }
                }
            } else { if (w.size() % 3) return 6; for (size_t j = 0; j < w.size(); j += 3) put(g, w[j], w[j + 1], w[j + 2]); }
            string r = verdict(g); out << key << ' ' << g.n << ' ' << g.k << ' ' << r << '\n';
            tot[f]++; if (r[0] == 'I') bad[f]++; else { pr[f] += r.back() == '1'; nr[f] += r[r.size() - 3] == '0'; }
        }
        printf("%s: total %ld invalid %ld not_rainbow %ld proper %ld\n", f ? "edges" : "cyclic", tot[f], bad[f], nr[f], pr[f]);
    }
    return 0;
}
