// Fast 1-core conflict-repair simulated annealing for torus square-free subsets of Z_N^2.
// Always maintains a 100% valid square-free subset S.
// Move: pick an absent cell (r, c), collect all axis-parallel squares it would complete
// (each gives 3 other occupied corners), greedily cover them by evicting at most K cells
// (with randomized hitting-set choice), accept with Metropolis exp((1 - evicted)/T).
#include <bits/stdc++.h>
using namespace std;

struct RepairSA {
    int N;
    vector<uint8_t> g;
    int sz = 0;

    RepairSA(int n) : N(n), g(n * n, 0) {}

    bool verify_exact(int& out_sz) const {
        out_sz = 0;
        for (int x : g) out_sz += x;
        for (int i = 0; i < N; ++i)
            for (int j = 0; j < N; ++j)
                if (g[i * N + j])
                    for (int d = 1; d < N; ++d)
                        if (g[((i + d) % N) * N + j] &&
                            g[i * N + (j + d) % N] &&
                            g[((i + d) % N) * N + (j + d) % N])
                            return false;
        return true;
    }

    // Collect all squares completed if (r, c) is added. Each square represented as 3 other cell indices.
    inline void find_completed(int r, int c, vector<array<int, 3>>& out) const {
        out.clear();
        for (int d = 1; d < N; ++d) {
            int rp = (r + d) % N, rm = (r + N - d) % N;
            int cp = (c + d) % N, cm = (c + N - d) % N;
            int a = r * N + cp, b = rp * N + c, ab = rp * N + cp;
            if (g[a] && g[b] && g[ab]) out.push_back({a, b, ab});
            if (2 * d == N) continue;
            int a2 = r * N + cm, b2 = rp * N + c, ab2 = rp * N + cm;
            if (g[a2] && g[b2] && g[ab2]) out.push_back({a2, b2, ab2});
            int a3 = rm * N + c, b3 = r * N + cp, ab3 = rm * N + cp;
            if (g[a3] && g[b3] && g[ab3]) out.push_back({a3, b3, ab3});
            int a4 = rm * N + c, b4 = r * N + cm, ab4 = rm * N + cm;
            if (g[a4] && g[b4] && g[ab4]) out.push_back({a4, b4, ab4});
        }
    }

    vector<pair<int, int>> run(int restarts, int steps_per_restart, uint64_t seed) {
        mt19937_64 rng(seed);
        uniform_real_distribution<double> u01(0.0, 1.0);
        int best_sz = 0;
        vector<uint8_t> best_g(N * N, 0);
        vector<array<int, 3>> sqs;
        sqs.reserve(64);
        vector<int> evict;
        evict.reserve(8);
        vector<int> tabu(N * N, -1);

        for (int rep = 0; rep < restarts; ++rep) {
            fill(g.begin(), g.end(), 0);
            fill(tabu.begin(), tabu.end(), -1);
            sz = 0;
            // Random greedy init
            vector<int> perm(N * N);
            iota(perm.begin(), perm.end(), 0);
            shuffle(perm.begin(), perm.end(), rng);
            for (int idx : perm) {
                find_completed(idx / N, idx % N, sqs);
                if (sqs.empty()) { g[idx] = 1; sz++; }
            }
            if (sz > best_sz) { best_sz = sz; best_g = g; }

            double T0 = 0.65, T1 = 0.04;
            int tabu_len = max(3, N / 2);
            for (int st = 0; st < steps_per_restart; ++st) {
                double frac = (double)st / steps_per_restart;
                double T = T0 * pow(T1 / T0, frac);
                int idx = (int)(rng() % (N * N));
                if (g[idx]) continue;
                if (tabu[idx] > st) continue;
                find_completed(idx / N, idx % N, sqs);
                if (sqs.empty()) {
                    g[idx] = 1;
                    sz++;
                    if (sz > best_sz) { best_sz = sz; best_g = g; }
                    continue;
                }
                if ((int)sqs.size() > 8) continue;
                // Find a small hitting set of `sqs` (up to 3 evictions)
                evict.clear();
                bool ok = true;
                for (const auto& tri : sqs) {
                    bool hit = false;
                    for (int e : evict) {
                        if (e == tri[0] || e == tri[1] || e == tri[2]) { hit = true; break; }
                    }
                    if (hit) continue;
                    if ((int)evict.size() >= 3) { ok = false; break; }
                    // Prefer a corner that hits the most remaining squares (with tie-break noise)
                    int best_c = tri[rng() % 3];
                    int best_hits = 0;
                    for (int k = 0; k < 3; ++k) {
                        int cand = tri[k];
                        int h = 0;
                        for (const auto& t2 : sqs)
                            if (t2[0] == cand || t2[1] == cand || t2[2] == cand) h++;
                        if (h > best_hits || (h == best_hits && (rng() & 1))) {
                            best_hits = h;
                            best_c = cand;
                        }
                    }
                    evict.push_back(best_c);
                }
                if (!ok) continue;
                int delta = 1 - (int)evict.size();
                if (delta >= 0 || u01(rng) < exp((double)delta / T)) {
                    g[idx] = 1;
                    for (int e : evict) {
                        g[e] = 0;
                        tabu[e] = st + tabu_len;
                    }
                    sz += delta;
                    if (sz > best_sz) { best_sz = sz; best_g = g; }
                }
            }
        }
        g = best_g;
        int chk_sz = 0;
        bool valid = verify_exact(chk_sz);
        assert(valid && chk_sz == best_sz);
        vector<pair<int, int>> pts;
        for (int i = 0; i < N; ++i)
            for (int j = 0; j < N; ++j)
                if (best_g[i * N + j]) pts.push_back({i, j});
        return pts;
    }
};

int main(int argc, char** argv) {
    // Compare against AFFQ beta=0 best known: m_max = 1 + sq(p-1)
    vector<pair<int, int>> targets = {
        {11, 64}, {12, 77}, {16, 130}, {18, 156}, {22, 224},
        {28, 346}, {30, 384}, {36, 546}, {40, 665}, {42, 681},
        {46, 802}, {52, 1007}, {58, 1191}, {60, 1266}
    };
    int restarts = argc > 1 ? atoi(argv[1]) : 40;
    int mult = argc > 2 ? atoi(argv[2]) : 2500;
    for (auto [N, prev_sq] : targets) {
        RepairSA sa(N);
        auto pts = sa.run(restarts, mult * N * N, 20261216 + N * 131);
        int gain = (int)pts.size() - prev_sq;
        cout << "N=" << N << " (p=" << N + 1 << "): prev_sq=" << prev_sq
             << " new_sq=" << pts.size() << " (m=" << pts.size() + 1 << ", gain=" << (gain >= 0 ? "+" : "") << gain << ")\n";
        cout.flush();
        if (gain > 0) {
            string path = "sq_table/sq" + to_string(N) + "_improved_" + to_string(pts.size()) + ".json";
            ofstream fout(path);
            fout << "{\"n\":" << N << ",\"sq\":" << pts.size() << ",\"m_beta0\":" << pts.size() + 1 << ",\"witness\":[";
            for (size_t i = 0; i < pts.size(); ++i) {
                if (i) fout << ",";
                fout << "[" << pts[i].first << "," << pts[i].second << "]";
            }
            fout << "]}\n";
        }
    }
    return 0;
}
