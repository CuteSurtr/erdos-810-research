// Fast 1-core simulated annealing for square-free subsets of the torus Z_N^2.
// Used to find sharp lower-bound witnesses for sq(11), sq(12), sq(16), etc.
#include <bits/stdc++.h>
using namespace std;

struct SqSA {
    int N;
    vector<int> grid; // N*N
    int cur_size = 0;
    int cur_sq = 0; // number of active squares

    SqSA(int n) : N(n), grid(n * n, 0) {}

    // Count squares containing (r, c) where the other 3 corners are all 1
    inline int sq_through(int r, int c) const {
        int cnt = 0;
        for (int d = 1; d < N; ++d) {
            int rp = (r + d) % N, rm = (r + N - d) % N;
            int cp = (c + d) % N, cm = (c + N - d) % N;
            // (r,c) is top-left: (r, c+d), (r+d, c), (r+d, c+d)
            cnt += grid[r * N + cp] & grid[rp * N + c] & grid[rp * N + cp];
            // Avoid double counting d == N - d when N is even:
            if (2 * d == N) continue;
            // (r,c) is top-right: (r, c-d), (r+d, c), (r+d, c-d)
            cnt += grid[r * N + cm] & grid[rp * N + c] & grid[rp * N + cm];
            // (r,c) is bottom-left: (r-d, c), (r, c+d), (r-d, c+d)
            cnt += grid[rm * N + c] & grid[r * N + cp] & grid[rm * N + cp];
            // (r,c) is bottom-right: (r-d, c), (r, c-d), (r-d, c-d)
            cnt += grid[rm * N + c] & grid[r * N + cm] & grid[rm * N + cm];
        }
        return cnt;
    }

    int verify_exact() const {
        int sz = 0;
        for (int x : grid) sz += x;
        for (int i = 0; i < N; ++i)
            for (int j = 0; j < N; ++j)
                if (grid[i * N + j])
                    for (int d = 1; d < N; ++d)
                        if (grid[((i + d) % N) * N + j] &&
                            grid[i * N + (j + d) % N] &&
                            grid[((i + d) % N) * N + (j + d) % N])
                            return -1;
        return sz;
    }

    vector<pair<int,int>> run(int restarts, int steps_per_restart, uint64_t seed) {
        mt19937_64 rng(seed);
        uniform_real_distribution<double> u01(0.0, 1.0);
        int best_sz = 0;
        vector<int> best_grid(N * N, 0);

        for (int rep = 0; rep < restarts; ++rep) {
            fill(grid.begin(), grid.end(), 0);
            cur_size = 0;
            cur_sq = 0;
            double T0 = 1.2, T1 = 0.03;
            double pen = 1.6;
            for (int st = 0; st < steps_per_restart; ++st) {
                double frac = (double)st / steps_per_restart;
                double T = T0 * pow(T1 / T0, frac);
                int idx = (int)(rng() % (N * N));
                int r = idx / N, c = idx % N;
                int delta_sq = sq_through(r, c);
                int old_v = grid[idx];
                int dsz = old_v ? -1 : 1;
                int dsq = old_v ? -delta_sq : delta_sq;
                double dE = dsz - pen * dsq; // maximize E = size - pen * sq
                if (dE >= 0.0 || u01(rng) < exp(dE / T)) {
                    grid[idx] ^= 1;
                    cur_size += dsz;
                    cur_sq += dsq;
                    if (cur_sq == 0 && cur_size > best_sz) {
                        best_sz = cur_size;
                        best_grid = grid;
                    }
                }
            }
        }
        grid = best_grid;
        int chk = verify_exact();
        assert(chk == best_sz);
        vector<pair<int,int>> pts;
        for (int i = 0; i < N; ++i)
            for (int j = 0; j < N; ++j)
                if (best_grid[i * N + j]) pts.push_back({i, j});
        return pts;
    }
};

int main(int argc, char** argv) {
    int N = atoi(argv[1]);
    int restarts = argc > 2 ? atoi(argv[2]) : 200;
    int steps = argc > 3 ? atoi(argv[3]) : 300000;
    SqSA sa(N);
    auto pts = sa.run(restarts, steps, 20261216 + N);
    cout << "N=" << N << " best_sq=" << pts.size() << "\n";
    cout << "[";
    for (size_t i = 0; i < pts.size(); ++i) {
        if (i) cout << ",";
        cout << "[" << pts[i].first << "," << pts[i].second << "]";
    }
    cout << "]\n";
    return 0;
}
