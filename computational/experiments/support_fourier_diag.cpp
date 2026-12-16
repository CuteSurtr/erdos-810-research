// Analyze actual best AFFQ and AFFARB rainbow-C4 configurations:
// 1. Support matrix M(a, x) = 1_{x in D_a} singular values & nuclear (trace) norm ||M||_*
//    and normalized trace norm t = ||M||_* / p^{3/2} (from arbitrary-intercepts-norm-growth.txt)
// 2. Color-by-column matrix F(a, y) = 1_{edge (x, y) has color a} multiplicative Fourier envelope
//    V(F) = sum_chi max_y |f_chi(y)| (from quadratic-color-fourier.txt, where V = o(p^{1/4}) => m=o(p^2))
// 3. Additive Fourier slice norms of F(a, y) across nonzero y-frequencies s != 0.
#include <bits/stdc++.h>
using namespace std;
using cd = complex<double>;
const double PI = acos(-1.0);

int prim_root(int p) {
    int phi = p - 1;
    vector<int> facs;
    int t = phi;
    for (int d = 2; d * d <= t; ++d) {
        if (t % d == 0) {
            facs.push_back(d);
            while (t % d == 0) t /= d;
        }
    }
    if (t > 1) facs.push_back(t);
    for (int g = 2; g < p; ++g) {
        bool ok = true;
        for (int q : facs) {
            long long r = 1, b = g, e = phi / q;
            while (e) { if (e & 1) r = r * b % p; b = b * b % p; e >>= 1; }
            if (r == 1) { ok = false; break; }
        }
        if (ok) return g;
    }
    return -1;
}

// Compute all singular values of real m x n matrix A (m <= n) via Jacobi eigenvalues of A * A^T
vector<double> singular_values(const vector<vector<double>>& A) {
    int m = (int)A.size();
    int n = (int)A[0].size();
    vector<vector<double>> G(m, vector<double>(m, 0.0));
    for (int i = 0; i < m; ++i)
        for (int j = i; j < m; ++j) {
            double s = 0.0;
            for (int k = 0; k < n; ++k) s += A[i][k] * A[j][k];
            G[i][j] = G[j][i] = s;
        }
    // Cyclic Jacobi for symmetric m x m matrix
    for (int sweep = 0; sweep < 50; ++sweep) {
        double off = 0.0;
        for (int i = 0; i < m; ++i)
            for (int j = i + 1; j < m; ++j) off += G[i][j] * G[i][j];
        if (off < 1e-22) break;
        for (int p = 0; p < m; ++p) {
            for (int q = p + 1; q < m; ++q) {
                double apq = G[p][q];
                if (fabs(apq) < 1e-15) continue;
                double tau = (G[q][q] - G[p][p]) / (2.0 * apq);
                double t = (tau >= 0 ? 1.0 : -1.0) / (fabs(tau) + sqrt(1.0 + tau * tau));
                double c = 1.0 / sqrt(1.0 + t * t);
                double s = t * c;
                double app = G[p][p] - t * apq;
                double aqq = G[q][q] + t * apq;
                G[p][p] = app; G[q][q] = aqq; G[p][q] = G[q][p] = 0.0;
                for (int r = 0; r < m; ++r) {
                    if (r == p || r == q) continue;
                    double arp = G[r][p], arq = G[r][q];
                    G[r][p] = G[p][r] = c * arp - s * arq;
                    G[r][q] = G[q][r] = s * arp + c * arq;
                }
            }
        }
    }
    vector<double> sv(m);
    for (int i = 0; i < m; ++i) sv[i] = sqrt(max(0.0, G[i][i]));
    sort(sv.rbegin(), sv.rend());
    return sv;
}

int main() {
    // Read stdin lines: label p m followed by m pairs (a, x) and p-1 values beta(1)..beta(p-1)
    string label;
    int p, m;
    cout << fixed << setprecision(5);
    cout << "label\tp\tm\tm/p^2\t||M||_*\t\tt=||M||_*/p^1.5\ts1/p\ts2/sqrt(p)\tV(F)\tV/p^0.25\tV/p^0.5\tmax_s_l1/p\n";
    while (cin >> label >> p >> m) {
        vector<int> beta(p, 0);
        for (int a = 1; a < p; ++a) cin >> beta[a];
        vector<vector<double>> M(p - 1, vector<double>(p, 0.0));
        vector<vector<int>> F(p, vector<int>(p, 0)); // F[a][y] for a=1..p-1, y=0..p-1
        for (int i = 0; i < m; ++i) {
            int a, x;
            cin >> a >> x;
            M[a - 1][x] = 1.0;
            int y = (int)((1LL * a * x + beta[a]) % p);
            F[a][y] = 1;
        }
        auto sv = singular_values(M);
        double nuc = 0.0;
        for (double s : sv) nuc += s;
        double t_norm = nuc / pow((double)p, 1.5);
        double s1 = sv[0];
        double s2 = (sv.size() > 1 ? sv[1] : 0.0);

        // Compute V(F) = sum_chi max_y |f_chi(y)| where f_chi(y) = (1/(p-1)) sum_{a!=0} F(a,y) conj(chi(a))
        int g = prim_root(p);
        int phi = p - 1;
        vector<int> dlog(p, 0);
        long long cur = 1;
        for (int k = 0; k < phi; ++k) {
            dlog[cur] = k;
            cur = cur * g % p;
        }
        vector<cd> wphi(phi);
        for (int k = 0; k < phi; ++k)
            wphi[k] = cd(cos(-2.0 * PI * k / phi), sin(-2.0 * PI * k / phi));

        double V = 0.0;
        for (int r = 0; r < phi; ++r) {
            double mx = 0.0;
            for (int y = 0; y < p; ++y) {
                cd sum(0, 0);
                for (int a = 1; a < p; ++a) {
                    if (F[a][y]) {
                        sum += wphi[(1LL * r * dlog[a]) % phi];
                    }
                }
                double mag = abs(sum) / phi;
                if (mag > mx) mx = mag;
            }
            V += mx;
        }

        // Additive y-Fourier slices: for s != 0, sum_a |sum_y F(a,y) e_p(-s y)| / p
        vector<cd> wp(p);
        for (int k = 0; k < p; ++k)
            wp[k] = cd(cos(-2.0 * PI * k / p), sin(-2.0 * PI * k / p));
        double max_s_l1 = 0.0;
        for (int s = 1; s < p; ++s) {
            double l1 = 0.0;
            for (int a = 1; a < p; ++a) {
                cd sum(0, 0);
                for (int y = 0; y < p; ++y) {
                    if (F[a][y]) sum += wp[(1LL * s * y) % p];
                }
                l1 += abs(sum);
            }
            if (l1 > max_s_l1) max_s_l1 = l1;
        }

        cout << label << "\t" << p << "\t" << m << "\t" << (double)m / (p * p) << "\t"
             << nuc << "\t" << t_norm << "\t\t" << s1 / p << "\t" << s2 / sqrt((double)p) << "\t\t"
             << V << "\t" << V / pow((double)p, 0.25) << "\t\t" << V / sqrt((double)p) << "\t"
             << max_s_l1 / p << "\n";
        cout.flush();
    }
    return 0;
}
