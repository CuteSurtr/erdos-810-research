// Fast C++ probe for:
// 1. Worst-case operator norm ||C_{1,w}||_{2->2} over |w(a)| <= 1 (and special weights)
//    for oscillatory affine operator C_{s,w} f(x) = sum_{a!=0} w(a) e_p(s(a^2 x + a^3)) f(ax + a^2)
// 2. Exact multiplicative-character block norms for beta(a) = a^2, a^3, a^4.
#include <bits/stdc++.h>
using namespace std;
using cd = complex<double>;
const double PI = acos(-1.0);

static inline int modp(long long x, int p) {
    int r = (int)(x % p);
    return r < 0 ? r + p : r;
}

// Power iteration for largest singular value of dense p x p complex matrix A
double top_sv(const vector<cd>& A, int p, vector<cd>& u_out, vector<cd>& v_out, int iters = 80) {
    vector<cd> v(p), u(p), v2(p);
    for (int i = 0; i < p; ++i) v[i] = cd(cos(1.2345 * (i + 1)), sin(2.3456 * (i + 1)));
    double nrm = 0;
    for (int i = 0; i < p; ++i) nrm += norm(v[i]);
    nrm = sqrt(nrm);
    for (int i = 0; i < p; ++i) v[i] /= nrm;

    double sigma = 0.0;
    for (int it = 0; it < iters; ++it) {
        fill(u.begin(), u.end(), cd(0, 0));
        for (int i = 0; i < p; ++i) {
            cd s(0, 0);
            const cd* row = &A[i * p];
            for (int j = 0; j < p; ++j) s += row[j] * v[j];
            u[i] = s;
        }
        double un = 0;
        for (int i = 0; i < p; ++i) un += norm(u[i]);
        sigma = sqrt(un);
        if (sigma < 1e-15) break;
        for (int i = 0; i < p; ++i) u[i] /= sigma;

        fill(v2.begin(), v2.end(), cd(0, 0));
        for (int i = 0; i < p; ++i) {
            cd ui = u[i];
            const cd* row = &A[i * p];
            for (int j = 0; j < p; ++j) v2[j] += conj(row[j]) * ui;
        }
        double vn = 0;
        for (int j = 0; j < p; ++j) vn += norm(v2[j]);
        vn = sqrt(vn);
        if (vn < 1e-15) break;
        for (int j = 0; j < p; ++j) v[j] = v2[j] / vn;
    }
    u_out = u;
    v_out = v;
    return sigma;
}

double op_norm_for_w(int p, const vector<cd>& w, const vector<cd>& ep) {
    vector<cd> A(p * p, cd(0, 0));
    for (int a = 1; a < p; ++a) {
        cd wa = w[a];
        if (norm(wa) == 0.0) continue;
        long long a2 = (1LL * a * a) % p;
        long long a3 = (a2 * a) % p;
        for (int x = 0; x < p; ++x) {
            int y = (int)((1LL * a * x + a2) % p);
            int ph = (int)((a2 * x + a3) % p);
            A[x * p + y] += wa * ep[ph];
        }
    }
    vector<cd> u, v;
    return top_sv(A, p, u, v, 100);
}

// Alternating optimization of max_{||f||=||g||=1, |w(a)|<=1} |<g, C_{1,w} f>|
pair<double, vector<cd>> opt_w(int p, const vector<cd>& ep, int restarts, mt19937_64& rng) {
    uniform_real_distribution<double> uni(0.0, 2.0 * PI);
    normal_distribution<double> gauss(0.0, 1.0);
    double best = 0.0;
    vector<cd> best_w(p, cd(0, 0));

    // Precompute phase & target index for each (a, x)
    vector<int> tgt(p * p), ph(p * p);
    for (int a = 1; a < p; ++a) {
        long long a2 = (1LL * a * a) % p;
        long long a3 = (a2 * a) % p;
        for (int x = 0; x < p; ++x) {
            tgt[a * p + x] = (int)((1LL * a * x + a2) % p);
            ph[a * p + x] = (int)((a2 * x + a3) % p);
        }
    }

    for (int r = 0; r < restarts; ++r) {
        vector<cd> f(p), g(p), w(p, cd(0, 0));
        if (r == 0) {
            // Structured init: f = delta_0
            f[0] = 1.0;
            for (int x = 0; x < p; ++x) g[x] = cd(gauss(rng), gauss(rng));
        } else if (r == 1) {
            // Structured init: f = flat
            for (int x = 0; x < p; ++x) f[x] = 1.0 / sqrt((double)p);
            for (int x = 0; x < p; ++x) g[x] = 1.0 / sqrt((double)p);
        } else if (r == 2) {
            // Quadratic chirp init
            for (int x = 0; x < p; ++x) {
                f[x] = ep[(1LL * x * x) % p] / sqrt((double)p);
                g[x] = ep[(1LL * x * x) % p] / sqrt((double)p);
            }
        } else {
            for (int x = 0; x < p; ++x) {
                f[x] = cd(gauss(rng), gauss(rng));
                g[x] = cd(gauss(rng), gauss(rng));
            }
        }
        auto normalize = [&](vector<cd>& z) {
            double s = 0;
            for (auto& c : z) s += norm(c);
            s = sqrt(s);
            for (auto& c : z) c /= s;
        };
        normalize(f); normalize(g);

        double val = 0.0;
        for (int it = 0; it < 60; ++it) {
            // Optimal w(a) = conj(inner_a) / |inner_a| where inner_a = sum_x conj(g[x]) ep[ph] f[tgt]
            val = 0.0;
            for (int a = 1; a < p; ++a) {
                cd inn(0, 0);
                int base = a * p;
                for (int x = 0; x < p; ++x) {
                    inn += conj(g[x]) * ep[ph[base + x]] * f[tgt[base + x]];
                }
                double mag = abs(inn);
                val += mag;
                w[a] = (mag > 1e-15) ? conj(inn) / mag : cd(1, 0);
            }
            // Update g = C_{1,w} f / ||...||
            fill(g.begin(), g.end(), cd(0, 0));
            for (int a = 1; a < p; ++a) {
                cd wa = w[a];
                int base = a * p;
                for (int x = 0; x < p; ++x) {
                    g[x] += wa * ep[ph[base + x]] * f[tgt[base + x]];
                }
            }
            normalize(g);
            // Update f = C_{1,w}^* g / ||...||
            fill(f.begin(), f.end(), cd(0, 0));
            for (int a = 1; a < p; ++a) {
                cd cwa = conj(w[a]);
                int base = a * p;
                for (int x = 0; x < p; ++x) {
                    f[tgt[base + x]] += cwa * conj(ep[ph[base + x]]) * g[x];
                }
            }
            normalize(f);
        }
        // Compute exact top singular value for this w
        double exact_sv = op_norm_for_w(p, w, ep);
        if (exact_sv > best) {
            best = exact_sv;
            best_w = w;
        }
    }
    return {best, best_w};
}

int main() {
    vector<int> primes = {5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 71, 79, 89, 101};
    mt19937_64 rng(20261216);
    cout << fixed << setprecision(5);
    cout << "p\tw=1\t\tw=half\t\tw=rand\t\tw=opt\t\topt/p^0.5\topt/p^0.75\topt/p^0.875\n";
    for (int p : primes) {
        vector<cd> ep(p);
        for (int k = 0; k < p; ++k) ep[k] = cd(cos(2.0 * PI * k / p), sin(2.0 * PI * k / p));

        vector<cd> w1(p, cd(1, 0)); w1[0] = 0;
        double n1 = op_norm_for_w(p, w1, ep);

        vector<cd> wh(p, cd(0, 0));
        for (int a = 1; a <= (p - 1) / 2; ++a) wh[a] = cd(1, 0);
        double nh = op_norm_for_w(p, wh, ep);

        uniform_real_distribution<double> uni(0.0, 2.0 * PI);
        double nrand = 0.0;
        for (int t = 0; t < 10; ++t) {
            vector<cd> wr(p, cd(0, 0));
            for (int a = 1; a < p; ++a) { double th = uni(rng); wr[a] = cd(cos(th), sin(th)); }
            nrand = max(nrand, op_norm_for_w(p, wr, ep));
        }

        int restarts = (p <= 47 ? 150 : 60);
        auto [nopt, bw] = opt_w(p, ep, restarts, rng);
        cout << p << "\t" << n1 << "\t" << nh << "\t" << nrand << "\t" << nopt << "\t"
             << nopt / pow(p, 0.5) << "\t" << nopt / pow(p, 0.75) << "\t" << nopt / pow(p, 0.875) << "\n";
        cout.flush();
    }
    return 0;
}
