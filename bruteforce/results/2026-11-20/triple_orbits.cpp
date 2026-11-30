#include "cadical.hpp"
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <random>
#include <set>
#include <vector>

// Symmetric (7,4)-free triple families. Each SAT variable selects a whole
// permutation orbit. Violations in proposed families give globally valid
// clauses, including patterns involving three or four different orbits.
using Mask = uint32_t;
using Clock = std::chrono::steady_clock;
int weight(Mask x) { return __builtin_popcount(x); }

struct Deadline : CaDiCaL::Terminator {
  Clock::time_point end;
  explicit Deadline(int seconds) : end(Clock::now() + std::chrono::seconds(seconds)) {}
  bool terminate() override { return Clock::now() >= end; }
};

class OrbitSearch {
 public:
  OrbitSearch(int n, int period, int fixed, int target, int seconds, int seed)
      : n(n), period(period), fixed(fixed), target(target), deadline(seconds), rng(seed) {
    solver.configure("sat");
    solver.set("quiet", 1);
    solver.set("seed", seed);
    solver.set("phase", 0);
    solver.connect_terminator(&deadline);
  }

  void run() {
    generate();
    int total = 0;
    for (const auto& orbit : orbits) total += orbit.size();
    if (total < target) { report("UNSAT"); return; }
    vars = static_cast<int>(orbits.size());
    const int truth = ++vars;
    solver.add(truth); solver.add(0);
    std::vector<int> prior(target + 1, -truth);
    prior[0] = truth;
    for (size_t i = 0; i < orbits.size(); ++i) {
      int orbit = i + 1, w = orbits[i].size();
      std::vector<int> next(target + 1, truth);
      for (int j = 1; j <= target; ++j) {
        int v = next[j] = ++vars;
        solver.clause(-v, prior[j], orbit);
        solver.clause(-v, prior[j], prior[std::max(0,j-w)]);
      }
      prior.swap(next);
      solver.freeze(orbit);
    }
    solver.clause(prior[target]);

    // Two orbits of at least two triples sometimes already contain a forbidden quadruple.
    for (size_t i = 0; i < orbits.size(); ++i) {
      if (deadline.terminate()) { report("UNKNOWN"); return; }
      for (size_t j = 0; j < i; ++j) {
        std::vector<Mask> pair = orbits[i];
        pair.insert(pair.end(), orbits[j].begin(), orbits[j].end());
        if (!admissible(pair)) { solver.clause(-int(i+1), -int(j+1)); ++cuts; }
      }
    }
    std::set<std::vector<int>> cache;
    while (!deadline.terminate()) {
      int status = solver.solve();
      if (status != 10) { report(status == 20 ? "UNSAT" : "UNKNOWN"); return; }
      ++models;
      std::vector<int> positive;
      for (size_t i = 0; i < orbits.size(); ++i)
        if (solver.val(i+1) > 0) positive.push_back(i);
      std::shuffle(positive.begin(), positive.end(), rng);
      std::vector<Mask> family;
      std::vector<int> which;
      for (int i : positive) {
        family.insert(family.end(), orbits[i].begin(), orbits[i].end());
        which.insert(which.end(), orbits[i].size(), i+1);
        if (static_cast<int>(family.size()) >= target) break;
      }
      if (static_cast<int>(family.size()) < target) throw std::logic_error("invalid cardinality model");
      bool clean = true;
      for (size_t a = 0; a < family.size(); ++a)
        for (size_t b = 0; b < a; ++b)
          for (size_t c = 0; c < b; ++c) {
            Mask tri = family[a] | family[b] | family[c];
            if (weight(tri) > 7) continue;
            for (size_t d = 0; d < c; ++d) if (weight(tri | family[d]) <= 7) {
              clean = false;
              std::vector<int> conflict = {which[a],which[b],which[c],which[d]};
              std::sort(conflict.begin(),conflict.end());
              conflict.erase(std::unique(conflict.begin(),conflict.end()),conflict.end());
              if (cache.insert(conflict).second) {
                for (int v : conflict) solver.add(-v);
                solver.add(0);
                ++cuts;
              }
            }
          }
      if (clean) {
        report("SAT");
        for (Mask t : family) std::cout << t << ' ';
        std::cout << '\n';
        return;
      }
    }
    report("UNKNOWN");
  }

 private:
  int n, period, fixed, target, vars = 0, cuts = 0, models = 0;
  Deadline deadline;
  std::mt19937 rng;
  CaDiCaL::Solver solver;
  std::vector<std::vector<Mask>> orbits;

  void report(const char* status) const {
    std::cout << status << ' ' << orbits.size() << ' ' << models << ' ' << cuts << '\n';
  }

  Mask move(Mask v) const {
    Mask image = 0;
    while (v) {
      int x = __builtin_ctz(v);
      v &= v-1;
      int y = x < fixed ? x : ((x-fixed+1)%period == 0 ? x-period+1 : x+1);
      image |= 1u << y;
    }
    return image;
  }

  static bool admissible(const std::vector<Mask>& f) {
    for (size_t i = 0; i < f.size(); ++i)
      for (size_t j = 0; j < i; ++j)
        for (size_t k = 0; k < j; ++k) {
          Mask three = f[i] | f[j] | f[k];
          if (weight(three) <= 7)
            for (size_t h = 0; h < k; ++h) if (weight(three | f[h]) <= 7) return false;
        }
    return true;
  }

  void generate() {
    std::set<Mask> seen;
    for (int a=0; a<n; ++a) for (int b=0; b<a; ++b) for (int c=0; c<b; ++c) {
      Mask start=(1u<<a)|(1u<<b)|(1u<<c);
      if (seen.count(start)) continue;
      std::vector<Mask> orbit;
      Mask x = start;
      do { orbit.push_back(x); seen.insert(x); x=move(x); } while (x!=start);
      if (admissible(orbit)) orbits.push_back(orbit);
    }
    std::shuffle(orbits.begin(), orbits.end(), rng);
  }
};

int main() {
  int n, period, fixed, target, seconds, seed;
  if (!(std::cin >> n >> period >> fixed >> target >> seconds >> seed) || n<7 || n>30 ||
      period<2 || period>n || fixed<0 || fixed>=n || (n-fixed)%period ||
      target<1 || target>n*(n-1)*(n-2)/6 || seconds<1 || seed<0) return 2;
  OrbitSearch(n,period,fixed,target,seconds,seed).run();
}
