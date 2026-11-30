#include <algorithm>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <random>
#include <stdexcept>
#include <unordered_map>
#include <vector>

using Mask = uint32_t;
using Clock = std::chrono::steady_clock;
int weight(Mask x) { return __builtin_popcount(x); }

// Search at a fixed cardinality by swapping triples. Scores count the triples
// of current members that would form a forbidden quadruple with a candidate.
class LocalSearch {
 public:
  LocalSearch(int n, unsigned seed) : rng(seed) {
    for (int a = 0; a < n; ++a) for (int b = a+1; b < n; ++b)
      for (int c = b+1; c < n; ++c) {
        Mask mask = (1u<<a)|(1u<<b)|(1u<<c);
        index[mask] = masks.size();
        masks.push_back(mask);
      }
    scores.resize(masks.size());
    used.resize(masks.size());
    banned_until.resize(masks.size());
  }

  int run(const std::vector<Mask>& input, int target, int seconds) {
    std::vector<int> seed;
    for (Mask mask : input) seed.push_back(index.at(mask));
    auto end = Clock::now()+std::chrono::seconds(seconds);
    int steps = 0, restarts = 0, best = 1000000;
    while (Clock::now() < end) {
      std::fill(scores.begin(),scores.end(),0);
      std::fill(used.begin(),used.end(),false);
      std::fill(banned_until.begin(),banned_until.end(),0);
      chosen.clear(); violations = 0;
      std::shuffle(seed.begin(),seed.end(),rng);
      int keep = seed.size();
      if (restarts) keep = keep*(45+rng()%50)/100;
      for (int i = 0; i < keep; ++i) add(seed[i]);
      while (static_cast<int>(chosen.size()) < target) add(choose_add(0));
      int stalled = 0, restart_best = violations;
      for (int iteration = 1; stalled < 750 && Clock::now() < end; ++iteration) {
        best = std::min(best,violations);
        if (!violations) {
          std::cout << "SAT " << steps << ' ' << restarts << '\n';
          for (int id : chosen) std::cout << masks[id] << ' ';
          std::cout << '\n';
          return 0;
        }
        int pick = -1, gain = 0, ties = 0;
        bool noisy = rng()%6 == 0;
        for (int i = 0; i < target; ++i) {
          int id = chosen[i], extra = 0;
          for (int j = 0; j < target; ++j) if (j != i)
            for (int k = j+1; k < target; ++k) if (k != i)
              extra += weight(masks[id] | masks[chosen[j]] | masks[chosen[k]]) <= 7;
          int decrease = scores[id] - extra;
          if (decrease <= 0) continue;
          if (noisy) decrease = 1;
          if (decrease > gain) { gain = decrease; ties = 0; }
          if (decrease == gain && rng()%++ties == 0) pick = i;
        }
        if (pick < 0) throw std::runtime_error("positive violation count but no removable violation");
        int removed = chosen[pick];
        remove(pick);
        banned_until[removed] = iteration+3+rng()%16;
        add(choose_add(iteration));
        if (violations < restart_best) { restart_best = violations; stalled = 0; } else ++stalled;
        ++steps;
      }
      ++restarts;
    }
    std::cout << "UNKNOWN " << steps << ' ' << restarts << ' ' << best << '\n';
    return 0;
  }

 private:
  std::mt19937 rng;
  std::vector<Mask> masks;
  std::unordered_map<Mask,int> index;
  std::unordered_map<Mask,std::vector<int>> nearby;
  std::vector<int> chosen,scores,banned_until;
  std::vector<bool> used;
  int violations = 0;

  void update(int id, int delta) {
    for (size_t i = 0; i < chosen.size(); ++i)
      for (size_t j = i+1; j < chosen.size(); ++j) {
        Mask u = masks[id] | masks[chosen[i]] | masks[chosen[j]];
        if (weight(u) > 7) continue;
        auto it = nearby.find(u);
        if (it == nearby.end()) {
          if (nearby.size() > 70000) nearby.clear();
          auto& options = nearby[u];
          for (size_t k = 0; k < masks.size(); ++k)
            if (weight(u | masks[k]) <= 7) options.push_back(k);
          it = nearby.find(u);
        }
        for (int k : it->second) scores[k] += delta;
      }
  }

  void add(int id) {
    if (used[id]) throw std::runtime_error("duplicate triple");
    violations += scores[id];
    update(id,1);
    used[id] = true;
    chosen.push_back(id);
  }

  void remove(int i) {
    int id = chosen[i];
    chosen[i] = chosen.back();
    chosen.pop_back();
    used[id] = false;
    update(id,-1);
    violations -= scores[id];
  }

  int choose_add(int iter) {
    int best = 1000000, ties = 0, pick = -1;
    for (size_t k = 0; k < masks.size(); ++k) {
      if (used[k] || banned_until[k] > iter) continue;
      if (scores[k] < best) { best = scores[k]; ties = 0; }
      if (scores[k] == best && rng()%++ties == 0) pick = k;
    }
    if (pick < 0) throw std::runtime_error("no available triple");
    return pick;
  }
};

int main() {
  int n, target, seconds, count;
  unsigned seed;
  if (!(std::cin >> n >> target >> seconds >> seed >> count) || n < 7 || n > 30 ||
      target < 1 || target > n*(n-1)*(n-2)/6 || count < 0 || count > target || seconds < 1) return 2;
  std::vector<Mask> input(count);
  for (Mask& t : input) if (!(std::cin >> t)) return 2;
  try { return LocalSearch(n,seed).run(input,target,seconds); }
  catch (const std::exception& e) { std::cerr << e.what() << '\n'; return 2; }
}
