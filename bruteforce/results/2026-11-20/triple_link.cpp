#include "cadical.hpp"
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>
#include <vector>

// Fix a maximum-degree point and its disjoint incident pairs in a linear
// triple system. A solution specifies all remaining triples on labeled points.
using Mask = uint32_t;
using Clock = std::chrono::steady_clock;
static int size(Mask x) { return __builtin_popcount(x); }

class Deadline : public CaDiCaL::Terminator {
 public:
  explicit Deadline(int seconds) : end(Clock::now() + std::chrono::seconds(seconds)) {}
  bool terminate() override { return Clock::now() >= end; }
 private:
  Clock::time_point end;
};

class LinkSearch {
 public:
  LinkSearch(int order, int target, int degree, int minimum, int seconds, int seed)
      : n(order), m(target), d(degree), minimum(minimum), stop(seconds) {
    solver.configure("sat");
    solver.set("quiet",1);
    solver.set("seed",seed);
    solver.set("phase",0);
    solver.connect_terminator(&stop);
    for (int i=0; i<d; ++i) fixed.push_back(1u | (3u << (2*i+1)));
    int t=n-1-2*d;
    // With no triple meeting two different link pairs, every remaining
    // triple consumes an outside pair. Linearity permits each such pair once.
    if (m > d+t*(t-1)/2 && d>=2 && t>=1)
      fixed.push_back((1u<<1)|(1u<<3)|(1u<<(2*d+1)));
  }

  void solve() {
    std::vector<Mask> singles=fixed, pairs, threes;
    for (size_t i=0; i<fixed.size(); ++i)
      for (size_t j=0; j<i; ++j) {
        pairs.push_back(fixed[i]|fixed[j]);
        for (size_t k=0; k<j; ++k) threes.push_back(fixed[i]|fixed[j]|fixed[k]);
      }
    for (int a=1; a<n; ++a)
      for (int b=1; b<a; ++b)
        for (int c=1; c<b; ++c) {
          Mask t=(1u<<a)|(1u<<b)|(1u<<c);
          if (std::none_of(singles.begin(),singles.end(),[&](Mask u){ return size(t&u)>=2; }) &&
              fits(t,threes)) candidates.push_back(t);
        }
    vars=candidates.size();
    int truth=++vars;
    solver.clause(truth);
    std::vector<int> ids;
    for (size_t i=0; i<candidates.size(); ++i) {
      int lit=i+1;
      ids.push_back(lit);
      solver.freeze(lit);
      for (size_t j=0; j<i; ++j) {
        if (size(candidates[i]&candidates[j])>=2 || !fits(candidates[i]|candidates[j],pairs))
          solver.clause(-lit,-int(j+1));
      }
    }
    int need=m-static_cast<int>(fixed.size());
    cardinality(ids,need,need,truth);
    for (int x=1; x<n; ++x) {
      std::vector<int> incidence;
      for (size_t i=0; i<candidates.size(); ++i)
        if ((candidates[i]>>x)&1u) incidence.push_back(i+1);
      int already=std::count_if(fixed.begin(),fixed.end(),[&](Mask t){return (t>>x)&1u;});
      cardinality(incidence,std::max(0,minimum-already),d-already,truth);
    }
    while (!stop.terminate()) {
      int answer=solver.solve();
      if (answer!=10) { report(answer==20 ? "UNSAT" : "UNKNOWN"); return; }
      ++models;
      std::vector<Mask> family=fixed;
      std::vector<int> selected(fixed.size(),0);
      for (int lit: ids) if (solver.val(lit)>0) {
        family.push_back(candidates[lit-1]); selected.push_back(lit);
      }
      if (static_cast<int>(family.size())!=m) throw std::logic_error("cardinality mismatch");
      bool good=true;
      for (size_t i=0;i<family.size();++i)
        for (size_t j=0;j<i;++j)
          for (size_t k=0;k<j;++k) {
            Mask u=family[i]|family[j]|family[k];
            if (size(u)>7) continue;
            for (size_t h=0;h<k;++h) if (size(u|family[h])<=7) {
              good=false;
              for (size_t z: {i,j,k,h}) if (selected[z]) solver.add(-selected[z]);
              solver.add(0); ++cuts;
            }
          }
      if (good) {
        report("SAT");
        for (Mask t:family) std::cout<<t<<' ';
        std::cout<<'\n'; return;
      }
    }
    report("UNKNOWN");
  }

 private:
  int n,m,d,minimum,vars=0,models=0,cuts=0;
  Deadline stop;
  CaDiCaL::Solver solver;
  std::vector<Mask> fixed,candidates;

  static bool fits(Mask partial,const std::vector<Mask>& base) {
    return std::none_of(base.begin(),base.end(),[&](Mask t){return size(t|partial)<=7;});
  }
  void report(const char* status) const {
    std::cout<<status<<' '<<candidates.size()<<' '<<models<<' '<<cuts<<'\n';
  }

  // The threshold wire at j means that at least j preceding literals hold.
  // Both directions are necessary because the last row also enforces an upper bound.
  void cardinality(const std::vector<int>& x,int lo,int hi,int truth) {
    int count=x.size();
    if (hi<0 || lo>hi || lo>count) {solver.add(0); return;}
    int cap=std::min(count,hi+1);
    std::vector<int> prev(cap+1,-truth); prev[0]=truth;
    int seen=0;
    for (int lit:x) {
      ++seen;
      auto next=prev;
      for (int j=1; j<=std::min(seen,cap); ++j) {
        int v=next[j]=++vars;
        solver.clause(-prev[j],v);
        solver.clause(-prev[j-1],-lit,v);
        solver.clause(-v,prev[j],lit);
        solver.clause(-v,prev[j],prev[j-1]);
      }
      prev.swap(next);
    }
    if (lo>0) solver.clause(prev[lo]);
    if (hi<count) solver.clause(-prev[hi+1]);
  }
};

int main() {
  int n,m,d,minimum,seconds,seed;
  if (!(std::cin>>n>>m>>d>>minimum>>seconds>>seed) || n<7 || n>30 || d<1 ||
      2*d+1>n || m<d || minimum<0 || minimum>d || seconds<1 || seed<0) return 2;
  LinkSearch(n,m,d,minimum,seconds,seed).solve();
}
