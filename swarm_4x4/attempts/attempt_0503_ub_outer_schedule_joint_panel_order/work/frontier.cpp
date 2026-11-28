// Exact tier-assignment DP on dependency ideals, with an optional expansion cap.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <numeric>
#include <random>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

using Mask = __uint128_t;
#ifndef FRONTIER_TIERS
#define FRONTIER_TIERS 7
#endif
constexpr int tiers = FRONTIER_TIERS;
using Counts = std::array<int, tiers + 1>;
struct Value {
  int birth, end, reads, home;
  Mask uses = 0;
  int local = -1;
  std::vector<int> domain;
};
struct Key {
  Mask done;
  std::string frontier;
  bool operator==(const Key&) const = default;
};
struct Hash {
  size_t operator()(const Key& key) const {
    return std::hash<std::string>{}(key.frontier) ^
           (static_cast<uint64_t>(key.done) * 0x9e3779b97f4a7c15ULL) ^
           (static_cast<uint64_t>(key.done >> 64) * 0x3bb7af54a2a1026bULL);
  }
};
struct Window {
  int n, m, left, right, cap, limit, weight, band, radius, max_moves;
  unsigned seed;
  int nodes = 0, hits = 0, entry_nodes = 0;
  bool capped = false;
  std::vector<Value> values;
  std::vector<std::vector<int>> sources;
  std::vector<Mask> deps;
  std::vector<int> changing, incoming;
  std::vector<Counts> exterior;
  using Label = std::pair<int,int>;
  std::unordered_map<Key, std::vector<Label>, Hash> memo;
  std::vector<int> candidate_order, area_weights, egress;
  Counts right_used{};
  int area_live = 0;
  std::string frontier;
  std::vector<int> assigned, path, best_order, best_tiers;
  int best_cost, best_area, best_objective;
  int objective(int cost, int area) const {
    return weight < 0 ? cost*1000000 + area : weight*cost + area;
  }
  Mask full;
  Counts occupancy{};

  bool external_fit(int v, int tier) const {
    const auto& item = values[v];
    for (int t = item.birth; t < item.end; ++t) {
      if (left <= t && t <= right) {
        t = right;
        continue;
      }
      if (exterior[t][tier] >= 2*tier-1) return false;
    }
    return true;
  }
  void alter_exterior(int v, int tier, int delta) {
    const auto& item = values[v];
    for (int t = item.birth; t < item.end; ++t) {
      if (left <= t && t <= right) {
        t = right;
        continue;
      }
      exterior[t][tier] += delta;
    }
  }
  bool live_after(int v, Mask todo) const {
    return values[v].end > right || (values[v].uses & todo);
  }
  // Relax each tier domain to a suffix and pack the highest read counts
  // among eligible values into each tier. All members coexist at one cut.
  struct Bound {
    int total = 0, independent = 0, count = 0;
    std::array<std::array<int,16>,tiers+1> buckets{};
    void add(const Value& value) {
      int low = value.domain.front();
      ++buckets[low][value.reads];
      ++count;
      independent += low*value.reads;
    }
    int correction(const Counts& used) {
      std::array<int,16> pending{};
      for (int tier=1; count && tier<=tiers; ++tier) {
        for (int reads=1; reads<16; ++reads) pending[reads] += buckets[tier][reads];
        int slots = 2*tier-1-used[tier];
        for (int reads=15; slots && reads; --reads) {
          int take = std::min(slots,pending[reads]);
          pending[reads] -= take;
          slots -= take;
          count -= take;
          total += tier*reads*take;
        }
      }
      return count ? 10000 : total-independent;
    }
  };
  int egress_bound(Mask done) const {
    Bound bound;
    for (int v : egress) {
      if (!(done & (Mask{1} << (v-32-left)))) bound.add(values[v]);
    }
    return bound.correction(right_used);
  }
  int ingress_bound(int index) const {
    Bound bound;
    for (int j=index; j<static_cast<int>(incoming.size()); ++j) bound.add(values[incoming[j]]);
    return bound.correction(occupancy);
  }
  void visit(Mask done, int cost, int remaining_floor, int area) {
    int lower = cost + remaining_floor + egress_bound(done);
    if (lower > cap || objective(lower,area) >= best_objective) return;
    if (done == full) {
      best_cost = cost;
      best_objective = objective(cost,area);
      best_area = area;
      best_order = path;
      best_tiers = assigned;
      return;
    }
    Key key{done, frontier};
    auto& labels = memo[std::move(key)];
    if (std::any_of(labels.begin(),labels.end(),[&](Label l) {
          return weight < 0 ? l <= Label{cost,area} : l.first <= cost && l.second <= area;
        })) {
      ++hits;
      return;
    }
    std::erase_if(labels,[&](Label l) {
      return weight < 0 ? Label{cost,area} <= l : cost <= l.first && area <= l.second;
    });
    labels.emplace_back(cost,area);
    if (++nodes + entry_nodes > limit) {
      capped = true;
      return;
    }
    const Mask todo = full ^ done;
    for (int i : candidate_order) {
      if (capped) break;
      const Mask bit = Mask{1} << i;
      if (!(todo & bit) || (deps[i] & todo)) continue;
      const Mask rest = todo ^ bit;
      std::array<int,2> dead{};
      int dead_count = 0;
      for (int v : sources[i]) {
        if (live_after(v, rest)) continue;
        dead[dead_count++] = v;
        --occupancy[assigned[v]];
        area_live -= area_weights[v];
        if (values[v].local >= 0) frontier[values[v].local] = 0;
      }
      int v = 32 + left + i;
      const auto& item = values[v];
      path.push_back(i);
      area_live += area_weights[v];
      for (int tier : item.domain) {
        if (occupancy[tier] >= 2*tier-1 || !external_fit(v, tier)) continue;
        ++occupancy[tier];
        assigned[v] = tier;
        frontier[item.local] = static_cast<char>(tier);
        alter_exterior(v, tier, 1);
        if (item.end > right) ++right_used[tier];
        visit(done | bit, cost + tier*item.reads, remaining_floor-item.domain.front()*item.reads,
              area + area_live);
        if (item.end > right) --right_used[tier];
        alter_exterior(v, tier, -1);
        --occupancy[tier];
        if (capped) break;
      }
      frontier[item.local] = 0;
      path.pop_back();
      area_live -= area_weights[v];
      for (int j=0; j<dead_count; ++j) {
        int d = dead[j];
        ++occupancy[assigned[d]];
        area_live += area_weights[d];
        if (values[d].local >= 0) frontier[values[d].local] = assigned[d];
      }
    }
  }
  void start(int index, int cost, int remaining_floor, int moves_left) {
    if (capped || cost + remaining_floor + ingress_bound(index) > cap) return;
    if (++entry_nodes + nodes > limit) {
      capped = true;
      return;
    }
    if (index == static_cast<int>(incoming.size())) {
      visit(0, cost, remaining_floor, 0);
      return;
    }
    int v = incoming[index];
    const auto& item = values[v];
    auto ordered = item.domain;
    auto home = std::find(ordered.begin(),ordered.end(),item.home);
    std::rotate(ordered.begin(),home,home+1);
    for (int tier : ordered) {
      int moved = tier != item.home;
      if (moved > moves_left) continue;
      if (occupancy[tier] >= 2*tier-1 || !external_fit(v,tier)) continue;
      assigned[v] = tier;
      frontier[item.local] = tier;
      ++occupancy[tier];
      alter_exterior(v,tier,1);
      if (item.end > right) ++right_used[tier];
      area_live += area_weights[v];
      start(index+1, cost+tier*item.reads, remaining_floor-item.domain.front()*item.reads, moves_left-moved);
      area_live -= area_weights[v];
      if (item.end > right) --right_used[tier];
      alter_exterior(v,tier,-1);
      --occupancy[tier];
      frontier[item.local] = 0;
    }
  }
  void run() {
    int entry_count, precedence_count;
    std::cin >> left >> right >> cap >> limit >> weight >> band >> seed >> radius >> max_moves >> entry_count;
    int len = right-left;
    full = (Mask{1} << len)-1;
    changing.clear();
    incoming.resize(entry_count);
    for (int& v : incoming) std::cin >> v;
    std::cin >> precedence_count;
    std::vector<std::pair<int,int>> precedence(precedence_count);
    for (auto& [before, after] : precedence) std::cin >> before >> after;
    for (int v : incoming) changing.push_back(v);
    for (int i=0; i<len; ++i) changing.push_back(32+left+i);
    frontier.assign(changing.size(), 0);
    assigned.resize(n);
    exterior.assign(m+1, Counts{});
    deps.assign(len, 0);
    occupancy = Counts{};
    right_used = Counts{};
    candidate_order.resize(len);
    std::iota(candidate_order.begin(),candidate_order.end(),0);
    area_weights.assign(n,1);
    std::mt19937 rng(seed);
    if (seed) {
      for (int& a : area_weights) a = 1+rng()%5;
      std::shuffle(candidate_order.begin(),candidate_order.end(),rng);
    }
    area_live = 0;
    egress.clear();
    nodes = hits = entry_nodes = 0;
    capped = false;
    best_cost = cap;
    best_area = best_objective = std::numeric_limits<int>::max();
    memo.clear();
    best_order.clear();
    for (int v=0; v<n; ++v) {
      values[v].uses = 0;
      values[v].local = -1;
      assigned[v] = values[v].home;
    }
    for (int i=0; i<static_cast<int>(changing.size()); ++i) values[changing[i]].local = i;
    int base = 0;
    for (int v=0; v<n; ++v) {
      const auto& item = values[v];
      if (item.local >= 0) continue;
      base += item.home * item.reads;
      if (item.birth <= left && left < item.end) {
        ++occupancy[item.home];
        area_live += area_weights[v];
      }
      if (item.birth <= right && right < item.end) ++right_used[item.home];
      alter_exterior(v,item.home,1);
    }
    int remaining_floor = 0;
    for (int v : changing) {
      auto& item = values[v];
      item.domain.clear();
      for (int tier=1; tier<=tiers; ++tier) {
        if (radius && item.birth <= left && std::abs(item.home-tier)>radius) continue;
        if (external_fit(v,tier)) item.domain.push_back(tier);
      }
      remaining_floor += item.domain.front()*item.reads;
      if (item.birth > left && item.end > right) egress.push_back(v);
    }
    for (int i=0; i<len; ++i) {
      for (int v : sources[left+i]) {
        values[v].uses |= Mask{1} << i;
        if (values[v].birth > left) deps[i] |= Mask{1} << (values[v].birth-left-1);
      }
    }
    std::sort(egress.begin(),egress.end(),[&](int a,int b) { return values[a].reads > values[b].reads; });
    for (auto [before,after] : precedence) deps[after-left] |= Mask{1} << (before-left);
    if (band) {
      for (int i=band+1; i<len; ++i) deps[i] |= (Mask{1} << (i-band))-1;
    }
    // Every unlisted operation stays in its own singleton order block.
    std::vector<bool> movable(len,true);
    int island_count;
    std::cin >> island_count;
    if (island_count) {
      std::fill(movable.begin(),movable.end(),false);
      std::vector<int> first(len);
      std::iota(first.begin(), first.end(), 0);
      for (int j=0; j<island_count; ++j) {
        int begin,end;
        std::cin >> begin >> end;
        for (int i=begin-left; i<end-left; ++i) {
          movable[i] = true;
          first[i] = begin-left;
        }
      }
      for (int i=0; i<len; ++i) {
        deps[i] |= (Mask{1} << first[i])-1;
        if (!movable[i]) {
          auto& v = values[32+left+i];
          remaining_floor += (v.home-v.domain.front())*v.reads;
          v.domain.assign(1,v.home);
        }
      }
    }
    auto all_sources = std::move(sources);
    sources.assign(all_sources.begin()+left, all_sources.begin()+right);
    std::sort(incoming.begin(),incoming.end(),[&](int a,int b) {
      return std::pair{values[a].domain.size(),-values[a].reads} <
             std::pair{values[b].domain.size(),-values[b].reads};
    });
    start(0,base,remaining_floor,max_moves);
    sources = std::move(all_sources);
    std::cout << left << ' ' << right << ' ' << nodes+entry_nodes << ' ' << hits << ' ' << capped << ' ';
    if (best_order.empty()) std::cout << -1;
    else {
      std::cout << best_cost << ' ' << best_area;
      for (int i : best_order) std::cout << ' ' << left+i;
      for (int v : best_tiers) std::cout << ' ' << v;
    }
    std::cout << std::endl;
  }
};
int main() {
  Window w;
  int count;
  std::cin >> w.n >> w.m >> count;
  w.values.resize(w.n);
  for (auto& v : w.values) std::cin >> v.birth >> v.end >> v.reads >> v.home;
  w.sources.resize(w.m);
  for (auto& src : w.sources) {
    int k;
    std::cin >> k;
    src.resize(k);
    for (int& v : src) std::cin >> v;
  }
  while (count--) w.run();
}
