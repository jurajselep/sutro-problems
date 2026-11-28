// Exact tier-assignment DP on dependency ideals, with an optional expansion cap.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

using Mask = uint64_t;
constexpr int tiers = 7;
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
    return std::hash<std::string>{}(key.frontier) ^ (key.done * 0x9e3779b97f4a7c15ULL);
  }
};
struct Window {
  int n, m, left, right, cap, limit;
  int nodes = 0, hits = 0;
  bool capped = false;
  std::vector<Value> values;
  std::vector<std::vector<int>> sources;
  std::vector<Mask> deps;
  std::vector<int> changing, incoming;
  std::vector<Counts> exterior;
  std::unordered_map<Key, std::pair<int,int>, Hash> memo;
  std::string frontier;
  std::vector<int> assigned, path, best_order, best_tiers;
  int best_cost, best_area = std::numeric_limits<int>::max();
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
  void visit(Mask done, int cost, int remaining_floor, int area) {
    if (cost + remaining_floor > best_cost ||
        (cost + remaining_floor == best_cost && area >= best_area)) return;
    if (done == full) {
      best_cost = cost;
      best_area = area;
      best_order = path;
      best_tiers = assigned;
      return;
    }
    Key key{done, frontier};
    auto [it, fresh] = memo.try_emplace(std::move(key), cost, area);
    if (!fresh) {
      if (it->second <= std::pair{cost, area}) {
        ++hits;
        return;
      }
      it->second = {cost, area};
    }
    if (++nodes > limit) {
      capped = true;
      return;
    }
    const Mask todo = full ^ done;
    for (Mask ready = todo; ready && !capped; ready &= ready-1) {
      int i = __builtin_ctzll(ready);
      if (deps[i] & todo) continue;
      const Mask bit = Mask{1} << i;
      const Mask rest = todo ^ bit;
      std::array<int,2> dead{};
      int dead_count = 0;
      for (int v : sources[i]) {
        if (live_after(v, rest)) continue;
        dead[dead_count++] = v;
        --occupancy[assigned[v]];
        if (values[v].local >= 0) frontier[values[v].local] = 0;
      }
      int v = 32 + left + i;
      const auto& item = values[v];
      path.push_back(i);
      for (int tier : item.domain) {
        if (occupancy[tier] >= 2*tier-1 || !external_fit(v, tier)) continue;
        ++occupancy[tier];
        assigned[v] = tier;
        frontier[item.local] = static_cast<char>(tier);
        alter_exterior(v, tier, 1);
        int width = 0;
        for (int count : occupancy) width += count;
        visit(done | bit, cost + tier*item.reads,
              remaining_floor - item.domain[0]*item.reads, area + width);
        alter_exterior(v, tier, -1);
        --occupancy[tier];
        if (capped) break;
      }
      frontier[item.local] = 0;
      path.pop_back();
      for (int j=0; j<dead_count; ++j) {
        int d = dead[j];
        ++occupancy[assigned[d]];
        if (values[d].local >= 0) frontier[values[d].local] = assigned[d];
      }
    }
  }
  void start(int index, int cost, int remaining_floor) {
    if (capped || cost + remaining_floor > best_cost) return;
    if (index == static_cast<int>(incoming.size())) {
      visit(0, cost, remaining_floor, 0);
      return;
    }
    int v = incoming[index];
    const auto& item = values[v];
    for (int tier : item.domain) {
      if (occupancy[tier] >= 2*tier-1 || !external_fit(v,tier)) continue;
      assigned[v] = tier;
      frontier[item.local] = tier;
      ++occupancy[tier];
      alter_exterior(v,tier,1);
      start(index+1, cost+tier*item.reads, remaining_floor-item.domain[0]*item.reads);
      alter_exterior(v,tier,-1);
      --occupancy[tier];
      frontier[item.local] = 0;
    }
  }
  void run() {
    int entry_count;
    std::cin >> left >> right >> cap >> limit >> entry_count;
    int len = right-left;
    full = (Mask{1} << len)-1;
    changing.clear();
    incoming.resize(entry_count);
    for (int& v : incoming) std::cin >> v;
    for (int v : incoming) changing.push_back(v);
    for (int i=0; i<len; ++i) changing.push_back(32+left+i);
    frontier.assign(changing.size(), 0);
    assigned.resize(n);
    exterior.assign(m+1, Counts{});
    deps.assign(len, 0);
    occupancy = Counts{};
    nodes = hits = 0;
    capped = false;
    best_cost = cap;
    best_area = std::numeric_limits<int>::max();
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
      if (item.birth <= left && left < item.end) ++occupancy[item.home];
      alter_exterior(v,item.home,1);
    }
    int remaining_floor = 0;
    for (int v : changing) {
      auto& item = values[v];
      item.domain.clear();
      for (int tier=1; tier<=tiers; ++tier) {
        if (external_fit(v,tier)) item.domain.push_back(tier);
      }
      remaining_floor += item.domain.front()*item.reads;
    }
    for (int i=0; i<len; ++i) {
      for (int v : sources[left+i]) {
        values[v].uses |= Mask{1} << i;
        if (values[v].birth > left) deps[i] |= Mask{1} << (values[v].birth-left-1);
      }
    }
    auto all_sources = std::move(sources);
    sources.assign(all_sources.begin()+left, all_sources.begin()+right);
    start(0,base,remaining_floor);
    sources = std::move(all_sources);
    std::cout << left << ' ' << right << ' ' << nodes << ' ' << hits << ' ' << capped << ' ';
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
