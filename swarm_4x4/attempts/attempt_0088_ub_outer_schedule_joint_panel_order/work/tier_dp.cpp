#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <string>
#include <set>
#include <unordered_map>
#include <vector>

constexpr int tiers = 7;
using Mask = uint64_t;
using Counts = std::array<int, tiers+1>;

struct Value {
    int original, weight, boundary, rank;
    Counts exterior;
    Mask uses = 0;
};
struct Op { int size, inputs[2]; Mask deps = 0; };

struct Window {
    int n, incoming, limit, best, keep, maxChanges;
    int states = 0, revisits = 0, retained = 0, starts = 0;
    bool truncated = false;
    Mask full;
    std::set<std::vector<int>> emittedOrders;
    Counts free;
    std::vector<Value> values;
    std::vector<Op> ops;
    std::vector<int> storage, order, leftOrder, minimum;
    std::vector<std::unordered_map<std::string, int>> memo;
    std::vector<int> outgoing[tiers+1];

    bool fitsSuffix(int v, int tier) const {
        int count = 1;
        for (int w : outgoing[tier]) count += values[w].rank >= values[v].rank;
        if (values[v].exterior[tier] < count) return false;
        for (int w : outgoing[tier]) {
            if (values[w].rank >= values[v].rank) continue;
            count = 1;
            for (int z : outgoing[tier]) count += values[z].rank >= values[w].rank;
            if (values[w].exterior[tier] < count) return false;
        }
        return true;
    }

    void search(Mask done, Counts capacity, int cost, int lower) {
        if (cost+lower > best || truncated) return;
        if (done == full) {
            if (cost < best) { retained = 0; emittedOrders.clear(); }
            best = cost;
            if (retained >= keep || !emittedOrders.insert(order).second) return;
            ++retained;
            std::cout << "order " << cost;
            for (int k : order) std::cout << ' ' << k;
            for (int t : storage) std::cout << ' ' << t;
            std::cout << '\n';
            return;
        }
        std::string key;
        key.reserve(8+values.size());
        for (int i=0; i<8; ++i) key.push_back((done >> (8*i)) & 255);
        for (int v=0; v<(int)values.size(); ++v) {
            if (v>=incoming && !(done & (Mask{1} << (v-incoming)))) continue;
            if (values[v].boundary == 1 || (values[v].uses & ~done))
                key.push_back(storage[v]);
        }
        auto [it, inserted] = memo[order.size()].try_emplace(std::move(key),cost);
        if (!inserted) {
            if (it->second <= cost) { ++revisits; return; }
            it->second = cost;
        }
        if (++states>limit) { truncated=true; return; }

        for (int k=0; k<n && !truncated; ++k) {
            Mask bit = Mask{1} << k;
            if ((done & bit) || (ops[k].deps & ~done)) continue;
            Mask after = done | bit;
            Counts available = capacity;
            for (int j=0; j<ops[k].size; ++j) {
                int s=ops[k].inputs[j];
                if (j && s==ops[k].inputs[0]) continue;
                if (storage[s] && values[s].boundary!=1 && !(values[s].uses & ~after))
                    ++available[storage[s]];
            }
            int v=incoming+k;
            const auto& value=values[v];
            for (int t=1; t<=tiers; ++t) {
                int extra=value.weight*t;
                if (cost+extra+lower-minimum[v]>best) break;
                if (!available[t] || (value.boundary==1 && !fitsSuffix(v,t))) continue;
                storage[v]=t;
                order.push_back(k);
                --available[t];
                if (value.boundary==1) outgoing[t].push_back(v);
                search(after,available,cost+extra,lower-minimum[v]);
                if (value.boundary==1) outgoing[t].pop_back();
                ++available[t];
                order.pop_back();
            }
        }
    }

    void enter(int position, Counts capacity, Counts loads, int cost, int lower, int changes) {
        if (cost+lower>best || truncated) return;
        if (position==(int)leftOrder.size()) {
            ++starts;
            search(0,capacity,cost,lower);
            return;
        }
        int v=leftOrder[position];
        const auto& value=values[v];
        for(int t=1; t<=tiers; ++t) {
            bool change=t!=value.original;
            if(changes+change>maxChanges || !capacity[t] || loads[t]>=value.exterior[t]) continue;
            storage[v]=t;
            --capacity[t]; ++loads[t];
            enter(position+1,capacity,loads,cost+value.weight*t,lower-minimum[v],changes+change);
            ++capacity[t]; --loads[t];
        }
    }

    bool run() {
        if (!(std::cin >> n >> incoming >> best >> maxChanges >> limit >> keep)) return false;
        emittedOrders.clear();
        states=revisits=retained=starts=0; truncated=false; full=(Mask{1}<<n)-1;
        values.assign(n+incoming, {});
        storage.assign(n+incoming,0);
        minimum.assign(n+incoming,0);
        memo.clear(); memo.resize(n);
        leftOrder.clear(); ops.assign(n,{});
        for(int t=1; t<=tiers; ++t) std::cin >> free[t];
        int cheapest=1;
        while (!free[cheapest]) ++cheapest;
        int lower=0;
        for (int v=0; v<n+incoming; ++v) {
            auto& val=values[v];
            std::cin >> val.original >> val.weight >> val.boundary >> val.rank;
            int minimumTier=cheapest;
            if (val.boundary==1 || val.boundary==-1) {
                for (int t=1; t<=tiers; ++t) std::cin >> val.exterior[t];
                while (minimumTier<=tiers && !val.exterior[minimumTier]) ++minimumTier;
            }
            if (val.boundary==-1) leftOrder.push_back(v);
            if (val.boundary!=-2) lower += minimum[v]=minimumTier*val.weight;
        }
        std::sort(leftOrder.begin(),leftOrder.end(),[&](int v,int w){return values[v].rank<values[w].rank;});
        for (int k=0; k<n; ++k) {
            auto& op=ops[k];
            std::cin >> op.size;
            for (int j=0; j<op.size; ++j) {
                int s;
                std::cin >> s; op.inputs[j]=s;
                values[s].uses |= Mask{1} << k;
                if (s>=incoming) op.deps |= Mask{1} << (s-incoming);
            }
        }
        enter(0,free,{},0,lower,0);
        std::cout << "end " << best << ' ' << states << ' ' << revisits << ' '
                  << truncated << ' ' << starts << '\n' << std::flush;
        return true;
    }
};

int main() {
    std::ios::sync_with_stdio(false);
    Window window;
    while (window.run()) {}
}
