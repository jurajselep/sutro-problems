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
    int original, weight, boundary, rank, endRank;
    Counts exterior, suffix, adjusted;
    Mask uses = 0;
};
struct Op { int size, inputs[2]; Mask deps = 0; };

struct Window {
    int n, incoming, limit, best, keep, maxChanges, band, offset;
    int states = 0, revisits = 0, retained = 0, starts = 0;
    bool truncated = false;
    Mask full;
    std::set<std::vector<int>> emittedOrders;
    Counts free;
    std::vector<Value> values;
    std::vector<Op> ops;
    std::vector<int> storage, order, leftOrder, minimum;
    std::vector<std::vector<int>> tierOrder;
    std::vector<std::unordered_map<std::string, int>> memo;
    std::vector<int> outgoing[tiers+1];

    bool fitsSuffix(int v, int tier) const {
        int count = 1;
        for (int w : outgoing[tier]) count += values[w].endRank >= values[v].endRank;
        if (values[v].suffix[tier] < count) return false;
        for (int w : outgoing[tier]) {
            if (values[w].endRank >= values[v].endRank) continue;
            count = 1;
            for (int z : outgoing[tier]) count += values[z].endRank >= values[w].endRank;
            if (values[w].suffix[tier] < count) return false;
        }
        return true;
    }

    void search(Mask done, Counts capacity, int cost, int adjusted, int lower) {
        if (adjusted+lower-offset > best*128 || cost>best || truncated) return;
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
            if (values[v].boundary != 2 && (values[v].boundary == 1 || (values[v].uses & ~done)))
                key.push_back(storage[v]);
        }
        // A through value never releases capacity in the window. Its suffix
        // consumption depends only on its last-use gap and chosen tier.
        std::vector<int> through;
        for (int v : leftOrder)
            if (values[v].boundary==2) through.push_back(8*values[v].endRank+storage[v]);
        std::sort(through.begin(),through.end());
        for (int code : through) {
            key.push_back(code & 255);
            key.push_back(code >> 8);
        }
        auto [it, inserted] = memo[order.size()].try_emplace(std::move(key),cost);
        if (!inserted) {
            if (it->second <= cost) { ++revisits; return; }
            it->second = cost;
        }
        if (++states>limit) { truncated=true; return; }

        int depth = order.size();
        if (depth>band && !(done & (Mask{1} << (depth-band-1)))) return;
        for (int k=std::max(0,depth-band); k<n && k<=depth+band && !truncated; ++k) {
            Mask bit = Mask{1} << k;
            if ((done & bit) || (ops[k].deps & ~done)) continue;
            Mask after = done | bit;
            Counts available = capacity;
            for (int j=0; j<ops[k].size; ++j) {
                int s=ops[k].inputs[j];
                if (j && s==ops[k].inputs[0]) continue;
                if (storage[s] && values[s].boundary<=0 && !(values[s].uses & ~after))
                    ++available[storage[s]];
            }
            int v=incoming+k;
            const auto& value=values[v];
            for (int t : tierOrder[v]) {
                int extra=value.weight*t;
                int charge=value.adjusted[t];
                if (adjusted+charge+lower-minimum[v]-offset>best*128) break;
                if (!available[t] || (value.boundary==1 && !fitsSuffix(v,t))) continue;
                storage[v]=t;
                order.push_back(k);
                --available[t];
                if (value.boundary==1) outgoing[t].push_back(v);
                search(after,available,cost+extra,adjusted+charge,lower-minimum[v]);
                if (value.boundary==1) outgoing[t].pop_back();
                ++available[t];
                order.pop_back();
            }
        }
    }

    void enter(int position, Counts capacity, Counts loads, int cost, int adjusted, int lower, int changes) {
        if (adjusted+lower-offset>best*128 || truncated) return;
        if (position==(int)leftOrder.size()) {
            ++starts;
            search(0,capacity,cost,adjusted,lower);
            return;
        }
        int v=leftOrder[position];
        const auto& value=values[v];
        for(int t : tierOrder[v]) {
            bool change=t!=value.original;
            if(changes+change>maxChanges || !capacity[t] || loads[t]>=value.exterior[t]) continue;
            if (value.boundary==2 && !fitsSuffix(v,t)) continue;
            storage[v]=t;
            --capacity[t]; ++loads[t];
            if (value.boundary==2) outgoing[t].push_back(v);
            enter(position+1,capacity,loads,cost+value.weight*t,adjusted+value.adjusted[t],
                  lower-minimum[v],changes+change);
            if (value.boundary==2) outgoing[t].pop_back();
            ++capacity[t]; --loads[t];
        }
    }

    bool run() {
        if (!(std::cin >> n >> incoming >> best >> maxChanges >> limit >> keep >> band >> offset)) return false;
        emittedOrders.clear();
        states=revisits=retained=starts=0; truncated=false; full=(Mask{1}<<n)-1;
        values.assign(n+incoming, {});
        storage.assign(n+incoming,0);
        minimum.assign(n+incoming,0);
        tierOrder.assign(n+incoming,{});
        memo.clear(); memo.resize(n);
        leftOrder.clear(); ops.assign(n,{});
        for(int t=1; t<=tiers; ++t) std::cin >> free[t];
        int lower=0;
        for (int v=0; v<n+incoming; ++v) {
            auto& val=values[v];
            std::cin >> val.original >> val.weight >> val.boundary >> val.rank >> val.endRank;
            if (val.boundary==-1 || val.boundary==2) {
                for (int t=1; t<=tiers; ++t) std::cin >> val.exterior[t];
                leftOrder.push_back(v);
            }
            if (val.boundary>0)
                for (int t=1; t<=tiers; ++t) std::cin >> val.suffix[t];
            if (val.boundary==-2) continue;
            for (int t=1; t<=tiers; ++t) {
                std::cin >> val.adjusted[t];
                if (free[t] && (!(val.boundary==-1 || val.boundary==2) || val.exterior[t]) &&
                    (val.boundary<=0 || val.suffix[t])) tierOrder[v].push_back(t);
            }
            auto& ranked=tierOrder[v];
            std::sort(ranked.begin(),ranked.end(),[&](int a,int b){
                return val.adjusted[a]<val.adjusted[b] ||
                       (val.adjusted[a]==val.adjusted[b] && a==val.original && b!=val.original);
            });
            lower += minimum[v]=ranked.empty() ? 1000000 : val.adjusted[ranked[0]];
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
        enter(0,free,{},0,0,lower,0);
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
