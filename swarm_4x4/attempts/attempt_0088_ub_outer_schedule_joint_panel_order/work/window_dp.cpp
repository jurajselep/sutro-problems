#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <limits>
#include <string>
#include <set>
#include <unordered_map>
#include <vector>

using Mask = uint64_t;
struct Op { int arity, sources[2]; Mask deps; };
struct Window {
    int n, first, values, cap, initialScore, limit, retain;
    std::vector<Op> ops;
    std::vector<int> original, reads, endAddress, minimum;
    std::vector<Mask> users;
    std::vector<int> place, order, destinations;
    std::vector<std::unordered_map<std::string, int>> frontier;
    std::vector<bool> special;
    std::vector<int> tier;
    int best, retained = 0, states = 0, merges = 0;
    bool truncated = false;
    Mask full;
    std::set<std::vector<int>> emittedOrders;

    void search(Mask done, Mask occupied, int score, int lower) {
        if (score + lower > best || truncated) return;
        if (done == full) {
            if (score < best) { retained = 0; emittedOrders.clear(); }
            best = score;
            if (retained >= retain || !emittedOrders.insert(order).second) return;
            ++retained;
            std::cout << "order " << score;
            for (int k : order) std::cout << ' ' << k;
            for (int a : destinations) std::cout << ' ' << a;
            std::cout << '\n';
            return;
        }
        std::string key;
        key.reserve(8 + values - first);
        for (int k = 0; k < 8; ++k) key.push_back((done >> (8*k)) & 255);
        for (int v = first; v < values; ++v)
            if ((done & (Mask{1} << (v-first))) &&
                ((users[v] & ~done) || endAddress[v]))
                key.push_back(special[place[v]] ? place[v] : cap+tier[place[v]]);
        auto& layer = frontier[order.size()];
        auto [it, inserted] = layer.try_emplace(std::move(key), score);
        if (!inserted) {
            if (it->second <= score) { ++merges; return; }
            it->second = score;
        }
        if (++states > limit) { truncated = true; return; }

        for (int k = 0; k < n; ++k) {
            Mask bit = Mask{1} << k;
            if ((done & bit) || (ops[k].deps & ~done)) continue;
            Mask after = done | bit;
            Mask used = occupied;
            for (int j = 0; j < ops[k].arity; ++j) {
                int s = ops[k].sources[j];
                if (!(users[s] & ~after) && !endAddress[s])
                    used &= ~(Mask{1} << place[s]);
            }
            int v = first+k;
            Mask candidates = ((Mask{1} << (cap+1))-2) & ~used;
            if (endAddress[v]) candidates &= Mask{1} << endAddress[v];
            unsigned seenTiers = 0;
            for (Mask avail = candidates; avail; avail &= avail-1) {
                int a = std::countr_zero(avail);
                unsigned t = 1u << tier[a];
                if (!special[a] && (seenTiers & t)) continue;
                if (!special[a]) seenTiers |= t;
                int extra = reads[v]*tier[a];
                if (score + extra + lower - minimum[v] > best) break;
                place[v] = a;
                order.push_back(k);
                destinations.push_back(a);
                search(after, used | (Mask{1} << a), score + extra, lower - minimum[v]);
                order.pop_back();
                destinations.pop_back();
            }
        }
    }

    bool run() {
        if (!(std::cin >> n >> first >> cap >> initialScore >> limit >> retain)) return false;
        values = n+first;
        ops.assign(n, {});
        reads.assign(values, 0); users.assign(values, 0);
        endAddress.resize(values); place.resize(values);
        tier.assign(cap+1, 0); special.assign(cap+1, false);
        frontier.clear(); frontier.resize(n);
        for (int a=1,t=1; a<=cap; ++a) { if(a>t*t) ++t; tier[a]=t; }
        Mask occupied=0, permanent=0;
        for (int v=0; v<values; ++v) {
            std::cin >> place[v] >> endAddress[v];
            if (v<first) occupied |= Mask{1} << place[v];
            if (endAddress[v]) special[endAddress[v]]=true;
            if (v<first && endAddress[v]) permanent |= Mask{1} << place[v];
        }
        for (int k=0; k<n; ++k) {
            auto& op=ops[k];
            std::cin >> op.arity;
            for (int j=0; j<op.arity; ++j) {
                int s;
                std::cin >> s; op.sources[j]=s;
                if(s>=first) op.deps |= Mask{1} << (s-first);
                users[s] |= Mask{1} << k; ++reads[s];
            }
        }
        int cheapest=1;
        while (permanent & (Mask{1} << cheapest)) ++cheapest;
        int score=0, lower=0;
        minimum.assign(values, 0);
        for(int v=0; v<values; ++v) {
            if(v<first) score += reads[v]*tier[place[v]];
            else {
                minimum[v] = reads[v]*(endAddress[v] ? tier[endAddress[v]] : tier[cheapest]);
                lower += minimum[v];
            }
        }
        best=initialScore; retained=states=merges=0; truncated=false;
        emittedOrders.clear();
        full=(Mask{1} << n)-1;
        search(0, occupied, score, lower);
        std::cout << "end " << best << ' ' << states << ' ' << merges << ' ' << truncated << '\n' << std::flush;
        return true;
    }
};

int main() {
    std::ios::sync_with_stdio(false);
    Window window;
    while (window.run()) {}
}
