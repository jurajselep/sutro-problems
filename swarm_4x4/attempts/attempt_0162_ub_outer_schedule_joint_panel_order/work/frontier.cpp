#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <limits>
#include <unordered_map>
#include <vector>

using Word = uint64_t;
using Packed = __uint128_t;

struct Value {
    int tier, reads, slot, latest, marked;
    unsigned domain;
    Word users;
};

struct Op {
    Word needs;
    int earliest, latest;
    std::vector<int> sources;
};

struct Key {
    Word done;
    Packed liveTiers;
    bool operator==(const Key&) const = default;
};

struct Hash {
    size_t operator()(const Key& key) const {
        return key.done * 0x9e3779b97f4a7c15ULL +
               std::rotl(Word(key.liveTiers) * 0xd6e8feb86659fd93ULL, 19) +
               std::rotl(Word(key.liveTiers >> 64) * 0xa0761d6478bd642fULL, 43);
    }
};

struct Label {
    int cost, regret, residency, displacement;
    int parent;
    int op, tier;
};

struct Node {
    Key key;
    Label label;
};

void solve(int width, int incoming, int cutoff, int limit, int retain) {
    const Word all = (Word{1} << width) - 1;
    const int n = incoming + width;
    std::vector<Value> values(n);
    for (auto& v : values)
        std::cin >> v.tier >> v.reads >> v.slot >> v.latest >> v.domain >> v.users >> v.marked;
    std::vector<Op> ops(width);
    for (auto& op : ops) {
        int count;
        std::cin >> op.needs >> op.earliest >> op.latest >> count;
        op.sources.resize(count);
        for (int& src : op.sources) std::cin >> src;
    }
    int suffixSize;
    std::cin >> suffixSize;
    std::vector<std::array<int, 8>> suffix(suffixSize);
    for (auto& cap : suffix)
        for (int tier = 1; tier <= 7; ++tier) std::cin >> cap[tier];

    int initialSize;
    std::cin >> initialSize;
    std::vector<Node> nodes;
    for (int i = 0; i < initialSize; ++i) {
        int cost, regret;
        Word lo, hi;
        std::cin >> cost >> regret >> lo >> hi;
        nodes.push_back({{0, (Packed(hi) << 64) | lo}, {cost, regret, 0, 0, -1, -1, 0}});
    }
    // Charge all future reads once, when choosing the value's tier.
    // The label stores the excess over the sum of minimum allowed charges.
    int start = 0;
    int stop = int(nodes.size());
    int trimmed = 0;
    long long merges = 0;
    auto tierOf = [&](const Key& key, int id) {
        const auto& v = values[id];
        return v.slot < 0 ? v.tier : int((key.liveTiers >> (3 * v.slot)) & 7);
    };
    auto live = [&](const Key& key, int id) {
        const auto& v = values[id];
        bool born = id < incoming || ((key.done >> (id - incoming)) & 1);
        return born && (v.latest > 0 || (v.users & ~key.done));
    };
    for (int depth = 0; depth < width && start < stop; ++depth) {
        std::unordered_map<Key, Label, Hash> next;
        for (int index = start; index < stop; ++index) {
            const auto& [key, label] = nodes[index];
            std::array<int, 8> used{};
            int markedLive = 0;
            for (int id = 0; id < n; ++id) {
                if (!live(key, id)) continue;
                ++used[tierOf(key, id)];
                markedLive += values[id].marked;
            }
            Word remaining = all ^ key.done;
            bool missed = false;
            for (Word bits = remaining; bits; bits &= bits - 1)
                if (ops[std::countr_zero(bits)].latest < depth) missed = true;
            if (missed) continue;
            for (Word bits = remaining; bits; bits &= bits - 1) {
                const int step = std::countr_zero(bits);
                const auto& op = ops[step];
                if (op.earliest > depth || (op.needs & remaining)) continue;
                const int id = incoming + step;
                const auto& v = values[id];
                Key child{key.done | (Word{1} << step), key.liveTiers};
                auto after = used;
                int residency = label.residency + markedLive;
                for (size_t j = 0; j < op.sources.size(); ++j) {
                    const int src = op.sources[j];
                    if (j && src == op.sources[0]) continue;
                    if (live(child, src)) continue;
                    --after[tierOf(key, src)];
                    residency -= values[src].marked;
                    if (values[src].slot >= 0)
                        child.liveTiers &= ~(Packed{7} << (3 * values[src].slot));
                }
                const bool survives = live(child, id);
                if (survives) residency += v.marked;
                const int minTier = std::countr_zero(v.domain);
                for (unsigned choices = v.domain; choices; choices &= choices - 1) {
                    const int tier = std::countr_zero(choices);
                    int cost = label.cost + (tier - minTier) * v.reads;
                    if (cost > cutoff || (survives && after[tier] >= 2 * tier - 1)) continue;
                    Key placed = child;
                    if (survives && v.slot >= 0) placed.liveTiers |= Packed(tier) << (3 * v.slot);
                    int regret = label.regret + (tier - v.tier) * v.reads;
                    int displacement = label.displacement + std::abs(depth - step);
                    auto [it, inserted] = next.try_emplace(placed, Label{cost, regret, residency, displacement, index, step, tier});
                    if (!inserted) {
                        ++merges;
                        auto& old = it->second;
                        if (cost < old.cost || (cost == old.cost &&
                            (residency < old.residency ||
                             (residency == old.residency && displacement > old.displacement))))
                            old = {cost, regret, residency, displacement, index, step, tier};
                    }
                }
            }
        }
        std::vector<Node> layer;
        layer.reserve(next.size());
        for (const auto& [key, label] : next) layer.push_back({key, label});
        auto better = [](const Node& a, const Node& b) {
            if (a.label.regret != b.label.regret) return a.label.regret < b.label.regret;
            if (a.label.residency != b.label.residency) return a.label.residency < b.label.residency;
            if (a.label.displacement != b.label.displacement)
                return a.label.displacement > b.label.displacement;
            if (a.key.done != b.key.done) return a.key.done < b.key.done;
            return a.key.liveTiers < b.key.liveTiers;
        };
        if (int(layer.size()) > limit && depth + 1 < width) {
            ++trimmed;
            std::nth_element(layer.begin(), layer.begin() + limit, layer.end(), better);
            layer.resize(limit);
        }
        start = stop;
        nodes.insert(nodes.end(), layer.begin(), layer.end());
        stop = int(nodes.size());
    }
    std::vector<int> winners;
    for (int i = start; i < stop; ++i) {
        const auto& node = nodes[i];
        if (node.key.done != all) continue;
        auto residual = suffix;
        bool feasible = true;
        for (int id = 0; id < n; ++id) {
            if (values[id].latest <= 0 || values[id].slot < 0) continue;
            int tier = tierOf(node.key, id);
            for (int gap = 0; gap < values[id].latest; ++gap)
                if (--residual[gap][tier] < 0) feasible = false;
        }
        if (feasible) winners.push_back(i);
    }
    std::sort(winners.begin(), winners.end(), [&](int a, int b) {
        const auto& x = nodes[a].label;
        const auto& y = nodes[b].label;
        if (x.cost != y.cost) return x.cost < y.cost;
        if (x.residency != y.residency) return x.residency < y.residency;
        if (x.displacement != y.displacement) return x.displacement > y.displacement;
        return nodes[a].key.liveTiers < nodes[b].key.liveTiers;
    });
    for (int i = 0; i < std::min(retain, int(winners.size())); ++i) {
        int index = winners[i];
        std::vector<Label> path;
        while (nodes[index].label.parent >= 0) {
            path.push_back(nodes[index].label);
            index = nodes[index].label.parent;
        }
        std::reverse(path.begin(), path.end());
        const auto packed = nodes[index].key.liveTiers;
        std::cout << "path " << path.back().cost << ' ' << Word(packed)
                  << ' ' << Word(packed >> 64);
        for (auto label : path) std::cout << ' ' << label.op << ' ' << label.tier;
        std::cout << '\n';
    }
    std::cout << "end " << nodes.size() << ' ' << merges << ' ' << trimmed << ' ' << winners.size() << std::endl;
}

int main() {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    int w, i, c, l, r;
    while (std::cin >> w >> i >> c >> l >> r) solve(w, i, c, l, r);
}
