// Enumerate price-feasible paths using exact integer suffix distances.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <limits>
#include <vector>

namespace {
#ifndef ROUTE_TIERS
#define ROUTE_TIERS 7
#endif
constexpr int tiers = ROUTE_TIERS;
constexpr int masks = 1 << tiers;
constexpr int64_t inf = std::numeric_limits<int64_t>::max()/4;

int tier(int mask) { return 1 + std::countr_zero(unsigned(mask)); }

using Row = std::array<int64_t, masks>;

struct SuffixGraph {
    std::array<std::vector<int>, masks> retain, copy;
    std::vector<Row> suffix, holding;
    const int* slots;
    const int64_t* slot_price;
    int width;
    int64_t scale;

    SuffixGraph(int cuts, int width, const int* slots, const int64_t* occupancy,
                const int64_t* slot_price, int64_t scale)
        : suffix(cuts), holding(cuts), slots(slots), slot_price(slot_price),
          width(width), scale(scale) {
        for (int before = 1; before < masks; ++before) {
            if (std::popcount(unsigned(before)) > width) continue;
            for (int after = 1; after < masks; ++after) {
                if (std::popcount(unsigned(after)) > width) continue;
                int added = std::popcount(unsigned(after & ~before));
                if (added == 0) retain[before].push_back(after);
                if (added == 1) copy[before].push_back(after);
            }
        }
        for (int k = 0; k < cuts; ++k)
            for (int m = 1; m < masks; ++m)
                holding[k][m] = holding[k][m & (m-1)] + occupancy[k*tiers+tier(m)-1];
    }

    int64_t compute(int first, int last, const int* uses, const uint8_t* need, const uint8_t* ban) {
        for (int k = last; k >= first; --k) {
            for (int m = 1; m < masks; ++m) {
                if (std::popcount(unsigned(m)) > width) continue;
                if ((m & need[k]) != need[k] || (m & ban[k])) {
                    suffix[k][m] = inf;
                    continue;
                }
                int64_t tail = 0;
                if (k != last) {
                    tail = inf;
                    for (int next : retain[m])
                        tail = std::min(tail, suffix[k+1][next]);
                    if (slots[k]) {
                        int64_t price = scale*tier(m) + slot_price[k];
                        for (int next : copy[m])
                            tail = std::min(tail, price + suffix[k+1][next]);
                    }
                }
                suffix[k][m] = holding[k][m] + scale*uses[k]*tier(m) + tail;
            }
        }
        int64_t min_cost = inf;
        for (int t = 0; t < tiers; ++t)
            min_cost = std::min(min_cost, suffix[first][1<<t]);
        return min_cost;
    }
};

struct Enumeration {
    const SuffixGraph& graph;
    const int* reads;
    uint8_t* out;
    int length, first, limit;
    bool trim;
    std::vector<uint8_t> path;
    int count = 0;

    void visit(int k, int mask, int64_t remaining) {
        if (count > limit || graph.suffix[k][mask] > remaining) return;
        path[k-first] = mask;
        if (k-first+1 == length) {
            if (trim && std::popcount(unsigned(mask)) != 1) return;
            if (count < limit)
                std::copy(path.begin(), path.end(), out + count*length);
            ++count;
            return;
        }
        remaining -= graph.holding[k][mask] + graph.scale*reads[k]*tier(mask);
        const int source_bit = mask & -mask;
        const int read = reads[k] ? source_bit : 0;
        for (int next : graph.retain[mask]) {
            if (trim && (mask & ~next & ~read)) continue;
            visit(k+1, next, remaining);
            if (count > limit) return;
        }
        if (graph.slots[k]) {
            remaining -= graph.scale*tier(mask) + graph.slot_price[k];
            for (int next : graph.copy[mask]) {
                if (trim && (mask & ~next & ~source_bit)) continue;
                visit(k+1, next, remaining);
                if (count > limit) return;
            }
        }
    }
};
}

extern "C" int enumerate_budget(int cuts, int width, int first, int last,
                                const int* reads, const int* slots,
                                const int64_t* occupancy, const int64_t* slot_price,
                                int64_t scale, int64_t minimum, int64_t slack,
                                int limit, int trim, uint8_t* out, const uint8_t* need, const uint8_t* ban) {
    SuffixGraph graph(cuts, width, slots, occupancy, slot_price, scale);
    if (graph.compute(first, last, reads, need, ban) != minimum) return -1;
    Enumeration enumeration{graph, reads, out, last-first+1, first, limit, trim != 0,
                            std::vector<uint8_t>(last-first+1)};
    for (int t = 0; t < tiers; ++t)
        enumeration.visit(first, 1<<t, minimum+slack);
    return enumeration.count;
}
