#include <algorithm>
#include <array>
#include <bit>
#include <cmath>
#include <cstdint>

namespace {
#ifndef ROUTE_TIERS
#define ROUTE_TIERS 7
#endif
constexpr int tiers = ROUTE_TIERS;
constexpr int masks = 1 << tiers;
int tier(int m) { return 1 + std::countr_zero(unsigned(m)); }
}

// A layer is the state immediately before an event. The slot event at cut k
// may add one tier. It charges both the source read and the global slot price.
extern "C" void price(int n, int cuts, int width, const int* birth,
                      const int* last, const int* reads, const int* slots,
                      const double* occupancy, const double* slot_price,
                      double* minima, uint8_t* paths, const uint8_t* need, const uint8_t* ban) {
    std::array<int, masks> states{};
    int count = 0;
    for (int m = 1; m < masks; ++m)
        if (std::popcount(unsigned(m)) <= width) states[count++] = m;
    std::array<std::array<double,masks>,512> area;
    for (int k = 0; k < cuts; ++k) {
        area[k][0] = 0.;
        for (int m = 1; m < masks; ++m)
            area[k][m] = area[k][m & (m-1)] + occupancy[k*tiers+tier(m)-1];
    }
    std::array<int, masks> unions{};
    int branches = 0;
    for (int m = 1; m < masks; ++m)
        if (std::popcount(unsigned(m)) <= width+1) unions[branches++] = m;
    for (int r = 0; r < n; ++r) {
        std::array<double,masks> cost, next, arc;
        std::array<int,masks> source;
        uint8_t* path = paths + r * cuts;
        auto allowed = [&](int k, int m) {
            return (m & need[r*cuts+k]) == need[r*cuts+k] && !(m & ban[r*cuts+k]);
        };
        std::array<std::array<uint8_t,masks>,512> parent;
        cost.fill(INFINITY);
        int start = birth[r], end = last[r];
        for (int t = 0; t < tiers; ++t) if (allowed(start,1<<t)) cost[1<<t] = occupancy[start*tiers+t];
        for (int k = start; k < end; ++k) {
            arc.fill(INFINITY);
            int use = reads[r*cuts+k];
            for (int i = 0; i < count; ++i) {
                int m = states[i];
                double prefix = cost[m] + use * tier(m);
                if (prefix < arc[m]) {
                    arc[m] = prefix;
                    source[m] = m;
                }
                if (!slots[k] || !std::isfinite(prefix)) continue;
                double copied = prefix + tier(m) + slot_price[k];
                for (int bits = (masks-1)^m; bits; bits &= bits-1) {
                    int union_mask = m | (bits & -bits);
                    if (copied < arc[union_mask]) {
                        arc[union_mask] = copied;
                        source[union_mask] = m;
                    }
                }
            }
            // The stored union exists transiently. Only the chosen subset
            // occupies the next cut, so a dying source may be overwritten.
            const int* candidates = slots[k] ? unions.data() : states.data();
            for (int i = (slots[k] ? branches : count)-1; i >= 0; --i) {
                int m = candidates[i];
                if (!std::isfinite(arc[m])) continue;
                for (int bits = m; bits; bits &= bits-1) {
                    int sub = m ^ (bits & -bits);
                    if (sub && arc[m] < arc[sub]) {
                        arc[sub] = arc[m];
                        source[sub] = source[m];
                    }
                }
            }
            for (int i = 0; i < count; ++i) {
                int m = states[i];
                next[m] = allowed(k+1,m) ? arc[m] + area[k+1][m] : INFINITY;
                if (std::isfinite(arc[m])) parent[k][m] = source[m];
            }
            for (int i = 0; i < count; ++i) cost[states[i]] = next[states[i]];
        }
        int use = reads[r*cuts+end], best = 1;
        for (int i = 0; i < count; ++i) {
            int m = states[i];
            if (cost[m] + use*tier(m) < cost[best] + use*tier(best)) best = m;
        }
        minima[r] = cost[best] + use*tier(best);
        if (!std::isfinite(minima[r])) continue;
        path[end] = best;
        for (int k = end-1; k >= start; --k) path[k] = parent[k][path[k+1]];
    }
}
