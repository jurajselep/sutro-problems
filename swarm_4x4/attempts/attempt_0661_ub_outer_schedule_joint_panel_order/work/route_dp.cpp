#include <algorithm>
#include <array>
#include <cstdint>
#include <vector>

namespace {
constexpr int tiers = 8;
constexpr int infinity = 1'000'000'000;
}

// A state describes one replica at gap t responsible for a subset of later reads.
// Copying partitions its responsibilities and may retire the source immediately.
extern "C" int price_route(
    int horizon, int birth, int reads, int scale, const int* demand,
    const int* allowed, const int* price, int* output, int* length
) {
    const int masks = 1 << reads;
    const int stride = masks * tiers;
    std::vector<int> value(horizon * stride, infinity);
    std::vector<int> choice(horizon * stride);
    for (int tier = 0; tier < tiers; ++tier)
        value[(horizon - 1) * stride + tier] = 0;
    int future = 0;
    for (int gap = horizon - 2; gap >= birth; --gap) {
        const int event = gap + 1;
        const int bit = demand[event];
        future |= bit;
        const int* next = value.data() + event * stride;
        int* now = value.data() + gap * stride;
        int* decision = choice.data() + gap * stride;
        std::fill_n(now, tiers, 0);
        for (int mask = future; mask; mask = (mask - 1) & future) {
            const int remaining = mask & ~bit;
            std::array<int, tiers> best;
            for (int tier = 0; tier < tiers; ++tier)
                best[tier] = next[remaining * tiers + tier] +
                    ((mask & bit) ? (tier + 1) * scale : 0);
            if (allowed[event] && !bit) {
                for (int child = mask; child; child = (child - 1) & mask) {
                    const int parent = mask ^ child;
                    for (int child_tier = 0; child_tier < tiers; ++child_tier) {
                        const int child_cost = next[child * tiers + child_tier];
                        for (int tier = 0; tier < tiers; ++tier) {
                            if (tier == child_tier) continue;
                            int cost = child_cost + next[parent * tiers + tier] +
                                (tier + 1) * scale;
                            if (cost < best[tier]) {
                                best[tier] = cost;
                                decision[mask * tiers + tier] = child * tiers + child_tier;
                            }
                        }
                    }
                }
            }
            for (int tier = 0; tier < tiers; ++tier)
                now[mask * tiers + tier] = best[tier] + price[gap * tiers + tier];
        }
    }
    const int mask = masks - 1;
    const int* initial = value.data() + birth * stride + mask * tiers;
    const int root_tier = std::min_element(initial, initial + tiers) - initial;
    int nodes = 0;
    auto walk = [&](auto&& self, int start, int tier, int remaining, int parent) -> void {
        int id = nodes++;
        int* record = output + 6 * id;
        record[0] = start;
        record[1] = start;
        record[2] = tier + 1;
        record[3] = parent;
        record[4] = 0;
        record[5] = 0;
        for (int gap = start; remaining; ++gap) {
            const int event = gap + 1;
            const int bit = remaining & demand[event];
            if (bit) {
                record[1] = event;
                record[4]++;
                record[5] |= bit;
                remaining ^= bit;
                continue;
            }
            const int action = choice[gap * stride + remaining * tiers + tier];
            if (action) {
                record[1] = event;
                record[4]++;
                const int child = action / tiers;
                self(self, event, action % tiers, child, id);
                remaining ^= child;
            }
        }
    };
    walk(walk, birth, root_tier, mask, -1);
    *length = nodes;
    return initial[root_tier];
}
