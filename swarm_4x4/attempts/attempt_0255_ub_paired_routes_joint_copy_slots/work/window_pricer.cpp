// Exact shortest path restricted to the changed cuts, with fixed-side
// forward and backward distance vectors cached by semantic root.
#include <algorithm>
#include <array>
#include <cstdint>

namespace {
constexpr int tiers = 8;
constexpr int masks = 1 << tiers;
constexpr int cuts = 226;
constexpr int roots = 144;
constexpr int64_t infinity = int64_t{1} << 60;
using Layer = std::array<int64_t, masks>;

int cheapest(int mask) { return __builtin_ctz(unsigned(mask)) + 1; }

Layer occupancy(const int64_t* fees) {
    Layer area{};
    for (int mask = 1; mask < masks; ++mask) {
        area[mask] = area[mask & (mask-1)] + fees[cheapest(mask)-1];
    }
    return area;
}

void charge(Layer& dist, const Layer& area, int read_count, int64_t unit) {
    for (int mask = 1; mask < masks; ++mask) {
        dist[mask] += area[mask] + read_count * unit * cheapest(mask);
    }
}

void forward(Layer& dist, bool copy, int64_t unit) {
    if (copy) {
        for (int mask = 1; mask < masks; ++mask) {
            const auto moved = dist[mask] + unit * cheapest(mask);
            for (int missing = (masks-1)^mask; missing; missing &= missing-1) {
                const int target = mask | (missing & -missing);
                dist[target] = std::min(dist[target], moved);
            }
        }
    }
    for (int mask = masks-1; mask > 0; --mask) {
        for (int bits = mask; bits; bits &= bits-1) {
            const int target = mask ^ (bits & -bits);
            if (target) dist[target] = std::min(dist[target], dist[mask]);
        }
    }
}

void backward(Layer& dist, bool copy, int64_t unit) {
    for (int mask = 1; mask < masks; ++mask) {
        for (int bits = mask; bits; bits &= bits-1) {
            const int subset = mask ^ (bits & -bits);
            if (subset) dist[mask] = std::min(dist[mask], dist[subset]);
        }
    }
    if (copy) {
        for (int mask = masks-1; mask > 0; --mask) {
            const auto read = unit * cheapest(mask);
            for (int missing = (masks-1)^mask; missing; missing &= missing-1) {
                const int target = mask | (missing & -missing);
                dist[mask] = std::min(dist[mask], read + dist[target]);
            }
        }
    }
}

Layer born(const Layer& area) {
    Layer dist;
    dist.fill(infinity);
    for (int t = 0; t < tiers; ++t) dist[1<<t] = area[1<<t];
    return dist;
}

int64_t minimum(const Layer& dist) {
    return *std::min_element(dist.begin()+1, dist.end());
}

struct Context {
    std::array<Layer, roots> prefix{}, tail{};
    std::array<int64_t, roots> outside{};
};

}  // namespace

extern "C" void* window_create(const int64_t* fees, const int* birth, const int* last,
                               const int* reads, int left, int right, int64_t unit) {
    auto* cache = new Context;
    std::array<Layer, cuts> area;
    for (int k = 0; k < cuts; ++k) area[k] = occupancy(fees+k*tiers);
    for (int r = 0; r < roots; ++r) {
        const int* uses = reads+r*cuts;
        if (birth[r] <= left || birth[r] > right) {
            auto f = born(area[birth[r]]);
            for (int k = birth[r]+1; k <= last[r]; ++k) {
                if (k > left && birth[r] <= left && last[r] > left) break;
                forward(f, k % 2, unit);
                charge(f, area[k], uses[k], unit);
            }
            cache->prefix[r] = f;
            cache->outside[r] = minimum(f);
        }
        if (birth[r] <= right && last[r] > right) {
            Layer g{};
            for (int k = last[r]; k > right; --k) {
                charge(g, area[k], uses[k], unit);
                backward(g, k % 2, unit);
            }
            cache->tail[r] = g;
        }
    }
    return cache;
}

extern "C" void window_delete(void* context) {
    delete static_cast<Context*>(context);
}

extern "C" void window_price(void* context, const int64_t* fees, const int* birth,
                             const int* last, const int* reads, int left, int right,
                             int64_t unit, int64_t* minima) {
    const auto& cache = *static_cast<const Context*>(context);
    std::array<Layer, cuts> area;
    std::array<bool, cuts> priced{};
    for (int k = left+1; k <= right; ++k) {
        const int64_t* at = fees+k*tiers;
        priced[k] = std::any_of(at, at+tiers, [](int64_t fee) { return fee != 0; });
        if (priced[k]) area[k] = occupancy(at);
    }
    for (int r = 0; r < roots; ++r) {
        if (last[r] <= left || birth[r] > right) {
            minima[r] = cache.outside[r];
            continue;
        }
        const int* uses = reads+r*cuts;
        const int start = std::max(left, birth[r]);
        const int finish = std::min(right, last[r]);
        const Layer zero{};
        auto f = birth[r] <= left ? cache.prefix[r] : born(priced[start] ? area[start] : zero);
        int previous = start;
        for (int k = start+1; k <= finish; ++k) {
            if (k < finish && !priced[k] && !uses[k]) continue;
            // A stretch without reads or priced occupancy can use the copy
            // closure once if it contains any odd pre-read cut.
            forward(f, k-previous > 1 || k%2, unit);
            if (priced[k] || uses[k]) charge(f, priced[k] ? area[k] : zero, uses[k], unit);
            previous = k;
        }
        if (last[r] > right) {
            for (int mask = 1; mask < masks; ++mask) f[mask] += cache.tail[r][mask];
        }
        minima[r] = minimum(f);
    }
}
