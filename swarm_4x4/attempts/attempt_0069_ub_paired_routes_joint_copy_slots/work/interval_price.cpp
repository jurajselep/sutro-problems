#include <algorithm>
#include <cstdint>
#include <limits>

extern "C" int64_t bound_intervals(const int* spans, int count, const int64_t* prefix) {
    int64_t result = 0;
    for (int i = 0; i < count; ++i) {
        const int* interval = spans + 3*i;
        const int64_t* before = prefix + 7*interval[0];
        const int64_t* after = prefix + 7*interval[1];
        int64_t minimum = std::numeric_limits<int64_t>::max();
        for (int t = 0; t < 7; ++t)
            minimum = std::min<int64_t>(minimum, 1000000LL * (t+1) * interval[2] + after[t] - before[t]);
        result += minimum;
    }
    return result;
}
