#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>

int main() {
    std::array<uint32_t, 4> masks{};
    for (int i = 0; i < 4; ++i) {
        for (int k = 0; k < 4; ++k) {
            masks[k] |= (1u << (4 * i + k)) | (1u << (16 + 4 * k + i));
        }
    }

    std::array<int, 8> histogram{};
    std::array<int, 8> flag3_histogram{};
    std::array<int, 8> flag4_histogram{};
    int blind = 0;
    // Iterate exactly the seven-subsets of a 32-element universe.
    for (uint64_t set = 127; set < (1ull << 32);) {
        int best = 0;
        for (unsigned shift = 0; shift < 4; ++shift) {
            int internal = 0;
            for (unsigned i = 0; i < 4; ++i) {
                for (unsigned k = 0; k < 4; ++k) {
                    unsigned j = (i + shift) % 4;
                    uint64_t edge = (1ull << (4 * i + k)) |
                                    (1ull << (16 + 4 * k + j));
                    internal += (set & edge) == edge;
                }
            }
            if (7 - internal > best) best = 7 - internal;
        }
        ++histogram[best];

        // Recompute the one-sided pure-read flag capacities from #113.
        unsigned occupied_a = 0, occupied_b = 0;
        std::array<unsigned, 4> rows_a{}, columns_b{};
        for (unsigned i = 0; i < 4; ++i) {
            rows_a[i] = (set >> (4*i)) & 15;
            occupied_a |= rows_a[i];
            for (unsigned k = 0; k < 4; ++k)
                columns_b[i] |= ((set >> (16 + 4*k + i)) & 1) << k;
            occupied_b |= columns_b[i];
        }
        int capacity = 0;
        for (unsigned i = 0; i < 4; ++i) {
            int a = std::popcount(15u & ~(rows_a[i] | occupied_b));
            int b = std::popcount(15u & ~(columns_b[i] | occupied_a));
            if (a > capacity) capacity = a;
            if (b > capacity) capacity = b;
        }
        if (capacity >= 3) ++flag3_histogram[best];
        if (capacity >= 4) ++flag4_histogram[best];
        bool one_panel = false;
        for (auto mask : masks) one_panel |= (set & mask) == set;
        assert((best == 4) == one_panel);
        blind += one_panel;
        uint64_t low = set & -set;
        uint64_t next = set + low;
        set = next | (((next ^ set) >> 2) / low);
    }
    std::cout << "quota total flag3 flag4\n";
    for (int quota = 4; quota <= 7; ++quota)
        std::cout << quota << ' ' << histogram[quota] << ' '
                  << flag3_histogram[quota] << ' ' << flag4_histogram[quota] << '\n';
    assert(blind == 32);
}
