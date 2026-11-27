#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>

// A half-mask represents A(i,k) at bit 4*i+k. Treat the B half as
// transposed: B(k,j) is at bit 4*j+k. The exchange is an exact bijection.
struct Half {
    unsigned occupied;
    // A four-bit mask of forbidden inner panels on the opposite side leaves
    // this many clean positions in the best row of our side.
    std::array<unsigned, 16> max_clean{};
};

int main() {
    std::array<std::vector<Half>, 17> levels;
    for (unsigned mask = 0; mask < (1U << 16); ++mask) {
        Half half{};
        for (unsigned row = 0; row < 4; ++row) {
            unsigned used = (mask >> (4*row)) & 15;
            half.occupied |= used;
            for (unsigned opposite = 0; opposite < 16; ++opposite) {
                unsigned clean = std::popcount(15U & ~(used | opposite));
                half.max_clean[opposite] = std::max(half.max_clean[opposite], clean);
            }
        }
        levels[std::popcount(mask)].push_back(half);
    }
    for (int high = 7; high <= 10; ++high) {
        std::uint64_t total = 0;
        std::array<std::uint64_t, 5> weak{}, strong{};
        for (int left = 0; left <= high; ++left) {
            for (const auto& a : levels[left]) {
                for (const auto& b : levels[high-left]) {
                    ++total;
                    unsigned weak_dim = 4 - std::min(std::popcount(a.occupied), std::popcount(b.occupied));
                    unsigned strong_dim = std::max(a.max_clean[b.occupied], b.max_clean[a.occupied]);
                    ++weak[weak_dim]; ++strong[strong_dim];
                }
            }
        }
        std::cout << "H=" << high << " total=" << total;
        for (int d = 1; d <= 4; ++d) {
            std::uint64_t w = 0, s = 0;
            for (int i = d; i <= 4; ++i) { w += weak[i]; s += strong[i]; }
            std::cout << " d" << d << "_weak=" << w << " d" << d << "_strong=" << s;
        }
        std::cout << '\n';
    }
}
