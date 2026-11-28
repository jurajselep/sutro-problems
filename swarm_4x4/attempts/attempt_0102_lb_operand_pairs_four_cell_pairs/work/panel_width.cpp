// Classify residual cheap-cheap graphs of a four-by-four classical panel.
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>

constexpr unsigned vertices = 8;
constexpr unsigned all = (1u << vertices) - 1;

bool fits(unsigned edges) {
    std::array<unsigned, vertices> neighbors{};
    for (unsigned a = 0; a < 4; ++a) {
        for (unsigned b = 0; b < 4; ++b) {
            if (edges & (1u << (4 * a + b))) {
                neighbors[a] |= 1u << (4 + b);
                neighbors[4 + b] |= 1u << a;
            }
        }
    }
    std::array<bool, all + 1> reachable{};
    reachable[0] = true;
    for (unsigned prefix = 0; prefix < all; ++prefix) {
        if (!reachable[prefix]) continue;
        unsigned outside = all ^ prefix;
        unsigned boundary = 0;
        for (unsigned v = 0; v < vertices; ++v) {
            if ((prefix & (1u << v)) && (neighbors[v] & outside)) ++boundary;
        }
        if (boundary >= 4) continue;
        for (unsigned left = outside; left; left &= left - 1) {
            reachable[prefix | (left & -left)] = true;
        }
    }
    return reachable[all];
}

int main() {
    std::array<unsigned, 17> fitting{};
    unsigned largest = 0;
    unsigned witness = 0;
    for (unsigned edges = 0; edges < (1u << 16); ++edges) {
        if (!fits(edges)) continue;
        unsigned n = std::popcount(edges);
        ++fitting[n];
        if (n > largest) {
            largest = n;
            witness = edges;
        }
    }
    for (unsigned n = 0; n <= 16; ++n) std::cout << n << ' ' << fitting[n] << '\n';
    std::cout << "largest " << largest << " witness " << std::hex << witness << '\n';
}
