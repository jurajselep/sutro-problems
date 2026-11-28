#include <algorithm>
#include <array>
#include <bit>
#include <iostream>
#include <map>
#include <tuple>
#include <vector>

int multiply(int a, int b) {
    int z = 0;
    for (; b; b >>= 1) {
        if (b & 1) z ^= a;
        a <<= 1;
        if (a & 16) a ^= 19;
    }
    return z;
}

int binary_rank(int vertex_count, int edge_bits, bool cycle) {
    std::array<unsigned, 6> rows{};
    for (int i = 0; i < vertex_count - 1 + cycle; ++i) {
        if (!(edge_bits >> i & 1)) continue;
        int j = (i + 1) % vertex_count;
        rows[i] ^= 1u << j;
        rows[j] ^= 1u << i;
    }
    int rank = 0;
    for (int i = 0; i < vertex_count; ++i) {
        auto pivot = std::find_if(rows.begin() + rank, rows.begin() + vertex_count,
                                  [i](unsigned r) { return r >> i & 1; });
        if (pivot == rows.begin() + vertex_count) continue;
        std::swap(*pivot, rows[rank]);
        for (int j = rank + 1; j < vertex_count; ++j)
            if (rows[j] >> i & 1) rows[j] ^= rows[rank];
        ++rank;
    }
    return rank;
}

int main() {
    for (bool cycle : {false, true}) {
        for (int n = cycle ? 3 : 2; n <= 6; ++n) {
            int e = n - 1 + cycle;
            std::vector<int> rank(1 << e);
            for (int b = 0; b < 1 << e; ++b) rank[b] = binary_rank(n, b, cycle);
            std::array<int, 6> tag{};
            std::map<std::pair<int, int>, std::vector<int>> largest;
            auto visit = [&](auto &&self, int depth) -> void {
                if (depth < e) {
                    // Scaling all weights preserves rank. As a binary linear map
                    // it permutes the fifteen dot-product characters.
                    for (int x = 1; x <= (depth == 0 ? 1 : 15); ++x) {
                        tag[depth] = x;
                        self(self, depth + 1);
                    }
                    return;
                }
                int defect = n % 2;
                if (cycle && n % 2 == 0) {
                    int even = 1, odd = 1;
                    for (int i = 0; i < e; i += 2) {
                        even = multiply(even, tag[i]);
                        odd = multiply(odd, tag[i+1]);
                    }
                    defect = 2 * (even == odd);
                }
                int q = 4*n + 8*e, loss = 0;
                for (unsigned f = 1; f < 16; ++f) {
                    int bits = 0;
                    for (int i = 0; i < e; ++i)
                        bits |= (std::popcount(f & tag[i]) % 2) << i;
                    q -= rank[bits];
                    if (!bits) loss += defect;
                }
                if (q > 8) return;
                int score = 30*defect - 4*loss;
                largest.try_emplace({q, score}, tag.begin(), tag.begin() + e);
            };
            visit(visit, 0);
            for (const auto &[key, witness] : largest) {
                std::cout << (cycle ? 'C' : 'P') << ' ' << n << ' '
                          << key.first << ' ' << key.second;
                for (int t : witness) std::cout << ' ' << t;
                std::cout << '\n';
            }
        }
    }
}
