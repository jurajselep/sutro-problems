#include <algorithm>
#include <array>
#include <bit>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <random>

struct Edge { int u, v, tag; };
using Graph = std::array<Edge, 40>;

int deficit(const Graph& graph) {
    int result = 0;
    for (int f = 1; f < 16; ++f) {
        std::array<uint64_t, 44> rows{}, pivots{};
        for (const auto& [u, v, tag] : graph) {
            if (std::popcount(unsigned(f & tag)) % 2) {
                rows[u] ^= uint64_t(1) << v;
                rows[v] ^= uint64_t(1) << u;
            }
        }
        int rank = 0;
        for (uint64_t row : rows) {
            while (row) {
                int pivot = std::bit_width(row) - 1;
                if (!pivots[pivot]) {
                    pivots[pivot] = row;
                    ++rank;
                    break;
                }
                row ^= pivots[pivot];
            }
        }
        int lost = std::max(32-rank,0);
        result += lost*lost;
    }
    return result;
}

int main() {
    int trials;
    Graph seed;
    if (!(std::cin >> trials)) return 2;
    for (auto& [u,v,t] : seed) std::cin >> u >> v >> t;
    std::mt19937 rng(449);
    Graph best = seed;
    int value = deficit(best);
    for (int trial = 0; trial < trials && value > 0; ++trial) {
        Graph graph = best;
        int current = value;
        for (int step = 0; step < 12000 && value > 0; ++step) {
            Graph next = graph;
            Edge& a = next[rng()%40];
            if (rng()%2) a.tag = 1+rng()%15;
            else {
                Edge& b = next[rng()%40];
                std::swap(a.u, (rng()%2 ? b.u : b.v));
                if (a.u == a.v || b.u == b.v) continue;
            }
            int score = deficit(next);
            double temperature = 0.35 + 4*(12000-step)/12000.0;
            if (score <= current ||
                std::generate_canonical<double, 53>(rng) < std::exp((current-score)/temperature)) {
                graph = next;
                current = score;
            }
            if (score < value) {
                best = next;
                value = score;
                std::cerr << trial << ' ' << step << ' ' << value << '\n';
            }
        }
    }
    std::cout << value << '\n';
    for (const auto& [u,v,t] : best) std::cout << u << ' ' << v << ' ' << t << '\n';
}
