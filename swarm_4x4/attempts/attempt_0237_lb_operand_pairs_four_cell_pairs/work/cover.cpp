#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <unordered_set>

using VertexSet = std::uint32_t;
using Events = std::uint64_t;
using Side = std::array<int, 4>;
using Block = std::array<Side, 2>;

std::array<std::array<Events, 32>, 32> support;
std::array<VertexSet, 32> neighbors;
std::array<Block, 4> witness;
std::unordered_set<VertexSet> impossible;
std::uint64_t tests = 0;
std::chrono::steady_clock::time_point deadline;

VertexSet pop(VertexSet &set) {
    const auto bit = set & (0u - set);
    set ^= bit;
    return bit;
}

bool augment(Events edges, Events &seen, std::array<Events, 64> &owners) {
    while (auto available = edges & ~seen) {
        const auto bit = available & (0ull - available);
        seen |= bit;
        auto &owner = owners[std::countr_zero(bit)];
        if (owner == 0 || augment(owner, seen, owners)) {
            owner = edges;
            return true;
        }
    }
    return false;
}

bool perfect(const Side &a, const Side &b) {
    std::array<Events, 64> owners{};
    for (int x : a) {
        for (int y : b) {
            Events seen = 0;
            if (!augment(support[x][y], seen, owners)) {
                return false;
            }
        }
    }
    return true;
}

bool cover(VertexSet remaining, int depth) {
    if (!remaining) return true;
    if (impossible.contains(remaining)) return false;
    if (std::chrono::steady_clock::now() >= deadline) throw 't';

    int root = 0;
    int degree = 33;
    for (auto vs = remaining; vs;) {
        const int v = std::countr_zero(pop(vs));
        const int d = std::popcount(neighbors[v] & remaining);
        if (d < degree) {
            degree = d;
            root = v;
        }
    }
    if (degree < 4) {
        impossible.insert(remaining);
        return false;
    }
    const VertexSet root_bit = 1u << root;
    for (auto xs = remaining ^ root_bit; xs;) {
        const auto x = pop(xs);
        const int i = std::countr_zero(x);
        const auto n1 = neighbors[root] & neighbors[i] & remaining & ~root_bit & ~x;
        if (std::popcount(n1) < 4) continue;
        for (auto ys = xs; ys;) {
            const auto y = pop(ys);
            const int j = std::countr_zero(y);
            const auto n2 = n1 & neighbors[j] & ~y;
            if (std::popcount(n2) < 4) continue;
            for (auto zs = ys; zs;) {
                const auto z = pop(zs);
                const int k = std::countr_zero(z);
                const auto common = n2 & neighbors[k] & ~z;
                if (std::popcount(common) < 4) continue;
                const Side a{root, i, j, k};
                const auto rest = remaining ^ (root_bit | x | y | z);
                for (auto bs = common; bs;) {
                    const auto b = pop(bs);
                    for (auto cs = bs; cs;) {
                        const auto c = pop(cs);
                        for (auto ds = cs; ds;) {
                            const auto d = pop(ds);
                            for (auto es = ds; es;) {
                                const auto e = pop(es);
                                const auto next = rest ^ (b | c | d | e);
                                if (impossible.contains(next)) continue;
                                const Side other{std::countr_zero(b), std::countr_zero(c),
                                                 std::countr_zero(d), std::countr_zero(e)};
                                ++tests;
                                if (perfect(a, other) && cover(next, depth + 1)) {
                                    witness[depth] = {a, other};
                                    return true;
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    impossible.insert(remaining);
    return false;
}

int main() {
    for (int i = 0; i < 32; ++i) {
        for (int j = 0; j < 32; ++j) {
            if (!(std::cin >> support[i][j])) return 2;
            if (support[i][j]) neighbors[i] |= 1u << j;
        }
    }
    const auto start = std::chrono::steady_clock::now();
    deadline = start + std::chrono::seconds(15);
    try {
        const bool found = cover(~0u, 0);
        std::cout << (found ? "feasible" : "infeasible") << " " << tests << " "
                  << impossible.size() << '\n';
        if (found) {
            for (const auto &block : witness) {
                for (const auto &side : block) {
                    for (int v : side) std::cout << v << " ";
                }
                std::cout << '\n';
            }
        }
    } catch (char) {
        std::cout << "timeout " << tests << " " << impossible.size() << '\n';
    }
}
