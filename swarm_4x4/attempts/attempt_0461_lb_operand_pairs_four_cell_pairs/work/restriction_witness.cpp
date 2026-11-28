// Certify a rank ceiling for all common isotropic restrictions of a saved pair pool.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>

using Word = uint64_t;
using Plane = std::array<Word, 3>;

struct Basis {
    std::array<Word, 34> rows{};
    int rank = 0;
    bool add(Word value) {
        while (value != 0) {
            const auto pivot = std::bit_width(value) - 1;
            if (rows[pivot] == 0) {
                rows[pivot] = value;
                ++rank;
                return true;
            }
            value ^= rows[pivot];
        }
        return false;
    }
};

static void normalise(std::vector<Plane>& planes) {
    std::sort(planes.begin(), planes.end());
    planes.erase(std::unique(planes.begin(), planes.end()), planes.end());
}

// Any extension must kill a nonzero vector of each plane. For a direct sum of
// planes those required vectors are independent, regardless of which ones it kills.
static int packed_planes(const std::vector<Plane>& planes, int cutoff) {
    Basis used;
    int packed = 0;
    for (const auto& plane : planes) {
        Basis next = used;
        if (next.add(plane[0]) && next.add(plane[1])) {
            used = next;
            if (++packed >= cutoff) break;
        }
    }
    return packed;
}

// In a clique, all nonzero projected forms must agree. Independent cliques
// in direct sum therefore force the sum of their (clique size - 1) losses.
static int packed_cliques(const std::vector<Plane>& planes, int cutoff) {
    std::map<Word, std::set<Word>> adjacent;
    for (const auto& plane : planes) {
        for (Word a : plane) for (Word b : plane) if (a != b) adjacent[a].insert(b);
    }
    std::vector<Word> order;
    for (const auto& [vertex, _] : adjacent) order.push_back(vertex);
    std::stable_sort(order.begin(), order.end(), [&](Word a, Word b) {
        return adjacent.at(a).size() > adjacent.at(b).size();
    });
    Basis packed;
    int forced = 0;
    for (Word first : order) {
        Basis clique = packed;
        if (!clique.add(first)) continue;
        std::vector<Word> members{first};
        for (Word candidate : order) {
            if (std::all_of(members.begin(), members.end(), [&](Word member) {
                return adjacent.at(member).contains(candidate);
            }) && clique.add(candidate)) {
                members.push_back(candidate);
                if (forced + static_cast<int>(members.size()) - 1 >= cutoff) return cutoff;
            }
        }
        if (members.size() > 1) {
            packed = clique;
            forced += static_cast<int>(members.size()) - 1;
        }
    }
    return forced;
}

enum class Result { impossible, found, timeout };

static Result search(const std::vector<Plane>& planes, int remaining, uint64_t& nodes, std::vector<Word>& removed_vectors) {
    if (planes.empty()) return Result::found;
    if (remaining == 0) return Result::impossible;
    if (++nodes > 20000) return Result::timeout;
    if (packed_planes(planes, remaining + 1) > remaining) return Result::impossible;

    if (packed_cliques(planes, remaining + 1) > remaining) return Result::impossible;

    std::map<Word, int> frequencies;
    for (const auto& plane : planes) {
        for (Word value : plane) ++frequencies[value];
    }
    const auto weight = [&](const Plane& plane) {
        int weight = 0;
        for (Word value : plane) weight += frequencies.at(value);
        return weight;
    };
    auto choice = *std::max_element(planes.begin(), planes.end(), [&](const Plane& a, const Plane& b) {
        return weight(a) < weight(b);
    });
    std::sort(choice.begin(), choice.end(), [&](Word a, Word b) {
        return frequencies.at(a) > frequencies.at(b);
    });
    for (Word removed : choice) {
        const Word pivot = std::bit_floor(removed);
        const auto project = [&](Word value) {
            return value ^ ((value & pivot) ? removed : 0);
        };
        std::vector<Plane> reduced;
        reduced.reserve(planes.size());
        for (const auto& plane : planes) {
            const Word a = project(plane[0]);
            const Word b = project(plane[1]);
            if (a && b && a != b) {
                Plane next{a, b, a ^ b};
                std::sort(next.begin(), next.end());
                reduced.push_back(next);
            }
        }
        normalise(reduced);
        const auto result = search(reduced, remaining - 1, nodes, removed_vectors);
        if (result == Result::found) removed_vectors.push_back(removed);
        if (result != Result::impossible) return result;
    }
    return Result::impossible;
}

int main() {
    int id, dimension, ceiling, count;
    while (std::cin >> id >> dimension >> ceiling >> count) {
        std::vector<Plane> planes(count);
        for (auto& plane : planes) std::cin >> plane[0] >> plane[1] >> plane[2];
        uint64_t nodes = 0;
        std::vector<Word> removed_vectors;
        const int remaining = dimension - 2 * (ceiling + 1);
        const auto result = remaining < 0 ? Result::impossible : search(planes, remaining, nodes, removed_vectors);
        const char* status = result == Result::impossible ? "proved" :
                             result == Result::found ? "feasible-dimension" : "node-limit";
        std::cout << id << ' ' << status << ' ' << nodes;
        for (Word removed : removed_vectors) std::cout << ' ' << removed;
        std::cout << std::endl;
    }
}
