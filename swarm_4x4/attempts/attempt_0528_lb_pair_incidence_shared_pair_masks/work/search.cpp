#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <random>
#include <string>
#include <vector>

using Word = std::uint32_t;
struct Edge { int left, right, tag; };

int rank(std::array<Word, 32> rows) {
    int count = 0;
    for (int bit = 0; bit < 32; ++bit) {
        int pivot = count;
        while (pivot < 32 && !(rows[pivot] >> bit & 1)) ++pivot;
        if (pivot == 32) continue;
        std::swap(rows[count], rows[pivot]);
        for (int row = count + 1; row < 32; ++row)
            if (rows[row] >> bit & 1) rows[row] ^= rows[count];
        ++count;
    }
    return count;
}

int main() {
    std::mt19937 random(528);
    int id, directions, products;
    while (std::cin >> id >> directions >> products) {
        std::array<std::vector<Edge>, 16> selected;
        for (int i = 0; i < products; ++i) {
            Edge edge;
            std::cin >> edge.left >> edge.right >> edge.tag;
            for (unsigned selector = 1; selector < 16; ++selector)
                if (std::popcount(selector & edge.tag) % 2)
                    selected[selector].push_back(edge);
        }

        std::vector<std::uint64_t> base(directions);
        for (auto edge : selected[1]) {
            base[edge.left] ^= std::uint64_t{1} << edge.right;
            base[edge.right] ^= std::uint64_t{1} << edge.left;
        }
        std::vector<int> principal;
        std::uint64_t pending = (std::uint64_t{1} << directions) - 1;
        while (pending) {
            int left = std::countr_zero(pending);
            pending ^= std::uint64_t{1} << left;
            auto neighbors = base[left] & pending;
            if (!neighbors) continue;
            int right = std::countr_zero(neighbors);
            pending ^= std::uint64_t{1} << right;
            principal.push_back(left);
            principal.push_back(right);
            for (auto rest = pending; rest; rest &= rest - 1) {
                int v = std::countr_zero(rest);
                if (base[v] >> left & 1) base[v] ^= base[right];
                if (base[v] >> right & 1) base[v] ^= base[left];
            }
            if (principal.size() == 32) break;
        }
        if (principal.size() != 32) return 2;

        std::vector<Word> columns(directions);
        for (int i = 0; i < 32; ++i) columns[principal[i]] = Word{1} << i;
        std::vector<int> free;
        for (int i = 0; i < directions; ++i)
            if (!columns[i]) free.push_back(i);

        constexpr int limit = 250000;
        int best = 0;
        for (int trial = 1; trial <= limit; ++trial) {
            for (int i : free) columns[i] = random();
            bool distinct = true;
            for (int i : free) {
                for (int j = 0; j < directions; ++j)
                    if (i != j && columns[i] == columns[j]) distinct = false;
                if (!columns[i]) distinct = false;
            }
            if (!distinct) continue;

            int successes = 0;
            for (int selector = 1; selector < 16; ++selector) {
                std::array<Word, 32> rows{};
                for (auto edge : selected[selector]) {
                    Word left = columns[edge.left], right = columns[edge.right];
                    for (Word bits = left; bits; bits &= bits - 1)
                        rows[std::countr_zero(bits)] ^= right;
                    for (Word bits = right; bits; bits &= bits - 1)
                        rows[std::countr_zero(bits)] ^= left;
                }
                successes += rank(rows) == 32;
            }
            best = std::max(best, successes);
            if (successes == 15) {
                std::cout << id << ' ' << trial << ' ' << best;
                for (auto column : columns) std::cout << ' ' << column;
                std::cout << std::endl;
                break;
            }
            if (trial == limit) std::cout << id << ' ' << trial << ' ' << best << std::endl;
        }
    }
}
