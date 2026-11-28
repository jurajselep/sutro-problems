// Exhaustively scan the 16-dimensional target pencil for selected restrictions.
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>

using Word = uint64_t;
using Matrix = std::array<Word, 34>;

static int rank(const Matrix& matrix) {
    Matrix pivots{};
    int n = 0;
    for (Word row : matrix) {
        while (row) {
            const auto pivot = std::bit_width(row) - 1;
            if (!pivots[pivot]) {
                pivots[pivot] = row;
                ++n;
                break;
            }
            row ^= pivots[pivot];
        }
    }
    return n;
}

int main() {
    unsigned test;
    while (std::cin >> test) {
        std::array<Matrix, 16> targets;
        for (auto& matrix : targets) for (Word& row : matrix) std::cin >> row;
        Matrix current{};
        int max_rank = 0;
        unsigned best_character = 0;
        for (unsigned step = 1; step < (1u << 16); ++step) {
            const auto& added = targets[std::countr_zero(step)];
            for (std::size_t i = 0; i < current.size(); ++i) current[i] ^= added[i];
            if (const int r = rank(current); r > max_rank) {
                max_rank = r;
                best_character = step ^ (step >> 1);
            }
        }
        std::cout << test << ' ' << max_rank << ' ' << best_character << '\n';
    }
}
