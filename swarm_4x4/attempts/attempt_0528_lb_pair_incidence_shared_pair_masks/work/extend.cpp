#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <random>
#include <string_view>
#include <vector>

using Word = std::uint64_t;
using Pencil = std::array<std::vector<Word>, 16>;
using Partial = std::array<Word, 31>;

Word multiply(const std::vector<Word>& form, Word vector) {
    Word result = 0;
    for (; vector; vector &= vector - 1)
        result ^= form[std::countr_zero(vector)];
    return result;
}

Word completionEquation(const std::vector<Word>& form, const Partial& partial) {
    std::array<Word, 31> pivots{};
    std::array<Word, 31> preimages{};
    Word radical = 0;
    int dependencies = 0;
    for (int i = 0; i < 31; ++i) {
        Word image = multiply(form, partial[i]);
        Word row = 0;
        for (int j = 0; j < 31; ++j)
            row |= Word{std::popcount(image & partial[j]) % 2 != 0} << j;
        while (row) {
            int pivot = std::bit_width(row) - 1;
            if (!pivots[pivot]) {
                pivots[pivot] = row;
                preimages[pivot] = image;
                break;
            }
            row ^= pivots[pivot];
            image ^= preimages[pivot];
        }
        if (!row) {
            if (++dependencies > 1) return 0;
            radical = image;
        }
    }
    return radical;
}

using Equations = std::array<Word, 64>;

bool insert(Equations& pivots, Word coefficients, bool rhs) {
    Word equation = (coefficients << 1) | rhs;
    while (equation > 1) {
        int pivot = std::bit_width(equation) - 1;
        if (!pivots[pivot]) {
            pivots[pivot] = equation;
            return true;
        }
        equation ^= pivots[pivot];
    }
    return equation == 0;
}

Word solve(const Equations& pivots, int directions) {
    Word last = 0;
    for (int i = 1; i <= directions; ++i)
        if (pivots[i] && std::popcount(pivots[i] & ((last << 1) | 1)) % 2)
            last |= Word{1} << (i - 1);
    return last;
}

bool extend(const Pencil& forms, const Partial& partial, int directions, Word& last) {
    Equations pivots{};
    for (int selector = 1; selector < 16; ++selector) {
        Word equation = completionEquation(forms[selector], partial);
        if (!equation) return false;
        if (!insert(pivots, equation, true)) return false;
    }
    last = solve(pivots, directions);
    return true;
}

// The first plane stores the value and the others the four derivatives.
// Products of any two infinitesimals vanish.
using Jet = std::array<Word, 5>;

unsigned evaluate(const Jet& covector, Word row) {
    unsigned scalar = 0;
    for (int i = 0; i < 5; ++i)
        scalar |= (std::popcount(covector[i] & row) % 2) << i;
    return scalar;
}

void addScaled(Jet& target, const Jet& source, unsigned scalar) {
    for (int i = 1; i < 5; ++i) {
        if (scalar & 1) target[i] ^= source[i];
        if (scalar >> i & 1) target[i] ^= source[0];
    }
    if (scalar & 1) target[0] ^= source[0];
}

unsigned product(unsigned left, unsigned right) {
    return ((left & 1) ? right : 0) ^ ((right & 1) ? (left & ~1U) : 0);
}

Jet jetEquation(std::array<Jet, 31> covectors, const Partial& partial) {
    std::array<int, 31> active;
    for (int i = 0; i < 31; ++i) active[i] = i;
    unsigned scale = 1;
    for (int k = 0; k < 30; k += 2) {
        int left = k, right = k + 1;
        unsigned pivot = 0;
        for (; left < 30 && !(pivot & 1); ++left) {
            for (right = left + 1; right < 31; ++right) {
                pivot = evaluate(covectors[active[left]], partial[active[right]]);
                if (pivot & 1) break;
            }
        }
        if (!(pivot & 1)) return {};
        std::swap(active[k], active[left - 1]);
        std::swap(active[k + 1], active[right]);
        int u = active[k], v = active[k + 1];
        scale = product(scale, pivot);
        for (int j = k + 2; j < 31; ++j) {
            int w = active[j];
            auto withU = evaluate(covectors[u], partial[w]);
            auto withV = evaluate(covectors[v], partial[w]);
            // Every unit is its own inverse in the square-zero ring.
            addScaled(covectors[w], covectors[u], product(pivot, withV));
            addScaled(covectors[w], covectors[v], product(pivot, withU));
        }
    }
    Jet equation{};
    addScaled(equation, covectors[active[30]], scale);
    return equation;
}

bool extendJets(const Pencil& forms, const Partial& partial, int directions,
                Word& last, int& testsPassed) {
    if (!extend(forms, partial, directions, last)) return false;
    ++testsPassed;

    std::array<Jet, 31> initial{};
    for (int i = 0; i < 31; ++i)
        for (int bit = 0; bit < 4; ++bit)
            initial[i][bit + 1] = multiply(forms[1 << bit], partial[i]);

    Equations pivots{};
    for (int selector = 1; selector < 16; ++selector) {
        for (auto& covector : initial) {
            covector[0] = 0;
            for (int bit = 0; bit < 4; ++bit)
                if (selector >> bit & 1) covector[0] ^= covector[bit + 1];
        }
        Jet equation = jetEquation(initial, partial);
        if (!insert(pivots, equation[0], true)) return false;
        for (int bit = 1; bit < 5; ++bit)
            if (!insert(pivots, equation[bit], false)) return false;
    }
    last = solve(pivots, directions);
    return true;
}

int main(int argc, char** argv) {
    const bool jets = argc == 2 && std::string_view(argv[1]) == "--jets";
    std::mt19937_64 random(528);
    int id, directions, products;
    while (std::cin >> id >> directions >> products) {
        Pencil forms;
        for (auto& form : forms) form.resize(directions);
        for (int i = 0; i < products; ++i) {
            unsigned u, v, tag;
            std::cin >> u >> v >> tag;
            for (unsigned selector = 1; selector < 16; ++selector)
                if (std::popcount(selector & tag) % 2) {
                    forms[selector][u] ^= Word{1} << v;
                    forms[selector][v] ^= Word{1} << u;
                }
        }

        constexpr int limit = 100000;
        int binaryCompletions = 0;
        for (int trial = 1; trial <= limit; ++trial) {
            Partial partial;
            for (Word& row : partial) row = random() & ((Word{1} << directions) - 1);
            Word last;
            if (jets ? extendJets(forms, partial, directions, last, binaryCompletions)
                     : extend(forms, partial, directions, last)) {
                std::vector<Word> columns(directions);
                for (int j = 0; j < directions; ++j) {
                    for (int i = 0; i < 31; ++i)
                        columns[j] |= ((partial[i] >> j) & 1) << i;
                    columns[j] |= ((last >> j) & 1) << 31;
                }
                bool distinct = true;
                for (int j = 0; j < directions; ++j) {
                    if (!columns[j]) distinct = false;
                    for (int i = 0; i < j; ++i)
                        if (columns[i] == columns[j]) distinct = false;
                }
                if (!distinct) continue;
                std::cout << id << ' ' << trial << " 15";
                for (Word column : columns) std::cout << ' ' << column;
                std::cout << std::endl;
                break;
            }
            if (trial == limit) std::cout << id << ' ' << trial << " 0" << std::endl;
        }
        if (jets) std::cerr << id << " binary-completable prefixes: " << binaryCompletions << '\n';
    }
}
