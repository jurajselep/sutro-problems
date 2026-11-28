#include <algorithm>
#include <array>
#include <bit>
#include <cstdlib>
#include <iostream>
#include <vector>

constexpr unsigned full = (1u << 16) - 1;
constexpr int cap = 4;
constexpr int impossible = 100;
using Mask = unsigned;
std::array<std::array<int,4>,full+1> need;
std::array<int,full+1> prefix_need;

void precompute() {
    std::vector<std::pair<Mask,int>> rectangles;
    for (Mask rows=0; rows<16; ++rows) for (Mask cols=0; cols<16; ++cols) {
        Mask rectangle = 0;
        for (int row=0; row<4; ++row)
            if ((rows >> row) & 1) rectangle |= cols << (4*row);
        rectangles.emplace_back(rectangle,4*(std::popcount(rows)+std::popcount(cols)));
    }
    for (Mask target=0; target<=full; ++target) {
        prefix_need[target] = impossible;
        need[target].fill(impossible);
        for (auto [rectangle,dim] : rectangles) {
            const int debt = std::popcount(target & ~rectangle);
            if (!debt) prefix_need[target] = std::min(prefix_need[target],std::max(0,dim-cap));
            for (int q=0; q<=3; ++q)
                if (debt<=cap+q) need[target][q] =
                    std::min(need[target][q],std::max(0,dim+debt-cap-q));
        }
    }
}

struct Search {
    int budget, q;
    std::array<Mask,17> written{};
    std::array<int,17> expensive{}, spent{}, order{};
    std::array<int,3> positions{};
    long long visited = 0;
    bool cheap_last;
    int penalty;

    Mask frozen(int at) const {
        return cheap_last && at>12 ? written[at] ^ written[12] : 0;
    }

    bool writes(int at) {
        ++visited;
        if (at==17) return true;
        for (Mask left = full ^ written[at-1]; left; left &= left-1) {
            const Mask bit = left & -left;
            if (at==1 && bit!=1) break;
            written[at] = written[at-1] | bit;
            spent[at] = prefix_need[written[at]];
            if (spent[at] > budget) continue;
            // A single cumulative linear budget must satisfy every pair.
            // The maximal incoming edge computes the minimum possible prefix spend.
            const Mask tail = (full ^ written[at]) | frozen(at);
            const int tail_need = need[tail][q-expensive[at]];
            for (int previous=1; previous<at; ++previous) {
                Mask target = (written[at] ^ written[previous]) | frozen(at);
                const int expense = need[target][expensive[at]-expensive[previous]];
                if (prefix_need[written[previous]] + expense + tail_need + penalty > budget) {
                    spent[at] = impossible;
                    break;
                }
                spent[at] = std::max(spent[at],spent[previous]+expense);
                if (spent[at]>budget) break;
            }
            if (spent[at]>budget) continue;
            if (spent[at] + tail_need > budget) continue;
            order[at] = std::countr_zero(bit);
            if (writes(at+1)) return true;
        }
        return false;
    }

    bool place_reads(int next, int start) {
        if (next==q) {
            expensive.fill(0);
            for (int r=0; r<q; ++r)
                for (int at=positions[r]+1; at<=16; ++at)
                    ++expensive[at];
            return writes(1);
        }
        for (int gap=start; gap<=16; ++gap) {
            positions[next] = gap;
            if (place_reads(next+1,gap)) return true;
        }
        return false;
    }
};

int main(int argc, char** argv) {
    if (argc!=4 && argc!=5) return 2;
    Search search{};
    search.q = std::atoi(argv[1]);
    search.budget = std::atoi(argv[2]);
    search.cheap_last = std::atoi(argv[3])!=0;
    search.penalty = argc==5 ? std::atoi(argv[4]) : 0;
    precompute();
    const bool found = search.place_reads(0,0);
    std::cout << "q=" << search.q << " W=" << search.budget
              << " cheap_last=" << search.cheap_last << " penalty=" << search.penalty << " states=" << search.visited
              << " feasible=" << found;
    if (found) {
        std::cout << " gaps";
        for (int r=0;r<search.q;++r) std::cout << ' ' << search.positions[r];
        std::cout << " writes";
        for (int i=1;i<=16;++i) std::cout << ' ' << search.order[i];
        std::cout << " cumulative";
        for (int i=1;i<=16;++i) std::cout << ' ' << search.spent[i];
    }
    std::cout << '\n';
}
