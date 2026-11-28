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
    std::array<int,32> expensive{}, spent{};
    std::array<int,17> order{};
    std::array<int,33> at_slot{};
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
            bool feasible = true;
            for (int side=0; side<2 && feasible; ++side) {
                const int node = 2*(at-1)+side;
                const int done = at-1+side;
                const int credited = done + (!side && at_slot[2*at-1]==0);
                spent[node] = prefix_need[written[at]];
                if (node) spent[node] = std::max(spent[node],spent[node-1]);
                const Mask tail = (full ^ written[done]) | frozen(done);
                const int tail_need = need[tail][q-expensive[node]];
                for (int previous=0; previous<2*(at-1); ++previous) {
                    const int start = (previous+1)/2;
                    const Mask target = (written[credited] ^ written[start]) | frozen(credited);
                    const int expense = need[target][expensive[node]-expensive[previous]];
                    if (prefix_need[written[previous/2+1]] + expense + tail_need + penalty > budget) {
                        spent[node] = impossible;
                        break;
                    }
                    spent[node] = std::max(spent[node],spent[previous]+expense);
                    if (spent[node]>budget) break;
                }
                feasible = spent[node] + tail_need <= budget;
            }
            if (!feasible) continue;
            order[at] = std::countr_zero(bit);
            if (writes(at+1)) return true;
        }
        return false;
    }

    bool place_reads(int next, int start) {
        if (next==q) {
            at_slot.fill(0);
            for (int r=0; r<q; ++r) ++at_slot[positions[r]];
            int sum = 0;
            for (int node=0; node<32; ++node) {
                sum += at_slot[node];
                expensive[node] = sum;
                if ((node&1) && at_slot[node]>2) return false;
            }
            return writes(1);
        }
        for (int gap=start; gap<=32; ++gap) {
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
        for (int i=0;i<32;++i) std::cout << ' ' << search.spent[i];
    }
    std::cout << '\n';
}
