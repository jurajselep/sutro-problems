#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>

constexpr int outputs = 16;
constexpr unsigned full = (1u << outputs) - 1;
struct Rectangle { unsigned mask; int dimension; };
std::vector<Rectangle> rectangles;
int bound[1 << outputs][4][2];
int reads[33], cumulative[34];
unsigned prefix[outputs + 1];
int order[outputs];
long long visited = 0;
int budget;
int extra_budget;
bool include_chains;

int rank_bound(unsigned mask, int expensive_quadratics, bool at_start) {
    return bound[mask][expensive_quadratics][at_start];
}

bool search(int b, unsigned used, int previous_linear) {
    ++visited;
    if (b == 17) return true;
    unsigned remaining = full ^ used;
    for (unsigned choices = remaining; choices; choices &= choices - 1) {
        const unsigned output = choices & -choices;
        if (b == 1 && output != 1) break;
        const unsigned done = used | output;
        const int cut = 2*b-1;
        const unsigned credited = reads[cut] ? used : done;
        const int tail_need = rank_bound(full ^ used, extra_budget-cumulative[cut], false);
        int linear = rank_bound(done,0,true);
        if (include_chains) linear = std::max(previous_linear,linear);
        for (int a = 1; a < b && linear+tail_need <= budget; ++a) {
            const unsigned middle = credited ^ prefix[a-1];
            const int local_q = cumulative[cut] - cumulative[2*a-1];
            const int entry = rank_bound(prefix[a],0,true);
            linear = std::max(linear,entry+rank_bound(middle,local_q,false));
        }
        if (linear+tail_need>budget) continue;
        prefix[b]=done;
        order[b-1]=std::countr_zero(output);
        if (search(b+1,done,linear)) return true;
    }
    return false;
}

int main(int argc,char**argv) {
    budget=std::stoi(argv[1]);
    extra_budget=std::stoi(argv[2]);
    for (unsigned rows=0;rows<16;++rows) for (unsigned columns=0;columns<16;++columns) {
        unsigned mask=0;
        for(unsigned i=0;i<4;++i) if(rows&(1u<<i)) mask|=columns<<(4*i);
        rectangles.push_back({mask,4*(std::popcount(rows)+std::popcount(columns))});
    }
    for (unsigned mask=0;mask<=full;++mask) {
        for (int q=0;q<=extra_budget;++q) {
            auto &local=bound[mask][q][0];
            auto &start=bound[mask][q][1];
            local=start=100;
            for (const auto& rect: rectangles) {
                const int exceptional=std::popcount(mask & ~rect.mask);
                if(exceptional<=4+q) local=std::min(local,std::max(0,rect.dimension+exceptional-4-q));
                if(exceptional==0) start=std::min(start,std::max(0,rect.dimension-4));
            }
        }
    }
    int first, second;
    while (std::cin >> first >> second) {
        std::fill(std::begin(reads), std::end(reads), 0);
        ++reads[first];
        ++reads[second];
        for(int i=0;i<33;++i) cumulative[i+1]=cumulative[i]+reads[i];
        visited=0;
        bool witness=search(1,0,0);
        std::cout << budget << ' ' << first << ' ' << second << ' ' << visited << ' ' << witness;
        if(witness) for(int o:order) std::cout << ' ' << o;
        std::cout << std::endl;
    }
}
