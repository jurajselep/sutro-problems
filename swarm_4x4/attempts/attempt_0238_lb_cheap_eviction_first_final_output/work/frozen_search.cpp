// Exhaustive two-cut screen for a prescribed choice of the four cheap finals.
// Each state is an ordered sequence of permanent writes, normalized by the
// first output's row and column. The option to put the cheap writes last is
// enough for a survival witness.
#include <algorithm>
#include <array>
#include <bit>
#include <iostream>
#include <vector>

constexpr unsigned full = 65535;
std::array<std::array<int, 4>, full + 1> need;
std::array<int, full + 1> firstNeed;
std::array<unsigned, 17> done;
std::array<int, 33> q, cumulative, order;
long long visited;
int budget, expensive;
bool chargeFrozen;

void prepare() {
    std::vector<std::pair<unsigned,int>> rects;
    for (unsigned r=0;r<16;++r) for(unsigned c=0;c<16;++c) {
        unsigned mask=0;
        for(unsigned i=0;i<4;++i) if(r & (1u<<i)) mask|=c<<(4*i);
        rects.emplace_back(mask, 4*(std::popcount(r)+std::popcount(c)));
    }
    for (unsigned m=0;m<=full;++m) {
        need[m].fill(100);
        firstNeed[m]=100;
        for (auto [rect,d] : rects) {
            int error=std::popcount(m & ~rect);
            if (!error) firstNeed[m]=std::min(firstNeed[m],std::max(0,d-4));
            for(int i=0;i<=3;++i) if(error<=4+i) {
                need[m][i]=std::min(need[m][i],std::max(0,d+error-4-i));
            }
        }
    }
}

unsigned frozen(int rank) {
    return chargeFrozen && rank>12 ? done[rank] ^ done[12] : 0;
}

bool search(int b) {
    ++visited;
    if(b==17) return true;
    for(unsigned left=full ^ done[b-1];left;left &= left-1) {
        unsigned bit=left & -left;
        if(b==1 && bit!=1) break;
        done[b]=done[b-1] | bit;
        bool ok=true;
        for(int secondSide=0;secondSide<2 && ok;++secondSide) {
            int cut=2*b-1+secondSide;
            int after=b-1+secondSide;
            int credited=after+(!secondSide && !q[cut]);
            unsigned endGoal=(full ^ done[after]) | frozen(after);
            int end=need[endGoal][expensive-cumulative[cut]];
            if(firstNeed[done[b]]+end>budget) {ok=false; break;}
            for(int a=1;a<b && ok;++a) for(int firstSide=0;firstSide<2;++firstSide) {
                int cut1=2*a-1+firstSide;
                // A boundary output credited to the prefix may also be written
                // in the middle. Counting it there is valid since the two
                // entrance lists remain independent.
                unsigned midGoal=(done[credited] ^ done[a-1+firstSide]) | frozen(credited);
                int mid=need[midGoal][cumulative[cut]-cumulative[cut1]];
                if(firstNeed[done[a]]+mid+end>budget) {ok=false; break;}
            }
        }
        if(!ok) continue;
        order[b]=std::countr_zero(bit);
        if(search(b+1)) return true;
    }
    return false;
}

void placements(int left,int start) {
    if(left) {
        for(int i=start;i<33;++i) {
            ++q[i];
            placements(left-1,i);
            --q[i];
        }
        return;
    }
    cumulative[0]=0;
    for(int i=0;i<32;++i) cumulative[i+1]=cumulative[i]+q[i];
    visited=0;
    if(search(1)) {
        std::cout<<"witness q="<<expensive<<" w="<<budget<<" frozen="<<chargeFrozen
                 <<" states="<<visited<<" slots";
        for(int i=0;i<33;++i) for(int n=0;n<q[i];++n) std::cout<<' '<<i;
        std::cout<<" order";
        for(int i=1;i<=16;++i) std::cout<<' '<<order[i];
        std::cout<<std::endl;
        // One witness establishes feasibility. Exit before trying other slots.
        std::exit(0);
    }
}

int main(int argc,char**argv) {
    if(argc!=4) return 2;
    budget=std::stoi(argv[1]);
    expensive=std::stoi(argv[2]);
    chargeFrozen=std::stoi(argv[3])!=0;
    prepare();
    placements(expensive,0);
    std::cout<<"no witness for prescribed cheap finals, q="<<expensive<<" w="<<budget
             <<" frozen="<<chargeFrozen<<std::endl;
}
