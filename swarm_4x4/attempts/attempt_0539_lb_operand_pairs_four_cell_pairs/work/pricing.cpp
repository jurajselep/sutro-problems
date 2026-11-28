// Price each stationary interval and all legal routes independently.
// Input is one exact integer capacity-price vector per block.
#include <algorithm>
#include <array>
#include <iostream>
#include <vector>

using I = long long;
constexpr I scale = 1000000;
constexpr I inf = 1LL << 55;

struct Placement {
    int a, b;
    std::array<int, 3> birth;
    std::array<int, 6> time;
};

int main() {
    int n, tiers, static_count;
    std::cin >> n >> tiers >> static_count;
    std::vector<std::array<int,3>> fixed(static_count);
    for (auto &[birth,end,reads] : fixed) std::cin >> birth >> end >> reads;
    std::array<int,4> demand;
    for (int &t : demand) std::cin >> t;
    std::vector<Placement> placements;
    for (int a=0; a<n; ++a)
        for (int b=a; b<n; ++b) {
            int ca=3*a, cb=3*b+(a==b);
            placements.push_back({a,b,{0,ca+1,cb+1},
                {ca,cb,demand[0],demand[1],demand[2],demand[3]}});
        }
    std::vector<std::array<I,2>> bounds(placements.size(), {-inf,-inf});
    std::vector<std::vector<I>> prefix(tiers+1,std::vector<I>(3*n+2));
    int size;
    while (std::cin >> size) {
        for (auto &v : prefix) std::fill(v.begin(),v.end(),0);
        I offset=0;
        for (int k=0; k<size; ++k) {
            int cut, tier; I p;
            std::cin >> cut >> tier >> p;
            if (p < 0 || cut >= 3*n || tier<1 || tier>tiers) return 2;
            prefix[tier][cut+1] += p;
            offset -= p*(2*tier-1);
        }
        for (auto &pr : prefix)
            for (int k=1; k<int(pr.size()); ++k) pr[k] += pr[k-1];
        auto value = [&](int birth,int end,int reads,int tier) {
            return scale*reads*tier + prefix[tier][end]-prefix[tier][birth];
        };
        for (auto [birth,end,reads] : fixed) {
            I best=inf;
            for (int t=1; t<=tiers; ++t) best=std::min(best,value(birth,end,reads,t));
            offset += best;
        }
        for (size_t index=0; index<placements.size(); ++index) {
            const auto &p=placements[index];
            // Precompute each alias's cheapest tier in each class at each possible last read.
            std::array<std::array<std::array<std::array<I,2>,7>,7>,3> cost;
            for (int j=0; j<3; ++j)
                for (int k=0; k<7; ++k)
                    for (int r=0; r<7; ++r) {
                        int end=k==6 ? p.birth[j]+1 : std::max(p.birth[j]+1,p.time[k]+1);
                        auto &c=cost[j][k][r];
                        c={inf,inf};
                        for (int t=1; t<=tiers; ++t) {
                            int cheap=t<=2;
                            c[cheap]=std::min(c[cheap],value(p.birth[j],end,r,t));
                        }
                    }
            int last[3]={6,6,6}, count[3]={}, source[6]={};
            I any=inf, zero=inf;
            int seen_mask[6]={};
            for (int k=2; k<6; ++k)
                for (int j=0; j<3; ++j)
                    if (p.birth[j]<=p.time[k]) seen_mask[k] |= 1<<j;
            auto enumerate = [&](auto &&self,int k) -> void {
                if (k==6) {
                    const auto &c0=cost[0][last[0]][count[0]];
                    const auto &c1=cost[1][last[1]][count[1]];
                    const auto &c2=cost[2][last[2]][count[2]];
                    any=std::min(any,std::min(c0[0],c0[1])+std::min(c1[0],c1[1])+std::min(c2[0],c2[1]));
                    for (int mask=0; mask<8; ++mask) {
                        bool good=true;
                        for (int d=2; d<6; ++d)
                            if ((seen_mask[d]&mask) && !(mask&(1<<source[d]))) { good=false; break; }
                        if (good)
                            zero=std::min(zero,c0[mask&1]+c1[mask>>1&1]+c2[mask>>2&1]);
                    }
                    return;
                }
                for (int j=0; j<3; ++j) {
                    if (p.birth[j]>p.time[k]) continue;
                    int old=last[j];
                    if (old==6 || p.time[k]>p.time[old]) last[j]=k;
                    ++count[j];
                    source[k]=j;
                    self(self,k+1);
                    --count[j];
                    last[j]=old;
                }
            };
            enumerate(enumerate,0);
            bounds[index][0]=std::max(bounds[index][0],offset+any);
            bounds[index][1]=std::max(bounds[index][1],offset+zero);
        }
    }
    for (size_t k=0; k<placements.size(); ++k) {
        const auto &p=placements[k];
        std::cout << p.a << ' ' << p.b << ' ' << bounds[k][0] << ' ' << bounds[k][1] << '\n';
    }
}
