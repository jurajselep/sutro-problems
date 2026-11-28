#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <limits>
using namespace std;

constexpr int tiers = 7, cuts = 226, roots = 144, masks = 128;

template <typename Cost>
void price(const Cost* prices, const int* begin, const int* end, const int* reads,
           Cost* minima, int* choices, Cost unit, const int* active = nullptr) {
    Cost area[cuts][masks];
    int first[masks];
    for(int s=1;s<masks;++s) first[s]=__builtin_ctz((unsigned)s)+1;
    for(int k=0;k<cuts;++k) {
        area[k][0]=0;
        for(int s=1;s<masks;++s) {
            int t=first[s]-1;
            area[k][s]=area[k][s^(1<<t)]+prices[k*tiers+t];
        }
    }
    for(int r=0;r<roots;++r) {
        if (active && !active[r]) continue;
        constexpr Cost INF=numeric_limits<Cost>::max()/4;
        array<Cost,masks> prior;
        int back[cuts][masks];
        for(int s=1;s<masks;++s)
            prior[s]=!(s&(s-1)) ? area[begin[r]][s] : INF;
        for(int k=begin[r]+1;k<=end[r];++k) {
            for(int s=1;s<masks;++s) back[k][s]=s;
            if(k%2) {
                // Grow the set while temporary tiers have no capacity charge.
                for(int s=1;s<masks;++s) {
                    Cost c=prior[s]+unit*first[s];
                    for(int available=(masks-1)^s;available;available&=available-1) {
                        int target=s|(available&-available);
                        if(c<prior[target]) {
                            prior[target]=c;
                            back[k][target]=back[k][s];
                        }
                    }
                }
            }
            // All remaining old or temporary locations may be dropped at no charge.
            for(int s=masks-1;s>0;--s)
                for(int bits=s; bits; bits&=bits-1) {
                    int target=s^(bits&-bits);
                    if(target && prior[s]<prior[target]) {
                        prior[target]=prior[s];
                        back[k][target]=back[k][s];
                    }
                }
            for(int s=1;s<masks;++s)
                prior[s]+=area[k][s]+unit*reads[r*cuts+k]*first[s];
        }
        int s=min_element(prior.begin()+1,prior.end())-prior.begin();
        minima[r]=prior[s];
        if(choices) {
            for(int k=end[r];k>begin[r];--k) {
                choices[r*cuts+k]=s;
                s=back[k][s];
            }
            choices[r*cuts+begin[r]]=s;
        }
    }
}

extern "C" void price_masks(const double* p, const int* b, const int* e, const int* r,
                            double* m, int* c) {
    price(p,b,e,r,m,c,1.0);
}
extern "C" void price_integer(const int64_t* p, const int* b, const int* e, const int* r,
                              int64_t* m, int64_t unit) {
    price(p,b,e,r,m,nullptr,unit);
}

extern "C" void subset(const double* p, const int* b, const int* e, const int* r,
                       const int* active, double* m) {
    price(p,b,e,r,m,nullptr,1.,active);
}
