#include <algorithm>
#include <array>
#include <cstdint>
#include <vector>

// A state records the live tiers of one semantic value immediately after an event.
// Source reads are interchangeable within a tier. A free slot can host a single copy.
extern "C" long long route(int T,int b,int e,const int *reads,const int *slots,
    const long long *rent,const long long *fee,long long scale,int *states,int *copies){
    constexpr int K=7, N=1<<K;
    const long long inf=1LL<<55;
    std::array<long long,N> prev,next,tax;
    std::vector<short> back(T*N,-1),made(T*N,-1);
    prev.fill(inf);
    for(int k=0;k<K;++k)prev[1<<k]=rent[b*K+k];
    for(int t=b+1;t<e;++t){
        next.fill(inf);tax[0]=0;
        auto update=[&](int target,long long cost,short original,short created){
            if(cost<next[target]){
                next[target]=cost;
                back[t*N+target]=original;
                made[t*N+target]=created;
            }
        };
        for(int s=1;s<N;++s){
            int k=__builtin_ctz(s);
            tax[s]=tax[s&(s-1)]+rent[t*K+k];
            if(prev[s]==inf)continue;
            long long noCopy=prev[s]+reads[t]*(k+1)*scale;
            update(s,noCopy,s,-1);
            if(slots[t]){
                long long cost=noCopy+(k+1)*scale+fee[t];
                for(int missing=(N-1)^s;missing;missing&=missing-1){
                    int target=__builtin_ctz(missing);
                    update(s|(1<<target),cost,s,target);
                }
            }
        }
        // Minimize over supersets for arbitrary free discards after the operation.
        for(int k=0;k<K;++k)for(int s=1;s<N;++s)if(!(s&(1<<k))){
            int sup=s|(1<<k);
            update(s,next[sup],back[t*N+sup],made[t*N+sup]);
        }
        for(int s=1;s<N;++s)prev[s]=next[s]+tax[s];
    }
    int best=1;
    auto total=[&](int s){return prev[s]+reads[e]*(__builtin_ctz(s)+1)*scale;};
    for(int s=2;s<N;++s)if(total(s)<total(best))best=s;
    long long cost=total(best);
    states[e]=0;
    for(int t=e-1;t>b;--t){
        states[t]=best;copies[t]=made[t*N+best];best=back[t*N+best];
    }
    states[b]=best;
    return cost;
}
