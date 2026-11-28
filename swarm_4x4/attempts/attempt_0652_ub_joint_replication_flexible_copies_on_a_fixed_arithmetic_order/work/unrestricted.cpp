#include <algorithm>
#include <array>
#include <vector>
#include <cstdint>
// At a transfer boundary, all copies for this value may be made before any discards.
// Keeping intermediate replicas and ignoring temporary capacity gives a relaxation.
extern "C" long long unrestricted(int T,int b,int e,const int *reads,const int *slots,
    const long long *rent,long long scale,int *states){
    constexpr int K=7,N=1<<K;
    std::array<long long,N> a,n,tax;
    std::array<short,N> source;
    std::vector<short> back(T*N,-1);
    a.fill(1LL<<55);
    for(int k=0;k<K;++k)a[1<<k]=rent[b*K+k];
    for(int t=b+1;t<e;++t){
        tax[0]=0;
        for(int s=1;s<N;++s){
            int k=__builtin_ctz(s);
            n[s]=a[s]+reads[t]*(k+1)*scale;
            tax[s]=tax[s&(s-1)]+rent[t*K+k];
            source[s]=s;
        }
        if(slots[t])for(int s=1;s<N;++s){
            long long cost=n[s]+(__builtin_ctz(s)+1)*scale;
            for(int m=(N-1)^s;m;m&=m-1){
                int sup=s|(m&-m);
                if(cost<n[sup]){n[sup]=cost;source[sup]=source[s];}
            }
        }
        for(int s=N-1;s>0;--s)for(int m=(N-1)^s;m;m&=m-1){
            int sup=s|(m&-m);
            if(n[sup]<n[s]){n[s]=n[sup];source[s]=source[sup];}
        }
        for(int s=1;s<N;++s){a[s]=n[s]+tax[s];back[t*N+s]=source[s];}
    }
    int best=1;
    auto total=[&](int s){return a[s]+reads[e]*(__builtin_ctz(s)+1)*scale;};
    for(int s=2;s<N;++s)if(total(s)<total(best))best=s;
    long long result=total(best);
    for(int t=e-1;t>b;--t){states[t]=best;best=back[t*N+best];}
    states[b]=best;return result;
}
