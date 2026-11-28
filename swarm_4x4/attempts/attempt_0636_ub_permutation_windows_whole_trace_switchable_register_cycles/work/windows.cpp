#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
struct Best{int delta,left,right; vector<int> cycle;};
int main(){
    int n,d;if(!(cin>>n>>d)||d>58)return 2;
    vector<uint64_t> live(n+1);vector<vector<int>> reads(n+1,vector<int>(d+1));
    for(int t=0;t<=n;++t){cin>>live[t];for(int a=1;a<=d;++a)cin>>reads[t][a];}
    vector<int> price(64);for(int a=1;a<64;++a)price[a]=ceil(sqrt(a));
    vector<Best> winners;long long cycles=0,windows=0;auto start=chrono::steady_clock::now();
    auto visit=[&](vector<int> c){
        ++cycles;windows+=(long long)n*(n+1)/2;
        uint64_t mask=0;for(int x:c)mask|=1ull<<x;
        int k=c.size(),prefix=0,bestStart=0,bestLeft=0,bestRight=1,best=9999,chosen=0;
        for(int t=0;t<=n;++t){
            int left=0,right=0,increment=0;
            for(int j=0;j<k;++j){
                int x=c[j],y=c[(j+1)%k];
                increment+=reads[t][x]*(price[y]-price[x]);
                if(live[t]&(1ull<<x)){left+=price[x];right+=price[y];}
            }
            if((live[t]&mask)==mask){
                auto empty=~(live[t]|mask|1ull);int scratch=__builtin_ctzll(empty);
                left+=price[scratch];right+=price[scratch];
            }
            if(t>0){
                int delta=bestStart+prefix+(t==n?increment:right);
                if(delta<best){best=delta;chosen=bestLeft;bestRight=t;}
            }
            if(t==n)break;
            int entry=(t==0?0:left)-prefix;
            if(entry<bestStart){bestStart=entry;bestLeft=t;}
            prefix+=increment;
        }
        winners.push_back({best,chosen,bestRight,c});
    };
    for(int i=1;i<=d;++i)for(int j=i+1;j<=d;++j){
        visit({i,j});
        for(int k=j+1;k<=d;++k){visit({i,j,k});visit({i,k,j});}
    }
    for(int i=1;i<=24;++i)for(int j=i+1;j<=24;++j)for(int k=j+1;k<=24;++k)for(int l=k+1;l<=24;++l){
        array<int,3> tail{j,k,l};do{visit({i,tail[0],tail[1],tail[2]});}while(next_permutation(tail.begin(),tail.end()));
    }
    double sec=chrono::duration<double>(chrono::steady_clock::now()-start).count();
    sort(winners.begin(),winners.end(),[](const Best&a,const Best&b){return a.delta<b.delta;});
    cerr<<cycles<<" cycles "<<windows<<" windows optimized "<<sec<<" seconds "<<cycles/sec<<" cycle optima/s\n";
    for(const auto&v:winners){cout<<v.delta<<" "<<v.left<<" "<<v.right;for(int a:v.cycle)cout<<" "<<a;cout<<"\n";}
}
