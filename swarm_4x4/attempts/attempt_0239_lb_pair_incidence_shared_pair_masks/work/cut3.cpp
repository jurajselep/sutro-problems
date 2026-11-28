#include <algorithm>
#include <array>
#include <bit>
#include <cstdio>
#include <vector>
using namespace std;
int main(){
 int inv[]={0,1,9,14,13,11,7,6,15,2,12,5,10,4,3,8};
 array<unsigned,16> seen{},okay{};
 for(unsigned x=0;x<16;++x)for(unsigned f=1;f<16;++f){
   if(popcount(x&f)%2) seen[x]|=1u<<f;
   if(popcount(x&inv[f])%2) okay[x]|=1u<<f;
 }
 vector<unsigned> pairs,trips;
 for(auto a:seen)for(auto b:seen){pairs.push_back(a|b); for(auto c:seen)trips.push_back(a|b|c);}
 auto uniq=[](auto &x){sort(x.begin(),x.end());x.erase(unique(x.begin(),x.end()),x.end());};
 uniq(pairs);uniq(trips);
 for(unsigned h=2;h<65536;h+=2)if(popcount(h)==3){
   unsigned ann=65534;
   for(auto t:seen)if(t&&any_of(okay.begin(),okay.end(),[&](auto l){return (t&~(l|h))==0;}))ann&=~t;
   if(popcount(ann)!=1)continue;
   array<int,3> best{-1000,-1000,-1000};
   array<unsigned,3> bestq{};
   for(unsigned q=2;q<65536;q+=2){
     int pc=0,tc=0;
     for(auto p:pairs)pc=max(pc,popcount(p&q));
     for(auto p:trips)tc=max(tc,popcount(p&q));
     int qd=32*popcount(q)+2*popcount(q&h), outside=popcount(q&~h);
     for(int k=0;k<=3;++k){
       int lc=0;
       for(auto t:seen){
         int f=16;
         for(auto l:okay)f=min(f,popcount(t&~(l|h)&q));
         lc=max(lc,popcount(t&q)-k*f);
       }
       int v[]={qd-30*lc-21*pc-max(0,2*k-1)*min(6,outside),
                qd-31*lc-20*pc-(tc-pc)-max(0,3*k-1)*min(4,outside),
                qd-34*lc-18*pc-(popcount(q)-pc)-max(0,4*k-1)*min(5,outside)};
       for(int j=0;j<3;++j)if(v[j]>best[j]){best[j]=v[j];bestq[j]=q;}
     }
   }
   printf("%u ann %u best %d %d %d q %u %u %u\n",h,ann,best[0],best[1],best[2],bestq[0],bestq[1],bestq[2]);
 }
}
