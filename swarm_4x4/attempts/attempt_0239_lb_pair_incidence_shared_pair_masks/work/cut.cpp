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
 vector<unsigned> pairs;
 for(auto a:seen)for(auto b:seen)if(a&&b&&a!=b)pairs.push_back(a|b);
 sort(pairs.begin(),pairs.end()); pairs.erase(unique(pairs.begin(),pairs.end()),pairs.end());
 for(unsigned h=2;h<65536;h+=2)if(popcount(h)==4){
   vector<unsigned> good;
   for(auto t:seen)if(t&&any_of(okay.begin(),okay.end(),[&](auto l){return (t&~(l|h))==0;}))good.push_back(t);
   bool annihilator=false;
   for(unsigned f=1;f<16;++f)if(none_of(good.begin(),good.end(),[&](auto t){return t&(1u<<f);}))annihilator=true;
   if(annihilator)continue;
   int best=-1000; unsigned bestq=0;
   for(unsigned q=2;q<65536;q+=2){
     int lc=0,pc=0;
     for(auto t:good)lc=max(lc,popcount(t&q));
     for(auto t:pairs)pc=max(pc,popcount(t&q));
     int gap=32*popcount(q)+2*popcount(q&h)-22*lc-26*pc;
     if(gap>best){best=gap;bestq=q;}
   }
   printf("%u gap %d mask %u\n",h,best,bestq);
 }
}
