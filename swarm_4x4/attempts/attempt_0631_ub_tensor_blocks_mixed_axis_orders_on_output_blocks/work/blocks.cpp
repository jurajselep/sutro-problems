#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <numeric>
#include <vector>
#include <set>
using namespace std;
struct Op {int a,b; char kind;};
using Mask=array<unsigned long long,3>;
struct Program {
  array<int,180> last{}, uses{}, addr{}, inputs{}, pending{}, count{};
  array<vector<int>,16> pairs;
  array<Op,180> ops{};
  int n=32;
  int emit(int a,int b,char k) {
    ops[n]={a,b,k}; last[a]=n; ++uses[a];
    if(b>=0){last[b]=n;++uses[b];}
    return n++;
  }
  int color() {
    for(int o=0;o<16;++o){last[pending[o]]=n;++uses[pending[o]];}
    array<int,180> rank{};
    iota(rank.begin(),rank.begin()+n,0);
    stable_sort(rank.begin(),rank.begin()+n,[&](int a,int b){return uses[a]>uses[b];});
    array<Mask,180> cells{};
    static array<int,181> price=[] {array<int,181> r{};for(int i=1;i<181;++i)r[i]=ceil(sqrt(i));return r;}();
    int cost=0;
    for(int ix=0;ix<n;++ix){
      int v=rank[ix],start=(v<32?0:v+1),end=last[v],c=1;
      Mask m{};
      for(int j=start/64;j<=end/64;++j){
        auto low=~0ULL<<(j==start/64?start%64:0);
        auto high=~0ULL>>(j==end/64?63-end%64:0);
        m[j]=low&high;
      }
      while((cells[c][0]&m[0])||(cells[c][1]&m[1])||(cells[c][2]&m[2]))++c;
      for(int z=0;z<3;++z)cells[c][z]|=m[z];
      addr[v]=c;cost+=uses[v]*price[c];
    }
    return cost;
  }
  void save(string filename="winner.ir"){
    ofstream f(filename);
    for(int i=0;i<32;++i)f<<(i?",":"")<<addr[i];
    for(int i=32;i<n;++i){auto [a,b,k]=ops[i];f<<"\n"<<(k=='c'?"copy":k=='m'?"mul":"add")<<" "<<addr[i]<<","<<addr[a];if(b>=0)f<<","<<addr[b];}
    f<<"\n";for(int i=0;i<16;++i)f<<(i?",":"")<<addr[pending[i]];f<<"\n";
  }
};
int main(int argc,char** argv){
  int masks=argc>1?atoi(argv[1]):4096;
  array<array<int,3>,64> order{};ifstream in("order.txt");
  for(auto& t:order)for(int& v:t)if(!(in>>v))return 1;
  array<int,3> perm{0,1,2};int best=9999;long long tested=0;
  auto start=chrono::steady_clock::now();
  array<array<int,3>,6> permutations{};int position=0;
  do {permutations[position++]=perm;}while(next_permutation(perm.begin(),perm.end()));
  set<array<array<int,3>,64>> seen;
  for(int left=0;left<6;++left)for(int right=0;right<6;++right)
  for(int blocks=0;blocks<3;++blocks)for(int interleave=0;interleave<2;++interleave){
    array<vector<array<int,3>>,2> halves;
    for(int side=0;side<2;++side){
      auto orientation=permutations[side?right:left];
      for(auto triple:order){
        int i=triple[orientation[0]],k=triple[orientation[1]],j=triple[orientation[2]];
        int group=blocks==0?i/2:blocks==1?j/2:(i/2)^(j/2);
        if(group==side)halves[side].push_back({i,k,j});
      }
    }
    array<array<int,3>,64> combined;
    for(int ix=0;ix<64;++ix)combined[ix]=interleave?halves[ix%2][ix/2]:halves[ix/32][ix%32];
    if(!seen.insert(combined).second)continue;
    int family=9999;
    string familyName="sector-"+to_string(left)+"-"+to_string(right)+"-"+to_string(blocks)+"-"+to_string(interleave)+".ir";
    for(int variant=0;variant<masks;++variant){
      Program p; iota(p.inputs.begin(),p.inputs.begin()+32,0);
      unsigned flag=(unsigned)variant;
      for(auto t:combined){
        int i=t[0],k=t[1],j=t[2],a=4*i+k,b=16+4*k+j,o=4*i+j;
        if(flag&(1u<<a)){p.inputs[a]=p.emit(a,-1,'c');flag&=~(1u<<a);}
        int m=p.emit(p.inputs[a],b,'m');
        p.pending[o]=p.count[o]?p.emit(p.pending[o],m,'a'):m;++p.count[o];
      }
      int cost=p.color();++tested;
      if(cost<family){family=cost;p.save(familyName);}
      if(cost<best){best=cost;p.save();}
    }
    cout<<familyName<<" "<<family<<endl;
  }
  double sec=chrono::duration<double>(chrono::steady_clock::now()-start).count();
  cout<<"total "<<tested<<" best "<<best<<" seconds "<<sec<<" rate "<<tested/sec<<endl;
}
