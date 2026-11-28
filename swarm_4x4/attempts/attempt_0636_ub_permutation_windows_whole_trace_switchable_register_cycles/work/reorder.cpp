#include <algorithm>
#include <array>
#include <bitset>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <set>
#include <vector>
using namespace std;
struct Op{int d,a,b;};
struct Result{int cost=0,left=0,right=0;array<int,3> term{};int count=0;};
int main(int argc,char**argv){
  int n,d,seconds=argc>1?atoi(argv[1]):60;ifstream in("trace.txt");in>>n>>d;
  vector<Op> ops(n);for(auto& op:ops)in>>op.d>>op.a>>op.b;
  vector<int> out(16);for(int&x:out)in>>x;
  vector<int> price(62);for(int a=1;a<62;++a)price[a]=ceil(sqrt(a));
  vector<int> order(n);iota(order.begin(),order.end(),0);
  auto control=order;mt19937 rng(636664);set<vector<int>> visited;
  auto independent=[&](int i,int j){auto x=ops[i],y=ops[j];return x.d!=y.d&&x.d!=y.a&&x.d!=y.b&&y.d!=x.a&&y.d!=x.b;};
  vector<array<int,3>> cycles;for(int a=1;a<=d;++a)for(int b=a+1;b<=d;++b)if(price[a]!=price[b])cycles.push_back({a,b,0});
  long long checked=0;int best=0;auto start=chrono::steady_clock::now();
  while(chrono::duration<double>(chrono::steady_clock::now()-start).count()<seconds){
    if(visited.size()%35==0)order=control;
    int edits=5+rng()%95;
    for(int step=0;step<edits;++step){
      int i=rng()%n,dir=rng()%2?1:-1,dist=1+rng()%15;
      for(int k=0;k<dist && i+dir>=0 && i+dir<n && independent(order[i],order[i+dir]);++k){swap(order[i],order[i+dir]);i+=dir;}
    }
    if(!visited.insert(order).second)continue;
    vector<uint64_t> live(n+1);vector<array<short,62>> used(n+1),prefix(n+1);
    for(int x:out){live[n]|=1ull<<x;++used[n][x];}
    for(int t=n-1;t>=0;--t){
      auto [dest,a,b]=ops[order[t]];live[t]=(live[t+1]&~(1ull<<dest))|(1ull<<a);
      ++used[t][a];if(b){live[t]|=1ull<<b;++used[t][b];}
    }
    for(int t=1;t<=n;++t){prefix[t]=prefix[t-1];auto op=ops[order[t-1]];++prefix[t][op.a];if(op.b)++prefix[t][op.b];}
    auto trial=[&](array<int,3> c,int count){
      ++checked;int inc[3],entry=0,ls=0;uint64_t mask=0;
      for(int j=0;j<count;++j){mask|=1ull<<c[j];inc[j]=price[c[(j+1)%count]]-price[c[j]];}
      for(int t=1;t<=n;++t){int delta=0,left=0,right=0,ex=0;
        for(int j=0;j<count;++j){int a=c[j],b=c[(j+1)%count];delta+=prefix[t][a]*inc[j];if(live[t]&(1ull<<a)){left+=price[a];right+=price[b];}if(t==n)ex+=used[t][a]*inc[j];}
        if((live[t]&mask)==mask){int z=__builtin_ctzll(~(live[t]|mask|1ull));left+=price[z];right+=price[z];}
        int score=entry+delta+(t==n?ex:right);
        if(score<best){best=score;ofstream f("improvement.txt");f<<best<<" "<<ls<<" "<<t;for(int j=0;j<count;++j)f<<" "<<c[j];f<<"\n";for(int v:order)f<<v<<" ";f<<"\n";cout<<"improvement "<<best<<" schedules "<<visited.size()<<endl;}
        if(left-delta<entry){entry=left-delta;ls=t;}
      }
    };
    for(auto c:cycles)trial(c,2);
    for(int j=0;j<128;++j){int a=1+rng()%d,b=1+rng()%d,c=1+rng()%d;if(a==b||a==c||b==c)continue;trial({a,b,c},3);}
  }
  double elapsed=chrono::duration<double>(chrono::steady_clock::now()-start).count();
  cout<<"distinct_schedules "<<visited.size()<<" cycle_queries "<<checked<<" seconds "<<elapsed<<" queries_per_second "<<checked/elapsed<<" best_delta "<<best<<endl;
}
