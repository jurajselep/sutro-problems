#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <queue>
#include <random>
#include <set>
#include <vector>
using namespace std;
constexpr int N=192, T=8;
using Row=array<int,T>;
struct Op { int a,b,cell,mask,root; };
struct Result { int rank; vector<int> serial; bool operator<(const Result&o)const {return rank<o.rank;} };
int main(int argc,char**argv){
 ifstream f(argv[1]);
 int n, nd; f>>n>>nd;
 vector<Op> seed(n);
 for(auto& o:seed) f>>o.a>>o.b>>o.cell>>o.mask>>o.root;
 array<int,16> outs; for(int& x:outs) f>>x;
 vector<vector<Row>> dual(nd,vector<Row>(n+1));
 for(auto& p:dual)for(auto& r:p)for(int& v:r) f>>v;
 int trials=stoi(argv[2]), keep=stoi(argv[3]);
 mt19937 rng(stoi(argv[4]));
 auto ri=[&](int m){return int(rng()%m);};
 vector<int> prod[16],add[16],copies;
 int baseEnd[N]{}, baseWeight[N]{};
 for(int i=0;i<n;i++){
  auto [a,b,c,m,r]=seed[i];
  for(int s:{a,b}) if(s>=0){baseEnd[s]=i+1;baseWeight[s]++;}
  if(c>=0) (m&(m-1)?add[c]:prod[c]).push_back(i);
  else if(b<0)copies.push_back(i);
 }
 for(int v:outs){baseEnd[v]=n+1;baseWeight[v]++;}
 vector<pair<vector<int>,vector<int>>> panels;
 vector<pair<int,int>> roots(n);
 vector<pair<int,int>> consumers[32];
 vector<int> products[4][4];
 for(int c=0;c<16;c++)for(int i:prod[c]){
  int a=seed[i].a,b=seed[i].b;
  a=a<32?a:seed[a-32].root; b=b<32?b:seed[b-32].root;
  if(a>=16)swap(a,b);
  roots[i]={a,b};
  for(int j=0;j<2;j++){
   int v=j?seed[i].b:seed[i].a;
   consumers[v<32?v:seed[v-32].root].emplace_back(i,j);
  }
  products[b/4-4][b%4].push_back(i);
 }
 for(auto& row:products){
  for(auto& col:row)sort(col.begin(),col.end());
  sort(row,row+4);
  for(int j=0;j<3;j++)panels.emplace_back(row[j],row[j+1]);
 }
 vector<Op> ops;
 using Key=pair<int,int>;
 array<int,N> pr,pos,birth,end,weight,degree;
 array<vector<int>,N> kids;
 array<int,N> order;
 array<bool,N> live;
 priority_queue<Result> pool[20];
 set<vector<int>> present;
 long total=0;
 for(int q=0;q<trials;q++){
  auto output=outs;
#include "packets.inc"
  int m=ops.size();
  live.fill(false);
  vector<int> stack(output.begin(),output.end());
  while(!stack.empty()){
   int v=stack.back();stack.pop_back();
   if(live[v])continue;
   live[v]=true;
   if(v>=32)for(int s:{ops[v-32].a,ops[v-32].b})if(s>=0)stack.push_back(s);
  }
  priority_queue<Key,vector<Key>,greater<Key>> ready;
  degree.fill(0);
  for(int i=0;i<m;i++)kids[i].clear();
  for(int i=0;i<m;i++)if(live[i+32]){
   for(int s:{ops[i].a,ops[i].b})if(s>=32){
    kids[s-32].push_back(i);degree[i]++;
   }
   if(degree[i]==0)ready.emplace(pr[i],i);
  }
  int z=0;
  birth.fill(0);end.fill(0);weight.fill(0);
  while(!ready.empty()){
   int i=ready.top().second;ready.pop();
   order[z++]=i;birth[i+32]=z;
   for(int s:{ops[i].a,ops[i].b})if(s>=0){end[s]=z;weight[s]++;}
   for(int t:kids[i])if(--degree[t]==0)ready.emplace(pr[t],t);
  }
  for(int v:output){end[v]=z+1;weight[v]++;}
  bool valid=true;
  for(int v=0;v<m+32;v++)if(weight[v]&&end[v]<=birth[v])valid=false;
  for(int i=0;i<m;i++)if(live[i+32]&&birth[i+32]==0)valid=false;
  if(!valid)continue;
  if((birth[x+32]==x+1 && birth[y+32]==y+1) && !(tree&&route))continue;
  total++;
  mode+=5*(roots[x].second/4-4);
  int rank=0;
  // Align each price vector twice, by operation position and by unchanged event.
  for(auto& p:dual){
   for(int alignment=0;alignment<2;alignment++){
    Row prefix[N+1]{};
    for(int g=0;g<=z;g++){
     int ix=g?order[g-1]+1:0;
     const auto &r=p[min(n,alignment?ix:g)];
     for(int t=0;t<T;t++)prefix[g+1][t]=prefix[g][t]+(alignment&&ix>n?0:r[t]);
    }
    int lb=0;
    for(int t=0;t<T-1;t++)lb-=(2*t+1)*prefix[z+1][t];
    for(int v=0;v<m+32;v++)if(weight[v]){
     int val=1<<29;
     for(int t=0;t<T;t++)
      val=min(val,weight[v]*(t+1)*256+prefix[end[v]][t]-prefix[birth[v]][t]);
     lb+=val;
    }
    rank=max(rank,lb);
   }
   if(pool[mode].size()>=size_t(keep)&&rank>pool[mode].top().rank)break;
  }
  if(pool[mode].size()>=size_t(keep)&&rank>pool[mode].top().rank)continue;
  vector<int> s;
  for(int j=0;j<z;j++){
   auto o=ops[order[j]];
   s.push_back(order[j]);s.push_back(o.a);s.push_back(o.b);
  }
  s.insert(s.end(),output.begin(),output.end());
  if(!present.insert(s).second)continue;
  if(pool[mode].size()>=size_t(keep)){
   present.erase(pool[mode].top().serial);pool[mode].pop();
  }
  pool[mode].push({rank,move(s)});
 }
 cerr<<"valid proposals="<<total<<"\n";
 for(int k=0;k<20;k++)while(!pool[k].empty()){
  auto& t=pool[k].top();
  cout<<k<<" "<<t.rank;
  for(int v:t.serial)cout<<" "<<v;
  cout<<"\n";pool[k].pop();
 }
}
