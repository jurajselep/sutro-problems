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
 vector<pair<int,int>> pairs;
 for(int c=0;c<16;c++) for(int d=c+1;d<16;d++){
  int overlap=0;
  for(int x:add[c])for(int y:add[d])
    if(seed[x].mask!=15&&seed[y].mask!=15)
      overlap+=max(0,min(baseEnd[x+32],baseEnd[y+32])-max(x,y)-1);
  for(int x:prod[c])for(int y:prod[d])
    if(abs(x-y)<=6 && min(baseEnd[x+32],baseEnd[y+32])>max(x,y)+1) overlap+=2;
  for(int k=0;k<1+min(40,overlap)/4;k++)pairs.emplace_back(c,d);
 }
 vector<Op> ops;
 using Key=pair<int,int>;
 array<int,N> pr,pos,birth,end,weight,degree;
 array<vector<int>,N> kids;
 array<int,N> order;
 array<bool,N> live;
 priority_queue<Result> pool[5];
 set<vector<int>> present;
 long total=0;
 for(int q=0;q<trials;q++){
  auto [c,d]=pairs[ri(pairs.size())];
  int x=prod[c][ri(4)],y=prod[d][ri(4)];
  int mode=ri(5);
  if(abs(x-y)>int(mode==4?30:15))continue;
  if(mode==4 && min(x,y)<70)continue;
  ops=seed;
  ops.reserve(N);
  for(int j=0;j<n;j++)pr[j]=j*32;
  if(ri(3)==0) swap(pr[x],pr[y]);
  else {
   int range=mode==4?12:5;
   pr[x]+=32*(int(ri(2*range+1))-range)+int(ri(15))-7;
   pr[y]+=32*(int(ri(2*range+1))-range)+int(ri(15))-7;
  }
  bool tree=false, route=false;
  for(int cell:{c,d}){
   bool change=mode<=1||ri(3)==0;
   vector<int> terms=prod[cell];
   for(int j=0;j<3;j++){
    int z=add[cell][j];
    if(change){
     int u=ri(terms.size());
     int a=terms[u];terms.erase(terms.begin()+u);
     int v=ri(terms.size());
     int b=terms[v];terms.erase(terms.begin()+v);
     tree|=(min(a,b)+32!=min(ops[z].a,ops[z].b)||max(a,b)+32!=max(ops[z].a,ops[z].b));
     ops[z].a=a+32;ops[z].b=b+32;
     pr[z]=max(pr[a],pr[b])+1+int(ri(4))*32;
     terms.push_back(z);
    } else if(ri(2)==0){
     int a=ops[z].a-32,b=ops[z].b-32;
     pr[z]=max(pr[a],pr[b])+1+int(ri(3))*32;
    }
   }
  }
  if(mode>=1){
   for(int j:{x,y}){
    int& s=ri(2)?ops[j].a:ops[j].b;
    int r=s<32?s:ops[s-32].root;
    if(r<0)continue;
    vector<int> alts{r};
    for(int v:copies)if(ops[v].root==r)alts.push_back(v+32);
    if(mode<=2){
     int alt=alts[ri(alts.size())];
     if(s!=alt){s=alt;route=true;}
     if(s>=32 && ri(2)==0)pr[s-32]=pr[j]-1;
    }else if(ops.size()<N-32){
     int id=ops.size();
     ops.push_back({s,-1,-1,0,r});
     pr[id]=pr[j]-1;
     s=id+32;
     for(int t=0;t<n;t++){
      if(t==j||ops[t].cell<0||ops[t].mask&(ops[t].mask-1))continue;
      int gap=pr[t]-pr[j];
      if(gap<0||gap>32*(mode==4?32:10)||ri(3)==0)continue;
      for(int* p:{&ops[t].a,&ops[t].b})if(*p==ops[id].a)*p=id+32;
     }
     route=true;
    }
   }
  }
  if(!route&&!tree)continue;
  if(max(pr[x],pr[y])==max(x,y)*32 && min(pr[x],pr[y])==min(x,y)*32 && pr[x]<pr[y]==(x<y))continue;
  int m=ops.size();
  live.fill(false);
  vector<int> stack(outs.begin(),outs.end());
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
  for(int v:outs){end[v]=z+1;weight[v]++;}
  bool valid=true;
  for(int v=0;v<m+32;v++)if(weight[v]&&end[v]<=birth[v])valid=false;
  for(int i=0;i<m;i++)if(live[i+32]&&birth[i+32]==0)valid=false;
  if(!valid)continue;
  if((birth[x+32]==x+1 && birth[y+32]==y+1) && !(tree&&route))continue;
  total++;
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
  if(!present.insert(s).second)continue;
  if(pool[mode].size()>=size_t(keep)){
   present.erase(pool[mode].top().serial);pool[mode].pop();
  }
  pool[mode].push({rank,move(s)});
 }
 cerr<<"valid proposals="<<total<<"\n";
 for(int k=0;k<5;k++)while(!pool[k].empty()){
  auto& t=pool[k].top();
  cout<<k<<" "<<t.rank;
  for(int v:t.serial)cout<<" "<<v;
  cout<<"\n";pool[k].pop();
 }
}
