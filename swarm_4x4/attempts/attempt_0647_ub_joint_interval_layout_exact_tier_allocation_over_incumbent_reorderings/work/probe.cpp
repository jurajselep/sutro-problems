#include <algorithm>
#include <array>
#include <chrono>
#include <deque>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <set>
#include <vector>
using namespace std;
struct Edge{int v,back,cap,cost;};
struct Network{
  vector<vector<Edge>> adj;
  explicit Network(int n):adj(n){}
  void edge(int u,int v,int cap,int cost){auto i=adj[u].size(),j=adj[v].size();adj[u].push_back({v,(int)j,cap,cost});adj[v].push_back({u,(int)i,0,-cost});}
  int augment(){
    int n=adj.size(),sink=n-1;vector<int> dist(n,99999),pv(n),pe(n);vector<bool> in(n);deque<int> q{0};dist[0]=0;in[0]=true;
    while(!q.empty()){int u=q.front();q.pop_front();in[u]=false;
      for(int i=0;i<(int)adj[u].size();++i){auto a=adj[u][i];if(!a.cap||dist[u]+a.cost>=dist[a.v])continue;
        dist[a.v]=dist[u]+a.cost;pv[a.v]=u;pe[a.v]=i;if(!in[a.v]){if(!q.empty()&&dist[a.v]<dist[q.front()])q.push_front(a.v);else q.push_back(a.v);in[a.v]=true;}
      }
    }
    for(int v=sink;v;v=pv[v]){auto &e=adj[pv[v]][pe[v]];--e.cap;++adj[v][e.back].cap;}
    return -dist[sink];
  }
};
struct Model{int n;vector<array<int,2>> src;vector<int> out,reads;};
int bound(const Model&m,const vector<int>&order){
  const int n=m.n,size=n+32;vector<int> birth(size),last(size,-1);
  for(int i=0;i<n;++i){int v=order[i];birth[v]=i+1;for(int a:m.src[v-32])if(a>=0)last[a]=i;}
  for(int a:m.out)last[a]=n;
  Network flow(n+2);for(int t=0;t<=n;++t)flow.edge(t,t+1,80,0);
  int all=0;for(int i=0;i<size;++i){if(m.reads[i])flow.edge(birth[i],last[i]+1,1,-m.reads[i]);all+=m.reads[i];}
  int covered=0,lb=all,tier=1;
  for(int cap=1;cap<=64;++cap){int gain=flow.augment();covered+=gain;
    if(cap==tier*tier){lb+=all-covered;++tier;}
    if(covered==all||gain==0)break;
  }
  return lb;
}
int main(int argc,char**argv){
  string prefix=argc>2?argv[2]:"dag";ifstream f(prefix+".txt");Model m;f>>m.n;m.src.resize(m.n);m.out.resize(16);m.reads.resize(m.n+32);
  for(auto& ab:m.src)for(int& a:ab){f>>a;if(a>=0)++m.reads[a];}
  for(int& a:m.out){f>>a;++m.reads[a];}
  vector<int> base(m.n);iota(base.begin(),base.end(),32);auto current=base;mt19937 rng(argc>3?atoi(argv[3]):647);
  set<vector<int>> seen;set<pair<int,vector<int>>> top;auto start=chrono::steady_clock::now();
  int initial=bound(m,base),cost=initial,best=initial;long long under=0;
  vector<pair<int,vector<int>>> reservoir;mt19937 sample(172647);
  while(chrono::duration<double>(chrono::steady_clock::now()-start).count()<atoi(argv[1])){
    if(seen.size()%85==0 && !top.empty()){auto it=top.begin();advance(it,rng()%min(12ul,top.size()));current=it->second;cost=it->first;}
    auto candidate=current;
    for(int step=0,steps=1+rng()%8;step<steps;++step){
      int i=rng()%m.n,dir=rng()%2?1:-1,len=1+rng()%13;
      for(int j=0;j<len && i+dir>=0&&i+dir<m.n;++j){int x=candidate[min(i,i+dir)],y=candidate[max(i,i+dir)];
        if(m.src[y-32][0]==x||m.src[y-32][1]==x)break;swap(candidate[i],candidate[i+dir]);i+=dir;}
    }
    if(!seen.insert(candidate).second)continue;
    int c=bound(m,candidate);if(c<664){++under;
      if(reservoir.size()<512)reservoir.push_back({c,candidate});
      else{uniform_int_distribution<long long> pick(0,under-1);auto j=pick(sample);if(j<512)reservoir[j]={c,candidate};}
    }
    if(c<=cost||rng()%25==0){current=candidate;cost=c;}
    if(top.size()<65||c<=top.rbegin()->first){top.insert({c,candidate});if(top.size()>65)top.erase(prev(top.end()));}
    if(c<best){best=c;cout<<"bound "<<best<<" after "<<seen.size()<<endl;}
  }
  ofstream os(argc>2?prefix+"-top.txt":"top.txt");for(auto&[c,order]:top){os<<c;for(int v:order)os<<" "<<v;os<<"\n";}
  if(argc>4){ofstream sampleOut(argv[4]);for(auto&[c,ord]:reservoir){sampleOut<<c;for(auto x:ord)sampleOut<<" "<<x;sampleOut<<"\n";}}
  double elapsed=chrono::duration<double>(chrono::steady_clock::now()-start).count();cout<<"control "<<initial<<" best "<<best<<" distinct "<<seen.size()<<" below664 "<<under<<" seconds "<<elapsed<<" per_second "<<seen.size()/elapsed<<endl;
}
