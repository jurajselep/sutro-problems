#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>
using namespace std;
constexpr int N=220,T=10;
struct Data{int n,sz,src[N][2],out[16],reads[N]{};};
struct State{array<int,N> order{},tier{},birth{},last{};int occupied[T][N]{};int cost=0,excess=0;};
void rebuild(State& s,const Data& d){
  fill(s.last.begin(),s.last.end(),-1);fill(s.birth.begin(),s.birth.end(),0);
  for(int t=0;t<d.n;++t){int v=s.order[t];s.birth[v]=t+1;for(int a:d.src[v])if(a>=0)s.last[a]=t;}
  for(int v:d.out)s.last[v]=d.n;
  int diff[T][N]{};s.cost=0;s.excess=0;
  for(int v=0;v<d.sz;++v){int k=s.tier[v];++diff[k][s.birth[v]];--diff[k][s.last[v]+1];s.cost+=k*d.reads[v];}
  for(int k=1;k<T;++k){int sum=0;for(int t=0;t<=d.n;++t){sum+=diff[k][t];s.occupied[k][t]=sum;s.excess+=max(0,sum-(2*k-1));}}
}
int move(State&s,const Data& d,int v,int k,bool apply){
    int old=s.tier[v],impact=0,oldcap=2*old-1,newcap=2*k-1;
    for(int t=s.birth[v];t<=s.last[v];++t){
        impact+=(s.occupied[k][t]>=newcap)-(s.occupied[old][t]>oldcap);
        if(apply){--s.occupied[old][t];++s.occupied[k][t];}
    }
    if(apply){s.cost+=(k-old)*d.reads[v];s.tier[v]=k;s.excess+=impact;}
    return impact;
}
int main(int argc,char**argv){
  ifstream f("dag.txt");Data d{};f>>d.n;d.sz=d.n+32;State s;
  iota(s.order.begin(),s.order.begin()+d.n,32);
  for(int i=32;i<d.sz;++i)for(int& a:d.src[i]){f>>a;if(a>=0)++d.reads[a];}
  for(int&v:d.out){f>>v;++d.reads[v];}for(int i=0;i<d.sz;++i)f>>s.tier[i];
  rebuild(s,d);if(s.excess)return 3;
  State champion=s;mt19937 rng(641);long long moves=0;uniform_real_distribution<double> U(0,1);
  auto start=chrono::steady_clock::now();
  auto emit=[&](){ofstream o("final-layout.txt");o<<champion.cost<<"\n";for(int i=0;i<d.n;++i)o<<champion.order[i]<<" ";o<<"\n";for(int i=0;i<d.sz;++i)o<<champion.tier[i]<<" ";o<<"\n";};
  emit();
  while(chrono::duration<double>(chrono::steady_clock::now()-start).count()<atoi(argv[1])){
    if(moves%70000==0)s=champion;
    double phase=(moves%70000)/70000.0,temp=2.1*(1-phase)+0.09;int penalty=3+int(phase*5);
    auto accept=[&](int delta){return delta<=0||U(rng)<exp(-delta/temp);};
    int pick=rng()%100;++moves;
    if(pick<6){
        int i=rng()%(d.n-1),u=s.order[i],v=s.order[i+1];if(d.src[v][0]==u||d.src[v][1]==u)continue;
        auto oldExcess=s.excess;swap(s.order[i],s.order[i+1]);rebuild(s,d);
        if(!accept(penalty*(s.excess-oldExcess))){swap(s.order[i],s.order[i+1]);rebuild(s,d);}
    }else if(pick<24){
        int u=rng()%d.sz,v=rng()%d.sz,k=s.tier[u],j=s.tier[v];if(k==j)continue;
        int old=s.cost+penalty*s.excess;move(s,d,u,j,true);move(s,d,v,k,true);
        if(!accept(s.cost+penalty*s.excess-old)){move(s,d,v,j,true);move(s,d,u,k,true);}
    }else{
        int v=rng()%d.sz,k=s.tier[v]+(rng()%2?1:-1);
        if(k<1||k>8)continue;int change=move(s,d,v,k,false);
        if(accept((k-s.tier[v])*d.reads[v]+penalty*change))move(s,d,v,k,true);
    }
    if(!s.excess&&s.cost<champion.cost){champion=s;emit();}
  }
  double sec=chrono::duration<double>(chrono::steady_clock::now()-start).count();
  cout<<"best "<<champion.cost<<" proposals "<<moves<<" seconds "<<sec<<" proposals_per_second "<<moves/sec<<endl;
}
