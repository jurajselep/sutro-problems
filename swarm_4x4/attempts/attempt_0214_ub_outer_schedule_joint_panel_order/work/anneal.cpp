#include <algorithm>
#include <array>
#include <cmath>
#include <fstream>
#include <iostream>
#include <random>
#include <vector>
using namespace std;
constexpr int N=169,M=137;
using Order=array<int,M>;
using Colors=array<int,N>;
struct Instance {
 int lo,hi,best,mixed;
 array<vector<int>,M> sources;
 array<vector<int>,N> users;
 array<int,N> reads{}, output{}, tag{};
 array<int,32> last{};
 array<int,M> panel{};
 Colors initial;
 Order order;
 bool topo(const Order& order, array<int,M>& pos) const {
  for(int p=0;p<M;++p) pos[order[p]]=p;
  for(int j=lo;j<hi;++j)
   for(int v:sources[j]) if(v>=32&&pos[v-32]>=pos[j]) return false;
  return true;
 }
 bool eligible(const Order& order, const array<int,M>& pos) const {
  int previous=0, switches=0, first=0;
  for(int i=lo;i<hi;++i) {
   int p=panel[order[i]];
   if(!p) continue;
   if(!first) first=p;
   if(previous&&previous!=p) ++switches;
   previous=p;
  }
  if(mixed ? switches<2 : (switches<2&&first!=2)) return false;
  array<int,32> e{};
  for(int v=0;v<N;++v) if(tag[v]>=0)
   for(int j:users[v]) e[tag[v]]=max(e[tag[v]],pos[j]);
  for(int t=0;t<32;++t) if(e[t]<last[t]) return true;
  return false;
 }
 pair<int,int> measure(const array<int,M>& pos,const Colors& color) const {
  int diff[8][M+2]={}, cost=0;
  for(int i=0;i<N;++i) {
   int b=i<32?0:pos[i-32]+1;
   int e=output[i]?M+1:0;
   if(!output[i]) for(int j:users[i]) e=max(e,pos[j]+1);
   int t=color[i];
   ++diff[t][b];
   --diff[t][e];
   cost+=reads[i]*t;
  }
  int exceed=0;
  for(int t=1;t<=7;++t) {
   int active=0;
   for(int s=0;s<=M;++s) {
    active+=diff[t][s];
    exceed+=max(0,active-(2*t-1));
   }
  }
  return {cost,exceed};
 }
};
int main(int argc,char** argv) {
 if(argc!=4) return 2;
 Instance x;
 ifstream in(argv[1]);
 in>>x.lo>>x.hi>>x.best>>x.mixed;
 for(int& p:x.order) in>>p;
 for(int& t:x.initial) in>>t;
 for(int& z:x.last) in>>z;
 for(int i=0;i<N;++i) in>>x.output[i]>>x.tag[i];
 for(int i=0;i<M;++i) {
  int k; in>>x.panel[i]>>k;
  while(k--) {
   int v; in>>v;
   x.sources[i].push_back(v);
   x.users[v].push_back(i);
   ++x.reads[v];
  }
 }
 for(int i=0;i<N;++i) x.reads[i]+=x.output[i];
 if(!in) return 3;
 mt19937 rng(stoul(argv[3]));
 uniform_real_distribution<double> uniform(0.0,1.0);
 Order best_order=x.order;
 Colors best_colors=x.initial;
 long long feasible=0, legal=0;
 for(int cycle=0;cycle<85;++cycle) {
  Order order=best_order;
  Colors colors=best_colors;
  array<int,M> pos;
  if(!x.topo(order,pos)) return 4;
  auto [score,over]=x.measure(pos,colors);
  if(over) return 5;
  for(int step=0;step<55000;++step) {
   auto next_order=order;
   auto next_colors=colors;
   auto positions=pos;
   if(rng()%100<32) {
    int first=x.lo+rng()%(x.hi-x.lo);
    int second=x.lo+rng()%(x.hi-x.lo);
    if(abs(first-second)>8&&rng()%5!=0) continue;
    if(rng()%3==0) swap(next_order[first],next_order[second]);
    else if(first<second) rotate(next_order.begin()+first,next_order.begin()+first+1,next_order.begin()+second+1);
    else if(second<first) rotate(next_order.begin()+second,next_order.begin()+first,next_order.begin()+first+1);
    if(!x.topo(next_order,positions)) continue;
   } else {
    int a=rng()%N;
    if(rng()%3==0) a=32+x.lo+rng()%(x.hi-x.lo);
    if(rng()%3==0) {
     int b=rng()%N;
     swap(next_colors[a],next_colors[b]);
    } else {
     next_colors[a]=clamp(next_colors[a]+(rng()%2?1:-1),1,7);
    }
   }
   auto [new_score,new_over]=x.measure(positions,next_colors);
   ++legal;
   if(new_over==0) {
    ++feasible;
    if(new_score<x.best&&x.eligible(next_order,positions)) {
     x.best=new_score; best_order=next_order; best_colors=next_colors;
     cout<<"BEST "<<x.best<<" cycle "<<cycle<<" step "<<step<<endl;
     ofstream out(argv[2]);
     for(int j:best_order) out<<j<<' ';
     out<<'\n';
     for(int t:best_colors) out<<t<<' ';
     out<<'\n';
     if(x.best<665) return 0;
    }
   }
   double remaining=1.0-step/55000.0;
   double pen=2.4+1.9*(1-remaining);
   double temp=0.19+1.0*remaining;
   double delta=new_score-score+pen*(new_over-over);
   if(delta<=0||uniform(rng)<exp(-delta/temp)) {
    order=next_order; colors=next_colors; pos=positions; score=new_score; over=new_over;
   }
  }
  if(cycle%15==0) cout<<"progress "<<cycle<<" "<<legal<<" "<<feasible<<endl;
 }
 cout<<"DONE "<<legal<<" "<<feasible<<" "<<x.best<<endl;
}
