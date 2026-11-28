#include <array>
#include <chrono>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
struct Row{int weight; array<int,16> coord;};
int main(){
  ifstream data("cuts.txt"); vector<vector<Row>> cuts; int n;
  while(data>>n){vector<Row> cut(n);for(auto& r:cut){data>>r.weight;for(auto& a:r.coord)data>>a;}cuts.push_back(cut);}
  long long tested=0,original=0,smaller=0;auto start=chrono::steady_clock::now();
  for(auto &cut:cuts){
    array<long long,16> sum{};for(auto& r:cut)for(int k=0;k<16;++k)sum[k]+=r.weight*r.coord[k];
    bool valid=sum[15]<0;for(int k=0;k<15;++k)valid&=sum[k]==0;
    original+=valid;
    for(auto &r:cut)for(int drop=1;drop<=r.weight;++drop){
      bool contradiction=sum[15]-1LL*drop*r.coord[15]<0;
      for(int k=0;k<15;++k)contradiction&=sum[k]-1LL*drop*r.coord[k]==0;
      smaller+=contradiction;++tested;
    }
  }
  double t=chrono::duration<double>(chrono::steady_clock::now()-start).count();
  cout<<"originals "<<cuts.size()<<" exact "<<original<<" distinct_single_weight_changes "<<tested<<" surviving "<<smaller<<" seconds "<<t<<" screens_per_second "<<tested/t<<"\n";
}
