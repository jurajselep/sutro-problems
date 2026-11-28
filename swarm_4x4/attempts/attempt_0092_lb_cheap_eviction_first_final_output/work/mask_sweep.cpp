#include <algorithm>
#include <array>
#include <bit>
#include <iostream>
#include <vector>
using namespace std;
int dim[65536][17], need[65536][3];
int main() {
  vector<pair<int,int>> rect;
  for(int a=1;a<16;a++) for(int b=1;b<16;b++){
    int m=0;
    for(int r=0;r<4;r++) if(a>>r&1) m|=b<<(4*r);
    rect.push_back({m,4*(popcount((unsigned)a)+popcount((unsigned)b))});
  }
  array<array<int,3>,17*17> best;
  for(auto& x:best) x.fill(999);
  for(unsigned m=0;m<65536;m++) {
    fill(dim[m]+1,dim[m]+17,64);
    for(auto [r,d]:rect)
      dim[m][popcount(m & (unsigned)r)]=min(dim[m][popcount(m & (unsigned)r)],d);
    for(int z=15;z>0;z--) dim[m][z]=min(dim[m][z],dim[m][z+1]);
    for(int q=0;q<=2;q++){
      need[m][q]=99;
      for(int k=0;k<=4+q;k++)
        need[m][q]=min(need[m][q],max(0,dim[m][max(0,popcount(m)-k)]+k-4-q));
    }
  }
  for(unsigned a=0;a<65536;a+=2){
    unsigned rem=65535^a;
    for(unsigned b=rem;b;b=(b-1)&rem) if((b&1)&&(rem^b)){
      unsigned c=rem^b;
      int i=popcount(a)+1,j=17-popcount(c);
      if(i<2 || j>15) continue;
      auto& bs=best[17*i+j];
      for(unsigned t=c;t;t&=t-1) {
        unsigned cut=t&-t;
        for(int Q=0;Q<=2;Q++)
          for(int q=0;q<=Q;q++)
            for(int bad1=0;bad1<=min(1,q);bad1++)
              for(int bad2=0;bad2<=min(1,Q-q);bad2++)
                bs[Q]=min(bs[Q],max(0,dim[a|(!bad1)][popcount(a)+(!bad1)]-4)
                    +need[b|(bad2?0:cut)][q]+need[c][Q-q]);
      }
    }
  }
  for(int q=0;q<=2;q++){
    vector<array<int,3>> s;
    for(int i=2;i<15;i++) for(int j=i+1;j<=15;j++)s.push_back({best[17*i+j][q],i,j});
    sort(s.rbegin(),s.rend());
    cout<<q;
    for(int j=0;j<10;j++) cout<<" ("<<s[j][0]<<","<<s[j][1]<<","<<s[j][2]<<")";
    cout<<endl;
  }
}
