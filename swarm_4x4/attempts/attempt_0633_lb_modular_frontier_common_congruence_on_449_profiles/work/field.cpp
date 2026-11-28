#include <algorithm>
#include <cstdint>
#include <vector>
using namespace std;
// Return a divisor for which the equations have an incompatible zero row.
extern "C" int obstruct(const int64_t *src,int rows,int cols,int p,int modulus) {
  vector<int> a(rows*cols);
  for(int i=0;i<rows*cols;++i) a[i]=(src[i]%modulus+modulus)%modulus;
  int first=0,factor=1;
  for(int m=modulus;m>1;m/=p,factor*=p){
    for(int col=0;col<cols-1 && first<rows;++col){
      int pivot=first;
      while(pivot<rows && a[pivot*cols+col]%p==0) ++pivot;
      if(pivot==rows) continue;
      if(pivot!=first)for(int j=0;j<cols;++j)swap(a[pivot*cols+j],a[first*cols+j]);
      const int *base=a.data()+first*cols;
      int inv=1;while(inv*base[col]%m!=1)++inv;
      vector<int> used;
      for(int j=0;j<cols;++j)if(base[j])used.push_back(j);
      for(int r=first+1;r<rows;++r){
        int *row=a.data()+r*cols;
        if(!row[col])continue;
        int t=(m-row[col]*inv%m)%m;
        for(int j:used)row[j]=(row[j]+t*base[j])%m;
      }
      ++first;
    }
    for(int r=first;r<rows;++r){
      int *row=a.data()+r*cols;
      if(row[cols-1]%p)return factor*p;
      for(int j=0;j<cols;++j)row[j]/=p;
    }
  }
  return 0;
}
