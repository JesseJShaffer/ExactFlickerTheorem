// Check downward grid Gram matrices by Schur complements. Eigenvectors only propose
// integer directions proving strict negativity against an upward grid enclosure.
#include <iostream>
#include <vector>
#include <cstdint>
#include <cmath>
#include <algorithm>
using I=__int128_t;
using L=int64_t;
struct Item {std::vector<std::vector<L>> a;};
int main(){
  std::ios::sync_with_stdio(false);std::cin.tie(nullptr);
  int count;std::cin>>count;std::vector<Item> mats(count);
  for(auto& m:mats){int n;std::cin>>n;m.a.assign(n,std::vector<L>(n));for(int i=0;i<n;i++)for(int j=0;j<=i;j++){std::cin>>m.a[i][j];m.a[j][i]=m.a[i][j];}}
  int nr;std::cin>>nr;
  for(int read=0;read<nr;read++){
    int h,n;std::cin>>h>>n;std::vector<int>s(n);for(auto&i:s)std::cin>>i;const auto& source=mats[h].a;
    std::vector<std::vector<L>> a(n,std::vector<L>(n));
    for(int i=0;i<n;i++)for(int j=0;j<=i;j++)a[i][j]=source[s[i]][s[j]]-(i==j?n:0);
    bool ok=true;
    for(int k=0;ok&&k<n;k++){
      L v=a[k][k];if(v<=0){ok=false;break;}
      for(int i=k+1;i<n&&ok;i++)for(int j=k+1;j<=i;j++){
        I num=I(a[i][k])*a[j][k],val=I(a[i][j])-num/v-(num%v>0)-(i==j?n-k-1:0);
        if(val>INT64_MAX||val<INT64_MIN){ok=false;break;}a[i][j]=(L)val;
      }
    }
    if(ok){std::cout<<1<<'\n';continue;}
    // An indefinite leading principal pivot supplies a cheap quadratic witness.
    std::vector<std::vector<long double>> z(n,std::vector<long double>(n));
    for(int i=0;i<n;i++)for(int j=0;j<=i;j++)z[i][j]=source[s[i]][s[j]];
    bool neg=false;
    for(int k=0;k<n;k++){
      long double piv=z[k][k];
      if(piv<=0){
        std::vector<long double>v(n);v[k]=1;
        for(int j=k-1;j>=0;j--)for(int i=j+1;i<=k;i++)v[j]-=z[i][j]*v[i];
        long double top=1;for(auto t:v)top=std::max(top,std::abs(t));
        std::vector<L> vi(n);for(int i=0;i<=k;i++)vi[i]=llround(v[i]/top*(1L<<23));
        I charge=0;
        for(int i=0;i<=k;i++)for(int j=0;j<=k;j++)charge+=I(vi[i])*vi[j]*(source[s[i]][s[j]]+(i==j?n:0));
        neg=charge<0;break;
      }
      for(int i=k+1;i<n;i++)for(int j=k+1;j<=i;j++)z[i][j]-=z[i][k]*z[j][k]/piv;
      for(int i=k+1;i<n;i++)z[i][k]/=piv;
    }
    std::cout<<(neg?-1:0)<<'\n';
  }
}
