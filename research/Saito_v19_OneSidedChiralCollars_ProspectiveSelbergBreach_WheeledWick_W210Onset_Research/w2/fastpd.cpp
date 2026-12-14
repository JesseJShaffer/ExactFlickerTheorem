// A fixed-grid downward Schur enclosure. Each row loses a diagonal tick per
// rounded entry, so its updated integer matrix is a Loewner lower enclosure.
#include <vector>
#include <cstdint>
#include <iostream>
using I=__int128_t;
int main(){
  int n;
  while(std::cin>>n){
    std::vector<std::vector<int64_t>> a(n,std::vector<int64_t>(n));
    for(int i=0;i<n;i++) for(int j=0;j<=i;j++) std::cin>>a[i][j];
    bool ok=true;
    for(int k=0;k<n;k++){
      int64_t v=a[k][k];if(v<=0){ok=false;break;}
      for(int i=k+1;i<n&&ok;i++)for(int j=k+1;j<=i;j++){
        I numerator=I(a[i][k])*a[j][k];
        I ceil=numerator/v+(numerator%v>0);
        I val=I(a[i][j])-ceil-(i==j?n-k-1:0);
        if(val>INT64_MAX||val<INT64_MIN){ok=false;break;}
        a[i][j]=(int64_t)val;
      }
      if(!ok)break;
    }
    std::cout<<ok<<'\n';
  }
}
