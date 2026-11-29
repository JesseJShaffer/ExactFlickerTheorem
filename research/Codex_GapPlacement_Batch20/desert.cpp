#include <cstdint>
#include <vector>
#include <algorithm>
// Emit every D=3 mod 8 with inert odd primes through cutoff, in integer blocks.
extern "C" int deserts(int64_t lo,int64_t hi,int cutoff,int64_t* out,int cap){
 int used=0;std::vector<std::vector<bool>> inert;std::vector<int> ps;
 for(int p=3;p<=cutoff;p+=2){
  bool prime=true;for(int q:ps)if(p%q==0)prime=false;
  if(!prime)continue;ps.push_back(p);std::vector<bool>a(p,true);a[0]=false;
  for(int j=1;j<p;j++)a[(p-j*j%p)%p]=false;
  inert.push_back(a);
 }
 for(int64_t d=lo+(3-lo%8+8)%8;d<=hi;d+=8){
   bool pass=true;for(size_t i=0;i<ps.size();i++)if(!inert[i][d%ps[i]]){pass=false;break;}
   if(pass){if(used>=cap)return -1;out[used++]=d;}
 }
 return used;
}
