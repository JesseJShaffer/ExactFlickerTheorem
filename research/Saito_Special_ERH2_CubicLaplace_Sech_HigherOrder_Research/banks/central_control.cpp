// Native interval receiver independent of the Python integer-sqrt and Euler table.
#include <algorithm>
#include <cassert>
#include <cmath>
#include <iostream>
#include <cstdint>
#include <vector>
using u=uint64_t;
using w=__uint128_t;
using iw=__int128_t;
constexpr int bits=47;
constexpr u S=u(1)<<bits;
int chi(u n,u m){
 int s=1;n%=m;
 while(n){while(n%2==0){n/=2;if(m%8==3||m%8==5)s=-s;}if(n%4==3&&m%4==3)s=-s;std::swap(n,m);n%=m;}
 return m==1?s:0;
}
u price(u n){
 const w target=w(S)*S;
 u y=u(static_cast<long double>(S)/sqrtl(static_cast<long double>(n)));
 while(w(y)*y*n>target)--y;while(w(y+1)*(y+1)*n<=target)++y;
 assert(w(y)*y*n<=target && w(y+1)*(y+1)*n>target);return y;
}
int main(){
 u d,k;
 while(std::cin>>d>>k){
  std::vector<int> c(d);int a=0,bot=0,top=0;
  for(u i=1;i<=d;i++){c[i%d]=chi(i,d);a+=c[i%d];bot=std::min(a,bot);top=std::max(a,top);}
  assert(a==0);iw low=0,high=0;
  for(u n=1;n<=d*k;n++){
   int v=c[n%d];if(!v)continue;u z=price(n);
   if(v==1){low+=z;high+=z+1;}else{low-=z+1;high-=z;}
  }
  low+=iw(bot)*(price(d*k)+1);high+=iw(top)*(price(d*k)+1);
  assert(low>=INT64_MIN && high<=INT64_MAX);
  std::cout<<d<<" "<<bot<<" "<<top<<" "<<int64_t(low)<<" "<<int64_t(high)<<"\n";
 }
}
