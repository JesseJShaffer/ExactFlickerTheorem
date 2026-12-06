// Physical RSC factor-product raster on the entire consecutive product block.
// Each p^e pulse contributes one additional p to the struck part of m.
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <limits>
#include <vector>
#include <algorithm>
using U=std::uint64_t;
using Wide=__uint128_t;
constexpr U S=10000000;
struct Tick{U lo=0,hi=0;};
using Bin=std::array<std::array<std::array<std::array<Tick,6>,2>,2>,2>;
struct Pulse{U stride,p,offset;};
U isqrt(U x){U l=0,h=1;while(h<=x/h)h*=2;while(h-l>1){U k=(l+h)/2;if(k<=x/k)l=k;else h=k;}return l;}
U checked(Wide x){assert(x<=std::numeric_limits<U>::max());return U(x);}
struct LogTick{std::int64_t lo=0,hi=0;};
LogTick logs[1025];
constexpr U bitScale=1<<20, tableSlots=1<<16;
std::vector<U> bitFloor;
bool dyadic=false;
Tick price(U q){
  int e=63-__builtin_clzll(q);U unit=U(1)<<e;
  if(dyadic){
     U idx=U((Wide(q)*tableSlots)/unit)-tableSlots;
     return {e*bitScale+bitFloor[idx],e*bitScale+bitFloor[idx+1]+1};
  }
  U idx=U((Wide(q)<<10)/unit);
  Wide rem=(Wide(q)<<10)-Wide(idx)*unit,den=Wide(idx)*unit;
  auto baseLo=e*logs[1024].lo+logs[idx-1024].lo,baseHi=e*logs[1024].hi+logs[idx-1024].hi;
  assert(baseLo>=0 && baseHi>=baseLo);
  return {U(baseLo)+checked(((rem*S/den)*2047)/2048),U(baseHi)+checked((rem*S+den-1)/den)};
}
std::pair<U,U> shear(U x,U anchor,U p){
  U t=x/anchor, r=x-t*anchor;
  U step=anchor/p,drift=anchor-step*p;
  U h=t*drift+r,u=t*step+h/p,rem=h%p;
  assert(Wide(u)*p+rem==x);
  return {u,rem};
}
int main(){
 U first_n,last_n;
 if(!(std::cin>>first_n>>last_n>>dyadic))return 1;
 assert(4<=first_n && first_n<last_n && Wide(last_n)*last_n<std::numeric_limits<U>::max()/2);
 if(dyadic){bitFloor.resize(tableSlots+1);for(auto& v:bitFloor)std::cin>>v;}
 else for(auto& log:logs) std::cin>>log.lo>>log.hi;
 std::vector<U> cutoff(last_n-first_n);
 for(auto &z:cutoff)std::cin>>z;
 U low=first_n*first_n+1,stop=last_n*last_n;
 U max_target=stop-1,prime_bank_max=isqrt(max_target);
 assert(isqrt(max_target)<=prime_bank_max);
 for(auto z:cutoff)assert(z>=prime_bank_max && z>0);
 assert(Wide(2)*last_n*(64*S+8)<std::numeric_limits<U>::max());
 std::vector<bool> hit(prime_bank_max+1);
 std::vector<Pulse> pulses;
 for(U p=2;p<=prime_bank_max;++p)if(!hit[p]){
   for(U j=p*p;j<=prime_bank_max;j+=p)hit[j]=true;
   for(U pe=p;pe<=max_target;){
      U rem=shear(low,2310,pe).second;
      U delta=rem?pe-rem:0;
      if(delta<stop-low)pulses.push_back({pe,p,low+delta});
      if(pe>max_target/p)break;
      pe*=p;
   }
 }
 std::vector<Bin> bins(last_n-first_n);
 std::vector<U> totals(last_n-first_n);
 // Locality keeps small-source running products in cache.
 constexpr U block=131072;
 std::vector<U> struck(block);
 U n=first_n,pronic=n*(n+1),next=(n+1)*(n+1);
 for(U begin=low;begin<stop;begin+=block){
   U length=std::min(block,stop-begin), end=begin+length;
   std::fill_n(struck.begin(),length,1);
   for(auto &v:pulses){
      U k=v.offset;
      for(;k<end;k+=v.stride)struck[k-begin]*=v.p;
      v.offset=k;
   }
   for(U m=begin;m<end;++m){
      if(m==next){++n;pronic=n*(n+1);next=(n+1)*(n+1);continue;}
      U i=n-first_n,j=struck[m-begin];
      if(j<2 || j>max_target/cutoff[i])continue;
      U q=m/j;if(q<=cutoff[i])continue;
      assert(q>prime_bank_max && j*q==m && m!=pronic && q%2==1);
      const auto w=price(q);
      auto &b=bins[i][m>pronic][q%4==3][j>6][j%6];
      b.lo+=w.lo;b.hi+=w.hi;++totals[i];
   }
 }
 for(U i=0;i<bins.size();++i){
     assert(Wide(2*(i+first_n))*64*S<std::numeric_limits<U>::max());
     std::cout<<i+first_n<<' '<<totals[i];
     for(auto &h:bins[i])for(auto &ch:h)for(auto &s:ch)for(auto &v:s)std::cout<<' '<<v.lo<<' '<<v.hi;
     std::cout<<'\n';
 }
}
