// Additive prime-address raster; the moment sums use directed GMP integers.
#include <cassert>
#include <cstdint>
#include <limits>
#include <iostream>
#include <gmpxx.h>
#include <vector>
#include <array>
#include <string>
#include <algorithm>
using N=uint64_t;
const mpz_class S=mpz_class(1)<<96;
const int ds[]={163,427,1007,1483,2683,4027,5923};
const int ha[]={1,1,2,1,3,1}, hb[]={4,3,5,2,4,1};
mpz_class floorprod(const mpz_class&a,const mpz_class&b){return (a*b)>>96;}
mpz_class ceiling(const mpz_class&a,const mpz_class&b){mpz_class c; mpz_cdiv_q(c.get_mpz_t(),a.get_mpz_t(),b.get_mpz_t());return c;}
mpz_class ceilprod(const mpz_class&a,const mpz_class&b){return (a*b+S-1)>>96;}
N isqrt(N n){N r=0,step=1;while(step<=n/step)step+=step;while(step){N v=r+step;if(v<=n/v)r=v;step/=2;}return r;}
N product(N a,N b){N c=0;while(b){if(b&1)c+=a;b>>=1;if(b)a+=a;}return c;}
struct I{mpz_class lo,hi;};
std::vector<I> table(1025);
I logarithm(N n){
 int e=63-__builtin_clzll(n); N unit=N(1)<<e;
 N k=1024*n/unit, den=k*unit, num=1024*n-den;
 I base{table[k-1024].lo+e*table[1024].lo,table[k-1024].hi+e*table[1024].hi};
 if(!num)return base;
 mpz_class u=(S*num)/den,v=ceiling(S*num,den);
 mpz_class low=u,high=v;
 for(int i=1;i<=10;i++){
   if(i%2){base.lo+=low/i;base.hi+=ceiling(high,i);}
   else{base.lo-=ceiling(high,i);base.hi-=low/i;}
   low=floorprod(low,u); high=ceilprod(high,v);
 }
 base.hi+=ceiling(high,11);return base;
}
I mom[6][7][18][8];N cnt[6]={};
int main(){
 std::ios::sync_with_stdio(false);
 N tops[6];for(auto &x:tops)std::cin>>x;for(auto&t:table)std::cin>>t.lo>>t.hi;
 N max_target=tops[5],prime_bank_max=max_target;
 assert(isqrt(max_target)<=prime_bank_max);
 // Address products in logarithm use at most 2048 * max_target; moments use GMP.
 assert((__uint128_t(2048)*max_target) <= std::numeric_limits<N>::max());
 std::vector<unsigned char>strike(prime_bank_max+1,0);
 for(N p=2,sq=4;sq<=prime_bank_max;sq+=p+p+1,p++)
    if(!strike[p])for(N j=sq;j<=prime_bank_max;j+=p)strike[j]=1;
 std::array<std::vector<int>,7>chars;
 for(int d=0;d<7;d++){
    int D=ds[d];chars[d].assign(D,1);int remaining=D;
    for(int factor=2;factor<=D;factor++){
      if(remaining%factor)continue;
      remaining/=factor;assert(remaining%factor!=0);
      std::vector<int> local(factor,-1);local[0]=0;
      int square=1;
      for(int i=1;i<factor;i++){
        local[square]=1;square=(square+i+i+1)%factor;
      }
      for(int j=0;j<D;j++)chars[d][j]*=local[j%factor];
    }
    assert(remaining==1);
 }
 for(N p=2;p<=max_target;p++){
   if(strike[p])continue;
   auto lp=logarithm(p);
   for(N n=p,k=1;;k++){
      mpz_class r=(S*S)/n;mpz_sqrt(r.get_mpz_t(),r.get_mpz_t());
      I wt{floorprod(lp.lo,r),ceilprod(lp.hi,r+1)};
      for(int b=0;b<6;b++)if(n<=tops[b]){
        cnt[b]++;mpz_class l=lp.lo*(k*hb[b])/ha[b],u=ceiling(lp.hi*(k*hb[b]),ha[b]);
        mpz_class limb=l>>96,other=u>>96;assert(limb==other);int idx=limb.get_si();
        assert(idx<18);l-=limb*S;u-=limb*S;
        auto t=wt;
        int signs[7];for(int d=0;d<7;d++){signs[d]=chars[d][p%ds[d]];if(!(k&1))signs[d]=signs[d]*signs[d];}
        for(int i=0;i<8;i++){
           for(int d=0;d<7;d++){auto &m=mom[b][d][idx][i];
              if(signs[d]==1){m.lo+=t.lo;m.hi+=t.hi;}
              if(signs[d]==-1){m.lo-=t.hi;m.hi-=t.lo;}}
           t={floorprod(t.lo,l),ceilprod(t.hi,u)};
        }
      }
      if(n>max_target/p)break;
      n=product(n,p);
   }
 }
 for(int b=0;b<6;b++){std::cout<<b<<' '<<cnt[b]<<'\n';for(auto &dd:mom[b])for(auto &s:dd){for(auto &m:s)std::cout<<m.lo<<' '<<m.hi<<' ';std::cout<<'\n';}}
}
