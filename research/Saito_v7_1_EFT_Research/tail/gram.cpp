// Count the incomplete-frame Gram and the independent proper first-owner debits.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <limits>
#include <vector>
using U=std::uint64_t; using I=std::int64_t; using Wide=__uint128_t;
constexpr int F=10, B=22;
constexpr unsigned periods[4]={6,30,210,2310};
constexpr unsigned heads[4]={3,5,7,11};
struct Stat {I clear=0,live=0; std::array<I,B> debit{}; std::array<I,F> b{}; I gram[F][F]{};};
struct Digits{U wave,slot,cof,rem;};
Digits address(U n,U period,U p){
 const U t=n/period,r=n%period,k=period/p,drift=period%p,carry=t*drift+r;
 const U cof=t*k+carry/p,rem=carry%p;
 assert(Wide(p)*cof+rem==n);
 return {t,r,cof,rem};
}
U root(U n){U a=0,b=1;while(b<=n/b)b*=2;while(b-a>1){U m=(a+b)/2;if(m<=n/m)a=m;else b=m;}return a;}
int feature(unsigned p){if(p<=11)return p==2?0:p==3?1:p==5?2:p==7?3:4;
 return p<=31?5:p<=127?6:p<=509?7:8;}
int main(){
 U n,z;std::cin>>n>>z;assert(n>=4 && z>2039 && (Wide(n)+1)*(Wide(n)+1)<std::numeric_limits<U>::max()/2);
 const U low=n*n,high=low+2*n,whole=2310,max_target=high/7,prime_bank_max=root(max_target);
 assert(root(max_target)<=prime_bank_max && prime_bank_max<=std::numeric_limits<unsigned>::max());
 // Bound the largest column sums, including the higher-digit Gram, by the number of visits.
 unsigned bits=0;for(U m=high;m;m/=2)++bits;
 assert(Wide(2*n+high/(z+1)+1)*(bits+1)*256*256<std::numeric_limits<I>::max());
 // Truth can use more sources than the fixed projection budget. Both share the physical addresses.
 std::vector<unsigned char> struck(prime_bank_max+1);std::vector<unsigned> primes;
 for(U p=2;p<=prime_bank_max;++p)if(!struck[p]){
  primes.push_back(p);for(U m=p*p;m<=prime_bank_max;m+=p)struck[m]=1;
 }
 unsigned units[2310]={};
 for(unsigned s=0;s<4;++s){
   std::vector<bool> cut(whole);for(auto p:primes){if(p>heads[s])break;for(U k=0;k<whole;k+=p)cut[k]=true;}
   for(U k=0;k<whole;++k)if(!cut[k])units[k]|=1u<<s;
 }
 Stat out[4][4][6];
 for(U j=7;j<=high/(z+1);++j){
  U lo=std::max(z,low/j)+1,hi=high/j;
  if(lo>hi)continue;
  int jb=j<=30?0:j<=210?1:j<=2310?2:3,phase=j%6;
  std::vector<std::array<short,F>> features(hi-lo+1);
  std::vector<unsigned char> has_owner(hi-lo+1);
  for(auto p:primes){
   U pp=U(p)*p;
   if(pp>hi && p>2039)break;
   auto a=address(lo,whole,p);U off=a.rem?p-a.rem:0;
   if(p<=2039)for(U k=off;k<=hi-lo;k+=p){
    features[k][feature(p)]++;if(p<=31)features[k][9]--;
   }
   if(p<=31){
    auto sq=address(lo,whole,pp);U pos=sq.rem?pp-sq.rem:0;
    for(U k=pos;k<=hi-lo;k+=pp)features[k][9]+=p;
   }
   if(pp>hi)continue;
   U pos=pp>lo?pp-lo:off;
   for(U k=pos;k<=hi-lo;k+=p)if(!has_owner[k]){
    has_owner[k]=1;unsigned mask=units[(lo+k)%whole];
    for(unsigned s=0;s<4;++s)if(mask>>s&1){
      assert(p>heads[s]);unsigned band=0;U cut=periods[s];
      while(p>cut){cut*=2;++band;}assert(band<B);
      ++out[s][jb][phase].debit[band];
    }
   }
  }
  U slot=lo%whole;
  for(U k=0;k<=hi-lo;++k){
   unsigned mask=units[slot];if(++slot==whole)slot=0;
   if(!mask)continue;
   auto &f=features[k];int active[F],m=0;
   for(int i=0;i<F;++i)if(f[i])active[m++]=i;
   for(int s=0;s<4;++s)if(mask>>s&1){
    auto &t=out[s][jb][phase];++t.clear;if(!has_owner[k])++t.live;
    if(j<=periods[s])continue;
    for(int a=0;a<m;++a){int i=active[a];t.b[i]+=f[i];
     for(int b=a;b<m;++b){int l=active[b];t.gram[i][l]+=I(f[i])*f[l];}}
   }
  }
 }
 for(int s=0;s<4;++s)for(int b=0;b<4;++b)for(int r=0;r<6;++r){
  auto &t=out[s][b][r];I check=t.live;
  std::cout<<s<<' '<<b<<' '<<r<<' '<<t.clear<<' '<<t.live;
  for(auto a:t.debit){std::cout<<' '<<a;check+=a;}assert(check==t.clear);
  for(auto a:t.b)std::cout<<' '<<a;
  for(int i=0;i<F;++i)for(int k=i;k<F;++k)std::cout<<' '<<t.gram[i][k];
  std::cout<<'\n';
 }
}
