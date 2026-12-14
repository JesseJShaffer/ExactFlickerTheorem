// Optional bounded-integer accelerator. Python supplies certified table entries,
// the integer cutoff per shell, and checks the range of every aggregate.
#include <iostream>
#include <vector>
#include <array>
#include <cstdint>
#include <algorithm>
using I=std::int64_t;
constexpr I S=1000000000;
int main(){
  std::array<I,1025> lo{},hi{};
  for(int i=0;i<=1024;i++) if(!(std::cin>>lo[i]>>hi[i])) return 1;
  int start,last; if(!(std::cin>>start>>last)) return 2;
  std::vector<bool> composite(last+1);
  std::vector<int> primes;
  for(int p=2;p<=last;p++) if(!composite[p]){
    primes.push_back(p);
    if(I(p)*p<=last)for(int i=p*p;i<=last;i+=p) composite[i]=true;
  }
  for(int n=start;n<=last;n++){
    I cutoff; std::cin>>cutoff;
    I L=I(n)*n, U=L+2*n, first=L+1;
    std::vector<I> rem(2*n);
    for(int i=0;i<2*n;i++) rem[i]=first+i;
    for(int p:primes) {
      if(I(p)*p>U)break;
      for(int i=(p-first%p)%p;i<2*n;i+=p)
        while(rem[i]%p==0) rem[i]/=p;
    }
    // half (lower, pronic, upper), head ring, cofactor class, log endpoints.
    I a[3][4][6][2]={}, theta[3][2]={};
    for(int i=0;i<2*n;i++) {
      I q=rem[i]; if(q<=cutoff) continue;
      int exp=63-__builtin_clzll(q);
      I base=I(1)<<exp, mant=(1024*q)/base, r=1024*q%base, den=mant*base;
      // z<1/1024. z-z^2/2 >= z*(1-1/2048).
      I zlo=I((__int128)r*S/den), zhi=I(((__int128)r*S+den-1)/den);
      I l=exp*lo[1024]+lo[mant-1024]+(zlo*2047)/2048;
      I h=exp*hi[1024]+hi[mant-1024]+zhi;
      I m=first+i, j=m/q, P=L+n;
      int half=m<P?0:m==P?1:2;
      if(j==1){theta[half][0]+=l;theta[half][1]+=h;continue;}
      int ring=(j>6)+(j>30)+(j>210);
      a[half][ring][j%6][0]+=l; a[half][ring][j%6][1]+=h;
    }
    std::cout<<n;
    for(auto &h:a)for(auto &k:h)for(auto &r:k)for(I v:r)std::cout<<' '<<v;
    for(auto &h:theta)for(I v:h)std::cout<<' '<<v;
    std::cout<<'\n';
  }
}
