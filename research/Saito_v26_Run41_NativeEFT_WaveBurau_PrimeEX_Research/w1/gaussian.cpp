// Primitive odd Gaussian sites on nine N-j rails, clipped to the actual pronic window.
// Their divisor bank consists of primes 1 mod 4: gcd(b,k)=1 and q|b^2+k^2 imply a root of -1.
// Trial divides every candidate through the full native square cutoff N, using exact reciprocals.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <vector>
using U=uint64_t;using Wide=unsigned __int128;using I=uint32_t;
struct Prime{U inverse;I p;};
U root(U n){if(n==0)return 0;U r=U(1)<<((65-__builtin_clzll(n))/2);for(;;){U y=(r+n/r)/2;if(y>=r)return r;r=y;}}
int main(int argc,char**argv){
 if(argc!=3)return 2;
 I last=std::strtoul(argv[1],nullptr,10);assert(last>=2&&last<=1000000);
 std::vector<Prime> bank;std::vector<bool> composite(last+1);
 for(I p=2;p<=last;++p)if(!composite[p]){if(p%4==1)bank.push_back({UINT64_MAX/p+1,p});if(p<=last/p)for(I m=p*p;m<=last;m+=p)composite[m]=true;}
 std::vector<std::array<I,2>> rows(last-1);
 #pragma omp parallel for num_threads(2) schedule(dynamic,128)
 for(I n=2;n<=last;++n){
  U c=U(n)*(n+1),h=2*root(n),a=std::max(U(n)*n+1,c-h),w=std::min(U(2*n),2*h+1);
  std::vector<U> sites;
  for(I j=0;j<=8;++j){U b=j>n?j-n:n-j,s=b*b;
   if(s>=a+w)continue;
   U lo=a>s?root(a-s-1)+1:1,hi=root(a+w-1-s);
   for(U k=lo;k<=hi;++k)if((b+k)%2&&std::gcd(b,k)==1)sites.push_back(s+k*k);
  }
  std::sort(sites.begin(),sites.end());sites.erase(std::unique(sites.begin(),sites.end()),sites.end());
  I live=0;
  for(U x:sites){
   assert(a<=x&&x<a+w&&x%4==1);bool prime=true;
   for(auto src:bank){if(src.p>n)break;U u=Wide(x)*src.inverse>>64;if(x==u*src.p){prime=false;break;}}
   live+=prime;
  }
  rows[n-2]={I(sites.size()),live};
 }
 FILE*f=std::fopen(argv[2],"wb");assert(f);assert(std::fwrite(rows.data(),sizeof(rows[0]),rows.size(),f)==rows.size());return std::fclose(f);
}
