// Independent count of physical primes in both complete open pronic halves.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using I=std::int64_t;
using Wide=__int128_t;
I root(I x){I a=0,b=1;while(b<=x/b)b*=2;while(b-a>1){I m=(a+b)/2;if(m<=x/m)a=m;else b=m;}return a;}
int main(){
 I n0,n1;if(!(std::cin>>n0>>n1))return 1;
 assert(n0>=3 && n1>=n0 && Wide(n1+1)*(n1+1)<INT64_MAX);
 I final=(n1+1)*(n1+1)-1,prime_bank_max=root(final);
 assert(root(final)<=prime_bank_max);
 std::vector<int> ps;std::vector<bool> comp(prime_bank_max+1);
 for(I p=3;p<=prime_bank_max;p+=2)if(!comp[p]){
     ps.push_back(p);if(p<=prime_bank_max/p)for(I k=p*p;k<=prime_bank_max;k+=2*p)comp[k]=true;
 }
 constexpr I block=1<<20;
 std::vector<unsigned char> bad(block);
 I n=n0,lo_count=0,hi_count=0;
 for(I first=(n0*n0+1)|1;first<=final;first+=2*block){
     I end=std::min(final,first+2*block-2),size=(end-first)/2+1;
     std::fill(bad.begin(),bad.begin()+size,0);
     for(I p:ps){if(p*p>end)break;
         I k=(first+p-1)/p;if((k&1)==0)++k;
         I off=(std::max(k*p,p*p)-first)/2;
         for(;off<size;off+=p)bad[off]=1;
     }
     for(I k=0;k<size;++k){
         I m=first+2*k;
         if(m>=(n+1)*(n+1)){
             std::cout<<n<<' '<<lo_count<<' '<<hi_count<<'\n';
             ++n;lo_count=hi_count=0;
         }
         if(!bad[k]){
             assert(m>n*n && m!=n*(n+1));
             if(m<n*(n+1))++lo_count;else ++hi_count;
         }
     }
 }
 assert(n==n1);std::cout<<n<<' '<<lo_count<<' '<<hi_count<<'\n';
}
