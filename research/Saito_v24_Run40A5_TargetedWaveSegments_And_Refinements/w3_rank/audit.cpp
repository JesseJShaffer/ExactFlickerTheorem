#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <vector>
using U=std::uint64_t;
U isq(U n){U l=0,r=1;while(r*r<=n)r*=2;while(l+1<r){U m=(l+r)/2;if(m*m<=n)l=m;else r=m;}return l;}
int main(int argc,char**argv){
  std::set<U> shells;
  for(U n=2;n<=4096;++n)shells.insert(n);
  for(int i=1;i<argc;++i)shells.insert(std::stoull(argv[i]));
  const U limit=*shells.rbegin();std::vector<U> ps;
  for(U p=2;p<=limit;++p){bool ok=true;for(U q:ps){if(q*q>p)break;if(p%q==0){ok=false;break;}}if(ok)ps.push_back(p);}
  for(U n:shells){
    std::set<U> addresses;
    for(int j=0;j<=8;++j){
      auto z=std::int64_t(n)-j;U a=std::abs(z),l=n*n,u=(n+1)*(n+1);
      if(a*a>=u)continue;
      for(U k=1+(a*a>l?0:isq(l-a*a));k*k+a*a<u;++k)
        if((k+a)%2 && std::gcd(k,a)==1)addresses.insert(a*a+k*k);
    }
    std::array<U,20> h{};
    std::map<std::pair<U,U>,std::array<U,3>> mask;
    for(U m:addresses){
      std::vector<U> factors;U rem=m;
      for(U p:ps){if(p*p>rem)break;if(rem%p==0){while(rem%p==0)rem/=p;factors.push_back(p);}}
      if(rem>1)factors.push_back(rem);
      std::vector<U> proper;
      for(U p:factors){if(p%4!=1)throw std::logic_error("inert");if(p*p<=m)proper.push_back(p);}
      if(proper.size()>9)throw std::logic_error("product cap");
      ++h[(m%12==1?0:10)+proper.size()];
      for(U i=0;i<proper.size();++i){
        auto &v=mask[{(m-n*n-1)/64,proper[i]}];
        v[0]+=(i==0?21:i==5?1:i==8?35:0);v[1]+=(i==0);v[2]+=(i==8);
      }
    }
    U returned=0,excess=0,nonzero=0,falseUnits=0;
    for(const auto &kv:mask){auto v=kv.second;
      falseUnits+=v[0]/21-v[1];v[0]-=35*v[2];if(v[0]/21!=v[1])throw std::logic_error("masked owner debit");
      returned+=v[0]/21;excess+=v[0]%21;nonzero+=(v[0]%21!=0);}
    if(addresses.size()-returned!=h[0]+h[10])throw std::logic_error("masked sum");
    std::cout<<n;for(U v:h)std::cout<<","<<v;
    std::cout<<","<<mask.size()<<","<<excess<<","<<nonzero<<","<<falseUnits<<"\n";
  }
}
