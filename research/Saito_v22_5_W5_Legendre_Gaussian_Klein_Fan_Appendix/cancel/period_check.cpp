// Independently group reciprocal sums by medium prime p. Generate d by a sieve.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using U=std::uint64_t;
using I=__int128_t;
const I S=I(1)<<80;
struct Snapshot { I ticks[2]={}; U counts[2]={}; };
void put(I a){assert(a>=0);if(a>=10)put(a/10);std::cout<<int(a%10);}
void check(U n){
    U width=2*n, upper=n*n+width,z=0;
    while((z+1)*(z+1)*(z+1)<=upper)++z;
    auto prime=[](U x){if(x<2)return false;for(U q=2;q<=x/q;++q)if(x%q==0)return false;return true;};
    std::vector<U> owners,events{0};
    for(U p=z+1;p<=n;++p)if(p%2&&prime(p)){
        owners.push_back(p);events.push_back(width/p);events.push_back(upper/p);
    }
    std::sort(events.begin(),events.end());events.erase(std::unique(events.begin(),events.end()),events.end());
    const U D=events.back();std::vector<bool> composite(D+1,false);
    std::vector<std::int8_t> sign(D+1,1);
    for(U q=3;q<=D;q+=2)if(!composite[q]){
        if(q<=D/q)for(U h=q*q;h<=D;h+=2*q)composite[h]=true;
        if(q>z){for(U h=q;h<=D;h+=2*q)sign[h]=0;}
        else {
            for(U h=q;h<=D;h+=2*q)sign[h]=-sign[h];
            if(q<=D/q)for(U h=q*q;h<=D;h+=2*q*q)sign[h]=0;
        }
    }
    Snapshot running;U d=1;std::vector<Snapshot> store;
    for(U t:events){
        for(;d<=t;d+=2)if(sign[d]){unsigned s=sign[d]<0;running.ticks[s]+=S/d;++running.counts[s];}
        store.push_back(running);
    }
    auto get=[&](U t)->const Snapshot&{
        auto i=std::lower_bound(events.begin(),events.end(),t)-events.begin();assert(events[i]==t);return store[i];
    };
    I low[2]={},high[2]={};U count[2]={};
    for(U p:owners){
        const auto& a=get(width/p);const auto& b=get(upper/p);
        for(unsigned s:{0u,1u}){
            U k=b.counts[s]-a.counts[s];I v=b.ticks[s]-a.ticks[s];
            count[s]+=k;low[s]+=v/p;high[s]+=(v+k+p-1)/p;
        }
    }
    std::cout<<n<<' '<<count[0]<<' '<<count[1];for(unsigned s:{0u,1u}){std::cout<<' ';put(low[s]);std::cout<<' ';put(high[s]);}std::cout<<'\n';
}
int main(int argc,char**argv){for(int i=1;i<argc;++i){U n=std::stoull(argv[i]);assert(2<=n&&n<=250000);check(n);}}
