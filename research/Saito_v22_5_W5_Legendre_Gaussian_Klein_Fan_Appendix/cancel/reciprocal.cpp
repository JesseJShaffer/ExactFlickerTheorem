// Group every eligible odd long owner period by its head divisor d.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <limits>
#include <vector>
using U = std::uint64_t;
using I = __int128_t;
constexpr I unit=I(1)<<80;
struct Group {
    U n,upper,z,dmax;
    std::vector<U> head,owners;
    std::vector<I> prefix{0};
    I low[2]={},high[2]={};
    U count[2]={},groups=0;
    explicit Group(U N):n(N),upper(N*N+2*N),z(0) {
        while((z+1)*(z+1)*(z+1)<=upper)++z;
        for(U p=3;p<=n;p+=2){
            bool prime=true;
            for(U q=3;q<=p/q;q+=2)if(p%q==0){prime=false;break;}
            if(prime){if(p<=z)head.push_back(p);else owners.push_back(p);}
        }
        for(U p:owners)prefix.push_back(prefix.back()+unit/p);
        dmax=owners.empty()?0:upper/owners.front();
    }
    void add(U d,std::size_t next,unsigned neg){
        auto lo=std::upper_bound(owners.begin(),owners.end(),2*n/d)-owners.begin();
        auto hi=std::upper_bound(owners.begin(),owners.end(),upper/d)-owners.begin();
        if(hi>lo){
            ++groups;U terms=hi-lo;count[neg]+=terms;
            I a=prefix[hi]-prefix[lo];
            low[neg]+=a/d;high[neg]+=(a+terms+d-1)/d;
        }
        for(auto i=next;i<head.size();++i){
            U h=head[i];if(dmax/d<h)break;
            add(d*h,i+1,neg^1);
        }
    }
};
void put(I a){assert(a>=0);if(a>=10)put(a/10);std::cout<<int(a%10);}
int main(int argc,char**argv){
    for(int i=1;i<argc;++i){
        U n=std::stoull(argv[i]);assert(n>=2&&n<=250000);Group g(n);
        if(g.dmax)g.add(1,0,0);
        std::cout<<n<<' '<<g.z<<' '<<g.groups<<' '<<g.count[0]<<' '<<g.count[1];
        for(unsigned s:{0u,1u}){std::cout<<' ';put(g.low[s]);std::cout<<' ';put(g.high[s]);}
        std::cout<<'\n';
    }
}
