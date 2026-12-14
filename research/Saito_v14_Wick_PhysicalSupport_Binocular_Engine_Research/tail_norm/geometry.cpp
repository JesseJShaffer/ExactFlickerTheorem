#include "species.hpp"
// Source-only quotient rows and raw semiprime losses. shell_address is never a divisibility operand.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <limits>
#include <vector>

using U=std::uint64_t;
using Bins=std::array<std::array<U,3>,12>;
constexpr U slots=65536, bit_scale=1048576;
std::array<U,slots+1> book;

U root(U n){
    U v=0;
    for(U b=U(1)<<31;b;b>>=1){auto t=v|b;if(t<=n/t)v=t;}
    return v;
}
void address(U m,U d,U q,U anchor){
    U wave=m/anchor,r=m%anchor,div=wave/d,sl=wave%d;
    assert(anchor*wave+r==d*q && m==d*q);
    assert(div*anchor*d+sl*anchor+r==m);
}
void charge(Bins& counts,U j,U v){
    U e=63-__builtin_clzll(v), ix=((__uint128_t(v)*slots)>>e)-slots;
    auto& a=counts[j%12]; ++a[0];a[1]+=e*bit_scale+book[ix];a[2]+=book[ix+1]-book[ix]+1;
}
std::vector<U> forced_primes(U limit,U C,U P){
    std::vector<bool> composite(C+1);
    std::vector<U> bank;
    for(U p=2;p<=C;++p)if(!composite[p]){
        bank.push_back(p);
        for(U t=p*p;t<=C;t+=p)composite[t]=true;
    }
    std::vector<U> primes=bank;
    for(U p=C+2;primes.back()<limit;p+=2){
        assert(p<P*P);
        bool free=true;
        for(U s:bank){if(s*s>p)break;if(p%s==0){free=false;break;}}
        if(free)primes.push_back(p);
    }
    assert(std::binary_search(primes.begin(),primes.end(),P));
    return primes;
}
struct Head{
    std::vector<U> inv,limit;
    explicit Head(const std::vector<U>& sources,U w){
        for(U p:sources){
            if(p>w)break;
            if(p<=13)continue;
            U x=1;for(unsigned k=0;k<6;++k)x*=2-p*x;
            assert(x*p==1);
            inv.push_back(x);limit.push_back(std::numeric_limits<U>::max()/p);
        }
    }
    // Independent odd-source divisibility tests on v, grouped for vector instructions.
    bool clear(U v,std::size_t start,std::size_t end) const {
        while(start+32<=end){
            U any=0;
            for(unsigned i=0;i<32;++i)any |= U(v*inv[start+i]<=limit[start+i]);
            if(any)return false;
            start+=32;
        }
        for(;start<end;++start)if(v*inv[start]<=limit[start])return false;
        return true;
    }
};
struct Bank{
    U w,C,P,h,raw=0,losses=0;
    Bins pre{},loss{}; std::array<U,48> species_counts{};
};
void geometry(U n,U z,U anchor){
    const U L=n*n,Uend=L+2*n;
    std::vector<Bank> banks = anchor==20000000?std::vector<Bank>{{60060,397,401,0},{65536,293,307,0}}:std::vector<Bank>{{120120,421,431,0}};
    const U small=banks.front().w,big=banks.back().w;
    const U commonC=anchor==20000000?293:421,commonP=anchor==20000000?307:431;
    auto sources=forced_primes(root(Uend/(small+1)),commonC,commonP);
    Head head(sources,big);auto split=std::upper_bound(sources.begin(),sources.end(),small)-std::upper_bound(sources.begin(),sources.end(),13);
    std::array<unsigned char,30030> early{};
    for(U i=0;i<early.size();++i)early[i]=i%2&&i%3&&i%5&&i%7&&i%11&&i%13;
    auto kind=species(Uend/(z+1));
    for(U j=small+1;j<=Uend/(z+1);++j){
        U first=std::max(z+1,L/j+1),last=Uend/j;
        U phase=first%30030;
        for(U v=first;v<=last;++v){
            bool good=early[phase];if(++phase==30030)phase=0;
            if(!good||!head.clear(v,0,split))continue;
            U m=j*v;assert(m>L&&m<=Uend);address(m,v,j,small);charge(banks.front().pre,j,v);++banks.front().species_counts[12*kind[j]+j%12];
            if(banks.size()>1&&j>big&&head.clear(v,split,head.inv.size())){charge(banks.back().pre,j,v);++banks.back().species_counts[12*kind[j]+j%12];}
        }
    }
    for(auto& b:banks){
        const U vmax=Uend/(b.w+1);b.h=vmax/(b.w+1);
        assert(b.h<b.P*b.P&&root(vmax)<=sources.back() && n*n>b.w*b.w*b.w);
        // The complete b-mask uses no striking prime above the declared C.
        std::vector<unsigned char> composite(b.h+1);
        for(U p:sources){if(p>b.C)break;
            for(U t=p*p;t<=b.h;t+=p)composite[t]=1;}
        for(U q:sources){
            if(q<=b.w)continue;
            if(q*q>vmax)break;
            for(U t=q;t<=vmax/q;++t){
                U v=q*t;if(v<=z)continue;
                U j=L/v+1;if(j<=b.w||j>Uend/v)continue;
                assert(j==Uend/v);address(j*v,q,j*t,b.w);
                ++b.raw;
                if(!composite[t]){++b.losses;charge(b.loss,j,v);assert(b.species_counts[12*kind[j]+j%12]);--b.species_counts[12*kind[j]+j%12];}
            }
        }
        std::cout<<n<<" "<<b.w<<" "<<b.C<<" "<<b.P<<" "<<b.h<<" "<<b.raw<<" "<<b.losses<<" "<<sources.back();
        for(unsigned i=0;i<12;++i)for(unsigned j=0;j<3;++j){
            assert(b.pre[i][j]>=b.loss[i][j]);std::cout<<" "<<b.pre[i][j]<<" "<<b.loss[i][j];
        }
        for(auto x:b.species_counts)std::cout<<" "<<x;
        std::cout<<"\n";
    }
}
int main(){
    for(auto& x:book)std::cin>>x;
    U n,z,anchor;std::cin>>n>>z>>anchor;geometry(n,z,anchor);
}
