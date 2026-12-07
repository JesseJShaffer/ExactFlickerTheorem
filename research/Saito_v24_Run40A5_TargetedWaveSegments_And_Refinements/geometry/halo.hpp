// Directed log2 interval and exact floor(sqrt(n)*log2(n)) on the mission grid.
#pragma once
#include <algorithm>
#include <cstdint>
#include <stdexcept>
#include <utility>
namespace halo {
using U=std::uint64_t;using Z=unsigned __int128;
constexpr U S=U(1)<<46;
inline U up(Z a,U b){return (a+b-1)/b;}
inline std::pair<U,U> lnrat(U a,U b){
    U t=(Z(a)*S)/b,T=up(Z(a)*S,b);
    U xx=Z(t)*t/S,XX=up(Z(T)*T,S);
    U p=t,P=T,low=0,high=0;
    for(unsigned j=0;j<19;++j){
        low+=p/(2*j+1);high+=up(P,2*j+1);
        p=Z(p)*xx/S;P=up(Z(P)*XX,S);
    }
    // ratio of successive remaining terms < 1/9; 2 is a valid tail multiplier.
    return {2*low,2*(high+up(2*P,39))};
}
inline U root_scaled(U n,U logq){
    U lo=0,hi=65536;
    Z goal=Z(n)*logq*logq;
    while(hi-lo>1){U mid=(hi+lo)/2;Z x=Z(mid)*S;if(x*x<=goal)lo=mid;else hi=mid;}
    return lo;
}
inline U halfwidth(U n){
    if(n<2 || n>2000000)throw std::range_error("logarithmic halo domain");
    U k=63-__builtin_clzll(n),base=U(1)<<k;
    if(n==base)return root_scaled(n,k*S);
    static const auto ln2=lnrat(1,3);
    auto a=lnrat(n-base,n+base);
    U lo=k*S+Z(a.first)*S/ln2.second,hi=k*S+up(Z(a.second)*S,ln2.first);
    U L=root_scaled(n,lo),H=root_scaled(n,hi);
    if(L!=H)throw std::range_error("wider precision needed");
    return L;
}
}
