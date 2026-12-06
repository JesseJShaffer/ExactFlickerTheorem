#pragma once
#include <cassert>
#include <cstdint>
using U=std::uint64_t;
using Wide=__uint128_t;
struct Address {U T,s,r,cof,rem;};
inline Address locate(U x,U p,U A,U K){
    assert(A&&K&&p);
    const U t=x/A,r=x%A,T=t/K,s=t%K,cof=x/p,rem=x%p;
    assert(Wide(p)*cof+rem==x);
    assert(Wide(t)*A+r==x);
    assert(Wide(T)*A*K+Wide(s)*A+r==x);
    return {T,s,r,cof,rem};
}
inline U iroot(U n){
    U a=0,b=U(1)<<32;
    while(b-a>1){U m=a+(b-a)/2;if(m<=n/m)a=m;else b=m;}
    return a;
}
