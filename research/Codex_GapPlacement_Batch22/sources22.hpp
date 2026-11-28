#pragma once
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <vector>
using U=uint64_t;
using W=__uint128_t;
// The only sieve here produces the prime sources. Consumer domains are separate.
template<class F> void odd_sources(U limit,F visit){
 const U root=std::sqrt((long double)limit)+1;
 std::vector<bool> used(root+1);
 std::vector<unsigned> base;
 for(U p=3;p<=root;p+=2)if(!used[p]){
    base.push_back(p);
    for(U v=p*p;v<=root;v+=2*p)used[v]=true;
 }
 constexpr unsigned B=1<<19;
 std::vector<unsigned char> mark(B);
 std::vector<U> next;for(auto p:base)next.push_back((U(p)*p-3)/2);
 for(U off=0;2*off+3<=limit;off+=B){
    unsigned n=std::min<U>(B,(limit-3)/2+1-off);
    std::fill(mark.begin(),mark.begin()+n,0);
    for(unsigned k=0;k<base.size();++k){
      U idx=next[k]; if(idx>=off+n){if(U(base[k])*base[k]>2*(off+n)+1)break;continue;}
      unsigned j=idx-off,p=base[k];
      for(;j<n;j+=p)mark[j]=1;
      next[k]=off+j;
    }
    for(unsigned j=0;j<n;j++)if(!mark[j])visit(2*(off+j)+3);
 }
}
inline U wide_mod(W x,U p){
    if(x<=UINT64_MAX)return U(x)%p;
    // Our physical coordinates are under 2^80. Reduce the upper limb only for small moduli.
    U hi=x>>64,lo=x;
    if(hi>=p)hi%=p;
#if defined(__x86_64__)
    U quo,rem;
    asm("divq %[p]" : "=&a"(quo),"=&d"(rem):"0"(lo),"1"(hi),[p]"r"(p):"cc");
    return rem;
#else
    return (W(hi)<<64|lo)%p;
#endif
}
inline U first_odd(W lo,U p){U r=wide_mod(lo,p); U d=r?p-r:0;return (d+(d%2)*p)/2;}
