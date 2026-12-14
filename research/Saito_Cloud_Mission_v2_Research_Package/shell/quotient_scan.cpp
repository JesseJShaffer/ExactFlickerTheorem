// Compile with c++ -O3 -std=c++17. Prints exact count and log bounds per true quotient interval.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using I = std::int64_t;
using Wide = __int128_t;
constexpr I tick = 1000000000;
struct Bounds { I lo=0,hi=0; };
I up(I x,I y) { return (x+y-1)/y; }
Bounds log_ratio(I a,I b) {
    I u=a-b, v=a+b, l=tick*u/v, h=up(tick*u,v), lo=0,hi=0;
    for(I k=1;k<=31;k+=2) {
        lo+=2*l/k; hi+=up(2*h,k);
        l=l*u*u/(v*v); h=up(h*u*u,v*v);
    }
    return {lo,hi+1}; // tail <= 2*(1/3)^33/(33*(1-1/9)) < 1/tick
}
std::array<Bounds,1025> logs;
Bounds integer_log(I q) {
    int e=63-__builtin_clzll(static_cast<unsigned long long>(q));
    I two=I(1)<<e, a=q*1024/two, num=q*1024-a*two, den=a*two;
    I flo=static_cast<I>(static_cast<Wide>(num)*tick/den);
    // 0 <= num/den < 1/1024.  t-t²/2 <= log(1+t) <= t.
    return {e*logs[1024].lo+logs[a-1024].lo+flo-up(tick,2*1024*1024),
            e*logs[1024].hi+logs[a-1024].hi+flo+1};
}
I root(I x) {
    I r=static_cast<I>(std::sqrt(static_cast<long double>(x)));
    while((r+1)*(r+1)<=x) ++r;
    while(r*r>x) --r;
    return r;
}
std::vector<int> primes(I n) {
    std::vector<char> sieve(n+1,1);
    std::vector<int> p;
    for(I j=2;j<=n;++j) if(sieve[j]) {
        p.push_back(static_cast<int>(j));
        for(I v=j*j;v<=n;v+=j) sieve[v]=0;
    }
    return p;
}
struct Summary {
    I c47=0,c97=0,singles=0,pairs=0,triples=0,quads=0,count=0;
    Bounds raw;
};
void rows(I n,I T,const std::vector<int>& ps) {
    I L=n*n,P=L+n,U=P+n;
    std::vector<I> observed;
    for(I j=2;j<=U/(T+1);++j) {
        I lo=std::max(T,L/j)+1, hi=U/j;
        if(lo>hi) continue;
        std::vector<int> depth(hi-lo+1);
        for(I p:ps) {
            if(p*p>hi) break;
            for(I q=std::max(p*p,up(lo,p)*p); q<=hi; q+=p) {
                int &h=depth[q-lo];
                if(p<=47) h=-2;
                else if(p<=97 && h!=-2) h=-1;
                else if(p>97 && h>=0) ++h;
            }
        }
        for(int k=0;k<2;++k) {
            I first=k?std::max(lo,P/j+1):lo;
            I last=k?hi:std::min(hi,P/j);
            Summary s;
            for(I q=first;q<=last;++q) {
                int h=depth[q-lo];
                if(h==-2) continue;
                ++s.c47;
                if(h==-1) continue;
                ++s.c97; s.singles+=h; s.pairs+=h*(h-1)/2;
                s.triples+=h*(h-1)*(h-2)/6; s.quads+=h*(h-1)*(h-2)*(h-3)/24;
                if(h==0) {
                    Bounds b=integer_log(q);
                    s.raw.lo+=b.lo; s.raw.hi+=b.hi; ++s.count;
                    observed.push_back(q*j);
                }
            }
            auto low=integer_log(std::max<I>(first,2)), high=integer_log(std::max<I>(last,2));
            std::cout<<j<<' '<<k<<' '<<s.c47<<' '<<s.c97<<' '<<s.singles<<' '<<s.pairs<<' '
                     <<s.triples<<' '<<s.quads<<' '<<s.count<<' '<<s.raw.lo<<' '<<s.raw.hi<<' '<<low.lo<<' '<<high.hi<<'\n';
        }
    }
    // Independent, m-first check of the complete set of composite physical addresses.
    std::vector<I> rem(2*n);
    for(I i=0;i<2*n;++i) rem[i]=L+1+i;
    for(I p:ps) {
        for(I m=up(L+1,p)*p;m<=U;m+=p) {
            I &r=rem[m-L-1];
            while(r%p==0) r/=p;
        }
    }
    std::vector<I> physical;
    for(I i=0;i<2*n;++i) if(rem[i]>T && rem[i]!=L+1+i) physical.push_back(L+1+i);
    std::sort(observed.begin(),observed.end());
    assert(observed==physical);
}
int main(int argc,char**argv) {
    if(argc!=3) return 1;
    I n=std::atoll(argv[1]), T=std::atoll(argv[2]);
    assert(n>=1000 && n<=250000 && T>=2*n);
    for(int a=0;a<=1024;++a) logs[a]=log_ratio(1024+a,1024);
    rows(n,T,primes(root(n*n+2*n)));
}
