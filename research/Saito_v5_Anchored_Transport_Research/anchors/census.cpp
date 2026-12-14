// Fixed-threshold credit by physical factorization; independent of the target transport census.
#include <algorithm>
#include <array>
#include <limits>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <vector>
using U = std::uint64_t;
using I = std::int64_t;
using Wide = __uint128_t;
constexpr U tick = 100000000;
struct Bound { I lo=0, hi=0; };
std::array<Bound,1025> logs;
Bound logarithm(U x) {
    unsigned e = 63-__builtin_clzll(x);
    U base=U(1)<<e;
    U mant=U(Wide(x)*1024/base);
    U rem=U(Wide(x)*1024%base);
    Wide den=Wide(mant)*base;
    U t=U(Wide(rem)*tick/den);
    I lo=e*logs[1024].lo+logs[mant-1024].lo+t*2047/2048;
    I hi=e*logs[1024].hi+logs[mant-1024].hi+U((Wide(rem)*tick+den-1)/den);
    return {lo,hi};
}
I checked(__int128 value) {
    if(value<std::numeric_limits<I>::min() || value>std::numeric_limits<I>::max())
        throw std::overflow_error("log-weight accumulation");
    return I(value);
}
void append(Bound& sum, Bound z, int k=1) {
    sum.lo=checked(__int128(sum.lo)+__int128(k)*(k>=0?z.lo:z.hi));
    sum.hi=checked(__int128(sum.hi)+__int128(k)*(k>=0?z.hi:z.lo));
}
void shell(U N,U late,bool threshold_only) {
    // This executable is a bounded accelerator with a checked size contract.
    if(N>160000000 || N<2 || late<N) throw std::runtime_error("unsupported input");
    U last=N*(N+2),start=N*N+1;
    std::vector<bool> sieve(N+1,true);
    std::vector<unsigned> primes;
    for(U p=2;p<=N;++p) if(sieve[p]){
        primes.push_back(p);
        for(U j=p*p;j<=N;j+=p)sieve[j]=false;
    }
    Bound b6, missed;
    std::map<U,Bound> bins;
    U triples=0;
    const U block_size=std::max<U>(262144,N/12);
    for(U left=start;left<=last;left+=block_size) {
        U right=std::min(left+block_size-1,last), length=right-left+1;
        U first_six=(left+5)/6*6;
        std::vector<U> residual(length);
        std::vector<std::vector<U>> factors(length/6+1);
        for(U i=0;i<length;++i) residual[i]=left+i;
        for(U p:primes){
            for(U m=(left+p-1)/p*p;m<=right;m+=p){
                U& v=residual[m-left]; while(v%p==0)v/=p;
                if(m%6==0 && Wide(p)*p*p*p>late)
                    factors[(m-first_six)/6].push_back(p);
            }
        }
        for(U i=0;i<length;++i){
            U m=left+i, top=residual[i];
            if(top>late && top<m){
                U j=m/top;
                int weight=-(1-2*int(j%2==0))*(1-3*int(j%3==0));
                append(b6,logarithm(top),weight);
            }
            if(m%6)continue;
            auto& ps=factors[(m-first_six)/6];
            if(top>1)ps.push_back(top);
            for(size_t u=0;u<ps.size();++u)
            for(size_t v=u+1;v<ps.size();++v)
            for(size_t w=v+1;w<ps.size();++w){
                U a=ps[u], q=a*ps[v]*ps[w], j=m/q;
                if(j%6 || q<=late)continue;
                Wide onset=Wide(j)*a*a*a*a;
                if(onset<=last)continue;
                U cut=U((onset+last-1)/last);
                if(threshold_only) {
                    if(cut>16)append(missed,logarithm(q));
                } else append(bins[cut],logarithm(q));
                ++triples;
            }
        }
    }
    if(threshold_only) {
        std::cout<<N<<" "<<checked(__int128(b6.lo)-6*__int128(missed.hi))<<" "<<checked(__int128(b6.hi)-6*__int128(missed.lo))<<std::endl;
        return;
    }
    std::cout<<N<<" "<<b6.lo<<" "<<b6.hi<<" "<<triples<<" "<<bins.size()<<"\n";
    for(auto const& [cut,m]:bins)std::cout<<cut<<" "<<m.lo<<" "<<m.hi<<"\n";
}
int main(int argc,char**){
    for(auto& b:logs) if(!(std::cin>>b.lo>>b.hi))return 1;
    U n,late;
    while(std::cin>>n>>late)shell(n,late,argc>1);
}
