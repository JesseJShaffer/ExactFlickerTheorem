#include <algorithm>
#include <array>
#include <cstdint>
#include <vector>

using I = std::int64_t;
using U = std::uint32_t;
using B = std::uint8_t;

I first_odd_strike(I lo, I p) {
    I first = std::max(p*p, ((lo+p-1)/p)*p);
    return first + (first%2==0 ? p : 0);
}

extern "C" int legendre_h1(I lo,I hi,I z,I split,I clip_width,I ambient_width,
                           const U* roots,I count,B* alive,I* out) {
    const I n=(hi-lo)/2+1;
    std::vector<B> rough(n,1);
    std::vector<U> a(n), aa(n), b(n), bb(n);
    for(I k=0;k<count;++k) {
        const I p=roots[k];
        if(p==2) continue;
        if(p*p>hi) break;
        const I first=(first_odd_strike(lo,p)-lo)/2;
        if(p<=z) {
            for(I j=first;j<n;j+=p) rough[j]=0;
        } else {
            auto& one=p<=split ? a:b;
            auto& two=p<=split ? aa:bb;
            for(I j=first;j<n;j+=p) if(rough[j]) {
                if(!one[j]) one[j]=p;
                else if(!two[j]) two[j]=p;
                else return 1;
            }
        }
    }
    for(I j=0;j<n;++j) {
        alive[j]=0;
        if(!rough[j]) continue;
        const int A=(a[j]!=0)+(aa[j]!=0);
        const int H=(b[j]!=0)+(bb[j]!=0);
        const int val=(1-A)*(1-H);
        if(val<0 || val>1) return 2;
        alive[j]=val;
        out[0]+=val;
        ++out[1];
        out[2]+=A+H;
        out[3]+=A*H;
        for(U p:{a[j],aa[j]}) if(p) {
            for(U q:{b[j],bb[j]}) if(q) {
                const I m=I(p)*q;
                out[4]+=m<=clip_width;
                out[5]+=m<=ambient_width;
            }
        }
    }
    return 0;
}

// Independent conventional Eratosthenes uses a separately built base and
// removes all proper multiples in explicit contiguous physical segments.
extern "C" I eratosthenes_base(U limit,U* primes) {
    std::vector<B> alive(limit+1,1);
    for(U p=2;I(p)*p<=limit;++p) if(alive[p])
        for(U j=p*p;j<=limit;j+=p) alive[j]=0;
    I count=0;
    for(U i=2;i<=limit;++i) if(alive[i]) primes[count++]=i;
    return count;
}

extern "C" void independent_odd(I lo,I hi,const U* roots,I count,B* alive) {
    const I n=(hi-lo)/2+1;
    std::fill(alive,alive+n,1);
    if(lo==1) alive[0]=0;
    for(I k=1;k<count;++k) {
        const I p=roots[k];
        if(p*p>hi) break;
        I j=((lo+p-1)/p)*p;
        if(j%2==0) j+=p;
        if(j<p*p) j=p*p;
        for(;j<=hi;j+=2*p) alive[(j-lo)/2]=0;
    }
}
