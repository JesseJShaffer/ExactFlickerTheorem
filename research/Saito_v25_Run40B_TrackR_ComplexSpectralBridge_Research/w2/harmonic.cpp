// Square-cutoff segmented primality; one 96-bit directed reciprocal per split prime.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
using U=std::uint64_t;
using Wide=__uint128_t;
using Bins=std::array<Wide,4>;
constexpr Wide scale=Wide(1)<<96;
std::string dec(Wide x) {
    if (!x) return "0";
    std::string s;
    while(x) { s+=char('0'+x%10);x/=10; }
    std::reverse(s.begin(),s.end());return s;
}
U root(U n) {
    U a=0,b=1;
    while(b<=n/b) b*=2;
    while(b-a>1) { U m=(a+b)/2;if(m<=n/m)a=m;else b=m; }
    return a;
}
std::vector<U> primes(U n) {
    std::vector<char> live(n+1,1);std::vector<U> out;
    for(U i=2;i<=n;++i) if(live[i]) {
        out.push_back(i);
        if(i<=n/i) for(U k=i*i;k<=n;k+=i) live[k]=0;
    }
    return out;
}
int jac(U a,U n) {
    int s=1;
    while(a) {
        while(!(a&1)) {a>>=1;if(n%8==3||n%8==5)s=-s;}
        if(a%4==3&&n%4==3)s=-s;
        std::swap(a,n);a%=n;
    }
    return n==1?s:0;
}
std::vector<signed char> character(int disc) {
    U D=std::abs(disc);
    std::vector<signed char> c(D);
    if(disc==-4||disc==12) {
        for(U a=1;a<D;a+=2) {
            int z=(a%4==1?1:-1);
            c[a]=disc==-4 ? z : z*(a%3==1?1:a%3==2?-1:0);
        }
    } else {
        assert(disc<0&&D%4==3);
        for(U a=0;a<D;++a)c[a]=jac(a,D);
    }
    // Independent factor-by-factor quadratic residue table (including composite D).
    if(D%2) {
        std::vector<signed char> alt(D,1);U rem=D;
        for(U p=2;p<=rem;++p) if(rem%p==0) {
            rem/=p;assert(rem%p);
            std::vector<int> squares(p,-1);squares[0]=0;
            for(U a=1;a<=p/2;++a) squares[(a*a)%p]=1;
            for(U a=0;a<D;++a)alt[a]*=squares[a%p];
        }
        assert(alt==c);
    }
    return c;
}
int main(int argc,char** argv) {
    assert(argc>=4);
    int disc=std::stoi(argv[1]);U D=std::abs(disc), lo=std::stoull(argv[2]);
    std::vector<U> cuts;for(int i=3;i<argc;++i)cuts.push_back(std::stoull(argv[i]));
    assert(std::is_sorted(cuts.begin(),cuts.end())&&cuts.front()>lo&&lo>=9);
    auto ps=primes(root(cuts.back())); auto c=character(disc);
    std::array<U,4> counts{}; Bins low{}; U np=0,n0=0,nminus=0;
    for(U cut:cuts) {
        for(U first=(lo+1)|1;first<=cut;) {
            U last=std::min(cut,first+2*(U(1)<<18)-2);
            std::vector<char> live((last-first)/2+1,1);
            for(U p:ps) {
                if(p==2)continue;
                if(p*p>last)break;
                U m=std::max(p*p,(first+p-1)/p*p);
                if(!(m&1))m+=p;
                for(U k=(m-first)/2;k<live.size();k+=p) live[k]=0;
            }
            for(U i=0;i<live.size();++i) if(live[i]) {
                U p=first+2*i;++np;int chi=c[p%D];
                if(chi==0) {++n0;continue;} if(chi<0) {++nminus;continue;}
                unsigned rail=(p%12)/3; // residues 1,5,7,11 correspond to 0,1,2,3
                ++counts[rail];low[rail]+=scale/p;
            }
            first+=2*live.size();
        }
        lo=cut;assert(np==n0+nminus+std::accumulate(counts.begin(),counts.end(),U(0)));
        std::cout<<cut<<" "<<np<<" "<<n0<<" "<<nminus;
        for(int j=0;j<4;++j)std::cout<<" "<<counts[j]<<" "<<dec(low[j]);
        std::cout<<"\n";
    }
}
