// Source-only geometry for a Tail-9 linear program.
// The trial operands below are v, or candidate source factors less than P^2.
// The shell coordinate is constructed from its factors and never tested for primality.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <limits>
#include <vector>

using U = std::uint64_t;
using S = std::int64_t;
using Wide = __uint128_t;
#ifdef SAITO_STRETCH
constexpr U C=421, P=431;
constexpr std::array<U,2> cutoffs={120120,120120};
#else
constexpr U C=397, P=401;
constexpr std::array<U,2> cutoffs={30030,60060};
#endif
constexpr U slots=65536, scale=1048576;
constexpr std::array<int, 6> native = {-2,-1,1,2,1,-1};
std::array<U,slots+1> prices;

U floor_root(U x) {
    U r=0;
    for (U bit=U(1)<<31; bit; bit>>=1) {
        U next=r|bit;
        if (next<=x/next) r=next;
    }
    return r;
}
void frame(U m,U source,U cofactor,U anchor=6) {
    U wave=m/anchor,slot=m-anchor*wave;
    U T=wave/source,s=wave-T*source;
    assert(Wide(anchor)*wave+slot==m && Wide(source)*cofactor==m);
    assert(Wide(T)*anchor*source+Wide(s)*anchor+slot==m);
}
std::array<U,2> price(U v) {
    U e=63-__builtin_clzll(v);
    U i=(Wide(v)*slots/(U(1)<<e))-slots;
    return {e*scale+prices[i],prices[i+1]+1-prices[i]};
}
std::vector<U> known_sources(U target) {
    std::array<bool,C+1> occupied{};
    std::vector<U> small;
    // Only source generation by sieving, to the declared bank C.
    for (U p=2;p<=C;++p) if (!occupied[p]) {
        small.push_back(p);
        for (U b=p*p;b<=C;b+=p) occupied[b]=true;
    }
    std::vector<U> result=small;
    for (U candidate=C+2; result.back()<target;candidate+=2) {
        assert(candidate<P*P);
        bool forced=true;
        for (U p:small) {
            if (p*p>candidate) break;
            if (candidate%p==0) {forced=false;break;}
        }
        if (forced) result.push_back(candidate);
    }
    assert(result.back()>=target);
    return result;
}
struct TrialBank {
    std::vector<U> inverse, bound;
    std::array<std::size_t,2> counts{};
    explicit TrialBank(const std::vector<U>& prime) {
        for (auto p:prime) {
            if (p>cutoffs[1]) break;
            if (p==2) continue;
            U x=1;
            for (int k=0;k<6;++k) x*=2-p*x;
            assert(x*p==1);
            inverse.push_back(x);bound.push_back(std::numeric_limits<U>::max()/p);
            for (unsigned k=0;k<2;++k) counts[k]+=p<=cutoffs[k];
        }
    }
    // For odd p, p divides v iff v*p^{-1} mod 2^64 <= floor((2^64-1)/p).
    // These products are deliberately unsigned modular arithmetic.
    bool clear(U v,std::size_t begin,std::size_t end) const {
        for (;begin+32<=end;begin+=32) {
            U hit=0;
            for (unsigned i=0;i<32;++i)
                hit |= U(v*inverse[begin+i]<=bound[begin+i]);
            if (hit) return false;
        }
        for (;begin<end;++begin)
            if (v*inverse[begin]<=bound[begin]) return false;
        return true;
    }
};
struct Cof { S x=0,xp=0,par=0,parp=0;int tag=6;U hits=0; };
struct Series {
    U n,z,w,hi,max_target,bmax,records=0;
    std::array<std::array<U,3>,6> pre{};
    std::vector<Cof> cof;
    Series(U n0,U z0,U w0):n(n0),z(z0),w(w0),hi(n*n+2*n),
        max_target(hi/(w+1)),bmax(max_target/(w+1)),cof(bmax+1) {}
    void add(U i,std::array<U,2> costs) {
        auto& b=pre[i]; ++b[0];b[1]+=costs[0];b[2]+=costs[1];
    }
    void coefficients(const std::vector<U>& prime) {
        const U L=n*n;
        for(U q:prime) {
            if(q<=w) continue;
            if(q>max_target/q) break;
            for(U b=q;b<=max_target/q;++b) {
                U v=q*b;
                if(v<=z) continue;
                U head=L/v,j=head+1;
                if(j<=w || j>hi/v) continue;
                assert(hi/v==j);
                U m=j*v;
                frame(m,q,j*b);frame(m,q,j*b,30);
                assert(L<m&&m<=hi);
                S bit=S(price(v)[0]);S parity=j%2 ? -1:1;
                auto& c=cof[b];++c.hits;c.x+=native[j%6];c.xp+=native[j%6]*bit;
                c.par+=parity;c.parp+=parity*bit;
                if(c.tag==6)c.tag=int(head%6);
                ++records;
            }
        }
        assert(records>0);
    }
    void output(U source_max) const {
        std::cout<<"S "<<n<<" "<<w<<" "<<bmax<<" "<<records<<" "<<max_target<<" "<<source_max<<"\n";
        for(unsigned i=0;i<6;++i){
            std::cout<<"R "<<i; for(U v:pre[i])std::cout<<" "<<v;std::cout<<"\n";
        }
        for(U b=0;b<=bmax;++b) if(cof[b].tag!=6) {
            const auto& a=cof[b];
            std::cout<<"V "<<b<<" "<<a.x<<" "<<a.xp<<" "<<a.par<<" "<<a.parp<<" "<<a.tag<<" "<<a.hits<<"\n";
        }
    }
};
void run(U n,U z) {
    U L=n*n,hi=L+2*n;
    Series small(n,z,cutoffs[0]),large(n,z,cutoffs[1]);
    U root=floor_root(small.max_target);
    auto prime=known_sources(root);
    assert(root<P*P && floor_root(large.max_target)<P*P);
    TrialBank trial(prime);
    std::array<bool,30030> early{}; // finite residue table, factors through 13
    for(U i=0;i<early.size();++i)early[i]=(i%2&&i%3&&i%5&&i%7&&i%11&&i%13);
    for (U j=cutoffs[0]+1;j<=hi/(z+1);++j) {
        U lo=std::max(z+1,L/j+1),end=hi/j+1;
        U phase=lo%early.size();
        for (U v=lo;v<end;++v) {
            bool good=early[phase];
            if(++phase==early.size())phase=0;
            // First five odd source factors were tested by the period table.
            if(!good||!trial.clear(v,5,trial.counts[0]))continue;
            U m=j*v;frame(m,v,j);
            assert(L<m && m<=hi);
            auto costs=price(v);small.add(j%6,costs);
            if(cutoffs[0]!=cutoffs[1] && j>cutoffs[1] && trial.clear(v,trial.counts[0],trial.counts[1]))
                large.add(j%6,costs);
        }
    }
    for(Series* s:{&small,&large}){
        if(s==&large && cutoffs[0]==cutoffs[1])continue;
        s->coefficients(prime);
        auto source=std::lower_bound(prime.begin(),prime.end(),floor_root(s->max_target));
        assert(source!=prime.end());
        s->output(*source);
    }
}
int main(){
    for(auto& p:prices)std::cin>>p;
    U n,z;
    while(std::cin>>n>>z)run(n,z);
}
