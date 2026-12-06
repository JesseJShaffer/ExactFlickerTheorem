// Independent post-commitment census. No above-C conventional prime sieve.
// Square-cutoff strike sources are verified by division using factors whose
// status is determined by the 397-bank. Every target strike uses a physical m.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <limits>
#include <vector>

using U=std::uint64_t;
using S=std::int64_t;
using Wide=__uint128_t;
#ifdef SAITO_STRETCH
constexpr U C=421, P=431;
constexpr std::array<U,2> cutoffs={120120,120120};
#else
constexpr U C=397, P=401;
constexpr std::array<U,2> cutoffs={30030,60060};
#endif
constexpr U slots=65536, scale=1048576;
constexpr std::array<int,6> native={-2,-1,1,2,1,-1};
std::array<U,slots+1> prices;
std::array<U,2> price(U v){
    U e=63-__builtin_clzll(v),i=Wide(v)*slots/(U(1)<<e)-slots;
    return {e*scale+prices[i],prices[i+1]+1-prices[i]};
}
void address(U m,U source,U cofactor){
    U wave=m/6,r=m%6,T=wave/source,s=wave%source;
    assert(Wide(6)*wave+r==m && Wide(source)*cofactor==m && m%source==0);
    assert(Wide(T)*6*source+Wide(s)*6+r==m);
}
U root(U x){
    U result=0;
    for(U b=U(1)<<31;b;b>>=1){U t=result|b;if(t<=x/t)result=t;}
    return result;
}
bool prime_by_trial(U x,const std::vector<U>& sources) {
    if(x<2)return false;
    for(U p:sources){if(p>x/p)break;if(x%p==0)return false;}
    return true;
}
std::vector<U> source_bank(U required) {
    std::array<bool,C+1> occupied{};std::vector<U> small;
    for(U p=2;p<=C;++p)if(!occupied[p]){
        small.push_back(p);for(U x=p*p;x<=C;x+=p)occupied[x]=true;
    }
    assert(root(required)*2<P*P);
    std::vector<U> basis=small;
    for(U x=C+2;basis.back()<root(required)+2;x+=2)
        if(prime_by_trial(x,small))basis.push_back(x);
    std::vector<U> all=basis;
    for(U x=basis.back()+2;all.back()<required;x+=2)
        if(prime_by_trial(x,basis))all.push_back(x);
    assert(root(all.back())<=basis.back());
    return all;
}
using Measure=std::array<S,5>;
using Cells=std::array<std::array<Measure,3>,3>;
struct Census{
    U n,z,w,L,hi,mt,h,bankmax;
    std::array<std::array<U,3>,6> truth{};
    std::array<Cells,3> owners{};
    Cells kept{};
    std::vector<U> source_owners;
    std::array<std::array<U,3>,3> physical_witness_chirality{};
    std::array<U,3> owner_counts{};
    Census(U n0,U z0,U w0):n(n0),z(z0),w(w0),L(n*n),hi(L+2*n),
        mt(hi/(w+1)),h(mt/(w+1)),bankmax(0){}
    void cell_add(Cells& cells,U m,U j,U v){
        U seam=L+n;
        auto& row=cells[m<seam?0:m==seam?1:2][v%2==0?0:v%4==1?1:2];
        U p=price(v)[0];
        S s=native[j%6],e=j%2?-1:1;
        ++row[0];row[1]+=s;row[2]+=s*S(p);row[3]+=e;row[4]+=e*S(p);
    }
    void kept_add(U m,U j,U v){
        assert(m==j*v);
        if(j<=w||v<=z)return;
        address(m,v,j);cell_add(kept,m,j,v);
        auto& b=truth[j%6];auto p=price(v);++b[0];b[1]+=p[0];b[2]+=p[1];
        U seam=L+n;
        ++physical_witness_chirality[m<seam?0:m==seam?1:2][m%2==0?0:m%4==1?1:2];
    }
    void raw_owner_census(const std::vector<U>& prime){
        auto it=std::lower_bound(prime.begin(),prime.end(),root(mt));
        assert(it!=prime.end());bankmax=*it;
        assert(root(mt)<=bankmax && n*n>w*w*w);
        std::vector<U> first(h+1);
        source_owners.assign(bankmax+1,0);
        for(U b=w+1;b<=h;++b) {
            for(U p:prime){if(p*p>b)break;if(b%p==0){first[b]=p;break;}}
        }
        for(U q:prime){
            if(q<=w)continue;
            if(q*q>mt)break;
            for(U b=q;b<=mt/q;++b) {
                U v=q*b;
                if(v<=z)continue;
                U j=L/v+1;
                if(j<=w||j>hi/v)continue;
                assert(hi/v==j);
                U m=j*v;
                address(m,q,j*b);
                unsigned kind=first[b]==0?2:first[b]<q?0:1;
                if(kind==1)assert(b>=q*q);
                U canonical=(kind==0)?first[b]:q;
                assert(canonical<=q && v%canonical==0);
                ++source_owners[canonical];++owner_counts[kind];
                cell_add(owners[kind],m,j,v);
            }
        }
        assert(owner_counts[1]==0);
    }
    void output()const{
        std::cout<<"S "<<n<<" "<<w<<" "<<h<<" "<<bankmax;
        for(U t:owner_counts)std::cout<<" "<<t;
        std::cout<<"\n";
        for(U p=2;p<source_owners.size();++p)if(source_owners[p])
            std::cout<<"O "<<p<<" "<<source_owners[p]<<"\n";
        for(unsigned j=0;j<6;++j){std::cout<<"R "<<j;for(U s:truth[j])std::cout<<" "<<s;std::cout<<"\n";}
        for(int a=0;a<3;++a)for(int b=0;b<3;++b){
            std::cout<<"H "<<a<<" "<<b<<" "<<physical_witness_chirality[a][b]<<"\n";
            for(int kind=0;kind<4;++kind){
                std::cout<<"Y "<<a<<" "<<b<<" "<<kind;
                for(S s:(kind==3?kept[a][b]:owners[kind][a][b]))std::cout<<" "<<s;
                std::cout<<"\n";
            }
        }
    }
};
void run(U n,U z){
    Census a(n,z,cutoffs[0]),b(n,z,cutoffs[1]);
    auto sources=source_bank(n);
    assert(root(a.hi)==n && n<=sources.back());
    // Strip the physical interval in bounded memory, sharing the independent
    // large-prime truth between the two owner cutoffs.
    constexpr U width=2000000;
    for(U lo=n*n+1;lo<=a.hi;lo+=width){
        U end=std::min(lo+width,a.hi+1);
        std::vector<U> rem(end-lo);
        for(U m=lo;m<end;++m)rem[m-lo]=m;
        for(U p:sources){
            if(p*p>a.hi)break;
            for(U m=((lo+p-1)/p)*p;m<end;m+=p){
                address(m,p,m/p);U& v=rem[m-lo];
                while(v%p==0)v/=p;
            }
        }
        for(U i=0;i<rem.size();++i)if(rem[i]>z){
            U m=lo+i,j=m/rem[i];assert(j*rem[i]==m);
            a.kept_add(m,j,rem[i]);if(cutoffs[0]!=cutoffs[1])b.kept_add(m,j,rem[i]);
        }
    }
    a.raw_owner_census(sources);a.output();
    if(cutoffs[0]!=cutoffs[1]){b.raw_owner_census(sources);b.output();}
}
int main(){
    for(auto& p:prices)std::cin>>p;
    U n,z;while(std::cin>>n>>z)run(n,z);
}
