// Measured proper divisor incidences on the product shell. The native rank
// identity recovers K on each target address without a separate prime oracle.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

using I = std::int64_t;
using Wide = __int128_t;
constexpr I S = 10000000;
constexpr int BLOCK = 32768;
struct Range { I low=0, high=0; };
struct Factor { int p, power, in_j; };
struct Cell {
    std::array<Factor,16> factors{};
    int size=0;
};
// Signed integers are checked at the physical-input and accumulation boundaries.
I narrow(Wide x) {
    assert(x>=-Wide(INT64_MAX) && x<=Wide(INT64_MAX));
    return I(x);
}
using Buckets = std::array<std::array<std::array<Range,6>,2>,3>;
struct Shell {
    I n, upper, lower, cutoff, cutoff_tick, max_j, zmin, pronic;
    std::array<I,1025> lglo{}, lghi{};
    std::vector<int> primes;
    std::vector<int> heads;
    Buckets bins{};
    Range logq(I q) const {
        int e=63-__builtin_clzll(q);
        I unit=I(1)<<e, index=1024*q/unit, rem=1024*q-index*unit;
        I den=index*unit;
        I zlo=I(Wide(rem)*S/den), zhi=I((Wide(rem)*S+den-1)/den);
        return {e*lglo[1024]+lglo[index-1024]+zlo*2047/2048,
                e*lghi[1024]+lghi[index-1024]+zhi};
    }
    static I root(I x) {
        I l=0,h=1;
        while(h<=x/h)h*=2;
        while(h-l>1){I m=(l+h)/2;if(m<=x/m)l=m;else h=m;}
        return l;
    }
    void init(I v, I cut, I ctk){
        assert(v>3 && v<=10000001);
        n=v;lower=narrow(Wide(v)*v);upper=narrow(Wide(lower)+2*n);
        pronic=lower+n;cutoff=cut;cutoff_tick=ctk;
        max_j=upper/(cutoff+1);
        const I max_target=upper/2, prime_bank_max=root(max_target);
        assert(root(max_target)<=prime_bank_max);
        const int top=prime_bank_max;
        assert(max_j<=top);
        zmin=root(root(cutoff));
        std::vector<bool> comp(top+1,false);primes.clear();
        for(int p=2;p<=top;p++)if(!comp[p]){
            primes.push_back(p);
            if(I(p)*p<=top)for(I u=I(p)*p;u<=top;u+=p)comp[u]=true;
        }
        heads.resize(max_j+1);bins={};
        I z=root(root(upper));
        for(I j=2;j<=max_j;++j){
            while(Wide(j)*z*z*z*z>upper)--z;
            heads[j]=z;
        }
    }
    void visit(Cell &c,I m,I j,int pos){
        if(pos!=c.size) {
            auto &f=c.factors[pos];
            I k=j;
            for(int e=0;e<=f.power;++e){
                f.in_j=e;visit(c,m,k,pos+1);
                if(k>max_j/f.p)break;
                k*=f.p;
            }
            return;
        }
        if(j<2)return;
        I q=m/j;if(q<=cutoff)return;
        int z=heads[j],h=0,exact_q=0;
        for(int i=0;i<c.size;++i){
            const auto &f=c.factors[i];
            const int power=f.power-f.in_j,p=f.p;
            if(!power)continue;
            if(p<=z)return;
            const I psq=I(p)*p;
            if(psq<=q)++h;
            if(power>=2 && q/psq>z && q/psq!=p) ++exact_q;
        }
        assert(h<=3 && exact_q<=1);
        // Native fourth-root Exact Species receiver 3K=3M0-3M1+2M2+Q.
        int degree=3-3*h+h*(h-1)+exact_q;
        assert(degree==0 || degree==3);
        auto &row=bins[m<pronic?0:(m==pronic?1:2)][j>6][j%6];
        if (degree) {
            const Range w=logq(q);
            row.low=narrow(Wide(row.low)+w.low);
            row.high=narrow(Wide(row.high)+w.high);
        }
    }
    void run(){
        for(I first=lower+1;first<=upper;first+=BLOCK){
            int length=std::min<I>(BLOCK,upper-first+1);
            std::vector<Cell> cells(length);
            for(int p:primes) {
                I offset=(p-first%p)%p;
                for(I k=offset;k<length;k+=p) {
                    I rem=(first+k)/p;
                    int v=1;while(rem%p==0){++v;rem/=p;}
                    auto &c=cells[k];
                    assert(c.size<int(c.factors.size()));
                    c.factors[c.size++]={p,v,0};
                }
            }
            for(int i=0;i<length;++i){
                auto &c=cells[i];I jmin=1;
                int k=0;while(k<c.size && c.factors[k].p<=zmin) {
                    auto &f=c.factors[k];
                    for(int e=0;e<f.power;++e)jmin*=f.p;
                    f.in_j=f.power;++k;
                }
                if(jmin<=max_j)visit(c,first+i,jmin,k);
            }
        }
        std::cout<<n;
        for(auto& half:bins)for(auto& sides:half)for(auto& r:sides)
            std::cout<<' '<<r.low<<' '<<r.high;
        std::cout<<'\n'<<std::flush;
    }
};
int main(){
    Shell sh;
    for(int i=0;i<=1024;++i)if(!(std::cin>>sh.lglo[i]>>sh.lghi[i]))return 1;
    I n,c,v;
    while(std::cin>>n>>c>>v){sh.init(n,c,v);sh.run();}
}
