// Proper divisor incidences on the product shell. The remaining large factor
// of the addressed integer is never used, and there is no target prime flag.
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
using Buckets = std::array<std::array<std::array<Range,8>,6>,2>;
struct Shell {
    I n, upper, lower, cutoff, cutoff_tick, max_j, zmin;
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
        n=v;lower=v*v;upper=lower+2*n;cutoff=cut;cutoff_tick=ctk;
        max_j=upper/(cutoff+1);
        const int top=root(upper/2);
        assert(max_j<=top);
        zmin=root(root(cutoff));
        std::vector<bool> comp(top+1,false);primes.clear();
        for(int p=2;p<=top;p++)if(!comp[p]){
            primes.push_back(p);
            if(I(p)*p<=top)for(I u=I(p)*p;u<=top;u+=p)comp[u]=true;
        }
        heads.resize(max_j+1);bins={};
        I z=root(root(upper));
        for(I j=2;j<=max_j+1;++j){
            while(Wide(j)*z*z*z*z>upper)--z;
            if(j<=max_j)heads[j]=z;
            auto &v=bins[j>6][j%6][7];
            const Wide A=Wide(lower)*S,B=Wide(upper)*S;
            v.low+=std::max<I>(0,I(B/j)-std::max<I>(cutoff_tick+1,I((A+j-1)/j)));
            v.high+=std::max<I>(0,I((B+j-1)/j)-std::max<I>(cutoff_tick,I(A/j)));
        }
    }
    static void add(Range &a,Range b,int times=1) {
        a.low+=times*b.low;a.high+=times*b.high;
    }
    void visit(Cell &c,I m,I j,int pos,bool broad){
        if(pos!=c.size) {
            auto &f=c.factors[pos];
            I k=j;
            for(int e=0;e<=f.power;++e){
                f.in_j=e;visit(c,m,k,pos+1,broad);
                if(k>max_j/f.p)break;
                k*=f.p;
            }
            return;
        }
        if(j<2)return;
        I q=m/j;if(q<=cutoff)return;
        int z=heads[j],h=0,square_marks=0,exact_q=0,wheel6=0,wheel30=0;
        for(int i=0;i<c.size;++i){
            const auto &f=c.factors[i];
            const int power=f.power-f.in_j,p=f.p;
            if(!power)continue;
            if(!broad && p<=z)return;
            const I psq=I(p)*p;
            if(psq<=q)++h;
            if(power>=2 && p>z && q/psq>z) {
                ++square_marks;
                if(q/psq!=p){
                    ++exact_q;I b=q/psq;
                    if((z<2 || b%2) && (z<3 || b%3)){++wheel6;if(z<5 || b%5)++wheel30;}
                }
            }
        }
        auto &row=bins[j>6][j%6];
        if(broad){
            if(square_marks){
                const Range w=logq(q);
                add(row[4],w,square_marks);add(row[5],w,wheel6);add(row[6],w,wheel30);
            }
            return;
        }
        // One event contributes on the clear domain; first and pair amounts
        // are strike and collision multiplicities, never a zero-hit test.
        Range w=logq(q);
        add(row[0],w);add(row[1],w,h);add(row[2],w,h*(h-1)/2);
        add(row[3],w,exact_q);
        assert(h<=3 && exact_q<=1);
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
                if(jmin<=max_j)visit(c,first+i,jmin,k,false);
                bool potential=false;
                for(int t=k;t<c.size;++t)if(c.factors[t].power>=2)potential=true;
                if(potential)visit(c,first+i,1,0,true);
            }
        }
        std::cout<<n;
        for(auto& half:bins)for(auto& res:half)for(auto& r:res)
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
