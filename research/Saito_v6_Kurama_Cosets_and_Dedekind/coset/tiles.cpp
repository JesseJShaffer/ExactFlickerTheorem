// Exact counters on native R36 odd lower-arm window and all its complete tiles.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <limits>
#include <map>
#include <numeric>
#include <stdexcept>
#include <vector>

using I = std::uint64_t;
using W = __uint128_t;
using D = std::uint32_t;
constexpr unsigned bands = 10;
constexpr size_t categories = 4;
I narrow(W x) {
    if (x > std::numeric_limits<I>::max()) throw std::overflow_error("counter");
    return I(x);
}
I root(I v) {
    I lo=0, hi=v+1;
    while(hi-lo>1) {
        I m=lo+(hi-lo)/2;
        if (m<=v/m) lo=m; else hi=m;
    }
    return lo;
}
unsigned band(I x,I unit) {unsigned i=0; while(x>2*unit){++i;unit*=2;}assert(i<bands);return i;}
struct Factor {
    I min, max;
    unsigned hits=0; bool power=false;
};
struct Bank {
    I end, limit;
    std::vector<std::uint16_t> spf;
    std::vector<D> primes;
    explicit Bank(I top):end(top),limit(root(top)),spf(top/2+1,0) {
        assert(limit<=std::numeric_limits<std::uint16_t>::max() && root(end)<=limit);
        primes.push_back(2);
        for(I p=3;p<=limit;p+=2) if(!spf[p/2]) {
            primes.push_back(p);
            for(I n=p*p;n<=end;n+=2*p) if(!spf[n/2]) spf[n/2]=p;
        }
    }
    Factor factor(I u,I z) const {
        assert(u%2 && u<=end && u>z);
        if(!spf[u/2]) return {u,u};
        Factor f{spf[u/2],0};
        while(u>1) {
            I p=spf[u/2]?spf[u/2]:u;
            f.max=p;
            u/=p;
            if(p<=z) {++f.hits; if(u%p==0)f.power=true;}
            while(u%p==0)u/=p;
        }
        assert(f.hits>=1);
        if(f.hits==1&&!f.power)assert(f.max>z);
        return f;
    }
};
struct Row {
    D low=0, clear=0, win=0, ny=0;
    std::array<D,categories> tail{}; // broad, disjoint
    std::array<D,3> native{};        // S_unbal / one powered / multi
    std::array<D,bands> owners{};
};
struct Phase {D ny=0, win=0, train_ny=0, train_win=0;};
struct Rung {
    I A,ps,t0,k,odds,slots;
    std::vector<Row> tiles;
    std::vector<Phase> phases;
    Rung(I width,I p_s,I E,I z):A(width),ps(p_s) {
        t0=(z+1+A-1)/A;
        k=(E/2+1)/A-t0;
        assert(k>=20);
        odds=A/2;
        slots=0;
        for(I r=1;r<A;r+=2)
            if(std::gcd(r,A)==1 && std::gcd((E%A+A-r)%A,A)==1) ++slots;
        I local=A;
        for(I p:{2,3,5,7,11,13,17,19}) if(A%p==0)
            local=local/p*(E%p==0?p-1:p-2);
        assert(slots==local);
        tiles.resize(k); phases.resize(odds);
    }
    void enter(I a,const Factor& f,I y) {
        I t=a/A;
        if(t<t0 || t>=t0+k)return;
        Row& row=tiles[t-t0]; ++row.low;
        if(f.min<=ps)return;
        ++row.clear;
        if(f.hits)++row.tail[(f.hits==1?0:2)+(f.power?1:0)];
        if(f.min<=y)return;
        Phase& ph=phases[a%A/2];
        bool train=t-t0<k/2;
        ++row.ny; ++ph.ny; ph.train_ny+=train;
        if(!f.hits) {++row.win; ++ph.win; ph.train_win+=train;return;}
        unsigned type=f.hits>1?2:f.power?1:0;
        ++row.native[type];
        if(type==0)++row.owners[band(f.min,y)];
    }
    void emit(I E) const {
        std::array<I,4+categories+3+bands> sums{};
        std::array<I,7> tile_mom{};
        using Mix=std::array<I,1+3+bands>;
        std::map<I,Mix> weighted_tiles;
        std::map<I,I> phase_ny;
        std::array<I,7> phase_mom{};
        for(const auto& row:tiles) {
            auto [l,u,w,n,t,nat,owners]=row;
            assert(w+std::accumulate(t.begin(),t.end(),I(0))==u);
            I m=n-w; assert(m==std::accumulate(nat.begin(),nat.end(),I(0)));
            assert(nat[0]==std::accumulate(owners.begin(),owners.end(),I(0)));
            std::array<I,4> main={l,u,w,n};
            for(size_t i=0;i<4;++i)sums[i]+=main[i];
            for(size_t i=0;i<categories;++i)sums[4+i]+=t[i];
            for(size_t i=0;i<3;++i)sums[4+categories+i]+=nat[i];
            for(size_t i=0;i<bands;++i)sums[7+categories+i]+=owners[i];
            std::array<I,7> mom={I(w)*w,I(u)*u,I(u)*w,I(n)*n,I(w)*n,I(l)*l,I(l)*w};
            for(size_t i=0;i<mom.size();++i)tile_mom[i]=narrow(W(tile_mom[i])+mom[i]);
            if(n) {
                auto& stat=weighted_tiles[n];
                stat[0]=narrow(W(stat[0])+W(m)*m);
                for(size_t i=0;i<3;++i)stat[1+i]=narrow(W(stat[1+i])+W(nat[i])*m);
                for(size_t i=0;i<bands;++i)stat[i+4]=narrow(W(stat[i+4])+W(owners[i])*m);
            }
        }
        for(const auto& ph:phases) {
            auto [n,w,nt,wt]=ph;
            if(n)phase_ny[n]=narrow(W(phase_ny[n])+W(w)*w);
            I test=w-wt;
            std::array<I,7> vals={I(w)*w,wt,test,I(wt)*wt,I(wt)*test,n,nt};
            for(size_t i=0;i<vals.size();++i)phase_mom[i]=narrow(W(phase_mom[i])+vals[i]);
        }
        std::cout<<"R "<<E<<" "<<A<<" "<<ps<<" "<<t0<<" "<<k<<" "<<slots<<"\nS";
        for(I x:sums)std::cout<<" "<<x;
        std::cout<<"\nT";for(I x:tile_mom)std::cout<<" "<<x;
        std::cout<<"\nP";for(I x:phase_mom)std::cout<<" "<<x;
        std::cout<<"\n";
        for(const auto& [n,row]:weighted_tiles){std::cout<<"V "<<n;for(I x:row)std::cout<<" "<<x;std::cout<<"\n";}
        for(const auto& [n,sw]:phase_ny)std::cout<<"G "<<n<<" "<<sw<<"\n";
    }
};
void target(I E,const Bank& b,const std::vector<std::pair<I,I>>& widths) {
    I z=root(E),y=0;
    for(I p:b.primes) if(W(p)*p*p*p>=E) {y=p;break;}
    assert(root(E)<=b.limit && y>0 && z>=widths.back().second);
    std::vector<Rung> rungs; for(auto [w,p]:widths)rungs.emplace_back(w,p,E,z);
    std::array<I,6> omc{};
    std::array<I,9> native{}; // Ny, distinct miss, raw incidences, one plain, one powered, multi
    std::array<I,bands> lp{},gp{};
    I a=(z+1)|1;
    for(;a<=E/2;a+=2) {
        const I u=E-a;
        bool low=!b.spf[a/2], up=!b.spf[u/2];
        ++omc[0];omc[1]+=low;omc[2]+=up;omc[3]+=low&&!up;omc[4]+=!low&&!up;omc[5]+=low&&up;
        if(!low)continue;
        Factor f=b.factor(u,z);
        if(f.min>y) {
            ++native[0];
            if(f.hits) {
                ++native[1]; native[2]+=f.hits;
                assert(f.hits<=3 && !(f.hits==3 && f.power));
                ++native[f.hits>1?5:f.power?4:3];
                if(f.hits>1)++native[f.hits==3?8:f.power?7:6];
                if(f.hits==1&&!f.power){++lp[band(f.min,y)];++gp[band(f.max,z)];}
            }
        }
        for(auto& r:rungs)r.enter(a,f,y);
    }
    assert(omc[1]==omc[3]+omc[5] && omc[5]+omc[0]==omc[1]+omc[2]+omc[4]);
    assert(native[0]==native[1]+omc[5] && native[1]==native[3]+native[4]+native[5]);
    assert(native[5]==native[6]+native[7]+native[8]);
    assert(native[2]==native[1]+native[6]+native[7]+2*native[8]);
    std::cout<<"E "<<E<<" "<<z<<" "<<y<<" "<<b.limit<<"\nO";
    for(auto v:omc)std::cout<<" "<<v;
    std::cout<<"\nN";for(auto v:native)std::cout<<" "<<v;
    std::cout<<"\nL";for(auto v:lp)std::cout<<" "<<v;
    std::cout<<"\nB";for(auto v:gp)std::cout<<" "<<v;std::cout<<"\n";
    for(const auto& r:rungs)r.emit(E);
}
int main(int argc,char** argv) {
    if(argc!=2)throw std::invalid_argument("supply base even target");
    I base=std::stoull(argv[1]);
    if(base<31000 || base%2 || base>2000000000ULL) throw std::invalid_argument("accelerator range");
    Bank b(base+10);
    std::vector<std::pair<I,I>> widths={{720,5},{30030,13},{510510,17},{9699690,19}};
    if(base<42*widths.back().first)widths.resize(1);
    for(unsigned k=0;k<6;++k)target(base+2*k,b,widths);
}
