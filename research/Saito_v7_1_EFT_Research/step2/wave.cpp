// Native odd-arm 19-primorial transport, reflected quartic admission and two-frame join.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <vector>

using I = std::uint64_t;
using Wide = __uint128_t;
using Key = std::uint32_t;
constexpr unsigned frames = 6, bands = 10, A = 9699690;
I root(I n) {
    I lo=0, hi=n+1;
    while (hi-lo>1) {
        I mid=lo+(hi-lo)/2;
        if (mid<=n/mid) lo=mid; else hi=mid;
    }
    return lo;
}
std::vector<Key> generators(I cap) {
    std::vector<bool> crossed(cap+1);
    std::vector<Key> out{2};
    for (I p=3;p<=cap;p+=2) if (!crossed[p]) {
        out.push_back(p);
        for (I x=p*p;x<=cap;x+=2*p) crossed[x]=true;
    }
    return out;
}
struct Coord { I wave,slot,cof,rem; };
Coord coordinate(I x,I d) {
    I t=x/A, r=x-t*A, s=t*(A%d)+r;
    return {t,r,t*(A/d)+s/d,s%d};
}
// Start with the actual wave/slot projection at the clipped edge. All strikes
// thereafter advance the physical value and its matching cofactor by addition.
template<class Visit>
void odd_strikes(I lo,I hi,I p,Visit visit) {
    auto c=coordinate(lo,p);
    I k=c.cof+(c.rem!=0);
    k+=(k%2==0);
    for(I u=p*k;u<=hi;u+=2*p,k+=2) visit(u,k);
}
unsigned band(I x,I unit) {
    assert(x>unit);
    unsigned b=0;
    while(x>2*unit) {unit+=unit;++b;}
    assert(b<bands);
    return b;
}
struct Upper {
    // All distinct middle labels. No smallest-owner lookup or factor table.
    std::array<std::uint16_t,3> labels{};
    Key only_cof=0;
    unsigned char h=0,power=0,clear=0;
};
struct Lane {
    std::array<I,6> omc{}; // carrier, lower prime, upper prime, PC, CC, PP
    I head19=0, ny=0, inc=0;
    std::array<I,6> species{}; // PP, single plain, single powered, two plain, two powered, three
    std::array<std::array<Key,bands>,bands> mat{};
    std::array<I,10> sample{}; // a,E-a,prime,t_a,r_a,cof_a,rem_a,t_u,r_u,cof_u
};
struct Join {
    std::array<I,4> cross{}; // CC, CP, PC, PP
    I shared_labels=0,old_only=0,new_only=0,exit_w=0,entry_w=0;
    std::array<I,5> sample{}; // a, old u, old owner, new u, new owner
};
using Tally = std::array<std::array<Lane,2>,frames>;
using Joins = std::array<std::array<Join,2>,frames-1>;
void emit(I t,const Tally& data,const Joins& pairs) {
    for(unsigned i=0;i<frames;++i) for(unsigned l=0;l<2;++l) {
        const auto& d=data[i][l];
        std::cout<<"F "<<t<<" "<<i<<" "<<l;
        for(auto n:d.omc)std::cout<<" "<<n;
        std::cout<<" "<<d.head19<<" "<<d.ny<<" "<<d.inc;
        for(auto n:d.species)std::cout<<" "<<n;
        std::cout<<"\n";
        for(unsigned p=0;p<bands;++p)for(unsigned g=0;g<bands;++g)
            if(d.mat[p][g]) std::cout<<"M "<<t<<" "<<i<<" "<<l<<" "<<p<<" "<<g<<" "<<d.mat[p][g]<<"\n";
        if(d.sample.front()) {
            std::cout<<"S "<<t<<" "<<i<<" "<<l;
            for(I n:d.sample)std::cout<<" "<<n;
            std::cout<<"\n";
        }
    }
    for(unsigned i=0;i+1<frames;++i)for(unsigned l=0;l<2;++l) {
        const auto& j=pairs[i][l];
        std::cout<<"J "<<t<<" "<<i<<" "<<l;
        for(auto n:j.cross)std::cout<<" "<<n;
        std::cout<<" "<<j.shared_labels<<" "<<j.old_only<<" "<<j.new_only;
        for(I n:j.sample)std::cout<<" "<<n;
        std::cout<<" "<<j.exit_w<<" "<<j.entry_w<<"\n";
    }
}
int main(int argc,char**argv) {
    I base=argc>1?std::stoull(argv[1]):42ULL*A;
    // Storage envelope for the uint16 generator label; no primes pre-specified.
    if(base%2||base<40000||base>4000000000ULL)throw std::invalid_argument("target range");
    const I end=base+2*(frames-1), cap=root(end);
    const auto primes=generators(cap);
    assert(root(end)<=cap && cap<=std::numeric_limits<std::uint16_t>::max());
    I y=0;for(I p:primes)if(Wide(p)*p*p*p>=base){y=p;break;}
    if(y<19||Wide(y)*y*y*y<end||root(base)!=cap)throw std::invalid_argument("six-frame common-cutoff receiver");
    const I prime_bank_max=cap;
    assert(root(end)<=prime_bank_max);
    std::vector<unsigned char> template0(A/2,1);
    I product=2;
    for(I p:primes)if(2<p&&p<=19) {
        product*=p;
        for(I r=p;r<A;r+=2*p) template0[r/2]=0;
    }
    assert(product==A);
    std::cout<<"B "<<base<<" "<<A<<" "<<cap<<" "<<y<<" "<<primes.back()<<"\n";
    const I first=(cap+1)|1, last=(end/2)%2 ? end/2:end/2-1;
    for(I tile=first/A;tile<=last/A;++tile) {
        const I lo=std::max(first,tile*A+1), hi=std::min(last,(tile+1)*A-1);
        if(lo>hi)continue;
        const I ulo=base-hi, uhi=end-lo;
        assert(ulo%2&&uhi%2);
        std::vector<unsigned char> lower((hi-lo)/2+1);
        std::vector<Upper> upper((uhi-ulo)/2+1);
        for(I a=lo;a<=hi;a+=2) lower[(a-lo)/2]=template0[(a-tile*A)/2];
        for(I u=ulo;u<=uhi;u+=2) upper[(u-ulo)/2].clear=template0[(u%A)/2];
        for(I p:primes)if(p>19) {
            I begin=std::max(lo,p*p);
            if(begin<=hi)odd_strikes(begin,hi,p,[&](I a,I){lower[(a-lo)/2]=0;});
            if(p<=y) {
                odd_strikes(ulo,uhi,p,[&](I u,I){upper[(u-ulo)/2].clear=0;});
            } else {
                odd_strikes(ulo,uhi,p,[&](I u,I cof){
                    auto& h=upper[(u-ulo)/2];
                    if(!h.clear)return;
                    assert(h.h<3);
                    h.labels[h.h++]=p;
                    h.only_cof=cof;
                });
                odd_strikes(ulo,uhi,p*p,[&](I u,I){upper[(u-ulo)/2].power=1;});
            }
        }
        Tally data{}; Joins pairs{};
        for(I a=lo;a<=hi;a+=2) {
            unsigned lane=(a%4==3);
            bool low=lower[(a-lo)/2];
            bool old_in=false;
            const Upper* old=nullptr;
            for(unsigned i=0;i<frames;++i) {
                I E=base+2*i, u=E-a;
                auto& h=upper[(u-ulo)/2];
                unsigned char hits=h.h;
                bool in=a<=E/2 && low && h.clear;
                bool win=(hits==0);
                if(a<=E/2) {
                    auto& d=data[i][lane];
                    bool up=h.clear&&win;
                    ++d.omc[0];d.omc[1]+=low;d.omc[2]+=up;d.omc[3]+=low&&!up;
                    d.omc[4]+=!low&&!up;d.omc[5]+=low&&up;
                    d.head19+=low&&template0[(u%A)/2];
                    if(in) {
                        ++d.ny;d.inc+=hits;
                        assert(hits<=3 && !(hits==3&&h.power));
                        unsigned kind=hits==0?0:hits==1?1+h.power:hits==2?3+h.power:5;
                        ++d.species[kind];
                        if(kind==1) {
                            I p=h.labels[0],g=h.only_cof;
                            auto lower_shear=coordinate(a,p), upper_shear=coordinate(u,p);
                            assert(lower_shear.rem==E%p && upper_shear.rem==0 &&
                                   upper_shear.cof==g && p*g==u && y<p && p<=cap && g>cap);
                            ++d.mat[band(p,y)][band(g,cap)];
                            if(d.sample.front()==0)
                                d.sample={a,u,p,lower_shear.wave,lower_shear.slot,lower_shear.cof,lower_shear.rem,
                                          upper_shear.wave,upper_shear.slot,upper_shear.cof};
                        }
                    }
                }
                if(i) {
                    auto& j=pairs[i-1][lane];
                    j.old_only+=old_in&&!in;j.new_only+=in&&!old_in;
                    j.exit_w+=old_in&&!in&&old->h==0;j.entry_w+=in&&!old_in&&win;
                    if(in&&old_in) {
                        unsigned index=2*(old->h==0)+win;
                        ++j.cross[index];
                        for(unsigned x=0;x<old->h;++x)for(unsigned n=0;n<hits;++n)
                            j.shared_labels+=(old->labels[x]==h.labels[n]);
                        if(index==0&&!j.sample.front())
                            j.sample={a,u-2,old->labels[0],u,h.labels[0]};
                    }
                }
                old_in=in;old=&h;
            }
        }
        emit(tile,data,pairs);
    }
}
