#include <algorithm>
#include <cstdint>
#include <vector>
using I=std::int64_t;
using U=std::uint32_t;
using B=std::uint8_t;
using H=std::uint16_t;
using Q=__int128_t;

static U rem(U a,U p,std::uint64_t inv) {
    const U q=(a*inv)>>40;
    const U r=a-q*p;
    return r>=p?r-p:r;
}

extern "C" I screened_half(const H* low,I e,I z,U* out) {
    I n=0;
    for(I a=5;a<=e/2;a+=2) if(!low[a/2] && (low[(e-a)/2]==0 || low[(e-a)/2]>z))
        out[n++]=a;
    return n;
}

static constexpr I SCALE=1LL<<48;
static constexpr I GROUP=12+30+420+40;
static constexpr I COL=9;

extern "C" void fixed_phase_census(const U* a,I n,I e,const U* p,I np,const I* targets,I nt,
                                   const B* alpha,I max_cof,I* profiles,I* out) {
    #pragma omp parallel num_threads(8)
    {
        const U mx=p[np-1];
        std::vector<U> hist(mx+1),pos(mx+1),starts(mx+1),data(n);
        std::vector<I> local(nt*GROUP*COL);
        #pragma omp for schedule(dynamic,32)
        for(I i=0;i<np;++i) {
            const I v=p[i],cut=e-v*v;
            const I upper=std::upper_bound(a,a+n,cut,[](I x,U y){return x<y;})-a;
            const U q=v;
            const std::uint64_t inv=(1ULL<<40)/v;
            std::fill(hist.begin(),hist.begin()+v,0);
            for(I j=0;j<upper;++j) ++hist[rem(a[j],q,inv)];
            const I n_g=upper-hist[0];
            hist[0]=0;
            I sum=0,C=0,dev=0;
            for(I r=1;r<v;++r) {
                pos[r]=starts[r]=sum;
                sum+=hist[r];
                C+=I(hist[r])*(I(hist[r])-1)/2;
                dev=std::max(dev,std::abs(I(hist[r])*(v-1)-n_g));
            }
            I* line=profiles+8*i;
            line[0]=n_g;line[1]=C;line[2]=dev;
            if(!n_g) continue;
            for(I j=0;j<upper;++j) {
                U r=rem(a[j],q,inv);
                if(r) data[pos[r]++]=a[j];
            }
            const I band=63-__builtin_clzll(v);
            for(I k=0;k<nt;++k) {
                const I r=targets[k]%v;
                if(!r) continue;
                I nl=0,ns=0,nc=0;
                for(U j=starts[r];j<pos[r];++j) {
                    const I b=targets[k]-data[j];
                    const I u=b/v;
                    if(u%v==0) ++ns;
                    else if(u<=max_cof && alpha[u]) ++nl;
                    else ++nc;
                }
                const I h=nl+ns+nc;
                if(nt==1) {line[3]=h;line[4]=nl;line[5]=ns;line[6]=nc;}
                auto en=[&](I hits) {
                    const Q dx=std::max<I>(0,hits*(v-1)-n_g);
                    const Q den=Q(n)*n_g*(v-1);
                    return I(dx*dx*SCALE/den);
                };
                const I x=en(nl),y=en(nl+ns),z=en(h);
                const Q dx=Q(h)*(v-1)-n_g;
                const Q den=Q(n)*(v-1);
                const Q sc=dx*SCALE;
                const I signed_down=I(sc>=0 ? sc/den : -((-sc+den-1)/den));
                const I absolute=I((dx>=0?dx:-dx)*SCALE/den);
                for(I group:{v%12,12+v%30,42+v%420,462+band}) {
                    I* a=local.data()+(k*GROUP+group)*COL;
                    ++a[0]; a[1]+=signed_down; a[2]+=absolute;
                    a[3]+=x; a[4]+=std::max<I>(0,y-x-1); a[5]+=std::max<I>(0,z-y-1);
                    a[6]+=nl;a[7]+=ns;a[8]+=nc;
                }
            }
        }
        #pragma omp critical
        for(I i=0;i<nt*GROUP*COL;++i) out[i]+=local[i];
    }
}
