#include <algorithm>
#include <cstdint>
#include <vector>

using I=std::int64_t;
using U=std::uint32_t;
using H=std::uint16_t;
using Q=__uint128_t;

static U rem(U a,U p,std::uint64_t inv) {
    const U q=(a*inv)>>40;
    const U r=a-q*p;
    return r>=p?r-p:r;
}
static I phases(const U* a,I n,I upper,U p,std::vector<U>& h,I& C) {
    std::fill(h.begin(),h.begin()+p,0);
    I clipped=std::upper_bound(a,a+n,upper,[](I x,U y){return x<y;})-a;
    const std::uint64_t inv=(1ULL<<40)/p;
    for(I i=0;i<clipped;++i) ++h[rem(a[i],p,inv)];
    // All a are native primes. The only permitted zero-phase donor is p.
    clipped-=h[0];
    h[0]=0;
    C=0;
    for(U r=1;r<p;++r) C+=I(h[r])*(h[r]-1)/2;
    return clipped;
}

extern "C" I screened_half(const H* low,I e,I z,U* out) {
    I n=0;
    for(I a=5;a<=e/2;a+=2) if(!low[a/2] && (low[(e-a)/2]==0 || low[(e-a)/2]>z))
        out[n++]=a;
    return n;
}

extern "C" void histograms(const U* a,I n,I E,const U* p,I count,I* output) {
    #pragma omp parallel num_threads(10)
    {
        std::vector<U> h(p[count-1]);
        #pragma omp for schedule(dynamic,8)
        for(I i=0;i<count;++i) {
            I* out=output+3*i;
            out[0]=phases(a,n,E-I(p[i])*p[i],p[i],h,out[1]);
            out[2]=h[E%p[i]];
        }
    }
}

static Q fixed_down(Q a,Q b) {
    Q res=(a/b)<<96;
    Q r=a%b;
    for(int j=2;j>=0;--j) {
        r<<=32;
        res|=(r/b)<<(32*j);
        r%=b;
    }
    return res;
}
static void add(I* out,Q x) {
    const std::uint64_t low=std::uint64_t(out[0]);
    out[0]=I(low+std::uint64_t(x));
    out[1]+=I(x>>64)+(std::uint64_t(out[0])<low);
}

extern "C" void cell_phases(const U* a,I n,I E,I z,const U* p,I count,
    const I* targets,I nt,const I* membership,I nc,I stride,I* out) {
    // Every phase of a frozen p-specific carrier is counted exactly.
    #pragma omp parallel num_threads(10)
    {
        std::vector<U> hist(p[count-1]);
        std::vector<I> local(nc*12*12);
        #pragma omp for schedule(dynamic,8)
        for(I i=0;i<count;++i) {
            const U q=p[i];
            I collisions=0;
            const I np=phases(a,n,E-I(q)*q,q,hist,collisions);
            if(!np) continue;
            int d=0;
            for(I right=z*2;q>right;right*=2) ++d;
            const Q disp=Q(q-1)*(np+2*Q(collisions))-Q(np)*np;
            const Q den=Q(n)*np*(q-1);
            const Q worst=fixed_down(Q(q-2)*disp,den);
            const Q unit=fixed_down(disp,den);
            for(I k=0;k<nc;++k) {
                I* row=local.data()+(k*12+d)*12;
                const I first=membership[2*k], j=membership[2*k+1];
                Q actual=0;
                for(I s=0;s<j;++s) {
                    const I e=targets[first]+s*stride;
                    const I r=e%q;
                    if(!r) {++row[10];continue;}
                    const I dev=I(hist[r])*(q-1)-np;
                    actual+=Q(dev<0?-dev:dev)*Q(dev<0?-dev:dev);
                }
                add(row,fixed_down(actual,den*j));
                add(row+2,worst);
                // Exact distinct-phase bound and the looser requested bound.
                add(row+4,fixed_down(Q(q-1)*disp,den*j));
                add(row+6,fixed_down(Q(q-1)*disp,den));
                add(row+8,unit);
                ++row[11];
            }
        }
        #pragma omp critical
        for(I j=0;j<nc*12;j++) {
            I* r=out+12*j;
            const I* v=local.data()+12*j;
            for(int k=0;k<10;k+=2)
                add(r+k,(Q(v[k+1])<<64)|std::uint64_t(v[k]));
            r[10]+=v[10];
            r[11]+=v[11];
        }
    }
}
