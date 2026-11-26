#include <algorithm>
#include <cstdint>
#include <gmp.h>
#include <vector>
using I=std::int64_t;
using U=std::uint32_t;
using W=std::uint64_t;
using Q=__uint128_t;

static constexpr Q K=Q(1)<<80;

static void put(W* c,I j,Q x) {c[2*j]=W(x);c[2*j+1]=W(x>>64);}
static Q get(const W* c,I j) {return (Q(c[2*j+1])<<64)|c[2*j];}
static void finish(mpz_t z,mp_size_t n) {mpz_limbs_finish(z,n);}

// Compute conditional pair energies by exact integer polynomial convolution.
// Packed radix 2^128 exceeds each weighted convolution coefficient.
extern "C" I conditional_pair_moment(const I* a,I n,I p,const U* q,I nq,W* result) {
    if(!n||sizeof(mp_limb_t)!=8) return 1;
    const I L=a[0],S=(a[n-1]-L)/2;
    std::vector<Q> lower(S+1),upper(S+1);
    Q d=K,D=K,lo=K,hi=K;
    for(I j=0;j<nq;++j) {
        const U f=q[j];
        d=d*(f-1)/f;D=(D*(f-1)+f-1)/f;
        lo=lo*(f-2)/f;hi=(hi*(f-2)+f-1)/f;
    }
    std::fill(lower.begin(),lower.end(),lo);std::fill(upper.begin(),upper.end(),hi);
    for(I j=0;j<nq;++j) {
        const I f=q[j];
        for(I x=f;x<=S;x+=f) {
            lower[x]=lower[x]*(f-1)/(f-2);
            upper[x]=(upper[x]*(f-1)+f-3)/(f-2);
        }
    }
    lower[0]=d;upper[0]=D;
    Q error=0;
    for(I j=0;j<=S;++j) error=std::max(error,upper[j]-lower[j]);
    std::vector<Q>().swap(upper);
    std::vector<Q> rows(p),inners(p);
    std::vector<std::vector<I>> groups(p);
    for(I j=0;j<n;++j) groups[a[j]%p].push_back((a[j]-L)/2);
    mpz_t F,T,H;
    mpz_inits(F,T,H,nullptr);
    Q all=0;
    if(S<=6000000) {
    W* x=mpz_limbs_write(F,2*(S+1));
    std::fill(x,x+2*(S+1),0);
    for(I j=0;j<n;++j) x[a[j]-L]=1;
    finish(F,2*S+1);
    W* y=mpz_limbs_write(T,2*(2*S+1));
    for(I j=0;j<=2*S;++j) put(y,j,lower[j>=S?j-S:S-j]);
    finish(T,2*(2*S+1));
    mpz_mul(H,F,T);
    const W* zz=mpz_limbs_read(H);
    for(I j=0;j<n;++j) {
        const Q v=get(zz,S+(a[j]-L)/2);
        rows[a[j]%p]+=v;
        all+=v;
    }

    } else {
        // Two exact 64-bit digit planes preserve the 80-bit weight scale
        // and avoid three full-width 128-bit operands on the large frame.
        const int shift=42;
        const W mask=(W(1)<<shift)-1;
        if(n>= (1LL<<22)) return 5;
        W* f=mpz_limbs_write(F,S+1);
        std::fill(f,f+S+1,0);
        for(I j=0;j<n;++j) f[(a[j]-L)/2]=1;
        finish(F,S+1);
        const auto restore_weights=[&]() {
            lower.assign(S+1,lo);
            for(I j=0;j<nq;++j) {
                const I f=q[j];
                for(I x=f;x<=S;x+=f) lower[x]=lower[x]*(f-1)/(f-2);
            }
            lower[0]=d;
        };
        for(int pass=0;pass<2;++pass) {
            if(pass) restore_weights();
            W* t=mpz_limbs_write(T,2*S+1);
            for(I j=0;j<=2*S;++j) {
                const Q w=lower[j>=S?j-S:S-j];
                t[j]=pass?W(w>>shift):(W(w)&mask);
            }
            I len=2*S+1;
            while(len>0 && !t[len-1]) --len;
            finish(T,len);
            std::vector<Q>().swap(lower);
            mpz_mul(H,F,T);
            const W* zz=mpz_limbs_read(H);
            const I size=mpz_size(H);
            for(I j=0;j<n;++j) {
                const I k=S+(a[j]-L)/2;
                const Q v=k<size?Q(zz[k])<<(pass*shift):Q(0);
                rows[a[j]%p]+=v;
                all+=v;
            }
            mpz_clear(H);
            mpz_init(H);
        }
        mpz_clear(F);
        mpz_clear(T);
        mpz_init(F);
        mpz_init(T);
        restore_weights();
    }
    mpz_clears(F,T,H,nullptr);
    for(I u=0;u<p;++u) {
        const auto& g=groups[u];
        if(g.empty()) continue;
        const I first=g.front(),span=(g.back()-first)/p,nn=g.size();
        if(nn>=2LL<<30) return 2;
        // The unweighted autocorrelation uses radix 2^32.
        std::vector<U> f(span+1),rev(span+1),corr(2*span+1);
        for(I r:g) {
            const I t=(r-first)/p;
            f[t]=1;rev[span-t]=1;
        }
        mpz_inits(F,T,H,nullptr);
        mpz_import(F,f.size(),-1,sizeof(U),0,0,f.data());
        mpz_import(T,rev.size(),-1,sizeof(U),0,0,rev.data());
        mpz_mul(H,F,T);
        size_t used=0;
        mpz_export(corr.data(),&used,-1,sizeof(U),0,0,H);
        if(used!=corr.size() || corr[span]!=nn) return 3;
        Q sum=lower[0]*nn;
        for(I j=1;j<=span;++j) sum+=2*lower[j*p]*corr[span+j];
        inners[u]=sum;
        mpz_clears(F,T,H,nullptr);
    }
    put(result,0,d);put(result,1,D);put(result,2,error);
    for(I u=0;u<p;++u) {
        const Q m=n-groups[u].size();
        const Q closed=all+inners[u]-2*rows[u];
        put(result,3+2*u,closed);
        put(result,4+2*u,closed+error*m*m);
    }
    return 0;
}
