#include <algorithm>
#include <array>
#include <cstdint>
#include <vector>

using I=std::int64_t;
using U=std::uint32_t;
using B=std::uint8_t;
using W=std::uint64_t;

extern "C" void forward_owners(I lo,I hi,const U* source,I nsource,U* lpf,I* gpf,B* raw) {
    const I size=(hi-lo)/2+1;
    constexpr I width=500000;
    #pragma omp parallel for num_threads(8) schedule(dynamic)
    for(I off=0;off<size;off+=width) {
        const I n=std::min(width,size-off), left=lo+2*off, right=left+2*(n-1);
        std::vector<I> rem(n);
        for(I j=0;j<n;++j) rem[j]=left+2*j;
        for(I k=1;k<nsource;++k) {
            const I p=source[k];
            if(p*p>right) break;
            I q=std::max(p,(left+p-1)/p);
            const I start=(p*(q+(q%2==0))-left)/2;
            for(I j=start;j<n;j+=p) {
                const I at=off+j;
                if(!lpf[at]) lpf[at]=p;
                ++raw[at];
                gpf[at]=p;
                I r=rem[j];
                do {r/=p;} while(r%p==0);
                rem[j]=r;
            }
        }
        for(I j=0;j<n;++j) {
            const I at=off+j;
            if(lpf[at]) gpf[at]=std::max(gpf[at],rem[j]);
        }
    }
}

static void set(std::vector<W>& v,I k) {v[k/64]|=1ULL<<(k%64);}
static W word(const std::vector<W>& v,I k) {
    I at=k/64, sh=k%64;
    return sh?(v[at]>>sh)|(v[at+1]<<(64-sh)):v[at];
}
static int pop(W x) {return __builtin_popcountll(x);}

// Target row: OMC tuple + chirality, F, U, P2, P3.  Edge row: W release,
// W block, U release, U block, and same external LPF for q=5,7,11.
extern "C" int reserve(I a0,I a1,I lo,I hi,I z,const U* lpf,const B* raw,
    const B* truth,I audit,const I* donations,I nd,const I* es,I ne,
    const I* edges,I ned,I* rows,I* steps) {
    const I n=(hi-lo)/2+1, aperture=(a1-a0)/2+1;
    const int len=(aperture+63)/64;
    std::vector<W> donor(len), revW(n/64+2), revU(n/64+2), revF(n/64+2);
    std::array<std::vector<W>,3> revQ;
    constexpr std::array<U,3> qs={5,7,11};
    for(auto& v:revQ) v.resize(n/64+2);
    for(I i=0;i<nd;++i) set(donor,(donations[i]-a0)/2);
    std::vector<I> prefix(n+1);
    for(I j=0;j<n;++j) {
        const bool mark=audit?truth[j]:lpf[j]==0;
        prefix[j+1]=prefix[j]+mark;
        if(mark) set(revW,n-1-j);
        if(lpf[j]==0 || lpf[j]>z) set(revF,n-1-j);
        if(lpf[j]>z) {
            if(raw[j]!=1 || mark) return 1;
            set(revU,n-1-j);
        }
        for(int k=0;k<3;++k) if(lpf[j]==qs[k]) set(revQ[k],n-1-j);
    }
    const W plus=a0%4==1?0x5555555555555555ULL:0xAAAAAAAAAAAAAAAAULL;
    #pragma omp parallel for num_threads(8) schedule(static)
    for(I i=0;i<ne;++i) {
        const I e=es[i], last=(e-a0-lo)/2, at=n-1-last;
        I p=0,u=0,ch=0,f=0;
        for(int k=0;k<len;++k) {
            const W witnesses=donor[k]&word(revW,at+64*k);
            f+=pop(donor[k]&word(revF,at+64*k));
            p+=pop(witnesses);
            u+=pop(donor[k]&word(revU,at+64*k));
            ch+=pop(witnesses&plus);
        }
        I* row=rows+12*i;
        row[0]=e; row[1]=aperture; row[2]=nd;
        row[3]=prefix[last+1]-prefix[last+1-aperture];
        row[4]=nd-p; row[5]=aperture-nd-row[3]+p;
        row[6]=p; row[7]=2*ch-p; row[8]=f; row[9]=u;
        row[10]=0; row[11]=0;
    }
    #pragma omp parallel for num_threads(8) schedule(static)
    for(I i=0;i<ned;++i) {
        const I s=edges[2*i], t=edges[2*i+1];
        const I h=es[t]-es[s], u=n-1-(es[s]-a0-lo)/2, v=n-1-(es[t]-a0-lo)/2;
        I commonW=0,commonU=0;
        I* out=steps+7*i;
        for(int k=0;k<len;++k) {
            const W d=donor[k];
            const I j=64*k;
            commonW+=pop(d&word(revW,u+j)&word(revW,v+j));
            commonU+=pop(d&word(revU,u+j)&word(revU,v+j));
            for(int q=0;q<3;++q) if(h%qs[q]==0)
                out[4+q]+=pop(d&word(revQ[q],u+j)&word(revQ[q],v+j));
        }
        out[0]=rows[12*t+6]-commonW; out[1]=rows[12*s+6]-commonW;
        out[2]=rows[12*t+9]-commonU; out[3]=rows[12*s+9]-commonU;
    }
    return 0;
}
