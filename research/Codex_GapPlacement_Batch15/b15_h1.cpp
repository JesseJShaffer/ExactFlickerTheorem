#include "../Codex_GapPlacement_Batch8/b8_t3_kernel.cpp"
#include <array>

extern "C" I edge_multiplicities(I left,I hi,I z,I c,I amb,I min_square,
    const U* primes,I npr,const B* alpha,I coflimit,B* out,I* sums,I* bins,U* counts,I slots) {
    const I n=(hi-left)/2+1;
    std::fill(out,out+n,0);
    std::vector<uint64_t> middle(n);
    I a=1;
    for(;a<npr && primes[a]<=z;++a) {
        const I p=primes[a];
        for(I j=onset(p,left);j<n;j+=p) out[j]=255;
    }
    const I first_mid=a;
    for(;a<npr && primes[a]<=c;++a) {
        const I p=primes[a];
        const U id=a+1;
        if (a >= UINT32_MAX) return 1;
        for(I j=onset(p,left);j<n;j+=p) {
            auto& v=middle[j];
            if(v>>32) {
                if(out[j]!=255) return 2;
                continue;
            }
            v=(v<<32)|id;
        }
    }
    const I last_hit=amb/primes[first_mid];
    const I third_limit=(z+1)*(z+1);
    I bad=0;
    for(;a<npr && I(primes[a])*primes[a]<=hi;++a) {
        const I q=primes[a];
        const bool possibly_dense=q<=last_hit;
        for(I j=onset(q,left);j<n;j+=q) {
            const bool rough=out[j]!=255;
            if(rough) ++out[j];
            for(uint64_t m=middle[j];m;m>>=32) {
                const I p=primes[(m&UINT32_MAX)-1];
                const I pq=p*q;
                const I v=left+2*j;
                const I k=v/pq;
                if(k>coflimit) return 4;
                const int regime=(k>1)+(k>z)+(k>=third_limit);
                const bool dense=possibly_dense && pq<=amb;
                ++counts[(dense?0:slots)+(k>>1)];
                const bool known=regime==0 || (regime==2 && alpha[k]);
                bad+=known!=rough && regime!=3;
                I* row=sums+(dense?0:8)+2*regime;
                ++row[0]; row[1]+=rough;
                if(dense && regime==2) {
                    const int d=63-__builtin_clzll(k/(z+1));
                    ++bins[2*d];bins[2*d+1]+=rough;
                }
            }
        }
    }
    if(bad) return 5;
    I count=0,T=0,SA=0,SB=0,P=0,odd_guard=0;
    for(I j=0;j<n;++j) {
        const I b=out[j];
        if(b==255) {out[j]=0;continue;}
        const I a=(middle[j]!=0)+(middle[j]>>32!=0);
        const I val=(1-a)*(1-b);
        if(val<0 || val>1) return 3;
        out[j]=val;
        count+=val;T++;SA+=a;SB+=b;P+=a*b;
    }
    sums[16]+=count;sums[17]+=T;sums[18]+=SA;sums[19]+=SB;sums[20]+=P;
    return 0;
}
