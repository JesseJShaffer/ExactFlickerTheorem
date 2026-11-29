#include <algorithm>
#include <cstdint>
#include <vector>
using u8=uint8_t; using i64=int64_t;
// First-owner phases on odd addresses. State 0=PA, 1=pq, 2=head loss, 3=p^2.
extern "C" void owners15(i64 first,i64 n,i64 z,const uint32_t* primes,i64 np,u8* bank,
                          i64* lp,i64* gp) {
    const i64 last=first+2*(n-1), block=1<<20;
    for(i64 start=0;start<n;start+=block){
        const i64 lo=first+2*start,size=std::min(block,n-start),hi=lo+2*(size-1);
        if(lo==1)bank[start]=2;
        for(i64 i=1;i<np;++i){
            i64 p=primes[i]; if(p*p>hi)break;
            i64 k=std::max(p,(lo+p-1)/p);k+=!(k&1);
            for(i64 j=(p*k-lo)/2;j<size;j+=p){
                auto &b=bank[start+j];if(b)continue;
                if(p<=z){b=2;continue;}
                i64 v=lo+2*j,co=v/p;
                b=(co==p?3:1); ++lp[p];++gp[co];
            }
        }
    }
}
// Sum every term of the full W/F/U correlations by E mod 12.
// At upper A-2t-1 the donor is 2(t+j)+1; six moving prefix sums per parity class.
extern "C" void whole15(const u8* low,const u8* upper,i64 L,i64* totals){
    i64 counts[6]={},plus[6]={};
    for(i64 j=0;j<=L;j++)if(low[j]==0){++counts[j%6];plus[j%6]+=(j%2==0);}
    for(i64 t=0;t<L;t++){
        u8 u=upper[L-1-t];
        for(i64 r=0;r<6;r++){
            i64 k=(t+r)%6, m=counts[k],lags=(L-r)/6+1; i64 *v=totals+8*r;
            v[0]+=lags; v[1]+=m;
            if(u==0){v[2]+=lags;v[3]+=m;v[4]+=plus[k];}
            if(u!=2)v[5]+=m;
            if(u==1)v[6]+=m;
            if(u==3)v[7]+=m;
        }
        if(t+1<L){
            if(low[t]==0){--counts[t%6];plus[t%6]-=t%2==0;}
            i64 j=t+L+1;if(low[j]==0){++counts[j%6];plus[j%6]+=j%2==0;}
        }
    }
}
