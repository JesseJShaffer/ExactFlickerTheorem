#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <vector>
#include <immintrin.h>
using I=int64_t;using U=uint32_t;using W=uint64_t;using B=uint8_t;using V=__m256i;
static inline W mix(W x){x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;return x^(x>>31);}
static inline U sample(W &s,U p){W w;do{s+=0x9e3779b97f4a7c15ULL;w=mix(s);}while(w<(-W(p))%p);return w%p;}
static inline V get(const W* v,I t){
    unsigned off=t&63;const auto *w=v+(t>>6);
    V a=_mm256_loadu_si256((const V*)w);
    if(!off)return a;
    V b=_mm256_loadu_si256((const V*)(w+1));
    return _mm256_or_si256(_mm256_srl_epi64(a,_mm_cvtsi32_si128(off)),_mm256_sll_epi64(b,_mm_cvtsi32_si128(64-off)));
}
static inline void csa(V a,V b,V c,V &h,V &l){
    V t=a^b;h=(a&b)|(t&c);l=t^c;
}
// Score every phase at once, using 256 independent binary counters. Each set bit
// denotes a surviving site. Interleaved 16-row carry-save sums retain all carries.
static std::pair<U,U> best(const std::vector<W>& words,I n,U p,I first){
    U maximum=0,phase=p;I f=first%p;
    for(I j=0;j<p;j+=256){
        V lo=_mm256_setzero_si256(),two=lo,four=lo,eight=lo,hi[16]={};
        I k=j;
        for(;k+15*I(p)<n;k+=16*I(p)){
            V a,b,c,d,e;
            csa(lo,get(words.data(),k),get(words.data(),k+p),a,lo);
            csa(lo,get(words.data(),k+2UL*p),get(words.data(),k+3UL*p),b,lo);csa(two,a,b,c,two);
            csa(lo,get(words.data(),k+4UL*p),get(words.data(),k+5UL*p),a,lo);
            csa(lo,get(words.data(),k+6UL*p),get(words.data(),k+7UL*p),b,lo);csa(two,a,b,d,two);
            csa(four,c,d,e,four);
            csa(lo,get(words.data(),k+8UL*p),get(words.data(),k+9UL*p),a,lo);
            csa(lo,get(words.data(),k+10UL*p),get(words.data(),k+11UL*p),b,lo);csa(two,a,b,c,two);
            csa(lo,get(words.data(),k+12UL*p),get(words.data(),k+13UL*p),a,lo);
            csa(lo,get(words.data(),k+14UL*p),get(words.data(),k+15UL*p),b,lo);csa(two,a,b,d,two);
            csa(four,c,d,a,four);csa(eight,e,a,b,eight);
            for(int t=0;!_mm256_testz_si256(b,b);++t){V carry=hi[t]&b;hi[t]^=b;b=carry;}
        }
        V planes[20];planes[0]=lo;planes[1]=two;planes[2]=four;planes[3]=eight;
        for(int t=0;t<16;++t)planes[t+4]=hi[t];
        for(;k<n;k+=p){
            V v=get(words.data(),k);
            for(int t=0;!_mm256_testz_si256(v,v);++t){V c=planes[t]&v;planes[t]^=v;v=c;}
        }
        alignas(32) W mask[4];
        for(int u=0;u<4;++u){I w=p-j-u*64;mask[u]=w>=64?~W(0):w<=0?0:(W(1)<<w)-1;}
        V cand=_mm256_load_si256((const V*)mask);U v=0;
        int top=63-__builtin_clzll((n+p-1)/p);
        for(int bit=top;bit>=0;--bit){
            V yes=cand&planes[bit];
            if(!_mm256_testz_si256(yes,yes)){v|=1u<<bit;cand=yes;}
        }
        if(v<maximum)continue;
        if(v>maximum){maximum=v;phase=p;}
        _mm256_store_si256((V*)mask,cand);
        // Physical phase increases in each of at most three monotone pieces.
        for(int u=0;u<4;++u){
            W bits=mask[u];if(!bits)continue;
            I r=j+64*u;U start=(f+2*r)%p;
            for(I cut=0;cut<64;){
                W suffix=bits & (~W(0)<<cut);
                if(suffix){U i=__builtin_ctzll(suffix);phase=std::min<U>(phase,(start+2*i)%p);}
                I rem=(start+2*cut)%p;cut+=(p-rem+1)/2;
            }
        }
    }
    return {phase,maximum};
}
extern "C" I single(I first,I n,const U* ps,I np,I z,I mode,W seed,const B* head,B* live,U* phases,I* meta){
    std::vector<W> b((n+63)/64+8);I alive=0;
    for(I i=0;i<n;++i)if(head[i]){b[i>>6]|=W(1)<<(i&63);++alive;}
    I applied=0;
    for(I j=0;j<np;++j){
        U p=ps[j];if(p<=z)continue;
        // All late conductors on these open square shells have p² <= first.
        if(I(p)*p>first)return -1;
        if(!alive)break;
        U phase=0,maxscore=0;
        if(mode==1){auto r=best(b,n,p,first);phase=r.first;maxscore=r.second;}
        if(mode==2)phase=sample(seed,p);
        phases[j]=phase;
        I residue=(I(phase)-first%p+p)%p;
        I k=(residue*((p+1)/2))%p;U kills=0;
        for(;k<n;k+=p){W &word=b[k>>6],bit=W(1)<<(k&63);kills+=!!(word&bit);word&=~bit;}
        if(mode==1 && (kills!=maxscore||!kills))return -2;
        alive-=kills;++applied;if(!alive)meta[1]=p;
    }
    for(I i=0;i<n;++i)live[i]=(b[i>>6]>>(i&63))&1;
    meta[0]=alive;meta[2]=applied;return 0;
}

