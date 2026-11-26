#include <algorithm>
#include <cstdint>
#include <vector>
using I=int64_t;using U=uint32_t;using B=uint8_t;using Wide=__int128_t;
// 420 residue lanes. The 3 exceptional wheel donors 3,5,7 cost at most
// three upper slots in every least-owner bucket for every individual target.
extern "C" void residue_caps(I upper,I width,const U* owner,const U* ps,I n,I* out){
    std::vector<I> count(210*n);
    for(I k=0;k<width;++k)if(owner[k]){
        I j=std::lower_bound(ps,ps+n,owner[k])-ps;
        if(j<n && ps[j]==owner[k])++count[(((upper-1)/2+k)%210)*n+j];
    }
    for(I lane=0;lane<210;++lane){
        for(I j=0;j<210;++j){
            I a=2*(lane-j+210)-1;
            if(a%3==0||a%5==0||a%7==0)continue;
            for(I p=0;p<n;++p)out[lane*n+p]+=count[j*n+p];
        }
        for(I j=0;j<n;++j)out[lane*n+j]+=3;
    }
}
extern "C" void coupled(const U* ps,I n,const I* total,const I* misses,const I* caps,
                        const I* cells,I nc,I* out){
    constexpr I scale=I(1)<<40;
    for(I j=0;j<nc;++j){
        const I lane=cells[4*j],F=cells[4*j+1],Umax=cells[4*j+2];
        std::vector<std::pair<I,I>> chord;
        I independent=0;
        for(I k=0;k<n;++k){
            I p=ps[k],H=std::min(total[k],caps[lane*n+k]);
            if(!H)continue;
            I denom=std::max(H,F-misses[k]-1);
            I d=std::max<I>(0,(p-1)*H-denom);
            Wide num=Wide(scale)*d*d;
            Wide div=Wide(F)*denom*(p-1)*H;
            I c=(num+div-1)/div;
            independent+=H*c;chord.emplace_back(c,H);
        }
        std::sort(chord.rbegin(),chord.rend());
        I pending=Umax,V=0;
        for(auto [weight,cap]:chord){
            I taken=std::min(pending,cap);
            V+=weight*taken;pending-=taken;
            if(!pending)break;
        }
        out[2*j]=independent;out[2*j+1]=V;
    }
}

