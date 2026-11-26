#include <vector>
#include <algorithm>
#include <array>
#include <unordered_map>
#include <cstdint>
using I=int64_t;using U=uint32_t;using W=uint64_t;
static I first_hit(I x,I p){
    I k=std::max<I>(0,(p*p-x+5)/6);
    I inv=((p%6==1?5:1)*p+1)/6;
    return k+((p-(x+6*k)%p)*inv)%p;
}
extern "C" void credits(I x,I n,const U* ps,I np,I z,const I* cuts,I nc,I* out,I* totals){
    const std::array<int,5> wheels={7,11,13,17,19};
    std::vector<U> lower(n),upper(n),veto(n),first(n,UINT32_MAX);
    for(I j=2;j<np;++j){
        I p=ps[j];
        for(int arm=0;arm<2;++arm)
            for(I i=first_hit(x+2*arm,p);i<n;i+=p){
                if(p<=z){++veto[i];first[i]=std::min<U>(first[i],p);}
                else {auto& h=arm?upper[i]:lower[i];if(!h)h=p;}
            }
    }
    I m=std::count(veto.begin(),veto.end(),0),ix=0;
    std::array<I,32> lo{},hi{},mass{};
    std::unordered_map<W,std::array<I,13>> groups;
    for(I i=0;i<n;++i){
        if(!veto[i]){
            I k=((ix+1)*32-1)/m;++ix;++mass[k];
            lo[k]+=(lower[i]!=0);hi[k]+=(upper[i]!=0);
        }
        U p=lower[i],q=upper[i];
        if(!p||!q||std::max(p,q)>cuts[nc-1])continue;
        auto& a=groups[(W(p)<<32)|q];++a[0];
        for(int b=0;b<5;++b)if(first[i]>wheels[b]){++a[1+2*b];a[2+2*b]+=veto[i];}
    }
    totals[0]=m;totals[1]=m;totals[2]=0;
    for(int k=0;k<32;++k){totals[1]-=lo[k]+hi[k];totals[2]+=std::max<I>(0,lo[k]+hi[k]-mass[k]);}
    for(const auto& [key,a]:groups){
        I p=key>>32,q=U(key);
        for(I i=0;i<nc;++i)if(std::max(p,q)<=cuts[i]){
            I* r=out+7*i;++r[0];r[1]+=a[0];
            for(int b=0;b<5;++b)r[2+b]+=std::max<I>(0,a[1+2*b]-a[2+2*b]);
        }
    }
}
