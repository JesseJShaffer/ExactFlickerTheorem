#include <algorithm>
#include <array>
#include <cstdint>
using I=std::int64_t;
using U=std::uint32_t;
using B=std::uint8_t;

static void stats(I x,I lp,I gp,I c,I dense_width,I* out) {
    if(!lp) return;
    const I mid=x/lp/gp;
    std::array<I,3> factors={lp,mid,gp};
    std::sort(factors.begin(),factors.end());
    std::array<I,3> A{},B{};
    I a=0,b=0,last=1;
    for(I p:factors) {
        if(p<=last || p>x/p) continue;
        last=p;
        if(p<=c) A[a++]=p;else B[b++]=p;
    }
    I dense=0;
    for(I i=0;i<a;++i) for(I j=0;j<b;++j) dense+=A[i]<=dense_width/B[j];
    out[0]+=a;out[1]+=b;out[2]+=dense;out[3]+=a*b-dense;
    out[4]+=a+b-a*b-1;
    out[5]+=(a>=2 && !b)||(b>=2 && !a);
}

extern "C" I twin(I first,I last,I z,I c,I w,const U* lp,const I* gp,const B* truth,
    int audit,I* res,I* rails) {
    for(I x=first;x<=last;x+=6) {
        const I j=(x-first)/2;
        const bool P=audit?truth[j]:!lp[j], Q=audit?truth[j+1]:!lp[j+1];
        I* lane=rails+(x%30)*12;
        ++lane[0];lane[1]+=P;lane[2]+=Q;lane[3]+=P&&Q;
        if(P&&Q) res[17]+=x%4==1?1:-1;
        const bool squareL=lp[j] && I(lp[j])*lp[j]==x;
        const bool squareR=lp[j+1] && I(lp[j+1])*lp[j+1]==x+2;
        lane[4]+=squareL;lane[5]+=squareR;
        if(x%5 && (x+2)%5) {lane[10]+=squareL;lane[11]+=squareR;}
        if((lp[j] && lp[j]<=z)||(lp[j+1] && lp[j+1]<=z)) continue;
        ++res[0];res[1]+=!P;res[2]+=!Q;res[3]+=!P&&!Q;res[4]+=P&&Q;
        ++lane[6];lane[7]+=!P&&!Q;lane[8]+=(P&&!Q);lane[9]+=(!P&&Q);
        stats(x,lp[j],gp[j],c,w,res+5);
        stats(x+2,lp[j+1],gp[j+1],c,w,res+11);
    }
    return 0;
}
