#include <algorithm>
#include <vector>
#include <cstdint>
using I=int64_t;using U=uint32_t;using B=uint8_t;using W=uint64_t;
static W mix(W x){x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;return x^(x>>31);}
// Independent clipped reverse Eratosthenes owner assignment. Largest actual prime
// includes the residual quotient. The ordinary prime mask is audited separately.
extern "C" void reverse_field(I lo,I n,const U* ps,I np,I z,B* state,U* when,U* raw,W* check){
    std::vector<I> r(n);std::vector<U> gp(n);
    I hi=lo+2*(n-1);
    for(I i=0;i<n;++i){state[i]=1;r[i]=lo+2*i;}
    I begin=std::upper_bound(ps,ps+np,z)-ps;
    for(I j=1;j<begin;++j){
        I p=ps[j],x=std::max(p*p,lo+(p-lo%p)%p);if(x%2==0)x+=p;
        for(I t=(x-lo)/2;t<n;t+=p)state[t]=0;
    }
    for(I j=np;j-->begin;){
        I p=ps[j];if(p*p>hi)continue;
        I x=std::max(p*p,lo+(p-lo%p)%p);if(x%2==0)x+=p;
        U ctr=0;
        for(I t=(x-lo)/2;t<n;t+=p)if(state[t]){
            state[t]=2;when[t]=j+1;++ctr;if(!gp[t])gp[t]=p;
            do{r[t]/=p;}while(r[t]%p==0);
        }
        raw[j]+=ctr;
    }
    for(I t=0;t<n;++t)if(state[t]==2)*check+=mix(W(lo+2*t)^mix(std::max<I>(r[t],gp[t])));
}
extern "C" I replay(I first,I n,I stride,I left,I right,const B* state,const U* when,const U* ps,I np,
                    const B* bytes,I size,const U* raw,I has_raw,I* peaks,I capacity,W* maxima){
    std::vector<U> pos(1),order(1,UINT32_MAX),stack,nearest(1);
    std::vector<W> di(np),dx(np);
    std::vector<U> mi(np),mx(np),kills(np);
    for(I t=0;t<n;++t)if(state[t]){
        if((state[t]==1)!=(when[t]==0))return -1;
        order.push_back(when[t]?when[t]:UINT32_MAX-1);pos.push_back(t);
    }
    I m=order.size()-1;order.push_back(UINT32_MAX);pos.push_back(0);nearest.resize(m+2);
    auto x=[&](U j){return j==0?left:(j==m+1?right:first+stride*pos[j]);};
    U pi=1,px=0;
    stack.push_back(0);
    for(U i=1;i<=m;++i){
        while(order[stack.back()]<=order[i])stack.pop_back();
        nearest[i]=stack.back();stack.push_back(i);
        px=std::max<U>(px,x(i)-x(i-1));
    }
    px=std::max<U>(px,x(m+1)-x(m));
    stack.clear();stack.push_back(m+1);
    for(U i=m;i>0;--i){
        while(order[stack.back()]<order[i])stack.pop_back();
        if(order[i]<UINT32_MAX-1){
            U l=nearest[i],r=stack.back(),j=order[i]-1;
            if(j>=np)return -2;
            const W gain=2ULL*(i-l)*(r-i);maxima[j]=std::max(maxima[j],gain);
            ++kills[j];di[j]+=gain;dx[j]+=2ULL*(x(i)-x(l))*(x(r)-x(i));
            mi[j]=std::max(mi[j],r-l);mx[j]=std::max<U>(mx[j],x(r)-x(l));
        }
        stack.push_back(i);
    }
    I at=0,p=0,j=0,moves=0,matched=0;
    while(at<size){
        W row[11]={};
        for(W& v:row){U sh=0;while(at<size){B b=bytes[at++];v|=W(b&127)<<sh;if(b<128)break;sh+=7;if(sh>=64)return -3;}}
        p+=row[0];while(j<np&&ps[j]<p)++j;
        if(j>=np || ps[j]!=p || row[2]+row[3]!=kills[j] || row[7]!=di[j] || row[8]!=dx[j])return -4;
        if(has_raw && row[2]+row[4]!=raw[j])return -5;
        matched+=kills[j];
        if(mi[j]>pi||mx[j]>px){
            if(moves>=capacity)return -6;
            pi=std::max(pi,mi[j]);px=std::max(px,mx[j]);
            peaks[3*moves]=p;peaks[3*moves+1]=pi;peaks[3*moves+2]=px;++moves;
        }
    }
    I expected=0;for(U k:kills)expected+=k;
    return (matched==expected)?moves:-7;
}
