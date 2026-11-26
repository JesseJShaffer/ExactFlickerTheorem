#include <algorithm>
#include <array>
#include <cstdint>
#include <vector>
using I=int64_t;using U=uint32_t;using B=uint8_t;using H=uint16_t;using Wide=__int128_t;
static I ceildiv(I n,I p){return (n+p-1)/p;}
static I unit(I n){return n%2&&n%3;}
static I phase_inverse(I n,I p){
    I old=1,cur=0,a=n,b=p;
    while(b){I q=a/b,t=a-q*b;a=b;b=t;t=old-q*cur;old=cur;cur=t;}
    return (old%p+p)%p;
}
extern "C" I veto_rows(I E,I lo,I hi,const U* ps,I np,const U* owners,I nr,
                        const U* reflected,I ne,B* truth,I start,I ntruth,I* out){
    I limit=hi/5;
    std::vector<H> factor(limit+1);
    // Independent oracle phase enumerates the least-divisor table downward.
    for(I j=0;j<np;++j){
        I ix=truth?np-1-j:j,p=ps[ix];
        if(p*p>limit)continue;
        for(I k=p*p;k<=limit;k+=p)if(truth||!factor[k])factor[k]=p;
    }
    static const I wheels[]={0,7,11,13,17};
    I visits=0;
    for(I j=0;j<nr;++j){
        const I r=owners[j];
        if(E%r==0)continue;
        for(I s=0;s<ne;++s){
            const I ell=reflected[s]; if(r==ell)continue;
            I L=std::max(r,ceildiv(lo,r)),R=std::min(hi/r,(E-ell*ell)/r);
            if(R<L)continue;
            I phase=(E%ell)*phase_inverse(r%ell,ell)%ell;
            I first=L+(phase-L%ell+ell)%ell;
            I* a=out+((j*ne+s)*5)*5;
            for(I k=first;k<=R;k+=ell){
                if(!unit(k)||!unit(E-r*k))continue;
                I K=k,f=0,v=0;
                while(factor[K] && factor[K]<r){
                    I t=factor[K];if(!f)f=t;++v;
                    do{K/=t;}while(K%t==0);
                }
                if(K>1 && !factor[K] && K<r){if(!f)f=K;++v;}
                if(truth){
                    I b=E-r*k,index=(b-start)/2;
                    if(b<start||index>=ntruth||truth[index])return -1;
                }
                for(I z=0;z<5;++z){
                    I* h=a+5*z; ++h[0];++visits;
                    if(!f||f>wheels[z]){++h[1];h[2]+=v;}
                    if(truth){h[3]+=(v==0);h[4]+=v>0;}
                }
            }
        }
    }
    return visits;
}
static void put_upper(I x,I j,const U* ps,I n,const U* src,I ns,I lo,I hi,std::vector<U>& points){
    I p=ps[j];I from=std::max(p,ceildiv(lo,p)),to=hi/p;
    auto q=std::lower_bound(src,src+ns,from);
    for(;q<src+ns && *q<=to;++q)points.push_back(p*(*q));
}
static bool good(I e,I b){I a=e-b+420;return a%3&&a%5&&a%7;}
extern "C" void frozen_caps(const U* ps,I n,const U* src,I ns,I lo,I hi,I* counts,I* misses,
                             const U* rough,I nr,I* result){
    #pragma omp parallel for num_threads(4) schedule(dynamic,4)
    for(I j=0;j<n;++j){
        std::vector<U> v;put_upper(0,j,ps,n,src,ns,lo,hi,v);
        counts[j]=v.size();misses[j]=std::lower_bound(rough,rough+nr,I(ps[j])*ps[j])-rough;
        std::array<I,105> bases{};
        std::vector<std::array<I,4>> ledger(105);
        for(I lane=0;lane<105;++lane){
            I base=0;std::array<I,11> a{};std::array<I,13> b{};std::array<I,17> c{};
            for(U x:v)if(good(2*lane,x%210)){
                ++base;++a[x%11];++b[x%13];++c[x%17];
            }
            I ma=std::max<I>(0,*std::min_element(a.begin(),a.end())-1);
            I mb=std::max<I>(0,*std::min_element(b.begin(),b.end())-1);
            I mc=std::max<I>(0,*std::min_element(c.begin(),c.end())-1);
            std::array<I,4> removed={0,ma,std::max(ma,mb),std::max({ma,mb,mc})};
            for(I k=0;k<4;++k)result[(lane*n+j)*4+k]=std::min<I>(v.size(),base+3-removed[k]);
        }
    }
}
extern "C" void knapsack(const U* ps,I n,const I* misses,const I* caps,const I* cells,I nc,I* out){
    static const I scale=I(1)<<40;
    #pragma omp parallel for num_threads(4) schedule(dynamic,24)
    for(I j=0;j<nc;++j){
        I lane=cells[3*j],F=cells[3*j+1],Umax=cells[3*j+2];
        for(I b=0;b<4;++b){
            std::vector<std::pair<I,I>> chord; chord.reserve(n);
            for(I k=0;k<n;++k){
                I p=ps[k],H=caps[(lane*n+k)*4+b];
                if(!H)continue;
                I ell=std::max(H,F-misses[k]-1);
                I d=std::max<I>(0,(p-1)*H-ell);
                if(!d)continue;
                Wide num=Wide(scale)*d*d,den=Wide(F)*ell*(p-1)*H;
                I c=(num+den-1)/den;
                chord.emplace_back(c,H);
            }
            std::sort(chord.rbegin(),chord.rend());I pending=Umax,sum=0;
            for(auto [weight,in]:chord){
                I fill=std::min(pending,in);sum+=weight*fill;pending-=fill;
                if(!pending)break;
            }
            out[j*4+b]=sum;
        }
    }
}
extern "C" void rough_bank(const U* ps,I n,I lo,I width,I z,B* survivor){
    for(I j=1;j<n&&ps[j]<=z;++j){
        I p=ps[j],start=(p-lo%p)%p;if(start&1)start+=p;
        for(I k=std::max(start,p*p-lo)/2;k<width;k+=p)survivor[k]=0;
    }
}

