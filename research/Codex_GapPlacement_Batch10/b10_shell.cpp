#include <cstdint>
#include <algorithm>
#include <vector>
using I=int64_t;using U=uint32_t;using B=uint8_t;
extern "C" void caps(I lo,I hi,I z,I c,I cap,const U* ps,I n,I* out){
    const U* end=ps+n;
    const U* pp=std::upper_bound(ps,end,z),*qq=std::upper_bound(ps,end,c);
    for(int bank=0;bank<2;++bank){
        I minprod=hi+1;
        for(auto it=pp;it<qq;++it){
            I p=*it;auto q=bank?std::upper_bound(qq,end,cap/p):qq;
            if(q<end&&I(*q)*(*q)<=hi&&(bank||p*(*q)<=cap))minprod=std::min(minprod,p*(*q));
        }
        I* a=out+bank*5;a[0]=hi/minprod;
        // Descending odd k. Restrict q both by the open shell and q^2 <= pqk.
        for(I k=(a[0]-1)|1;k>=1 && !a[1];k-=2){
            for(auto it=pp;it<qq;++it){
                I p=*it,pk=p*k;
                I upper=std::min(pk,hi/pk);if(!bank)upper=std::min(upper,cap/p);
                if(hi/pk<*qq)break;
                I lower=(lo+pk-1)/pk;if(bank)lower=std::max(lower,cap/p+1);
                if(lower>upper)continue;
                auto q=std::lower_bound(qq,end,lower);
                if(q<end&&*q<=upper){a[1]=k;a[2]=p;a[3]=*q;a[4]=pk*(*q);break;}
            }
        }
    }
}
// Independent segmented first-owner census. Classical square-onset multiples run in reverse.
extern "C" void audit_segment(I first,I n,const U* ps,I np,I z,const B* state,U* deaths,U* hits,uint64_t* gpf){
    std::vector<U> owner(n),largest(n);
    std::vector<I> rem(n);
    for(I i=0;i<n;++i)if(state[i])rem[i]=first+2*i;
    I last=first+2*(n-1);
    auto upper=std::upper_bound(ps,ps+np,last,[&](I x,U p){return x<I(p)*p;});
    for(auto it=upper;it>ps+1;){
        I j=(--it)-ps,p=*it;if(p<=z)break;
        I a=std::max(p*p,first+(p-first%p)%p);a+=(a%2==0)*p;
        U count=0;
        for(I t=(a-first)/2;t<n;t+=p)if(state[t]){
            owner[t]=j;if(!largest[t])largest[t]=p;++count;
            do{rem[t]/=p;}while(rem[t]%p==0);
        }
        hits[j]+=count;
    }
    auto mix=[](uint64_t x){x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;return x^(x>>31);};
    for(I t=0;t<n;++t)if(owner[t]){
        ++deaths[owner[t]];
        I gp=std::max<I>(largest[t],rem[t]);
        *gpf+=mix(uint64_t(first+2*t)^mix(gp));
    }
}
extern "C" I verify_stream(const B* stream,I n,const U* ps,I np,const U* kill,const U* hits){
    I pos=0,p=0,j=0,seen=0;uint64_t counts=0;
    while(pos<n){
        uint64_t row[11]={};
        for(auto &x:row){
            unsigned sh=0;while(pos<n){B b=stream[pos++];x|=uint64_t(b&127)<<sh;if(b<128)break;sh+=7;if(sh>=64)return 1;}
        }
        p+=row[0];while(j<np&&ps[j]<p)++j;
        if(j>=np||ps[j]!=p||kill[j]!=row[2]||hits[j]!=row[2]+row[4]||row[3]||row[5]||row[6])return 2;
        counts+=hits[j];++seen;
    }
    for(I i=0;i<np;++i)counts-=hits[i];
    return counts?3:0;
}
