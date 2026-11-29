#include <cstdint>
#include <vector>
#include <algorithm>
using I=int64_t;
extern "C" void caps(I E,I d,I first,I n,const uint8_t* old,const uint32_t* P,I pc,
                     const I* cuts,I* result){
 I hi=E+d-first,lo=hi-2*(n-1);
 // For each head cutoff, surviving stock is visible only as counts in
 // aligned blocks of 240 physical units and the old donor residue modulo 30.
 for(int t=0;t<3;t++){
    I y=cuts[t],removed=0,raw=0,coarse=0;std::vector<uint8_t> active(old,old+n);
    I firstTile=first/240;
    std::vector<I> bucket(((first+2*n)/240-firstTile+1)*15);
    for(I j=1;j<pc && P[j]<=y;++j){
        I p=P[j];if(d%p==0)continue;
        I q=std::max(p,(lo+p-1)/p)|1;
        for(I v=p*q;v<=hi;v+=2*p){I ix=(hi-v)/2;if(active[ix]){active[ix]=0;++removed;}}
    }
    for(I i=0;i<n;++i)if(active[i]){
        I a=first+2*i;++bucket[(a/240-firstTile)*15+(a%30)/2];
    }
    std::vector<uint8_t> offered(n); std::vector<I> offers(bucket.size());
    for(I j=std::upper_bound(P,P+pc,y)-P;j<pc;++j){
        I p=P[j];if(p*p>hi)break;if(d%p==0)continue;
        I q=std::max(p,(lo+p-1)/p)|1;
        for(I v=p*q;v<=hi;v+=2*p,q+=2){
            ++raw;
            if((q%3==0 && q!=3)||(q%5==0 && q!=5)||(q%7==0 && q!=7)||
               (q%11==0 && q!=11)||(q%13==0 && q!=13))continue;
            I a=E+d-v;
            I b=(a/240-firstTile)*15+(a%30)/2;
            if(bucket[b]){
                ++coarse;I copy=(a-first)/2;
                if(!offered[copy]){offered[copy]=1;++offers[b];}
            }
        }
    }
    I bound=0;
    for(size_t j=0;j<bucket.size();++j)bound+=std::min(bucket[j],offers[j]);
    result[4*t]=removed;result[4*t+1]=raw;result[4*t+2]=coarse;result[4*t+3]=bound;
 }
}

