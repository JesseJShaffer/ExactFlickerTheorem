#include <algorithm>
#include <cstdint>
#include <vector>
using I=int64_t;using U=uint32_t;using W=uint64_t;using B=uint8_t;
// Independently decode the translated masks. For small shells, enumerate every
// live residue to check the global greedy maximum and its tie-break.
extern "C" I verify_phases(I first,I n,const U* primes,I stages,const U* phases,
                           B* live,I exact,I schedule){
    I count=0,total=0;
    for(I i=0;i<n;++i)count+=!!live[i];
    for(I j=0;j<stages;++j){
        const I p=primes[j],phase=phases[j];
        if(!count || phase>=p || p*p>first)return -1;
        if(exact){
            std::vector<U> freq(p);
            for(I k=0;k<n;++k)if(live[k])++freq[(first+2*k)%p];
            if(std::max_element(freq.begin(),freq.end())-freq.begin()!=phase)return -2;
        }
        I first_hit=(phase-first%p+p)%p;
        if(first_hit&1)first_hit+=p;
        I before=count;
        for(I k=first_hit/2;k<n;k+=p){count-=!!live[k];live[k]=0;}
        if(schedule==1 && count==before)return -3;
        total+=before-count;
    }
    return total;
}
static W word(W &state){
    W x=(state+=0x9e3779b97f4a7c15ULL);
    x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;x=(x^(x>>27))*0x94d049bb133111ebULL;
    return x^(x>>31);
}
extern "C" void random_residues(const U* ps,I n,W state,U* output){
    for(I i=0;i<n;++i){W p=ps[i],x=word(state);const W lim=(W(0)-p)%p;
        while(x<lim)x=word(state);
        output[i]=x%p;
    }
}

