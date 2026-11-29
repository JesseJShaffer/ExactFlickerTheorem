#include <algorithm>
#include <cassert>
#include <cstdint>
// All rows come from p*k placements. Output retains marginal offers before bank clipping.
extern "C" void place(int64_t lo,int n,int64_t d,int64_t y,const uint32_t* primes,int pc,
                      uint8_t* head,uint8_t* raw,uint8_t* fixed,uint8_t* full){
 int64_t hi=lo+2*(n-1);
 for(int j=1;j<pc;j++){
    int64_t p=primes[j];if(p*p>hi)break;
    int64_t k=std::max(p,(lo+p-1)/p)|1;
    for(int64_t v=p*k;v<=hi;v+=2*p,k+=2){
        int i=(v-lo)/2;
        if(p<=y){head[i]=1;continue;}
        if(d%p==0)continue;
        raw[i]++;
        if(k%3 && k%5 && k%7 && k%11 && k%13)fixed[i]++;
        // For y=floor(cuberoot(hi_local)) the relevant products satisfy v<(y+1)^3.
        // A lower prime divisor is either in head or an earlier tail column.
        if(!head[i] && raw[i]==1)full[i]=1;
    }
 }
}
