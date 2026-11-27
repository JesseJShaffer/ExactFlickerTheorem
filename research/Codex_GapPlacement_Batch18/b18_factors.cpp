#include <cstdint>
#include <algorithm>
#include <vector>
using I=int64_t;
// Emit ordered prime sources and exponents. Each row is one physical odd address.
extern "C" int segment(I first,int n,const uint32_t *primes,int num,I *f,uint8_t *e,int stride){
    std::vector<I> rem(n);std::vector<int> used(n,0);
    I hi=first+2*(n-1);
    for(int i=0;i<n;i++)rem[i]=first+2*i;
    for(int j=1;j<num;j++){
        I p=primes[j];if(p*p>hi)break;
        I q=((first+p-1)/p)|1;
        for(I i=(p*q-first)/2;i<n;i+=p){
            int slot=used[i]++;if(slot>=stride)return -1;
            f[i*stride+slot]=p;
            do{rem[i]/=p;++e[i*stride+slot];}while(rem[i]%p==0);
        }
    }
    for(int i=0;i<n;i++)if(rem[i]>1){
        int slot=used[i]++;if(slot>=stride)return -1;
        f[i*stride+slot]=rem[i];e[i*stride+slot]=1;
    }
    return *std::max_element(used.begin(),used.end());
}
