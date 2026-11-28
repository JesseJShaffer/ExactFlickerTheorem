#include <algorithm>
#include <cstdint>
#include <vector>
#include <cassert>
using I=int64_t;
// (lower first-hit stage, upper first-hit stage) on complete physical radii.
// The last label is a prime self-header. Sub-half is a second projection.
extern "C" void ledger(I m,const int* primes,const unsigned char* labels,int count,int size,I* out){
    const I slots=(m-2)/2; // odd lower addresses 3 <= a < m
    const I block=1<<19;
    #pragma omp parallel for num_threads(3) schedule(dynamic)
    for(I off=0;off<slots;off+=block){
        I n=std::min(block,slots-off),lower=3+2*off,upper=2*m-lower;
        std::vector<unsigned char> lo(n,size-1),hi(n,size-1);
        auto fill=[&](I first,std::vector<unsigned char>& arm){
            I last=first+2*(n-1);
            for(int i=0;i<count;i++){
                I p=primes[i];
                if(p*p>last)break;
                I k=std::max(p,(first+p-1)/p)|1;
                for(I j=(k*p-first)/2;j<n;j+=p)
                    if(arm[j]==size-1)arm[j]=labels[i];
            }
        };
        fill(lower,lo);fill(upper-2*(n-1),hi);
        std::vector<I> bins(2*size*size);
        for(I i=0;i<n;i++){
            int idx=lo[i]*size+hi[n-1-i];
            ++bins[idx];
            if(2*(lower+2*i)>m)++bins[size*size+idx];
        }
        #pragma omp critical
        for(size_t i=0;i<bins.size();i++)out[i]+=bins[i];
    }
}

