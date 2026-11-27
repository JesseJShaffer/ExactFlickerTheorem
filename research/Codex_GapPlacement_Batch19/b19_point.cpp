#include <vector>
#include <cstdint>
#include <algorithm>
using I=int64_t;
// All arrays use enclosing integers. The Jacobian factor is kept outside the
// exact integer convolution. This function touches only the unresolved D.
extern "C" void point(int Nmax,int count,const I* ds,const I* Ns,const I* sLo,const I* sHi,
                      const I* lg,const I* inv,const I* table,int mesh,I* result){
    std::vector<int> sp(Nmax+1),e(Nmax+1),rest(Nmax+1);
    for(int p=2;p<=Nmax;++p)if(!sp[p])for(int n=p;n<=Nmax;n+=p)if(!sp[n])sp[n]=p;
    std::vector<std::vector<int8_t>> chars(Nmax+1);
    for(int p=3;p<=Nmax;p+=2)if(sp[p]==p){
        chars[p].assign(p,-1);chars[p][0]=0;
        for(int j=1;j<=p/2;++j)chars[p][(I(j)*j)%p]=1;
    }
    for(int n=2;n<=Nmax;++n){
        int p=sp[n],t=n/p;e[n]=1;rest[n]=t;
        if(sp[t]==p){e[n]+=e[t];rest[n]=rest[t];}
    }
    const I Q=I(1)<<40,unit=10000000000LL;
    #pragma omp parallel for schedule(dynamic,16) num_threads(3)
    for(int i=0;i<count;++i){
        std::vector<int> r(Ns[i]+1),ch(Ns[i]+1);r[1]=1;
        int d=ds[i],a=d%8;ch[2]=d%2==0?0:(a==3?-1:1);
        for(int n=1;n<=Ns[i];++n){
            if(n>1){
                int p=sp[n];if(p==n && p!=2)ch[p]=chars[p][(p-d%p)%p];
                r[n]=r[rest[n]]*(ch[p]==1?1+e[n]:(ch[p]==0?1:1-e[n]%2));
            }
            if(!r[n])continue;
            // Translate by +8 before division to keep numerators nonnegative.
            I left=((lg[n-1]+sLo[i]+8*Q)*mesh)/Q;
            I right=((lg[n-1]+1+sHi[i]+8*Q)*mesh+Q-1)/Q;
            for(int k=0;k<2;++k){
                I L=table[4*right+2*k],U=table[4*left+2*k+1];
                result[4*i+2*k]+=r[n]*I((__int128(inv[n-1])*L)/unit);
                result[4*i+2*k+1]+=r[n]*I((__int128(inv[n-1]+1)*U+unit-1)/unit);
            }
        }
    }
}

