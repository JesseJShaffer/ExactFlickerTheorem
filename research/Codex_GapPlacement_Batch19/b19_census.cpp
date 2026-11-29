#include <algorithm>
#include <array>
#include <vector>
#include <cstdint>
#include <cstdlib>
using I=int64_t;
static const int rail[4]={0,3,4,7};
static std::vector<std::array<std::vector<int8_t>,4>> masks;
// For each odd divisor j, chi_{-D}(j) repeats on i modulo j at D=8i+r.
extern "C" void init_masks(int N){
    masks.clear();masks.resize(N+1);
    for(int j=1;j<=N;j+=2){
        int p=3;
        while(p*p<=j && j%p)p+=2;
        if(p*p>j)p=j;
        std::vector<int8_t> leg(p,-1);
        if(j>1){leg[0]=0;for(int t=1;t<=p/2;t++)leg[t*t%p]=1;}
        for(int r=0;r<4;++r){
            auto &a=masks[j][r];a.resize(j);
            if(j==1){a[0]=1;continue;}
            auto &sm=masks[j/p][r];
            for(int t=0;t<j;++t)a[t]=sm[t%(j/p)]*leg[(p-(8*t+rail[r])%p)%p];
        }
    }
}
// U_n is an individual, nonnegative upper weight; moving to divisor columns is exact.
extern "C" void census_bin(int lo,int hi,int N,const I* weights,const I* thresholds,
                           const int32_t* h,const uint8_t* fundamental,uint8_t* flags,I tail){
    std::vector<std::array<I,2>> div(N+1);
    for(int j=1;j<=N;++j)for(int n=j;n<=N;n+=j){
        div[j][0]+=weights[2*(n-1)];div[j][1]+=weights[2*(n-1)+1];
    }
    #pragma omp parallel for num_threads(4)
    for(int r=0;r<4;++r){
        int first=(lo+7-rail[r])/8,last=(hi-rail[r])/8;
        if(first>last)continue;
        int cnt=last-first+1;std::vector<I> sum0(cnt),sum2(cnt);
        int chi2=r==1?-1:(r==3?1:0);
        for(int j=1;j<=N;j+=2){
            I x=div[j][0],y=div[j][1];int sig=chi2;
            for(int t=2*j;sig && t<=N;t*=2,sig*=chi2){x+=sig*div[t][0];y+=sig*div[t][1];}
            const auto &a=masks[j][r];int pos=first%j;
            for(int k=0;k<cnt;){
                int len=std::min(cnt-k,j-pos);
                for(int i=0;i<len;++i){sum0[k+i]+=x*a[pos+i];sum2[k+i]+=y*a[pos+i];}
                k+=len;pos=0;
            }
        }
        for(int i=0;i<cnt;++i){
            int d=8*(first+i)+rail[r];
            if(d<lo||d>hi||!fundamental[d])continue;
            I w=d==3?6:(d==4?4:2);
            if(w*(sum0[i]+tail)>=h[d]*thresholds[0])flags[d]|=1;
            if(w*(sum2[i]+tail)>=h[d]*thresholds[1])flags[d]|=2;
        }
    }
}

