#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <vector>

using I = std::int64_t;
using U = std::uint32_t;
using B = std::uint16_t;
constexpr int group_count=7;
constexpr int output_count=9;

struct Site {
    std::array<B,7> primes{};
    std::uint8_t count=0, narrow_pairs=0, bucket=0;
};

I begin_ray(I p,I lo) {
    I first=std::max(p*p,((lo+p-1)/p)*p);
    return (first+(first%2==0?p:0)-lo)/2;
}

extern "C" int crossing(I lo,I hi,I a0,I a1,I e0,I target_count,
    const U* primes,I prime_count,const U* donor,I donor_count,I* result,U* lpf,I* gpf,std::uint8_t* multiplicity) {
    const I n=(hi-lo)/2+1;
    const I W=a1-a0+1;
    std::vector<Site> fields(n);
    std::vector<I> residual(n);
    for(I j=0;j<n;++j) residual[j]=lo+2*j;
    int tail0=0;
    while(tail0<prime_count && primes[tail0]<=7) ++tail0;
    const int N=prime_count-tail0;
    const U* p=primes+tail0;
    if(N<7 || N>65534) return 1;
    for(int k=0;k<prime_count;++k) {
        const I q=primes[k];
        if(q==2) continue;
        for(I j=begin_ray(q,lo);j<n;j+=q) {
            if(!lpf[j]) lpf[j]=q;
            gpf[j]=q;
            I r=residual[j];
            do { r/=q; } while(r%q==0);
            residual[j]=r;
            if(lpf[j]<=7) continue;
            auto& f=fields[j];
            if(f.count==7) return 2;
            for(int s=0;s<f.count;++s)
                f.narrow_pairs+=I(p[f.primes[s]])*q<=W;
            f.primes[f.count++]=k-tail0;
        }
    }
    for(I j=0;j<n;++j) {
        if(lpf[j]) gpf[j]=std::max(gpf[j],residual[j]);
        auto& f=fields[j];
        f.bucket=f.count ? std::min<int>(f.primes[0],6) : 6;
        multiplicity[j]=f.count;
    }
    std::vector<I>().swap(residual);
    std::array<std::vector<U>,105> phase;
    for(int j=0;j<105;++j) {
        const int e=2*j;
        auto& group=phase[j];
        for(I i=0;i<donor_count;++i) {
            const I a=a0+2*donor[i];
            const I b=210+e-a%210;
            if(b%3 && b%5 && b%7) group.push_back(donor[i]);
        }
    }
    #pragma omp parallel num_threads(10)
    {
        std::vector<U> hist(N*group_count);
        std::vector<I> prefix(N+1);
        #pragma omp for schedule(static)
        for(I j=0;j<target_count;++j) {
            const I E=e0+2*j;
            const I base=(E-a0-lo)/2;
            std::fill(hist.begin(),hist.end(),0);
            std::array<std::array<I,6>,group_count> sums{};
            for(auto idx:phase[(E%210)/2]) {
                const auto& f=fields[base-idx];
                const int b=f.bucket;
                const I m=f.count;
                auto& x=sums[b];
                ++x[0];
                x[1]+=m;
                if(m==0) { ++x[5]; continue; }
                x[2]+=m*(m-1)/2;
                x[3]+=m*(m-1)*(m-2)/6;
                x[4]+=f.narrow_pairs;
                U* h=hist.data()+b*N;
                for(int i=0;i<m;++i) ++h[f.primes[i]];
            }
            for(int k=6;k>=0;--k) {
                U* h=hist.data()+k*N;
                if(k<6) {
                    for(int a=0;a<6;++a) sums[k][a]+=sums[k+1][a];
                    for(int a=k+1;a<N;++a) h[a]+=h[a+N];
                }
                if(k==1) continue;
                I* out=result+(j*6+(k==0?0:k-1))*output_count;
                for(int a=0;a<6;++a) out[a]=sums[k][a];
                I square=0;
                prefix[k]=0;
                for(int a=k;a<N;++a) {
                    const I v=h[a];
                    square+=v*v;
                    prefix[a+1]=prefix[a]+v;
                }
                assert(prefix[N]==sums[k][1]);
                out[6]=(prefix[N]*prefix[N]-square)/2;
                const I cutoff=(E-a0)/p[k];
                int upper_rough=N-1,upper_window=N-1;
                I dense_rough=0,dense_window=0;
                for(int a=k;a<N;++a) {
                    while(upper_rough>a && I(p[a])*p[upper_rough]>cutoff) --upper_rough;
                    while(upper_window>a && I(p[a])*p[upper_window]>W) --upper_window;
                    if(upper_rough<=a && upper_window<=a) break;
                    const I v=h[a];
                    if(upper_rough>a) dense_rough+=v*(prefix[upper_rough+1]-prefix[a+1]);
                    if(upper_window>a) dense_window+=v*(prefix[upper_window+1]-prefix[a+1]);
                }
                out[7]=dense_rough; out[8]=dense_window;
            }
        }
    }
    return 0;
}
