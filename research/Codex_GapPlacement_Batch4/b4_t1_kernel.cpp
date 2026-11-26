#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <vector>
using I=std::int64_t;
using U=std::uint32_t;
using H=std::uint16_t;
using B=std::uint8_t;

static I ray_start(I q,I lo) {
    const I k=std::max(q,(lo+q-1)/q);
    return (q*(k+(k%2==0))-lo)/2;
}

extern "C" void clip_owners(I lo,I hi,const U* ps,I count,U* low,I* high,B* m) {
    const I n=(hi-lo)/2+1;
    std::vector<I> remain(n);
    for(I j=0;j<n;++j) remain[j]=lo+2*j;
    for(I k=1;k<count && I(ps[k])*ps[k]<=hi;++k) {
        const I q=ps[k];
        for(I j=ray_start(q,lo);j<n;j+=q) {
            if(!low[j]) low[j]=q;
            high[j]=q;
            ++m[j];
            I b=remain[j];
            do { b/=q; } while(b%q==0);
            remain[j]=b;
        }
    }
    for(I j=0;j<n;++j) if(low[j]) high[j]=std::max(high[j],remain[j]);
}

struct Site {
    std::array<H,8> ids{};
    B m=0,bucket=0;
};

extern "C" int shear(I lo,I hi,I a0,const I* targets,I target_count,
    const U* roots,I root_count,const U* bank,I bank_count,const I* anchors,I k_count,
    I* result,U* low,I* high,B* tail_mult) {
    const I n=(hi-lo)/2+1;
    const int K=anchors[k_count-1];
    const int N=root_count-4; // 2,3,5,7 are the complete prescreen.
    if(N<=K || N>65534 || lo<49) return 1;
    const U* p=roots+4;
    std::vector<int> map(K+1,-1);
    for(int j=0;j<k_count;++j) map[anchors[j]]=j;
    std::vector<Site> f(n);
    std::vector<I> remain(n);
    for(I j=0;j<n;++j) remain[j]=lo+2*j;
    for(I k=1;k<root_count && I(roots[k])*roots[k]<=hi;++k) {
        const I q=roots[k];
        for(I j=ray_start(q,lo);j<n;j+=q) {
            if(!low[j]) low[j]=q;
            high[j]=q;
            I b=remain[j];
            do { b/=q; } while(b%q==0);
            remain[j]=b;
            if(low[j]>7) {
                auto& x=f[j];
                if(x.m==8) return 2;
                x.ids[x.m++]=k-4;
            }
        }
    }
    for(I j=0;j<n;++j) {
        if(low[j]) high[j]=std::max(high[j],remain[j]);
        auto& x=f[j];
        tail_mult[j]=x.m;
        x.bucket=x.m?std::min<int>(x.ids[0],K):K;
    }
    std::vector<I>().swap(remain);
    std::array<std::vector<U>,105> eligible;
    std::array<bool,105> needed{};
    for(I j=0;j<target_count;++j) needed[targets[j]%210/2]=true;
    for(int r=0;r<105;++r) if(needed[r]) {
        auto& v=eligible[r];
        for(I j=0;j<bank_count;++j) {
            const I a=a0+2*bank[j];
            const int u=210+2*r-a%210;
            if(u%3 && u%5 && u%7) v.push_back(bank[j]);
        }
    }
    #pragma omp parallel num_threads(10)
    {
        std::vector<U> h(N*(K+1));
        std::vector<I> pref(N+1);
        std::vector<std::array<I,7>> groups(K+1);
        #pragma omp for schedule(static)
        for(I j=0;j<target_count;++j) {
            const I E=targets[j], upper=E-a0;
            const I base=(upper-lo)/2;
            std::fill(h.begin(),h.end(),0);
            std::fill(groups.begin(),groups.end(),std::array<I,7>{});
            for(U i:eligible[E%210/2]) {
                const auto& x=f[base-i];
                auto& g=groups[x.bucket];
                const I m=x.m;
                ++g[0]; g[1]+=m;
                if(!m) {
                    ++g[4];
                    g[5]+=((a0/2+i)%2)?-1:1;
                } else {
                    g[2]+=m*(m-1)/2;
                    g[3]+=m*(m-1)*(m-2)/6;
                    g[6]=std::max(g[6],m);
                    auto* row=h.data()+x.bucket*N;
                    for(int ii=0;ii<m;++ii) ++row[x.ids[ii]];
                }
            }
            for(int k=K;k>=0;--k) {
                U* row=h.data()+k*N;
                auto& g=groups[k];
                if(k<K) {
                    for(int t=0;t<6;++t) g[t]+=groups[k+1][t];
                    g[6]=std::max(g[6],groups[k+1][6]);
                    for(int t=k+1;t<N;++t) row[t]+=row[N+t];
                }
                if(map[k]<0) continue;
                I* out=result+(j*k_count+map[k])*9;
                std::copy(g.begin(),g.end(),out);
                pref[k]=0;
                I sq=0;
                for(int t=k;t<N;++t) {
                    const I sz=row[t];
                    sq+=sz*sz;
                    pref[t+1]=pref[t]+sz;
                }
                assert(pref[N]==g[1]);
                out[7]=(pref[N]*pref[N]-sq)/2;
                const I stop=upper/p[k];
                I dense=0;
                int right=N-1;
                for(int t=k;t<N;++t) {
                    while(right>t && I(p[t])*p[right]>stop) --right;
                    if(right<=t) break;
                    dense+=I(row[t])*(pref[right+1]-pref[t+1]);
                }
                out[8]=dense;
            }
        }
    }
    return 0;
}
