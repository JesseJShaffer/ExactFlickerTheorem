#include <cstdint>
#include <vector>
#include <algorithm>
#include <array>
using I=int64_t;using U=uint32_t;using Wide=__int128_t;
static std::vector<U> eligibility(const std::vector<U>& points,I M,bool audit){
    std::vector<U> h(M);
    if(!audit){
        for(U x:points)++h[x%M];
        for(I p:{3,5,7,11,13})if(M%p==0)
            for(I j=0;j<M/p;++j){
                U total=0;for(I k=j;k<M;k+=M/p)total+=h[k];
                for(I k=j;k<M;k+=M/p)h[k]=total-h[k];
            }
    }else{
        std::vector<I> alt(M);
        for(I d=1;d<=M;++d)if(M%d==0){
            std::vector<U> freq(d);
            for(U x:points)++freq[x%d];
            I sign=1;for(I p:{3,5,7,11,13})if(d%p==0)sign=-sign;
            for(I e=0;e<M;++e)alt[e]+=sign*freq[e%d];
        }
        for(I e=0;e<M;++e)h[e]=alt[e];
    }
    return h;
}
// For the audit, points come from independent segmented LPF/GPF factorization.
extern "C" void slide_caps(const U* owner,I n,const U* src,I ns,I lo,I hi,I M,
                      const U* sorted,I audit,const I* offsets,U* caps,U* baseline){
    #pragma omp parallel for num_threads(6) schedule(dynamic,8)
    for(I j=0;j<n;++j){
        I p=owner[j];std::vector<U> points;
        if(audit)points.assign(sorted+offsets[j],sorted+offsets[j+1]);
        else{
            I low=std::max(p,(lo+p-1)/p);
            auto q=std::lower_bound(src,src+ns,low);
            for(;q<src+ns&&*q<=hi/p;++q)points.push_back(p*(*q));
        }
        auto g7=eligibility(points,105,audit),g11=eligibility(points,1155,audit);
        std::vector<U> g13;if(M>1155)g13=eligibility(points,M,audit);
        for(I e=0;e<M;++e){
            U b7=std::min<U>(points.size(),g7[e%105]+3);
            if(e<105)baseline[e*n+j]=b7;
            U h=g11[e%1155],exc=(h<g7[e%105]);
            U b11=std::min(b7,h+3+exc);
            caps[e*n+j]=M==1155?b11:std::min(b11,g13[e]+3+exc+(g13[e]<h));
        }
    }
}
// The Max-U constraint is common to all owners, so decreasing any per-owner
// chord and capacity gives a valid fractional-knapsack upper bound.
extern "C" void solve_cells(const U* ps,I n,const I* missed,const U* caps,
                            const I* cells,I nc,I* out){
    constexpr I scale=I(1)<<40;
    #pragma omp parallel for num_threads(6) schedule(dynamic,32)
    for(I c=0;c<nc;++c){
        I lane=cells[3*c],F=cells[3*c+1],Umax=cells[3*c+2];
        std::vector<std::pair<I,U>> weights;weights.reserve(n);
        for(I j=0;j<n;++j){
            I p=ps[j],H=caps[lane*n+j];if(!H)continue;
            I ell=std::max(H,F-missed[j]-1);
            I surplus=std::max<I>(0,(p-1)*H-ell);if(!surplus)continue;
            Wide num=Wide(scale)*surplus*surplus,den=Wide(F)*ell*(p-1)*H;
            weights.emplace_back((num+den-1)/den,H);
        }
        std::sort(weights.rbegin(),weights.rend());I total=0;
        for(auto [slope,H]:weights){
            I fill=std::min<I>(Umax,H);total+=fill*slope;Umax-=fill;if(!Umax)break;
        }
        out[c]=total;
    }
}
