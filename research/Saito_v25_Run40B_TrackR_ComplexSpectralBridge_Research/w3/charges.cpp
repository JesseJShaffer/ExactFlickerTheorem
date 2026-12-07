// Source-only exact placed cofactor charges. Output is a stream of little-endian
// rows: N, five widths, then five groups of four charge counts.
#include <algorithm>

#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using u32=uint32_t; using u64=uint64_t; using u128=unsigned __int128;
constexpr int nf=5, nh=4;
struct Prime { u64 recip; u32 q; };
struct Row { u32 n; std::array<u32,nf> width; std::array<std::array<u32,nh>,nf> charge; };
static_assert(sizeof(Row)==(1+nf+nf*nh)*sizeof(u32));
// Lexicographic high/middle/low limbs, enough for 1,000,001^8.
using wide=std::array<u64,3>;
wide big_power(u32 a,int b){
    wide v={0,0,1};
    while(b--){u128 carry=0;for(int i=2;i>=0;--i){auto p=u128(v[i])*a+carry;v[i]=u64(p);carry=p>>64;}assert(!carry);}
    return v;
}
u128 power(u32 a,int b) {u128 v=1;while(b--)v*=a;return v;}
u32 rational_power(u32 n,int a,int b) {
    if(b==8){
        static thread_local u32 candidate=1;
        auto t=big_power(n,a);
        if(big_power(candidate,b)>t || big_power(candidate+100,b)<=t){
            u32 l=1,r=n+1;
            while(r-l>1){u32 m=(r+l)/2;if(big_power(m,b)<=t)l=m;else r=m;}
            candidate=l;return l;
        }
        while(big_power(candidate+1,b)<=t)++candidate;
        return candidate;
    }
    u128 t=power(n,a); u32 l=1,r=n+1;
    while(r-l>1){u32 m=(r+l)/2;if(power(m,b)<=t)l=m;else r=m;}
    return l;
}
int main(int argc,char**argv) {
    if(argc!=5)return 2; // first N, last N, stride, output file
    u32 begin=std::strtoul(argv[1],nullptr,10),lim=std::strtoul(argv[2],nullptr,10),step=std::strtoul(argv[3],nullptr,10);
    assert(begin>=2 && begin<=lim && lim<=1000000 && step);
    std::vector<bool> sieve(std::max(1000u,lim)+1);std::vector<Prime> ps;
    std::vector<u32> pi(sieve.size()),headpr;
    for(u32 p=2;p<sieve.size();++p){
        if(!sieve[p]) {
            ps.push_back({UINT64_MAX/p+1,p});if(p<=997)headpr.push_back(p);
            if(p<=lim/p)for(u32 j=p*p;j<sieve.size();j+=p)sieve[j]=true;
            // For small lim still sieve the fixed h-prefix.
            else if(lim<1000 && p*p<sieve.size())for(u32 j=p*p;j<sieve.size();j+=p)sieve[j]=true;
        }pi[p]=ps.size();
    }
    std::vector<Row> rows((lim-begin)/step+1);
    u32 wh[]={2,6,30,210,2310,30030,510510};
    // Exact maximum required cofactor over prescribed geometry; avoid oversized LPF storage.
    u64 top=10;
    for(u32 i=0;i<rows.size();++i){
        auto &row=rows[i];row.n=begin+i*step;const auto n=row.n;
        u32 W=*(std::upper_bound(wh,wh+7,n)-1);
        row.width={std::min(2*n,4*rational_power(n,1,2)+1),rational_power(n,2,3),rational_power(n,3,4),rational_power(n,7,8),W};
        u32 shortest=*std::min_element(row.width.begin(),row.width.end());
        top=std::max(top,u64(n+1)*(n+1)/(shortest+1)+2);
    }
    // 2,3,5 are immediate. Each coprime residue costs one byte per 30-block.
    std::array<u32,30> ix{},direct{};
    u32 cnt=0;for(u32 i=0;i<30;++i){
        if(i%2==0)direct[i]=1;else if(i%3==0)direct[i]=2;else if(i%5==0)direct[i]=3;
        else ix[i]=cnt++;
    }
    std::vector<unsigned char> least((top/30+1)*8,255);
    for(u32 j=3;j<headpr.size();++j){
        u32 p=headpr[j];for(u32 r=0;r<30;++r)if(!direct[r]){
            u32 x=p*r,start=x/30*8+ix[x%30];
            for(u64 pos=start;pos<least.size();pos+=p*8)if(least[pos]==255)least[pos]=j+1;
        }
    }
    auto rank=[&](u64 u){u32 r=u%30;return direct[r]?direct[r]:u32(least[(u/30)*8+ix[r]]);};
    #pragma omp parallel for num_threads(2) schedule(dynamic,128)
    for(u32 i=0;i<rows.size();++i){
        auto &row=rows[i];const u32 n=row.n;const u64 center=u64(n)*(n+1),wall=u64(n)*n+1;
        const auto &w=row.width;u32 W=w[4];u64 prim_a=(wall+W-1)/W*W;
        const u32 dh=rational_power(n,1,4);
        std::array<std::array<u32,4>,nf> g{};
        for(int f=0;f<nf;++f){g[f]={pi[std::min(97u,w[f])],pi[std::min(251u,w[f])],pi[std::min(997u,w[f])],pi[std::min(dh,w[f])]};}
        // The nearest multiple of q works for every centered length < q.
        // For the shell-clipped tiny pronic frames L=2N and there is no tail.
        u32 min_center=*std::min_element(w.begin(),w.begin()+4),max_center=*std::max_element(w.begin(),w.begin()+4);
        auto record=[&](int f,u32 class_index){for(int j=0;j<nh;++j)row.charge[f][j]+=class_index>g[f][j];};
        for(u32 j=pi[min_center];j<pi[n];++j){
            const auto s=ps[j];u32 q=s.q;u64 u=u128(center)*s.recip>>64;
            u32 rem=center-u*q,required;
            if(rem<=q/2)required=2*rem;else{++u;required=2*(q-rem)+1;}
            if(required>max_center)continue;
            bool valid=false;
            for(int f=0;f<4;++f)valid|=(w[f]>=required && w[f]<q);
            if(!valid)continue;
            u32 k=rank(u);if(k<=pi[std::min(dh,min_center)])continue;
            for(int f=0;f<4;++f)if(w[f]>=required && w[f]<q)record(f,k);
        }
        for(u32 j=pi[W];j<pi[n];++j){
            const auto s=ps[j];u64 u=(u128(prim_a-1)*s.recip>>64)+1;
            if(u*s.q<prim_a+W)record(4,rank(u));
        }
    }
    FILE*f=std::fopen(argv[4],"wb");if(!f)return 3;
    if(fwrite(rows.data(),sizeof(Row),rows.size(),f)!=rows.size())return 4;
    return std::fclose(f);
}
