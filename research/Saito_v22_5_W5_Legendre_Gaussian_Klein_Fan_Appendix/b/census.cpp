#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using u64 = uint64_t;
using u32 = uint32_t;
constexpr std::array<int,5> depths{0,1,2,4,8};
constexpr int max_rank=12;
struct Slot {
    u64 residual;
    unsigned char singles{}, even_groups{}, odd_groups{}, square_depth{}, shared{}, rank{}, omega{}, minus{}, total_minus{};
    unsigned short repr_mask{};
    void add(u64 p, int e, u64 m) {
        assert(p>=3 && e>0);
        if (p<=m/p) ++rank;
        omega+=e;
        if (p%4==3) { minus+=e; ++total_minus; }
        if(e==1) ++singles;
        else if(e%2==0) {++even_groups; square_depth+=e/2;}
        else {++odd_groups; if(e>3){++shared; square_depth+=(e-3)/2;}}
    }
    int species() const {
        if(!omega) return 0;
        if(!even_groups && !odd_groups) return singles==1?1:2;
        if(!singles && !odd_groups) return even_groups==1?(square_depth==1?3:4):5;
        if(!singles && !even_groups) return odd_groups==1?(!shared?6:square_depth==1?7:8):9;
        if(singles && even_groups && !odd_groups) return 10;
        if(singles && !even_groups && odd_groups) return 11;
        return !singles?12:13;
    }
};
struct Hist {
    std::array<u64,14> sp{};
    std::array<u64,max_rank+1> ranks{};
    u64 s_pp{},s_mm{},s_pp_sq{},s_mm_sq{},minus_bearing{},multiplicity{},multi{},atleast3{},max_reps{};
    void add(const Slot &x,int reps) {
        const int s=x.species(); ++sp[s];
        assert((x.rank==0)==(s==1)); assert(x.rank<=max_rank && x.minus%2==0);
        ++ranks[x.rank]; minus_bearing+=x.total_minus>0;
        if(x.omega==2){assert(x.minus==0 || x.minus==2); (x.minus?s_mm:s_pp)++;
            if(s==3) (x.minus?s_mm_sq:s_pp_sq)++; }
        multiplicity+=reps; multi+=reps>=2; atleast3+=reps>=3;
        max_reps=std::max<u64>(max_reps,reps);
    }
    void dump(int N,int J) const {
        std::cout<<N<<' '<<J;
        for(u64 v:sp)std::cout<<' '<<v;
        for(u64 v:ranks)std::cout<<' '<<v;
        std::cout<<' '<<s_pp<<' '<<s_mm<<' '<<s_pp_sq<<' '<<s_mm_sq<<' '<<minus_bearing<<' '<<multiplicity<<' '<<multi<<' '<<atleast3<<' '<<max_reps<<'\n';
    }
};
u64 isq(u64 n){u64 lo=0,hi=1;while(hi<=n/hi)hi*=2;while(hi-lo>1){u64 m=(lo+hi)/2;if(m<=n/m)lo=m;else hi=m;}return lo;}
std::vector<u32> prime_bank(int high){
    std::vector<bool> sieve(high+1,true);std::vector<u32> ps;
    for(int i=2;i<=high;i++) if(sieve[i]){ps.push_back(i);if(i<=high/i) for(int q=i*i;q<=high;q+=i) sieve[q]=false;}
    return ps;
}
void shell(int N,const std::vector<u32> &ps){
    const u64 L=u64(N)*N,U=L+2*N,base=L+1+((1+4-(L+1)%4)%4);
    size_t count=base>U?0:(U-base)/4+1;
    std::vector<Slot> slots(count);
    for(size_t i=0;i<count;i++)slots[i].residual=base+4*i;
    for(u64 q:ps){if(q==2)continue;if(q>U/q)break;
        u64 m=(base+q-1)/q*q;while(m%4!=1)m+=q;
        for(;m<=U;m+=4*q){u64 idx=(m-base)/4;assert(idx<count);auto &x=slots[idx];int e=0;while(x.residual%q==0){x.residual/=q;++e;}x.add(q,e,m);}}
    std::array<Hist,6> h{};
    for(int j=0;j<=8;j++){
        const int signed_a=N-j;
        const u64 a=std::abs(signed_a),aa=a*a; if(aa>L)continue;
        for(u64 k=isq(L-aa)+1;k<=isq(U-aa);k++){
            if((k+a)%2==0 || std::gcd(k,a)!=1)continue;
            const u64 m=aa+k*k;assert(m>L && m<=U && m%4==1);
            const u64 i=(m-base)/4;assert(i<count);slots[i].repr_mask|=1U<<j;
        }
    }
    for(size_t i=0;i<count;i++){
        auto &x=slots[i];const u64 m=base+4*i;
        if(x.residual>1)x.add(x.residual,1,m);
        h[0].add(x,0);
        if(x.repr_mask){assert(x.total_minus==0);for(size_t d=0;d<depths.size();d++){
            int mask=x.repr_mask&((1U<<(depths[d]+1))-1);if(mask)h[d+1].add(x,__builtin_popcount((unsigned)mask));}}
    }
    h[0].dump(N,-1);for(size_t d=0;d<depths.size();d++)h[d+1].dump(N,depths[d]);
}
int main(int argc,char**argv){if(argc<3 ||argc%2!=1)return 2;
    int hi=0;for(int i=2;i<argc;i+=2)hi=std::max(hi,std::atoi(argv[i]));auto ps=prime_bank(hi);
    for(int i=1;i<argc;i+=2){int lo=std::atoi(argv[i]),end=std::atoi(argv[i+1]);if(lo<1||end<lo)return 2;for(int n=lo;n<=end;n++)shell(n,ps);}
}
