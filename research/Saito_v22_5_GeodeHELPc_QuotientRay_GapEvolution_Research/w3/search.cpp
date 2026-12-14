#include <algorithm>
#include <array>
#include <cstdint>
#include <ctime>
#include <fstream>
#include <gmpxx.h>
#include <immintrin.h>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
using U=std::uint64_t;
using I=std::int64_t;
constexpr U B=8192, BLOCK=32768, NS=8;
using Integer=mpz_class;
void check(bool ok){if(!ok)throw std::runtime_error("corridor invariant");}
U ns(){timespec t;check(clock_gettime(CLOCK_PROCESS_CPUTIME_ID,&t)==0);return U(t.tv_sec)*1000000000ULL+t.tv_nsec;}
U mod(const Integer& n,U p){return mpz_fdiv_ui(n.get_mpz_t(),p);}
U powmod(U a,U k,U p){U v=1;while(k){if(k&1)v=v*a%p;a=a*a%p;k>>=1;}return v;}
std::vector<U> bank(U end){
    std::vector<U> ps;
    for(U x=2;x<=end;x++){
        bool prime=true;
        for(U p:ps){if(p>x/p)break;if(x%p==0){prime=false;break;}}
        if(prime)ps.push_back(x);
    }
    return ps;
}
bool plausible(const Integer& x){return mpz_probab_prime_p(x.get_mpz_t(),24)!=0;}
bool fixed_policy(const Integer& center,I left,I right){
    const bool lower=plausible(center-left),upper=plausible(center+right);
    return lower && upper;
}
struct Walk{I a,b;U tested;bool found;};
Walk spill_policy(const Integer& center,I left,I right,U delta){
    I a=-left,b=right;U checks=0;
    while(a>=-left-I(4*delta)){checks++;if(plausible(center+a))break;a-=2;}
    while(b<=right+I(4*delta)){checks++;if(plausible(center+b))break;b+=2;}
    return {a,b,checks,a>=-left-I(4*delta) && b<=right+I(4*delta)};
}
struct Rule{U prime;std::array<U,NS> phase;};
int main(int argc,char** argv){
    if(argc==2 && std::string(argv[1])=="--partial-control"){
        Integer center;I left,right;std::cin>>center>>left>>right;
        auto a=spill_policy(center,left,right,left+right);check(a.found);
        std::cout<<fixed_policy(center,left,right)<<" "<<a.a<<" "<<a.b<<"\n";return 0;
    }
    if(argc==2 && std::string(argv[1])=="--controls"){
        auto a=spill_policy(120,5,5,10),b=spill_policy(120,7,7,14);
        check(!fixed_policy(120,5,5) && fixed_policy(120,7,7));
        check(a.found && b.found && a.a==-7 && a.b==7 && b.a==-7 && b.b==7);
        std::cout<<"fixed 1 spill 1 control gap 14\n";return 0;
    }
    check(argc==4);std::ifstream in(argv[1]);
    U count,delta,head;I left,right;Integer stride,base;
    in>>count>>delta>>left>>right>>head>>stride>>base;
    std::vector<I> offsets;I off;while(in>>off)offsets.push_back(off);
    check(offsets.size()>=NS && count && count<=100000000 && -left<offsets[0] && offsets[0]<right);
    std::ofstream csv(argv[2]),perf(argv[3]),accepted(std::string(argv[2])+".accepted",std::ios::binary);
    check(bool(csv)&&bool(perf)&&bool(accepted));
    std::vector<Rule> rules;
    for(U p:bank(B))if(p>head){
        U step=mod(stride,p);check(step!=0);
        U inv=powmod(step,p-2,p);check(inv*step%p==1);
        Rule rule{p,{}};
        for(U j=0;j<NS;j++)rule.phase[j]=(p-mod(Integer(base+offsets[j]),p))*inv%p;
        rules.push_back(rule);
    }
    std::vector<unsigned char> good(BLOCK),hit(BLOCK);
    U selected=0,checksum=0,voids=0,walltests=0,walktests=0;
    U fixed_ns=0,spill_ns=0,miss_due_walk=0,start=ns(),census=0,entered=0;
    std::vector<U> earlyfail(offsets.size());
    for(U lo=1;lo<=count;lo+=BLOCK){
        U len=std::min(BLOCK,count+1-lo);
        std::fill_n(good.begin(),len,255);
        for(U j=0;j<NS;j++){
            std::fill_n(hit.begin(),len,0);
            for(const Rule& rule:rules){
                U p=rule.prime;U ix=(rule.phase[j]+p-lo%p)%p;
                for(;ix<len;ix+=p)hit[ix]=255;
            }
            U i=0;
#ifdef __AVX2__
            for(;i+32<=len;i+=32){
                __m256i a=_mm256_loadu_si256(reinterpret_cast<const __m256i*>(&good[i]));
                __m256i b=_mm256_loadu_si256(reinterpret_cast<const __m256i*>(&hit[i]));
                _mm256_storeu_si256(reinterpret_cast<__m256i*>(&good[i]),_mm256_and_si256(a,b));
            }
#endif
            for(;i<len;i++)good[i]&=hit[i];
        }
        for(U i=0;i<len;i++)if(good[i]){
            U k=lo+i;selected++;checksum+=k;
            for(U j=0;j<4;j++)accepted.put(static_cast<char>((k>>(8*j))&255));
            Integer center=base+stride*k;
            check(center>Integer(B)*B+delta*5 && mpz_sizeinbase(center.get_mpz_t(),2)<=256);
            // Include a source convention check by direct cardinal address, independent of the phase sieve.
            if(selected%8192==1){
                for(U j=0;j<NS;j++){
                    auto x=center+offsets[j];bool found=false;
                    for(const auto& r:rules)if(!mod(x,r.prime)){found=true;break;}
                    check(found);
                }
            }
            bool open=false;
            for(U j=NS;j<offsets.size();j++){
                census++;
                if(plausible(center+offsets[j])){earlyfail[j]++;open=true;break;}
            }
            if(open)continue;
            voids++;
            U fstart=ns();bool fixed=fixed_policy(center,left,right);walltests+=2;
            fixed_ns+=ns()-fstart;
            U sstart=ns();auto walk=spill_policy(center,left,right,delta);
            spill_ns+=ns()-sstart;walktests+=walk.tested;
            if(!walk.found){miss_due_walk++;continue;}
            csv<<"V "<<k<<" "<<walk.a<<" "<<walk.b<<" "<<fixed<<"\n";entered++;
        }
    }
    U total_ns=ns()-start;
    check(std::accumulate(earlyfail.begin(),earlyfail.end(),U(0))+voids==selected && entered+miss_due_walk==voids);
    csv<<"S "<<count<<" "<<selected<<" "<<checksum<<" "<<census<<" "<<voids<<" "<<walltests<<" "<<walktests<<" "<<miss_due_walk<<"\n";
    perf<<total_ns-fixed_ns-spill_ns<<" "<<fixed_ns<<" "<<spill_ns<<"\n";
}
