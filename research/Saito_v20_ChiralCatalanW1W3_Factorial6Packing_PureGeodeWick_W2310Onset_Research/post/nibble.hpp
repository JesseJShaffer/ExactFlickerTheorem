// Independent physical receiver on wheel-unit coordinates. Two positions share one byte.
#pragma once
#include <algorithm>
#include <cstring>
#if defined(__x86_64__)
#include <immintrin.h>
#endif
#include <array>
#include <cstdint>
#include <numeric>
#include <stdexcept>
#include <vector>

namespace nb {
using i64=uint64_t;
struct Result { i64 C=0,S=0,tail=0,bad=0,least=0,equal=0,plus=0,minus=0; };
constexpr int wheel=2310, phi=480;
struct Prime {int value,period,slot;uint64_t reciprocal;};
inline std::array<int,wheel> next_gap{}, next_slot{};
inline std::vector<unsigned char> initial[2];
inline bool initialized=false;
inline std::vector<Prime> primes;
inline std::array<int,phi> residues{},steps{};
inline std::array<int,wheel+1> prefix{};
inline std::array<std::array<short,phi>,phi> increments{};
inline int bank_limit=0;
inline i64 rank_before(i64 x){return x/wheel*phi+prefix[x%wheel];}
inline i64 address(i64 rank){return rank/phi*wheel+residues[rank%phi];}
inline void init(int maxN){
    if(maxN<=bank_limit)return;
    int count=0;
    for(int r=0;r<wheel;r++){
        prefix[r]=count;
        if(std::gcd(r,wheel)==1)residues[count++]=r;
    }
    prefix[wheel]=count;
    if(count!=phi)throw std::runtime_error("nibble wheel cardinality");
    for(int i=0;i<phi;i++)steps[i]=(i+1==phi?wheel+residues[0]:residues[i+1])-residues[i];
    for(int i=0;i<phi;i++)for(int j=0;j<phi;j++){
        i64 a=i64(residues[i])*residues[j],b=a+i64(residues[i])*steps[j];
        increments[i][j]=static_cast<short>(rank_before(b)-rank_before(a));
    }
    std::vector<unsigned char> strike(maxN/2+1);primes.clear();
    for(int p=3;p<=maxN;p+=2)if(!strike[p/2]){
        if(wheel%p!=0)primes.push_back({p,(p/wheel)*phi,prefix[p%wheel],UINT64_MAX/uint64_t(p)+1});
        if(i64(p)*p<=maxN)for(i64 t=i64(p)*p;t<=maxN;t+=2*p)strike[t/2]=1;
    }
    for(int r=0;r<wheel;r++){
        auto it=std::lower_bound(residues.begin(),residues.end(),r);
        next_slot[r]=it==residues.end()?0:int(it-residues.begin());
        next_gap[r]=(it==residues.end()?wheel+residues[0]:*it)-r;
    }
    if(!initialized){
        constexpr size_t cycle=phi*13*17*19;
        for(size_t odd=0;odd<=1;odd++){
            initial[odd].resize(cycle/2);
            for(size_t b=0;b<cycle/2;b++){
                auto marked=[](i64 n){return n%13==0||n%17==0||n%19==0;};
                initial[odd][b]=marked(address(2*b+odd))|(int(marked(address(2*b+odd+1)))<<4);
            }
        }initialized=true;
    }
    bank_limit=maxN;
}
inline i64 small_wheel_count(i64 x,int w){
    int full=0,part=0;
    for(int r=1;r<=w;r++)if(std::gcd(r,w)==1){full++;if(r<=x%w)part++;}
    return x/w*full+part;
}
inline void valid_byte(unsigned char b){if(b & 0xcc)throw std::runtime_error("corrupt nibble state");}
inline void compress_portable(const std::vector<unsigned char>& flags,std::vector<uint64_t>& used){
    for(size_t k=0;k<flags.size();k++){
        auto b=flags[k];valid_byte(b);
        used[k>>5]|=uint64_t((b%16!=0)+2*(b/16!=0))<<(2*(k%32));
    }
}
#if defined(__x86_64__)
__attribute__((target("bmi2"))) inline void compress_fast(const std::vector<unsigned char>& flags,std::vector<uint64_t>& used){
    size_t k=0;
    for(;k+8<=flags.size();k+=8){
        uint64_t word;std::memcpy(&word,flags.data()+k,8);
        if(word&0xccccccccccccccccULL)throw std::runtime_error("corrupt nibble state");
        used[k>>5]|=_pext_u64(word|(word>>1),0x1111111111111111ULL)<<(2*(k%32));
    }
    for(;k<flags.size();++k){auto b=flags[k];valid_byte(b);used[k>>5]|=uint64_t((b%16!=0)+2*(b/16!=0))<<(2*(k%32));}
}
#endif
inline void validate(const Result& a){
    if(!a.C || 10*a.tail>a.C || 10*(a.tail+a.equal)<=a.C)
        throw std::runtime_error("independent wheel did not validate the proposed strict quantile");
}
inline int icube(i64 u){
    int a=0,b=1;while(i64(b)*b*b<=u)b*=2;
    while(a+1<b){int k=(a+b)/2;if(i64(k)*k*k<=u)a=k;else b=k;}
    return a;
}
inline int iroot(i64 u){
    int a=0,b=1;while(i64(b)*b<=u)b*=2;
    while(a+1<b){int k=(a+b)/2;if(i64(k)*k<=u)a=k;else b=k;}
    return a;
}
inline Result tiny(int n,int w,int q,bool mutate){
    if(mutate)throw std::runtime_error("corrupt nibble state");
    Result a;i64 L=i64(n)*n,U=L+2*n;
    for(i64 m=L+1;m<=U;m++)if(std::gcd(m,i64(w))==1){
        i64 v=m,least=0;int nh=0;
        for(int p=2;i64(p)*p<=v;p++)while(v%p==0){if(!least)least=p;v/=p;nh++;}
        if(v>1)nh++;
        if(nh<2)continue;
        a.C++;a.S+=least*least*least>U;a.equal+=least==q;
        if(least>q){a.tail++;if(nh>2){a.bad++;(m%4==1?a.plus:a.minus)++;if(!a.least)a.least=m;}}
    }
    validate(a);return a;
}
inline Result check(int n,int w,int q,bool mutate=false){
    if(n>bank_limit||q<=0||wheel%w!=0)throw std::runtime_error("nibble bounds");
    i64 L=i64(n)*n,U=L+2*n;int cube=icube(U);
    if(n<=100||q<=11||cube<=11)return tiny(n,w,q,mutate);
    const i64 base=rank_before(L+1);const i64 size=rank_before(U+1)-base;
    std::vector<unsigned char> flags((size+1)/2,0);
    if(mutate&&!flags.empty()){ flags[0]|=15; valid_byte(flags[0]); }
    Result a;
    // The wheel projection adds only composites with a first factor at most eleven.
    a.C=small_wheel_count(U,w)-small_wheel_count(L,w)-size;
    // A bad candidate has a second-smallest factor at most sqrt(U/(q+1)).
    const int interest=std::max({q,cube,iroot(U/(q+1))});
    size_t head=0;
    auto first=[&](const Prime&pr,int& k){
        i64 t=static_cast<i64>((__uint128_t(L)*pr.reciprocal)>>64);
        t+=1-(t*pr.value>L);
        int r=t%wheel;k=next_slot[r];
        return i64(pr.value)*(t+next_gap[r]);
    };
    const int small=std::min(q-1,cube);
    if(small>=19){
        for(uint64_t p:{13,17,19})for(uint64_t x:{L,U})
            if((x/wheel)*wheel+x%wheel!=p*(x/p)+x%p)throw std::runtime_error("endpoint identity");
        constexpr size_t cycle=phi*13*17*19;
        const auto& pattern=initial[base&1];size_t j=(base%cycle)/2;
        for(size_t offset=0;offset<flags.size();){
            auto count=std::min(flags.size()-offset,pattern.size()-j);
            std::copy_n(pattern.begin()+j,count,flags.begin()+offset);
            offset+=count;j=0;
        }
        head=3;
    }
    struct Cursor {i64 pos;int k;};
    std::vector<Cursor> positions;size_t startPrime=head;
    for(;head<primes.size()&&primes[head].value<=std::min(n,small);head++){
        const auto&pr=primes[head];int k;i64 product=first(pr,k);
        for(i64 x:{L,U})if((x/wheel)*wheel+x%wheel!=i64(pr.value)*(x/pr.value)+x%pr.value)throw std::runtime_error("endpoint identity");
        positions.push_back({rank_before(product)-base,k});
    }
    constexpr size_t block=1<<19;
    for(size_t pos=0;pos<size;pos+=block){
        i64 stop=std::min(size,pos+block);
        for(size_t t=0;t<positions.size();t++){
            auto cursor=positions[t];if(cursor.pos>=stop)continue;
            const auto&pr=primes[startPrime+t];const auto&delta=increments[pr.slot];
            int k=cursor.k;i64 at=cursor.pos;
            do{
                flags[at>>1]|=static_cast<unsigned char>(1u<<((at&1)*4));
                at+=i64(pr.period)*steps[k]+delta[k];if(++k==phi)k=0;
            }while(at<stop);
            positions[t]={at,k};
        }
    }
    if(size&1)flags.back()&=15;
    // Two one-bit markers per byte before the chiral states are populated.
    size_t i=0;for(;i+8<=flags.size();i+=8){
        uint64_t word;__builtin_memcpy(&word,flags.data()+i,8);a.C+=__builtin_popcountll(word);
    }
    for(;i<flags.size();i++)a.C+=__builtin_popcount(flags[i]);
    for(;head<primes.size()&&primes[head].value<=std::min(n,interest);head++){
        const auto pr=primes[head];int p=pr.value;
        for(i64 x:{L,U})if((x/wheel)*wheel+x%wheel!=i64(p)*(x/p)+x%p)throw std::runtime_error("endpoint identity");
        int k;i64 prod=first(pr,k);if(prod>U)continue;
        i64 at=rank_before(prod)-base;
        const auto &delta=increments[pr.slot];
        bool ambiguous=q<p && p<=cube;
        while(at<size){
            auto &byte=flags[at>>1];const int shift=(at&1)*4;
            int state=(byte>>shift)&15;
            if(state==0){
                a.C++;a.S+=p>cube;a.tail+=p>q;a.equal+=p==q;
                state=ambiguous?2:1;
                if(ambiguous){
                    i64 m=address(base+at);
                    if(m%(i64(p)*p)==0){state=3;a.bad++;(m%4==1?a.plus:a.minus)++;if(!a.least||m<a.least)a.least=m;}
                }
                byte|=static_cast<unsigned char>(state<<shift);
            }else if(state==2){
                // Two head factors cannot alone attain an address above n^2.
                byte|=static_cast<unsigned char>(1<<shift);a.bad++;
                i64 m=address(base+at);(m%4==1?a.plus:a.minus)++;if(!a.least||m<a.least)a.least=m;
            }
            at+=i64(pr.period)*steps[k]+delta[k];if(++k==phi)k=0;
        }
    }
    
    std::vector<uint64_t> occupied((size+63)/64);
#if defined(__x86_64__)
    if(__builtin_cpu_supports("bmi2"))compress_fast(flags,occupied);else
#endif
    compress_portable(flags,occupied);
    i64 new_hits=0;
    for(;head<primes.size()&&primes[head].value<=n;head++){
        const auto pr=primes[head];int p=pr.value;
        for(i64 x:{L,U})if((x/wheel)*wheel+x%wheel!=i64(p)*(x/p)+x%p)throw std::runtime_error("endpoint identity");
        int k;i64 prod=first(pr,k);if(prod>U)continue;
        i64 at=rank_before(prod)-base;
        const auto &delta=increments[pr.slot];
        // Each still-unstruck multiple has a unique head factor: three factors
        // larger than the cube threshold would exceed U, two head factors <=n
        // would by themselves lie at or below L. The high pass can read only.
        while(at<size){
            new_hits+=((occupied[at>>6]>>(at&63))&1u)==0;
            at+=i64(pr.period)*steps[k]+delta[k];if(++k==phi)k=0;
        }
    }
    a.C+=new_hits;a.S+=new_hits;a.tail+=new_hits;
    validate(a);return a;
}
}
