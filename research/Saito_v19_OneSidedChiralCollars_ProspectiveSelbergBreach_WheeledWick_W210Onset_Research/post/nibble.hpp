// Independent physical receiver on wheel-unit coordinates. Two positions share one byte.
#pragma once
#include <algorithm>
#include <array>
#include <cstdint>
#include <numeric>
#include <stdexcept>
#include <vector>

namespace nb {
using i64=long long;
struct Result { i64 C=0,S=0,tail=0,bad=0,least=0,equal=0; };
constexpr int wheel=2310, phi=480;
struct Prime {int value,period,slot;};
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
        if(wheel%p!=0)primes.push_back({p,(p/wheel)*phi,prefix[p%wheel]});
        if(i64(p)*p<=maxN)for(i64 t=i64(p)*p;t<=maxN;t+=2*p)strike[t/2]=1;
    }
    bank_limit=maxN;
}
inline i64 small_wheel_count(i64 x,int w){
    int full=0,part=0;
    for(int r=1;r<=w;r++)if(std::gcd(r,w)==1){full++;if(r<=x%w)part++;}
    return x/w*full+part;
}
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
        if(least>q){a.tail++;if(nh>2){a.bad++;if(!a.least)a.least=m;}}
    }
    validate(a);return a;
}
inline Result check(int n,int w,int q,bool mutate=false){
    if(n>bank_limit||q<=0||wheel%w!=0)throw std::runtime_error("nibble bounds");
    i64 L=i64(n)*n,U=L+2*n;int cube=icube(U);
    if(n<=100||q<=11||cube<=11)return tiny(n,w,q,mutate);
    const i64 base=rank_before(L+1);const int size=static_cast<int>(rank_before(U+1)-base);
    std::vector<unsigned char> flags((size+1)/2,0);
    Result a;
    // The wheel projection adds only composites with a first factor at most eleven.
    a.C=small_wheel_count(U,w)-small_wheel_count(L,w)-size;
    // A bad candidate has a second-smallest factor at most sqrt(U/(q+1)).
    const int interest=std::max({q,cube,iroot(U/(q+1))});
    size_t head=0;
    for(;head<primes.size()&&primes[head].value<=std::min(n,interest);head++){
        const auto pr=primes[head];int p=pr.value;
        i64 qr=rank_before(L/p+1);int k=qr%phi;
        int at=static_cast<int>(rank_before(i64(p)*address(qr))-base);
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
                    if(m%(i64(p)*p)==0){state=3;a.bad++;if(!a.least||m<a.least)a.least=m;}
                }
                byte|=static_cast<unsigned char>(state<<shift);
            }else if(state==2){
                // Two head factors cannot alone attain an address above n^2.
                byte|=static_cast<unsigned char>(1<<shift);a.bad++;
                i64 m=address(base+at);if(!a.least||m<a.least)a.least=m;
            }
            at+=pr.period*steps[k]+delta[k];if(++k==phi)k=0;
        }
    }
    if(mutate&&!flags.empty())flags[0]|=15;
    for(auto b:flags)if(b&0xcc)throw std::runtime_error("corrupt nibble state");
    i64 new_hits=0;
    for(;head<primes.size()&&primes[head].value<=n;head++){
        const auto pr=primes[head];int p=pr.value;
        i64 qr=rank_before(L/p+1);int k=qr%phi;
        int at=static_cast<int>(rank_before(i64(p)*address(qr))-base);
        const auto &delta=increments[pr.slot];
        // Each still-unstruck multiple has a unique head factor: three factors
        // larger than the cube threshold would exceed U, two head factors <=n
        // would by themselves lie at or below L. The high pass can read only.
        while(at<size){
            new_hits+=((flags[at>>1]>>((at&1)*4))&15)==0;
            at+=pr.period*steps[k]+delta[k];if(++k==phi)k=0;
        }
    }
    a.C+=new_hits;a.S+=new_hits;a.tail+=new_hits;
    validate(a);return a;
}
}
