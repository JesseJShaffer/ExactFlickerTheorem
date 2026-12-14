#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <iterator>
#include <string>
#include <numeric>
#include <stdexcept>
#include <vector>
using I=std::int64_t;
using U=std::uint64_t;
constexpr int residues[8]={1,7,11,13,17,19,23,29};
std::vector<int> primes,pi;
std::vector<I> primeCubes;
void init(int cap){
    std::vector<bool> sieve(cap+1,true);
    sieve[0]=sieve[1]=false;
    for(int p=2;p<=cap/p;p++)if(sieve[p])
        for(int q=p*p;q<=cap;q+=p)sieve[q]=false;
    pi.resize(cap+1);
    for(int p=2;p<=cap;p++){
        if(sieve[p])primes.push_back(p);
        pi[p]=primes.size();
    }
    for(int p:primes){if(p>20000)break;primeCubes.push_back(I(p)*p*p);}
}
int pc(I x){if(x>=I(pi.size())||x<0)throw std::runtime_error("prime count outside independently sieved interval");return pi[x];}
I rank30(I m){
    return 8*(m/30)+(std::upper_bound(residues,residues+8,int(m%30))-residues);
}
int residueBit(int r){
    auto k=std::lower_bound(residues,residues+8,r)-residues;
    assert(k<8&&residues[k]==r);return int(k);
}
int pop(const std::vector<U>& prime,I a,I b){
    int out=0;
    while(a<b){
        int lane=a%64,len=std::min(I(64-lane),b-a);
        U mask=len==64?~U(0):(U(1)<<len)-1;
        out+=__builtin_popcountll((prime[a/64]>>lane)&mask);a+=len;
    }
    return out;
}
std::vector<int> primeCounts(int low,int high){
    I left=I(low)*low,top=I(high+1)*(high+1)-1;
    I base=left/30,blocks=top/30-base+1;
    std::vector<U> bits((blocks+7)/8,~U(0));
    auto data=reinterpret_cast<unsigned char*>(bits.data());
    for(int p:primes){
        if(I(p)*p>top)break;
        if(p<7)continue;
        I firstq=std::max(I(p),(30*base+p-1)/p);
        for(int r:residues){
            I t=firstq+(30+r-firstq%30)%30;
            I block=I(p)*t/30-base;
            unsigned char mask=~(1U<<residueBit((p%30)*r%30));
            for(;block<blocks;block+=p)data[block]&=mask;
        }
    }
    std::vector<int> vals;
    for(int n=low;n<=high;n++){
        I L=I(n)*n,U=I(n+1)*(n+1)-1;
        vals.push_back(pop(bits,rank30(L)-8*base,rank30(U)-8*base));
    }
    return vals;
}
#include "nibble.hpp"
I wheelCount(I x,int w){
    if(w==30)return rank30(x);
    if(w==2)return (x+1)/2;
    return x/6*2+(x%6>=1)+(x%6>=5);
}
struct Tail{int count=0,bad=0;I first=0;};
void update(Tail &v,int count,I first){
    v.count+=count;v.bad+=count;
    if(first&&(v.first==0||first<v.first))v.first=first;
}
// Enumerate ordered factorizations only after two factors are fixed.
// Each prime choice is nondecreasing; no address factorization or LPF table is used.
void higher(Tail &t,I L,I U,I prefix,int i){
    for(int j=i;j<int(primes.size());j++){
        int p=primes[j];
        if(I(p)*p>U/prefix)break;
        I base=prefix*p;
        int low=pc(std::max(I(p-1),L/base)),high=pc(U/base);
        if(high>low)update(t,high-low,base*primes[low]);
        if(I(p)*p<=U/base)higher(t,L,U,base,j);
    }
}
struct Record{int n,w,q90,C,strict,bad;I first;int cubes,upper;};
Record evaluate(int n,int w,int primeCount){
    I L=I(n)*n,U=I(n+1)*(n+1)-1;
    int C=wheelCount(U,w)-wheelCount(L,w)-primeCount,budget=C/10;
    Tail acc;int cubes=0,upperBad=0;
    int ci=std::upper_bound(primeCubes.begin(),primeCubes.end(),L)-primeCubes.begin();
    for(;primeCubes.at(ci)<=U;ci++)if(w%primes[ci]){
        Tail t;higher(t,L,U,primes[ci],ci);
        if(t.bad!=1||t.first!=primeCubes[ci])throw std::logic_error("lower cube census");
        cubes+=t.bad;
    }
    // At the first strictly-above prime, even the least possible three-factor
    // product exceeds U. All larger least factors have a larger minimum.
    Tail u;higher(u,L,U,primes[ci],ci);upperBad=u.bad;
    if(upperBad)throw std::logic_error("upper cube census");
    for(int i=pc(n)-1;i>=0;i--){
        int p=primes[i];if(w%p==0)continue;
        // All cofactors of the two-factor addresses satisfy q>n>=p.
        int number=pc(U/p)-pc(L/p);
        Tail same;
        if(I(p)*p*p<=U)higher(same,L,U,p,i);
        if(acc.count+number+same.count>budget)return {n,w,p,C,acc.count,acc.bad,acc.first,cubes,upperBad};
        acc.count+=number;acc.count+=same.count;acc.bad+=same.bad;
        if(same.first&&(acc.first==0||same.first<acc.first))acc.first=same.first;
    }
    throw std::logic_error("rank not attained");
}
void emit(const Record&r){
    std::cout<<r.n<<','<<r.w<<','<<r.q90<<','<<r.C<<','<<r.strict<<','<<r.bad<<','<<r.first<<','<<r.cubes<<','<<r.upper<<'\n';
}
int main(int argc,char**argv){
    int upper=argc>1?std::stoi(argv[1]):150000;
    init(20000000);
    std::string mode=argc>2?argv[2]:"bits";
    if(mode=="cubes"){
        std::cout<<"N,W,p,cube\n";
        for(int w:{2,6,30})for(int n=32;n<=upper;n++){
            I L=I(n)*n,U=I(n+1)*(n+1)-1;
            int j=std::upper_bound(primeCubes.begin(),primeCubes.end(),L)-primeCubes.begin();
            for(;primeCubes.at(j)<=U;j++)if(w%primes[j]){
                Tail t;higher(t,L,U,primes[j],j);
                if(t.count!=1||t.first!=primeCubes[j])throw std::logic_error("cube catalog");
                std::cout<<n<<','<<w<<','<<primes[j]<<','<<t.first<<'\n';
            }
            Tail upperEdge;higher(upperEdge,L,U,primes[j],j);
            if(upperEdge.count)throw std::logic_error("upper edge");
        }
        return 0;
    }
    std::cout<<"N,W,q90,composites,strict_tail,strict_bad,first_bad,cubes,upper_bad\n";
    if(mode!="bits"&&mode!="nibbles")return 2;
    bool nibble=mode=="nibbles";
    int lo=32,step=48;
    std::vector<NibbleStats> tileStats((upper-lo)/step+1);
    std::vector<int> nr(upper+1);std::vector<Record> six(upper+1);
    #pragma omp parallel for schedule(dynamic,2)
    for(int start=lo;start<=upper;start+=step){
        int b=std::min(upper,start+step-1);
        auto cnt=nibble?primeCountsNibble(start,b,tileStats[(start-lo)/step]):primeCounts(start,b);
        for(int n=start;n<=b;n++){nr[n]=cnt[n-start];six[n]=evaluate(n,6,nr[n]);}
    }
    for(int n=lo;n<=std::min(4096,upper);n++)emit(evaluate(n,2,nr[n]));
    for(int n=lo;n<=upper;n++)emit(six[n]);
    NibbleStats stats;for(const auto& t:tileStats)stats.merge(t);
    for(int n:{4096,8192,16384,32768,65536,100000,131072,145000,150000,200000,262144}){
        int count=n<=upper?nr[n]:(nibble?primeCountsNibble(n,n,stats):primeCounts(n,n))[0];
        emit(evaluate(n,30,count));
    }
    if(nibble)std::cerr<<stats.slots<<" "<<stats.zero<<" "<<stats.multiple<<" "<<stats.checks<<"\n";
}
