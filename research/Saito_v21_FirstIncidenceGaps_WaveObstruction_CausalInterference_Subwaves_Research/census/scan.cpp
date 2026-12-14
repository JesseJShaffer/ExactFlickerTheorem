#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <vector>
using U = std::uint64_t;
static_assert(std::endian::native == std::endian::little);
constexpr U wheel=30, limit=1000000000, extend=31623ULL*31623ULL-1;

U root(U n) {
    U lo=0, hi=std::min<U>(n,1ULL<<32);
    while(lo<hi) {
        U mid=lo+(hi-lo+1)/2;
        if(mid<=n/mid) lo=mid; else hi=mid-1;
    }
    return lo;
}
std::vector<U> source_bank(U upper) {
    const U top=root(upper);
    std::vector<bool> active(top+1,true);
    std::vector<U> primes, independent;
    for(U p=2;p<=top;++p) {
        if(active[p]) {
            primes.push_back(p);
            for(U x=p*p;x<=top;x+=p) active[x]=false;
        }
        bool ok=true;
        for(U q:independent) {
            if(q*q>p) break;
            if(p%q==0){ok=false;break;}
        }
        if(ok) independent.push_back(p);
    }
    if(primes!=independent) throw std::runtime_error("square-cutoff bank");
    return primes;
}
int main(int argc,char**argv) {
    if(argc!=2) return 2;
    const auto bank=source_bank(extend);
    std::array<U,wheel> slot{}, jump{};
    std::vector<U> residues;
    for(U r=0;r<wheel;++r) if(std::gcd(r,wheel)==1) {
        slot[r]=residues.size();
        residues.push_back(r);
    }
    for(U i=0;i<residues.size();++i)
        jump[residues[i]]=(residues[(i+1)%residues.size()]+wheel-residues[i])%wheel;
    constexpr U waves=32768;
    constexpr U span=waves*wheel;
    std::ofstream out(argv[1],std::ios::binary);
    if(!out) throw std::runtime_error("address file");
    std::vector<U> output;
    output.reserve(span);
    std::map<U,U> first,hist;
    U last=0, count=0,extended_count=0;
    auto emit=[&](U value){
        if(value<=last) throw std::logic_error("address ordering");
        if(value<=limit) {
            ++count;
            if(last) {U g=value-last;first.try_emplace(g,last);++hist[g];}
        }
        ++extended_count;
        output.push_back(value);last=value;
    };
    for(U start=0;start<=extend;start+=span) {
        const U hi=std::min(extend,start+span-1);
        std::vector<std::uint8_t> nibble(waves*4,0);
        // The anchor is 30 itself. Its prime support divides the anchor.
        for(U p:bank) {
            if(p<7) continue;
            if(p*p>hi) break;
            U q=std::max(p,(start+p-1)/p);
            while(!jump[q%wheel]) ++q;
            for(U m=q*p;m<=hi;) {
                const U i=((m-start)/wheel)*8+slot[m%wheel];
                nibble[i/2] |= (1U<<((i%2)*4));
                const U step=jump[q%wheel]; q+=step; m+=step*p;
            }
        }
        if(start==0){emit(2);emit(3);emit(5);}
        for(U t=0;t<waves;++t) {
            U base=start+t*wheel;
            if(base>hi)break;
            for(U i=0;i<8;++i) {
                U m=base+residues[i];
                if(m<7||m>hi) continue;
                U index=t*8+i;
                U state=(nibble[index/2]>>((index%2)*4))&15;
                if(state==0) emit(m);
                else if(state!=1) throw std::logic_error("nibble state");
            }
        }
        out.write(reinterpret_cast<const char*>(output.data()),output.size()*sizeof(U));
        output.clear();
    }
    out.close();
    if(!out) throw std::runtime_error("address write");
    std::cout<<limit<<" "<<extend<<" "<<count<<" "<<extended_count<<" "<<root(extend)<<" "<<bank.size()<<"\n";
    for(auto [g,p]:first)std::cout<<g<<" "<<p<<" "<<hist.at(g)<<"\n";
}
