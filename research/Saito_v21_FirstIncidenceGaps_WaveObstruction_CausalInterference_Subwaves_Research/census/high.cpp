#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>
using U=std::uint64_t;
constexpr std::array<U,8> unit={1,7,11,13,17,19,23,29};
constexpr U words=32768; // Each group of 64 waves occupies 1,920 physical addresses.
struct Source {U p; std::array<U,8> phase;};
struct Row { U g,p; };
struct Block {std::vector<Row> high, controls; U first=0,last=0;};
struct Series {U g,lo,hi;};
U inverse(U a,U p) {
    // Solve 30*u=1 modulo p using a multiple of p congruent to -1 modulo 30.
    for(U k=1;k<=a;k++) if((k*p+1)%a==0) return (k*p+1)/a;
    throw std::runtime_error("inverse");
}
std::vector<Source> bank(U hi){
    U top=1;while((top+1)*(top+1)<=hi)++top;
    std::vector<bool> active(top+1,true);
    std::vector<Source> ps;
    for(U p=2;p<=top;++p)if(active[p]) {
        for(U k=p*p;k<=top;k+=p)active[k]=false;
        if(p<7)continue;
        Source s{};s.p=p;U inv=inverse(30,p);
        for(U i=0;i<8;i++) s.phase[i]=(p-(unit[i]*inv)%p)%p;
        ps.push_back(s);
    }
    return ps;
}
int main(int argc,char**argv){
    if(argc!=4)return 2;
    U lo=std::stoull(argv[1]), hi=std::stoull(argv[2]);
    if(lo<1000000ULL||hi<=lo) return 2;
    std::ifstream in(argv[3]);std::vector<Series> targets;Series t;
    while(in>>t.g>>t.lo>>t.hi)targets.push_back(t);
    U minimum=282;
    for(auto s:targets)minimum=std::min(minimum,s.g);
    if(minimum<90)throw std::runtime_error("low width belongs to low census");
    const U initial=lo/1920,stop=hi/1920+1;
    const auto ps=bank(hi);
    std::vector<std::vector<U>> lookup(2048);
    for(const auto& s:targets){if(s.g>=lookup.size())return 2;lookup[s.g]={s.lo,s.hi};}
    std::vector<Block> result((stop-initial+words-1)/words);
    #pragma omp parallel for schedule(dynamic,1) num_threads(6)
    for(U b=0;b<result.size();b++){
        auto& out=result[b];U start=initial+b*words,last=std::min<U>(stop,start+words);
        U nwords=last-start,len=64*nwords,wave=64*start;
        std::vector<U> live(8*nwords,~U(0));
        for(const auto& source:ps){
            U p=source.p;if(p*p>last*1920)break;
            U r0=wave%p;
            for(U i=0;i<8;i++){
                U r=source.phase[i]; U k=r>=r0?r-r0:r+(p-r0);
                U* a=live.data()+i*nwords;
                // The scanned lower range is above every source prime.
                for(;k<len;k+=p) a[k>>6]&=~(U(1)<<(k&63));
            }
        }
        U localmax=281, previous=0;
        auto event=[&](U x,U y){
            U g=y-x;
            if(g>=localmax){out.high.push_back({g,x});localmax=g;}
            if(g<lookup.size()&&!lookup[g].empty()&&lookup[g][0]<=x&&x<=lookup[g][1])
                out.controls.push_back({g,x});
        };
        auto edge=[&](U word,U bit,bool right){
            U mask=U(1)<<bit,base=(wave+word*64+bit)*30;
            for(U k=0;k<8;k++){U i=right?7-k:k;if(live[i*nwords+word]&mask)return base+unit[i];}
            throw std::runtime_error("empty edge");
        };
        // Discard addresses beyond the closed physical range.
        for(U j:{U(0),nwords-1})for(U bit=0;bit<64;bit++)for(U i=0;i<8;i++){
            U x=(wave+j*64+bit)*30+unit[i];
            if(x<lo||x>hi)live[i*nwords+j]&=~(U(1)<<bit);
        }
        for(U j=0;j<nwords;j++) {
            U occupied=0;for(U r=0;r<8;r++)occupied|=live[r*nwords+j];
            if(!occupied)continue;
            U leftbit=std::countr_zero(occupied), rightbit=63-std::countl_zero(occupied);
            U first=edge(j,leftbit,false);
            if(!out.first)out.first=first;
            if(previous&&first-previous>=minimum)event(previous,first);
            // If y-x>=g, the next occupied wave follows at distance at least
            // ceil((g-28)/30); each intervening complete wave has no prime.
            U distance=(minimum+1)/30;
            U candidates=occupied;
            for(U k=1;k<distance;k++)candidates&=~(occupied>>k);
            candidates &= ~(U(1)<<rightbit);
            while(candidates){
                U s=std::countr_zero(candidates);candidates&=candidates-1;
                U future=occupied & (~U(0)<<(s+1));
                U e=std::countr_zero(future);
                U x=edge(j,s,true),y=edge(j,e,false);
                if(y-x>=minimum)event(x,y);
            }
            previous=edge(j,rightbit,true);
        }
        out.last=previous;
    }
    for(U i=0;i<result.size();i++){
        const auto& b=result[i];
        std::cout<<"B "<<i<<" "<<b.first<<" "<<b.last<<"\n";
        for(auto e:b.high)std::cout<<"R "<<e.g<<" "<<e.p<<"\n";
        for(auto e:b.controls)std::cout<<"C "<<e.g<<" "<<e.p<<"\n";
    }
}
