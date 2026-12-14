#include "../native/carrier.hpp"
#include <fstream>
#include <iostream>
#include <string>

using eft::U;
using eft::Cell;
constexpr U limit=100000000;

struct Population {
    std::array<U,169> matrix{};
    std::array<U,256> rank_a{},rank_b{};
    std::array<U,4> absorption{},loss{};
    U pairs=0,lower_sq=0,upper_sq=0,upper_bad=0,stage_eligible=0,stage_psq=0;
    void add(const Cell& a,const Cell& b,U k,U head=0) {
        if(!a.species || !b.species || a.rankA>=16 || b.rankA>=16 || a.rankB>=16 || b.rankB>=16)
            throw std::logic_error("rail species/rank");
        ++pairs;
        ++matrix[(a.species-1)*13+b.species-1];
        ++rank_a[a.rankA*16+b.rankA]; ++rank_b[a.rankB*16+b.rankB];
        ++absorption[2*(a.T>1)+(b.T>1)];
        lower_sq+=(a.Asq==1);upper_sq+=(b.Asq==1);
        upper_bad+=(b.Asq==1 && k%4!=0);
        const bool ap=a.species==1,bp=b.species==1;
        const U bin=ap&&bp?0:((ap&&b.pure_p2())||(bp&&a.pure_p2()))?1:
            (a.pure_p2()&&b.pure_p2())?2:3;
        ++loss[bin];
        if(head && a.lpf>head && b.lpf>head){
            ++stage_eligible;
            stage_psq+=(a.Asq==1||b.Asq==1);
            if(!ap||!bp)throw std::logic_error("consecutive-square active source");
        }
    }
    void emit(const std::string& tag,U x,U y) const {
        std::cout<<tag<<' '<<x<<' '<<y<<' '<<pairs<<' '<<lower_sq<<' '<<upper_sq<<' '<<upper_bad<<' '<<stage_eligible<<' '<<stage_psq;
        for(auto v:loss) std::cout<<' '<<v;
        for(auto v:absorption)std::cout<<' '<<v;
        for(auto v:matrix)std::cout<<' '<<v;
        for(auto v:rank_a)std::cout<<' '<<v;
        for(auto v:rank_b)std::cout<<' '<<v;
        std::cout<<'\n';
    }
};

U symbol(const Cell& a){return a.pure_p2()?13:a.species-1;}

int main(int argc,char** argv) {
    if(argc!=2) return 2;
    std::ofstream addresses(argv[1],std::ios::binary);
    if(!addresses)throw std::runtime_error("physical index");
    eft::Bank bank(limit);
    const auto& ps=bank.primes;
    Population all, current;
    std::array<std::array<Population,2>,6> growing{};
    const std::array<U,6> wheels{6,30,210,2310,30030,510510};
    std::array<U,169> first{};
    U index=0,excluded=0,clipped=0;
    U previous=0,energy=0,pending=0,expected=0,deletions=0,closed=0,max_gap=0;
    for(U k=1;6*k+1<=limit;++k) {
        U x=6*k-1;
        auto a=bank.classify(x),b=bank.classify(x+2);
        const auto ca=a.carrier(210),cb=b.carrier(210);
        if(ca[0]*210+ca[1]!=a.n || ca[2]*a.lpf+ca[3]!=a.n ||
           cb[0]*210+cb[1]!=b.n || cb[2]*b.lpf+cb[3]!=b.n) throw std::logic_error("physical shear");
        if(ca[0]+(ca[1]+2)/210!=cb[0] || (ca[1]+2)%210!=cb[1])throw std::logic_error("phase handover");
        addresses.put(static_cast<char>(14*symbol(a)+symbol(b)));
        U ab=(a.species-1)*13+b.species-1;
        if(!first[ab])first[ab]=k;
        all.add(a,b,k);
        for(U i=0;i<wheels.size();++i){
            const U w=wheels[i],j=i+3,lo=j*w;
            if(x>=lo && x<lo+w && std::gcd(x,w)==1 && std::gcd(x+2,w)==1)
                growing[i][(x-lo)>=w/2].add(a,b,k);
        }
        while(index+1<ps.size() && x>=ps[index+1]*ps[index+1]){
            current.emit("SEG",ps[index],ps[index+1]); current=Population{}; ++index;
        }
        if(index+1>=ps.size()) ++clipped;
        else if(x>ps[index]*ps[index] && x+2<ps[index+1]*ps[index+1])current.add(a,b,k,ps[index]);
        else ++excluded;
        if(a.species==1 && b.species==1) {
            if(previous){
                U d=x-previous;energy+=pending; expected+=d*d-6*d;
                deletions+=d/6-1; ++closed; max_gap=std::max(max_gap,d);
            }
            pending=0;previous=x;
        }else if(previous)pending+=2*(x-previous)*6;
    }
    if(index+1<ps.size() || energy!=expected || all.lower_sq || all.upper_bad)
        throw std::logic_error("square/energy audit");
    all.emit("ALL",1,limit);
    for(U i=0;i<wheels.size();++i)for(U j=0;j<2;++j)growing[i][j].emit("GROW",i+2,j);
    std::cout<<"TAIL "<<excluded<<' '<<clipped<<' '<<ps.back()<<' '<<closed<<' '<<deletions<<' '<<energy<<' '<<max_gap<<'\n';
    std::cout<<"FIRST";for(auto v:first)std::cout<<' '<<v;std::cout<<'\n';
    if(!addresses)throw std::runtime_error("writing physical index");
}
