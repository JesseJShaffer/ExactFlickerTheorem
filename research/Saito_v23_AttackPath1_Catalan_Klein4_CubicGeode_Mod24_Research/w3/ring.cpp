#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using U=std::uint64_t;
constexpr std::array<int,8> unit={1,5,7,11,13,17,19,23};
constexpr std::array<int,8> left={1,7,13,19,5,11,17,23};
constexpr std::array<int,8> right={5,11,17,23,7,13,19,25};
constexpr int NR=10;
constexpr U H=4200000;
int rail(U p){if(p<=5)return 0; switch(p%12){case 1:return 1;case 5:return 2;case 7:return 3;default:assert(p%12==11);return 4;}}
struct Slot {
    U remainder=0,small=0,R=1,S=1,C=1;
    unsigned char rank=0,omega=0,single=0,even=0,odd=0,shared=0,B=0,rails[2]={},species=0;
    void add(U p,int e,U x){
        assert(e>0);if(!small)small=p;
        if(p<=x/p)++rank;
        for(int i=0;i<e && omega+i<2;++i)rails[omega+i]=rail(p);
        omega+=e;
        if(e==1){R*=p;++single;return;}
        int h=e/2;if(e%2){++odd;C*=p;h=(e-3)/2;shared+=h>0;}else ++even;
        B+=h;for(int i=0;i<h;++i)S*=p;
    }
    void finish(U x){
        if(remainder>1)add(remainder,1,x);
        assert(R*S*S*C*C*C==x && (R*C)*(S*C)*(S*C)==x);
        if(!omega)species=0;
        else if(!even&&!odd)species=single==1?1:2;
        else if(!single&&!odd)species=even==1?(B==1?3:4):5;
        else if(!single&&!even)species=odd>1?9:(!shared?6:B==1?7:8);
        else if(single&&even&&!odd)species=10;
        else if(single&&!even&&odd)species=11;
        else species=single?13:12;
        assert((species==1)==(rank==0)&&rank<NR);
    }
    bool p2()const{return omega==2&&single==2;}
};
U index_of(U n){assert(n%6==1||n%6==5);return 2*(n/6)+(n%6==5);}
U physical(U i){return 6*(i/2)+(i%2?5:1);}
std::vector<U> prime_bank(U limit){std::vector<bool> p(limit+1,true);std::vector<U>b;for(U q=2;q<=limit;++q)if(p[q]){b.push_back(q);if(q<=limit/q)for(U j=q*q;j<=limit;j+=q)p[j]=false;}return b;}
const auto bank=prime_bank(40000);
struct Lane {
    U pairs=0,win=0,singleP=0,doubleP=0,higher=0,sqleft=0,sqright=0;
    std::array<U,196>species{};std::array<U,NR*NR>ranks{};std::array<U,4>absorb{};
    std::array<U,50>semirails{}; // arm, smaller factor subfamily, greater factor subfamily
    void add(const Slot&a,const Slot&b){
        ++pairs;++species[a.species*14+b.species];++ranks[a.rank*NR+b.rank];
        bool aw=a.species==1,bw=b.species==1,ap=a.p2(),bp=b.p2();
        if(aw&&bw)++win;else if((aw&&bp)||(bw&&ap))++singleP;else if(ap&&bp)++doubleP;else ++higher;
        sqleft+=(a.R*a.C==1);sqright+=(b.R*b.C==1);
        ++absorb[2*(a.S*a.C>1)+(b.S*b.C>1)];
        if(ap)++semirails[a.rails[0]*5+a.rails[1]];if(bp)++semirails[25+b.rails[0]*5+b.rails[1]];
    }
    void write()const {std::cout<<' '<<pairs<<' '<<win<<' '<<singleP<<' '<<doubleP<<' '<<higher<<' '<<sqleft<<' '<<sqright;for(auto x:absorb)std::cout<<' '<<x;for(auto x:ranks)std::cout<<' '<<x;for(auto x:species)std::cout<<' '<<x;for(auto x:semirails)std::cout<<' '<<x;std::cout<<'\n';}
};
std::int64_t choose(int n,int k){if(n<k)return 0;std::int64_t a=1;for(int i=1;i<=k;++i)a=a*(n-i+1)/i;return a;}
std::int64_t geode(int a,int b){int r=a+b;std::int64_t v=r?-9*choose(r-1,5):9;return v+choose(a,2)*choose(b,2)*(r-5);}
const auto G=[](){std::array<std::array<std::int64_t,NR>,NR> tab{};for(int i=0;i<NR;++i)for(int j=0;j<NR;++j)tab[i][j]=geode(i,j);return tab;}();
struct Local { std::array<U,2> floor{}, nonempty{},positive{},winners{},two_plus_winners{};
    void update(int k,std::int64_t value,int wins,int seats){U low=value>0?(value+8)/9:0;assert(low<=U(wins));floor[k]+=low;positive[k]+=low>0;nonempty[k]+=seats>0;winners[k]+=wins;two_plus_winners[k]+=wins>=2;}
    void emit()const{for(auto v:{floor,nonempty,positive,winners,two_plus_winners})for(auto x:v)std::cout<<' '<<x;}
};
struct Atlas {
    Local local;
    std::array<Lane,8> lane{};std::array<U,256>occ{};std::array<U,8>prime{},square{};std::array<U,25>paircross{};
    U waves=0,pigeon=0,viol=0;
    void write(U N)const{
        std::cout<<"R "<<N<<' '<<waves<<' '<<pigeon<<' '<<viol;
        for(auto x:occ)std::cout<<' '<<x;for(auto x:prime)std::cout<<' '<<x;for(auto x:square)std::cout<<' '<<x;for(auto x:paircross)std::cout<<' '<<x;local.emit();std::cout<<'\n';
        for(int i=0;i<8;++i){std::cout<<"L "<<N<<' '<<i;lane[i].write();}
    }
};
struct Transfer {U B=0,j=0,W=0,q=0,head=0;bool second=false;std::vector<unsigned char> prior;
    Local masks[2];std::array<Lane,8>native{},filtered{};std::array<U,8>erased{},cofactor_kept{};U checked=0;
    void put(U stage,int ret){for(int i=0;i<8;++i){std::cout<<"S "<<stage<<' '<<ret<<' '<<i<<" 0";native[i].write();std::cout<<"S "<<stage<<' '<<ret<<' '<<i<<" 1";filtered[i].write();}
        std::cout<<"X "<<stage<<' '<<ret<<' '<<B<<' '<<j<<' '<<q<<' '<<checked;for(auto x:erased)std::cout<<' '<<x;for(auto &m:masks)m.emit();for(auto x:cofactor_kept)std::cout<<' '<<x;std::cout<<'\n';}
};
void traverse(U start,U count,Atlas* atlas,Transfer* transfer){
    constexpr U batch=4096;
    for(U t0=start;t0<start+count;t0+=batch){
        U size=std::min(batch,start+count-t0),L=t0*24+1,Uend=(t0+size)*24+1,I=index_of(L),last=index_of(Uend);
        std::vector<Slot> slots(last-I+1);for(U i=0;i<slots.size();++i)slots[i].remainder=physical(I+i);
        assert(Uend<40000ULL*40000ULL);
        for(U q:bank){if(q<=3)continue;if(q>Uend/q)break;for(U co=(L+q-1)/q;co<=Uend/q;++co){
            if(co%6!=1&&co%6!=5)continue;U x=co*q,idx=index_of(x)-I;assert(idx<slots.size());auto &s=slots[idx];int e=0;while(s.remainder%q==0){s.remainder/=q;++e;}s.add(q,e,x);
        }}
        for(U i=0;i<slots.size();++i)slots[i].finish(physical(I+i));
        for(U t=t0;t<t0+size;++t){const U base=t*24;
            auto get=[&](int k)->const Slot&{auto i=index_of(base+k)-I;assert(i<slots.size());return slots[i];};
            int occupancy=0,mask=0,wins[2]={},filteredwins[2][2]={},seats[2][2]={};std::int64_t nums[2][2]={},allnum[2]={};unsigned char kept=0;
            if(atlas){for(int i=0;i<8;++i){auto&v=get(unit[i]);bool yes=v.species==1;occupancy+=yes;mask|=yes<<i;atlas->prime[i]+=yes;atlas->square[i]+=(v.R*v.C==1);}}
            for(int i=0;i<8;++i){auto &a=get(left[i]),&b=get(right[i]);
                std::int64_t v=G[a.rank][b.rank];int group=i/4;bool winner=a.species==1&&b.species==1;
                if(atlas){allnum[group]+=v;atlas->lane[i].add(a,b);wins[i/4]+=(a.species==1&&b.species==1);}
                if(transfer){auto&s=*transfer;bool active=a.small>s.head&&b.small>s.head;
                    if(!active)continue;s.cofactor_kept[i]+=(a.p2()&&a.small==s.q)||(b.p2()&&b.small==s.q);s.native[i].add(a,b);nums[0][group]+=v;++seats[0][group];filteredwins[0][group]+=winner;U A=base+left[i],B=base+right[i];
                    if(A%s.q && B%s.q){kept|=1u<<i;s.filtered[i].add(a,b);nums[1][group]+=v;++seats[1][group];filteredwins[1][group]+=winner;}else ++s.erased[i];
                }
            }
            if(atlas){for(int k=0;k<2;++k)atlas->local.update(k,allnum[k],wins[k],4);++atlas->waves;++atlas->occ[mask];atlas->pigeon+=occupancy>=5;atlas->viol+=occupancy>=5&&!wins[0];++atlas->paircross[5*wins[0]+wins[1]];if(t==10000||t==1000000||t==H)atlas->write(t);}
            if(transfer){for(int a=0;a<2;++a)for(int k=0;k<2;++k)transfer->masks[a].update(k,nums[a][k],filteredwins[a][k],seats[a][k]);U idx=t-start;assert(idx<transfer->prior.size());if(transfer->second){assert(transfer->prior[idx]==kept);++transfer->checked;}else transfer->prior[idx]=kept;}
        }
    }
}
int main(){Atlas ring;traverse(1,H,&ring,nullptr);
    U W=2;for(int i=1;i<=7;++i){W*=bank[i];U q=bank[i+1],B=4*W,j=i+2;assert(B%24==0);
        Transfer x;x.B=B;x.j=j;x.W=W;x.q=q;x.head=bank[i];x.prior.resize(B/24);
        traverse(j*B/24,B/24,nullptr,&x);x.put(i+1,0);
        x.native={};x.filtered={};x.erased={};x.cofactor_kept={};x.masks[0]=Local{};x.masks[1]=Local{};x.checked=0;x.second=true;x.j+=q;
        traverse(x.j*B/24,B/24,nullptr,&x);x.put(i+1,1);
    }
}
