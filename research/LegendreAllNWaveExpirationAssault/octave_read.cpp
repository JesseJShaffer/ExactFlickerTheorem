// Traverse all cofactor planes of each square interval.  A p label can occupy
// adjacent columns.  Combine those visits before taking any moments.
#include "native_bank.hpp"
using I=std::int64_t;
using Z=__int128;
static U cut[1101];
static std::string show(Z n){return n<0?"-"+digits(-n):digits(n);}
static I price(U p){return std::upper_bound(cut,cut+1101,p)-cut-1;}

struct Moments{
    Z value[4]={};
    void insert(I e){
        assert(-2000000<=e && e<=2000000);
        Z t=e;
        for(auto &a:value){a+=t;t*=e;}
    }
    void report(U k)const{
        std::cout<<" "<<k;
        for(auto a:value)std::cout<<" "<<show(a);
    }
};
static void scan(U n,const std::vector<unsigned> &bank){
    assert(16<=n && n<8192);
    U m=n/3,H=2*n-m,X=n*n,Y=X+2*n;
    std::vector<U> rem(2*n+1);
    for(U t=1;t<=2*n;++t)rem[t]=X+t;
    for(U r:bank){
        if(r>n)break;
        for(U w=X/r+1;w<=Y/r;++w){
            auto &v=rem[r*w-X];
            assert(pulse(r,v));
            do{v/=r;}while(pulse(r,v));
        }
    }
    Moments agg,best,shorter;
    I active=0;
    U last=Y+1,at=0,at2=0,raw=0,stay=0,events=0;
    for(U j=6;j<=n;++j){
        if(sign(j)){
            for(U p=Y/j;p>X/j;--p){
                U x=j*p,t=x-X,len=std::min(m,t)-(t<=H?0:t-H);
                assert(p>n && p<=last && t>=1 && t<=2*n);
                if(last!=p){
                    agg.insert(active);
                    active=0;last=p;
                }else{++stay;}
                I e=(rem[t]==p?price(p):0)-29;
                if(rem[t]==p)assert(sign(x)==sign(j));
                I v=e*I(len)*sign(j);
                active+=v;raw+=U(v<0?-v:v);++events;
            }
        }
        auto update=[&](Moments &bestrow,U &slot){
            if(!slot || agg.value[0]+active<bestrow.value[0]){
                bestrow=agg;bestrow.insert(active);slot=j;
            }
        };
        if(4*j>=3*n)update(shorter,at2);
        if(8*j>=7*n)update(best,at);
    }
    agg.insert(active);
    assert(events<=2*n*(70U-__builtin_clzll(n)) && stay<=n);
    std::cout<<n<<" "<<events<<" "<<stay<<" "<<raw;
    agg.report(n);best.report(at);shorter.report(at2);
    std::cout<<"\n";
}
int main(){
    for(auto& v:cut){std::cin>>v;assert(v);}
    assert(std::is_sorted(cut,cut+1101));
    auto bank=promote(8191);
    for(U n=16;n<8192;++n)scan(n,bank);
}
