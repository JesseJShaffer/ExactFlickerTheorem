// Exact bit cuts. All 20th-power thresholds are bracketed with integers.
#include "native_bank.hpp"

using Signed = __int128;
using I = std::int64_t;

static U threshold[701];
static void init(){
    for(U k=0;k<=700;++k){std::cin>>threshold[k];assert(std::cin.good() && threshold[k]);}
    assert(std::is_sorted(threshold,threshold+701));
}
static int price(U p){
    int j=20*(63-__builtin_clzll(p));
    return int(std::upper_bound(threshold+j,threshold+j+20,p)-threshold)-1;
}
struct Read {unsigned p; int w;};
struct Three {
    std::vector<int> pair;
    I S=0,V=0,B=0,off=0,count=0;
    explicit Three(U H):pair(H+1){}
    void apply(Read a,int delta){
        if(a.w==0)return;
        I v=a.p?pair[a.p]:(delta==1?0:a.w);
        I u=v+delta*a.w;
        if(a.p)pair[a.p]=int(u);
        S+=u-v;
        V+=u*u-v*v;
        B+=u*u*u-v*v*v;
        off+=delta*std::max(0,a.w);
        count+=(u!=0)-(v!=0);
    }
};
static std::string out(Signed x){return x<0?"-"+digits(Big(-x)):digits(Big(x));}
static void scan(U N){
    assert(N>=30 && N<=100000);
    const U X=N*N,H=2*N,Y=X+H;
    const auto ps=promote(N);
    Three v(H);
    std::vector<Read> last(H);
    U rises=0,pos=0,peak=0,where=0,processed=0,triples=0,maxsrc=0;
    Signed sum=0,raw=0,disjoint=0,off=0;
    const U span=65536;
    for(U L=0;L<Y;L+=span){
        U R=std::min(Y,L+span);
        std::vector<U> a(R-L);
        for(U m=L+1;m<=R;++m)a[m-L-1]=m;
        for(U p:ps){
            if(p>R)break;
            for(U u=L/p+1;u<=R/p;++u){
                U &r=a[p*u-L-1];
                assert(pulse(p,r));
                do{r/=p;}while(pulse(p,r));
            }
        }
        for(U x=L+1;x<=R;++x){
            const U p=a[x-L-1];
            Read now{};
            if(p>N && p<=Y/6){
                const U u=x/p;
                assert(p*u==x && u<=N);
                if(u>=6 && sign(u)){
                    assert(sign(u)==sign(x));
                    now={p>H ? 0u : unsigned(p),sign(u)*price(p)};
                    rises+=now.w>0;
                }
            }
            const U i=(x-1)%H;
            v.apply(last[i],-1);
            v.apply(now,1);
            last[i]=now;
            if(x<H)continue;
            ++processed;
            sum+=v.S;
            assert(sum<=0 && v.S<=v.off && v.count>=0 && U(v.count)<=H);
            maxsrc=std::max(maxsrc,U(v.count));
            off+=Signed(v.off)*v.off*v.off;
            if(v.S>0){
                ++pos;
                Signed u=Signed(v.S)*v.S*v.S;
                Signed tr=u-3*Signed(v.V)*v.S+2*v.B;
                raw+=u;
                disjoint+=tr;
                triples+=tr>0;
                if(U(v.S)>peak){peak=v.S;where=x-H;}
            }
        }
    }
    assert(processed==X+1);
    std::cout<<N<<" "<<processed<<" "<<pos<<" "<<peak<<" "<<where<<" "
        <<v.S<<" "<<rises<<" "<<maxsrc<<" "<<triples<<" "<<out(raw)<<" "
        <<out(disjoint)<<" "<<out(off)<<" "<<out(sum)<<"\n"<<std::flush;
}
int main(int argc,char **argv){init();for(int i=1;i<argc;++i)scan(std::stoul(argv[i]));}
