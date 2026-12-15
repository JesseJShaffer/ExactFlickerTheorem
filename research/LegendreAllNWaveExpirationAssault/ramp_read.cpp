// A K+1 boundary scan by the small preceding prime bank.
#include "native_bank.hpp"
using Z=__int128;
static U cut[1101];
static std::string show(Z n){return n<0?"-"+digits(-n):digits(n);}
static U weight(U p){return std::upper_bound(cut,cut+1101,p)-cut-1;}

static void trace(U n,Z e){
    assert(30<=n && n<=100000000);
    const U X=n*n,Y=X+2*n,m=n/3,H=2*n-m,first=(5*n+6)/7;
    const auto ps=promote(Y/first);
    U idx=std::upper_bound(ps.begin(),ps.end(),n)-ps.begin();
    U peak=n,best6=n,best7=n,count=0;
    Z cap=e,g6=6*e-32*Z(n)*m,g7=7*e-64*Z(n)*m;
    Z rise=0,downEven=0,downOdd=0,uniform=0;
    for(U k=n;;--k){
        Z v=6*e-(174*Z(k)-142*Z(n))*m;
        if(5*n<=6*k && v<g6){g6=v;best6=k;}
        Z u=7*e-(210*Z(k)-146*Z(n))*m;
        if(u<g7){g7=u;best7=k;}
        if(e>cap){cap=e;peak=k;}
        if(k==first)break;
        if(!sign(k))continue;
        U a=X/k,b=Y/k;
        assert(n<=a && b<=Y/first && b-a<=3);
        while(idx<ps.size()&&ps[idx]<=a)++idx;
        U ii=idx;
        for(U p=a+1;p<=b;++p){
            U x=p*k,t=x-X,r=p-n,d=p+k-2*n;
            assert(1<=t && t<=2*n && 0<d && d<=p && t+r*r==p*d);
            U len=std::min(m,t)-(t<=H?0:t-H);
            uniform+=29*Z(len)*sign(k);
            e+=29*Z(len)*sign(k);
            if(ii==ps.size() || ps[ii]!=p)continue;
            ++ii;
            assert(sign(x)==sign(k) && pulse(p,x));
            if(sign(k)>0)assert(pulse(2,d));
            Z w=Z(weight(p))*len;
            if(sign(k)>0)rise+=w;
            else if(pulse(2,d))downEven+=w;
            else downOdd+=w;
            ++count;
            e-=sign(k)*w;
        }
    }
    std::cout<<n<<" "<<first<<" "<<peak<<" "<<show(cap)<<" "<<best6<<" "<<show(g6)
      <<" "<<best7<<" "<<show(g7)<<" "<<show(e)<<" "<<show(rise)<<" "<<show(downEven)
      <<" "<<show(downOdd)<<" "<<show(uniform)<<" "<<count<<"\n";
}
int main(){
    for(auto& v:cut){std::cin>>v;assert(v);}
    assert(std::is_sorted(cut,cut+1101));
    U n;std::int64_t e;
    while(std::cin>>n>>e)trace(n,e);
}
