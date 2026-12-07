// Source-only owner packing. Each price counts a divisor progression on a unit rail.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <tuple>
#include <vector>

using U = uint64_t;
using I = int64_t;
using Edge = std::pair<int,int>;
const std::vector<U> SCALES{16384,32768,65536,131072,262144};
const std::vector<int> WHEELS{2,6,30,210,2310,30030,510510};
const std::vector<int> MODS{1,4,8,12,24,36,72,144,216,288,360,720,1440};

int inverse(int a,int n) {
    if(n==1) return 0;
    int64_t t=0,b=1,u=n,v=a%n;
    while(v){auto q=u/v; auto rem=u-q*v; u=v;v=rem;auto h=t-q*b;t=b;b=h;}
    if(u!=1) throw std::domain_error("nonunit multiplier");
    return int((t%n+n)%n);
}

bool locked(int w,int m) {
    for(int p=2;p<=m;p++)if(m%p==0) {
        if(w%p) return false;
        do {m/=p;} while(m%p==0);
    }
    return true;
}

struct ReducedWheel {
    int k; std::vector<int> pref;
    std::map<int,std::pair<int,int>> spans;
    explicit ReducedWheel(int n):k(n),pref(2*n+1) {
        for(int i=0;i<2*k;i++)pref[i+1]=pref[i]+(std::gcd(i,k)==1);
    }
    U rank(U t)const {return (t/k)*pref[k]+pref[t%k];} // number of units in [0,t)
    std::pair<int,int> span(int len) {
        int tiles=len/k,tail=len%k;
        if(!spans.count(tail)){
            int low=k,high=0;
            for(int i=0;i<k;i++){int v=pref[i+tail]-pref[i];low=std::min(low,v);high=std::max(high,v);}
            spans[tail]={low,high};
        }
        auto bounds=spans[tail];
        return {tiles*pref[k]+bounds.first,tiles*pref[k]+bounds.second};
    }
};

struct Prices{
    U n,lo,hi,h; int w,m,r,period,v; ReducedWheel& red;
    const std::vector<int>& inverses; std::vector<int> prices;
    U maxd=0;
    Prices(U N,int W,int M,int R,bool conditioned,ReducedWheel &k,const std::vector<int>& iv):
        n(N),lo(n*n),hi(lo+2*n),h(conditioned?2*n:2*n/std::lcm(W,M)),w(W),m(M),r(R),
        period(std::lcm(W,M)),v(inverse(M%k.k,k.k)),red(k),inverses(iv),prices(h+1,-1) {
            if(!locked(W,M))throw std::domain_error("modulus prime outside source wheel");
            if(R<0 || R>=M || std::gcd(R,M)!=1)throw std::domain_error("nonunit or invalid rail");
        }
    U rank(U x,U a) const {
        if (x<a) return 0;
        U sh=a*v%red.k;
        return red.rank((x-a)/m+sh+1)-red.rank(sh);
    }
    int operator()(U d) {
        if(!d||d>h)throw std::domain_error("out of source horizon");
        int &out=prices.at(d);
        if(out>=0)return out;
        maxd=std::max(maxd,d);
        for(U x:{lo,hi}){
            U wave=x/period,slot=x%period,cof=x/d,rem=x%d;
            assert(wave*period+slot==d*cof+rem && rem<d && slot<U(period));
        }
        int inv=inverses.at(d%m); assert(inv>=0);
        U a=U(r)*inv%m, l=lo/d, b=hi/d, tile=U(m)*red.k;
        U full=(b-l)/tile;
        out=int(rank(b,a)-rank(l,a));
        assert(U(out)==full*red.pref[red.k]+rank(b,a)-rank(l+full*tile,a));
        return out;
    }
    int cap(U d){
        if(d>2*n)return 1;
        U size=(2*n+d-1)/d;
        return red.span(int((size+m-1)/m)).second;
    }
};

int forest_saving(Prices &c,int q,int p,const std::vector<Edge>& previous,int f0,
                  U& tests,U& different) {
    int star=0;
    if(previous.size()<2)return 0;
    for(auto [f,b]:previous)if(f!=f0&&U(q)*p*f*f0<=c.h)star+=c(U(q)*p*f*f0);
    // Excluded edges have lower weight zero. A maximum-weight forest extends
    // to a tree using zero-weight edges; only positive edges need sorting.
    std::vector<std::tuple<int,int,int>> edges;
    for(size_t i=0;i<previous.size();i++)for(size_t j=0;j<i;j++){
        U d=U(q)*p*previous[i].first*previous[j].first;
        if(d<=c.h){int weight=c(d);if(weight)edges.emplace_back(weight,int(i),int(j));}
    }
    std::sort(edges.rbegin(),edges.rend());std::vector<int> parent(previous.size());
    std::iota(parent.begin(),parent.end(),0);
    auto root=[&](int a){while(a!=parent[a])a=parent[a];return a;};
    int mst=0;for(auto [weight,i,j]:edges){int a=root(i),b=root(j);if(a!=b){parent[a]=b;mst+=weight;}}
    assert(mst>=star);tests++;different+=(mst>star);
    return mst;
}

void solve(U n,int w,int m,int r,bool conditioned,ReducedWheel& red,
           const std::vector<int>& invs,const std::vector<int>& primes) {
    Prices c(n,w,m,r,conditioned,red,invs);
    auto goal=c.h?c(1):red.span(int(2*n/m)).first;
    std::array<I,4> total{};
    std::array<int,4> first{};
    U tests=0,better=0;
    bool compare=conditioned&&n<=65536;
    for(int q:primes){
        if(U(q)>n)break;
        if(w%q==0)continue;
        int tq=U(q)<=c.h?c(q):c.cap(q);
        if(!tq)continue;
        std::vector<Edge> parents;
        for(int p:primes){
            if(p>=q||U(p)*q>c.h)break;
            if(w%p==0)continue;
            int hits=c(U(p)*q); if(hits)parents.emplace_back(p,hits);
        }
        auto ov=[&](int p,int f,int a,int b){U d=U(q)*p*f;return d<=c.h?c(d):std::min({a,b,c.cap(d)});};
        int pair=0,star=0,mst=0;
        for(size_t j=0;j<parents.size();j++){
            auto [p,t]=parents[j]; int penalty=0,pairUnion=t;
            for(size_t i=0;i<j;i++){
                auto [f,b]=parents[i];int overlap=ov(p,f,t,b);
                penalty+=overlap;pairUnion=std::max(pairUnion,b+t-overlap);
            }
            pair=std::max({pair,pairUnion,pair+t-penalty});
        }
        for(int order=0;parents.size()>=2 && order<4;order++){
            if(order==1)std::reverse(parents.begin(),parents.end());
            if(order==2)std::sort(parents.begin(),parents.end(),[](auto a,auto b){return std::tie(a.second,a.first)>std::tie(b.second,b.first);});
            if(order==3)std::sort(parents.begin(),parents.end(),[](auto a,auto b){return std::tie(a.second,a.first)<std::tie(b.second,b.first);});
            std::vector<Edge> kept;int f0=0,base=0,starbase=0,treebase=0;
            for(auto [p,t]:parents){
                int penalty=0,saving=0;
                for(auto [f,b]:kept){penalty+=ov(p,f,t,b);U d=U(q)*p*f*f0;
                    if(f!=f0 && d<=c.h)saving+=c(d);}
                int tree=compare?forest_saving(c,q,p,kept,f0,tests,better):saving;
                if(t>penalty){base+=t-penalty;starbase+=t-penalty+saving;treebase+=t-penalty+tree;
                    kept.emplace_back(p,t);f0=f0?std::min(f0,p):p;}
                else{star=std::max(star,starbase+std::max(0,t-penalty+saving));
                     mst=std::max(mst,treebase+std::max(0,t-penalty+tree));}
            }
            pair=std::max(pair,base);star=std::max(star,starbase);mst=std::max(mst,treebase);
        }
        star=std::max(star,pair);mst=std::max(mst,star);
        assert(mst<=tq);
        std::array<int,4> price{tq,tq-pair,tq-star,tq-mst};
        for(size_t b=0;b<price.size();b++){total[b]+=price[b];if(total[b]>=goal && !first[b])first[b]=q;}
    }
    std::cout<<n<<' '<<w<<' '<<m<<' '<<r<<' '<<conditioned<<' '<<goal<<' '<<c.h<<' '<<c.maxd;
    for(auto v:total)std::cout<<' '<<v;
    for(auto v:first)std::cout<<' '<<v;
    std::cout<<' '<<tests<<' '<<better<<'\n';
}

int main(int argc,char** argv){
    if(argc>1 && std::string(argv[1])=="traps"){
        ReducedWheel red(1);std::vector<int> iv{0};Prices c(128,2,1,0,true,red,iv);
        try { c(257);return 2; } catch(const std::domain_error&) {}
        try { Prices invalid(128,6,720,1,true,red,iv);return 3; }
        catch(const std::domain_error&) {}
        std::cout<<"out_of_horizon rejected; nonradical rejected\n";return 0;
    }
    if(argc>1&&std::string(argv[1])=="crt"){
        U lo,hi,d;int w,m,r;
        while(std::cin>>w>>m>>r>>d>>lo>>hi){
            if(!locked(w,m)||d*std::lcm(w,m)>hi-lo||std::gcd(d,U(w))!=1)throw std::domain_error("invalid CRT control");
            ReducedWheel red(w/std::gcd(w,m));std::vector<int> iv(m,-1);
            for(int a=0;a<m;a++)if(std::gcd(a,m)==1)iv[a]=inverse(a,m);
            Prices c(1,w,m,r,true,red,iv);c.lo=lo;c.hi=hi;c.h=d;c.prices.resize(d+1,-1);
            std::cout<<c(d)<<'\n';
        } return 0;
    }
    int wantedW=argc>1?std::stoi(argv[1]):0;
    U wantedN=argc>2?std::stoull(argv[2]):0;
    int wantedM=argc>3?std::stoi(argv[3]):0;
    std::vector<int> primes; std::vector<bool> composite(SCALES.back()+1);
    for(U i=2;i<composite.size();i++)if(!composite[i]){primes.push_back(int(i));for(U j=i*i;j<composite.size();j+=i)composite[j]=true;}
    std::map<int,ReducedWheel> greens;
    for(int w:WHEELS)if(!wantedW||w==wantedW)for(int m:MODS)if((!wantedM||m==wantedM)&&locked(w,m)){
        int k=w/std::gcd(w,m);
        auto &red=greens.try_emplace(k,k).first->second;
        std::vector<int> invs(m,-1);for(int a=0;a<m;a++)if(std::gcd(a,m)==1)invs[a]=inverse(a,m);
        for(U n:SCALES)if(!wantedN||n==wantedN)for(int mode:{0,1}){
            if(mode&&w<30)continue;
            if(!mode&&m!=1&&m!=4&&m!=8&&m!=12&&m!=24&&m!=72&&m!=720)continue;
            for(int r=0;r<m;r++)if(std::gcd(r,m)==1)solve(n,w,m,r,mode,red,invs,primes);
        }
    }
}
