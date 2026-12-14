// Pointwise K=9 signed Buchstab trees on admitted progression prices.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <limits>
#include <map>
#include <numeric>
#include <string>
#include <unordered_map>
#include <vector>
#include "wheel.hpp"
using I=long long;using i64=long long;using Z=__int128_t;
using Row=std::array<Z,3>;
std::string dec(Z x){if(x<0)return "-"+dec(-x);return x<10?std::string(1,'0'+int(x)):dec(x/10)+char('0'+int(x%10));}
std::vector<int> primes(int n){std::vector<bool> s(n+1);std::vector<int>a;for(int j=2;j<=n;j++)if(!s[j]){a.push_back(j);for(I u=I(j)*j;u<=n;u+=j)s[u]=true;}return a;}
#include "plan.hpp"

struct Formula {int degree,den;std::vector<std::pair<int,int>> terms;};
const std::vector<Formula>& menu(int b,int p){
    static const int ps[]={2,3,5,7,11,13,17,19,23,29,31};
    static std::map<std::pair<int,int>,std::vector<Formula>> cache;
    auto key=std::make_pair(std::min(b,100000),std::min(p,32));
    auto it=cache.find(key);if(it!=cache.end())return it->second;
    auto& list=cache[key];
    for(int n=0,w=1;n<=6&&w<=b;n++,w*=ps[n-1]){
        if(n&&ps[n-1]>=p)break;
        std::vector<std::pair<int,int>> wh={{1,1}};
        for(int j=0;j<n;j++){int k=wh.size();for(int h=0;h<k;h++)wh.push_back({wh[h].first*ps[j],-wh[h].second});}
        list.push_back({1,1,wh});
        for(int stop=n;stop<11&&ps[stop]<p;stop++){
            if(I(w)*ps[stop]>b)break;
            {auto f=wh;for(auto e:wh)f.push_back({e.first*ps[stop],-e.second});list.push_back({1,1,f});}
            for(int deg:{2,4,6}){
                if(stop-n+1<deg)continue;
                I top=w;for(int j=0;j<deg;j++)top*=ps[stop-j];if(top>b)continue;
                int den=deg*(deg+1)/2;
                Formula f{deg,den,{}};
                auto build=[&](auto&& self,int off,int size,int prod)->void{
                    int c=(size%2?-1:1)*(size<=deg-2?den:size==deg-1?den-1:deg*(deg-1)/2);
                    for(auto e:wh)f.terms.push_back({prod*e.first,c*e.second});
                    if(size<deg)for(int j=off;j<=stop;j++)self(self,j+1,size+1,prod*ps[j]);
                };
                build(build,n,0,1);list.push_back(std::move(f));
            }
        }
    }
    return list;
}

struct Bounds{Row lo{},hi{};};
struct Shell{
    const int n,m,w,base,res; const bool cat;
    const uint64_t L,U,H;const int limit;
    WheelFormula rotor;
    std::vector<int> ps;std::vector<I> limits;
    inline static std::unordered_map<uint64_t,SeedPlan> plans;
    Z scale=1;
    std::vector<std::array<Z,2>> weights;
    std::vector<bool> square;
    std::unordered_map<int,Bounds> memo;
    Shell(int n_,int m_,int w_,int mode):n(n_),m(m_),w(w_),base(mode==0?1:mode==1?2:4),res(mode==3?3:1),cat(mode!=0),L(uint64_t(n)*n),U(uint64_t(n+m)*(n+m)-1),H(U-L),limit(H/base),rotor(w),ps(primes(n+m-1)){
        ps.erase(std::remove_if(ps.begin(),ps.end(),[&](int p){return w%p==0||base%p==0;}),ps.end());
        limits={1};for(int i=0;i<9;i++){size_t s=limits.size();for(size_t j=0;j<s;j++)limits.push_back(limits[j]*ps[i]);}std::sort(limits.begin(),limits.end());
        // S times the quadratic numerator fits signed 128 bits on all published cells.
        if(cat){scale=Z(L)*L*65536;weights.resize(H+1);square.resize(H+1);
            for(uint64_t a=n+1;a<uint64_t(n+m);a++)square[a*a-L]=true;
            for(uint64_t u=1;u<=H;u++){
                uint64_t x=L+u;if(x%base!=uint64_t(res)||square[u])continue;
                Z den=Z(x)*x,s=scale*u*(H-u);assert(s>=0);
                weights[u]={scale/den,s/den};
            }
        }
    }
    Bounds raw(int d,uint64_t start=0){
        assert(d>0&&d<=limit&&std::gcd(d,base)==1);
        if(!start&&cat){auto it=memo.find(d);if(it!=memo.end())return it->second;}
        uint64_t low=std::max(uint64_t(L+1),start);
        uint64_t k=(low+d-1)/d;
        if(base>1){while((uint64_t(d)*k)%base!=uint64_t(res))++k;}
        uint64_t first=uint64_t(d)*k;
        if(first>U)return {};
        uint64_t st=uint64_t(d)*base,a=first-L;
        Bounds b;
        if(cat){
            for(uint64_t u=a;u<=H;u+=st){if(square[u])continue;
                Z den=Z(L+u)*(L+u), poly=Z(u)*(H-u);
                for(int j=0;j<2;j++){Z v=weights[u][j];b.lo[j]+=v;b.hi[j]+=v+(v*den!=(j?scale*poly:scale));}
                ++b.lo[2];++b.hi[2];
            }
            if(!start)memo.emplace(d,b);
            return b;
        }
        Z c=1+(H-a)/st;
        Z sum=c*a+Z(st)*c*(c-1)/2;
        Z sum2=c*a*a+Z(a)*st*c*(c-1)+Z(st)*st*c*(c-1)*(2*c-1)/6;
        Z left=a>H/2?0:1+(H/2-a)/st;
        Z ls=left*a+Z(st)*left*(left-1)/2;
        b.lo={c,n*(2*ls+(c-left)*H-sum),Z(H)*sum-sum2};
        for(uint64_t s=(uint64_t(n)/d+1)*d;s<uint64_t(n+m);s+=d){
            uint64_t x=s*s;if(x<low)continue;uint64_t u=x-L;b.lo[0]--;b.lo[1]-=Z(n)*std::min(u,H-u);b.lo[2]-=Z(u)*(H-u);
        }
        b.hi=b.lo;return b;
    }
    Row own(int d,int sign){
        if(cat||w==1){auto b=raw(d);auto r=sign>0?b.lo:b.hi;if(sign<0)for(auto& a:r)a=-a;return r;}
        auto r=rotor.price<Z>(d,limit,sign,[&](int h){return raw(h).lo;});if(sign<0)for(auto& a:r)a=-a;return r;
    }
    Row score(int d,int mask,int j,int sign){
        if(d>limit||(sign>0&&((j>9&&I(d)*ps[j-1]>limit)||(mask&&I(d)*ps[31-__builtin_clz(unsigned(mask))]>limit))))return {};
        int pos=std::upper_bound(limits.begin(),limits.end(),limit/d)-limits.begin()-1;
        uint64_t key=((uint64_t(base>1?2:w)*32+ps[0])*512+pos)*1024+2*mask+(sign>0);
        auto it=plans.try_emplace(key,ps,limits[pos],mask,sign,!cat&&w==1).first;
        auto rawfn=[&](int h,int s){return own(h,s);};
        Row out=it->second.evaluate<Z>(d,rawfn);
        for(int i=9;i<j;i++){I dd=I(d)*ps[i];if(dd>limit)break;if(sign<0&&i>9&&dd*ps[i-1]>limit)break;
            Row add=score(dd,mask,i,-sign);for(int k=0;k<3;k++)if(sign>0||add[k]>0)out[k]+=add[k];}
        return out;
    }
    Row unresolved_owner(int p){
        // Full odd quotient carrier when the chiral p-progression is invisible.
        // The upper charge uses both sign rails and every summand rounds upward.
        assert(cat && uint64_t(base)*p>H && uint64_t(p)<=H);
        uint64_t period=(uint64_t(2)*p<=H?2:1)*uint64_t(p);
        uint64_t k=L/p+1;if(period==uint64_t(2)*p && k%2==0)++k;
        Row upper{};for(uint64_t a=k*p;a<=U;a+=period){
            uint64_t u=a-L;if(square[u])continue;
            Z den=Z(a)*a;
            upper[0]+=(scale+den-1)/den;upper[1]+=(scale*u*(H-u)+den-1)/den;++upper[2];
        }
        return upper;
    }
    Row caps(int p,Row debit,std::array<int,3>& win,Row& pure,std::array<int,3>& pureWin){
        Row upper;upper.fill(Z(1)<<125);
        win={0,0,0};int budget=limit/p;
        if(budget==0){pure=debit;pureWin={1,1,1};return debit;}
        std::unordered_map<int,Bounds> local;
        auto at=[&](int e)->const Bounds&{auto it=local.find(e);if(it==local.end()){
            auto b=raw(p*e,p>n?uint64_t(p)*p:0);it=local.emplace(e,b).first;}return it->second;};
        auto price=[&](const Formula&f){
            Row r{};
            for(auto [e,c]:f.terms){
                // Every address of a B=2 or 4 lane is odd.
                if(base>1&&e%2==0)continue;
                const auto& bounds=at(e);const Row&a=c>0?bounds.hi:bounds.lo;for(int k=0;k<3;k++)r[k]+=c*a[k];}
            for(int k=0;k<3;k++){
                assert(r[k]>=0);
                Z rounded;if(cat&&k<2)rounded=(r[k]+f.den-1)/f.den;
                else {int lattice=!cat&&k==1?n:1;rounded=r[k]/(f.den*lattice)*lattice;}
                if(rounded<upper[k]){upper[k]=rounded;win[k]=f.degree;}
            }
        };
        // For odd raw lanes an extra factor of two buys no distribution information.
        // Use the odd-only menu as well as the general quotient-wheel formulas.
        for(auto&f:menu(budget,p))price(f);
        if(base>1){for(auto&f:menu(2*budget,p)){
            bool ok=true;for(auto[e,c]:f.terms)if(e%2&&e>budget){ok=false;break;}if(ok)price(f);}}
        pure=upper;pureWin=win;for(int k=0;k<3;k++)if(debit[k]<=upper[k]){upper[k]=debit[k];win[k]=0;}
        return upper;
    }
    int run(int specific,bool detail){
        int z=0;while(uint64_t(z+1)*(z+1)*(z+1)<=U)++z;
        int zmin=specific?specific:z,tip=0; Row lower{},cum{},cap{},bands[3]{};
        int winners[3][7]{},pwin[3][7]{};int bins[3]{};Row pureCap{},pureBands[3]{};
        for(int i=0;i<int(ps.size());i++){
            int p=ps[i];assert(p<=n+m-1);
            Row debit{};if(i<9)cum=score(1,(1<<(i+1))-1,9,1);
            else if(p>limit){debit=unresolved_owner(p);for(int j=0;j<3;j++)cum[j]-=debit[j];}
            else {auto dy=score(p,511,i,-1);for(int j=0;j<3;j++){assert(dy[j]<=0);debit[j]=-dy[j];cum[j]+=dy[j];}}
            if(p<=zmin||(i==0&&p>zmin)){lower=cum;tip=i+1==int(ps.size())?n+m-1:ps[i+1]-1;continue;}
            if(i<9)continue;
            std::array<int,3>winner,pwinner;Row pure;Row v=caps(p,debit,winner,pure,pwinner);
            int band=p<=H/30?0:p<=H/6?1:2;++bins[band];
            for(int k=0;k<3;k++){winners[k][winner[k]]++;cap[k]+=v[k];bands[band][k]+=v[k];pwin[k][pwinner[k]]++;pureCap[k]+=pure[k];pureBands[band][k]+=pure[k];}
            if(detail){std::cout<<"owner "<<p;for(Z x:v)std::cout<<" "<<dec(x);for(Z x:pure)std::cout<<" "<<dec(x);std::cout<<"\n";}
        }
        std::cout<<"row "<<n<<" "<<m<<" "<<w<<" "<<base<<" "<<res<<" "<<zmin<<" "<<tip<<" "<<H<<" "<<dec(scale);
        for(int j=0;j<3;j++){std::cout<<" "<<dec(lower[j])<<" "<<dec(cap[j])<<" "<<dec(cum[j]);for(int g:{0,1,2,4,6})std::cout<<" "<<winners[j][g];for(int b=0;b<3;b++)std::cout<<" "<<dec(bands[b][j]);}
        for(int j=0;j<3;j++){std::cout<<" "<<dec(pureCap[j]);for(int g:{1,2,4,6})std::cout<<" "<<pwin[j][g];for(int b=0;b<3;b++)std::cout<<" "<<dec(pureBands[b][j]);}
        std::cout<<std::endl;
        int bits=0;for(int k=0;k<3;k++)if(lower[k]>cap[k])bits|=1<<k;return bits;
    }
};
int main(int argc,char**argv){
    assert(argc==8);int n=std::stoi(argv[1]),w=std::stoi(argv[2]),mode=std::stoi(argv[3]),start=std::stoi(argv[4]),end=std::stoi(argv[5]),z=std::stoi(argv[6]);bool detail=std::stoi(argv[7]);
    bool stop=end<0;int seen=0;if(stop)end=-end;for(int m=start;m<=end;m++){Shell e(n,m,w,mode);seen|=e.run(z,detail);if(stop&&seen==7)break;}
}
