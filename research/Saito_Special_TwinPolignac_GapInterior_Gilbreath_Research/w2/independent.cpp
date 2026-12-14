// Independent verifier: split the squarefree modulus into coprime left/right
// factors, use an explicit Bezout solution, and fold the divisor tree bottom-up.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using I=long long; using Z=__int128_t;
constexpr I unit=1LL<<40;
std::string print(Z x){if(x<0)return "-"+print(-x);if(x<10)return std::string(1,char('0'+x%10));return print(x/10)+char('0'+x%10);}
I egcd(I a,I b,I&x,I&y){if(!b){x=1;y=0;return a;}I u,v;I g=egcd(b,a%b,u,v);x=v;y=u-a/b*v;return g;}
std::array<I,2> sumclass(I L,I Q,I e,I residue){
    auto prefix=[&](I end){I first=L<residue?0:(L-residue)/e+1, last=end<residue?-1:(end-residue)/e;
        if(end<residue||last<first)return std::array<I,2>{0,0};
        I n=last-first+1;
        return std::array<I,2>{n,n*(2*(first*e+residue-L)+(n-1)*e)/2};};
    auto a=prefix(L+Q),b=prefix(L+Q/2);
    return {a[0],2*b[1]-a[1]+Q*(a[0]-b[0])};
}
struct TreeNode {int e,sign,pi,parent; std::vector<int> factors; std::array<Z,6> prices{};};
struct Test {
    I L,Q,d;
    std::vector<int> primes;
    Test(I anchor,I length,I shift):L(anchor),Q(length),d(shift){for(int p=2;p<997;p++){
        bool ok=true;for(int j=2;j<=p/j;j++)if(p%j==0)ok=false;if(ok)primes.push_back(p);}}
    std::array<Z,6> rootbranch(int pi){
        std::vector<TreeNode> a{{primes[pi],-1,pi,-1,{primes[pi]},{}}};
        for(size_t i=0;i<a.size();i++){
            int e=a[i].e, sign=a[i].sign, n=a[i].pi; auto factors=a[i].factors;
            for(int j=0;j<n;j++){
                I ne=I(e)*primes[j];if(ne>Q)break;
                if(sign<0 && j && ne*primes[j-1]>Q)continue;
                auto child=factors;child.push_back(primes[j]);
                a.push_back({int(ne),-sign,j,int(i),std::move(child),{}});
            }
        }
        for(int i=int(a.size())-1;i>=0;i--){
            auto& n=a[i];I e=n.e;std::array<I,2> hits{};I nu=0;
            if(e>Q)throw std::runtime_error("support");
            for(unsigned m=0;m<(1u<<n.factors.size());m++){
                I left=1,right=1;
                for(size_t j=0;j<n.factors.size();j++){int p=n.factors[j];if(m>>j&1){
                    if(d%p==0){right=0;break;}right*=p;
                }else left*=p;}
                if(!right)continue;
                I u,v;egcd(left,right,u,v);I t=(-d*u%right+right)%right;
                auto h=sumclass(L,Q,e,t*left);nu++;hits[0]+=h[0];hits[1]+=h[1];
            }
            for(int k=0;k<2;k++){
                I w=k?Q*Q/4:Q;Z main_lo=Z(unit)*nu*w/e, main_hi=(Z(unit)*nu*w+e-1)/e;
                Z obs=Z(unit)*hits[k];int s=n.sign;
                // s*main-|hits-main| = min(s*hits, s*(2*main-hits)) for s=1
                // and = min(-hits,hits-2*main) for s=-1.
                Z l=s==1?2*main_lo-obs:obs-2*main_hi;
                Z u=s==1?2*main_hi-obs:obs-2*main_lo;
                n.prices[3*k]+=s*hits[k];
                n.prices[3*k+1]+=std::min(s*obs,l);n.prices[3*k+2]+=std::min(s*obs,u);
            }
            if(i){auto& parent=a[n.parent];for(int k=0;k<6;k++)parent.prices[k]+=parent.sign>0?n.prices[k]:std::max(Z(0),n.prices[k]);}
        }
        return a[0].prices;
    }
    void run(){
        std::array<Z,6> s={Q,Z(Q)*unit,Z(Q)*unit,Q*Q/4,Z(Q*Q/4)*unit,Z(Q*Q/4)*unit};
        for(size_t i=0;i<primes.size();i++){auto r=rootbranch(i);
            std::cout<<L<<' '<<Q<<' '<<d<<' '<<primes[i];for(int k=0;k<6;k++){s[k]+=r[k];std::cout<<' '<<print(s[k]);}
            std::cout<<'\n';if(s[0]<=0&&s[3]<=0&&s[2]<=0&&s[5]<=0)return;}
        throw std::runtime_error("exhausted public primes");
    }
};
int main(){for(I L:{1000000,100000000,1000000000})for(int Q:{4096,16384,65536,262144,1048576})for(int d:{2,4,6,12,30,210})Test(L,Q,d).run();}
