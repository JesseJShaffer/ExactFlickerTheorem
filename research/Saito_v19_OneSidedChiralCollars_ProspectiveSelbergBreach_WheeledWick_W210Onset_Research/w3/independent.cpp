// A second receiver uses absolute-coordinate sums and deletes the last prime of
// each permitted prefix. No primary C++ implementation is included.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <string>
#include <tuple>
#include <unordered_map>
#include <vector>
using I=long long;using B=__int128_t;using V=std::array<I,3>;using L=std::array<B,3>;
std::vector<int> make_primes(int n) {
    std::vector<int> ps;
    for(int p=2;p<=n;p++){
        bool prime=true;for(int r:ps){if(r>p/r)break;if(!(p%r)){prime=false;break;}}
        if(prime)ps.push_back(p);
    }
    return ps;
}
B a1(B x){return x*(x+1)/2;} B a2(B x){return x*(x+1)*(2*x+1)/6;}
std::string decimal(B x){if(x<0)return "-"+decimal(-x);if(x<10)return std::string(1,'0'+int(x));return decimal(x/10)+char('0'+x%10);}
struct Moments{
    I n,m,H,Q,L0;
    L raw(int d) const{
        assert(d<=Q);
        I s=L0/d, e=(L0+H)/d, t=(L0+H/2)/d;
        auto linear=[&](I k){return d*(a1(k)-a1(s))-B(L0)*(k-s);};
        B sum=linear(e),square=B(d)*d*(a2(e)-a2(s))-2*B(L0)*d*(a1(e)-a1(s))+B(e-s)*L0*L0;
        L out={e-s,n*(2*linear(t)+(e-t)*B(H)-sum),H*sum-square};
        for(I k=(n/d+1)*d;k<n+m;k+=d){I u=k*k-L0;--out[0];out[1]-=B(n)*std::min(u,H-u);out[2]-=B(u)*(H-u);}
        return out;
    }
    L rail(int d,int w,int sign)const{
        if(w==1){L a=raw(d);for(auto&v:a)v*=sign;return a;}
        // Build candidate functions in physical residue space independently from
        // the primary Boolean-lattice generator; table sorted by integer divisor.
        static int prev=-1;static std::vector<int> div,sgn;
        static std::array<std::vector<unsigned>,31> pos,neg;
        if(prev!=w){prev=w;div.clear();sgn.clear();
            for(int i=1;i<=w;i++)if(w%i==0){div.push_back(i);int bits=(i%2==0)+(i%3==0)+(i%5==0);sgn.push_back(bits%2?-1:1);}
            for(int y=1;y<=w;y++){pos[y].clear();neg[y].clear();
                if(y==w){pos[y]=neg[y]={(1u<<div.size())-1};continue;}
                for(unsigned f=0;f<(1u<<div.size());f++){
                    if((f>>std::distance(div.begin(),std::upper_bound(div.begin(),div.end(),y)))!=0)continue;
                    bool lo=true,hi=true;
                    for(int r=1;r<=w;r++){int v=0;for(unsigned j=0;j<div.size();j++)if((f>>j&1)&&r%div[j]==0)v+=sgn[j];
                        bool unit=std::__gcd(r,w)==1;lo&=v<=unit;hi&=v>=unit;}
                    if(lo)pos[y].push_back(f);if(hi)neg[y].push_back(f);
                }
            }
        }
        int y=std::min<I>(Q/d,w);std::array<L,8> val;
        for(unsigned j=0;j<div.size() && div[j]<=y;j++)val[j]=raw(d*div[j]);
        L a{};bool set=false;for(auto f:(sign>0?pos:neg)[y]){
            L cur{};for(unsigned i=0;i<div.size();i++)if(f>>i&1)for(int k=0;k<3;k++)cur[k]+=sgn[i]*val[i][k];
            for(int k=0;k<3;k++)if(!set || (sign>0?cur[k]>a[k]:cur[k]<a[k]))a[k]=cur[k];set=true;
        }
        for(auto&v:a)v*=sign;return a;
    }
};
struct Prefix {
    Moments mom;int w,K;std::vector<int> ps;
    std::unordered_map<uint64_t,V> cache;
    std::vector<V> lows,negatives;std::vector<unsigned char> seen;
    V own(int d,int sign){
        if(!seen[d]){for(int s:{-1,1}){
            auto h=mom.rail(d,w,s);auto &v=s<0?negatives[d]:lows[d];
            for(int k=0;k<3;k++)v[k]=h[k];
        }seen[d]=1;}
        return sign<0?negatives[d]:lows[d];
    }
    // F(d,mask) includes the signed root. For a positive branch one missing
    // child invalidates the complete branch. For a negative branch only a
    // positive child can credit mass.
    V seeds(int d,int mask,int sign){
        if(d>mom.Q)return {};
        for(int i=K-1;i>=0 && mask;i--)if(mask&(1<<i)){
            if(I(d)*ps[i]<=mom.Q)break;
            if(sign>0)return {};mask^=1<<i;
        }
        if(!mask)return own(d,sign);
        auto id=(uint64_t(d)<<(K+1))+(unsigned(mask)<<1)+(sign==1);
        auto stored=cache.find(id);if(stored!=cache.end())return stored->second;
        V best={INT64_MIN,INT64_MIN,INT64_MIN};
        for(int i=K-1;i>=0;i--)if(mask&(1<<i)){
            int sub=mask^(1<<i);
            V prior=seeds(d,sub,sign),gain=seeds(d*ps[i],sub,-sign);
            for(int k=0;k<3;k++)best[k]=std::max(best[k],prior[k]+(sign<0?std::max(I(0),gain[k]):gain[k]));
        }
        cache.emplace(id,best);return best;
    }
    V mixed(int d,int pre,int mask,int sign){
        if(d>mom.Q)return {};
        if(sign>0&& ((pre>K && I(d)*ps[pre-1]>mom.Q)||(mask&&I(d)*ps[31-__builtin_clz(unsigned(mask))]>mom.Q)))return {};
        V total=seeds(d,mask,sign);
        int j=std::upper_bound(ps.begin(),ps.begin()+pre,mom.Q/d)-ps.begin();
        for(int i=j-1;i>=K;i--){
            if(sign<0 && i>K && I(d)*ps[i]*ps[i-1]>mom.Q)continue;
            V y=mixed(d*ps[i],i,mask,-sign);
            for(int k=0;k<3;k++)total[k]+=sign<0?std::max(y[k],I(0)):y[k];
        }
        return total;
    }
    void run(bool stop=true){
        int full=(1<<K)-1;V ans=own(1,1);std::array<bool,3> done{};
        for(int i=0;i<int(ps.size());++i){
            cache.clear();if(i<K)ans=seeds(1,(1<<(i+1))-1,1);
            else {auto v=mixed(ps[i],i,full,-1);for(int j=0;j<3;j++)ans[j]+=v[j];}
            std::cout<<ps[i];
            for(int k=0;k<3;k++){std::cout<<" "<<ans[k];done[k]|=ans[k]<=0;}
            std::cout<<"\n";if(stop&&done[0]&&done[1]&&done[2])break;
        }
    }
};
struct Chain {
    Moments mom;int w;std::vector<int> ps;
    L sum(int d,int limit,int sign){
        L out=mom.rail(d,w,sign);
        size_t j=std::upper_bound(ps.begin(),ps.begin()+limit,mom.Q/d)-ps.begin();
        for(int i=int(j)-1;i>=0;i--){
            I h=I(d)*ps[i];
            if(sign<0&&i&&h*ps[i-1]>mom.Q)continue;
            L child=sum(h,i,-sign);
            for(int k=0;k<3;k++)out[k]+=sign<0?std::max(B(0),child[k]):child[k];
        }return out;
    }
};
int main(int argc,char**argv){
    assert(argc>=5);
    std::string mode(argv[1]);I n=std::stoll(argv[2]);int w=std::stoi(argv[3]),k=std::stoi(argv[4]);
    if(mode=="prefix"){
        auto ps=make_primes(n);ps.erase(std::remove_if(ps.begin(),ps.end(),[&](int p){return w%p==0;}),ps.end());
        Prefix e{{n,1,2*n,2*n,n*n},w,k,ps};e.lows.resize(2*n+1);e.negatives.resize(2*n+1);e.seen.resize(2*n+1);
        e.run();return 0;
    }
    if(mode=="chaintips"){
        assert(argc==6&&n<=2048);int m=std::stoi(argv[5]);auto ps=make_primes(n+m-1);
        ps.erase(std::remove_if(ps.begin(),ps.end(),[&](int p){return w%p==0;}),ps.end());
        I h=I(n+m)*(n+m)-n*n-1;assert(h<1000000);
        Prefix e{{n,m,h,h,n*n},w,k,ps};e.lows.resize(h+1);e.negatives.resize(h+1);e.seen.resize(h+1);e.run(false);return 0;
    }
    assert(mode=="chain"&&argc==6);
    for(int m=k;m<=std::stoi(argv[5]);m++){
        auto ps=make_primes(n+m-1);ps.erase(std::remove_if(ps.begin(),ps.end(),[&](int p){return w%p==0;}),ps.end());
        I Q=2*n*m+I(m)*m;
        Chain c{{n,m,Q-1,Q,n*n},w,ps};L x=c.sum(1,ps.size(),1);
        std::cout<<m;for(B z:x)std::cout<<" "<<decimal(z);std::cout<<std::endl;
    }
}
