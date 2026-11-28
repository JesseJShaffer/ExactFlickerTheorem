#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <tuple>
#include <vector>

using U = uint64_t;
using V = unsigned;
U root(U n) {
    U t=std::sqrt((long double)n);
    while ((t+1)*(t+1)<=n) ++t;
    while (t*t>n) --t;
    return t;
}
std::vector<V> primes(V N) {
    std::vector<bool> a(N+1,true); std::vector<V> v;
    for (V n=2;n<=N;++n) if(a[n]){
        v.push_back(n);
        if(n<=N/n) for(V m=n*n;m<=N;m+=n)a[m]=false;
    }
    return v;
}
V powmod(U a,U e,V p) {
    U r=1; a%=p;
    while(e){if(e&1)r=r*a%p; a=a*a%p; e>>=1;}
    return r;
}
V sqrtmod(V a,V p) {
    if(!a) return 0;
    if(powmod(a,(p-1)/2,p)!=1)return p;
    if(p%4==3)return powmod(a,(p+1)/4,p);
    V h=p-1,s=0,z=2;
    while((h&1)==0){h/=2;++s;}
    while(powmod(z,(p-1)/2,p)==1)++z;
    U c=powmod(z,h,p),y=powmod(a,(h+1)/2,p),t=powmod(a,h,p);
    while(t!=1){
        U v=t; V j=0;while(v!=1){v=v*v%p;++j;}
        U w=powmod(c,1ULL<<(s-j-1),p); c=w*w%p;y=y*w%p;t=t*c%p;s=j;
    }
    return y;
}
struct Root {V p,off;};
U class_number(U d) {
    // b=1+2j, b^2+D=4ac, |b|<=a<=c, with the reduced boundary counted once.
    assert(d%8==3);
    V J=(root(d/3)-1)/2;
    V upper=root(((2ULL*J+1)*(2ULL*J+1)+d)/4);
    std::vector<Root> roots;
    for(V p:primes(upper)){
        if(p==2)continue;
        V z=sqrtmod((p-d%p)%p,p);
        if(z==p)continue;
        V j=U((z+p-1)%p)*((p+1)/2)%p;
        if(j<=J)roots.push_back({p,j});
        if(z){j=U((2*p-z-1)%p)*((p+1)/2)%p;if(j<=J)roots.push_back({p,j});}
    }
    U h=0;const V chunk=1<<17;
    for(V L=0;L<=J;L+=chunk){
        V R=std::min(J+1,L+chunk),n=R-L;
        std::vector<U> rem(n);
        std::vector<int> head(n,-1),next;std::vector<V> fac,expon;
        for(V j=L;j<R;++j){U b=2ULL*j+1;rem[j-L]=(b*b+d)/4;}
        for(auto [p,o]:roots){
            V j=o>=L?o:o+(L-o+p-1)/p*p;
            for(;j<R;j+=p){
                auto& m=rem[j-L];assert(m%p==0);
                V e=0;do{m/=p;++e;}while(m%p==0);
                fac.push_back(p);expon.push_back(e);next.push_back(head[j-L]);head[j-L]=fac.size()-1;
            }
        }
        std::vector<U> div;div.reserve(4096);
        for(V j=L;j<R;++j){
            U b=2ULL*j+1,norm=(b*b+d)/4;
            div.clear();div.push_back(1);if(rem[j-L]>1)div.push_back(rem[j-L]);
            for(int k=head[j-L];k>=0;k=next[k]){
                size_t ndiv=div.size(); U pow=1;
                for(V e=1;e<=expon[k];++e){pow*=fac[k];for(size_t i=0;i<ndiv;++i)div.push_back(div[i]*pow);}
            }
            for(U a:div)if(b<=a&&a<=norm/a)h+=1+(b<a&&a<norm/a);
        }
    }
    return h;
}
int symbol(U d, V p) {
    if(p==2)return -1; // all requested D == 3 mod 8
    V a=(p-d%p)%p;int sign=1;
    while(a){
        while(!(a&1)){a/=2;if((p&7)==3||(p&7)==5)sign=-sign;}
        if((a&3)==3&&(p&3)==3)sign=-sign;
        V r=p%a;p=a;a=r;
    }
    return p==1?sign:0;
}
using Count=std::array<U,8>;
void weights(U d,V N,bool fine) {
    assert(d%8==3);
    const auto ps=primes(root(N));std::vector<int> ch;
    for(auto p:ps)ch.push_back(symbol(d,p));
    // Coefficient grouping has dyadic endpoints; split the immutable 210-prefix explicitly.
    const U A=210,F=U(N)+2*A, joint=std::lcm(d,A);
    std::vector<V> bounds; for(V a=1;a<=N;){
        V width=1U<<std::max(0,31-__builtin_clz(a)-(fine?16:8));
        V end=std::min(N+1,(a/width+1)*width);if(a<210)end=std::min<V>(end,210);
        bounds.push_back(a);a=end;
    }
    bounds.push_back(N+1);std::vector<Count> hist(bounds.size()-1);
    std::map<std::tuple<V,V,V>, Count> owners;
    U hash=1469598103934665603ULL,nhits=0,borrows=0,bi=0;
    auto mix=[&](U v){hash=(hash^v)*1099511628211ULL;};
    const V block=1<<17;
    for(V L=1;L<=N;L+=block){
        V R=std::min(N+1,L+block),num=R-L;
        std::vector<V> rem(num),first(num);std::iota(rem.begin(),rem.end(),L);
        std::vector<std::array<V,4>> c(num,{1,1,1,1});
        for(size_t i=0;i<ps.size();++i){
            V p=ps[i];if(p>R-1||U(p)*p>=R)break;
            for(V n=(L+p-1)/p*p;n<R;n+=p){
                auto &w=c[n-L];if(!w[0])continue;
                auto &r=rem[n-L]; V e=0;do{r/=p;++e;}while(r%p==0);
                if(p<=n/p&&!first[n-L]) first[n-L]=p;
                int s=ch[i];V a=s<0?!(e&1):s==0?1:e+1;
                V ex=s<0?0:s==0?(e==1):2;
                w[0]*=a;w[1]*=(p<=5?ex:a);w[2]*=(p<=7?ex:a);w[3]*=ex;
            }
        }
        for(V n=L;n<R;++n){
            auto w=c[n-L]; if(!w[0])continue;
            V r=rem[n-L];if(r>1){int s=symbol(d,r);for(auto &v:w)v*=1+s;}
            if(!w[0])continue;
            while(n>=bounds[bi+1])++bi;
            V p=first[n-L],source=p?p:n;
            U u=n/source,rm=n%source,t=n/A,sl=n%A,m=F-n,tr=m/A,sr=m%A;
            bool borrow=sl>F%A; assert(tr==F/A-t-borrow&&A*tr+sr==m);
            assert(n==A*t+sl&&n==source*u+rm&&(!p||U(p)*p<=n));
            assert(n==joint*(n/joint)+n%joint&&m==joint*(m/joint)+m%joint);
            U lower=root((1ULL<<60)/n),upper=lower+(lower*lower*n!=(1ULL<<60));
            for(int j=0;j<4;++j){hist[bi][2*j]+=w[j]*lower;hist[bi][2*j+1]+=w[j]*upper;}
            V chir=!(n&1)?0:(n%4==1?1:3);
            // Nontrivial W_p owners are disjoint. Header 1 denotes a prime self-hit, 0 the unit.
            V role=p?p:(n==1?0:1);
            auto &o=owners[{role,chir,t==0?0U:1U}];++o[0];o[1]+=borrow;
            for(int i=0;i<4;++i)o[i+2]+=w[i];
            ++nhits;borrows+=borrow;
            for(U val:std::array<U,12>{n,t,sl,source,u,rm,tr,sr,m/source,m%source,U(n)/(U(source)*source),U(n)%(U(source)*source)})mix(val);
        }
    }
    std::cout<<"H "<<nhits<<" "<<borrows<<" "<<hash<<" "<<joint<<"\n";
    for(size_t i=0;i<hist.size();++i)if(hist[i][1]){std::cout<<"B "<<bounds[i]<<" "<<bounds[i+1]-1;for(U v:hist[i])std::cout<<" "<<v;std::cout<<"\n";}
    for(auto &[key,o]:owners){auto [p,c,t]=key;std::cout<<"O "<<p<<" "<<c<<" "<<t;for(int i=0;i<6;++i)std::cout<<" "<<o[i];std::cout<<"\n";}
}
int main(int argc,char**argv){
    if(argc<3)return 1;U d=std::stoull(argv[2]);
    if(std::string(argv[1])=="class")std::cout<<class_number(d)<<"\n";
    else if(argc==4)weights(d,std::stoul(argv[3]),std::string(argv[1])=="endpoint");
    else return 1;
}
