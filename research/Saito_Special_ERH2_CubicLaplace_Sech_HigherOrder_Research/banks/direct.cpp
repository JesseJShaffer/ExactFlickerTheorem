// Independent unbinned prime-power sum; exact sqrt repairs remove all hardware-sqrt dependence.
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using u=uint64_t;
using w=__uint128_t;
constexpr u S=u(1)<<48, T=u(1)<<32;
w upper(w x,w d){return (x+d-1)/d;}
std::string str(w n){std::string s;do{s+=char('0'+n%10);n/=10;}while(n);std::reverse(s.begin(),s.end());return s;}
u scaled_root(u n){
 const w target=w(n)<<64;
 u k=static_cast<u>(sqrtl(static_cast<long double>(n))*T);
 while(w(k)*k>target)--k;
 while(w(k+1)*(k+1)<=target)++k;
 assert(w(k)*k<=target && w(k+1)*(k+1)>target);
 return k;
}
struct Check{u d,x;std::string chars;w lo=0,hi=0;u events=0;};
int main(){
 u l2;std::cin>>l2;
 std::vector<u> anchors(4096);for(auto& a:anchors)std::cin>>a;
 unsigned m;std::cin>>m;
 std::vector<Check> rs(m);u X=0;
 for(auto& r:rs){std::cin>>r.d>>r.x>>r.chars;X=std::max(X,r.x);}
 std::vector<bool> prime(X+1,true);prime[0]=prime[1]=false;
 for(u p=2;p*p<=X;++p)if(prime[p])for(u k=p*p;k<=X;k+=p)prime[k]=false;
 for(u p=2;p<=X;p++)if(prime[p]){
  for(u n=p,e=1;;e++){
   unsigned k=63-__builtin_clzll(n);
   u s=n<<12,a=s>>k,r=s-(a<<k);
   u w0=u((w(r)<<48)/(2*(a<<k)+r));
   u w2=u(w(w0)*w0>>48);
   u w3=u((w(w2)*w0)/(3*S));
   u ell=l2*k+anchors[a-4096]+2*(w0+w3);
   // floor(k ln2) was replaced by k*floor(ln2); pay k ticks explicitly.
   u b=ell+k+16,root=scaled_root(n);
   auto num=[](u x,bool high){
    w x2=high?upper(w(x)*x,S):(w(x)*x/S);
    w x3=high?upper(x2*x,3*S):(x2*x/(3*S));
    return w(x)+x2+x3;
   };
   w lower=(num(ell,false)<<60)/(w(e)*n*(root+1));
   w high=upper(num(b,true)<<60,w(e)*n*root);
   for(auto& row:rs)if(n<=row.x){
     int c=row.chars[p%row.d]-'1';
     int h=1+(e%2?c:c*c);row.lo+=h*lower;row.hi+=h*high;row.events++;
   }
   if(n>X/p)break;
   n*=p;
  }
 }
 for(auto& row:rs)std::cout<<row.d<<' '<<row.x<<' '<<row.events<<' '<<str(row.lo)<<' '<<str(row.hi)<<'\n';
}
