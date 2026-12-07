#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using U=std::uint32_t;using I=std::int64_t;
std::vector<U> primes(U n){
 std::vector<bool> composite(n+1);std::vector<U> out;
 for(U d=2;d<=n;++d)if(!composite[d]){out.push_back(d);if(d<=n/d)for(U x=d*d;x<=n;x+=d)composite[x]=true;}return out;
}
I ch(int n,int k){if(n<k)return 0;I r=1;for(int j=1;j<=k;++j)r=r*(n-j+1)/j;return r;}
I price(int a,int b,int k){int d=2*k+1,r=a+b,s=(k+1)*(k+1);return (r?-s*ch(r-1,d):s)+ch(a,k)*ch(b,k)*(r-d);}
struct Head{
 std::vector<U> keys;I first=0,second=0,both=0,wins=0,p5floor=0,p7floor=0,absorb[4]={};std::uint64_t digest=0;
 void put(U a,U b,U pa,U pb,int ra,int rb,bool sa,bool sb,U q){
  U ka=ra?pa:UINT32_MAX,kb=rb?pb:UINT32_MAX;
  keys.push_back(std::min(ka,kb));first+=ra>0;second+=rb>0;both+=ra>0&&rb>0;wins+=!ra&&!rb;
  ++absorb[2*sa+sb];digest=digest*1000003ULL+a/pa+19ULL*(b/pb)+31ULL*(a%24)+43ULL*(b%24)+53ULL*(a%q)+71ULL*(b%q);
  p5floor+=std::max(I(0),(price(ra,rb,2)+8)/9);p7floor+=std::max(I(0),(price(ra,rb,3)+15)/16);
 }
 void report(U W,U stage,U family,U endpoint){
  const U m=keys.size();std::vector<int>prev(m+2),next(m+2);
  for(U i=0;i<=m+1;++i){prev[i]=int(i)-1;next[i]=int(i)+1;}
  std::vector<U> ids;for(U i=0;i<m;++i)if(keys[i]!=UINT32_MAX)ids.push_back(i+1);
  std::sort(ids.begin(),ids.end(),[&](U a,U b){return keys[a-1]!=keys[b-1]?keys[a-1]<keys[b-1]:a<b;});
  I energy=0,bandenergy=0;U last=0,n=0;
  for(U i:ids){U key=keys[i-1];if(key!=last&&last)std::cout<<"K "<<W<<' '<<stage<<' '<<family<<' '<<last<<' '<<n<<' '<<bandenergy<<'\n';
   if(key!=last){n=0;bandenergy=0;last=key;}
   int l=prev[i],r=next[i];I cost=2LL*(i-l)*(r-i);++n;bandenergy+=cost;energy+=cost;next[l]=r;prev[r]=l;}
  if(last)std::cout<<"K "<<W<<' '<<stage<<' '<<family<<' '<<last<<' '<<n<<' '<<bandenergy<<'\n';
  I direct=0;int gap=0;for(int i=0;i<int(m)+1;i=next[i]){int d=next[i]-i;gap=std::max(gap,d);direct+=I(d)*(d-1);}
  assert(direct==energy&&wins==I(m)-first-second+both&&p5floor==wins&&p7floor==wins);
  std::cout<<"H "<<W<<' '<<stage<<' '<<family<<' '<<endpoint<<' '<<m<<' '<<first<<' '<<second<<' '<<both<<' '<<wins<<' '<<energy<<' '<<I(m)*(m+1)<<' '<<gap<<' '<<p5floor<<' '<<p7floor<<' '<<digest;
  for(auto x:absorb)std::cout<<' '<<x;std::cout<<'\n';
 }
};
const auto bank=primes(40000);
int main(){
 U W=2;
 for(U i=1;i<=7;++i){W*=bank[i];U B=4*W,q=bank[i+1],h=bank[i],j=i+2;std::vector<std::uint8_t> prior(B/6);
  for(U stage=0;stage<2;++stage){U lo=(j+stage*q)*B,hi=lo+B+1;U size=(hi-lo)/2+2;
   std::vector<std::uint16_t>owner(size);std::vector<std::uint8_t>rank(size),sq(size);
   for(auto p:bank){if(p==2)continue;if(p>hi/p)break;
    U first=std::max(U(p*p),((lo+p)/p)*p);if(first%2==0)first+=p;
    for(U x=first;x<=hi;x+=2*p){auto k=(x-lo)/2;if(!owner[k])owner[k]=p;++rank[k];}
    I square=I(p)*p;I xs=((lo+1+square-1)/square)*square;if(xs%2==0)xs+=square;
    for(;xs<=hi;xs+=2*square)sq[(xs-lo)/2]=1;
   }
   Head heads[2];for(U wave=0;wave<B/6;++wave){std::uint8_t mask=0;
    for(U family=0;family<2;++family){U a=lo+wave*6+(family?1:5),b=a+(family?4:2);auto a0=(a-lo)/2,b0=(b-lo)/2;
     U pa=owner[a0]?U(owner[a0]):a,pb=owner[b0]?U(owner[b0]):b;
     if(pa<=h||pb<=h)continue;
     if(a%q&&b%q)mask|=1u<<family;
     heads[family].put(a,b,pa,pb,rank[a0],rank[b0],sq[a0],sq[b0],q);}
    if(!stage)prior[wave]=mask;else assert(prior[wave]==mask);}
   for(U f=0;f<2;++f)heads[f].report(W,stage,f,lo);
  }
 }
}
