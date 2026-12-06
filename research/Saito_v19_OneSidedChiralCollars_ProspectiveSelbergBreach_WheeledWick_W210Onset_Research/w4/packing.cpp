// Chiral packing on the quotient coordinate. No prime labels for shell elements.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <tuple>
#include <vector>
using I=long long;
const int NW[]={30,210,2310,30030,510510}, MOD[]={1,4,8,12,16,18,24,36,48,72}, SCALE[]={16384,32768,65536,131072};
std::vector<int> primes;
int inv(int a,int n){int t=0,b=1,u=n,v=a%n;while(v){int q=u/v,rem=u-q*v;u=v;v=rem;int h=t-q*b;t=b;b=h;}assert(u==1);return (t%n+n)%n;}
struct Reduced {
 int k; std::vector<int> pref; std::map<int,std::pair<int,int>> spans;
 explicit Reduced(int n):k(n),pref(2*n+1){for(int i=0;i<2*k;i++)pref[i+1]=pref[i]+(std::gcd(i,k)==1);}
 I count(I x)const{if(x<0)return 0;I t=x+1;return (t/k)*pref[k]+pref[t%k];}
 std::pair<int,int> span(int size){
   const int base=(size/k)*pref[k],tail=size%k;
   auto it=spans.find(tail);
   if(it==spans.end()){
     int lo=k,hi=0;for(int j=0;j<k;j++){int c=pref[j+tail]-pref[j];lo=std::min(lo,c);hi=std::max(hi,c);}
     it=spans.emplace(tail,std::make_pair(lo,hi)).first;
   }
   return {base+it->second.first,base+it->second.second};
 }
};
std::map<int,Reduced> reduced;
struct Context {
 int n,w,m,r,v,period,hor; I L,U;Reduced &wheel;std::vector<int> counts;
 Context(int N,int W,int M,int R,int V,int H,Reduced &K):n(N),w(W),m(M),r(R),v(V),period(std::lcm(w,m)),hor(H),L(I(n)*n),U(L+2*n),wheel(K),counts(H+1,-1){}
 I rank(I x,int a)const{
   if(x<a)return 0;
   int sh=wheel.k==1?0:I(a)*v%wheel.k;
   return wheel.count((x-a)/m+sh)-wheel.count(sh-1);
 }
 int count(int d){
   assert(d>=1&&d<=hor&&std::gcd(d,w)==1);
   int &c=counts[d];if(c>=0)return c;
   for(I x:{L,U}){
     I t=x/period,rslot=x%period,u=x/d,rem=x%d;
     assert(t*period+rslot==I(d)*u+rem && rem<d && rslot<period);
   }
   int a=m==1?0:r*inv(d%m,m)%m;
   I lo=L/d, hi=U/d, tile=I(m)*wheel.k, whole=(hi-lo)/tile;
   I full=whole*wheel.pref[wheel.k];
   I partial=rank(hi,a)-rank(lo+whole*tile,a);
   c=rank(hi,a)-rank(lo,a);
   assert(c==full+partial);
   return c;
 }
 int cap(I d){int s=(2*n+d-1)/d;return wheel.span((s+m-1)/m).second;}
};
void solve(int n,int w,int m,int r,bool conditioned,Reduced &red,int v){
 int period=std::lcm(w,m),h=conditioned?2*n:2*n/period;
 Context c(n,w,m,r,v,h,red);
 int goal=h?c.count(1):red.span(2*n/m).first;
 int used=0;std::array<I,3> total{};std::array<int,3> hit{};
 std::vector<int> prev;int cut=0;while((cut+1)*(cut+1)<=2*n)++cut;
 for(int q:primes){
   if(q>n)break;if(w%q==0)continue;
   int tq=q<=h?c.count(q):c.cap(q);
   std::vector<std::pair<int,int>> parents;
   for(int p:prev){if(I(p)*q>h)break;int t=c.count(q*p);if(t)parents.emplace_back(p,t);}
   prev.push_back(q);
   int best=0,strong=0,base=0;
   auto ov=[&](int p,int f,int t,int b){I d=I(q)*p*f;return d<=h?c.count(d):std::min({t,b,c.cap(d)});};
   for(size_t j=0;j<parents.size();j++){
     auto [p,t]=parents[j];int penalty=0,pair=t;
     for(size_t i=0;i<j;i++){auto [f,b]=parents[i];int u=ov(p,f,t,b);penalty+=u;pair=std::max(pair,b+t-u);}
     base=std::max({base,pair,base+t-penalty});
   }
   best=base;
   for(int variant=0;variant<4;variant++){
     if(variant==1)std::reverse(parents.begin(),parents.end());
     if(variant==2)std::sort(parents.begin(),parents.end(),[](auto a,auto b){return std::tie(a.second,a.first)>std::tie(b.second,b.first);});
     if(variant==3)std::sort(parents.begin(),parents.end(),[](auto a,auto b){return std::tie(a.second,a.first)<std::tie(b.second,b.first);});
     std::vector<std::pair<int,int>> kept;int value=0,improved=0,smallest=0;
     for(auto [p,t]:parents){
       int penalty=0,saving=0;
       for(auto [f,b]:kept){
         penalty+=ov(p,f,t,b);I d=I(q)*p*f;if(f!=smallest&&d<=h/smallest)saving+=c.count(d*smallest);
       }
       if(t>penalty){value+=t-penalty;improved+=t-penalty+saving;kept.emplace_back(p,t);smallest=smallest?std::min(p,smallest):p;}
       else strong=std::max(strong,improved+std::max(0,t-penalty+saving));
     }
     best=std::max(best,value);strong=std::max(strong,improved);
   }
   strong=std::max(best,strong);assert(strong<=tq);
   int costs[3]={tq,tq-best,tq-strong};for(int i=0;i<3;i++){total[i]+=costs[i];if(!hit[i]&&total[i]>=goal)hit[i]=q;}
   if(q<=cut)used+=costs[2];
   if(q>=cut&&hit[2])break;
 }
 std::cout<<n<<' '<<w<<' '<<m<<' '<<r<<' '<<conditioned<<' '<<h<<' '<<goal<<' '<<hit[0]<<' '<<hit[1]<<' '<<hit[2]<<' '<<cut<<' '<<std::max(0,goal-used)<<' '<<(hit[2]?0:std::max<I>(0,goal-total[2]))<<'\n';
}
int main(int argc,char** argv){
 if(argc==2){
   int w,m,r,d; I lo,hi;
   while(std::cin>>w>>m>>r>>d>>lo>>hi){
     assert(std::gcd(w,d)==1 && std::gcd(r,m)==1 && d*std::lcm(w,m)<=hi-lo);
     int k=w/std::gcd(w,m);auto &red=reduced.try_emplace(k,k).first->second;
     Context c(1,w,m,r,k==1?0:inv(m%k,k),1,red);
     int a=m==1?0:r*inv(d%m,m)%m;std::cout<<c.rank(hi/d,a)-c.rank(lo/d,a)<<'\n';
   }return 0;
 }
 for(int i=2;i<=131072;i++){bool keep=true;for(int p:primes){if(p>i/p)break;if(i%p==0){keep=false;break;}}if(keep)primes.push_back(i);}
 for(int w:NW)for(int m:MOD){
   int k=w/std::gcd(w,m);assert(std::gcd(k,m)==1);
   auto &red=reduced.try_emplace(k,k).first->second;int v=k==1?0:inv(m%k,k);
   for(int n:SCALE)for(int r=0;r<m;r++)if(std::gcd(r,m)==1)for(int track:{0,1})solve(n,w,m,r,track,red,v);
 }
}
