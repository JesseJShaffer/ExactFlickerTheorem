// Finite prefix moments, rounded toward zero on nonnegative inputs.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using u64=uint64_t;
using u128=__uint128_t;
constexpr unsigned K=15, B=48, J=12;
constexpr u64 Qlog=u64(1)<<B;
constexpr u128 Qmass=u128(1)<<70;
constexpr u64 Elog=64; // proved uniform bound, in logarithm ticks
struct Cell { u64 count=0; std::array<u128,J+1> m{}; };
struct Job {
 int d1,d2;
 std::vector<u64> horizons;
 std::vector<Cell> table;
 std::array<u64,5> high{};
};
std::string decimal(u128 n){
 if(!n)return "0";
 std::string s;
 while(n){s.push_back(char('0'+int(n%10)));n/=10;}
 std::reverse(s.begin(),s.end());return s;
}
int jacobi(u64 n, u64 d){
 int sign=1;
 n%=d;
 while(n){
  while(!(n&1)){n>>=1;if(d%8==3||d%8==5)sign=-sign;}
  if(n%4==3&&d%4==3)sign=-sign;
  std::swap(d,n);n%=d;
 }
 return d==1?sign:0;
}
u64 root(u64 n){u64 a=0,b=1;
 while(b*b<=n)b*=2;
 while(b-a>1){u64 t=(a+b)/2;if(t*t<=n)a=t;else b=t;}
 return a;
}
struct Power {u64 n,p,e;};
int main(){
 int levels,nb;std::cin>>levels>>nb;
 std::vector<u64> powers_log(levels), anchors(1<<K), edges(nb);
 for(auto& x:powers_log) std::cin>>x;
 for(auto& x:anchors) std::cin>>x;
 for(auto& x:edges) std::cin>>x;
 int nj;std::cin>>nj;
 std::vector<Job> jobs;
 std::vector<int> ds;std::vector<u64> cuts;
 for(int j=0;j<nj;j++){
  int d1,d2,k;std::cin>>d1>>d2>>k;
  if(std::find(ds.begin(),ds.end(),d1)==ds.end())ds.push_back(d1);
  if(d2&&std::find(ds.begin(),ds.end(),d2)==ds.end())ds.push_back(d2);
  Job job{d1,d2,{},std::vector<Cell>(nb),{}};
  while(k--){u64 x;std::cin>>x;job.horizons.push_back(x);cuts.push_back(x);}
  jobs.push_back(std::move(job));
 }
 std::sort(cuts.begin(),cuts.end());cuts.erase(std::unique(cuts.begin(),cuts.end()),cuts.end());
 std::vector<std::vector<int>> chars;
 for(int d:ds){
  std::vector<int> c(d);std::string word;
  for(int r=0;r<d;r++){c[r]=jacobi(r,d);word+=char('1'+c[r]);}
  std::cout<<"C "<<d<<" "<<word<<"\n";chars.push_back(std::move(c));
 }
 const u64 xmax=cuts.back(), limit=root(xmax);
 std::vector<char> small(limit+1,1);std::vector<u64> primes;std::vector<Power> higher;
 for(u64 p=2;p<=limit;p++)if(small[p]){
  primes.push_back(p);for(u64 k=p*p;k<=limit;k+=p)small[k]=0;
  for(u64 n=p*p,e=2;n<=xmax;e++){
   higher.push_back({n,p,e});if(n>xmax/p)break;n*=p;
  }
 }
 std::sort(higher.begin(),higher.end(),[](Power a,Power b){return a.n<b.n;});
 u64 first=2, pi=0, hp=0;std::vector<int> weights(jobs.size()), ch(ds.size());
 for(u64 cut:cuts){
  std::vector<int> active, used;
  std::vector<std::array<int,2>> ids(jobs.size());
  for(unsigned j=0;j<jobs.size();j++)if(jobs[j].horizons.back()>=cut){
   active.push_back(j);
   auto id=[&](int d){int i=int(std::find(ds.begin(),ds.end(),d)-ds.begin());if(std::find(used.begin(),used.end(),i)==used.end())used.push_back(i);return i;};
   ids[j]={id(jobs[j].d1),jobs[j].d2?id(jobs[j].d2):-1};
  }
  auto event=[&](u64 n,u64 e){
   for(int i:used)ch[i]=1+chars[i][n%ds[i]];
   bool priced=false;
   for(int j:active){
    int w=ch[ids[j][0]]*(ids[j][1]<0?1:ch[ids[j][1]]);
    weights[j]=w;priced|=(w!=0);if(e>1)jobs[j].high[w]++;
   }
   if(!priced)return;
   unsigned k=63-__builtin_clzll(n);
   // n*2^K = (2^K+j)*2^k + remainder. Compute r in Qlog units.
   u64 scaled=n<<K, index=scaled>>k, rem=scaled-(index<<k);
   u64 denominator=index<<k;
   u64 a=u64((u128(rem)<<B)/denominator);
   u64 q2=u64((u128(a)*a+2*Qlog-1)/(2*Qlog));
   u64 ell=powers_log[k]+anchors[index-(1<<K)]+a-q2;
   int b=int((ell*16)>>B);
   if(n>=edges[b+1])b++;
   assert(edges[b]<=n && n<edges[b+1]);
   u64 bound=(u64(b)+1)*Qlog,raw=16*(ell+Elog);
   u64 disp=bound>raw?bound-raw:0;
   assert(disp<=Qlog);
   std::array<u128,J+1> moments{};
   moments[0]=(u128(ell)<<(70-B))/(n*e);
   for(unsigned i=1;i<=J;i++)moments[i]=(moments[i-1]*disp)>>B;
   for(int j:active)if(weights[j]){
    Cell& c=jobs[j].table[b];int w=weights[j];c.count+=w;
    const int shift=(w==1?0:(w==2?1:2));
    for(unsigned i=0;i<=J;i++)c.m[i]+=moments[i]<<shift;
   }
  };
  while(hp<higher.size()&&higher[hp].n<=cut){event(higher[hp].n,higher[hp].e);hp++;}
  if(first<=2){event(2,1);pi++;}
  u64 a=first|1;
  if(a<3)a=3;
  constexpr unsigned segment=1<<19;
  for(u64 lo=a;lo<=cut;lo+=2*segment){
   u64 hi=std::min(cut,lo+2*segment-2);
   std::vector<char> sieve((hi-lo)/2+1,1);
   for(u64 p:primes){
    if(p==2)continue;if(p*p>hi)break;
    u64 m=std::max(p*p,((lo+p-1)/p)*p);if(!(m&1))m+=p;
    for(u64 i=(m-lo)/2;i<sieve.size();i+=p)sieve[i]=0;
   }
   for(u64 i=0;i<sieve.size();i++)if(sieve[i]){pi++;event(lo+2*i,1);}
  }
  for(auto& job:jobs)if(std::find(job.horizons.begin(),job.horizons.end(),cut)!=job.horizons.end()){
   std::cout<<"P "<<job.d1<<" "<<job.d2<<" "<<cut<<" "<<pi<<" "<<hp;
   for(auto h:job.high)std::cout<<" "<<h;std::cout<<"\n";
   for(unsigned j=0;j<job.table.size();j++){
    auto& c=job.table[j];if(!c.count)continue;
    std::cout<<"B "<<j<<" "<<c.count;
    for(auto m:c.m)std::cout<<" "<<decimal(m);std::cout<<"\n";
   }
  }
  first=cut+1;
 }
}
