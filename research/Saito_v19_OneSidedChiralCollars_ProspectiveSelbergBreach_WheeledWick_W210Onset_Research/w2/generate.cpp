// Enumerate from head primes. The generator never scans or factors a shell address.
// Binary records: donor, number of divisors, sorted at decoding time, all divisors <= Q.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <utility>
#include <vector>
using u32=uint32_t;
using u64=uint64_t;
struct Generator {
 int n,w,q,omega_min;
 u64 lo,hi;
 std::vector<int> head,b;
 std::vector<std::pair<int,int>> wheel;
 std::vector<std::vector<int>> implies;
 std::vector<int> ds{1};
 std::vector<std::pair<int,int>> factors;
 std::vector<u32> rec;
 Generator(int N,int W,u64 lower,u64 upper,int omega): n(N),w(W),q(2*N),omega_min(omega),lo(lower),hi(upper) {
  int t=w; wheel={{1,1}};
  for(int p=2;p<=t;p++) if(t%p==0){
   while(t%p==0)t/=p;
   int m=wheel.size();
   for(int i=0;i<m;i++)wheel.emplace_back(wheel[i].first*p,-wheel[i].second);
  }
  std::vector<bool> composite(q+1); b.assign(q+1,0); implies.resize(q+1);
  for(int p=2;p<=q;p++)if(!composite[p]){
   if(p<=n && w%p) head.push_back(p);
   for(int j=p+p;j<=q;j+=p)composite[j]=true;
  }
  u64 L=u64(n)*n,U=L+2*n;
  std::vector<int> suffix(w+1);
  for(int r=1;r<=w;r++)suffix[r]=suffix[r-1]+(std::gcd(r,w)==1);
  auto rail=[&](u64 x){return (x/w)*suffix[w]+suffix[x%w];};
  for(int d=1;d<=q;d++) if(std::gcd(d,w)==1 && !(d>n&&!composite[d]))
     b[d]=int(rail(U/d)-rail(L/d));
  for(int d=2;d<=q;d++) if(b[d]) for(int v=2*d;v<=q;v+=d)
    if(b[v]==b[d]) implies[d].push_back(v);
 }
 void emit(u64 s,int omega){
  if(omega<omega_min || s<=lo)return;
  ds.resize(1);
  for(auto [p,e]:factors){
   int k=ds.size();u64 pk=p;
   for(int j=1;j<=e && pk<=u64(q);j++,pk*=p) for(int i=0;i<k;i++) {
    u64 d=pk*ds[i];if(d>u64(q)) continue;
    if(!b[d])return;
    for(int z:implies[d])if(s%z)return;
    ds.push_back(int(d));
   }
  }
  rec.clear(); rec.push_back(static_cast<u32>(s));rec.push_back(ds.size());
  rec.insert(rec.end(),ds.begin(),ds.end());std::fwrite(rec.data(),sizeof(u32),rec.size(),stdout);
 }
 void visit(u64 x,int start,int omega){
  if(x>1)emit(x,omega);
  for(int i=start;i<int(head.size());i++){
   int p=head[i];if(u64(p)>hi/x)break;
   // Once two more factors exceed the upper endpoint, binary-search the
   // first admissible single final factor. This avoids walking the interior.
   if(u64(p)*p>hi/x && u64(p)<=lo/x) {
    i=std::lower_bound(head.begin()+i,head.end(),lo/x+1)-head.begin();
    if(i==int(head.size()) || u64(head[i])>hi/x)break;
    p=head[i];
   }
   u64 y=x;factors.push_back({p,0});
   while(y<=hi/p){
    y*=p;factors.back().second++;
    visit(y,i+1,omega+factors.back().second);
   }
   factors.pop_back();
  }
 }
};
int main(int argc,char**argv){
 if(argc!=6)return 2;
 Generator g(std::atoi(argv[1]),std::atoi(argv[2]),std::strtoull(argv[3],nullptr,10),std::strtoull(argv[4],nullptr,10),std::atoi(argv[5]));
 g.visit(1,0,0);
}
