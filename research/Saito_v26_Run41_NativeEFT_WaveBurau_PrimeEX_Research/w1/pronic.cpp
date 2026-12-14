// Closed physical pronic section and exact cofactor least-prime filter.
// Machine high multiplication gives floor(x/q) here: x*q < 2^64 on the stated range.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using U=uint64_t; using I=uint32_t; using Wide=unsigned __int128;
struct Prime {U inverse;I q;};
struct Row {I medium,three_eighths,fourth,fixed,unique_sites,extra_primes,tight_head,governor12,independent_lift_checks,union_extra,union_tight_head,union_plus2,union_plus4;};
I root(I n){I a=0,b=n+1;while(b-a>1){I m=(a+b)/2;if(U(m)*m<=n)a=m;else b=m;}return a;}
I pow38(I n){I a=0,b=200;Wide cube=Wide(n)*n*n;while(b-a>1){I m=(a+b)/2;Wide v=Wide(m)*m;v*=v;v*=v;if(v<=cube)a=m;else b=m;}return a;}
int main(int argc,char**argv){
 if(argc!=3)return 2;
 I lim=std::strtoul(argv[1],nullptr,10);assert(2<=lim&&lim<=1000000);
 std::vector<bool> composite(std::max(1000u,lim)+1);
 std::vector<Prime> primes;
 for(I i=2;i<composite.size();++i)if(!composite[i]){primes.push_back({UINT64_MAX/i+1,i});if(U(i)*i<composite.size())for(I j=i*i;j<composite.size();j+=i)composite[j]=true;}
 U upper=20;
 for(I n=2;n<=lim;++n){I w=std::min(2*n,4*root(n)+1);upper=std::max(upper,U(n+1)*(n+1)/(w+1)+2);}
 // Ordered prime rank for actual cofactor (even, 3, or 5 handled up front).
 unsigned idx[30]={};I ri=0;for(I i=1;i<30;++i)if(i%2&&i%3&&i%5)idx[i]=ri++;
 std::vector<unsigned char> lpf((upper/30+1)*8,255);
 for(I i=3;i<primes.size()&&primes[i].q<=997;++i){
  I p=primes[i].q;
  for(I r=1;r<30;++r)if(r%2&&r%3&&r%5)
   for(U j=U(p*r/30)*8+idx[p*r%30];j<lpf.size();j+=8*p)if(lpf[j]==255)lpf[j]=i+1;
 }
 auto rank=[&](U u)->I{if(!(u%2))return 1;if(!(u%3))return 2;if(!(u%5))return 3;return lpf[(u/30)*8+idx[u%30]];};
 std::vector<I> pi(composite.size());for(I i=2;i<composite.size();++i)pi[i]=pi[i-1]+!composite[i];
 std::vector<Row> rows(lim-1);
 #pragma omp parallel for num_threads(2) schedule(dynamic,64)
 for(I n=2;n<=lim;++n){
  I half=2*root(n),w=std::min(2*n,2*half+1);U center=U(n)*(n+1);
  U a=std::max(U(n)*n+1,center-half);assert(a+w<=U(n+1)*(n+1));
  Row row{};std::vector<unsigned char> clear(w,1);
  for(I i=0;i<pi[std::min(n,w)];++i){I p=primes[i].q;for(I j=(p-a%p)%p;j<w;j+=p)clear[j]=0;}
  for(auto k:clear)row.medium+=k;
  I t38=pi[std::min(w,pow38(n))],t4=pi[std::min(w,root(root(n)))],t997=pi[std::min(w,997u)];
  std::vector<unsigned char> charged(w,0);
  unsigned freq[256]={};
  for(I i=pi[std::min(w,n)];i<pi[n];++i){
   auto s=primes[i];U u=(Wide(a-1)*s.inverse>>64)+1;U m=u*s.q;
   if(m>=a+w)continue;
   I lp=rank(u);
   if(lp>t38){charged[m-a]=std::max<unsigned>(charged[m-a],lp);freq[lp]++;}
   if(lp>std::min(t38+12,pi[std::min(997u,w)]))row.governor12++;
   row.three_eighths+=lp>t38;row.fourth+=lp>t4;row.fixed+=lp>t997;
  }
  unsigned sitehist[256]={};
  for(auto b:charged)if(b){
   ++row.unique_sites;++sitehist[b];
   row.union_plus2+=b>std::min(t38+2,t997);row.union_plus4+=b>std::min(t38+4,t997);
  }
  I site_order=t38,site_surplus=row.unique_sites;
  while(site_surplus>=row.medium && site_order<t997)site_surplus-=sitehist[++site_order];
  assert(site_surplus<row.medium);row.union_extra=site_order-t38;
  row.union_tight_head=site_order?primes[site_order-1].q:0;
  I ordered=t38,surplus=row.three_eighths;
  while(surplus>=row.medium && ordered<t997)surplus-=freq[++ordered];
  assert(surplus<row.medium);
  row.extra_primes=ordered-t38;row.tight_head=ordered?primes[ordered-1].q:0;
  // Non-optimized Euclidean validation on the low and high source of every nonempty physical bank.
  I first=pi[std::min(w,n)],last=pi[n];
  if(first<last)for(I i:{first,last-1})for(I d:{1u,2u,3u,5u,7u,11u}){
    I q=primes[i].q;U u=(a+q-1)/q,W=12;
    assert((u%d==0 && q*u<a+w)==(U(d)*q-w<=(a-1)%(U(d)*q)));
    assert((a+q*W-1)/q-u+1==W);
    ++row.independent_lift_checks;
  }
  rows[n-2]=row;
 }
 FILE*f=std::fopen(argv[2],"wb");assert(f);assert(std::fwrite(rows.data(),sizeof(Row),rows.size(),f)==rows.size());return std::fclose(f);
}
