// Dixon lifting on one rectangular independent submatrix, all original rows checked.
// All working pivots use the Mersenne prime 2^31-1. Reconstruction has only two
// outcomes: an exact solution of the input, or failure.
#include <gmpxx.h>
#include <cstdint>
#include <iostream>
#include <vector>
#include <map>
#include <set>
#include <queue>
#include <algorithm>
using namespace std;
using U=uint32_t;using Wide=uint64_t;using Z=mpz_class;using Q=mpq_class;
constexpr U P=2147483647u;
U product(U a,U b){Wide w=Wide(a)*b;U s=U((w>>31)+(w&P));return s>=P?s-P:s;}
U sub(U a,U b){return a>=b?a-b:a+(P-b);}
U inv(U a){U b=1;for(U e=P-2;e;e>>=1,a=product(a,a))if(e&1)b=product(b,a);return b;}
U red(const Z&a){return mpz_fdiv_ui(a.get_mpz_t(),P);}
struct Pivot{int i,j;U inv;vector<pair<int,U>> updates,rest;};
Z denominator(const Z&v,const Z&mod){
 Z t0=0,t=1,r0=mod,r=v,bd=mod/2;mpz_sqrt(bd.get_mpz_t(),bd.get_mpz_t());
 while(r>bd){Z q=r0/r;Z r2=r0-q*r;r0=r;r=r2;Z t2=t0-q*t;t0=t;t=t2;}
 if(t<0)t=-t;
 if(t>bd||t==0)return 0;
 return t;
}
int main(){
 int m,n;if(!(cin>>m>>n))return 2;
 vector<map<int,U>> a(m);vector<vector<int>> A(m);vector<vector<int>> cols(n);
 vector<set<int>> inc(n);vector<Q> b(m),x(n);vector<bool>alive(m,true),basis(n,false);
 using Item=pair<int,int>;priority_queue<Item,vector<Item>,greater<Item>>jobs;
 for(int i=0;i<m;i++){int k;string s;cin>>k>>s;b[i]=Q(s);b[i].canonicalize();A[i].reserve(k);
  for(int h=0;h<k;h++){int j;cin>>j;a[i][j]=1;inc[j].insert(i);A[i].push_back(j);cols[j].push_back(i);}
  jobs.emplace(k,i);
 }
 for(int j=0;j<n;j++){string s;cin>>s;x[j]=Q(s);x[j].canonicalize();}
 vector<Pivot> f;vector<int>maprow(m,-1);
 while(!jobs.empty()){
  auto[k,i]=jobs.top();jobs.pop();if(!alive[i]||k!=int(a[i].size()))continue;
  alive[i]=false;if(!k)continue;auto best=a[i].begin();
  for(auto it=a[i].begin();it!=a[i].end();++it)
   if(inc[it->first].size()<inc[best->first].size())best=it;
  int j=best->first;U z=inv(best->second);a[i].erase(best);basis[j]=true;Pivot p{i,j,z,{},{}};
  for(auto[h,v]:a[i])p.rest.emplace_back(h,product(v,z));
  for(int h:inc[j])if(h!=i){
   U v=a[h].at(j);a[h].erase(j);p.updates.emplace_back(h,v);
   for(auto[k,e]:p.rest){
    auto [it,added]=a[h].try_emplace(k,0);it->second=sub(it->second,product(v,e));
    if(it->second==0){a[h].erase(it);inc[k].erase(h);}else if(added)inc[k].insert(h);
   }jobs.emplace(a[h].size(),h);
  }
  for(auto[k,e]:p.rest)inc[k].erase(i);
  inc[j].clear();a[i].clear();maprow[i]=f.size();f.push_back(std::move(p));
 }
 for(int j=0;j<n;j++)if(!basis[j]&&x[j]!=0)for(int i:cols[j])b[i]-=x[j];
 Z scale=1;for(auto&v:b)mpz_lcm(scale.get_mpz_t(),scale.get_mpz_t(),v.get_den_mpz_t());
 vector<Z>B(m),res(m),total(n);for(int i=0;i<m;i++){B[i]=b[i].get_num()*(scale/b[i].get_den());res[i]=B[i];}
 vector<U> r(m),digit(n);Z mod=1;
 for(int round=1;round<=2048;round++){
  for(int i=0;i<m;i++)r[i]=red(res[i]);
  for(auto &p:f){U v=product(r[p.i],p.inv);r[p.i]=v;for(auto[h,z]:p.updates)r[h]=sub(r[h],product(v,z));}
  for(int i=0;i<m;i++)if(maprow[i]<0&&r[i])return 3;
  for(auto it=f.rbegin();it!=f.rend();++it){U v=r[it->i];for(auto[k,e]:it->rest)v=sub(v,product(e,digit[k]));digit[it->j]=v;}
  for(auto&p:f)mpz_addmul_ui(total[p.j].get_mpz_t(),mod.get_mpz_t(),digit[p.j]);
  for(int i=0;i<m;i++){Wide u=0;for(auto j:A[i])u+=digit[j];res[i]-=u;mpz_divexact_ui(res[i].get_mpz_t(),res[i].get_mpz_t(),P);}
  mod*=P;
  if(round>3&&round%6)continue;
  Z d=1;for(int h=0;h<2;h++){
   Z s=0;for(auto&p:f){U w=1+(uint32_t(p.j+3)*uint32_t(h?2654435761u:1597334677u)%65521u);
      mpz_addmul_ui(s.get_mpz_t(),total[p.j].get_mpz_t(),w);}
   s%=mod;Z dd=denominator(s,mod);if(!dd){d=0;break;}mpz_lcm(d.get_mpz_t(),d.get_mpz_t(),dd.get_mpz_t());
  }
  if(!d)continue;
  // A scalar projection can cancel a common denominator factor. Detect that
  // loss per coordinate, augment the candidate denominator, and test all rows.
  Z bd=mod/2;mpz_sqrt(bd.get_mpz_t(),bd.get_mpz_t());
  vector<Z> num(n);bool adjusted=true;
  for(int pass=0;adjusted&&pass<12;pass++){
   adjusted=false;
   for(auto&p:f){num[p.j]=(total[p.j]*d)%mod;if(2*num[p.j]>mod)num[p.j]-=mod;
    if(abs(num[p.j])>bd){Z own=denominator(total[p.j],mod),next;
     if(!own){d=0;break;}mpz_lcm(next.get_mpz_t(),d.get_mpz_t(),own.get_mpz_t());
     if(next==d||next>bd){d=0;break;}d=next;adjusted=true;break;}
   }
   if(!d)break;
  }
  if(!d||adjusted)continue;
  bool ok=true;for(int i=0;i<m&&ok;i++){Z t=0;for(auto j:A[i])t+=num[j];ok=t==d*B[i];}
  if(!ok)continue;
  d*=scale;for(auto&p:f){x[p.j]=Q(num[p.j],d);x[p.j].canonicalize();}
  for(auto&z:x)cout<<z.get_str()<<'\n';return 0;
 }
 return 5;
}
