#include <cmath>
#include <vector>
#include <gmpxx.h>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <string>
#include <cassert>
using M=mpf_class;using V=std::vector<M>;using A=std::vector<V>;
A zero(int n,int m){return A(n,V(m,0));}
M root(const M&x){M a;mpf_sqrt(a.get_mpf_t(),x.get_mpf_t());return a;}
void madd(M&a,const M&x,const M&y,M &t){mpf_mul(t.get_mpf_t(),x.get_mpf_t(),y.get_mpf_t());mpf_add(a.get_mpf_t(),a.get_mpf_t(),t.get_mpf_t());}
void msub(M&a,const M&x,const M&y,M &t){mpf_mul(t.get_mpf_t(),x.get_mpf_t(),y.get_mpf_t());mpf_sub(a.get_mpf_t(),a.get_mpf_t(),t.get_mpf_t());}
bool chol(A &a){M t;int n=a.size();
 for(int i=0;i<n;i++)for(int j=0;j<=i;j++){for(int k=0;k<j;k++)msub(a[i][j],a[i][k],a[j][k],t);
 if(i==j){if(a[i][j]<=0)return false;mpf_sqrt(a[i][j].get_mpf_t(),a[i][j].get_mpf_t());}
 else a[i][j]/=a[j][j];}
 return true;}
V solve(const A&L,V b){M t;int n=b.size();for(int i=0;i<n;i++){for(int k=0;k<i;k++)msub(b[i],L[i][k],b[k],t);b[i]/=L[i][i];}
 for(int i=n-1;i>=0;i--){for(int j=i+1;j<n;j++)msub(b[i],L[j][i],b[j],t);b[i]/=L[i][i];}return b;}
M dot(const V&a,const V&b){M s=0,t;for(int i=0;i<(int)a.size();i++)madd(s,a[i],b[i],t);return s;}
struct Linear {std::vector<int> idx;V a;};
struct Block {A H;std::vector<int> vars;std::vector<std::vector<int>> ix;};
struct Solver{
 int n,l,p;V cap,c,x;std::vector<Linear> lin;std::vector<Block> blocks;
 V y;std::vector<A> invf;
 Solver(){M den;std::cin>>n>>l>>p>>den;cap.resize(n);c.resize(n);x.resize(n);
 for(M &v:cap)std::cin>>v;for(M &v:c){std::cin>>v;v/=den;}
 for(int i=0;i<n;i++)x[i]=M(1)/(1000*n);
 for(int i=0;i<l;i++){M rhs;int sz;std::cin>>rhs>>sz;Linear t;t.idx.resize(sz);t.a.resize(sz);
 for(int j=0;j<sz;j++){std::cin>>t.idx[j]>>t.a[j];t.a[j]/=rhs;}lin.push_back(t);}
 for(int i=0;i<p;i++){int k,sz;std::cin>>k>>sz;Block t;t.H=zero(k,k);
 for(auto &v:t.H)for(M& a:v)std::cin>>a;
 for(int j=0;j<sz;j++){int v,nn;std::cin>>v>>nn;t.vars.push_back(v);t.ix.emplace_back(nn);for(int &e:t.ix.back())std::cin>>e;}blocks.push_back(t);}
 }
 bool eval(const V&xx,const M&mu,V&g,A* h,bool print=false){
  M t,u,v;g.resize(n);if(h)*h=zero(n,n);
  if(print){invf.clear();y.clear();}
  for(int i=0;i<n;i++){
   if(xx[i]<=0||xx[i]>=cap[i])return false;M lo=1/xx[i],hi=1/(cap[i]-xx[i]);
   g[i]=hi-lo-c[i]/mu;if(h)(*h)[i][i]=lo*lo+hi*hi;
  }
  for(auto &r:lin){M s=1;
   for(int j=0;j<(int)r.idx.size();j++)msub(s,xx[r.idx[j]],r.a[j],t);
   if(s<=0)return false;M w=1/s;if(print)y.push_back(mu*w);
   V b(r.a.size());
   for(int j=0;j<(int)b.size();j++){b[j]=r.a[j]*w;g[r.idx[j]]+=b[j];}
   if(h)for(int j=0;j<(int)b.size();j++)for(int k=0;k<=j;k++)madd((*h)[r.idx[j]][r.idx[k]],b[j],b[k],t);
  }
  for(auto &B:blocks){A L=B.H;int k=L.size(),s=B.vars.size();
    for(int i=0;i<s;i++)for(int j:B.ix[i])for(int h:B.ix[i])L[j][h]-=xx[B.vars[i]];
    if(!chol(L))return false;
    A inv=zero(k,k);for(int j=0;j<k;j++){V t(k,0);t[j]=1;t=solve(L,t);for(int h=0;h<k;h++)inv[j][h]=t[h];}
    if(print){A f=inv;assert(chol(f));A trans=zero(k,k);M sq=root(mu);
      for(int i=0;i<k;i++)for(int j=0;j<=i;j++)trans[j][i]=sq*f[i][j];invf.push_back(trans);}
    A vv=zero(s,k);
    for(int i=0;i<s;i++){for(int e:B.ix[i])for(int j=0;j<k;j++)vv[i][j]+=inv[e][j];
       for(int e:B.ix[i])g[B.vars[i]]+=vv[i][e];}
    if(h)for(int i=0;i<s;i++)for(int j=0;j<=i;j++){
      u=0;for(int e:B.ix[j])u+=vv[i][e];
      madd((*h)[B.vars[i]][B.vars[j]],u,u,t);}
  }
  return true;
 }
 void save(const char*file,int bits){auto integer=[&](M v){mpf_mul_2exp(v.get_mpf_t(),v.get_mpf_t(),bits);return mpz_class(v);};
 FILE*fp=fopen(file,"w");fprintf(fp,"%d %d %d %d\n",bits,n,l,p);
 for(auto v:x)gmp_fprintf(fp,"%Zd ",integer(v).get_mpz_t());fprintf(fp,"\n");
 for(auto v:y)gmp_fprintf(fp,"%Zd ",integer(v).get_mpz_t());fprintf(fp,"\n");
 for(auto &A:invf){fprintf(fp,"%zu ",A.size());for(auto &r:A)for(auto &v:r)gmp_fprintf(fp,"%Zd ",integer(v).get_mpz_t());fprintf(fp,"\n");}fclose(fp);}
 void run(const char* file,int goal){
  V g;A H;M mu=1;int iter=0;
  for(int e=0;e<=goal;e++){
   if(e)mu/=10;
   for(int j=0;j<80;j++){
    if(!eval(x,mu,g,&H)||!chol(H)){std::cerr<<"primal infeasible at "<<e<<" "<<j<<"\n";abort();}
    V delta=solve(H,g);for(auto &v:delta)v=-v;
    M dec=-dot(delta,g);assert(dec>=0);
    if(dec<(e==goal?M("1e-65"):M("1e-8")))break;
    M step=1;V v(n);bool ok=false;
    for(int k=0;k<180;k++){for(int a=0;a<n;a++)v[a]=x[a]+step*delta[a];
       V z;if(eval(v,mu,z,nullptr)&&dot(z,delta)<dec/4){ok=true;break;}step/=2;}
    if(!ok){std::cerr<<"line fail "<<e<<" "<<j<<" "<<dec.get_d()<<"\n";abort();}x.swap(v);iter++;
   }
   if(e%4==0 || e==goal){std::cerr<<"e "<<e<<" iters "<<iter<<" val "<<dot(c,x).get_d()<<"\n";assert(eval(x,mu,g,nullptr,true));save(file,210);}
  }
 }
};
int main(int argc,char**argv){mpf_set_default_prec(384);Solver s;s.run(argv[1],atoi(argv[2]));}
