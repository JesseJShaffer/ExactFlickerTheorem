// Exact fraction-free pivots, symmetric-order intervals and rational inverses.
#include <gmpxx.h>
#include <cassert>
#include <vector>
#include <array>
#include <iostream>
#include <utility>
#include <algorithm>
using Z=mpz_class;
using Mat=std::vector<std::vector<Z>>;
using Interval=std::pair<Z,Z>;
using Lag=std::vector<Interval>;
const Z scale=Z(1)<<96;
Z down(const Z& n,const Z& d) {Z r;mpz_fdiv_q(r.get_mpz_t(),n.get_mpz_t(),d.get_mpz_t());return r;}
Z up(const Z& n,const Z& d) {return -down(-n,d);}
Z exact(const Z& n,const Z& d) {
 Z w;mpz_divexact(w.get_mpz_t(),n.get_mpz_t(),d.get_mpz_t());return w;
}
Interval plus(Interval a,Interval b){return {a.first+b.first,a.second+b.second};}
Interval mul(const Interval& a,int w){
 return w<0?Interval(w*a.second,w*a.first):Interval(w*a.first,w*a.second);
}
Lag combination(const Lag& d,const Lag& r,int k,int sign) {
 Lag v;
 for(unsigned j=0;j<d.size();j++)v.push_back(plus(mul(d[j],k),mul(r[j],4096*sign)));
 return v;
}
std::pair<Mat,Mat> sandwich(const Lag& t,int parity){
 int m=(t.size()-1)/2,b=int(parity<0),n=m+1-b;
 Mat low(n,std::vector<Z>(n)),high=low;
 for(int i=b;i<=m;i++){
   Z err=0;
   for(int j=b;j<=m;j++){
     Interval x;
     if(i==0&&j==0)x=t[0];
     else if(i*j==0)x=mul(t[i+j],2);
     else x=mul(plus(t[std::abs(i-j)],mul(t[i+j],parity)),2);
     Z mid=down(x.first+x.second,2);
     err+=std::max(Z(mid-x.first),Z(x.second-mid));
     low[i-b][j-b]=high[i-b][j-b]=mid;
   }
   low[i-b][i-b]-=err;high[i-b][i-b]+=err;
 }
 return {low,high};
}
bool pd(Mat a){
 Z old=1;int n=a.size();
 for(int k=0;k<n;k++){
   Z v=a[k][k];if(v<=0)return false;
   for(int i=k+1;i<n;i++)
     for(int j=i;j<n;j++)a[i][j]=exact(v*a[i][j]-a[k][i]*a[k][j],old);
   old=v;
 }
 return true;
}
int definite(const Lag& a,int parity) {
 auto [l,h]=sandwich(a,parity);
 if(pd(l))return 1;
 if(!pd(h))return -1;
 return 0;
}
std::pair<Mat,Z> inverse(const Mat& a){
 int n=a.size(); Mat v(n,std::vector<Z>(2*n));
 for(int i=0;i<n;i++){std::copy(a[i].begin(),a[i].end(),v[i].begin());v[i][i+n]=1;}
 Z old=1;
 for(int k=0;k<n;k++){
   Z pivot=v[k][k];assert(pivot>0);
   for(int i=0;i<n;i++)if(i!=k){
     for(int j=0;j<2*n;j++)if(j!=k)v[i][j]=exact(pivot*v[i][j]-v[i][k]*v[k][j],old);
     v[i][k]=0;
   }
   old=pivot;
 }
 Mat adj(n,std::vector<Z>(n));
 for(int i=0;i<n;i++)std::copy(v[i].begin()+n,v[i].end(),adj[i].begin());
 // Independent exact inverse multiplication check.
 for(int i=0;i<n;i++)for(int j=0;j<n;j++){
   Z s=0;for(int k=0;k<n;k++)s+=a[i][k]*adj[k][j];assert(s==(i==j?old:0));
 }
 return {adj,old};
}
int main(){
 int M,D;
 while(std::cin>>M>>D){assert(M>0&&M%2==1);
  Lag d(M),r(M);
  for(int k=0;k<M;k++)std::cin>>d[k].first>>d[k].second>>r[k].first>>r[k].second;
  std::cout<<M<<" "<<D;
  for(int parity:{1,-1}){
   assert(definite(d,parity)==1);
   auto fits=[&](int k){
      for(int sign:{1,-1}){
        int q=definite(combination(d,r,k,sign),parity);assert(q!=0);if(q<0)return false;
      }
      return true;
   };
   int a=0,b=4096;
   while(!fits(b)){assert(b<(1<<27));b*=2;}
   while(b-a>1){int c=(a+b)/2;if(fits(c))b=c;else a=c;}
   std::cout<<" "<<a<<" "<<b;
  }
  Lag w;
  for(int k=0;k<M;k++)w.push_back(plus(d[k],r[k]));
  assert(definite(w,1)==1&&definite(w,-1)==1);
  auto [lo,hi]=sandwich(w,1);
  auto [a,den]=inverse(hi);auto [b,den2]=inverse(lo);
  // True inverse in Loewner order between the two honest exact inverses.
  int n=a.size();Z unit=scale*scale, denom=den*den2;
  std::vector<Z> diag(n);
  for(int i=0;i<n;i++){diag[i]=b[i][i]*den-a[i][i]*den2;assert(diag[i]>=0);}
  for(int i=0;i<n;i++)for(int j=i;j<n;j++){
    Z base=2*a[i][j]*den2,eps=diag[i]+diag[j];
    std::cout<<" "<<down((base-eps)*unit,2*denom)<<" "<<up((base+eps)*unit,2*denom);
  }
  std::cout<<"\n";
 }
}
