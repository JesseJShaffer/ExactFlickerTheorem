// Independent direct L(s) range by integer square-root of n and repeated dyadic square-root, then reciprocal.
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <vector>
using u=uint64_t;using w=__uint128_t;using sw=__int128_t;
constexpr u Q=u(1)<<46;
constexpr int d=100003,X=4*d,h=20,K=128;
u ce(w x,u y){return u(x/y+bool(x%y));}
u sr(w x){
 u y=u(sqrtl(static_cast<long double>(x)));
 while(w(y)*y>x)--y;while(w(y+1)*(y+1)<=x)++y;
 assert(w(y)*y<=x && w(y+1)*(y+1)>x);
 return y;
}
int jacobi(u n,u m){
 int s=1;n%=m;
 while(n){while(n%2==0){n/=2;if(m%8==3||m%8==5)s=-s;}if(n%4==3&&m%4==3)s=-s;std::swap(n,m);n%=m;}
 return m==1?s:0;
}
struct I{u l,z;};
I mul(I a,I b){return {u(w(a.l)*b.l/Q),ce(w(a.z)*b.z,Q)};}
std::vector<I> powers(u n){
 // First root applies to an integer times Q^2, which can exceed 64 bits.
 w low=w(n)*Q,high=low;
 for(int j=0;j<7;j++){
   u l=sr(low*Q),r=sr(high*Q);if(w(r)*r<high*Q)r++;
   low=l;high=r;
 }
 I root{u(w(Q)*Q/high),ce(w(Q)*Q,u(low))},v{Q,Q};std::vector<I> values;
 for(int k=0;k<=K;k++){values.push_back(v);v=mul(v,root);}
 return values;
}
struct B{int i,j,plus,minus;std::vector<I> v,t;};
struct Range{sw l=0,h=0;
 void add(int c,I a){l+=sw(c)*(c<0?a.z:a.l);h+=sw(c)*(c<0?a.l:a.z);}
};
I edge(const I& v,int num,int addr){
 u den=u(K)*addr;
 return {u(w(v.l)*num/den),ce(w(v.z)*num,den)};
}
int main(){
 std::vector<int>A(d);int running=0,bot=0,top=0;
 for(int i=1;i<=d;i++){running+=jacobi(i,d);A[i%d]=running;bot=std::min(bot,running);top=std::max(top,running);}
 assert(running==0);
 std::vector<B> cells;
 for(int i=h;i<X;){
  int j=std::min(X,std::max(i+1,51*i/50));
  int plus=0,minus=0;for(int t=i;t<j;t++){int k=A[t%d];if(k>0)plus+=k;else minus+=k;}
  cells.push_back({i,j,plus,minus,powers(i),powers(j)});i=j;
 }
 std::vector<std::vector<I>> head(h+1);for(int i=1;i<=h;i++)head[i]=powers(i);auto tail=powers(X);
 for(int k=64;k<128;k++){
  Range a,b;
  for(int i=1;i<=h;i++){
   int c=i==h?-A[h-1]:jacobi(i,d);a.add(c,head[i][k+(c>0)]);b.add(c,head[i][k+(c<0)]);
  }
  for(const auto& p:cells){
   I low=edge(p.t[k+1],k,p.j),high=edge(p.v[k],k+1,p.i);
   a.add(p.plus,low);a.add(p.minus,high);b.add(p.plus,high);b.add(p.minus,low);
  }
  a.add(bot,tail[k]);b.add(top,tail[k]);
  for(sw value:{a.l,a.h,b.l,b.h}){assert(value>=INT64_MIN && value<=INT64_MAX);std::cout<<int64_t(value)<<' ';}
  std::cout<<'\n';
 }
}
