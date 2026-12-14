#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <functional>
#include <limits>
#include <string>
#include <vector>
using I=long long;using X=__int128_t;using V=std::array<X,3>;
std::string number(X v){if(v<0)return "-"+number(-v);if(v<10)return std::string(1,'0'+v);return number(v/10)+char('0'+v%10);}
// Check one affine progression with moments about its first physical point.
// A(t), B(t) are sums of powers of offsets 0..t-1.
X A(X t){return t*(t-1)/2;}
X B(X t){return t*(t-1)*(2*t-1)/6;}
int main(int argc,char**argv){
 if(argc!=3)return 2;
 I n=std::stoll(argv[1]),m=std::stoll(argv[2]),end=n+m,lo=n*n,H=end*end-1-lo,Q=H+1;
 auto weights=[&](int d){
   I a=d-lo%d, cnt=(H-a)/d+1, left=H/2<a?0:(H/2-a)/d+1;
   X right=cnt-left,f=a+left*d;
   X sum=X(cnt)*a+A(cnt)*d,sum2=X(cnt)*a*a+2*X(a)*d*A(cnt)+X(d)*d*B(cnt);
   V v={cnt,n*(X(left)*a+A(left)*d+right*(H-f)-A(right)*d),H*sum-sum2};
   // Independent finite subtraction, directly visit internal k divisible by d.
   for(I k=(n/d+1)*d;k<end;k+=d){I u=k*k-lo;
     --v[0];v[1]-=X(n)*std::min(u,H-u);v[2]-=X(u)*(H-u);
   }
   return v;
 };
 if(Q>3500000){
   // For long sequence chains avoid an O(Q) address array. Reverse prime
   // insertion order and explicitly sum each of the three polynomial moments.
   std::vector<int> primes;
   for(int p=2;p<=end;p++){
     bool ok=true;for(int f:primes){if(f>p/f)break;if(p%f==0){ok=false;break;}}
     if(ok)primes.push_back(p);
   }
   std::function<V(int,int,bool)> recur=[&](int d,int j,bool minus){
     V s=weights(d);
     if(minus)for(auto&x:s)x=-x;
     int lim=std::upper_bound(primes.begin(),primes.begin()+j,Q/d)-primes.begin();
     for(int t=lim-1;t>=0;t--){
       I v=I(d)*primes[t];
       if(minus&&t&&v*primes[t-1]>Q)continue;
       V child=recur(v,t,!minus);
       for(int k=0;k<3;k++)if(!minus||child[k]>0)s[k]+=child[k];
     }
     return s;
   };
   V out=recur(1,primes.size(),false);
   std::cout<<n<<" "<<m;for(auto x:out)std::cout<<" "<<number(x);std::cout<<"\n";
   return 0;
 }
 std::vector<int> smallest(Q+1);
 for(int p=2;p<=Q;p++)if(!smallest[p]){
   smallest[p]=p;
   if(p<=Q/p)for(I a=I(p)*p;a<=Q;a+=p)if(!smallest[a])smallest[a]=p;
 }
 std::vector<int> prior(end+1),parent(Q+1,-1);int before=1;parent[1]=0;
 for(int i=2;i<=end;i++)if(smallest[i]==i){prior[i]=before;before=i;}
 std::vector<unsigned char> mup(Q+1);
 std::vector<int> keys;std::vector<V> val;
 for(int d=1;d<=Q;d++){
   if(d>1){int p=smallest[d],v=d/p;
     if(p>end||v%p==0||parent[v]<0)continue;
     if(v>1&&smallest[v]>end)continue;
     mup[d]=!mup[v];
     if(!mup[d]&&I(d)*prior[p]>Q)continue;
     parent[d]=v;
   }
   V v=weights(d);
   if(mup[d])for(auto&s:v)s=-s;
   keys.push_back(d);val.push_back(v);
 }
 // Reuse smallest as the compact index of every installed squarefree node.
 for(int i=0;i<int(keys.size());i++)smallest[keys[i]]=i;
 for(int i=int(keys.size())-1;i>0;i--){
   int d=keys[i],j=smallest[parent[d]];
   for(int k=0;k<3;k++)if(mup[d]||val[i][k]>0)val[j][k]+=val[i][k];
 }
 std::cout<<n<<" "<<m;
 for(auto s:val[0])std::cout<<" "<<number(s);
 std::cout<<"\n";
}
