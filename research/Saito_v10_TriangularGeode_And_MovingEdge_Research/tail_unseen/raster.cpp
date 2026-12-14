// Physical tail-only two-coordinate transport, quotient-phase assignment, and proper-owner census.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <limits>
#include <vector>
using U=std::uint64_t; using I=std::int64_t; using Wide=__uint128_t;
constexpr U A=6, bins=65536, scale=1048576;
constexpr I native[6]={-2,-1,1,2,1,-1};
U isqrt(U n){U lo=0,hi=1;while(hi<=n/hi)hi*=2;while(hi-lo>1){U m=(hi+lo)/2;if(m<=n/m)lo=m;else hi=m;}return lo;}
void check_address(U x,U anchor,U p){
 const U t=x/anchor,r=x%anchor,T=t/p,s=t%p,cof=x/p,rem=x%p;
 assert(Wide(p)*cof+rem==x && Wide(t)*anchor+r==x && Wide(T)*(anchor*p)+s*anchor+r==x);
 assert(Wide(T)*anchor+(s*anchor+r)/p==cof && rem==(s*anchor+r)%p);
}
std::vector<U> prices;
std::pair<I,I> price(U v){U e=63-__builtin_clzll(v),i=(Wide(v)*bins/(U(1)<<e))-bins;
 return {I(e*scale+prices[i]),I(prices[i+1]+1-prices[i])};}
std::vector<U> prime_sources(U top){
 std::vector<bool> mark(top+1);std::vector<U> out;
 for(U p=2;p<=top;++p)if(!mark[p]){out.push_back(p);for(U x=p*p;x<=top;x+=p)mark[x]=true;}
 return out;
}
struct Cof{I x=0,xp=0,par=0,parp=0;int tag=6;};
using Signed=std::array<I,5>;
using Splits=std::array<std::array<std::array<Signed,3>,3>,5>;
void split_add(Splits& cells,int kind,U x,U seam,U j,U v){
 auto [p,e]=price(v);auto& b=cells[kind][x<seam?0:x==seam?1:2][v%2==0?0:v%4==1?1:2];
 check_address(x,A,v);
 I sign=j%2==0?1:-1;
 b[0]++; b[1]+=native[j%6]; b[2]+=native[j%6]*p; b[3]+=sign; b[4]+=sign*p;
}
using Series=std::array<std::array<U,3>,6>;
void add(Series& v,U j,U p){auto [w,e]=price(p);auto& s=v[j%6];++s[0];s[1]+=w;s[2]+=e;}
void scan(U n,U z,U W){
 assert(n>=100 && Wide(n+1)*(n+1)<std::numeric_limits<U>::max()/2);
 U L=n*n,Uhi=L+2*n,seam=L+n, max_target=Uhi/(W+1),bmax=max_target/(W+1);
 U prime_bank_max=isqrt(Uhi), stop=isqrt(max_target);auto ps=prime_sources(prime_bank_max);
 assert(isqrt(max_target)<=prime_bank_max && isqrt(Uhi)<=prime_bank_max);
 assert(Wide(n)*n>Wide(W)*W*W && bmax<(W+1)*(W+1));
 std::vector<U> factor(bmax+1);for(U p:ps){if(p*p>bmax)break;for(U x=p*p;x<=bmax;x+=p)if(!factor[x])factor[x]=p;}
 Splits geometry{};std::vector<Cof> bank(bmax+1);std::array<U,3> owner{};U carrier_count=0;
 std::array<std::array<std::array<U,3>,3>,3> composition{}; // half, cofactor mod-four lane, species
 for(U q:ps){if(q<=W)continue;if(q>stop)break;
   for(U b=q;b<=max_target/q;++b){U v=q*b;if(v<=z)continue;
     U head=L/v, first=std::max(W+1,head+1),last=Uhi/v;
     if(first>last)continue;
     assert(first==last && first==head+1);
     U j=first,x=j*v;check_address(x,A,q);check_address(x,30,q);check_address(v,A,q);
     assert(x/q==j*b && x/v==j);++carrier_count;
     int species=factor[b]==0?2:(factor[b]<q?0:1);
     split_add(geometry,species,x,seam,j,v);++owner[species];++composition[x<seam?0:x==seam?1:2][v%2==0?0:v%4==1?1:2][species];
     auto [p,e]=price(v);auto& c=bank[b];I sign=j%2==0?1:-1;
     c.x+=native[j%6];c.xp+=native[j%6]*p;c.par+=sign;c.parp+=sign*p;
     if(c.tag==6)c.tag=int(head%6);
   }
 }
 assert(carrier_count>0 && owner[0]+owner[1]+owner[2]==carrier_count && owner[1]==0);
 assert(Wide(carrier_count)*2*64*scale<std::numeric_limits<I>::max());
 Series pre{},truth{};
 // Compute the proper head directly on each reciprocal interval. No truth labels enter it.
 for(U j=W+1;j<=Uhi/(z+1);++j){
   U lo=std::max(z,L/j)+1, hi=Uhi/j;if(lo>hi)continue;
   std::vector<bool> hit(hi-lo+1);
   for(U p:ps){if(p>W||p*p>hi)break;
     U first=(lo/p+(lo%p!=0))*p;
     if(first<=hi){check_address(first,A,p);for(U v=first;v<=hi;v+=p)hit[v-lo]=true;}
   }
   for(U v=lo;v<=hi;++v)if(!hit[v-lo]){add(pre,j,v);split_add(geometry,3,j*v,seam,j,v);}
 }
 // Direct complete physical evaluation is a separate audit.
 std::vector<U> rem(2*n);for(U i=0;i<2*n;++i)rem[i]=L+i+1;
 for(U p:ps)for(U x=(L/p+1)*p;x<=Uhi;x+=p){U& v=rem[x-L-1];while(v%p==0)v/=p;}
 for(U i=0;i<2*n;++i)if(rem[i]>z){U x=L+i+1,j=x/rem[i];if(j>W){check_address(x,A,rem[i]);add(truth,j,rem[i]);split_add(geometry,4,x,seam,j,rem[i]);}}
 std::cout<<"S "<<n<<" "<<bmax<<" "<<carrier_count<<" "<<owner[0]<<" "<<owner[1]<<" "<<owner[2]<<" "<<max_target<<" "<<prime_bank_max<<"\n";
 for(int h=0;h<3;h++)for(int ch=0;ch<3;ch++){std::cout<<"H "<<h<<" "<<ch;for(auto v:composition[h][ch])std::cout<<" "<<v;std::cout<<"\n";}
 for(int h=0;h<3;h++)for(int ch=0;ch<3;ch++)for(int k=0;k<5;k++){
   std::cout<<"Y "<<h<<" "<<ch<<" "<<k;
   for(int v=0;v<5;v++){assert(geometry[3][h][ch][v]-geometry[2][h][ch][v]==geometry[4][h][ch][v]);
      std::cout<<" "<<geometry[k][h][ch][v];}std::cout<<"\n";
 }
 for(U period:{W,2*W}){
   U a=((L+1+period-1)/period)*period, end=((Uhi+1)/period)*period;
   U tiles=end>=a?(end-a)/period:0;
   assert(period==W || period==2*W);
   U phi=0;for(U m=0;m<W;++m){bool unit=true;for(U p:ps){if(p>19)break;if(W%p==0 && m%p==0){unit=false;break;}}phi+=unit;}
   U interior_units=0;if(tiles){for(U m=a;m<a+period;++m){bool unit=true;for(U p:ps){if(p>19)break;if(W%p==0 && m%p==0){unit=false;break;}}interior_units+=unit;}interior_units*=tiles;}
   assert(interior_units==tiles*(period/W)*phi);
   std::cout<<"T "<<period<<" "<<a<<" "<<end<<" "<<tiles<<" "<<(tiles? a-L-1:2*n)<<" "<<(tiles? Uhi+1-end:0)<<" "<<phi<<" "<<interior_units<<"\n";
 }
 for(int r=0;r<6;++r){std::cout<<"R "<<r;for(auto a:pre[r])std::cout<<" "<<a;for(auto a:truth[r])std::cout<<" "<<a;std::cout<<"\n";}
 for(U b=0;b<=bmax;++b){auto c=bank[b];if(c.tag<6)std::cout<<"V "<<b<<" "<<c.x<<" "<<c.xp<<" "<<c.par<<" "<<c.parp<<" "<<c.tag<<"\n";}
}
int main(){prices.resize(bins+1);for(auto& p:prices)std::cin>>p;U n,z,w;while(std::cin>>n>>z>>w)scan(n,z,w);}
