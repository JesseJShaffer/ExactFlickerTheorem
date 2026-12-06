// Discrete proper owner/cofactor bank and independent raw-feature Gram.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <limits>
#include <vector>
using U=uint64_t;
using I=int64_t;
using Wide=__uint128_t;
constexpr U F=15, bins=65536, scale=1048576;
constexpr int w[6]={-2,-1,1,2,1,-1};
constexpr U cuts[5]={2310,4620,9240,18480,36960};
U isqrt(U n){U lo=0,hi=1;while(hi<=n/hi)hi*=2;while(hi-lo>1){U m=(hi+lo)/2;if(m<=n/m)lo=m;else hi=m;}return lo;}
U ceilq(U x,U d){return x/d+(x%d!=0);}
U checked(Wide x){assert(x<=std::numeric_limits<U>::max());return U(x);}
std::vector<U> powers;
std::pair<U,U> price(U v){U e=63-__builtin_clzll(v),one=U(1)<<e;
 U i=checked(Wide(v)*bins/one)-bins;
 return {e*scale+powers[i],powers[i+1]+1-powers[i]};}
std::vector<unsigned> primebank(U n){
 std::vector<bool> struck(n+1);std::vector<unsigned> ps;
 for(U p=2;p<=n;++p)if(!struck[p]){
  ps.push_back(unsigned(p));for(U j=p*p;j<=n;j+=p)struck[j]=1;
 }return ps;
}
struct Addr {U T,s,r,u,rem;};
Addr address(U x,U A,U q){U t=x/A,r=x%A,T=t/q,s=t%q,v=s*A+r;
 U u=T*A+v/q,rem=v%q;
 assert(Wide(T)*A*q+s*A+r==x && Wide(u)*q+rem==x);
 return {T,s,r,u,rem};}
bool full(U physical, U lo,U hi,U A,U q){
 auto z=address(physical,A,q);
 assert(z.rem==0);
 U period=A*q,base=z.T*period;
 return base>lo && base+period-1<=hi;
}
// Signed price is the exact lower-tick surrogate; error stores price enclosure width.
struct S {I count=0,x=0,y=0,px=0,py=0,err=0;
 void append(U j,U v){auto [p,e]=price(v);int r=j%6;
  ++count;x+=w[r];y+=w[(r+1)%6];px+=I(p)*w[r];py+=I(p)*w[(r+1)%6];err+=e;
 }
 void print() const{std::cout<<' '<<count<<' '<<x<<' '<<y<<' '<<px<<' '<<py<<' '<<err;}
};
struct Stats {std::array<S,2> by6{},by30{};}; // boundary or complete physical tile
struct Wave {std::array<Stats,2> src{};}; // raw or minus discard
using PhaseMass=std::array<std::array<std::array<U,3>,6>,4>;
using Report=std::array<std::array<std::array<Wave,3>,3>,4>;
int which(U q){int i=0;while(i<3&&cuts[i+1]<q)++i;return i;}
void peel(U n,U z,U limit,std::vector<unsigned> const &ps){U L=n*n,Uhi=L+2*n,H=L+n,W=2310;
 U bmax=Uhi/((W+1)*(W+1)),small=isqrt(bmax);
 std::vector<unsigned char> mask(bmax+1,0),old(bmax+1,0);U nold=0,nnew=0;
 for(U p:ps){if(p>small)break;++nnew;if(p<433)++nold;
  for(U j=p*p;j<=bmax;j+=p){mask[j]=1;if(p<433)old[j]=1;}
 }
 Report result{};PhaseMass bands{};std::vector<S> cof(bmax+1);std::vector<std::array<I,2>> parity(bmax+1);U miss=0;
 std::cout<<"HEAD "<<n<<" "<<bmax<<" "<<small<<" "<<nold<<" "<<nnew<<" "<<limit<<"\n";
 for(U q:ps){if(q<=W)continue;if(q>limit)break;
   int band=which(q);std::array<S,2> own{};std::array<Stats,2> owndetail{};U first6=ceilq(L+1,6*q),last6=(Uhi+1)/(6*q);
   U first30=ceilq(L+1,30*q),last30=(Uhi+1)/(30*q);
   U vmax=Uhi/(W+1),end=vmax/q;
   for(U b=q;b<=end;++b){U v=q*b;if(v<=z)continue;
     U first=std::max(W+1,L/v+1),last=Uhi/v;
     if(first>last)continue;
     assert(last==first);U j=first,m=j*v;int h=m==H?2:int(m>H),ch=v%2==0?0:v%4==1?1:2;
     bool f6=full(m,L,Uhi,6,q),f30=full(m,L,Uhi,30,q);
     assert(address(v,6,q).u==b&&address(v,30,q).u==b);
     assert(address(m,6,q).u==j*b);
     for(int k=0;k<=int(mask[b]);++k){
       auto &p=result[band][h][ch].src[k];
       p.by6[f6].append(j,v);p.by30[f30].append(j,v);
       own[k].append(j,v);owndetail[k].by6[f6].append(j,v);owndetail[k].by30[f30].append(j,v);
     }
     cof[b].append(j,v);
     // The parity term enters the positive-drift slack as minus a_2(j).
     int sign=j%2==0?1:-1;parity[b][0]+=sign;parity[b][1]+=sign*I(price(v).first);
     if(!mask[b]){auto [pr,err]=price(v);auto &m0=bands[band][j%6];++m0[0];m0[1]+=pr;m0[2]+=err;}
     if(mask[b]!=old[b])++miss;
   }
   std::cout<<"O "<<q<<" "<<(last6>=first6?last6-first6:0)<<" "<<(last30>=first30?last30-first30:0);
   for(auto&a:own)a.print();for(auto&o:owndetail){for(auto&s:o.by6)s.print();for(auto&s:o.by30)s.print();}std::cout<<"\n";
 }
 for(int d=0;d<4;++d)for(int h=0;h<3;++h)for(int c=0;c<3;++c)
 for(int k=0;k<2;++k)for(int a=0;a<2;++a)for(int f=0;f<2;++f){
   std::cout<<"C "<<d<<" "<<h<<" "<<c<<" "<<k<<" "<<a<<" "<<f;
   const auto &b=result[d][h][c].src[k];(a?b.by30[f]:b.by6[f]).print();std::cout<<"\n";}
 for(U d=0;d<4;d++)for(U r=0;r<6;r++){
   std::cout<<"P "<<d<<' '<<r;for(U v:bands[d][r])std::cout<<' '<<v;std::cout<<'\n';
 }
 for(U b=0;b<=bmax;++b)if(cof[b].count){std::cout<<"V "<<b;cof[b].print();std::cout<<" "<<parity[b][0]<<" "<<parity[b][1]<<"\n";}
 std::cout<<"MASK "<<miss<<"\n";
}
struct G {
 std::array<U,3> ca{};std::array<std::array<I,F>,2> b{};
 std::array<std::array<std::array<I,F>,F>,2> g{};
 std::array<U,3> prime{},prefilter{};std::array<std::array<U,3>,4> unowned_pulses{};
};
int feature(U p){if(p<=11)return p==2?0:p==3?1:p==5?2:p==7?3:4;
 if(p<=31)return 5;if(p<=127)return 6;if(p<=509)return 7;if(p<=2039)return 8;
 return p<=2310?10:p<=4620?11:p<=9240?12:p<=18480?13:14;}
void gram(U n,U z,std::vector<unsigned> const&ps){
 U L=n*n,Uhi=L+2*n,W=2310;std::array<G,6> store{};
 // Truth uses proper composite pulses. The features use raw divisibility only.
 std::vector<unsigned char> wheel(W,1);for(U p:ps){if(p>11)break;for(U j=0;j<W;j+=p)wheel[j]=0;}
 // Six affine strike segments per owner for fast j slices: align at the WRAPPED super-wave.
 for(U j=W+1;j<=Uhi/(z+1);++j){
   U lo=std::max(z,L/j)+1,hi=Uhi/j;if(hi<lo)continue;
   std::vector<std::array<short,F>> featurevec(hi-lo+1);
   std::vector<bool> comp(hi-lo+1),head_hit(hi-lo+1);
   std::vector<std::array<unsigned char,4>> proper(hi-lo+1);
   for(U p:ps){U square=p*p;if(p>cuts[4]&&square>hi)break;
      // Precompute exact anchor address only when there is a raw stroke in the interval.
      U off=lo%p? p-lo%p:0;
      if(off>hi-lo && square>hi)continue;
      if(off<=hi-lo){
        auto a=address(lo+off,6,p);auto a30=address(lo+off,30,p);
        assert(a.rem==0&&a30.rem==0&&a.u==a30.u);
        if(p<=cuts[4])for(U k=off;k<=hi-lo;k+=p){
          ++featurevec[k][feature(p)];if(p<=31)--featurevec[k][9];}
        if(square<=hi)for(U k=(square>lo?square-lo:off);k<=hi-lo;k+=p){
          comp[k]=true;
          if(p<=W)head_hit[k]=true;else {assert(p<=cuts[4]);++proper[k][which(p)];}
        }
      }
      if(p<=31){U rem=lo%square;for(U k=rem?square-rem:0;k<=hi-lo;k+=square)featurevec[k][9]+=short(p);}
   }
   G& a=store[j%6];U slot=lo%W;
   for(U off=0;off<=hi-lo;++off){
     bool live=wheel[slot];if(++slot==W)slot=0;if(!live)continue;
     auto [p,err]=price(lo+off);
     ++a.ca[0];a.ca[1]+=p;a.ca[2]+=err;
     if(!head_hit[off]){
       auto &h=a.prefilter;++h[0];h[1]+=p;h[2]+=err;unsigned np=0;
       for(U d=0;d<4;++d){np+=proper[off][d];if(proper[off][d]){
         auto&g=a.unowned_pulses[d];++g[0];g[1]+=p;g[2]+=err;}}
       assert(np<=1&&(!np)==(!comp[off]));
     }
     if(!comp[off]){++a.prime[0];a.prime[1]+=p;a.prime[2]+=err;}
     auto&v=featurevec[off];std::array<U,F> ix{};int t=0;
     for(U k=0;k<F;++k)if(v[k])ix[t++]=k;
     for(int u=0;u<t;u++){
       U k=ix[u];a.b[0][k]+=v[k];a.b[1][k]+=I(p)*v[k];
       for(int l=u;l<t;l++){U o=ix[l];auto pair=I(v[k])*v[o];a.g[0][k][o]+=pair;a.g[1][k][o]+=I(p)*pair;}
     }
   }
 }
 for(U r=0;r<6;++r){
   auto&a=store[r];std::cout<<"G "<<r;
   for(U v:a.ca)std::cout<<" "<<v;for(U v:a.prime)std::cout<<" "<<v;
   for(U v:a.prefilter)std::cout<<" "<<v;
   for(auto& g:a.unowned_pulses)for(U v:g)std::cout<<" "<<v;
   for(int m=0;m<2;++m){for(I v:a.b[m])std::cout<<" "<<v;
     for(U i=0;i<F;++i)for(U j=i;j<F;++j)std::cout<<" "<<a.g[m][i][j];}
   std::cout<<"\n";}
}
int main(){U n,z;std::cin>>n>>z;powers.resize(bins+1);for(auto&x:powers)std::cin>>x;
 assert(n>=4&&(Wide(n)+1)*(n+1)<std::numeric_limits<U>::max()/4);
 U Uhi=n*n+2*n,max_target=Uhi/2311,limit=isqrt(max_target),prime_bank_max=std::max(cuts[4],limit);
 assert(isqrt(max_target)<=prime_bank_max);
 U Hmax=Uhi/(z+1);unsigned bits=0;for(U v=Uhi;v;v/=2)++bits;
 // Per column at most h individual prime hits (including multiplicity). Feature 9
 // bounded by sum primes <=31, and every other raw column by the number of bits.
 // Sharper per-address bound on feature 9: sum of p with p^2|v minus hits.
 // At most sqrt-product-limited many. Bound via subset enumeration at this actual cutoff.
 std::vector<unsigned>ps=primebank(prime_bank_max);std::vector<U> small;
 for(U p:ps)if(p<=31)small.push_back(p);
 U qbound=0;
 for(U m=0;m<(U(1)<<small.size());m++){Wide pp=1;U sum=0;
   for(U i=0;i<small.size();i++)if((m>>i)&1){pp*=small[i]*small[i];sum+=small[i];}
   if(pp<=max_target)qbound=std::max(qbound,sum);}
 U levels=std::max(U(bits),qbound+small.size()); 
 Wide visits_phase=2*n/2311+1;for(U j=2311;j<=Hmax;++j)if(j%6==0)visits_phase+=2*n/(j-5)+1;
 assert(visits_phase*levels*levels*bits*scale<std::numeric_limits<I>::max());
 std::cout<<"BEGIN "<<n<<"\n";peel(n,z,limit,ps);gram(n,z,ps);}
