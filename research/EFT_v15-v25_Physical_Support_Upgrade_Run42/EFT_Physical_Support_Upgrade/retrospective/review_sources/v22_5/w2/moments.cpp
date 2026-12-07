// The boundary pass queries cumulative face moments. The optional reference
// visits actual products independently, exclusively after the forecast seal.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <limits>
#include <numeric>
#include <string>
#include <vector>
using U=std::uint64_t;
using I=std::int64_t;
using Word=std::uint32_t;   // packed four independent small counts, never a physical address
using Byte=std::uint8_t;
constexpr U H=U(1)<<28, stride=32, width=64, G=1600;
constexpr std::array<U,4> heads{19,23,29,31};
constexpr std::array<U,5> horizons{1000000,U(1)<<20,U(1)<<24,U(1)<<26,H};
constexpr U K=H/23;
constexpr Word low=0x7f7f7f7f,high=0x80808080;
std::vector<U> primes;
U comb(U n,U k){if(n<k)return 0;U v=1;for(U j=1;j<=k;++j)v=v*(n-j+1)/j;return v;}
U geode(U d,U r){if(!r)return d*(d+1)/2;I t=I(r)-I(d);return comb(r-1,d-2)*(t*(t-1)/2);}
Word diff(Word a,Word b){return ((a|high)-(b&low))&low;}
U field(Word w,U j){return (w>>(j*8))&255;}
// Finite differences in rank give all face coefficients, including the integer
// projection of an upper Geode. A subset is visited with its own product mask.
template<class Fn> std::vector<Byte> prefixes(U z,Fn fn,U phase=1){
 std::vector<U> p;for(U q:primes){if(q>z)break;if(phase%q)p.push_back(q);}
 std::vector<I> v;for(U r=0;r<=p.size();++r)v.push_back(fn(r));
 std::vector<I> c;while(!v.empty()){c.push_back(v[0]);for(U j=1;j<v.size();++j)v[j-1]=v[j]-v[j-1];v.pop_back();}
 std::vector<Byte> a(K+1);
 for(U mask=0;mask<(U(1)<<p.size());++mask){
  U d=1,j=0;for(U i=0;i<p.size();++i)if(mask&(U(1)<<i)){d*=p[i];++j;}
  if(!c[j]||d>K)continue;
  for(U r=1;r<=phase;++r)if(std::gcd(r,phase)==1)
   for(U n=d*r;n<=K;n+=d*phase)a[n]+=Byte(c[j]);
 }
 Byte sum=0;for(U i=1;i<=K;++i){sum+=a[i];a[i]=sum&127;}return a;
}
void add_lane(std::vector<Word>& tab,std::vector<Byte> v,U j){
 for(U i=1;i<v.size();++i)tab[i]|=Word(v[i])<<(8*j);
}
struct FastQuotient {
 U magic,shift;
 explicit FastQuotient(U q){shift=28;while((U(1)<<(shift-28))<q)++shift;magic=((U(1)<<shift)+q-1)/q;}
 U operator()(U n)const{return n*magic>>shift;}
};
struct Tables{
 std::vector<Word> exact,extra4;
 Tables():exact(K+1),extra4(K+1){
  for(U j=0;j<4;++j){
   // For this horizon the six smallest possible residual heads times
   // the first post-head owner exceed H, so supported rank is at most 5.
   U P=1,c=0;for(U p:primes)if(p>7&&p<=heads[j]&&c<6){P*=p;++c;}
   if(c==6)assert(P*(*std::upper_bound(primes.begin(),primes.end(),heads[j]))>H);
   for(U r=0;r<=5;++r)assert(geode(6,r)/21==U(!r)&&geode(4,r)/10==U(!r));
   auto face=[](U r) {
    // G_{m,m+7}/T7 is exactly the species-m indicator on this supported
    // rank. The polynomial receiver's complementary faces give the same debit.
    if(r>5)return U(0);
    U excluded=0;
    for(U m=1;m<=r;++m) {
     const U t=r-m;
     // Triangular G7 is 28 at zero and vanishes for t=1..4.
     const U numerator=comb(r,m)*(!t?28:0);
     excluded+=numerator/28;
    }
    assert(1-excluded==geode(6,r)/21);
    return geode(6,r)/21;
   };
   add_lane(exact,prefixes(heads[j],face,210),j);
   add_lane(extra4,prefixes(heads[j],[](U r){return geode(4,r)/10-U(r==0);}),j);
  }
 }
};
struct Debits{std::vector<Word> exact,raw4,raw6;
 Debits():exact(H/32),raw4(H/32-1),raw6(H/32-1){}
};
Word owner_lanes(U q){Word m=0;for(U j=0;j<4;++j)if(q>heads[j])m|=Word(255)<<(8*j);return m;}
// All 32-boundaries are queried. Many adjacent quotients agree, but the loop
// stays on the public tile grid. It neither forms nor enumerates target q*k.
void build(Debits& D,const Tables& T){
 std::vector<Word> e4(H/32);
 for(U q:primes){
  if(q<=19)continue;
  const FastQuotient div(q);const Word mask=owner_lanes(q);
  const U start=q*q/32;
  Word prev=T.exact[q-1];
  for(U b=start;b<H/32;++b){U k=div(b*32+31);Word now=T.exact[k];D.exact[b]+=diff(now,prev)&mask;prev=now;}
  if(q<=H/30030){
   const U st=std::max(start,q*30030/32);Word last=T.extra4[std::max(q-1,(st*32-1)/q)];
   for(U b=st;b<H/32;++b){Word now=T.extra4[div(b*32+31)];e4[b]+=diff(now,last)&mask;last=now;}
  }
 }
 for(U b=0;b<D.raw4.size();++b){D.raw4[b]=e4[b]+e4[b+1];}
 // Local fractional carry is possible only when 2 or more cofactors are in
 // the tile. q>=67 leaves at most one. Raw U4 fractional numerators are <10.
 std::vector<Word> frac(K+1);
 for(U j=0;j<4;++j)add_lane(frac,prefixes(heads[j],[](U r){return geode(4,r)%10;}),j);
 for(U q:primes){if(q<=19)continue;if(q>=64)break;
  const FastQuotient div(q);
  for(U b=(q*q-1)/32-1;b<D.raw4.size();++b){
   U lo=b*32,hi=lo+63;if(hi<q*q)continue;
   U a=std::max(q-1,div(lo-1)),e=div(hi);
   Word residual=diff(frac[e],frac[a]);Word fix=0;
   for(U j=0;j<4;++j)if(q>heads[j])fix|=Word(field(residual,j)/10)<<(8*j);
   D.raw4[b]+=fix;
  }
 }
 // Raw U6 differs from the supported zero face only at rank 5 (one tick)
 // and rank 8 (35 ticks). A width-64 slice carries at most 3 ticks from
 // rank 5; the rank-8 mask has just one feasible q and cofactor on this grid.
 U smallest8=1;for(U i=0;i<8;++i)smallest8*=primes[i];
 for(U b=0;b<D.raw6.size();++b){const U lo=b*32,hi=lo+63;
  for(U q=23;q<=23;++q)D.raw6[b]=((hi/q)/smallest8)-(((lo?lo-1:0)/q)/smallest8);
 }
}
std::vector<Word> reference(){
 std::vector<U> p=primes;std::vector<Byte> head(K+1,15);head[0]=head[1]=0;
 for(U i=0;i<p.size()&&p[i]<=31;++i){Byte bits=0;for(U j=0;j<4;++j)if(p[i]<=heads[j])bits|=1<<j;
  for(U k=p[i];k<=K;k+=p[i])head[k]&=~bits;}
 std::array<Word,16> expand{};for(U v=0;v<16;++v)for(U j=0;j<4;++j)if(v&(1<<j))expand[v]|=Word(1)<<(8*j);
 std::vector<Word> bins(H/32);
 for(U q:p){if(q<=19)continue;Word mask=owner_lanes(q);
  for(U k=q;k<=(H-1)/q;++k){Word add=expand[head[k]]&mask;if(add)bins[q*k/32]+=add;}
 }return bins;
}
struct OpenFloor {
 std::array<U,G+1> first{}; U smallest=2,latest=0;
 void visit(U n,U eligible,U live_block,U b,const std::vector<U>& ids){
  if(!eligible||n<2)return;
  for(U g=smallest;g<=G&&g<=n-latest&&g<=n-2;g+=2){
   if(first[g])continue;const U a=n-g;
   const bool live=a>=32*b ? (live_block>>(a-32*b)&1) : (ids[(a/32)%ids.size()]>>(a%32)&1);
   if(live)first[g]=a;
  }
  while(smallest<=G&&first[smallest])smallest+=2;
 }
};
int main(){
 std::vector<bool> marked(16385);
 for(U i=2;i*i<=H;++i)if(!marked[i]){primes.push_back(i);for(U k=i*i;k<=16384;k+=i)marked[k]=true;}
 Tables tab;Debits D;build(D,tab);
 std::cerr<<"Moment pass complete\n";auto ref=reference();
 if(ref!=D.exact)throw std::runtime_error("independent physical reference mismatch");
 // Build independent structural candidate slots from repeating source phases,
 // admitting the head prime itself. Composite target labels are not consulted.
 for(U j=0;j<4;++j){
  std::array<OpenFloor,3> F;
  std::array<std::array<U,64>,3> ending{};
  std::array<U,3> total_caps{},total_intervals{},changed{};
  std::vector<U> history(64);
  std::vector<Word> slots(H/32,0xaaaaaaaa);
  for(U q:primes){if(q>heads[j])break;if(q==2)continue;
   std::vector<Word> mask(q,~Word(0));
   for(U t=0;t<q;++t)for(U r=0;r<32;++r)if((32*t+r)%q==0)mask[t]&=~(Word(1)<<r);
   for(U b=0;b<slots.size();b+=q)for(U t=0;t<std::min<U>(q,slots.size()-b);++t)slots[b+t]&=mask[t];
  }
  slots[0]&=~Word(2);
  for(U q:primes){if(q>heads[j])break;slots[q/32]|=Word(1)<<(q%32);}
  for(U b=0;b<H/32;++b){
   U start=b*32;U win=slots[b];if(b+1<H/32)win|=U(slots[b+1])<<32;
   history[b%history.size()]=slots[b];U exact=field(D.exact[b],j)+(b+1<H/32?field(D.exact[b+1],j):0);
   for(U h:horizons)if(start+32==h){
    auto temp=F;auto stops=ending;
    for(U off=0;off<32;++off){U n=start+off;
     for(U a=0;a<3;++a){temp[a].visit(n,(win>>off)&1,slots[b],b,history);
      temp[a].latest=std::max(temp[a].latest,stops[a][n%64]);}
    }
    for(U a=0;a<3;++a){
     std::cout<<h<<' '<<heads[j]<<' '<<a<<' '<<total_caps[a]<<' '<<total_intervals[a]<<' '<<changed[a];
     for(U g=2;g<=G;g+=2)std::cout<<' '<<(temp[a].first[g]?temp[a].first[g]:h-g+1);
     std::cout<<'\n';
    }
   }
   if(b+1<H/32){
    std::array<U,3> caps{exact,exact+field(D.raw4[b],j),exact+field(D.raw6[b],j)};
    std::array<U,64> arr;U n=0,x=win;
    while(x){arr[n++]=__builtin_ctzll(x);x&=x-1;}
    for(U a=0;a<3;++a){const U cap=caps[a];total_caps[a]+=cap;changed[a]+=cap!=exact;
     if(cap<n){total_intervals[a]+=n-cap;
      for(U r=0;r<n-cap;++r){U stop=(start+arr[r+cap])%64;ending[a][stop]=std::max(ending[a][stop],start+arr[r]);}
     }
    }
   }
   for(U off=0;off<32;++off){
    U n=start+off,eligible=(win>>off)&1;
    for(U a=0;a<3;++a){
     F[a].visit(n,eligible,slots[b],b,history);
     F[a].latest=std::max(F[a].latest,ending[a][n%64]);ending[a][n%64]=0;
    }
   }
  }
 }
}
