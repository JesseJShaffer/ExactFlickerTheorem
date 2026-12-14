#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using I=std::int64_t;
using U=std::uint32_t;
constexpr U MAX=223092872;
struct Raster{
 std::vector<std::uint16_t> lpf;
 std::vector<std::uint8_t> rank,squared;
 Raster():lpf(MAX/2+1),rank(lpf.size()),squared(lpf.size()){
  for(U q=3;q<=MAX/q;q+=2)if(!lpf[q/2]){
   for(U x=q*q;x<=MAX;x+=2*q){auto i=x/2;if(!lpf[i])lpf[i]=q;++rank[i];}
   const U sq=q*q;
   for(I x=sq;x<=MAX;x+=2LL*sq)squared[x/2]=1;
  }
 }
 U owner(U x)const{return lpf[x/2]?U(lpf[x/2]):x;}
 bool pa(U x)const{return x>=3&&!lpf[x/2];}
 // Native R,S,C with n=R*S^2*C^3=(R*C)*(S*C)^2. Return GPF too.
 std::array<U,6> species(U x)const{
  U v=x,R=1,S=1,C=1,g=1;
  while(v>1){U q=owner(v),e=0;g=q;while(v%q==0){++e;v/=q;}
   if(e==1)R*=q;
   else {if(e%2){C*=q;e-=3;}for(U j=0;j<e/2;++j)S*=q;}}
  assert(I(R)*S*S*C*C*C==x && I(R*C)*(S*C)*(S*C)==x);
  return {R,S,C,R*C,S*C,g};
 }
};
I choose(int n,int k){if(n<k)return 0;I t=1;for(int j=1;j<=k;++j)t=t*(n-j+1)/j;return t;}
I price(int a,int b,int k){int d=2*k+1,n=a+b,den=(k+1)*(k+1);return (n?-den*choose(n-1,d):den)+choose(a,k)*choose(b,k)*(n-d);}
struct Price{I p[2]={},wins=0;void add(const std::array<I,2>&tab,bool w){p[0]+=tab[0];p[1]+=tab[1];wins+=w;}};
struct Tiles{
 U width;I old=0,f5=0,f7=0,tiles=0;Price live{};
 void end(){if(old){++tiles;I a=std::max(I(0),(live.p[0]+8)/9),b=std::max(I(0),(live.p[1]+15)/16);assert(a<=live.wins&&b<=live.wins);f5+=a;f7+=b;}}
 void put(U x,const std::array<I,2>&p,bool w){I id=1+x/width;if(id!=old){end();old=id;live=Price{};}live.add(p,w);}
};
void print(U E,const Raster&r){
 std::array<std::array<std::array<I,2>,12>,12> tab{};
 for(int a=0;a<12;++a)for(int b=0;b<12;++b)tab[a][b]={price(a,b,2),price(a,b,3)};
 assert(price(4,4,3)==0&&price(3,3,2)==0);
 std::array<I,6> omc{},nxt{};std::array<I,4>step{};
 std::array<Tiles,3> tiles{Tiles{6},Tiles{24},Tiles{720}};
 Price total,head; Price channels[2][4][144]{};
 std::array<I,15001> hits{};std::array<I,144> rails{};std::array<I,4> absorb{};
 std::array<I,5> sides{};std::uint64_t checksum=0,allwords=0;I per=0; bool saved[4][144]{};
 const U M=E/2;const U cutoff=M+1;
 for(U x=3;x<cutoff;x+=2){
  U y=E-x;bool a=r.pa(x), b=r.pa(y), b2=r.pa(y+2), on=x<M;
  auto count=[](std::array<I,6>&v,bool l,bool u){v[0]++;v[1]+=l;v[2]+=u;v[3]+=l&&!u;v[4]+=!l&&!u;v[5]+=l&&u;};
  count(nxt,a,b2);
  if(!on){step[2]+=a&&b2;continue;}
  count(omc,a,b);bool w=a&&b;
  step[0]+=a&&!b&&b2;step[1]+=a&&b&&!b2;
  if(a&&!b&&!b2&&r.owner(y)==r.owner(y+2))++per;
  auto emit_arm=[&](U n,const std::array<U,6>&s,bool show){U p=r.owner(n),u=n/p,t=n/720,z=n%720,rem=n%p;
   assert(720*t+z==p*u+rem&&rem==0);
   const std::array<U,12> word{n,t,z,p,u,rem,s[0],s[1],s[2],s[3],s[4],s[5]};
   for(auto e:word){allwords=allwords*1000003ULL+e;if(show)std::cout<<' '<<e;}};
  U stripe=x<360?0:x<720?1:x<961?2:3,cell=12*(x%12)+y%12;
  bool show=!saved[stripe][cell];saved[stripe][cell]=true;
  if(show)std::cout<<"P "<<E<<' '<<stripe<<' '<<cell;
  emit_arm(x,r.species(x),show);emit_arm(y,r.species(y),show);if(show)std::cout<<'\n';
  if(a&&!b){U q=r.owner(y);assert(q>2&&y%q==0);++hits[q];
   // Full quotient shear y=A*t+slot=q*u+rem, including pseudo coordinates.
   U t=y/720,z=y%720,u=y/q,rem=y%q;assert(q*u+rem==720*t+z);
   auto s=r.species(y);assert((s[4]>1)==bool(r.squared[y/2]));
   checksum=checksum*1000003ULL+x+31ULL*u+67ULL*t+127ULL*z+257ULL*s[3]+521ULL*s[4]+1031ULL*s[5];}
  ++absorb[2*r.squared[x/2]+r.squared[y/2]];rails[(x%12)*12+y%12]+=w;
  auto P=tab.at(r.rank[x/2]).at(r.rank[y/2]);total.add(P,w);
  for(auto &s:tiles)s.put(x,P,w);
  // Bisect Wave 0 on A=720 before any phase pricing. Retain the prime-square seam.
  U side=x<360?0:x<720?1:x<961?2:3;sides[side]+=w;
  if(r.owner(x)>23&&r.owner(y)>23){
   head.add(P,w);channels[0][side][12*(x%12)+y%12].add(P,w);
   if(r.owner(x)>29&&r.owner(y)>29)channels[1][side][12*(x%12)+y%12].add(P,w);
  }
 }
 I sum=0;for(auto c:hits)sum+=c;assert(sum==omc[3]&&!per);
 for(auto o:{omc,nxt})assert(o[5]+o[3]==o[1]&&o[5]==o[1]+o[2]-o[0]+o[4]);
 assert(nxt[5]-omc[5]==step[0]-step[1]+step[2]-step[3]);
 std::cout<<"E "<<E;for(auto o:{omc,nxt})for(auto c:o)std::cout<<' '<<c;for(auto c:step)std::cout<<' '<<c;
 for(auto z:{total,head})std::cout<<' '<<z.p[0]<<' '<<z.p[1]<<' '<<z.wins;
 for(auto &s:tiles){s.end();std::cout<<' '<<s.tiles<<' '<<s.f5<<' '<<s.f7;}
 for(auto c:absorb)std::cout<<' '<<c;
 for(size_t i=0;i<4;++i)std::cout<<' '<<sides[i];
 std::cout<<' '<<checksum<<' '<<per<<' '<<allwords<<'\n';
 for(int h=0;h<2;++h)for(int side=0;side<4;++side)for(int cell=0;cell<144;++cell){
  const auto &z=channels[h][side][cell];if(z.p[0]||z.p[1]||z.wins)
   std::cout<<"G "<<E<<' '<<(h?29:23)<<' '<<side<<' '<<cell/12<<' '<<cell%12<<' '<<z.p[0]<<' '<<z.p[1]<<' '<<z.wins<<'\n';}
 std::cout<<"R "<<E;for(auto c:rails)std::cout<<' '<<c;std::cout<<'\n';
 std::cout<<"O "<<E;for(U q=3;q<hits.size();q+=2)if(hits[q])std::cout<<' '<<q<<' '<<hits[q];std::cout<<'\n';
}
int main(){Raster r;for(U E:{518400,9699690,77597520,223092870})print(E,r);}
