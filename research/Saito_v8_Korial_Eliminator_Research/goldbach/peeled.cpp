// Six physical frames; additive prime strikes and source-specific quotient masks.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using N=std::uint64_t;
using W=__uint128_t;
constexpr N A=30030,Fac=720,Base=42ULL*9699690,Front=1609;
constexpr unsigned NF=6;
N root(N n){N lo=0,hi=n+1;while(hi-lo>1){N m=(lo+hi)/2;if(m<=n/m)lo=m;else hi=m;}return lo;}
struct Address{N T,s,r,u,rem;};
Address address(N x,N A0,N K,N q){
 N wave=x/A0,T=wave/K,s=wave%K,r=x%A0,period=A0*K;
 assert(period%q==0);
 N local=s*A0+r, u=T*(period/q)+local/q, rem=local%q;
 assert(W(period)*T+local==x && W(q)*u+rem==x);
 return {T,s,r,u,rem};
}
struct Flags{
 std::vector<bool> v;
 N bound;
 Flags(N h):v(h/2+1),bound(h){}
 bool get(N n)const{assert(n<=bound);return v[n/2];}
 void put(N n){assert((n%2==1)&&n<=bound);v[n/2]=true;}
};
struct Peel{N base,p,q,period;};
struct Tallies{
 // N_y,PA-PA,S_unbal,global peak,geometry N_y/W/S (q-factor cofactor clip).
 std::array<std::array<std::array<N,7>,2>,NF> frame{};
 std::array<std::array<std::array<N,6>,2>,NF-1> joins{}; // CC CP PC PP exit entry
};
struct Own{
 N rawOld=0,rawNew=0,bothRaw=0,ownOld=0,ownNew=0,bothOwn=0;
 N lowerPrimeHit=0,lowerPrimeOwner=0,peakRaw=0,peakMask=0,peakOwner=0,peakWin=0;
 N peakTinyShadow=0,peakOwnedComposite=0; // first-prime threshold distinguishes these misses
};
using Ledger=std::array<std::array<Own,2>,NF>;
using Faces=std::array<std::array<std::array<N,6>,2>,NF-1>;
int main(){
 const N Emax=Base+2*(NF-1),z=root(Emax),first=z+1,last=Emax/2,midlow=Base/2;
 const N y=149,Glo=z*64,Ghi=z*128;
 assert(Glo==1291712 && Ghi==2583424 && root(Ghi)<Front);
 const N prime_bank_max=root(Emax);
 assert(root(Emax)<=prime_bank_max);
 std::vector<unsigned> primes;std::vector<bool> base(prime_bank_max+1);
 for(N p=2;p<=prime_bank_max;++p)if(!base[p]){
   primes.push_back(p);
   for(N k=p*p;k<=prime_bank_max;k+=p)base[k]=1;
 }
 assert(W(y)*y*y*y>=Emax && W(Emax)*Emax*1024 < (W(1)<<120));
 // A square-onset prime raster on the entire physical arms; independent from the cofactor mask below.
 Flags composite(Emax),badHead(Emax),unbal(Emax),peak(Emax);
 for(N p:primes)if(p>2){
   for(N n=p*p;n<=Emax;n+=2*p)composite.put(n);
   if(p<=y){
     for(N n=(midlow/p|1)*p;n<=Emax;n+=2*p)badHead.put(n);
   }
 }
 auto prime=[&](N n){return n==2||(n>1&&n%2&&!composite.get(n));};
 auto peakpr=[&](N q){return y<q&&q<=2*y;};
 std::vector<N> band;
 for(N p:primes)if(peakpr(p))band.push_back(p);
 assert(band.size()==27);
 // Cofactors above z give the unbalanced P-2 species, on the physical upper arm only.
 for(N p:primes)if(y<p){
   N g=std::max(z+1,midlow/p)|1;
   for(;p*g<=Emax-first;g+=2)if(prime(g)){
     N u=p*g;
     if(u<midlow)continue;
     assert(!unbal.get(u));
     unbal.put(u);if(peakpr(p)&&g>Glo&&g<=Ghi)peak.put(u);
   }
 }
 std::vector<Peel> peels;
 for(N q:band)peels.push_back({A,q,1,A*q});
 for(auto pp: {std::pair<N,N>{151,157},{179,181},{191,193},{197,199},{227,229},{239,241},{251,257}})
   peels.push_back({Fac,pp.first,pp.second,Fac*pp.first*pp.second});
 std::set<N> events;
 for(auto f:peels){
   events.insert(first);events.insert(last+1);
   for(N n=f.period;n<=last;n+=f.period)if(n>=first)events.insert(n);
 }
 // Co-located physical window for the PA–PA comparator, without imposing q|u.
 auto clipped=[&](N E,N q,N lo,N end){
   N lower=E>q*Ghi?E-q*Ghi:0,upper=E>q*Glo?E-q*Glo:0;
   auto l=std::max(lo,lower),h=std::min({end,upper,E/2+1});
   return std::pair<N,N>{std::min(l,h),h};
 };
 for(auto f:peels)for(N t=first/f.period;t<=last/f.period;++t){
   N lo=std::max(t*f.period,first),end=std::min((t+1)*f.period,last+1);
   for(unsigned i=0;i<NF;++i)for(N q:{f.p,f.q})if(q!=1){
     auto [l,h]=clipped(Base+2*i,q,lo,end);
     if(l<h){events.insert(l);events.insert(h);}
   }
 }
 // V, W and unbalanced on a shared geometric window, with clipped boundaries for
 // the physical g band computed from 2M-qg even when q does not divide u.
 // Frame totals are read by simultaneous cumulative counts at all requested tile boundaries.
 std::map<N,Tallies> pref;
 Tallies all{};
 auto edge=events.begin();
 for(N a=first|1;a<=last+2;a+=2){
   while(edge!=events.end()&&*edge<=a){pref[*edge]=all;++edge;}
   if(a>last)break;
   if(!prime(a))continue;
   bool old=false,ow=false;int l=(a%4==3);
   for(unsigned i=0;i<NF;++i){
     N E=Base+2*i,u=E-a;
     bool in=2*a<=E&&!badHead.get(u),win=prime(u);
     if(in){auto &r=all.frame[i][l];
       ++r[0];r[1]+=win;r[2]+=unbal.get(u);r[3]+=peak.get(u);}
     if(i){auto &r=all.joins[i-1][l];
       if(old&&in)++r[2*ow+win];
       r[4]+=old&&!in;r[5]+=!old&&in;}
     old=in;ow=win;
   }
 }
 assert(edge==events.end());
 for(unsigned k=0;k<peels.size();++k){
   auto f=peels[k];N mod=f.period;
   std::cout<<"P "<<k<<" "<<f.base<<" "<<f.p<<" "<<f.q<<" "<<mod<<"\n";
   for(N t=first/mod;t<=last/mod;++t){
     N lo=std::max(t*mod,first),end=std::min((t+1)*mod,last+1);
     auto &L=pref.at(lo), &R=pref.at(end);
     for(unsigned i=0;i<NF;++i)for(int l=0;l<2;++l){
       std::cout<<"F "<<k<<" "<<t<<" "<<i<<" "<<l;
       for(unsigned j=0;j<4;++j)std::cout<<" "<<R.frame[i][l][j]-L.frame[i][l][j];
       std::cout<<"\n";
       for(N q:{f.p,f.q})if(q!=1){
          auto [gl,gh]=clipped(Base+2*i,q,lo,end);
          std::cout<<"G "<<k<<" "<<t<<" "<<i<<" "<<l<<" "<<q<<" "<<gl<<" "<<gh;
          for(unsigned b=0;b<4;++b)std::cout<<" "<<(gh>gl?pref.at(gh).frame[i][l][b]-pref.at(gl).frame[i][l][b]:0);
          std::cout<<"\n";
       }
       if(i+1<NF){std::cout<<"J "<<k<<" "<<t<<" "<<i<<" "<<l;
         for(unsigned j=0;j<6;++j)std::cout<<" "<<R.joins[i][l][j]-L.joins[i][l][j];
         std::cout<<"\n";}
     }
   }
 }
 // Build Jesse's X=1609 bank once across all six reflected cofactor windows.
 N maxG=std::max((Emax-first)/band.front(),Ghi);
 Flags discarded(maxG),prior(maxG);
 for(N p:primes)if(2<p&&p<Front)for(N g=p*p;g<=maxG;g+=2*p)discarded.put(g);
 // Only g<=Ghi is certified by Front in this test, even if maxG extends beyond.
 struct PairCounts{
   // old/New gate and opposite-arm coincidences for p,r; disjoint same-arm gates.
   std::array<N,2> L{},R{},peak{},primeRaw{},beforeMask{};
   std::array<std::array<N,2>,2> both{};
 };
 using PCell=std::array<std::array<PairCounts,2>,NF>;
 std::vector<std::vector<PCell>> dual(peels.size());
 std::vector<std::vector<unsigned>> where(band.size());
 Flags headG(maxG);std::vector<std::uint32_t> midG(maxG/2+1);
 for(N p:primes){
   if(p<=2)continue;
   if(p>=band.front())break;
   for(N n=p;n<=maxG;n+=2*p)headG.put(n);
 }
 for(unsigned d=0;d<band.size();++d){
   N p=band[d];
   for(N n=p;n<=maxG;n+=2*p)midG[n/2]|=std::uint32_t(1)<<d;
   for(unsigned k=band.size();k<peels.size();++k)if(peels[k].p==p||peels[k].q==p)where[d].push_back(k);
 }
 for(unsigned k=band.size();k<peels.size();++k)dual[k].resize(last/peels[k].period+1);
 auto elem=[&](N g,unsigned d){return !headG.get(g)&&!(midG[g/2]&((std::uint32_t(1)<<d)-1));};
 N ip=1;
 for(unsigned k=0;k<band.size();++k){
   N q=band[k],period=A*q;
   while(primes[ip]<q){N s=primes[ip++];for(N g=s;g<=maxG;g+=2*s)prior.put(g);}
   int ntiles=int(last/period+1);
   std::vector<Ledger> bins(ntiles);
   std::vector<Faces> tr(ntiles);
   std::array<std::array<N,8>,NF> representative{};
   for(unsigned i=0;i<NF;++i){
     N E=Base+2*i,hi=E/2,umax=E-first,umin=E-hi;
     N firstU=(umin/q)|1,firstA=(first/q)|1;
     // Fixed upper q-divisibility rail, carrying the quotient on every strike.
     for(N g=firstU,qg=q*g;qg<=umax;g+=2,qg+=2*q){if(qg<umin)continue;
       N a=E-qg;
       if(a<first||a>hi)continue;
       auto cu=address(qg,A,q,q),ca=address(a,A,q,q);
       assert(cu.rem==0&&cu.u==g&&ca.rem==E%q);
       unsigned l=unsigned(a%4==3);
       auto &r=bins[ca.T][i][l];
       ++r.rawNew;r.bothRaw+=(ca.rem==0);bool own=!prior.get(g);
       if(own)++r.ownNew;
       if(own&&ca.rem==0&&!prior.get(ca.u))++r.bothOwn;
       assert(own==elem(g,k));
       for(unsigned h:where[k]){
         auto f=peels[h];unsigned j=f.p==q?0:1;
         auto ac=address(a,f.base,f.p*f.q,q),uc=address(qg,f.base,f.p*f.q,q);
         assert(uc.u==g&&uc.rem==0);
         auto &pc=dual[h][ac.T][i][l];
         pc.R[j]+=own;
         if(own)for(unsigned j2=0;j2<2;++j2){
           N b=j2?f.q:f.p;auto dr=address(a,f.base,f.p*f.q,b);
           unsigned ix=std::lower_bound(band.begin(),band.end(),b)-band.begin();
           if(!dr.rem && elem(dr.u,ix))++pc.both[j2][j];
         }
         if(prime(a)&&g>Glo&&g<=Ghi){
           ++pc.primeRaw[j];pc.beforeMask[j]+=discarded.get(g);pc.peak[j]+=!discarded.get(g);
         }
       }
       if(!prime(a))continue;
       ++r.lowerPrimeHit;r.lowerPrimeOwner+=own;
       if(g<=Glo||g>Ghi)continue;
       ++r.peakRaw;bool drop=discarded.get(g);r.peakMask+=drop;r.peakOwner+=own;
       r.peakWin+=(!drop);r.peakTinyShadow+=!own;r.peakOwnedComposite+=own&&drop;
       assert((!drop)==prime(g) && (!drop)==(own&&unbal.get(qg)));
       if(!drop)assert(peak.get(qg));
       if(!drop&&!representative[i][0])representative[i]={a,ca.T,ca.s,ca.r,cu.T,cu.s,cu.r,cu.u};
       // Same lower address in previous and next frame. A fixed q cannot own both qg and qg±2.
       if(!drop && i+1<NF){auto& j=tr[ca.T][i][l]; N un=qg+2;
         assert(un%q);j[4]+=peak.get(un);if(!badHead.get(un)){if(prime(un))++j[0];else ++j[1];}else ++j[2];}
       if(!drop && i>0){auto& j=tr[ca.T][i-1][l]; N uo=qg-2;
         if(2*a<=E-2){j[5]+=peak.get(uo);if(!badHead.get(uo))++j[3];}}
     }
     for(N g=firstA,a=q*g;a<=hi;g+=2,a+=2*q){if(a<first)continue;
       auto ca=address(a,A,q,q);auto &r=bins[ca.T][i][a%4==3];
       ++r.rawOld;r.ownOld+=!prior.get(g);
       for(unsigned h:where[k]){
         auto f=peels[h];auto ac=address(a,f.base,f.p*f.q,q);
         assert(ac.u==g&&!ac.rem);
         dual[h][ac.T][i][a%4==3].L[f.p==q?0:1]+=!prior.get(g);
       }}
   }
   // Every complete superwave at every odd original residue. Moving one superwave
   // advances both tested quotients by fixed opposite increments of A.
   for(unsigned i=0;i<NF;++i){
     N E=Base+2*i,inv=1;while((A*inv)%q!=1)++inv;
     N lastFull=(E/2+1)/period-1;
     std::vector<std::array<N,8>> hist(lastFull+1);
     std::vector<std::array<N,2>> chiralHits(lastFull+1);
     for(N r=1;r<A;r+=2){
       N s0=((q-r%q)%q)*inv%q,s1=((E%q+q-r%q)%q)*inv%q;
       N a0=period+s0*A+r,a1=period+s1*A+r,u1=E-a1;
       auto lower=address(a0,A,q,q),upper=address(u1,A,q,q);
       assert(!lower.rem&&!upper.rem&&a0%q==0&&a1%q==E%q);
       N gL=lower.u,gU=upper.u;
       for(N T=1;T<=lastFull;++T){
         bool L=elem(gL,k),U=elem(gU,k),both=L&&U&&s0==s1;
         ++hist[T][(L?1:0)+(U?2:0)+(both?4:0)];
         if(U)++chiralHits[T][(a1+(T-1)*period)%4==3];
         gL+=A; gU-=A;
       }
     }
     for(N T=1;T<=lastFull;++T){
       std::cout<<"R "<<k<<" "<<i<<" "<<T;
       for(N v:hist[T])std::cout<<" "<<v;
       std::cout<<" "<<chiralHits[T][0]<<" "<<chiralHits[T][1]<<"\n";
     }
   }
   for(unsigned i=0;i<NF;++i){
     auto &row=representative[i];std::cout<<"A "<<k<<" "<<i;
     for(N v:row)std::cout<<" "<<v;
     std::cout<<"\n";
   }
   for(unsigned t=0;t<bins.size();++t)for(unsigned i=0;i<NF;++i)for(int l=0;l<2;++l){
     auto&r=bins[t][i][l];std::cout<<"O "<<k<<" "<<t<<" "<<i<<" "<<l;
     for(N v:{r.rawOld,r.rawNew,r.bothRaw,r.ownOld,r.ownNew,r.bothOwn,r.lowerPrimeHit,r.lowerPrimeOwner,
              r.peakRaw,r.peakMask,r.peakOwner,r.peakWin,r.peakTinyShadow,r.peakOwnedComposite})std::cout<<" "<<v;
     std::cout<<"\n";
     if(i+1<NF){std::cout<<"H "<<k<<" "<<t<<" "<<i<<" "<<l;
       for(N v:tr[t][i][l])std::cout<<" "<<v;
       std::cout<<"\n";}
   }
 }
 for(unsigned k=band.size();k<peels.size();++k){
   for(unsigned t=0;t<dual[k].size();++t)for(unsigned i=0;i<NF;++i)for(int l=0;l<2;++l){
     auto &pc=dual[k][t][i][l];std::cout<<"D "<<k<<" "<<t<<" "<<i<<" "<<l;
     for(auto ar:{pc.L,pc.R,pc.both[0],pc.both[1],pc.primeRaw,pc.beforeMask,pc.peak})
        for(auto x:ar)std::cout<<" "<<x;
     std::cout<<"\n";
   }
 }
}
