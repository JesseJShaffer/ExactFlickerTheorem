// Independent post-open reference. Trial-division prime bank, then proper
// source strikes on physical odd addresses. Never linked to forecast code.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <string>
#include <vector>
using U=uint64_t;using Big=unsigned __int128;using M=std::map<std::string,U>;
static std::ofstream ledger;
static void put(U v){for(int i=0;i<8;i++){ledger.put(static_cast<char>(v&255));v>>=8;}}
static U ceildiv(U a,U b){return a/b+(a%b!=0);}
static U root(U x,int e){U lo=0,hi=1;auto ok=[&](U n){Big v=1;for(int i=0;i<e;i++){v*=n;if(v>x)return false;}return true;};while(ok(hi))hi*=2;while(hi-lo>1){U m=(lo+hi)/2;if(ok(m))lo=m;else hi=m;}return lo;}
static U c2(U a){return a<2?0:a*(a-1)/2;}
static std::vector<U> bank(U B,M&ops){std::vector<U> primes{2};for(U n=3;n<=B;n+=2){ops["reference_bank_candidates"]++;bool good=true;for(U p:primes){if(p*p>n)break;ops["reference_bank_trial_tests"]++;if(n%p==0){good=false;break;}}if(good)primes.push_back(n);}return primes;}
static void print(const M&m){std::cout<<"{";bool f=true;for(auto &[k,v]:m){if(!f)std::cout<<",";f=false;std::cout<<'"'<<k<<"\":"<<v;}std::cout<<"}\n";}
static void gold(U E,U z){U M0=E/2,L=3,H=M0-1;H-=H%2==0;U n=(H-L)/2+1;M m;auto ps=bank(root(E,2),m);std::vector<uint8_t> head(n,0),a(n,0),b(n,0);
 for(U p:ps){if(p==2)continue;U begin=std::max(L,p*p),x=ceildiv(begin,p)*p;if(x%2==0)x+=p;
  for(;x<=H;x+=2*p){m["reference_minus_strike_attempts"]++;U i=(x-L)/2;if(p<=z)head[i]|=1;else a[i]++;}
  // Reflect actual upper source multiples, separately from lower CRT route.
  U u0=std::max(E-H,p*p),u1=E-L,y=ceildiv(u0,p)*p;if(y%2==0)y+=p;
  for(;y<=u1;y+=2*p){m["reference_plus_strike_attempts"]++;U i=(E-y-L)/2;if(p<=z)head[i]|=2;else b[i]++;}
 }
 U V=0,ca=0,cb=0,over=0,G=0,full=0,rawa=0,rawb=0,pairmass=0,D=0,sameleft=0,sameright=0,both=0,maxa=0,maxb=0;
 for(U i=0;i<n;i++){U x=L+2*i,A=a[i],B=b[i];full+=head[i]==0&&A==0&&B==0;if(x<=z||head[i])continue;V++;ca+=A>0;cb+=B>0;over+=A&&B;G+=!A&&!B;rawa+=A;rawb+=B;maxa=std::max(maxa,A);maxb=std::max(maxb,B);pairmass+=A*B;D+=c2(A*B);sameleft+=A*c2(B);sameright+=B*c2(A);both+=2*c2(A)*c2(B);if(A||B){put(x);put(A);put(B);m["reference_ledger_bytes"]+=24;}}
 U diag=0;for(U p:ps){if(p<=z||E%p||p*p>H)continue;U x=std::max(L,p*p);x=ceildiv(x,p)*p;if(x%2==0)x+=p;for(;x<=H;x+=2*p){if(x>z&&head[(x-L)/2]==0)diag++;}}
 assert(G+ca+cb==V+over&&D==sameleft+sameright+both);
 m.insert({{"E",E},{"z",z},{"V",V},{"actual_minus_composites",ca},{"actual_plus_composites",cb},{"actual_overlap",over},{"actual_oncarrier_G",G},{"actual_full_offdiagonal_G",full},{"minus_raw_hits",rawa},{"plus_raw_hits",rawb},{"minus_max_proper_sources",maxa},{"plus_max_proper_sources",maxb},{"pair_sum",pairmass},{"D3_exact",D},{"D_same_left",sameleft},{"D_same_right",sameright},{"D_both_change",both},{"diagonal_credit",diag}});print(m);
}
static void wide(U N,bool harvest){U L=N*N+1,H=N*N+2*N,z=4*root(N,2)+1,b= root(N*N*N,4);U lo=L+(L%2==0),hi=H-(H%2==0),n=(hi-lo)/2+1;M m;auto ps=bank(N,m);std::vector<uint8_t> head(n,0),low(n,0),high(n,0);std::vector<U> owner(n,0);
 for(U p:ps){if(p==2)continue;U x=ceildiv(lo,p)*p;if(x%2==0)x+=p;for(;x<=hi;x+=2*p){U i=(x-lo)/2;m["reference_strike_attempts"]++;if(p<=z)head[i]=1;else{if(!owner[i])owner[i]=p;if(p<=b)low[i]++;else high[i]++;}}}
 U R=0,C=0,PA=0,raw=0,lc=0,hc=0,dups=0,canon=0,canonll=0,canonlh=0,starll=0,starlh=0,three=0,cross=0,curvedowner=0,maxhi=0;
 for(U i=0;i<n;i++){if(head[i])continue;R++;U a=low[i],c=high[i],s=a+c;assert(c<=1);maxhi=std::max(maxhi,c);raw+=s;lc+=a;hc+=c;PA+=s==0;C+=s>0;cross+=a&&c;curvedowner+=owner[i]>b;
  if(s>=2){dups+=s-1;canon++;three+=s==3;if(a>=2)canonll++;else canonlh++;starll+=a>0?a-1:0;starlh+=c&&a;if(harvest){put(lo+2*i);put(s);m["reference_ledger_bytes"]+=16;}}
 }
 assert(R==C+PA&&raw==C+dups&&dups==starll+starlh);
 m.insert({{"N",N},{"z",z},{"curved_floor",b},{"R",R},{"actual_composites",C},{"actual_PA",PA},{"raw_divisor_hits",raw},{"raw_subcurved_hits",lc},{"raw_curved_hits",hc},{"actual_duplicate_mass",dups},{"actual_disjoint_destination_credit",canon},{"actual_canonical_low_low",canonll},{"actual_canonical_low_high",canonlh},{"actual_star_low_low",starll},{"actual_star_low_high",starlh},{"three_distinct_proper_sources",three},{"cross_band_destinations",cross},{"curved_LPF_owned",curvedowner},{"max_curved_sources",maxhi}});print(m);
}
int main(int argc,char**argv){assert(argc>=5);ledger.open(argv[argc-1],std::ios::binary);assert(ledger);std::string mode=argv[1];U n=std::stoull(argv[2]);if(mode=="gold"){assert(argc==5);gold(n,std::stoull(argv[3]));}else if(mode=="wide"){assert(argc==6);wide(n,std::stoi(argv[4])!=0);}else return 2;ledger.close();assert(ledger);}
