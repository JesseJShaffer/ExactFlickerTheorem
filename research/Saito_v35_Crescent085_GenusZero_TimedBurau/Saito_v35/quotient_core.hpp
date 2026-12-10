#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include <array>
#include <map>
#include <string>
using namespace std;
using I = int64_t; using U = uint64_t;
I isq(I n){I l=0,r=1;while(r<=n/r)r*=2;while(r-l>1){I m=(l+r)/2;if(m<=n/m)l=m;else r=m;}return l;}
I icb(I n){I l=0,r=1;while(r<=n/r/r)r*=2;while(r-l>1){I m=(l+r)/2;if(m<=n/m/m)l=m;else r=m;}return l;}
I cd(I a,I b){return (a+b-1)/b;}
struct Engine{
 int N; vector<int>P,owner; vector<int>wp; int W=1,base=0; U bankmarks=0,bankvisits=0,roughcalls=0,quotientvisits=0,banklookup=0,bankcells=0,bankblocks=0,headmods=0,groups=0,pairgroups=0,triple_groups=0,source_rows=0;
 vector<vector<int>> ranks; int bs=128;
 Engine(int n):N(n),owner(n+1){owner[1]=n+1;owner[2]=2;P.push_back(2);int m=2;while(m<N){int b=min<I>(N,I(m+1)*(m+1)-1);for(int p:P){if(I(p)*p>b)break;for(I x=max<I>(I(p)*p,cd(m+1,p)*p);x<=b;x+=p){bankmarks++;if(!owner[x])owner[x]=p;}}for(int x=m+1;x<=b;x++){bankvisits++;if(!owner[x]){owner[x]=x;P.push_back(x);}}m=b;} while(base<(int)P.size() && P[base]<=13){W*=P[base++];}wp.resize(W+1);for(int x=1;x<=W;x++){bool ok=true;for(int i=0;i<base;i++)if(x%P[i]==0){ok=false;break;}wp[x]=wp[x-1]+ok;}
 // All range-rank tables are on the generated source bank [1,N], never on the shell.
 int maxk=upper_bound(P.begin(),P.end(),isq(N))-P.begin(); int nb=N/bs+1; ranks.assign(maxk+1,vector<int>(nb+1));vector<int> hist(maxk+2);for(int block=0;block<nb;block++){fill(hist.begin(),hist.end(),0);for(int x=max(1,block*bs);x<=min(N,(block+1)*bs-1);x++){int k=lower_bound(P.begin(),P.begin()+maxk,owner[x])-P.begin();if(k>maxk)k=maxk;hist[k]++;}int accum=0;for(int k=maxk;k>=0;k--){accum+=hist[k];ranks[k][block+1]=ranks[k][block]+accum;}}
 }
 I pref(I x){return x/W*wp[W]+wp[x%W];}
 int kcut(I z){return upper_bound(P.begin(),P.end(),z)-P.begin();}
 I bankcount(I l,I h,int k){banklookup++;int cut=k?P[k-1]:1; if(k>=(int)ranks.size()){ // k beyond sqrt(bank): only unit and primes above cutoff.
   return (l<=1&&1<=h)+max<I>(0,upper_bound(P.begin(),P.end(),h)-lower_bound(P.begin(),P.end(),max<I>(l,cut+1)));
 }I r=0;while(l<=h&&l%bs){bankcells++;r+=owner[l++]>cut;}while(h>=l&&(h+1)%bs){bankcells++;r+=owner[h--]>cut;}if(l<=h){bankblocks++;r+=ranks[k][(h+1)/bs]-ranks[k][l/bs];}return r;}
 I rough(I l,I h,int k){roughcalls++;if(l>h||h<1)return 0;l=max<I>(1,l);if(h<=N)return bankcount(l,h,k);if(k<=base){if(k==base)return pref(h)-pref(l-1);I s=h-l+1; // small cut via exact finite subset recursion, at most 6 sources
  for(int i=0;i<k;i++){quotientvisits++;s-=rough(cd(l,P[i]),h/P[i],i);}return s;
 }
 I s=pref(h)-pref(l-1);if(!s)return 0;
 // Use an exact first-source quotient partition. Each child strictly decreases cutoff.
 for(int i=base;i<k&&P[i]<=h;i++){quotientvisits++;I p=P[i],lo=cd(l,p),hi=h/p;if(lo<=hi)s-=rough(lo,hi,i);}
 assert(s>=0);return s;
 }
 // sum over source primes p in [start,end) by equal clipped quotient endpoints.
 I group_sum(I l,I h,int start,int end,int hk,bool pairs){I sum=0;for(int i=start;i<end;){I p=P[i],a=cd(l,p),b=h/p;if(!b)break;I endp=h/b; if(a>1)endp=min(endp,(l-1)/(a-1)); // ceil(l/p)=floor((l-1)/p)+1
 int j=upper_bound(P.begin()+i,P.begin()+end,endp)-P.begin();assert(j>i);groups++;if(pairs)triple_groups++;else pairgroups++;if(a<=b)sum+=I(j-i)*rough(a,b,hk);i=j;}return sum;}
 // Low rows: Bonferroni even-degree lower bound on earlier-source union => degree-three upper composite charge.
 // q row's earlier-source contraction (the union is complete) matches #169.
 I row_cap(I l,I h,int qi,int hk){I b=rough(l,h,hk); if(!b)return 0;int cut=min(qi,kcut(isq(h)));if(cut<=hk)return b;I s1=group_sum(l,h,hk,cut,hk,false),s2=0;for(int i=hk;i<cut;i++){I p=P[i],a=cd(l,p),b2=h/p;if(a>b2||rough(a,b2,hk)==0)continue; s2+=group_sum(a,b2,i+1,cut,hk,true);}I cap=b-s1+s2;assert(cap>=0);return min(b,cap);}
 struct Row{int z;I supply,lowcap,midcap,highcap,floor;U calls,visits,lookups,cells,blocks,grp,pg,tg,rows;array<I,4> highrail{};array<I,4> highrowrail{};};
 Row run(int z){roughcalls=quotientvisits=banklookup=bankcells=bankblocks=groups=pairgroups=triple_groups=source_rows=0;I L=I(N)*N+1,H=I(N)*N+2*N;int hk=kcut(z);Row r{};r.z=z;r.supply=rough(L,H,hk);int cubic=icb(H);for(int qi=hk;qi<(int)P.size();qi++){I q=P[qi];I l=max(q,cd(L,q)),h=H/q;if(l>h)continue;source_rows++;if(q<=cubic){r.lowcap+=row_cap(l,h,qi,hk);}else{ // q^3>H, exact prime-cofactor row via #169 contraction, high macroblocks rail-split
 I n=rough(l,h,max(hk,min(qi,kcut(isq(h)))));if(q>N/6){r.highcap+=n;int rail=q%12==1?0:q%12==5?1:q%12==7?2:3;r.highrail[rail]+=n;r.highrowrail[rail]++;}else r.midcap+=n;}}
 r.floor=max<I>(0,r.supply-r.lowcap-r.midcap-r.highcap);r.calls=roughcalls;r.visits=quotientvisits;r.lookups=banklookup;r.cells=bankcells;r.blocks=bankblocks;r.grp=groups;r.pg=pairgroups;r.tg=triple_groups;r.rows=source_rows;return r;}
};
