#include <algorithm>
#include <vector>
#include <array>
#include <cmath>
#include <cstdint>
#include <cassert>
#include <omp.h>
using U=uint64_t;using Wide=__uint128_t;using Byte=uint8_t;
static std::vector<Byte> gaps;
static U prime_limit=0;
static void prepare(U S){
 if(prime_limit>=S)return;
 gaps.clear();U z=sqrt((long double)S)+1;std::vector<bool> used(z+1);std::vector<U> small;
 for(U p=3;p<=z;p+=2)if(!used[p]){small.push_back(p);for(U k=p*p;k<=z;k+=2*p)used[k]=true;}
 const U block=1<<20;U prev=1;
 for(U first=3;first<=S;first+=2*block){
  U n=std::min(block,(S-first)/2+1);std::vector<Byte> a(n);
  for(U p:small){if(p*p>first+2*(n-1))break;U q=std::max(p,(first+p-1)/p)|1;
   for(U i=(q*p-first)/2;i<n;i+=p)a[i]=1;}
  for(U i=0;i<n;i++)if(!a[i]){U val=first+2*i;U gap=(val-prev)/2;assert(gap<=255);gaps.push_back(gap);prev=val;}
 }
 prime_limit=S;
}
struct Cell{uint16_t pop=0;Byte last=0;};
extern "C" void full_shell(U S,U z,U c,const U* cuts,int stages,U width,U* global,U* costs,U* witness){
 prepare(S);
 const U anchors[5]={210,2310,4620,30030,60060};
 Wide start=Wide(S)*S+1;
 U origin[5];std::array<std::vector<Cell>,5> cells;
 for(int a=0;a<5;++a){origin[a]=((U)(start%anchors[a])-1)/2;cells[a].resize((S+origin[a]+width-1)/width);}
 const U chunk=U(1)<<29;int shards=(S+chunk-1)/chunk;
 std::vector<std::vector<U>> sums(shards,std::vector<U>(24+stages));
 std::vector<std::vector<int64_t>> left(shards,std::vector<int64_t>(stages,-1)),right=left,largest(shards,std::vector<int64_t>(stages,0));
 #pragma omp parallel for schedule(dynamic) num_threads(4)
 for(int t=0;t<shards;t++){
  U off=t*chunk,len=std::min(chunk,S-off);Wide low=start+2*off;std::vector<Byte> f(len);
  U p=1;int stage=0;auto &out=sums[t];
  for(Byte dg:gaps){
   p+=2*dg;if(p>S)break;
   U rem=(low>>64)?U(low%p):U(low)%p;U shift=rem?p-rem:0;if(shift&1)shift+=p;U j=shift/2;
   if(p<=z){for(;j<len;j+=p)f[j]=255;continue;}
   while(p>cuts[stage])++stage;
   Byte tag=stage+1,extra=p<=c?32:96;
   for(;j<len;j+=p){Byte v=f[j];if(v!=255){f[j]=v?v+extra:tag;}}
  }
  for(U j=0;j<len;j++){Byte v=f[j];if(v==255)continue;
   U i=j+off,tag=v%32;int a=0,b=0;
   if(v){int extra=v/32;a=extra%3+(cuts[tag-1]<=c);b=extra/3+(cuts[tag-1]>c);++out[24+tag-1];}
   else {if(!out[22])out[22]=2*i+1;++out[23];}
   assert(a<=2 && b<=2 && (1-a)*(1-b)==int(v==0));
   int64_t rank=out[0];
   int live_stages=v?int(tag)-1:stages;
   for(int j0=0;j0<live_stages;j0++){
    if(left[t][j0]<0)left[t][j0]=rank;
    else largest[t][j0]=std::max(largest[t][j0],rank-right[t][j0]);
    right[t][j0]=rank;
   }
   out[0]++;int ev[4]={a,b,a*b,int(a+b>0)};
   for(int h=0;h<4;h++){auto x=ev[h];out[1+h*4]+=x;out[2+h*4]+=x*x;out[3+h*4]=std::max(out[3+h*4],U(x));out[4+h*4]+=x>0;}
   f[j]=v?tag:stages+1;
  }
  for(int a=0;a<5;a++){
   for(U j=0;j<len;){
    U idx=off+j+origin[a],n=std::min(len-j,width-idx%width);uint16_t pop=0;Byte last=0;
    for(U k=j;k<j+n;k++)if(f[k]!=255){++pop;last=std::max(last,f[k]);}
    auto& cell=cells[a][idx/width];
    if(idx%width || n<width){
     #pragma omp critical
     {cell.pop+=pop;cell.last=std::max(last,cell.last);}
    }else{cell.pop=pop;cell.last=last;}
    j+=n;
   }
  }
 }
 for(auto& v:sums){
  if(v[22] && (!*witness || *witness>v[22]))*witness=v[22];
  for(int i=0;i<24+stages;i++){
   if(i==22)continue;
   if(i==3||i==7||i==11||i==15)global[i]=std::max(global[i],v[i]);else global[i]+=v[i];
  }
 }
 for(int a=0;a<5;a++){
  std::vector<int64_t> last(stages,-1);std::vector<U> gap(stages);
  U rank=0;
  for(auto cell:cells[a]){
   if(cell.pop)for(int j=0;j<std::min(stages,int(cell.last)-1);j++){
    gap[j]=std::max(gap[j],U(int64_t(rank+cell.pop-1)-last[j]));last[j]=rank;
   }
   rank+=cell.pop;
  }
  assert(rank==global[0]);
  for(int j=0;j<stages;j++)costs[a*stages+j]=std::max(gap[j],U(int64_t(rank)-last[j]));
 }
 for(int j=0;j<stages;j++){
  int64_t rank=0,last=-1,dist=0;
  for(int t=0;t<shards;t++){
   if(left[t][j]>=0){
    dist=std::max({dist,largest[t][j],rank+left[t][j]-last});
    last=rank+right[t][j];
   }
   rank+=sums[t][0];
  }
  costs[5*stages+j]=std::max(dist,rank-last);
 }
}

