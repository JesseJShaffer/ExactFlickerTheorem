#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <vector>
using U=uint64_t;
using Wide=__uint128_t;
static std::vector<unsigned char> steps;
static U prepared=0;
static void sources(U s){
 if(prepared>=s)return;
 steps.clear();
 U z=std::sqrt((long double)s)+1, prev=1;
 std::vector<unsigned char> mark(z+1);
 std::vector<U> small;
 for(U p=3;p<=z;p+=2)if(!mark[p]){
   small.push_back(p);for(U v=p*p;v<=z;v+=2*p)mark[v]=1;
 }
 const U block=1<<20;
 for(U x=3;x<=s;x+=2*block){
   U n=std::min(block,(s-x)/2+1);
   std::vector<unsigned char> used(n);
   for(auto p:small){
    if(p*p>x+2*(n-1))break;
    U q=std::max(p,(x+p-1)/p)|1;
    for(U i=(q*p-x)/2;i<n;i+=p)used[i]=1;
   }
   for(U i=0;i<n;i++)if(!used[i]){
    U v=x+2*i;assert((v-prev)/2<=255);steps.push_back((v-prev)/2);prev=v;
   }
 }
 prepared=s;
}
static U first_hit(Wide x,U p){
 U r=x%p, diff=r?p-r:0;
 return (diff+(diff%2)*p)/2;
}
// Predict on frozen prefixes using only a head screen and marginal quotient placements.
// No array records destination tail multiplicities in this function.
static void predict(U s,U z,U c,Wide x,U* out){
 const U n=1155;
 std::vector<unsigned char> head(n,1);
 U p=1;
 for(auto dg:steps){p+=2*dg;if(p>z)break;
   for(U j=first_hit(x,p);j<n;j+=p)head[j]=0;
 }
 for(U i=0;i<n;i++)if(head[i]){
   for(int t=0;t<3;t++)if(i<(t==0?105:t==1?420:1155))out[3*t]++;
   out[11+3*((U(x%30)+2*i)/30)]++;
 }
 p=1;
 for(auto dg:steps){p+=2*dg;if(p>s)break;if(p<=z)continue;
   U j=first_hit(x,p);
   if(j<s)out[9+(p>c)]+=1+(s-1-j)/p;
   for(;j<n;j+=p)if(head[j]){
     for(int t=0;t<3;t++)if(j<(t==0?105:t==1?420:1155))out[3*t+1+(p>c)]++;
     out[11+3*((U(x%30)+2*j)/30)+1+(p>c)]++;
   }
 }
}
extern "C" void shell(U s,U z,U c,U* out,U* pred){
 sources(s);Wide x=Wide(s)*s+1;assert((s%2)==0);
 predict(s,z,c,x,pred);
 // 64 physical bins, 2 physical lanes, prime or owner/cofactor lane (2 x 2).
 const U block=1ul<<27;
 #pragma omp parallel for schedule(dynamic) num_threads(4)
 for(U off=0;off<s;off+=block){
   U n=std::min(s-off,block);Wide lo=x+2*off;
   std::vector<unsigned char> owner(n,0);
   U p=1;
   for(auto dg:steps){p+=2*dg;if(p>s)break;
      U j=first_hit(lo,p); U k4=(j<n)?U(((lo+2*j)/p)%4):1;
      unsigned char tag=1+2*(p%4==3)+(k4==3);
      for(;j<n;j+=p,tag=1+((tag-1)^1))if(!owner[j])owner[j]=tag;
      // At each hit the cofactor grows by two, reversing its chiral lane.
   }
   U local[64*2*5]={};
   for(U j=0;j<n;j++){
      U i=j+off, lane=i%2, tag=owner[j];
      assert(!tag || lane==(((tag-1)/2)^((tag-1)%2)));
      local[((i*64/s)*2+lane)*5+tag]++;
   }
   #pragma omp critical
   for(int j=0;j<64*2*5;j++)out[j]+=local[j];
 }
}
