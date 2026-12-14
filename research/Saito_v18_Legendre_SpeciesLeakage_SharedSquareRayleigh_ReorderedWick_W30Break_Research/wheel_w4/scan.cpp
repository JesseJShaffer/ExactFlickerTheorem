// Exact comparison of a shell's 90th percentile with its integer cube boundary.
// Distinct wheel-30 residue lanes are marked by integer prime progressions.
// A zero prime count for an empty composite population leaves the rank undefined.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
#include <omp.h>
using i64=int64_t;
using u64=uint64_t;
constexpr int rems[]={1,7,11,13,17,19,23,29};
#ifndef SAITO_BLOCK_BYTES
#define SAITO_BLOCK_BYTES 32768
#endif
constexpr int chunk=SAITO_BLOCK_BYTES;
constexpr int small=127;
struct Pattern{int period;std::vector<unsigned char> mask;};
std::vector<int> ps,rankp;std::vector<Pattern> patterns;
int bitof[30],rrank[30];
i64 rank30(i64 x){return 8*(x/30)+rrank[x%30];}
void init(int n){
 std::vector<bool> mark(n+1);rankp.resize(n+1);
 for(int p=2;p<=n;p++){
   if(!mark[p]){ps.push_back(p);if(p<=n/p)for(int k=p*p;k<=n;k+=p)mark[k]=true;}
   rankp[p]=ps.size();
 }
 int acc=0; for(int i=0;i<30;i++){for(int j=0;j<8;j++)if(rems[j]==i){bitof[i]=j;++acc;}rrank[i]=acc;}
 for(int i=3;i<(int)ps.size()&&ps[i]<=small;){
    int j=i,period=1;while(j<(int)ps.size()&&ps[j]<=small&&period<=220000/ps[j])period*=ps[j++];
    Pattern pat{period,std::vector<unsigned char>(period+chunk+8,255)};
    for(int pidx=i;pidx<j;pidx++){
       int p=ps[pidx];
       for(int r:rems) for(int m=p*r/30,b=bitof[p*r%30];m<period;m+=p)pat.mask[m]&=~(1u<<b);
    }
    for(size_t k=period;k<pat.mask.size();k++)pat.mask[k]=pat.mask[k-period];
    patterns.push_back(std::move(pat));i=j;
 }
}
static inline int pop(const unsigned char *bits,int a,int b){
 int c=0;while(a<b && a%64){c+=(bits[a/8]>>(a%8))&1;++a;}
 while(a+64<=b){u64 v;std::memcpy(&v,bits+a/8,8);c+=__builtin_popcountll(v);a+=64;}
 while(a<b){c+=(bits[a/8]>>(a%8))&1;++a;}return c;
}
struct Shell{int n,W,R,P,y;};
struct Next{int p;std::array<int,8> off;std::array<unsigned char,8> mask;};
i64 root3(i64 x){i64 lo=0,hi=1;while(hi*hi*hi<=x)hi*=2;while(hi-lo>1){auto m=(lo+hi)/2;if(m*m*m<=x)lo=m;else hi=m;}return lo;}
void strike(Next &e,unsigned char* bits,int len){
 for(int j=0;j<8;j++){
    int b=e.off[j],p=e.p;unsigned char mask=e.mask[j];
    for(;b<len;b+=p)bits[b]&=mask;
    e.off[j]=b-len;
 }
}
void stripe(int low,int high,std::vector<Shell>&out,int start){
 i64 bottom=i64(low)*low,top=i64(high+1)*(high+1)-1,base=bottom/30,limit=top/30+1;
 const int y=root3(top);
 std::vector<Next> next;
 bool preset=bottom>i64(small)*small && root3(bottom)>small;
 int medium=0;
 for(int p:ps){
    if(i64(p)*p>top)break;
    if(p<7 || (preset&&p<=small))continue;
    // Mark all multiples for rough counts except the prime p itself. The
    // smallest factor of a composite is always visited at or below its square root.
    i64 first=std::max(i64(p),(30*base+p-1)/p);
    Next e{p,{},{}};
    for(int j=0;j<8;j++){
       int r=rems[j];i64 k=first+(r-first%30+30)%30;
       e.off[j]=p*k/30-base;e.mask[j]=~(1u<<bitof[(p%30)*r%30]);
    }
    next.push_back(e);if(p<=y) medium=next.size();
 }
 std::vector<unsigned char> buf(chunk),rough(chunk);
 int n=low;
 for(i64 k=base;k<limit;k+=chunk){
    int len=std::min<i64>(chunk,limit-k);
    std::memset(buf.data(),255,len);
    if(preset) for(const auto& pat:patterns){
       auto a=&pat.mask[k%pat.period];for(int i=0;i<len;++i)buf[i]&=a[i];
    }
    for(int i=0;i<medium;i++)strike(next[i],buf.data(),len);
    std::memcpy(rough.data(),buf.data(),len);
    for(int i=medium;i<(int)next.size();i++)strike(next[i],buf.data(),len);
    i64 first=8*k,last=first+8*len;
    for(;n<=high;){
       i64 l=rank30(i64(n)*n),h=rank30(i64(n+1)*(n+1)-1);
       int a=std::max(first,l)-first,b=std::min(last,h)-first;
       if(b>a){out[n-start].P+=pop(buf.data(),a,b);out[n-start].R+=pop(rough.data(),a,b);}
       if(h>last)break;
       out[n-start].W=h-l;out[n-start].n=n;out[n-start].y=y;n++;
    }
 }
}
int main(int argc,char**argv){
 if(argc!=4)return 2;int lo=std::atoi(argv[1]),hi=std::atoi(argv[2]);
 if(lo<8||lo>hi||hi>4000000)return 2;
 init(std::max(hi+1,small));
 std::vector<std::pair<int,int>> pieces;
 for(int n=lo;n<=hi;){
    int end=std::min(n+191,hi);
    auto bank=[&](int m){return rankp[root3(i64(m+1)*(m+1)-1)];};
    while(end>n && bank(end)!=bank(n))--end;
    pieces.emplace_back(n,end);n=end+1;
 }
 std::vector<Shell> out(hi-lo+1);
 #pragma omp parallel for schedule(dynamic,1)
 for(size_t i=0;i<pieces.size();i++)stripe(pieces[i].first,pieces[i].second,out,lo);
 std::ofstream f(argv[3],std::ios::binary);
 for(const auto&s:out){
    int C=s.W-s.P; int above=s.R-s.P;
    if(!(s.n&&C>=0&&above>=0&&above<=C))return 3;
    int vals[3]={s.n,C,above}; f.write((char*)vals,12);
 }
 return 0;
}
