// Charge the unique visible tail hit if its cofactor survives an independent fixed head.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <vector>
#include <omp.h>
using U=uint64_t;using I=uint32_t;using B=uint8_t;using Z=unsigned __int128;
struct Source{I p;U inverse;};
struct Costs{std::array<I,12> item{};};
constexpr I tiers[]={1,2,6,30,210,2310,30030,510510},heads[]={1,2,3,5,7,11,13,17};
I root(U q){I lo=0,hi=2000001;while(hi-lo>1){I m=(hi+lo)/2;if(U(m)*m<=q)lo=m;else hi=m;}return lo;}
int main(int ac,char**av){
 if(ac!=5)return 2;bool prim=std::string(av[4])=="prim";I limit=std::stoul(av[1]);I threads=std::stoul(av[3]);if(limit>1000000||limit<2)return 2;
 // For 0<=x<=(limit+1)^2 and q<=limit, x*q<2^64. If I=ceil(2^64/q),
 // x*I/2^64 differs above x/q by less than x/2^64 < 1/q. The next
 // integer above a nonintegral x/q is at least 1/q away; integral x/q is safe too.
 assert(Z(limit+1)*(limit+1)*limit<(Z(1)<<64));
 std::vector<B> composite(limit+1000);std::vector<Source> src;std::vector<I> ps;
 for(I p=2;p<composite.size();p++)if(!composite[p]){ps.push_back(p);if(p<=limit)src.push_back({p,std::numeric_limits<U>::max()/p+1});if(U(p)*p<composite.size())for(I m=p*p;m<composite.size();m+=p)composite[m]=1;}
 // (N+1)^2/(4 floor(sqrt(N))+1) <= (Nmax+1)^2 on its final sqrt band. Across
 // a jump of floor(sqrt(N)) the ratio falls briefly; include maximum of all band endpoints.
 U top=21*U(limit+1);
 for(I t=1;t<=root(limit);t++){
    U n=std::min<U>(limit,U(t+1)*(t+1)-1);top=std::max(top,(n+1)*(n+1)/(4*t+1)+2);
 }
 std::array<B,30> ix{},direct{};
 I t=0;for(I j=0;j<30;j++){
  if(j%2==0)direct[j]=1;else if(j%3==0)direct[j]=2;else if(j%5==0)direct[j]=3;else ix[j]=t++;
 }
 assert(t==8);std::vector<B> code((top/30+1)*8,255);
 for(I id=3;id<ps.size()&&ps[id]<=997;id++){
    I p=ps[id];for(I r=0;r<30;r++)if(!direct[r]){
      U x=U(p)*r;I j=ix[x%30];for(U k=x/30*8+j;k<code.size();k+=U(p)*8)if(code[k]==255)code[k]=id+1;
    }
 }
 std::vector<Costs> out(limit+1);constexpr I regs=256;
 #pragma omp parallel for num_threads(threads) schedule(dynamic,256)
 for(I n=2;n<=limit;n++){
    I h=2*root(n);U C=U(n)*(n+1);
    U wall=U(n)*n+1,a=std::max(wall,C-h),b=std::min(U(n+1)*(n+1),C+h+1);
    I wi=std::upper_bound(std::begin(tiers),std::end(tiers),n)-std::begin(tiers)-1;
    if(prim){I W=tiers[wi];a=(wall+W-1)/W*W;b=a+W;}
    I L=b-a;
    I last=std::upper_bound(ps.begin(),ps.end(),n)-ps.begin(),first=std::upper_bound(ps.begin(),ps.end(),std::min(n,L))-ps.begin(),cnt=last-first;auto&o=out[n].item;o[0]=cnt;
    std::array<I,regs> freq{},suffix{},skip{};
    auto place=[&](I i){
      I q=src[i].p;U u=(Z(a-1)*src[i].inverse>>64)+1;
      if(u*q>=b)return;
      assert(u<=top && (u-1)*q<a && a<=u*q);
      I r=u%30,v=direct[r];if(!v)v=code[u/30*8+ix[r]];
      ++freq[v];
    };
    const I held=std::min(16u,cnt),boundary=last-held;
    for(I i=first;i<boundary;i++)place(i);
    I blinded=held;
    for(I j=regs-1;j>0;j--){blinded+=freq[j];skip[j-1]=blinded;}
    // Only the separate all-phases variant can now access the held suffix.
    for(I i=boundary;i<last;i++)place(i);
    I hist=0;
    for(I j=regs-1;j>0;j--){hist+=freq[j];suffix[j-1]=hist;}
    I head=heads[wi];
    I gates[]={head,31,61,97,251,997};o[1]=hist;
    for(I j=0;j<6;j++){I idx=std::upper_bound(ps.begin(),ps.end(),std::min(L,gates[j]))-ps.begin();
      o[2+j]=suffix[idx];if(j>=2)o[8+j-2]=skip[idx];
    }
 }
 std::ofstream f(av[2],std::ios::binary);for(I n=2;n<=limit;n++)f.write((char*)&out[n],sizeof(Costs));assert(f);
}
