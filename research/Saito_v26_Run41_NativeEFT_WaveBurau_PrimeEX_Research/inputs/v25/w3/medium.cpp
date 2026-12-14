// The 30-wheel Block and small-prime bitplanes are inherited from Saito v24 W1 segments.cpp.
// Physical integer addresses. Each compressed byte represents one 30-aligned row.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iostream>
#include <numeric>
#include <vector>
#include <omp.h>
using U=uint64_t; using I=uint32_t; using B=uint8_t;
constexpr I res[8]={1,7,11,13,17,19,23,29};
constexpr I tiers[]={1,2,6,30,210,2310,30030,510510};
I masklt[31],mulbit[30];
std::vector<I> primes;
struct Period {std::vector<B> b;};
std::vector<Period> pre;
I root(U n){if(n==0)return 0;U x=U(1)<<((65-__builtin_clzll(n))/2);for(;;){U y=(x+n/x)/2;if(y>=x)return x;x=y;}}
void tables(I n) {
  for(I j=0;j<8;j++)mulbit[res[j]]=1<<j;
  for(I r=0;r<=30;r++)for(I j=0;j<8;j++)if(res[j]<r)masklt[r]|=1<<j;
  std::vector<bool>s(n+102,true);for(I i=2;i<=n+100;i++)if(s[i]){
    primes.push_back(i);if(i<=n/i)for(U k=U(i)*i;k<s.size();k+=i)s[k]=false;
    else if(U(i)*i<s.size())for(U k=U(i)*i;k<s.size();k+=i)s[k]=false;
  }
  for(auto g:std::vector<std::vector<I>>{{7,11,13},{17,19,23},{29,31,37},{41,43},{47,53},{59,61},{67,71},{73,79},{83,89},{97}}){
    I m=1;for(I p:g)m*=p;Period t;t.b.assign(m,255);
    for(I p:g)for(I i=0;i<m;i++)for(int j=0;j<8;j++)if((30*i+res[j])%p==0)t.b[i]&=B(~(1<<j));
    pre.push_back(std::move(t));
  }
}
struct Block{
  U origin;std::vector<B> a;
  Block(U l,U h):origin(l/30),a((h+29)/30-origin,255){
    bool first=true;
    for(auto &p:pre){
      I pos=origin%p.b.size(),i=0,m=p.b.size();
      while(i<a.size()){
        I n=std::min<size_t>(m-pos,a.size()-i);
        if(first)std::memcpy(a.data()+i,p.b.data()+pos,n);
        else for(I j=0;j<n;j++)a[i+j]&=p.b[pos+j];
        pos=0;i+=n;
      }
      first=false;
    }
    if(l<100){for(I p:primes){if(p>=100)break;if(p>=7 && p/30>=origin && p/30<origin+a.size())a[p/30-origin]|=mulbit[p%30];}}
  }
  void mark(I p) {
    U low=origin*30,first=std::max<U>(p,(low+p-1)/p),base=first-first%30;
    B* data=a.data();I len=a.size();
    for(I j=0;j<8;j++){
      U co=base+res[j];if(co<first)co+=30;
      U m=co*p;
      U start=m/30-origin;B mask=B(~mulbit[(p%30)*res[j]%30]);
      for(U i=start;i<len;i+=p)data[i]&=mask;
    }
  }
  I pop(I b,I e)const{
    I n=0;
    while(b+8<=e){U w;std::memcpy(&w,a.data()+b,8);n+=__builtin_popcountll(w);b+=8;}
    while(b<e)n+=__builtin_popcount(a[b++]);
    return n;
  }
  I range(I x,I y)const{
    I l=x/30,r=y/30,lr=x%30,rr=y%30;I lower=__builtin_popcount(a[l]&masklt[lr]);
    I upper=rr?__builtin_popcount(a[r]&masklt[rr]):0;
    return l==r?upper-lower:pop(l,r)-lower+upper;
  }
};
struct Query { I lo,hi,n,which,cap; };
int main(int argc,char**argv){
    if(argc!=4)return 2;
    I limit=std::stoul(argv[1]);assert(limit>=2 && limit<=1000000);
    std::ifstream in(argv[2],std::ios::binary);
    std::vector<std::array<I,5>> widths(limit+1),rough(limit+1);
    for(I n=2;n<=limit;++n){std::array<I,26> row;in.read((char*)row.data(),sizeof(row));assert(in && row[0]==n);
        std::copy_n(row.begin()+1,5,widths[n].begin());}
    tables(limit);
    #pragma omp parallel for num_threads(2) schedule(dynamic,1)
    for(I n0=2;n0<=limit;n0+=32){
        I n1=std::min(n0+31,limit);Block s(U(n0)*n0+1,U(n1+1)*(n1+1));U base=s.origin*30;
        std::vector<Query> queries;queries.reserve(160);
        for(I n=n0;n<=n1;++n)for(I f=0;f<5;++f){
            I w=widths[n][f];U wall=U(n)*n+1,C=U(n)*(n+1);
            U a=(f==4)?(wall+w-1)/w*w:((f==0)?std::max(wall,C-2*root(n)):C-w/2);
            assert(a>=wall && a+w<=U(n+1)*(n+1));
            queries.push_back({I(a-base),I(a+w-base),n,f,std::min(w,n)});
        }
        std::sort(queries.begin(),queries.end(),[](auto x,auto y){return x.cap<y.cap;});
        auto it=std::upper_bound(primes.begin(),primes.end(),97);
        for(auto c:queries){
            if(c.cap<97){
                I r=0;for(U x=base+c.lo;x<base+c.hi;++x){
                    bool clear=true;for(auto p:primes){if(p>c.cap)break;if(x%p==0){clear=false;break;}}
                    r+=clear;
                }rough[c.n][c.which]=r;continue;
            }
            while(it!=primes.end() && *it<=c.cap)s.mark(*it++);
            rough[c.n][c.which]=s.range(c.lo,c.hi);
        }
    }
    std::ofstream out(argv[3],std::ios::binary);out.write((char*)rough.data()+2*sizeof(rough[0]),(limit-1)*sizeof(rough[0]));assert(out);
}
