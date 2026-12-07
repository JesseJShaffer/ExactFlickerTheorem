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
struct Area{U lo,hi;I family,wave;}; // Half-open.
struct Row{std::array<I,12> count{},rough{},wave{};};
struct Budget{I rough,cut,remaining,ordinal;};
struct Query{I lo,hi,n,fam,k,cap,r;}; // offsets relative to 30*origin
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
struct Data{I nmax;std::vector<uint16_t> H;std::vector<Row> row;std::vector<std::array<Budget,12>> budget;std::vector<I> pis;bool before=false;
 void run(I start,I end) {
   U L=U(start)*start+1,Uend=U(end+1)*(end+1);
   Block s(L,Uend);U base=s.origin*30;std::vector<Query> qs;
   for(I n=start;n<=end;n++){
     U bottom=U(n)*n+1,top=U(n+1)*(n+1),C=U(n)*(n+1);
     I ix=std::upper_bound(std::begin(tiers),std::end(tiers),n)-std::begin(tiers)-1;
     I W=tiers[ix],sub=tiers[ix-1],sr=root(n);
     auto area=[&](U low,U high,I fam,I k=0){
       low=std::max(low,bottom);high=std::min(high,top);assert(low<high);
       I cap=std::min<U>(n,high-low);
       // If all source primes would be exposed, leave the top half unpriced.
       constexpr I heads[8]={1,2,3,5,7,11,13,17};
       if(before && pis[cap]==pis[n])cap=std::max(n/2,heads[ix-(fam==7 || fam==8)]);
       qs.push_back({I(low-base),I(high-base),n,fam,k,cap,0});
     };
     area(bottom,top,0);
     area(C-2*sr,C+2*sr+1,1);area(C>=4*sr?C-4*sr:0,C+4*sr+1,2);
     area(bottom,bottom+4*sr,3);
     U clen=std::min(top,C+2*sr+1)-std::max(bottom,C-2*sr);
     area(bottom,bottom+clen,4);
     for(I t=0;t<2;t++){
       I w=t?sub:W; U k0=(bottom+w-1)/w,k1=top/w;
       for(U k=k0;k<k1;k++)area(k*w,(k+1)*w,5+2*t+(k>k0),k-k0);
     }
     U anchor=(C/W)*W;
     if(C-anchor>anchor+W-C)anchor+=W;
     assert(anchor>=bottom && anchor<top);
     I hw[3]={2*sr,H[n],W/2};
     for(I j=0;j<3;j++)area(anchor>=hw[j]?anchor-hw[j]:0,anchor+hw[j]+1,9+j);
   }
   std::vector<I> order(qs.size());std::iota(order.begin(),order.end(),0);
   std::stable_sort(order.begin(),order.end(),[&](I i,I j){return qs[i].cap<qs[j].cap;});
   auto it=std::upper_bound(primes.begin(),primes.end(),97);
   for(I id:order){auto &q=qs[id];
     while(it!=primes.end() && *it<=q.cap)s.mark(*it++);
     if(q.cap>=97)q.r=s.range(q.lo,q.hi);
     else {
       I c=0;
       for(U x=base+q.lo;x<base+q.hi;x++){
         bool live=true;
         for(I p:primes){if(p>q.cap || U(p)*p>x)break;if(x%p==0){live=false;break;}}
         c+=live;
       }
       q.r=c;
     }
   }
   if(before) {
     for(const Query&q:qs){
       I width=q.hi-q.lo,cap=q.cap,remaining=0;
       if(width<=cap)remaining=pis[q.n]-pis[cap];
       else{
         I lo=cap+1;
         while(lo<=q.n){
           I mult=(width-1)/lo,hi=mult?std::min(q.n,(width-1)/mult):q.n;
           remaining+=(mult+1)*(pis[hi]-pis[lo-1]);lo=hi+1;
         }
       }
       Budget b={q.r,cap,remaining,q.k};auto&r=budget[q.n];I f=q.fam;
       if(f==5||f==7){r[f]=b;r[f+1]=b;}
       else if(f==6||f==8){if(int64_t(b.rough)-b.remaining>int64_t(r[f].rough)-r[f].remaining)r[f]=b;}
       else r[f]=b;
     }
     return;
   }
   while(it!=primes.end() && *it<=end)s.mark(*it++);
   for(auto &q:qs){
     I v=s.range(q.lo,q.hi);
     // 2,3,5 live outside the 30 skeleton. Of these, only 5 is in shells N>=2.
     if(base+q.lo<=5 && 5<base+q.hi)++v;
     auto &r=row[q.n];I f=q.fam;
     auto save=[&](I g){r.count[g]=v;r.rough[g]=q.r;r.wave[g]=q.k;};
     if(f==5||f==7){save(f);save(f+1);}
     else if(f==6||f==8){if(v>r.count[f])save(f);}
     else save(f);
   }
 }
};
int main(int ac,char**av){
 if(ac!=5 && ac!=6)return 1;I lim=std::stoul(av[1]);Data d;d.nmax=lim;d.H.resize(lim+1);d.before=ac==6 && std::string(av[5])=="forecast";if(d.before)d.budget.resize(lim+1);else d.row.resize(lim+1);
 std::ifstream hf(av[2],std::ios::binary);hf.read((char*)d.H.data(),2*(lim+1));assert(hf.gcount()==2*(lim+1));
 tables(lim);d.pis.resize(lim+1);for(I p:primes){if(p>lim)break;d.pis[p]=1;}std::partial_sum(d.pis.begin(),d.pis.end(),d.pis.begin());int jobs=std::stoi(av[4]);
 // Each worker's block is contained in 32 consecutive open shells and their square walls.
 #pragma omp parallel for num_threads(jobs) schedule(dynamic,1)
 for(I n=2;n<=lim;n+=32)d.run(n,std::min<I>(lim,n+31));
 std::ofstream fp(av[3],std::ios::binary);for(I n=2;n<=lim;n++){if(d.before)fp.write((char*)&d.budget[n],sizeof(d.budget[n]));else fp.write((char*)&d.row[n],sizeof(Row));}assert(fp);
}
