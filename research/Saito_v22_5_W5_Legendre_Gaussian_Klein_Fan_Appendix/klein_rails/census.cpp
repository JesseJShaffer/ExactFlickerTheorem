#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using u64=uint64_t;
constexpr std::array<int,5> depths{0,1,2,4,8};
constexpr int channels=18, ranks=13;
struct Slot {
    u64 rest;
    uint16_t pos=0,neg=0;
    uint8_t forms=0,rank=0,omega=0,c1=0,c2=0,factor_classes=0;
    bool square=false;
};
int klass(u64 p){
    if(p==2)return 0;if(p==3)return 1;if(p==5)return 2;
    switch(p%12){case 1:return 3;case 5:return 4;case 7:return 5;case 11:return 6;}
    abort();
}
struct Hist {
    std::array<u64,ranks> rank{};std::array<u64,49> omega2{},omega2_square{};
    std::array<u64,10> local{};
    void add(const Slot &s){
        assert(s.rank<ranks);++rank[s.rank];
        if(s.omega==2){auto k=7*std::min(s.c1,s.c2)+std::max(s.c1,s.c2);++omega2[k];omega2_square[k]+=s.square;}
    }
};
u64 isq(u64 n){if(!n)return 0;u64 lo=0,hi=1;while(hi<=n/hi)hi*=2;while(hi-lo>1){u64 m=(hi+lo)/2;if(m<=n/m)lo=m;else hi=m;}return lo;}
std::vector<unsigned> primes(int n){std::vector<bool>s(n+1,true);std::vector<unsigned>p;for(int i=2;i<=n;i++)if(s[i]){p.push_back(i);if(i<=n/i)for(int k=i*i;k<=n;k+=i)s[k]=false;}return p;}
using HistRows=std::array<std::array<Hist,4>,channels>;
int idx12(u64 n){switch(n%12){case 1:return 0;case 5:return 1;case 7:return 2;case 11:return 3;}abort();}
void shell(int N,std::vector<unsigned> const &ps,HistRows &acc){
    u64 L=u64(N)*N,U=L+2*N;
    for(u64 residue:{1ULL,5ULL}){
        u64 base=L+1+(residue+6-(L+1)%6)%6,sz=base>U?0:(U-base)/6+1;
        std::vector<Slot> cells(sz);for(u64 i=0;i<sz;i++)cells[i].rest=base+6*i;
        auto touch=[&](u64 value,int form,int j){if(value%6!=residue)return;const u64 i=(value-base)/6;assert(value>L&&value<=U&&i<sz);auto &s=cells[i];if(form<=1)s.forms|=1<<form;else if(form==2)s.pos|=1<<j;else s.neg|=1<<j;};
        for(u64 d:{1ULL,3ULL})for(u64 k=1;k*k<=(U-L)/d;k++)if(std::gcd<u64>(N,k)==1)touch(L+d*k*k,d==1?0:1,0);
        for(int j=0;j<=8;j++){
            u64 a=N+j,aa=a*a;
            if(aa>L){u64 lo=aa>U?(aa-U+2)/3:0,hi=(aa-L-1)/3;
                for(u64 k=std::max<u64>(1,isq(lo?lo-1:0)+1);k<=isq(hi);k++)if(std::gcd(a,k)==1)touch(aa-3*k*k,2,j);}
            u64 lo=(aa+L)/3+1,hi=(aa+U)/3;
            for(u64 k=isq(lo-1)+1;k<=isq(hi);k++)if(std::gcd(a,k)==1)touch(3*k*k-aa,3,j);
        }
        for(u64 p:ps){if(p<=3)continue;if(p>U/p)break;
            u64 n=(base+p-1)/p*p;while(n%6!=residue)n+=p;
            const unsigned c=klass(p);
            for(;n<=U;n+=6*p){auto &s=cells[(n-base)/6];int exp=0;do{s.rest/=p;++exp;}while(s.rest%p==0);
                if(s.omega==0)s.c1=c;if(s.omega==1||exp>=2)s.c2=c;s.factor_classes|=1U<<c;s.omega+=exp;s.square|=(exp==2);s.rank+=p<=n/p;}}
        for(u64 i=0;i<sz;i++){
            const u64 n=base+6*i;auto &s=cells[i];if(s.rest>1){const auto c=klass(s.rest);s.factor_classes|=1U<<c;if(s.omega==0)s.c1=c;else if(s.omega==1)s.c2=c;s.omega++;s.rank+=s.rest<=n/s.rest;}
            assert((s.rank==0)==(s.omega==1));int r=idx12(n);acc[0][r].add(s);
            if(s.forms&1){assert(!(s.factor_classes&~28U));acc[1][r].add(s);}
            if(s.forms&2){assert(!(s.factor_classes&~40U));acc[2][r].add(s);}
            if(s.pos||s.neg)assert(!(s.factor_classes&~72U));
            if(s.pos||s.neg)for(size_t z=0;z<depths.size();z++){
                unsigned f=(1U<<(depths[z]+1))-1;bool pp=s.pos&f,nn=s.neg&f;
                if(pp)acc[3+3*z][r].add(s);if(nn)acc[4+3*z][r].add(s);if(pp||nn)acc[5+3*z][r].add(s);}
        }
    }
}
int64_t choose(int n,int k){if(k>n)return 0;int64_t v=1;for(int j=1;j<=k;j++)v=v*(n-j+1)/j;return v;}
using Values=std::array<std::array<int64_t,ranks>,3>;
Values valuations(){Values vals{};for(int d:{5,6,7})for(int r=0;r<ranks;r++){
 int64_t T=d*(d+1)/2;for(int k=0;k<=d;k++)vals[d-5][r]+=(k%2?-1:1)*choose(r,k)*(k<d-1?T:k==d-1?T-1:T-d);}
 return vals;}
void merge(HistRows &acc,const HistRows &one,const Values &vs){
 for(int c=0;c<channels;c++)for(int r=0;r<4;r++){
  auto &out=acc[c][r];const auto &f=one[c][r];int64_t slots=0,p=f.rank[0];
  for(int k=0;k<ranks;k++){out.rank[k]+=f.rank[k];slots+=f.rank[k];}
  for(int i=0;i<49;i++){out.omega2[i]+=f.omega2[i];out.omega2_square[i]+=f.omega2_square[i];}
  out.local[3]+=p>0;
  for(int d:{5,6,7}){
   int64_t sum=0;int den=d*(d+1)/2;for(int k=0;k<ranks;k++)sum+=vs[d-5][k]*int64_t(f.rank[k]);
   int64_t bound=d%2?std::max<int64_t>(0,(sum+den-1)/den):std::min(slots,sum/den);
   assert(d%2?bound<=p:bound>=p);out.local[d-5]+=bound;out.local[4+d-5]+=bound>0;out.local[7+d-5]+=bound==p;
  }
 }
}
int main(int argc,char**argv){if(argc!=3)return 2;int lo=std::atoi(argv[1]),hi=std::atoi(argv[2]);if(lo<1||hi<lo)return 2;
    auto p=primes(hi);HistRows acc{};auto vs=valuations();for(int n=lo;n<=hi;n++){HistRows one{};shell(n,p,one);merge(acc,one,vs);}
    for(int t=0;t<channels;t++)for(int r=0;r<4;r++){std::cout<<lo<<' '<<hi<<' '<<t<<' '<<r;auto &x=acc[t][r];for(auto v:x.rank)std::cout<<' '<<v;for(auto v:x.omega2)std::cout<<' '<<v;for(auto v:x.omega2_square)std::cout<<' '<<v;for(auto v:x.local)std::cout<<' '<<v;std::cout<<'\n';}
}
