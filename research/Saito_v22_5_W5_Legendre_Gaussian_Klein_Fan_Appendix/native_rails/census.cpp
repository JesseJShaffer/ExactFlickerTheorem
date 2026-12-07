#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using Z=uint64_t;
constexpr std::array<int,4> rail{1,5,7,11};
constexpr unsigned SQUARE=16,INERT=32,MINUS=64;
int rid(Z n){switch(n%12){case 1:return 0;case 5:return 1;case 7:return 2;case 11:return 3;}return -1;}
std::vector<unsigned> primes(unsigned n){std::vector<bool>s(n+1,true);std::vector<unsigned>q;for(unsigned p=2;p<=n;p++)if(s[p]){q.push_back(p);if(p<=n/p)for(unsigned i=p*p;i<=n;i+=p)s[i]=false;}return q;}
struct Slab {
    Z low,high;std::array<Z,4> base;std::array<std::vector<uint8_t>,4> bits;
    Slab(Z a,Z b,const std::vector<unsigned>& bank):low(a),high(b){
        for(int h : {0,3}){
            const Z start=a+(rail[h]+12-a%12)%12;base[h]=start;
            if(start>b)continue;
            auto &x=bits[h];x.resize((b-start)/12+1);
            for(Z p:bank){if(p<=3)continue;const Z psq=p*p;if(psq>b)break;
                const Z qmin=std::max(p,(start+p-1)/p);
                // Every unit is its own inverse modulo 12.
                const Z q=qmin+(12+(rail[h]*(p%12))%12-qmin%12)%12;
                for(Z k=(p*q-start)/12;k<x.size();k+=p){auto &v=x[k];v=(v+1)|((p%12==5||p%12==7)?INERT:0)|(p%12==11?MINUS:0);}
                const Z fmin=(start+psq-1)/psq,f=fmin+(12+rail[h]-fmin%12)%12;
                for(Z k=(psq*f-start)/12;k<x.size();k+=psq)x[k]|=SQUARE;
            }
        }
    }
    unsigned at(Z n,int h)const{assert(h>=0 && h<4 && n>=base[h]);const Z i=(n-base[h])/12;assert(i<bits[h].size());return bits[h][i];}
};
Z isq(Z n){if(!n)return 0;Z a=0,b=1;while(b<=n/b)b*=2;while(b-a>1){const Z m=(a+b)/2;if(m<=n/m)a=m;else b=m;}return a;}
void rows(unsigned N,const Slab& s){
 const Z L=Z(N)*N,U=L+2*N; // unique address and its offset mask by sheet
 std::array<std::vector<std::pair<Z,unsigned>>,2> reps;
 for(unsigned m:{2U,3U,4U}){
  const Z a=N+m,aa=a*a;
  for(unsigned h=0;h<2;h++){
   const Z lo=h?(aa+L)/3+1:(aa>U?(aa-U+2)/3:0),hi=h?(aa+U)/3:(aa-L-1)/3;
   const Z begin=lo?isq(lo-1)+1:1,end=isq(hi);
   for(Z k=begin;k<=end;k++){
    const Z n=h?3*k*k-aa:aa-3*k*k;assert(n>L&&n<=U);
    if(rid(n)<0 || std::gcd(a,k)!=1)continue;
    assert(n%12==(h?11:1));reps[h].emplace_back(n,m);
   }
  }
 }
 std::cout<<N;
 for(unsigned h=0;h<2;h++){
  auto& v=reps[h];std::sort(v.begin(),v.end());std::array<unsigned,12> hist{};
  std::array<unsigned,3> pairs{},raw_by_m{},prime_by_m{};unsigned rawprime=0,multidup=0,triplicate=0;
  for(size_t i=0;i<v.size();){const Z n=v[i].first;const unsigned code=s.at(n,h?3:0),r=code&15;assert(!(code&INERT)&&r<12);++hist[r];
   if(r==1 && !(code&SQUARE))++pairs[h?2:((code&MINUS)?1:0)];
   size_t j=i;for(;j<v.size()&&v[j].first==n;j++){++raw_by_m[v[j].second-2];if(!r)++prime_by_m[v[j].second-2];}
   if(!r)rawprime+=j-i;multidup+=j-i>1;triplicate+=j-i>2;i=j;
  }
  for(auto z:hist)std::cout<<' '<<z;for(auto z:pairs)std::cout<<' '<<z;
  std::cout<<' '<<v.size()<<' '<<rawprime<<' '<<multidup<<' '<<triplicate;
  for(auto z:raw_by_m)std::cout<<' '<<z;for(auto z:prime_by_m)std::cout<<' '<<z;
 }
 std::cout<<'\n';
}
int main(int argc,char**argv){if(argc!=3)return 2;const unsigned a=std::stoul(argv[1]),b=std::stoul(argv[2]);if(a<1||b<a||b>250000)return 2;auto ps=primes(b);
 for(unsigned n=a;n<=b;){const unsigned size=std::max(1U,std::min(1000U,4400000U/(n+1)));unsigned hi=std::min(b,n+size-1);
  Slab slab(Z(n)*n+1,Z(hi)*hi+2*hi,ps);for(unsigned t=n;t<=hi;t++)rows(t,slab);n=hi+1;}
}
