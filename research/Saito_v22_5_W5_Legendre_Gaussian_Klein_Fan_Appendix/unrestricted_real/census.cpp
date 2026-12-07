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
        for(int h=0;h<4;h++){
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
void rows(unsigned N,const Slab& s){
    const Z L=Z(N)*N,U=L+2*N;std::array<std::array<unsigned,12>,2> ranks{};
    std::array<unsigned,3> pairs{};std::array<unsigned,8> pmask{},omask{};
    for(int sheet=0;sheet<2;sheet++){
        const int h=sheet?3:0;Z a=L+1+(rail[h]+12-(L+1)%12)%12;
        if(a>U)continue;
        for(Z i=(a-s.base[h])/12,end=i+(U-a)/12+1;i<end;i++){
            unsigned v=s.bits[h][i];if(v&INERT)continue;
            const unsigned rank=v&15;assert(rank<12);++ranks[sheet][rank];
            if(!rank)++pmask[4];
            if(rank==1 && !(v&SQUARE)){++omask[4];++pairs[sheet?2:((v&MINUS)?1:0)];}
        }
    }
    for(unsigned d:{1U,3U}){
        const unsigned tag=d==1?1:2;
        for(Z k=1;d*k*k<=2*N;k++){
            if(std::gcd<Z>(N,k)!=1)continue;
            Z n=L+d*k*k;int h=rid(n);if(h<0)continue;
            const unsigned v=s.at(n,h),r=v&15;
            const bool real=(h==0||h==3)&&!(v&INERT);
            if(r==0 && n>5){if(real){assert(pmask[4]);--pmask[4];}++pmask[tag|(real?4:0)];}
            if(r==1 && !(v&SQUARE)){if(real){assert(omask[4]);--omask[4];}++omask[tag|(real?4:0)];}
        }
    }
    std::cout<<N;for(auto &r:ranks)for(unsigned c:r)std::cout<<' '<<c;
    for(auto a:{pmask,omask})for(unsigned c:a)std::cout<<' '<<c;
    for(auto c:pairs)std::cout<<' '<<c;std::cout<<'\n';
}
int main(int argc,char**argv){if(argc!=3)return 2;const unsigned a=std::stoul(argv[1]),b=std::stoul(argv[2]);if(a<1||b<a||b>250000)return 2;auto ps=primes(b);
    for(unsigned n=a;n<=b;){const unsigned size=std::max(1U,std::min(1000U,4400000U/(n+1)));unsigned hi=std::min(b,n+size-1);
        Slab slab(Z(n)*n+1,Z(hi)*hi+2*hi,ps);for(unsigned t=n;t<=hi;t++)rows(t,slab);n=hi+1;}
}
