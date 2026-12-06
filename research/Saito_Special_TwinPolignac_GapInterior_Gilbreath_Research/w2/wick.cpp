// Lower Buchstab tree. Negative nodes may discard a positive child.
// The public input port supplies only residue sums of periods at most Q.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>
#include <gmpxx.h>
using I=long;
struct Values {
    std::array<I,2> signed_price{};
    std::array<mpz_class,2> centered{};
};
int inverse(int a,int p) {
    int u=a,v=p,x=1,y=0;
    while(v){int q=u/v;int r=u-q*v;u=v;v=r;int h=x-q*y;x=y;y=h;}
    return (x%p+p)%p;
}
struct Wick{
    I L,Q,d; std::vector<int> primes;
    mpz_class denominator=1;
    I queries=0,maximum_period=0,target_queries=0;
    Wick(I a,I q,I shift):L(a),Q(q),d(shift){
        for(int p=2;p<997;p++){bool prime=true;for(int f:primes){if(f*f>p)break;if(p%f==0){prime=false;break;}}
            if(prime){primes.push_back(p);denominator*=p;}}
    }
    static I progression(I start,I step,I count){return count*start+step*count*(count-1)/2;}
    std::array<I,2> read(I e,const std::vector<int>& residues){
        if(e>Q)throw std::runtime_error("divisor support");
        ++queries;maximum_period=std::max(maximum_period,e);
        std::array<I,2> out{};
        for(I r:residues){
            I u=(r-L)%e;if(u<=0)u+=e;
            I count=u>Q?0:1+(Q-u)/e;
            I left=u>Q/2?0:1+(Q/2-u)/e;
            out[0]+=count;
            out[1]+=2*progression(u,e,left)+(count-left)*Q-progression(u,e,count);
        }return out;
    }
    std::vector<int> lift(I e,const std::vector<int>&rs,int p){
        int inv=inverse(e%p,p); std::vector<int> out;
        for(int r:rs){
            int t=((-(r%p)*inv)%p+p)%p;out.push_back(r+e*t);
            if(d%p){int j=((-(int(d%p)+r%p)*inv)%p+p)%p;out.push_back(r+e*j);}
        }return out;
    }
    Values node(I e,int sign,int stop,const std::vector<int>&rs){
        auto h=read(e,rs);Values value;
        std::array<I,2> total{Q,(Q/2)*(Q/2)};
        for(int k=0;k<2;k++){
            value.signed_price[k]=sign*h[k];
            mpz_class main=(denominator/e)*total[k]*I(rs.size());
            mpz_class obs=denominator*h[k];
            value.centered[k]=sign*main-abs(obs-main);
        }
        for(int i=0;i<stop;i++){
            int p=primes[i];I ne=e*p;if(ne>Q)break;
            if(sign<0 && i && ne*primes[i-1]>Q)continue;
            auto child=node(ne,-sign,i,lift(e,rs,p));
            for(int k=0;k<2;k++){
                if(sign>0||child.signed_price[k]>0)value.signed_price[k]+=child.signed_price[k];
                if(sign>0||child.centered[k]>0)value.centered[k]+=child.centered[k];
            }
        }return value;
    }
    void run(){
        std::array<I,2> score{Q,Q/2*(Q/2)};
        std::array<mpz_class,2> center{denominator*score[0],denominator*score[1]};
        for(size_t i=0;i+1<primes.size();i++){
            int p=primes[i];auto v=node(p,-1,i,lift(1,{0},p));
            for(int k=0;k<2;k++){
                if(v.signed_price[k]>0||v.centered[k]>0)throw std::runtime_error("nonmonotone prefix");
                score[k]+=v.signed_price[k];center[k]+=v.centered[k];
            }
            std::cout<<L<<' '<<Q<<' '<<d<<' '<<p<<' '<<primes[i+1]-1;
            for(int k=0;k<2;k++){mpq_class x(center[k],denominator);x.canonicalize();std::cout<<' '<<score[k]<<' '<<x;}
            std::cout<<' '<<queries<<' '<<maximum_period<<' '<<target_queries<<'\n';
            if(score[0]<=0 && score[1]<=0 && center[0]<=0 && center[1]<=0)return;
        }
        throw std::runtime_error("extend prime search ceiling");
    }
};
int main(){for(I L:{1000000,100000000,1000000000})for(int exponent:{12,14,16,18,20})
    for(int d:{2,4,6,12,30,210})Wick(L,1L<<exponent,d).run();}
