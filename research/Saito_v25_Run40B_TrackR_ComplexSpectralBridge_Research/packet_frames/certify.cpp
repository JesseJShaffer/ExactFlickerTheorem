// The integer sign test is Sylvester elimination, using the Toeplitz reversal sectors.
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using Integer = mpz_class;
struct Interval { Integer lower, upper; };
using Lags = std::array<Interval,64>;
using Matrix = std::vector<std::vector<Integer>>;
constexpr long grid = 1L << 20;

Interval add(const Interval &a, const Interval &b) {
    return {a.lower+b.lower, a.upper+b.upper};
}
Interval times(const Interval &a, long k) {
    if (k<0) return {k*a.upper,k*a.lower};
    return {k*a.lower,k*a.upper};
}
bool positive_definite(Matrix a) {
    Integer previous=1;
    for (size_t k=0;k<a.size();k++) {
        Integer pivot=a[k][k];
        if (pivot<=0) return false;
        for (size_t i=k+1;i<a.size();i++) {
            for (size_t j=i;j<a.size();j++) {
                Integer next=pivot*a[i][j]-a[k][i]*a[k][j];
                mpz_divexact(a[i][j].get_mpz_t(),next.get_mpz_t(),previous.get_mpz_t());
            }
        }
        previous=pivot;
    }
    return true;
}
bool sign_test(const Lags &D, long d, const Lags &R, long r, int n, int side) {
    Lags lags;
    for(int j=0;j<n;j++) lags[j]=add(times(D[j],d),times(R[j],r));
    int m=n/2;
    for(int sector: {-1,1}) {
        Matrix a(m,std::vector<Integer>(m));
        for(int i=0;i<m;i++) {
            Integer error=0;
            for(int j=0;j<m;j++) {
                auto e=add(lags[std::abs(i-j)],times(lags[n-1-i-j],sector));
                a[i][j]=e.lower+e.upper;
                error+=e.upper-e.lower;
            }
            a[i][i]+=side*error;
        }
        if(!positive_definite(a)) return false;
    }
    return true;
}
int status(const Lags &D,long d,const Lags &R,long r,int n) {
    if(sign_test(D,d,R,r,n,-1)) return 1;
    if(!sign_test(D,d,R,r,n,1)) return -1;
    return 0;
}
long edge(const Lags &D,const Lags &R,int sign,int n,int side) {
    long lo=-grid, hi=grid;
    auto test=[&](long t){return sign_test(D,-t,R,sign*grid,n,side);};
    while(!test(lo)){lo*=2;if(lo < -(1L<<42)) throw std::runtime_error("endpoint search");}
    while(test(hi)){hi*=2;if(hi > (1L<<42)) throw std::runtime_error("endpoint search");}
    while(hi-lo>1){long mid=lo+(hi-lo)/2;if(test(mid))lo=mid;else hi=mid;}
    return side<0?lo:hi;
}
int main() {
    Lags D,R;
    for(auto *row:{&D,&R}) for(auto &v:*row) {
        if(!(std::cin>>v.lower>>v.upper) || v.upper<v.lower) return 2;
    }
    for (int n:{4,8,12,16,24,32,48,64}) {
        int d=status(D,1,R,0,n);
        std::cout<<n<<" "<<d<<" "<<status(D,1,R,1,n)<<" "<<status(D,1,R,-1,n);
        if(d==1){
            bool zero=true;
            for(int i=0;i<n;i++)zero &= R[i].lower==0 && R[i].upper==0;
            for(int s:{1,-1}) for(int side:{-1,1})
                std::cout<<" "<<(zero?0:edge(D,R,s,n,side));
        }
        std::cout<<"\n";
    }
}
