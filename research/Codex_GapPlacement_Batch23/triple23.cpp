// Enumerate only the repeated-source products p^2*q in the head-clear shell.
// The prime test is on a source cofactor q <= S, never on a destination n ~ S^2.
#include "sources.hpp"
#include <cstdlib>

static U exactroot(W n){
    U r=std::sqrt(static_cast<long double>(n));
    while(W(r+1)*(r+1)<=n)++r;
    while(W(r)*r>n)--r;
    return r;
}
int main(int argc,char**argv){
    if(argc!=2)return 2;
    U s=strtoull(argv[1],nullptr,10);
    if(s<2)return 2;
    const W low=W(s)*s+1+(s%2),high=W(s+1)*(s+1)-2+(s%2);
    U z=exactroot(s);
    const U cap=exactroot(high/(2*z+1));
    std::vector<U> short_primes;
    odd_sources(z,[&](U p){short_primes.push_back(p);});
    U mixed[3][2]{},pure[3][2]{};
    odd_sources(cap,[&](U p){
        if(p<=2*z)return;
        W square=W(p)*p;
        U q0=(low+square-1)/square, q1=high/square;
        for(U q=q0|1;q<=q1;q+=2){
            if(q<=2*z)continue;
            assert(q<=s);
            bool prime=true;
            for(U d:short_primes){
                if(d*d>q)break;
                if(q%d==0){prime=false;break;}
            }
            if(!prime)continue;
            W n=square*q;
            assert(n>=low&&n<=high&&n%p==0&&n%q==0);
            const int lane=(n%4==3);
            for(int j=0;j<3;++j)if(std::min(p,q)>((2u<<j)*z)){
                if(p==q)++pure[j][lane];else ++mixed[j][lane];
            }
        }
    });
    for(int j=0;j<3;++j)for(int l=0;l<2;++l)
        printf("%u %d %lu %lu\n",2u<<j,1+2*l,mixed[j][l],pure[j][l]);
}
