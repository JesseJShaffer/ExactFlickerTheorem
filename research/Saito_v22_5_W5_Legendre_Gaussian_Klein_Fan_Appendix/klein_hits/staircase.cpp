#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using Nat = std::uint64_t;
int main() {
    constexpr Nat limit=250000;
    std::vector<bool> composite(limit+2);
    std::vector<Nat> primes;
    for (Nat p=2;p<=limit+1;++p) {
        if(composite[p])continue;
        primes.push_back(p);
        if(p<=(limit+1)/p)
            for(Nat t=p*p;t<=limit+1;t+=p)composite[t]=true;
    }
    std::cout<<"N,q,rail\n";
    for(Nat n:primes){
        if(n>limit)break;
        const Nat a=n*n, b=(n+1)*(n+1);
        Nat q=a+1;
        for(;q<b;++q) {
            bool prime=true;
            for(Nat p:primes) {
                if(p*p>q)break;
                if(q%p==0 && q!=p){prime=false;break;}
            }
            if(prime)break;
        }
        if(q==b)throw std::runtime_error("no witness in strict shell; search beyond cutoff required");
        // Independently sieve the entire local interval from n*n+1 through q.
        std::vector<bool> sieve(q-a);
        for(Nat p:primes) {
            if(p*p>q)break;
            Nat first=a+1+(p-(a+1)%p)%p;
            if(first<p*p)first=p*p;
            for(Nat t=first;t<=q;t+=p)sieve[t-a-1]=true;
        }
        Nat i=0;while(i<sieve.size() && sieve[i])++i;
        if(i+1!=sieve.size())throw std::logic_error("least-prime independent check failed");
        std::cout<<n<<","<<q<<","<<(q<=5?0:q%12)<<"\n";
    }
}
