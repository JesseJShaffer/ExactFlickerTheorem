// Integer prime counts on the quotient lattice of an input endpoint.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <vector>
using U = std::uint64_t;

U integer_root(U x) {
    U a = 0, b = U(1) << 32;
    while (b-a > 1) {
        U m = a+(b-a)/2;
        if (m <= x/m) a=m; else b=m;
    }
    return a;
}
class PrimePrefix {
    U x, root;
    std::vector<U> small, large;
public:
    explicit PrimePrefix(U endpoint):x(endpoint),root(integer_root(x)),small(root+1),large(root+1) {
        for (U i=1;i<=root;++i) {
            small[i]=i-1;
            large[i]=x/i-1;
        }
        for (U p=2;p<=root;++p) {
            if (small[p]==small[p-1]) continue;
            const U prior=small[p-1], square=p*p, stop=std::min(root,x/square);
            U j=1;
            for (;j<=stop && j<=root/p;++j) large[j]-=large[j*p]-prior;
            for (;j<=stop;++j) large[j]-=small[(x/j)/p]-prior;
            for (U v=root;v>=square;--v) small[v]-=small[v/p]-prior;
        }
    }
    U at_divisor(U j) const { return j<=root ? large[j] : small[x/j]; }
};
int main(int argc,char** argv) {
    if (argc!=3) return 2;
    const U n=std::stoull(argv[1]), cutoff=std::stoull(argv[2]);
    if (n<2 || n>4294967295ULL || cutoff==0 || cutoff==std::numeric_limits<U>::max()) return 2;
    const U l=n*n,m=l+n,u=m+n,stop=u/(cutoff+1);
    PrimePrefix lower(l),middle(m),upper(u),threshold(cutoff);
    const U t=threshold.at_divisor(1);
    for (U j=2;j<=stop;++j) {
        U a=std::max(t,lower.at_divisor(j)),b=std::max(t,middle.at_divisor(j)),c=upper.at_divisor(j);
        if (c<a || b<a || c<b) throw std::runtime_error("Inconsistent prime prefix");
        if (c>a) std::cout<<j<<' '<<b-a<<' '<<c-b<<'\n';
    }
}
