// Integer cross-check of ShortGridLadder. Output one row per complete shell.
// Compiled separately from the Lean package. No primality-library calls.
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
#include <algorithm>
#ifdef NDEBUG
#error All checks must run
#endif
using integer = std::int64_t;
constexpr int last = 20000;
bool pulse(integer p, integer x) { return x / p != (x - 1) / p; }

// #171. Make the earlier bank first. The two stages use their own horizons.
std::vector<int> generate(int n) {
    if (n < 2) return {};
    int cut = 1;
    for (; (cut+1)*(cut+1) <= n; ++cut) {}
    auto seed = generate(cut);
    auto result = seed;
    for (int q = cut+1; q <= n; ++q) {
        bool live = true;
        for (int p : seed) {
            if (q < p*p) break;
            if (pulse(p, q)) { live = false; break; }
        }
        if (live) result.push_back(q);
    }
    return result;
}

struct FactorRead {
    int count = 0, depth = 0;
    std::array<int,5> primes{};
    bool live = true;
};

#include "fold_sweep.hpp"

int main() {
    auto check_bank = generate(last);
    std::vector<int> bankProduct(last*2), cells(last*2), squares(last*2);
    std::vector<FactorRead> factors(last*2);
    std::vector<bool> is_square(last+1);
    for (int d=1; d*d<=last; ++d) is_square[d*d] = true;
    int b=0, z=0;
    for (int n=1; n<=last; ++n) {
        const integer l=integer(n)*n, h=l+2*n;
        for (; (b+1)*(b+1)*(b+1)<=n; ++b) {}
        for (; (z+1)*(z+1)*(z+1)<=h; ++z) {}
        assert(z<(b+1)*(b+1));
        std::fill_n(bankProduct.begin(),2*n,1);
        std::fill_n(cells.begin(),2*n,0);
        std::fill_n(squares.begin(),2*n,0);
        std::fill_n(factors.begin(),2*n,FactorRead{});
        // Physical pass. b resolves every label through z. Retain each height.
        for (integer p:generate(z)) {
            for (integer e=p; e<=h; e*=p) {
                for (integer x=(l/e+1)*e; x<=h; x+=e) {
                    auto &value=bankProduct[x-l-1];
                    if (p<=b) value=0;
                    else value*=p;
                }
                if (p<=b) break;
            }
        }
        for (int d=z+1; d<=n; ++d) {
            auto &column = is_square[d] ? squares : cells;
            for (integer x=(l/d+1)*d; x<=h; x+=d) ++column[x-l-1];
        }
        // Independent verification and control labelling. Enumerate #171
        // distinct prime sources through n in the transposed direction.
        for (int p:check_bank) {
            if (p>n) break;
            for (integer u=l/p+1; u<=h/p; ++u) {
                auto &r=factors[p*u-l-1];
                if (p<=b) r.live=false;
                else if (r.live) {
                    assert(r.count<5);
                    r.primes[r.count++]=p;
                }
            }
        }
        int size=0,unit=0,res=0,g=0,pr=0,sq=0,j=0,s1=0,even=0;
        for (int i=0; i<2*n; ++i) {
            auto &row=factors[i];
            int a=bankProduct[i];
            assert(row.live==(a!=0));
            if (!row.live) continue;
            const integer x=l+i+1;
            integer v=x, low=1;
            int upper=0, depth=0, pairs=0, diagonal=0;
            for (int k=0; k<row.count; ++k) {
                integer p=row.primes[k];
                upper+=p>z;
                for (int t=0; t<k; ++t) pairs+=row.primes[t]*p<=n;
                assert(pulse(p,v));
                diagonal+=p*p<=n && pulse(p*p,x);
                for (; pulse(p,v); v/=p) {
                    ++depth;
                    if (p<=z) low*=p;
                }
            }
            assert(v==1 || v>n);
            depth+=v>1;
            row.depth=depth;
            assert(depth>=1 && depth<=5 && a==low);
            assert(cells[i]==upper+pairs && squares[i]==diagonal);
            const int reserve=n<a && a<x;
            const int singleton=(1<a && a<=z) ? upper : 0;
            const int net=(a==1)+reserve-cells[i];
            assert(net+singleton+pairs==(depth==1));
            assert((a==1 && !cells[i])==(depth==1));
            if (depth%2==0) even+=net;
            ++size;
            unit+=a==1;
            pr+=depth==1;
            res+=reserve;
            g+=cells[i];
            sq+=squares[i];
            j+=pairs;
            s1+=singleton;
        }
        assert(unit+res-g-pr<=0 && even<=0);
        std::printf("%d %d %d %d %d %d %d %d %d %d %d %d",
                    n,b,z,size,unit,res,g,pr,sq,j,s1,even);
        if (n>=64) fold_sweep(factors,check_bank,n,b,z,pr);
        std::puts("");
    }
}
