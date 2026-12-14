// Stage 10 only. Emit D_q to Python. The reference receipt never enters this process.
#include <algorithm>
#include <cassert>
#include <cmath>
#include <complex>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <string>
#include <vector>

using U = std::uint32_t;
using L = std::uint64_t;
using C = std::complex<double>;
struct Address {
    U x, owner, cofactor, greatest, complement, ys, zs, peel, shear, R, S, B, D, T, tau, base;
    std::uint8_t distinct, total, other[14];
};
static_assert(sizeof(Address) == 80);

// Space 1 prefix, then one square-horizon #171 promotion. Store the two
// multiplicities independently so a repeated owner never counts as a new source.
struct Depth { std::uint8_t total, distinct; };
std::vector<Depth> lift(const std::string &dir, U base, U last) {
    std::vector<Depth> bank(last+1);
    std::ifstream f(dir+"/cardinal_spine.bin", std::ios::binary);
    f.seekg(sizeof(Address));
    for (U i=1; i<=base; ++i) {
        Address r;
        f.read(reinterpret_cast<char*>(&r), sizeof r);
        assert(f && r.x==i && L(r.D)*r.T*r.T==i && L(r.R)*r.S*r.S*r.B*r.B*r.B==i);
        assert((r.T==1)==(r.total==r.distinct));
        bank[i]={r.total,r.distinct};
    }
    std::vector<U> source(last-base);
    std::ifstream primes(dir+"/prime_bank.bin", std::ios::binary);
    U p;
    for (;;) {
        primes.read(reinterpret_cast<char*>(&p),sizeof p);
        assert(primes && p>=2 && bank[p].total==1);
        if (L(p)*p>last) break;
        // Quotient lift from (base,last]. Each x retains its first incoming pair (p,u).
        for (U u=std::max(p,base/p+1); u<=last/p; ++u) {
            auto &q=source[p*u-base-1];
            if (!q) q=p;
        }
    }
    for (U x=base+1; x<=last; ++x) {
        U q=source[x-base-1];
        if (!q) bank[x]={1,1};
        else {
            U u=x/q;
            assert(q*u==x && q<=u);
            U strike=u/q-(u-1)/q;
            bank[x]={std::uint8_t(bank[u].total+1),std::uint8_t(bank[u].distinct+1-strike)};
        }
    }
    return bank;
}

int main(int argc, char** argv) {
    assert(argc==4);
    U last=std::stoul(argv[3]);
    auto bank=lift(argv[1],std::stoul(argv[2]),last);
    U x0, edge, root, Q;
    long double t, sig;
    std::cout << std::setprecision(19);
    while (std::cin>>t>>sig>>x0>>edge>>root>>Q) {
        assert(edge<=last && L(root)*root<=edge && L(root+1)*(root+1)>edge);
        assert(Q==edge/(root+1) && x0<edge);
        // The direct complex phases here are independent of the original lab's
        // recursively multiplied owner/cofactor phases.
        std::vector<C> coeff(edge+1);
        for (U d=root+1; d<edge; ++d) {
            long double l=std::log((long double)d), angle=-t*l;
            double amp=std::exp(-sig*l);
            if (bank[d].total&1) amp=-amp;
            coeff[d]=C(amp*std::cos(angle),amp*std::sin(angle));
        }
        for (U q=1; q<=Q; ++q) {
            long double re=0, im=0;
            U stop=(edge-1)/q;
            for (U d=root+1; d<=stop; ++d) {
                long double weight=1;
                if (q*d>x0) {
                    long double s=static_cast<long double>(edge-q*d)/(edge-x0);
                    weight=s*s*s*(10+s*(-15+6*s));
                }
                re+=weight*coeff[d].real();
                im+=weight*coeff[d].imag();
            }
            std::cout<<q<<' '<<re<<' '<<im<<'\n';
        }
    }
}
