// Optional C++17 accelerator. The host checks every integer-size bound.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>

int main() {
    using I = std::int64_t;
    I q, end, ticks, width, nbank, resolution;
    if (!(std::cin >> q >> end >> ticks >> width >> nbank >> resolution)) return 1;
    std::vector<int> mu(q);
    for (int& x : mu) std::cin >> x;
    std::vector<I> s(width), next(width), n(width);
    for (I& d : s) std::cin >> d;
    std::vector<std::vector<I>> coeff(nbank, std::vector<I>(width));
    std::vector<std::vector<I>> radius = coeff;
    for (I b=0; b<nbank; ++b) {
        for (I& v : coeff[b]) std::cin >> v;
        for (I& v : radius[b]) std::cin >> v;
    }
    if (!std::cin) return 2;
    // A partial divisor sum is at most the number of divisors, <= 2 sqrt(end).
    std::vector<std::int16_t> jump(end);
    for (I d=1; d<q; ++d) {
        if (mu[d]) for (I j=d; j<end; j+=d) jump[j] += mu[d];
    }
    I height = 0;
    for (I j=1; j<q; ++j) {
        height += jump[j];
        if (height != 1) return 3;
    }
    for (I i=0; i<width; ++i) next[i]=s[i];
    std::vector<I> extra(nbank), err(nbank);
    for (I lo=q; lo<end;) {
        I hi = std::min(end, lo+std::max<I>(1,lo/resolution));
        std::vector<I> upper(nbank), lower(nbank);
        for (I j=lo; j<hi; ++j) {
            height+=jump[j];
            for (I i=0; i<width; ++i) {
                if (j!=next[i]) continue;
                next[i]+=s[i];
                for (I b=0; b<nbank; ++b) {
                    extra[b]+=coeff[b][i];
                    err[b]+=radius[b][i];
                }
            }
            I base=(1-height)*ticks;
            for (I b=0; b<nbank; ++b) {
                I magnitude=std::abs(base-extra[b]);
                upper[b]+=magnitude+err[b];
                lower[b]+=std::max<I>(0,magnitude-err[b]);
            }
        }
        std::cout << lo << ' ' << hi;
        for (I b=0; b<nbank; ++b) std::cout << ' ' << lower[b] << ' ' << upper[b];
        std::cout << '\n';
        lo=hi;
    }
}
