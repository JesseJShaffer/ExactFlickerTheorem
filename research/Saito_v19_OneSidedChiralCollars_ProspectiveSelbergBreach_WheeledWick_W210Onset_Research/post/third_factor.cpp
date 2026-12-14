// Third physical receiver. Small shells use complete multiplicative factorizations.
// Large controls keep a byte of prime-strike predicates at each odd address.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <numeric>
#include <vector>

using Count = long long;
using Wide = __int128_t;

std::vector<int> primes(int limit) {
    std::vector<bool> composite(limit + 1, false);
    std::vector<int> result;
    for (int p = 2; p <= limit; ++p) {
        if (composite[p]) continue;
        result.push_back(p);
        if (p <= limit / p)
            for (int m = p*p; m <= limit; m += p) composite[m] = true;
    }
    return result;
}

void small_w2() {
    const int end = 1045, max_value = end*end + 2*end;
    std::vector<int> least(max_value + 1);
    std::vector<unsigned char> omega(max_value + 1);
    for (int p : primes(max_value))
        for (int m = p; m <= max_value; m += p)
            if (!least[m]) least[m] = p;
    for (int m = 2; m <= max_value; ++m) omega[m] = 1 + omega[m / least[m]];
    for (int n = 1; n <= end; ++n) {
        const int L=n*n, U=L+2*n;
        std::vector<int> samples;
        int S=0;
        for (int m = (L+1)|1; m<=U; m+=2) {
            if (omega[m] < 2) continue;
            samples.push_back(least[m]);
            if (Count(least[m])*least[m]*least[m] > U) ++S;
        }
        if (samples.empty()) {std::cout << "2 " << n << " 0\n"; continue;}
        std::sort(samples.begin(), samples.end());
        const int C = samples.size(), q = samples[(9*C - 1) / 10];
        int bad=0, tied_bad=0, least_bad=0, least_tied_bad=0;
        for (int m = (L+1)|1; m<=U; m+=2) {
            if (omega[m]<3 || least[m]<q) continue;
            ++tied_bad;
            if (!least_tied_bad) least_tied_bad=m;
            if (least[m]==q) continue;
            ++bad;
            if (!least_bad) least_bad=m;
        }
        auto eq=std::equal_range(samples.begin(),samples.end(),q);
        std::cout << "2 " << n << ' ' << C << ' ' << S << ' ' << q << ' '
                  << samples.end()-eq.second << ' ' << eq.second-eq.first << ' ' << bad << ' '
                  << least_bad << ' ' << tied_bad << ' ' << least_tied_bad << '\n';
    }
}

void large_w210(int n, int q, const std::vector<int>& bank) {
    Count L=Count(n)*n, U=L+2*n, first=(L+1)|1;
    std::vector<unsigned char> hits(n);
    constexpr int COMPOSITE=1, BELOW_Q=2, TIED_Q=4, BELOW_CUBE=8;
    for (int p : bank) {
        if (p > n) break;
        if (p == 2) continue;
        Count m=(L/p+1)*p;
        if (!(m&1)) m+=p;
        int mask=COMPOSITE;
        if (p<q) mask|=BELOW_Q;
        if (p==q) mask|=TIED_Q;
        if (Wide(p)*p*p<=U) mask|=BELOW_CUBE;
        for (int i=int((m-first)/2); i<n; i+=p) hits[i]|=mask;
    }
    std::array<bool,210> live{};
    for (int r=0;r<210;++r) live[r]=std::gcd(r,210)==1;
    auto head=std::upper_bound(bank.begin(),bank.end(),q);
    Count C=0,S=0,tail=0,equal=0,bad=0,least_bad=0;
    std::vector<Count> witness;
    for (int i=0; i<n; ++i) {
        Count m=first+2LL*i;
        int h=hits[i];
        if (!(h&COMPOSITE) || !live[m%210]) continue;
        ++C;
        if (!(h&BELOW_CUBE)) ++S;
        if (h&BELOW_Q) continue;
        if (h&TIED_Q) {++equal; continue;}
        ++tail;
        if (!(h&BELOW_CUBE)) continue;
        std::vector<Count> factors;
        Count rem=m;
        for (auto it=head; it!=bank.end() && Count(*it)*(*it)<=rem; ++it) {
            while (rem%*it==0) {factors.push_back(*it); rem/=*it;}
        }
        if (rem>1) factors.push_back(rem);
        assert(factors.size()>=2);
        if (factors.size()>=3) {
            ++bad;
            if (!least_bad) {least_bad=m; witness=factors;}
        }
    }
    assert(10*tail<=C && C<10*(tail+equal));
    std::cout << "210 " << n << ' ' << C << ' ' << S << ' ' << q << ' '
              << tail << ' ' << equal << ' ' << bad << ' ' << least_bad;
    for (Count p:witness) std::cout << ' ' << p;
    std::cout << '\n';
}

int main() {
    small_w2();
    const auto bank=primes(33794322);
    large_w210(33794320,104597,bank);
    large_w210(33794321,104297,bank);
    large_w210(33794322,104231,bank);
}
