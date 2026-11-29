#include <algorithm>
#include <cstdint>

// Physical odd-address LPF, with the prime self-header excluded by square onset.
extern "C" void owners(std::int64_t first, std::int64_t size, const std::uint32_t* primes,
                       std::int64_t count, std::int64_t* field) {
    const std::int64_t high = first + 2*(size-1);
    for (std::int64_t j=1; j<count; ++j) {
        std::int64_t p=primes[j];
        if (p*p>high) break;
        auto quotient=std::max(p,(first+p-1)/p) | 1;
        for (auto i=(p*quotient-first)/2; i<size; i+=p) {
            if (field[i]==0) field[i]=p;
        }
    }
}

