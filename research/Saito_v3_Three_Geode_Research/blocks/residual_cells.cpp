// Optional accelerator for finite quotient-cell sums. Python validates input bounds.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Wide = __int128_t;

std::string digits(Wide n) {
    std::string s;
    do { s.push_back(static_cast<char>('0' + n % 10)); n /= 10; } while (n);
    std::reverse(s.begin(), s.end());
    return s;
}

int main(int argc, char** argv) {
    if (argc != 8) return 2;
    const std::int64_t q = std::stoll(argv[1]), balance = std::stoll(argv[2]);
    const std::int64_t end = std::stoll(argv[3]), ticks = std::stoll(argv[4]);
    const std::int64_t centre = std::stoll(argv[5]), radius = std::stoll(argv[6]);
    const std::int64_t resolution = std::stoll(argv[7]);
    std::vector<signed char> mobius(q);
    if (!std::cin.read(reinterpret_cast<char*>(mobius.data()), q)) return 3;
    std::vector<std::int32_t> jump(end);
    for (std::int64_t d=1; d<q; ++d) {
        if (mobius[d] == 0) continue;
        for (auto j=d; j<end; j+=d) jump[j] += mobius[d];
    }
    std::int64_t height = 0;
    for (std::int64_t j=1; j<q; ++j) {
        height += jump[j];
        if (height != 1) return 4;
    }
    for (auto lo=q; lo<end;) {
        auto hi = std::min(end, lo + std::max<std::int64_t>(1, lo / resolution));
        Wide total = 0;
        for (auto j=lo; j<hi; ++j) {
            height += jump[j];
            Wide offset = Wide(1-height)*ticks-Wide(j/balance)*centre;
            total += (offset < 0 ? -offset : offset) + Wide(j/balance)*radius;
        }
        std::cout << lo << ' ' << hi << ' ' << digits(total) << '\n';
        lo = hi;
    }
}
