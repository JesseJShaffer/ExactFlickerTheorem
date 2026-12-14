#include "halo.hpp"
#include <iostream>
int main() {
    for (std::uint64_t n=0; n<=1000000; ++n) {
        const auto h = n<2 ? 0 : halo::halfwidth(n);
        if (h>65535) return 1;
        std::cout.put(static_cast<char>(h & 255));
        std::cout.put(static_cast<char>(h >> 8));
    }
    return !std::cout;
}
