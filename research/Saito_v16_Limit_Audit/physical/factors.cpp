// Physical-address trial division. No sieve, prime table, or release imports.
#include <cstdint>
#include <cstdlib>
#include <iostream>
int main(int argc, char **argv) {
    if (argc != 2) return 2;
    const int64_t n = std::stoll(argv[1]);
    if (n < 2 || n > 32768) return 2;
    for (int64_t m = n*n+1; m < (n+1)*(n+1); ++m) {
        int64_t left=m;
        std::cout << m;
        for (int64_t k=2; k<=left/k; k += (k==2 ? 1 : 2)) {
            while (left%k==0) {
                std::cout << ' ' << k;
                left/=k;
            }
        }
        if (left>1) std::cout << ' ' << left;
        std::cout << '\n';
    }
}
