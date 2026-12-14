// Round 7.5 C++17 Accelerator Self-Test & Frozen-Prefix Folding Benchmark
// Compile: g++ -O2 -std=c++17 tools/r75_cpp_accelerator_selftest.cpp -o /tmp/r75_selftest && /tmp/r75_selftest
#include "eft_coset_prefix_accelerator.hpp"
#include <cassert>
#include <iostream>

int main() {
    using namespace eft_r75;
    // Test at N = 1,000,000 centered-pronic carrier (T = 10^12 + 10^6, h = 2000, z = 4001)
    const U64 N = 1000000ULL;
    const U64 T = N * (N + 1);
    const U64 h = 2 * exact_iroot(N, 2);
    const U64 L = T - h;
    const U64 U = T + h;
    const U64 z = 2 * h + 1;

    FrozenPrefixAccelerator acc6, acc7;
    acc6.init(N + 2000ULL, 6); // W_6 = 13# = 30,030
    acc7.init(N + 2000ULL, 7); // W_7 = 17# = 510,510

    int a = static_cast<int>(acc6.pi0[z]);
    U64 r6 = acc6.delta(L - 1, U, a);
    U64 r7 = acc7.delta(L - 1, U, a);
    assert(r6 == 278 && r7 == 278);

    // Compare delta_calls on theta=127 (az = pi0[127] = 31) across sample cofactor windows
    int az = static_cast<int>(acc6.pi0[127]);
    acc6.delta_calls = 0; acc6.delta_periodic_folds = 0;
    acc7.delta_calls = 0; acc7.delta_periodic_folds = 0;
    U64 sum6 = 0, sum7 = 0;
    for (int i = a; i < a + 500; ++i) {
        U64 q = acc6.primes[i];
        U64 vq = (L - 1) / q;
        U64 hq = U / q;
        sum6 += acc6.delta(vq, hq, az);
        sum7 += acc7.delta(vq, hq, az);
    }
    assert(sum6 == sum7);

    // Check #172 quadratic strip equivalence
    for (U64 q : {11ULL, 13ULL, 17ULL, 19ULL}) {
        for (U64 u : {19ULL, 23ULL, 29ULL, 31ULL}) {
            assert(quadratic_strip_contains(2, 3, q, u, 300, 500) == (q * u >= 300 && q * u <= 500));
        }
    }

    // Check Dinic exact flow
    ExactDinic dinic(4);
    dinic.add_edge(0, 1, 3);
    dinic.add_edge(0, 2, 2);
    dinic.add_edge(1, 3, 2);
    dinic.add_edge(2, 3, 3);
    std::vector<int> level;
    U64 fl = dinic.max_flow(0, 3, level);
    assert(fl == 4);

    std::cout << "{\n"
              << "  \"cpp_selftest_pass\": true,\n"
              << "  \"N1M_rough_carrier_W6\": " << r6 << ",\n"
              << "  \"N1M_rough_carrier_W7\": " << r7 << ",\n"
              << "  \"theta127_500_lpf_sum\": " << sum7 << ",\n"
              << "  \"W6_delta_calls\": " << acc6.delta_calls << ",\n"
              << "  \"W7_delta_calls\": " << acc7.delta_calls << ",\n"
              << "  \"W6_periodic_folds\": " << acc6.delta_periodic_folds << ",\n"
              << "  \"W7_periodic_folds\": " << acc7.delta_periodic_folds << ",\n"
              << "  \"dinic_smoke_flow\": " << fl << "\n"
              << "}\n";
    return 0;
}
