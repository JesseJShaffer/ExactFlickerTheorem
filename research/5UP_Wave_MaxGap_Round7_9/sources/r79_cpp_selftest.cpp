#include "eft_r79_mod12_macroblock_accel.hpp"
#include <iostream>
#include <cassert>

int main() {
    using namespace eft_r79;
    const uint64_t N = 10000;
    const uint64_t L = N * N + 1;
    const uint64_t U = N * N + 2 * N;

    Mod12PrimeRankBank bank;
    bank.build(7 * N);

    // Check q > N/6 on target rail R11 (all 4 source rails)
    const uint64_t q_lo = N / 6 + 1; // 1667, 1667^3 > 4.6e9 > U = 1.0002e8
    uint64_t total_cap = 0;
    uint64_t total_q = 0;
    for (int qr : MOD12_RAILS) {
        uint64_t q_min = 0, q_max = 0, q_cnt = 0;
        for (uint32_t p : bank.primes) {
            if (p < q_lo) continue;
            if (p > N) break;
            if (static_cast<int>(p % 12) == qr) {
                if (q_min == 0) q_min = p;
                q_max = p;
                ++q_cnt;
            }
        }
        auto res = eval_mod12_macroblock_cap(bank, L, U, 11, qr, q_min, q_max, q_cnt);
        assert(res.cubic_prime_cofactor_ok);
        assert(res.rail_injective_ok);
        total_cap += res.block_cap;
        total_q += q_cnt;
    }

    // Independent post-open verification on I_N ∩ R11
    uint64_t actual_high = 0;
    for (uint64_t x = L; x <= U; ++x) {
        if (x % 12 != 11) continue;
        uint64_t lpf = 0;
        for (uint32_t p : bank.primes) {
            uint64_t pq = p;
            if (pq * pq > x) break;
            if (x % pq == 0) {
                lpf = pq;
                break;
            }
        }
        if (lpf >= q_lo) ++actual_high;
    }
    assert(actual_high <= total_cap);

    // Verify 6-shell injectivity [N^2+1, (N+6)^2 - 1]
    const uint64_t U6 = (N + 6) * (N + 6) - 1;
    uint64_t q5_min = 0, q5_max = 0, q5_cnt = 0;
    for (uint32_t p : bank.primes) {
        if (p < N / 2) continue;
        if (p > N) break;
        if (p % 12 == 5) {
            if (q5_min == 0) q5_min = p;
            q5_max = p;
            ++q5_cnt;
        }
    }
    auto res6 = eval_mod12_macroblock_cap(bank, L, U6, 11, 5, q5_min, q5_max, q5_cnt);
    assert(res6.cubic_prime_cofactor_ok);
    assert(res6.rail_injective_ok);

    // Verify #170 O(D) linear scan: [0, 19, 36, 51, 64] -> sum = 170
    auto mv = linear_mirrored_gram_170_scan({1, 2, 3, 4, 5});
    __int128 s = 0;
    for (auto v : mv) s += v;
    assert(s == 170);

    std::cout << "{\"all_checks_ok\": true"
              << ", \"cpp_selftest_passed\": true"
              << ", \"native_operator_receipts\": {"
              << "\"mod12_R11_block_cap\": " << total_cap
              << ", \"high_sources_covered\": " << total_q
              << ", \"six_shell_injective_checks\": 1"
              << ", \"linear_gram_170_sum\": 170}"
              << ", \"N\": " << N
              << ", \"q_lo\": " << q_lo
              << ", \"high_sources_covered\": " << total_q
              << ", \"mod12_R11_block_cap\": " << total_cap
              << ", \"mod12_R11_actual_high_owned\": " << actual_high
              << ", \"six_shell_injective_ok\": true"
              << "}\n";
    return 0;
}
