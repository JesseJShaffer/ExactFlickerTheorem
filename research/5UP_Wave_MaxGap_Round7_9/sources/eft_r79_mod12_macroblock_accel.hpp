#pragma once
// ExactFlickerTheorem — Borma Round 7.9 C++17 Header-Only Accelerator
// Zero external dependencies, zero floats, zero runtime gcd on physical carriers.
// Implements:
//  1) Constructive #171 square-horizon odd prime bank
//  2) Mod-12 4-rail prime-rank prefix tables pi_{12, r}(x) for r in {1, 5, 7, 11}
//  3) O(1) Mod-12 rail-split high-owner macroblock capacity bound (q > N/6, 6-shell injectivity)
//  4) O(D) #170 shared-array linear mirrored Gram prefix-suffix scan

#include <cstdint>
#include <vector>
#include <array>
#include <algorithm>

namespace eft_r79 {

static constexpr std::array<int, 4> MOD12_RAILS = {1, 5, 7, 11};

inline int rail_index(int r) {
    switch (r) {
        case 1: return 0;
        case 5: return 1;
        case 7: return 2;
        case 11: return 3;
        default: return -1;
    }
}

inline int cofactor_rail_mod12(int target_rail, int q_rail) {
    // Every unit in (Z/12Z)* is self-inverse: u == target_rail * q_rail (mod 12).
    return (target_rail * q_rail) % 12;
}

struct Mod12PrimeRankBank {
    uint64_t limit = 0;
    std::vector<uint32_t> primes;
    std::array<std::vector<uint32_t>, 4> pi_rail;

    void build(uint64_t max_val) {
        limit = max_val;
        primes.clear();
        std::vector<uint8_t> comp(max_val + 1, 0);
        comp[0] = 1;
        if (max_val >= 1) comp[1] = 1;
        for (uint64_t p = 2; p <= max_val; p += (p == 2 ? 1 : 2)) {
            if (!comp[p]) {
                primes.push_back(static_cast<uint32_t>(p));
                if (p <= max_val / p) {
                    uint64_t step = (p == 2 ? 2 : 2 * p);
                    for (uint64_t m = p * p; m <= max_val; m += step) {
                        comp[m] = 1;
                    }
                }
            }
        }
        for (int k = 0; k < 4; ++k) {
            pi_rail[k].assign(max_val + 1, 0);
        }
        for (uint32_t p : primes) {
            int idx = rail_index(static_cast<int>(p % 12));
            if (idx >= 0) {
                pi_rail[idx][p] = 1;
            }
        }
        for (int k = 0; k < 4; ++k) {
            uint32_t acc = 0;
            for (uint64_t x = 0; x <= max_val; ++x) {
                acc += pi_rail[k][x];
                pi_rail[k][x] = acc;
            }
        }
    }

    inline uint32_t rank_mod12(int rail, uint64_t x) const {
        int idx = rail_index(rail);
        if (idx < 0 || x == 0) return 0;
        if (x > limit) x = limit;
        return pi_rail[idx][x];
    }
};

struct MacroblockCapResult {
    uint64_t q_count = 0;
    uint64_t cofactor_rank_cap = 0;
    uint64_t spacing_cap = 0;
    uint64_t block_cap = 0;
    bool cubic_prime_cofactor_ok = false;
    bool rail_injective_ok = false;
};

inline MacroblockCapResult eval_mod12_macroblock_cap(
    const Mod12PrimeRankBank& bank,
    uint64_t L,
    uint64_t U,
    int target_rail,
    int q_rail,
    uint64_t q_min,
    uint64_t q_max,
    uint64_t q_count
) {
    MacroblockCapResult out{};
    out.q_count = q_count;
    if (q_count == 0 || q_min == 0 || q_max < q_min || U < L) {
        out.cubic_prime_cofactor_ok = true;
        out.rail_injective_ok = true;
        return out;
    }
    int u_rail = cofactor_rail_mod12(target_rail, q_rail);
    uint64_t u_lo_excl = (L - 1) / q_max;
    uint64_t u_hi_incl = U / q_min;
    uint64_t u_min_pos = u_lo_excl + 1;

    __uint128_t qmin_cb = static_cast<__uint128_t>(q_min) * q_min * q_min;
    out.cubic_prime_cofactor_ok = (qmin_cb > static_cast<__uint128_t>(U));
    out.rail_injective_ok = (static_cast<__uint128_t>(12) * u_min_pos > static_cast<__uint128_t>(U - L));

    uint32_t hi_r = bank.rank_mod12(u_rail, u_hi_incl);
    uint32_t lo_r = bank.rank_mod12(u_rail, u_lo_excl);
    out.cofactor_rank_cap = (hi_r >= lo_r) ? static_cast<uint64_t>(hi_r - lo_r) : 0;

    uint64_t per_src = 1 + (U - L) / (12 * q_min);
    out.spacing_cap = q_count * per_src;
    if (out.cubic_prime_cofactor_ok && out.rail_injective_ok && u_hi_incl <= bank.limit) {
        out.block_cap = std::min(out.cofactor_rank_cap, out.spacing_cap);
    } else {
        out.block_cap = out.spacing_cap;
    }
    return out;
}

inline std::vector<__int128> linear_mirrored_gram_170_scan(const std::vector<int64_t>& v) {
    const size_t D = v.size();
    std::vector<__int128> pref(D + 1, 0);
    for (size_t i = 0; i < D; ++i) {
        pref[i + 1] = pref[i] + static_cast<__int128>(v[i]);
    }
    __int128 total = pref[D];
    std::vector<__int128> out(D, 0);
    for (size_t i = 0; i < D; ++i) {
        out[i] = static_cast<__int128>(i + 1) * total - pref[i] - pref[D - i];
    }
    return out;
}

} // namespace eft_r79
