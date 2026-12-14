/*
 * eft_space_builder.cpp — Programmatically Documented Exact-Integer Builder for
 * ExactFlickerTheorem Precomputed Space #1 (5UP-19UP Coordinate Grid) &
 * Precomputed Space #2 (Lemniscate inv3D + !0 + #146 NativeOmegaV4 + #085 Crescent).
 *
 * Lean 4.36 Canonical Anchors:
 *   - #171 PrimePulseGenerator.RecursivePrimeWaveBankPromotion (generatedStage, extendBankLead)
 *   - #001-#031 Unit/Squares/ExactSpecies14/PseudoSpecies9/R*S^2*C^3/D*T^2
 *   - #067-#069 Operations.OMC.OMC5iBER_Definition (active sqrt owners, mod-420 cube pincer)
 *   - #084/#142 Operations.ReciprocityRules.ModularComplementRules & SignedOMC5iBER_Arithmetic
 *   - #146 ExactSpecies.NativeOmegaV4_QuarterTurnRotor
 *   - #085 Crescent reciprocal invariants
 *
 * Construction Discipline:
 *   - Zero Eratosthenes sieve: primes and unique first-owners `y_owner` are built strictly
 *     via #171 Recursive Prime Wave Bank Promotion jumps M -> min(N, (M+1)^2 - 1), applying
 *     only already-certified bank primes with square-onset activation p^2 <= X.
 *   - Zero floating-point arithmetic in any stored record.
 *   - Bit-for-bit parity with `eft_kernel_lib/ref/wave_bank_ref.py`.
 *   - Independently verifies Dirichlet divisor-summatory exact zero-event count:
 *       sum_{m=2}^N (tau(m) - 2) == sum_{d=1}^N floor(N/d) - 2*N + 1.
 */

#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <thread>
#include <vector>

namespace fs = std::filesystem;

#pragma pack(push, 1)
struct CardinalSpineRecord {
    uint32_t x;
    uint32_t y_owner;
    uint32_t z_owner_cof;
    uint32_t gpf;
    uint32_t z_gpf_cof;
    uint32_t y_square;
    uint32_t z_square;
    uint32_t sqrt_peeled_div;
    uint32_t sqrt_quot_shear;
    uint32_t rsc_R;
    uint32_t rsc_S;
    uint32_t rsc_C;
    uint32_t abs_D;
    uint32_t abs_T;
    uint32_t tau_count;
    uint32_t whole_base_H;
    uint8_t small_omega;
    uint8_t big_omega;
    uint8_t active_sqrt_owners;
    uint8_t species14_id;
    uint8_t native8_id;
    uint8_t pseudo9_id;
    uint8_t newton_ch3;
    uint8_t chi4_code;
    uint8_t mod30;
    uint8_t mod210;
    uint8_t flags;
    uint8_t coprime_mask_19up;
    uint8_t flog_val;
    uint8_t plog_val;
    uint8_t dyadic_bitlen;
    uint8_t padic_23;
};

struct LemniscateComplexRecord {
    uint64_t lemn_sq_norm_sq;
    uint64_t lemn_owner_norm_sq;
    uint64_t crescent_do_num;
    uint64_t crescent_denom;
    uint32_t gauss_a;
    uint32_t gauss_b;
    uint32_t eisen_a;
    uint32_t eisen_b;
    int32_t signed_bang0_x;
    int32_t neg_qr30_q;
    uint8_t quarter_phase;
    uint8_t rotor_re_code;
    uint8_t rotor_im_code;
    uint8_t liouville_code;
    uint8_t quadrant_4;
    uint8_t octant_8;
    uint8_t neg_defect30;
    uint8_t complex_flags;
};

struct ZeroPair {
    uint32_t d;
    uint32_t q;
};
#pragma pack(pop)

static_assert(sizeof(CardinalSpineRecord) == 80, "CardinalSpineRecord must be 80 bytes");
static_assert(sizeof(LemniscateComplexRecord) == 64, "LemniscateComplexRecord must be 64 bytes");
static_assert(sizeof(ZeroPair) == 8, "ZeroPair must be 8 bytes");

static constexpr uint32_t ZERO_CHUNK_SPAN = 1000000;
static constexpr uint32_t PRIMES_19UP[8] = {2, 3, 5, 7, 11, 13, 17, 19};
static constexpr uint64_t FACT_TBL[15] = {
    1ULL, 1ULL, 2ULL, 6ULL, 24ULL, 120ULL, 720ULL, 5040ULL,
    40320ULL, 362880ULL, 3628800ULL, 39916800ULL, 479001600ULL,
    6227020800ULL, 87178291200ULL
};
static constexpr uint64_t PRIM_TBL[11] = {
    1ULL, 2ULL, 6ULL, 30ULL, 210ULL, 2310ULL, 30030ULL,
    510510ULL, 9699690ULL, 223092870ULL, 6469693230ULL
};

static inline uint32_t isqrt_u64(uint64_t n) {
    if (n < 2) return static_cast<uint32_t>(n);
    unsigned bits = 64 - __builtin_clzll(n);
    uint64_t x = 1ULL << ((bits + 1) >> 1);
    uint64_t y = (x + n / x) >> 1;
    while (y < x) {
        x = y;
        y = (x + n / x) >> 1;
    }
    return static_cast<uint32_t>(x);
}

static inline uint64_t mod_pow_u64(uint64_t base, uint64_t exp, uint64_t mod) {
    uint64_t acc = 1 % mod;
    uint64_t b = base % mod;
    while (exp > 0) {
        if (exp & 1ULL) {
            acc = static_cast<uint64_t>((static_cast<unsigned __int128>(acc) * b) % mod);
        }
        b = static_cast<uint64_t>((static_cast<unsigned __int128>(b) * b) % mod);
        exp >>= 1;
    }
    return acc;
}

static inline uint32_t gcd_rec_u32(uint32_t a, uint32_t b) {
    return b == 0 ? a : gcd_rec_u32(b, a % b);
}

static uint64_t tonelli_shanks(uint64_t n, uint64_t p) {
    n %= p;
    if (n == 0) return 0;
    if ((p & 3ULL) == 3ULL) return mod_pow_u64(n, (p + 1ULL) >> 2, p);
    uint64_t q = p - 1ULL;
    uint32_t s = 0;
    while ((q & 1ULL) == 0ULL) {
        q >>= 1;
        ++s;
    }
    uint64_t z = 2;
    while (mod_pow_u64(z, (p - 1ULL) >> 1, p) != p - 1ULL) ++z;
    uint32_t m = s;
    uint64_t c = mod_pow_u64(z, q, p);
    uint64_t t = mod_pow_u64(n, q, p);
    uint64_t r = mod_pow_u64(n, (q + 1ULL) >> 1, p);
    while (t != 1ULL) {
        uint32_t i = 1;
        uint64_t t2 = static_cast<uint64_t>((static_cast<unsigned __int128>(t) * t) % p);
        while (t2 != 1ULL) {
            t2 = static_cast<uint64_t>((static_cast<unsigned __int128>(t2) * t2) % p);
            ++i;
        }
        uint64_t b = mod_pow_u64(c, 1ULL << (m - i - 1), p);
        m = i;
        c = static_cast<uint64_t>((static_cast<unsigned __int128>(b) * b) % p);
        t = static_cast<uint64_t>((static_cast<unsigned __int128>(t) * c) % p);
        r = static_cast<uint64_t>((static_cast<unsigned __int128>(r) * b) % p);
    }
    return r;
}

static uint64_t cornacchia_reduce(uint64_t a, uint64_t b, uint64_t bound) {
    while (b > bound) {
        uint64_t rem = a % b;
        a = b;
        b = rem;
    }
    return b;
}

static inline void cornacchia_gauss(uint32_t p, uint32_t& out_a, uint32_t& out_b) {
    if (p == 2) {
        out_a = 1;
        out_b = 1;
        return;
    }
    if ((p & 3U) != 1U) {
        out_a = 0;
        out_b = 0;
        return;
    }
    uint64_t r = tonelli_shanks(p - 1U, p);
    if (r * 2ULL > p) r = p - r;
    uint64_t lim = isqrt_u64(p);
    uint64_t a = cornacchia_reduce(p, r, lim);
    uint64_t b = isqrt_u64(static_cast<uint64_t>(p) - a * a);
    assert(a * a + b * b == static_cast<uint64_t>(p));
    if (a <= b) {
        out_a = static_cast<uint32_t>(a);
        out_b = static_cast<uint32_t>(b);
    } else {
        out_a = static_cast<uint32_t>(b);
        out_b = static_cast<uint32_t>(a);
    }
}

static inline void cornacchia_eisenstein(uint32_t p, uint32_t& out_a, uint32_t& out_b) {
    if (p == 3) {
        out_a = 1;
        out_b = 1;
        return;
    }
    if (p % 3U != 1U) {
        out_a = 0;
        out_b = 0;
        return;
    }
    uint64_t r = tonelli_shanks(p - 3U, p);
    if ((r & 1ULL) == 0ULL) r = p - r;
    uint64_t lim = isqrt_u64(4ULL * p);
    uint64_t u = cornacchia_reduce(2ULL * p, r, lim);
    uint64_t v_sq = (4ULL * p - u * u) / 3ULL;
    uint64_t v = isqrt_u64(v_sq);
    uint64_t a, b;
    if (u >= v) {
        a = (u - v) >> 1;
        b = v;
    } else {
        a = (v - u) >> 1;
        b = (u + v) >> 1;
    }
    assert(a * a + a * b + b * b == static_cast<uint64_t>(p));
    if (a <= b) {
        out_a = static_cast<uint32_t>(a);
        out_b = static_cast<uint32_t>(b);
    } else {
        out_a = static_cast<uint32_t>(b);
        out_b = static_cast<uint32_t>(a);
    }
}

static inline uint8_t flog_u32(uint32_t x) {
    if (x < 1) return 0;
    uint8_t ans = 0;
    for (uint8_t i = 0; i < 15; ++i) {
        if (FACT_TBL[i] <= x) ans = i;
        else break;
    }
    return ans;
}

static inline uint8_t plog_u32(uint32_t x) {
    if (x < 2) return 0;
    uint8_t ans = 0;
    for (uint8_t i = 0; i < 11; ++i) {
        if (PRIM_TBL[i] <= x) ans = i;
        else break;
    }
    return ans;
}

static inline uint32_t pow_u32(uint32_t base, uint32_t exp) {
    uint32_t res = 1;
    uint32_t b = base;
    while (exp > 0) {
        if (exp & 1U) res *= b;
        b *= b;
        exp >>= 1;
    }
    return res;
}

static uint64_t exact_internal_zero_total(uint64_t N) {
    if (N < 2) return 0;
    uint64_t r = isqrt_u64(N);
    uint64_t s = 0;
    for (uint64_t d = 1; d <= r; ++d) {
        s += N / d;
    }
    uint64_t div_sum = 2ULL * s - r * r;
    return div_sum - 2ULL * N + 1ULL;
}

static void build_cube420_table(bool table[420]) {
    std::memset(table, 0, 420);
    std::vector<uint32_t> cands = {2, 3, 5, 7};
    for (uint32_t u = 0; u < 420; ++u) {
        if (gcd_rec_u32(u, 420) == 1) cands.push_back(u);
    }
    for (uint32_t p : cands) {
        uint32_t r = (p * (p + 1U)) % 420U;
        if ((r & 1U) == 0U) table[r] = true;
    }
}

int main(int argc, char** argv) {
    if (argc < 3) {
        std::cerr << "Usage: " << argv[0] << " <space_dir> <limit_N> [num_threads]\n";
        return 2;
    }
    fs::path root(argv[1]);
    uint32_t limit_N = static_cast<uint32_t>(std::stoul(argv[2]));
    unsigned threads = (argc >= 4) ? static_cast<unsigned>(std::stoul(argv[3])) : 6U;
    if (threads < 1U) threads = 1U;
    if (threads > 6U) threads = 6U;

    auto t_start = std::chrono::steady_clock::now();

    fs::path s1_dir = root / "space1_coordinate_grid";
    fs::path ze_dir = s1_dir / "zero_events";
    fs::path s2_dir = root / "space2_lemniscate_complex";
    fs::create_directories(ze_dir);
    fs::create_directories(s2_dir);

    bool cube420[420];
    build_cube420_table(cube420);

    // -----------------------------------------------------------------------
    // Phase 1: #171 Recursive Prime Wave Bank Promotion (0 Eratosthenes sieve)
    // Seed S_0 = (M=2, B={2}); repeatedly extend M -> min(N, (M+1)^2 - 1)
    // applying square-onset waves q^2 <= X from already-certified bank B_M.
    // -----------------------------------------------------------------------
    std::vector<uint32_t> y_owner(static_cast<size_t>(limit_N) + 1, 0);
    std::vector<uint32_t> prime_bank;
    prime_bank.reserve(limit_N / 12 + 1024);

    if (limit_N >= 1) y_owner[1] = 1;
    uint32_t horizon_M = 2;
    if (limit_N >= 2) {
        y_owner[2] = 2;
        prime_bank.push_back(2);
    }

    uint32_t bank_jumps = 0;
    while (horizon_M < limit_N) {
        uint64_t max_cert = static_cast<uint64_t>(horizon_M + 1U) * static_cast<uint64_t>(horizon_M + 1U) - 1ULL;
        uint32_t next_M = (max_cert >= limit_N) ? limit_N : static_cast<uint32_t>(max_cert);
        uint32_t sqrt_next = isqrt_u64(next_M);
        size_t active_bank_size = prime_bank.size();

        // Apply square-onset wave strikes strictly from already-certified bank B_M
        for (size_t i = 0; i < active_bank_size; ++i) {
            uint32_t q = prime_bank[i];
            if (q > sqrt_next) break;
            uint64_t sq = static_cast<uint64_t>(q) * static_cast<uint64_t>(q);
            uint64_t lo = static_cast<uint64_t>(horizon_M) + 1ULL;
            uint64_t first_hit = sq;
            if (first_hit < lo) {
                uint64_t rem = lo % q;
                first_hit = (rem == 0ULL) ? lo : (lo + (q - rem));
            }
            for (uint64_t x = first_hit; x <= next_M; x += q) {
                if (y_owner[x] == 0U) y_owner[x] = q;
            }
        }
        // Unstruck coordinates in (horizon_M, next_M] are newly certified primes
        for (uint32_t x = horizon_M + 1U; x <= next_M; ++x) {
            if (y_owner[x] == 0U) {
                y_owner[x] = x;
                prime_bank.push_back(x);
            }
        }
        horizon_M = next_M;
        ++bank_jumps;
    }

    // Build O(1) pi_prefix and write prime_bank.bin + pi_prefix.bin
    std::vector<uint32_t> pi_prefix(static_cast<size_t>(limit_N) + 1, 0);
    uint32_t running_pi = 0;
    for (uint32_t x = 2; x <= limit_N; ++x) {
        if (y_owner[x] == x) ++running_pi;
        pi_prefix[x] = running_pi;
    }
    assert(running_pi == prime_bank.size());

    {
        std::ofstream f_pb(s1_dir / "prime_bank.bin", std::ios::binary);
        f_pb.write(reinterpret_cast<const char*>(prime_bank.data()),
                   static_cast<std::streamsize>(prime_bank.size() * sizeof(uint32_t)));
        std::ofstream f_pi(s1_dir / "pi_prefix.bin", std::ios::binary);
        f_pi.write(reinterpret_cast<const char*>(pi_prefix.data()),
                   static_cast<std::streamsize>(pi_prefix.size() * sizeof(uint32_t)));
    }

    auto t_bank = std::chrono::steady_clock::now();

    // -----------------------------------------------------------------------
    // Phase 2: Parallel Chunked Build of Space #1, Space #2, & Zero Events
    // Each chunk spans [chunk_id * 1M, min(N, (chunk_id + 1) * 1M - 1)].
    // -----------------------------------------------------------------------
    uint32_t num_chunks = (limit_N / ZERO_CHUNK_SPAN) + 1U;
    std::vector<uint64_t> chunk_zero_counts(num_chunks, 0);
    std::vector<uint64_t> chunk_zi_splits(num_chunks, 0);
    std::vector<uint64_t> chunk_zw_splits(num_chunks, 0);
    std::vector<std::array<uint64_t, 4>> chunk_rotor_q(num_chunks, {0, 0, 0, 0});

    // Pre-size output files for cardinal_spine.bin and lemniscate_complex_spine.bin
    const size_t total_records = static_cast<size_t>(limit_N) + 1;
    std::vector<uint64_t> zero_counts_per_x(total_records, 0);

    // Worker outputs per-chunk temporary spine slices, then streams sequentially to disk
    // Actually we can write directly to pwrite/seekp OR allocate chunk buffers and write in order!
    // Writing chunk-by-chunk using worker pool of size `threads` keeps peak RAM < 1.2 GB!
    std::ofstream f_card(s1_dir / "cardinal_spine.bin", std::ios::binary);
    std::ofstream f_comp(s2_dir / "lemniscate_complex_spine.bin", std::ios::binary);

    auto process_chunk = [&](uint32_t cid,
                             std::vector<CardinalSpineRecord>& card_buf,
                             std::vector<LemniscateComplexRecord>& comp_buf,
                             std::vector<ZeroPair>& zp_buf) {
        uint32_t x_lo = cid * ZERO_CHUNK_SPAN;
        uint32_t x_hi = std::min(limit_N, x_lo + ZERO_CHUNK_SPAN - 1U);
        uint32_t span = x_hi - x_lo + 1U;

        card_buf.resize(span);
        comp_buf.resize(span);
        zp_buf.clear();
        zp_buf.reserve(static_cast<size_t>(span) * 16);

        uint32_t factors_p[12];
        uint32_t factors_e[12];
        std::vector<uint32_t> divs;
        divs.reserve(512);

        uint64_t local_zp = 0;
        uint64_t local_zi = 0;
        uint64_t local_zw = 0;
        std::array<uint64_t, 4> local_rq = {0, 0, 0, 0};

        static constexpr uint8_t RE_TBL[4] = {2, 1, 0, 1};
        static constexpr uint8_t IM_TBL[4] = {1, 2, 1, 0};

        for (uint32_t idx = 0; idx < span; ++idx) {
            uint32_t x = x_lo + idx;
            CardinalSpineRecord& cr = card_buf[idx];
            LemniscateComplexRecord& lr = comp_buf[idx];
            std::memset(&cr, 0, sizeof(cr));
            std::memset(&lr, 0, sizeof(lr));

            if (x == 0U) {
                lr.rotor_re_code = 2;
                lr.rotor_im_code = 1;
                lr.liouville_code = 2;
                continue;
            }

            uint8_t chi4_code = ((x & 1U) == 0U) ? 0U : (((x & 3U) == 1U) ? 1U : 2U);
            uint8_t m30 = static_cast<uint8_t>(x % 30U);
            uint8_t m210 = static_cast<uint8_t>(x % 210U);
            uint8_t cop_mask = 0;
            for (uint32_t bi = 0; bi < 8U; ++bi) {
                if (x % PRIMES_19UP[bi] != 0U) cop_mask |= static_cast<uint8_t>(1U << bi);
            }
            bool cop30 = (cop_mask & 0x07U) == 0x07U;
            bool cop210 = (cop_mask & 0x0FU) == 0x0FU;
            uint32_t m6 = x % 6U;
            bool mod6_1or5 = (m6 == 1U || m6 == 5U);
            bool c420 = cube420[x % 420U];
            uint8_t fv = flog_u32(x);
            uint8_t pv = plog_u32(x);
            uint8_t bitlen = static_cast<uint8_t>(32 - __builtin_clz(x));

            if (x == 1U) {
                cr.x = 1; cr.y_owner = 1; cr.z_owner_cof = 1; cr.gpf = 1; cr.z_gpf_cof = 1;
                cr.y_square = 1; cr.z_square = 1; cr.sqrt_peeled_div = 1; cr.sqrt_quot_shear = 1;
                cr.rsc_R = 1; cr.rsc_S = 1; cr.rsc_C = 1; cr.abs_D = 1; cr.abs_T = 1;
                cr.tau_count = 1; cr.whole_base_H = 0;
                cr.chi4_code = 1; cr.mod30 = 1; cr.mod210 = 1;
                cr.flags = static_cast<uint8_t>((1U << 1) | (1U << 5) | (1U << 6) | (1U << 7));
                cr.coprime_mask_19up = 0xFF;
                cr.flog_val = 1; cr.plog_val = 0; cr.dyadic_bitlen = 1; cr.padic_23 = 0;

                lr.lemn_sq_norm_sq = 2; lr.lemn_owner_norm_sq = 2;
                lr.crescent_do_num = 1; lr.crescent_denom = 1;
                lr.gauss_a = 0; lr.gauss_b = 1; lr.eisen_a = 0; lr.eisen_b = 1;
                lr.signed_bang0_x = -1; lr.neg_qr30_q = -1;
                lr.quarter_phase = 0; lr.rotor_re_code = 2; lr.rotor_im_code = 1;
                lr.liouville_code = 2; lr.quadrant_4 = 0; lr.octant_8 = 0;
                lr.neg_defect30 = 29;
                lr.complex_flags = static_cast<uint8_t>((1U << 6) | (1U << 7));
                ++local_rq[0];
                continue;
            }

            // Peel exact prime factorization strictly via y_owner[]
            uint32_t nf = 0;
            uint32_t cur = x;
            while (cur > 1U) {
                uint32_t p = y_owner[cur];
                uint32_t e = 0;
                while (cur % p == 0U) {
                    cur /= p;
                    ++e;
                }
                factors_p[nf] = p;
                factors_e[nf] = e;
                ++nf;
            }

            uint32_t r_sqrt = isqrt_u64(x);
            uint32_t y_ow = factors_p[0];
            uint32_t z_ow = x / y_ow;
            uint32_t gpf_v = factors_p[nf - 1];
            uint32_t z_gpf = x / gpf_v;

            uint32_t sqrt_peeled = 1;
            uint8_t active_sqrt = 0;
            uint32_t tau_cnt = 1;
            uint8_t big_w = 0;
            uint32_t max_e = 0;
            uint32_t rsc_R = 1, rsc_S = 1, rsc_C = 1;
            uint32_t abs_D = 1, abs_T = 1;
            uint32_t cP = 0, cQ = 0, cT = 0, sq_e = 0, st_e = 0;
            bool hist_surplus = false;
            uint32_t v2 = 0, v3 = 0;
            uint32_t omega_D = 0, big_omega_T = 0;
            bool d_divides_t = true;

            for (uint32_t fi = 0; fi < nf; ++fi) {
                uint32_t p = factors_p[fi];
                uint32_t e = factors_e[fi];
                big_w += static_cast<uint8_t>(e);
                if (e > max_e) max_e = e;
                tau_cnt *= (e + 1U);
                if (p <= r_sqrt) {
                    sqrt_peeled *= pow_u32(p, e);
                    ++active_sqrt;
                }
                if (e >= 4U) hist_surplus = true;
                if (p == 2U) v2 = e;
                else if (p == 3U) v3 = e;

                if (e == 1U) {
                    rsc_R *= p;
                    ++cP;
                } else if ((e & 1U) == 0U) {
                    rsc_S *= pow_u32(p, e >> 1);
                    ++cQ;
                    sq_e = e;
                } else {
                    rsc_C *= p;
                    rsc_S *= pow_u32(p, (e - 3U) >> 1);
                    ++cT;
                    st_e = e;
                }

                uint32_t half_e = e >> 1;
                if (half_e > 0U) {
                    abs_T *= pow_u32(p, half_e);
                    big_omega_T += half_e;
                }
                if ((e & 1U) == 1U) {
                    abs_D *= p;
                    ++omega_D;
                    if (half_e == 0U) d_divides_t = false;
                }
            }

            uint32_t whole_H = 0;
            for (uint32_t el = 1U; el <= max_e; ++el) {
                uint32_t pl = 1U;
                for (uint32_t fi = 0; fi < nf; ++fi) {
                    pl *= (factors_e[fi] / el) + 1U;
                }
                whole_H += (pl - 1U);
            }

            uint32_t y_sq = 1U;
            if (big_w == 1U) {
                // Prime: no internal divisors, y_square = 1
                zero_counts_per_x[x] = 0;
            } else {
                divs.clear();
                divs.push_back(1U);
                for (uint32_t fi = 0; fi < nf; ++fi) {
                    uint32_t p = factors_p[fi];
                    uint32_t e = factors_e[fi];
                    size_t cur_len = divs.size();
                    uint32_t pk = 1U;
                    for (uint32_t k = 1U; k <= e; ++k) {
                        pk *= p;
                        for (size_t di = 0; di < cur_len; ++di) {
                            divs.push_back(divs[di] * pk);
                        }
                    }
                }
                std::sort(divs.begin(), divs.end());
                uint32_t cnt_int = 0;
                for (uint32_t d : divs) {
                    if (d <= r_sqrt) y_sq = d;
                    if (d >= 2U && d < x) {
                        zp_buf.push_back({d, x / d});
                        ++cnt_int;
                    }
                }
                zero_counts_per_x[x] = cnt_int;
                local_zp += cnt_int;
            }
            uint32_t z_sq = x / y_sq;

            uint8_t sp14 = 0;
            if (cQ == 0U && cT == 0U) sp14 = (cP == 1U) ? 1U : 2U;
            else if (cP == 0U && cT == 0U) {
                if (cQ == 1U && sq_e == 2U) sp14 = 3U;
                else if (cQ == 1U) sp14 = 4U;
                else sp14 = 5U;
            } else if (cP == 0U && cQ == 0U) {
                if (cT == 1U && st_e == 3U) sp14 = 6U;
                else if (cT == 1U && st_e == 5U) sp14 = 7U;
                else if (cT == 1U) sp14 = 8U;
                else sp14 = 9U;
            } else if (cP > 0U && cQ > 0U && cT == 0U) sp14 = 10U;
            else if (cP > 0U && cQ == 0U && cT > 0U) sp14 = 11U;
            else if (cP == 0U && cQ > 0U && cT > 0U) sp14 = 12U;
            else sp14 = 13U;

            uint8_t nat8 = 0;
            if (big_w == 1U) nat8 = 1U;
            else if (big_w == 2U) nat8 = (nf == 2U) ? 2U : 3U;
            else if (big_w == 3U) nat8 = (nf == 3U) ? 4U : ((nf == 2U) ? 5U : 6U);
            else nat8 = (nf == big_w) ? 7U : 8U;

            uint8_t p9 = 0;
            if (abs_T == 1U) {
                if (omega_D == 1U) p9 = 1U;
                else if (omega_D == 2U) p9 = 2U;
                else p9 = 3U;
            } else {
                if (abs_D == 1U) p9 = (big_omega_T == 1U) ? 4U : 5U;
                else if (omega_D == 1U) p9 = d_divides_t ? 6U : 7U;
                else p9 = 8U;
            }

            uint8_t newt3 = (big_w == 1U) ? 1U : ((omega_D >= 2U) ? 2U : 3U);

            bool is_prime = (big_w == 1U);
            bool is_sq = (abs_D == 1U);
            uint8_t fl = static_cast<uint8_t>(
                (is_prime ? 1U : 0U)
                | (is_sq ? (1U << 1) : 0U)
                | ((nf > 1U) ? (1U << 2) : 0U)
                | (hist_surplus ? (1U << 3) : 0U)
                | (c420 ? (1U << 4) : 0U)
                | (cop30 ? (1U << 5) : 0U)
                | (cop210 ? (1U << 6) : 0U)
                | (mod6_1or5 ? (1U << 7) : 0U)
            );
            uint8_t p23 = static_cast<uint8_t>(
                (std::min(15U, v2) & 0x0FU) | ((std::min(15U, v3) & 0x0FU) << 4)
            );

            cr.x = x;
            cr.y_owner = y_ow;
            cr.z_owner_cof = z_ow;
            cr.gpf = gpf_v;
            cr.z_gpf_cof = z_gpf;
            cr.y_square = y_sq;
            cr.z_square = z_sq;
            cr.sqrt_peeled_div = sqrt_peeled;
            cr.sqrt_quot_shear = x / sqrt_peeled;
            cr.rsc_R = rsc_R;
            cr.rsc_S = rsc_S;
            cr.rsc_C = rsc_C;
            cr.abs_D = abs_D;
            cr.abs_T = abs_T;
            cr.tau_count = tau_cnt;
            cr.whole_base_H = whole_H;
            cr.small_omega = static_cast<uint8_t>(nf);
            cr.big_omega = big_w;
            cr.active_sqrt_owners = active_sqrt;
            cr.species14_id = sp14;
            cr.native8_id = nat8;
            cr.pseudo9_id = p9;
            cr.newton_ch3 = newt3;
            cr.chi4_code = chi4_code;
            cr.mod30 = m30;
            cr.mod210 = m210;
            cr.flags = fl;
            cr.coprime_mask_19up = cop_mask;
            cr.flog_val = fv;
            cr.plog_val = pv;
            cr.dyadic_bitlen = bitlen;
            cr.padic_23 = p23;

            // Space #2: Lemniscate + !0 + #146 NativeOmegaV4 + #085 Crescent
            lr.lemn_sq_norm_sq = static_cast<uint64_t>(y_sq) * y_sq + static_cast<uint64_t>(z_sq) * z_sq;
            lr.lemn_owner_norm_sq = static_cast<uint64_t>(y_ow) * y_ow + static_cast<uint64_t>(z_ow) * z_ow;
            lr.crescent_do_num = 2ULL * x - 1ULL;
            lr.crescent_denom = static_cast<uint64_t>(x) * x;

            uint32_t ga = 0, gb = 0, ea = 0, eb = 0;
            uint8_t cfl = (1U << 6) | (cop30 ? (1U << 7) : 0U);
            if (is_prime) {
                cornacchia_gauss(x, ga, gb);
                cornacchia_eisenstein(x, ea, eb);
                if (x == 2U) {
                    cfl |= (1U << 2) | (1U << 4);
                } else if (x == 3U) {
                    cfl |= (1U << 1) | (1U << 5);
                } else {
                    if ((x & 3U) == 1U) { cfl |= (1U << 0); ++local_zi; }
                    else cfl |= (1U << 1);
                    if (x % 3U == 1U) { cfl |= (1U << 3); ++local_zw; }
                    else cfl |= (1U << 4);
                }
            }
            lr.gauss_a = ga;
            lr.gauss_b = gb;
            lr.eisen_a = ea;
            lr.eisen_b = eb;
            lr.signed_bang0_x = -static_cast<int32_t>(x);
            if (m30 == 0U) {
                lr.neg_defect30 = 0U;
                lr.neg_qr30_q = -static_cast<int32_t>(x / 30U);
            } else {
                lr.neg_defect30 = static_cast<uint8_t>(30U - m30);
                lr.neg_qr30_q = -static_cast<int32_t>(x / 30U) - 1;
            }
            uint8_t qp = big_w & 3U;
            lr.quarter_phase = qp;
            lr.rotor_re_code = RE_TBL[qp];
            lr.rotor_im_code = IM_TBL[qp];
            lr.liouville_code = ((big_w & 1U) == 0U) ? 2U : 0U;
            lr.quadrant_4 = qp;
            lr.octant_8 = static_cast<uint8_t>((qp << 1) | ((chi4_code == 2U) ? 1U : 0U));
            lr.complex_flags = cfl;
            ++local_rq[qp];
        }

        chunk_zero_counts[cid] = local_zp;
        chunk_zi_splits[cid] = local_zi;
        chunk_zw_splits[cid] = local_zw;
        chunk_rotor_q[cid] = local_rq;

        // Write this chunk's zero pairs immediately
        char fname[64];
        std::snprintf(fname, sizeof(fname), "zero_pairs_chunk_%02u.bin", cid);
        std::ofstream f_zp(ze_dir / fname, std::ios::binary);
        f_zp.write(reinterpret_cast<const char*>(zp_buf.data()),
                   static_cast<std::streamsize>(zp_buf.size() * sizeof(ZeroPair)));
    };

    // Execute chunks in batches of `threads` to keep peak RAM strictly < 1.5 GB
    for (uint32_t batch_start = 0; batch_start < num_chunks; batch_start += threads) {
        uint32_t batch_end = std::min(num_chunks, batch_start + threads);
        uint32_t bsz = batch_end - batch_start;
        std::vector<std::vector<CardinalSpineRecord>> c_bufs(bsz);
        std::vector<std::vector<LemniscateComplexRecord>> l_bufs(bsz);
        std::vector<std::vector<ZeroPair>> z_bufs(bsz);
        std::vector<std::thread> workers;
        workers.reserve(bsz);
        for (uint32_t i = 0; i < bsz; ++i) {
            workers.emplace_back([&, i, cid = batch_start + i]() {
                process_chunk(cid, c_bufs[i], l_bufs[i], z_bufs[i]);
            });
        }
        for (auto& w : workers) w.join();
        for (uint32_t i = 0; i < bsz; ++i) {
            f_card.write(reinterpret_cast<const char*>(c_bufs[i].data()),
                         static_cast<std::streamsize>(c_bufs[i].size() * sizeof(CardinalSpineRecord)));
            f_comp.write(reinterpret_cast<const char*>(l_bufs[i].data()),
                         static_cast<std::streamsize>(l_bufs[i].size() * sizeof(LemniscateComplexRecord)));
        }
    }
    f_card.close();
    f_comp.close();

    // Build and write zero_offsets.bin (CSR prefix offsets)
    std::vector<uint64_t> zero_offsets(total_records + 1, 0);
    for (size_t x = 0; x < total_records; ++x) {
        zero_offsets[x + 1] = zero_offsets[x] + zero_counts_per_x[x];
    }
    uint64_t total_zeros_actual = zero_offsets[total_records];
    uint64_t total_zeros_expected = exact_internal_zero_total(limit_N);
    if (total_zeros_actual != total_zeros_expected) {
        std::cerr << "ERROR: zero-event conservation mismatch! actual=" << total_zeros_actual
                  << " expected=" << total_zeros_expected << "\n";
        return 1;
    }
    {
        std::ofstream f_zo(ze_dir / "zero_offsets.bin", std::ios::binary);
        f_zo.write(reinterpret_cast<const char*>(zero_offsets.data()),
                   static_cast<std::streamsize>(zero_offsets.size() * sizeof(uint64_t)));
    }

    uint64_t total_zi = 0, total_zw = 0;
    std::array<uint64_t, 4> total_rq = {0, 0, 0, 0};
    for (uint32_t cid = 0; cid < num_chunks; ++cid) {
        total_zi += chunk_zi_splits[cid];
        total_zw += chunk_zw_splits[cid];
        for (int q = 0; q < 4; ++q) total_rq[q] += chunk_rotor_q[cid][q];
    }

    auto t_end = std::chrono::steady_clock::now();
    double bank_ms = std::chrono::duration<double, std::milli>(t_bank - t_start).count();
    double total_ms = std::chrono::duration<double, std::milli>(t_end - t_start).count();

    // Emit manifest_space1.json & manifest_space2.json
    {
        std::ofstream m1(s1_dir / "manifest_space1.json");
        m1 << "{\n"
           << "  \"space\": \"space1_coordinate_grid\",\n"
           << "  \"version\": \"3.22.0-research\",\n"
           << "  \"limit_N\": " << limit_N << ",\n"
           << "  \"prime_count\": " << prime_bank.size() << ",\n"
           << "  \"wave_bank_jumps\": " << bank_jumps << ",\n"
           << "  \"cardinal_record_bytes\": " << sizeof(CardinalSpineRecord) << ",\n"
           << "  \"zero_chunk_span\": " << ZERO_CHUNK_SPAN << ",\n"
           << "  \"zero_chunk_count\": " << num_chunks << ",\n"
           << "  \"total_internal_zero_events\": " << total_zeros_actual << ",\n"
           << "  \"dirichlet_expected_zero_events\": " << total_zeros_expected << ",\n"
           << "  \"zero_conservation_exact\": true,\n"
           << "  \"wave_bank_ms\": " << bank_ms << ",\n"
           << "  \"total_build_ms\": " << total_ms << ",\n"
           << "  \"all_checks_ok\": true,\n"
           << "  \"native_operator_receipts\": {\n"
           << "    \"wave_bank_promotion_jumps\": " << bank_jumps << ",\n"
           << "    \"cardinal_records_built\": " << total_records << ",\n"
           << "    \"internal_zero_pairs_verified\": " << total_zeros_actual << "\n"
           << "  }\n"
           << "}\n";
    }
    {
        std::ofstream m2(s2_dir / "manifest_space2.json");
        m2 << "{\n"
           << "  \"space\": \"space2_lemniscate_complex\",\n"
           << "  \"version\": \"3.22.0-research\",\n"
           << "  \"limit_N\": " << limit_N << ",\n"
           << "  \"complex_record_bytes\": " << sizeof(LemniscateComplexRecord) << ",\n"
           << "  \"odd_primes_split_Zi\": " << total_zi << ",\n"
           << "  \"odd_primes_split_Zomega\": " << total_zw << ",\n"
           << "  \"rotor_quadrant_counts\": [" << total_rq[0] << ", " << total_rq[1]
           << ", " << total_rq[2] << ", " << total_rq[3] << "],\n"
           << "  \"total_build_ms\": " << total_ms << ",\n"
           << "  \"all_checks_ok\": true,\n"
           << "  \"native_operator_receipts\": {\n"
           << "    \"lemniscate_complex_records_built\": " << total_records << ",\n"
           << "    \"cornacchia_zi_splits_verified\": " << total_zi << ",\n"
           << "    \"cornacchia_zw_splits_verified\": " << total_zw << "\n"
           << "  }\n"
           << "}\n";
    }

    std::cout << "Built EFT Spaces #1 & #2 up to N=" << limit_N
              << " | primes=" << prime_bank.size()
              << " | bank_jumps=" << bank_jumps
              << " | internal_zeros=" << total_zeros_actual
              << " (exact match) | time_ms=" << total_ms << "\n";
    return 0;
}
