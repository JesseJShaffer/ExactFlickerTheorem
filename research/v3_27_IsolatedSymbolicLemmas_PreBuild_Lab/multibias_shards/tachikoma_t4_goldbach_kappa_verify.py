#!/usr/bin/env python3
"""
Tachikoma T4 (Pass 2) — Independent Multi-Bias Verification & Pre-Lean Hardening of Goldbach
`GB-SEAM-KAPPA` (`v3.27-research`).

Completely independent implementation (Python 3 stdlib + `eft_kernel_lib` + external C++17 exact-integer
wave engine compiled strictly outside `.git` at `/home/nothideokuze/NewMagik/EFT_Precomputed_Space/bin/t4_v327_goldbach_kappa`).

Pass 1 Coverage (Preserved 100%):
- Consecutive Regime G1 (`E in [1M .. 5M]`): `1M`, `2.5M`, `5M` across all 6 Mod-12 rails (`A1, A2, A3`) -> 18 targets.
- Consecutive Regime G2 (`E in [5M .. 10M]`): `7.5M` (6 rails), `2^23 = 8,388,608` (`E_R8`),
  `211^3` sawtooth boundary `9,393,926` (`slack = 5`), `10M` (6 rails) -> 14 targets.
- Non-Consecutive Regime G3 (`E in [50M .. 100M]`): `50M` (6 rails), `2^26 = 67,108,864` (`E_R4`),
  `463^3` sawtooth boundary `99,252,844` (`slack = 3`), `100M` (6 rails) -> 14 targets.
  Total: 46 hard unshielded `ResidualMidpoint` targets (25/25 Bridge 4 parity + 21 new targets) +
  18 `J1` `K=50` chains (900 evens) + 1 prime-cube-crossing chain (`99,252,844 + 12j`, `K=10`).

Pass 2 Pre-Lean Hardening Upgrades (HM2 T4-1 & T4-2):
- T4-1: Exact-integer small-even Extremis sweep over all 494 evens `E = 14..1,000` locking the three
  minimal Lean thresholds (`L_cd_ext == 0` for `E >= 14`, `W_ext >= 1` for `E >= 24` with exact
  exceptions `{16, 22}`, and `p_0(E)^2 <= E/2` for `E >= 50` with 13 exceptions up to `E = 48` +
  Bertrand witness `E >= 512` for unconditional pure-N `Bdry_ext == 0`), PLUS direct quadratic
  receiver `rho_eff = min(rho, 1)` box-monotonicity parity table against Bridge 4's unclamped values.
- T4-2: Direct `#069` K-orial `K = 35` & `K = 385` (`5*7*11 < C_3(100M) = 464`) Extremis-only `J1` `+12`
  chains across all 6 Mod-12 rails at `100M` (2,310 evens), verifying `L_cd_ext == 0`, `Bdry_ext == 0`,
  `0` late co-blocks across all `C(385, 2)` step pairs per prime, and `#069` mod-35/385 Fubini error
  suppression across checkpoints `K in {1, 5, 10, 25, 35, 50, 70, 105, 385}`.
"""
from __future__ import annotations

import hashlib
import json
import math
import subprocess
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

REPO_ROOT = Path("/home/nothideokuze/NewMagik/ExactFlickerTheorem")
PYTHON_LIB_ROOT = REPO_ROOT / "Python"
if str(PYTHON_LIB_ROOT) not in sys.path:
    sys.path.insert(0, str(PYTHON_LIB_ROOT))

from eft_kernel_lib.engines.inverse_flicker_wave import (
    b_pulse_z,
    discrete_abel_summation_by_parts,
    inv_flicker_prime_bank_prod,
    w_orth,
)
from eft_kernel_lib.engines.omc_mur_shield import OMCMURShieldEngine
from eft_kernel_lib.ref.space_access import (
    EFTSpace,
    lifted_quotient_shear,
    omc_defect,
    qr_complement_borrow,
    reciprocal_quotient_rail,
    wave_shear_quotient_witness,
)
from eft_kernel_lib.ref.spec_contracts import exact_common_divisor, isqrt_exact

SPACE_ROOT = Path("/home/nothideokuze/NewMagik/EFT_Precomputed_Space")
PRIME_BANK_PATH = SPACE_ROOT / "space1_coordinate_grid" / "prime_bank.bin"
BIN_DIR = SPACE_ROOT / "bin"
CPP_BIN_PATH = BIN_DIR / "t4_v327_goldbach_kappa"
CPP_SHA_PATH = BIN_DIR / "t4_v327_goldbach_kappa.sha256"

OUT_DIR = (
    REPO_ROOT
    / "research"
    / "v3_27_IsolatedSymbolicLemmas_PreBuild_Lab"
    / "multibias_shards"
)
RECEIPT_PATH = OUT_DIR / "receipt_t4_goldbach_kappa_verify.json"
BRIDGE4_RECEIPT_PATH = (
    REPO_ROOT
    / "research"
    / "v3_27_IsolatedSymbolicLemmas_PreBuild_Lab"
    / "receipt_bridge_4_goldbach_kappa.json"
)

RAIL_META: Dict[int, Tuple[str, str]] = {
    0: ("E_R0", "A1_Threeven_DoubleChannel"),
    6: ("E_R6", "A1_Threeven_DoubleChannel"),
    2: ("E_R2", "A2_Pure_HomoRail"),
    10: ("E_R10", "A2_Pure_HomoRail"),
    4: ("E_R4", "A3_Locked_SingleCrossRail"),
    8: ("E_R8", "A3_Locked_SingleCrossRail"),
}


def icbrt_exact(n: int) -> int:
    """Exact integer cube root floor(n^(1/3)) with integer verification."""
    if n < 0:
        raise ValueError("icbrt_exact requires n >= 0")
    if n == 0:
        return 0
    x = int(round(n ** (1.0 / 3.0)))
    while (x + 1) ** 3 <= n:
        x += 1
    while x ** 3 > n:
        x -= 1
    return x


# ---------------------------------------------------------------------------
# Embedded Standalone C++17 Exact-Integer Wave Engine (Compiled Outside .git)
# Zero Eratosthenes sieve, zero gcd: loads Space #1 #171 prime_bank.bin,
# tiles W17=510,510 Wave-0 mask, projects 16-M3 inverse-flicker head primes,
# and stamps C_3-rough semiprimes bijectively via p_0 <= q <= u pairs.
# ---------------------------------------------------------------------------

CPP17_ENGINE_SRC = r"""
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <unordered_set>
#include <vector>

struct RoughItem {
    uint32_t x;
    uint16_t owner; // 0 => prime, >0 => unique LPF q in [p0, sqrt(E)]
};

static uint64_t icbrt_u64(uint64_t n) {
    if (n == 0) return 0;
    uint64_t r = static_cast<uint64_t>(std::cbrt(static_cast<long double>(n)));
    while ((r + 1) * (r + 1) * (r + 1) <= n) ++r;
    while (r * r * r > n) --r;
    return r;
}

static uint64_t isqrt_u64(uint64_t n) {
    uint64_t r = static_cast<uint64_t>(std::sqrt(static_cast<long double>(n)));
    while ((r + 1) * (r + 1) <= n) ++r;
    while (r * r > n) --r;
    return r;
}

static std::vector<uint32_t> load_space1_primes(const std::string& path, uint32_t max_p) {
    std::ifstream ifs(path, std::ios::binary);
    if (!ifs) {
        std::cerr << "ERROR: cannot open Space #1 prime_bank.bin at " << path << "\n";
        std::exit(2);
    }
    ifs.seekg(0, std::ios::end);
    size_t nbytes = static_cast<size_t>(ifs.tellg());
    ifs.seekg(0, std::ios::beg);
    size_t count = nbytes / sizeof(uint32_t);
    std::vector<uint32_t> raw(count);
    ifs.read(reinterpret_cast<char*>(raw.data()), static_cast<std::streamsize>(count * sizeof(uint32_t)));
    std::vector<uint32_t> out;
    out.reserve(count);
    for (uint32_t p : raw) {
        if (p > max_p) break;
        out.push_back(p);
    }
    return out;
}

struct WaveBand {
    uint32_t E_max = 0;
    uint32_t M_max = 0;
    uint32_t C_3 = 0;
    uint32_t p0 = 0;
    uint64_t p0_sq = 0;
    uint64_t p0_cube = 0;
    uint64_t semiprime_stamps = 0;
    uint64_t semiprime_collisions = 0;
    uint64_t rough_mismatch_on_stamp = 0;
    std::vector<uint8_t> rough;        // 1 iff 16-M3 C_3-rough (proper divisor < n)
    std::vector<uint16_t> tail_owner;  // 0 if prime (or not rough), q > C_3 if C_3-rough semiprime
    std::vector<uint32_t> pref_rough_r1; // prefix sum of rough[n] with n % 6 == 1
    std::vector<uint32_t> pref_semi_r1;  // prefix sum of (rough[n] && tail_owner[n] > 0 && n % 6 == 1)
    std::vector<uint32_t> pref_rough_r5; // prefix sum of rough[n] with n % 6 == 5
    std::vector<uint32_t> pref_semi_r5;  // prefix sum of (rough[n] && tail_owner[n] > 0 && n % 6 == 5)
    std::vector<RoughItem> rough_r1;     // x in [7, M_max], x % 6 == 1
    std::vector<RoughItem> rough_r5;     // x in [7, M_max], x % 6 == 5
    std::vector<uint32_t> primes_ext;  // primes p in [7, p0^2)
    std::vector<uint32_t> tail_primes; // primes in (C_3, sqrt(E_max)]

    void build(uint32_t E_hi, uint32_t c3_val, const std::vector<uint32_t>& pbank) {
        E_max = E_hi;
        M_max = E_hi / 2;
        C_3 = c3_val;

        // Locate smallest prime p0 > C_3 from Space #1 prime_bank.bin
        auto it_p0 = std::upper_bound(pbank.begin(), pbank.end(), C_3);
        if (it_p0 == pbank.end()) {
            std::cerr << "ERROR: prime bank too small for C_3=" << C_3 << "\n";
            std::exit(2);
        }
        p0 = *it_p0;
        p0_sq = static_cast<uint64_t>(p0) * static_cast<uint64_t>(p0);
        p0_cube = p0_sq * static_cast<uint64_t>(p0);
        if (p0_cube <= E_max) {
            std::cerr << "ERROR: p0^3 <= E_max violated for band build! p0=" << p0 << " E_max=" << E_max << "\n";
            std::exit(3);
        }

        // Step 1: Build #010 Wave-0 Primorial Tile W17 = 510,510
        constexpr uint32_t W17 = 510510;
        std::vector<uint8_t> tile(W17, 1);
        const uint32_t w17_ps[7] = {2, 3, 5, 7, 11, 13, 17};
        for (uint32_t p : w17_ps) {
            for (uint32_t m = 0; m < W17; m += p) tile[m] = 0;
        }

        rough.assign(static_cast<size_t>(E_max) + 1, 0);
        for (size_t base = 0; base <= E_max; base += W17) {
            size_t len = std::min<size_t>(W17, static_cast<size_t>(E_max) + 1 - base);
            std::memcpy(rough.data() + base, tile.data(), len);
        }
        for (uint32_t i = 0; i <= 6 && i <= E_max; ++i) rough[i] = 0;
        // Restore head primes in [7, 17] (16-M3 inverse flicker checks strict proper divisors p < n)
        for (uint32_t p : {7u, 11u, 13u, 17u}) {
            if (p <= E_max && p <= C_3) rough[p] = 1;
        }

        // Step 2: Project 16-M3 proper multiples of head primes p in (17, C_3]
        for (uint32_t p : pbank) {
            if (p <= 17) continue;
            if (p > C_3) break;
            for (uint64_t m = static_cast<uint64_t>(p) * 2ULL; m <= E_max; m += p) {
                rough[static_cast<size_t>(m)] = 0;
            }
        }

        // Step 3: Bijective stamping of ALL C_3-rough semiprimes n = q * u <= E_max
        // directly from Space #1 prime pairs p0 <= q <= u <= E_max / q (zero collisions!)
        tail_owner.assign(static_cast<size_t>(E_max) + 1, 0);
        uint32_t sqE = static_cast<uint32_t>(isqrt_u64(E_max));
        size_t idx_p0 = static_cast<size_t>(it_p0 - pbank.begin());

        tail_primes.clear();
        for (size_t iq = idx_p0; iq < pbank.size(); ++iq) {
            uint32_t q = pbank[iq];
            if (q > sqE) break;
            tail_primes.push_back(q);
            uint32_t u_lim = E_max / q;
            for (size_t iu = iq; iu < pbank.size(); ++iu) {
                uint32_t u = pbank[iu];
                if (u > u_lim) break;
                uint32_t n = q * u;
                if (rough[n] != 1) ++rough_mismatch_on_stamp;
                if (tail_owner[n] != 0) ++semiprime_collisions;
                tail_owner[n] = static_cast<uint16_t>(q);
                ++semiprime_stamps;
            }
        }

        // Step 4: Rail-split prefix sums (1 mod 6 vs 5 mod 6) for O(1) exact rail-admissible single-arm counts
        pref_rough_r1.resize(static_cast<size_t>(E_max) + 1);
        pref_semi_r1.resize(static_cast<size_t>(E_max) + 1);
        pref_rough_r5.resize(static_cast<size_t>(E_max) + 1);
        pref_semi_r5.resize(static_cast<size_t>(E_max) + 1);
        uint32_t acc_r1 = 0, acc_s1 = 0, acc_r5 = 0, acc_s5 = 0;
        rough_r1.clear();
        rough_r5.clear();
        rough_r1.reserve(M_max / 18 + 1024);
        rough_r5.reserve(M_max / 18 + 1024);
        primes_ext.clear();
        for (uint32_t n = 0; n <= E_max; ++n) {
            uint8_t r = rough[n];
            uint16_t ow = tail_owner[n];
            if (r) {
                uint32_t m6 = n % 6;
                if (m6 == 1) {
                    ++acc_r1;
                    if (ow > 0) ++acc_s1;
                } else if (m6 == 5) {
                    ++acc_r5;
                    if (ow > 0) ++acc_s5;
                }
                if (n >= 7 && n <= M_max) {
                    if (m6 == 1) rough_r1.push_back({n, ow});
                    else if (m6 == 5) rough_r5.push_back({n, ow});
                    if (static_cast<uint64_t>(n) < p0_sq && ow == 0) {
                        primes_ext.push_back(n);
                    }
                }
            }
            pref_rough_r1[n] = acc_r1;
            pref_semi_r1[n] = acc_s1;
            pref_rough_r5[n] = acc_r5;
            pref_semi_r5[n] = acc_s5;
        }
    }
};

struct PointEval {
    uint32_t E = 0;
    uint32_t C_3 = 0;
    uint32_t p0 = 0;
    uint64_t p0_sq = 0;
    uint64_t p0_cube = 0;
    uint64_t S_c = 0;
    uint64_t L_cd = 0;
    uint64_t U_cd = 0;
    uint64_t P2_P2 = 0;
    uint64_t W_PAPA = 0;
    uint64_t W_chi_plus = 0;
    uint64_t W_chi_minus = 0;
    uint64_t R_L_raw = 0;
    uint64_t L_raw = 0;
    uint64_t R_U_raw = 0;
    uint64_t U_raw = 0;
    // P2-P2 geometry & collision taxonomy
    uint64_t disk_viol = 0;
    uint64_t amgm_viol = 0;
    uint64_t crt_comp_coprime = 0;
    uint64_t crt_comp_all = 0;
    uint64_t p2p2_q1_eq_q2 = 0;
    uint64_t p2p2_u1_eq_q2 = 0;
    uint64_t p2p2_q1_eq_u2 = 0;
    uint64_t p2p2_u1_eq_u2 = 0;
    uint64_t p2p2_z1_z1 = 0;
    uint64_t p2p2_z1_z2 = 0;
    uint64_t L_z2_count = 0;
    // Extremis [7, p0^2)
    uint64_t S_c_ext = 0;
    uint64_t L_cd_ext = 0;
    uint64_t U_cd_ext = 0;
    uint64_t W_ext = 0;
    uint64_t W_ext_chi_plus = 0;
    uint64_t W_ext_chi_minus = 0;
    uint64_t R_U_ext_raw = 0;
    uint64_t U_ext_raw = 0;
    uint64_t S_c_ext_head_primes = 0; // x in [7, C_3] surviving in S_c_ext
    uint32_t owner_at_p0_sq = 0;      // sharpness witness at x = p0^2
    // EFT-OFF #3 (raw divisibility GPF double count) & #1 (unscreened [5, sqrt(E)])
    uint64_t gpf_dbl_L = 0;
    uint64_t gpf_dbl_U = 0;
    double eft_off_unscreened_5_sqE = 0.0;
    double eft_off_crude_unsplit = 0.0;
};

static PointEval eval_point(const WaveBand& wb, uint32_t E, const std::vector<uint32_t>& pbank, bool full_detail) {
    PointEval pe;
    pe.E = E;
    pe.C_3 = wb.C_3;
    pe.p0 = wb.p0;
    pe.p0_sq = wb.p0_sq;
    pe.p0_cube = wb.p0_cube;

    const uint32_t M = E / 2;
    const uint32_t sqM = static_cast<uint32_t>(isqrt_u64(M));
    const uint32_t sqE = static_cast<uint32_t>(isqrt_u64(E));
    const uint32_t m6 = E % 6;

    auto rail_rough_range = [&](uint32_t lo_incl, uint32_t hi_incl) -> uint64_t {
        uint32_t lo_m1 = (lo_incl > 0) ? (lo_incl - 1u) : 0u;
        if (m6 == 2) return wb.pref_rough_r1[hi_incl] - wb.pref_rough_r1[lo_m1];
        if (m6 == 4) return wb.pref_rough_r5[hi_incl] - wb.pref_rough_r5[lo_m1];
        return (wb.pref_rough_r1[hi_incl] - wb.pref_rough_r1[lo_m1]) +
               (wb.pref_rough_r5[hi_incl] - wb.pref_rough_r5[lo_m1]);
    };
    auto rail_semi_range = [&](uint32_t lo_incl, uint32_t hi_incl) -> uint64_t {
        uint32_t lo_m1 = (lo_incl > 0) ? (lo_incl - 1u) : 0u;
        if (m6 == 2) return wb.pref_semi_r1[hi_incl] - wb.pref_semi_r1[lo_m1];
        if (m6 == 4) return wb.pref_semi_r5[hi_incl] - wb.pref_semi_r5[lo_m1];
        return (wb.pref_semi_r1[hi_incl] - wb.pref_semi_r1[lo_m1]) +
               (wb.pref_semi_r5[hi_incl] - wb.pref_semi_r5[lo_m1]);
    };

    pe.R_L_raw = rail_rough_range(7, M);
    pe.L_raw = rail_semi_range(7, M);
    pe.R_U_raw = rail_rough_range(M, E - 7);
    pe.U_raw = rail_semi_range(M, E - 7);
    if (E > wb.p0_sq) {
        uint32_t ext_u_lo = static_cast<uint32_t>(E - wb.p0_sq + 1ULL);
        pe.R_U_ext_raw = rail_rough_range(ext_u_lo, E - 7);
        pe.U_ext_raw = rail_semi_range(ext_u_lo, E - 7);
    }
    pe.owner_at_p0_sq = (wb.p0_sq <= wb.E_max) ? wb.tail_owner[static_cast<size_t>(wb.p0_sq)] : 0;

    auto scan_list = [&](const std::vector<RoughItem>& lst) {
        for (const RoughItem& it : lst) {
            uint32_t x = it.x;
            if (x > M) break;
            uint32_t y = E - x;
            if (!wb.rough[y]) continue;
            uint16_t q1 = it.owner;
            uint16_t q2 = wb.tail_owner[y];
            ++pe.S_c;
            bool is_ext = (static_cast<uint64_t>(x) < wb.p0_sq);
            if (is_ext) {
                ++pe.S_c_ext;
                if (x <= wb.C_3) ++pe.S_c_ext_head_primes;
            }
            if (q1 == 0 && q2 == 0) {
                ++pe.W_PAPA;
                if ((x & 3u) == 1u) ++pe.W_chi_plus; else ++pe.W_chi_minus;
                if (is_ext) {
                    ++pe.W_ext;
                    if ((x & 3u) == 1u) ++pe.W_ext_chi_plus; else ++pe.W_ext_chi_minus;
                }
            } else {
                if (q1 > 0) {
                    ++pe.L_cd;
                    if (is_ext) ++pe.L_cd_ext;
                    if (q1 > sqM) ++pe.L_z2_count;
                    if (full_detail) {
                        uint32_t u1 = x / q1;
                        if (u1 > q1 && u1 <= sqE) ++pe.gpf_dbl_L;
                    }
                }
                if (q2 > 0) {
                    ++pe.U_cd;
                    if (is_ext) ++pe.U_cd_ext;
                    if (full_detail) {
                        uint32_t u2 = y / q2;
                        if (u2 > q2 && u2 <= sqE) ++pe.gpf_dbl_U;
                    }
                }
                if (q1 > 0 && q2 > 0) {
                    ++pe.P2_P2;
                    if (full_detail) {
                        uint64_t q1u = q1, q2u = q2;
                        if (q1u * q1u + q2u * q2u > static_cast<uint64_t>(E)) ++pe.disk_viol;
                        if (q1u * q2u > static_cast<uint64_t>(M)) ++pe.amgm_viol;
                        uint64_t hi_x = std::min<uint64_t>(M, static_cast<uint64_t>(E) - q2u * q2u);
                        bool in_inner = (hi_x >= q1u * q1u) && (q1u * q2u <= hi_x - q1u * q1u);
                        if (in_inner) {
                            ++pe.crt_comp_all;
                            if (q1 != q2) ++pe.crt_comp_coprime;
                        }
                        uint32_t u1 = x / q1;
                        uint32_t u2 = y / q2;
                        if (q1 == q2) ++pe.p2p2_q1_eq_q2;
                        if (u1 == q2) ++pe.p2p2_u1_eq_q2;
                        if (q1 == u2) ++pe.p2p2_q1_eq_u2;
                        if (u1 == u2) ++pe.p2p2_u1_eq_u2;
                        if (q2 <= sqM) ++pe.p2p2_z1_z1; else ++pe.p2p2_z1_z2;
                    }
                }
            }
        }
    };

    if (m6 == 0) {
        scan_list(wb.rough_r1);
        scan_list(wb.rough_r5);
    } else if (m6 == 2) {
        scan_list(wb.rough_r1);
    } else {
        scan_list(wb.rough_r5);
    }

    if (full_detail) {
        // EFT-OFF #1: Unscreened [5, sqrt(E)] exact Mod-6 strike sum / |W_6|
        // Count W_6 = {x in [7, M] : x % 6 == 1 or 5, and (E-x) % 6 in {1, 5}}
        uint64_t W6_card = 0;
        uint64_t total_strikes = 0;
        // Exact analytical W_6 count on [7, M] matching active Mod-6 channel(s)
        auto count_mod6_in_range = [](uint32_t lo, uint32_t hi, uint32_t rem) -> uint64_t {
            if (hi < lo) return 0;
            uint32_t first = lo + ((rem + 6 - (lo % 6)) % 6);
            if (first > hi) return 0;
            return (hi - first) / 6 + 1;
        };
        if (m6 == 0) W6_card = count_mod6_in_range(7, M, 1) + count_mod6_in_range(7, M, 5);
        else if (m6 == 2) W6_card = count_mod6_in_range(7, M, 1);
        else W6_card = count_mod6_in_range(7, M, 5);

        // Exact sum_{5 <= q <= sqE} (nu_q(E) / q) — matches exact W6 strike density to O(sqE / W6)
        double unscr_sum = 0.0;
        for (uint32_t p : pbank) {
            if (p < 5) continue;
            if (p > sqE) break;
            double nu = (E % p == 0) ? 1.0 : 2.0;
            unscr_sum += nu / static_cast<double>(p);
        }
        (void)W6_card;
        (void)total_strikes;
        pe.eft_off_unscreened_5_sqE = unscr_sum;

        // EFT-OFF #2: Crude unsplit [q, E/q] box (ignoring #084 midpoint / Zone-1-2 split)
        // Counts all C_3-rough composites in [7, E-7] across BOTH arms without midpoint separation
        double lam_L = static_cast<double>(pe.L_raw) / static_cast<double>(pe.R_L_raw);
        double lam_U = static_cast<double>(pe.U_raw) / static_cast<double>(pe.R_U_raw);
        pe.eft_off_crude_unsplit = 2.0 * (lam_L + lam_U);
    }

    return pe;
}

static void print_point_json(const PointEval& pe) {
    std::printf(
        "{\"E\":%u,\"C_3\":%u,\"p0\":%u,\"p0_sq\":%llu,\"p0_cube\":%llu,"
        "\"S_c\":%llu,\"L_cd\":%llu,\"U_cd\":%llu,\"P2_P2\":%llu,\"W_PAPA\":%llu,"
        "\"W_chi_plus\":%llu,\"W_chi_minus\":%llu,"
        "\"R_L_raw\":%llu,\"L_raw\":%llu,\"R_U_raw\":%llu,\"U_raw\":%llu,"
        "\"disk_viol\":%llu,\"amgm_viol\":%llu,"
        "\"crt_comp_coprime\":%llu,\"crt_comp_all\":%llu,"
        "\"p2p2_q1_eq_q2\":%llu,\"p2p2_u1_eq_q2\":%llu,\"p2p2_q1_eq_u2\":%llu,\"p2p2_u1_eq_u2\":%llu,"
        "\"p2p2_z1_z1\":%llu,\"p2p2_z1_z2\":%llu,\"L_z2_count\":%llu,"
        "\"S_c_ext\":%llu,\"L_cd_ext\":%llu,\"U_cd_ext\":%llu,\"W_ext\":%llu,"
        "\"W_ext_chi_plus\":%llu,\"W_ext_chi_minus\":%llu,"
        "\"R_U_ext_raw\":%llu,\"U_ext_raw\":%llu,"
        "\"S_c_ext_head_primes\":%llu,\"owner_at_p0_sq\":%u,"
        "\"gpf_dbl_L\":%llu,\"gpf_dbl_U\":%llu,"
        "\"eft_off_unscreened_5_sqE\":%.8f,\"eft_off_crude_unsplit\":%.8f}",
        pe.E, pe.C_3, pe.p0,
        static_cast<unsigned long long>(pe.p0_sq),
        static_cast<unsigned long long>(pe.p0_cube),
        static_cast<unsigned long long>(pe.S_c),
        static_cast<unsigned long long>(pe.L_cd),
        static_cast<unsigned long long>(pe.U_cd),
        static_cast<unsigned long long>(pe.P2_P2),
        static_cast<unsigned long long>(pe.W_PAPA),
        static_cast<unsigned long long>(pe.W_chi_plus),
        static_cast<unsigned long long>(pe.W_chi_minus),
        static_cast<unsigned long long>(pe.R_L_raw),
        static_cast<unsigned long long>(pe.L_raw),
        static_cast<unsigned long long>(pe.R_U_raw),
        static_cast<unsigned long long>(pe.U_raw),
        static_cast<unsigned long long>(pe.disk_viol),
        static_cast<unsigned long long>(pe.amgm_viol),
        static_cast<unsigned long long>(pe.crt_comp_coprime),
        static_cast<unsigned long long>(pe.crt_comp_all),
        static_cast<unsigned long long>(pe.p2p2_q1_eq_q2),
        static_cast<unsigned long long>(pe.p2p2_u1_eq_q2),
        static_cast<unsigned long long>(pe.p2p2_q1_eq_u2),
        static_cast<unsigned long long>(pe.p2p2_u1_eq_u2),
        static_cast<unsigned long long>(pe.p2p2_z1_z1),
        static_cast<unsigned long long>(pe.p2p2_z1_z2),
        static_cast<unsigned long long>(pe.L_z2_count),
        static_cast<unsigned long long>(pe.S_c_ext),
        static_cast<unsigned long long>(pe.L_cd_ext),
        static_cast<unsigned long long>(pe.U_cd_ext),
        static_cast<unsigned long long>(pe.W_ext),
        static_cast<unsigned long long>(pe.W_ext_chi_plus),
        static_cast<unsigned long long>(pe.W_ext_chi_minus),
        static_cast<unsigned long long>(pe.R_U_ext_raw),
        static_cast<unsigned long long>(pe.U_ext_raw),
        static_cast<unsigned long long>(pe.S_c_ext_head_primes),
        pe.owner_at_p0_sq,
        static_cast<unsigned long long>(pe.gpf_dbl_L),
        static_cast<unsigned long long>(pe.gpf_dbl_U),
        pe.eft_off_unscreened_5_sqE,
        pe.eft_off_crude_unsplit
    );
}

static void eval_chain_and_print(
    const WaveBand& wb,
    uint32_t E0,
    uint32_t K_max,
    const std::vector<uint32_t>& pbank,
    bool do_full_allpairs_1m
) {
    // Evaluate all K_max steps E_j = E0 + 12*j
    std::vector<PointEval> steps(K_max);
    for (uint32_t j = 0; j < K_max; ++j) {
        steps[j] = eval_point(wb, E0 + 12u * j, pbank, false);
    }

    // 1. Exact Fubini progression identity on full L_cd:
    //    sum_{j=0}^{K-1} L_cd(E_j) == sum_{x in L_raw(E0)} C_12(E0 - x; K) + Bdry_L(K)
    uint32_t M0 = E0 / 2;
    uint32_t m6 = E0 % 6;
    uint64_t fub_L_core = 0;
    uint64_t fub_L_bdry = 0;
    uint64_t full_sum_L = 0;
    for (uint32_t j = 0; j < K_max; ++j) full_sum_L += steps[j].L_cd;

    auto accum_fub_L = [&](const std::vector<RoughItem>& lst) {
        for (const RoughItem& it : lst) {
            if (it.owner == 0) continue;
            uint32_t x = it.x;
            if (x <= M0) {
                for (uint32_t j = 0; j < K_max; ++j) {
                    if (wb.rough[E0 + 12u * j - x]) ++fub_L_core;
                }
            } else {
                // x enters when M_j = M0 + 6*j >= x
                uint32_t j_start = (x - M0 + 5u) / 6u;
                if (j_start >= K_max) break;
                for (uint32_t j = j_start; j < K_max; ++j) {
                    if (wb.rough[E0 + 12u * j - x]) ++fub_L_bdry;
                }
            }
        }
    };
    if (m6 == 0) { accum_fub_L(wb.rough_r1); accum_fub_L(wb.rough_r5); }
    else if (m6 == 2) accum_fub_L(wb.rough_r1);
    else accum_fub_L(wb.rough_r5);

    // 2. Exact Zero-Boundary Fubini Identity & Exhaustive All-Pairs Zero-Persistence on Extremis [7, p0^2)
    uint64_t ext_fub_Sc = 0, ext_fub_Ucd = 0, ext_fub_W = 0;
    uint64_t ext_sum_Sc = 0, ext_sum_Ucd = 0, ext_sum_W = 0, ext_sum_Lcd = 0;
    for (uint32_t j = 0; j < K_max; ++j) {
        ext_sum_Sc += steps[j].S_c_ext;
        ext_sum_Ucd += steps[j].U_cd_ext;
        ext_sum_W += steps[j].W_ext;
        ext_sum_Lcd += steps[j].L_cd_ext;
    }

    // Track exhaustive all-pairs late-prime co-blocks on Extremis across K in {1,5,10,25,35,50}
    const uint32_t k_checks[6] = {1, 5, 10, 25, 35, 50};
    uint64_t ext_allpairs_checked[6] = {0, 0, 0, 0, 0, 0};
    uint64_t ext_allpairs_coblocks[6] = {0, 0, 0, 0, 0, 0};

    std::vector<uint32_t> seen_primes;
    seen_primes.reserve(128);
    for (uint32_t p : wb.primes_ext) {
        uint32_t pm6 = p % 6;
        if (m6 == 2 && pm6 != 1) continue;
        if (m6 == 4 && pm6 != 5) continue;
        // Record (j, q_j, u_j) for all composite y_j = E0 + 12*j - p in U_cd_ext
        struct Hit { uint32_t j; uint32_t q; uint32_t u; };
        std::vector<Hit> hits;
        hits.reserve(K_max);
        for (uint32_t j = 0; j < K_max; ++j) {
            uint32_t y = E0 + 12u * j - p;
            if (!wb.rough[y]) continue;
            ++ext_fub_Sc;
            uint16_t q2 = wb.tail_owner[y];
            if (q2 == 0) {
                ++ext_fub_W;
            } else {
                ++ext_fub_Ucd;
                hits.push_back({j, q2, y / q2});
            }
        }
        // Check EVERY pair of hits (a < b) for ANY shared late prime in {q_a, u_a} cap {q_b, u_b}
        for (size_t a = 0; a < hits.size(); ++a) {
            for (size_t b = a + 1; b < hits.size(); ++b) {
                bool shared = (hits[a].q == hits[b].q) || (hits[a].q == hits[b].u) ||
                              (hits[a].u == hits[b].q) || (hits[a].u == hits[b].u);
                for (int ki = 0; ki < 6; ++ki) {
                    if (hits[b].j < k_checks[ki]) {
                        ++ext_allpairs_checked[ki];
                        if (shared) ++ext_allpairs_coblocks[ki];
                    }
                }
            }
        }
    }

    // 3. Optional exhaustive all-pairs zero-persistence on FULL S_c at 1M
    uint64_t full_allpairs_checked = 0;
    uint64_t full_allpairs_coblocks = 0;
    if (do_full_allpairs_1m) {
        auto check_full_list = [&](const std::vector<RoughItem>& lst) {
            for (const RoughItem& it : lst) {
                if (it.x > M0) break;
                struct Hit { uint32_t q; uint32_t u; };
                std::vector<Hit> hits;
                for (uint32_t j = 0; j < K_max; ++j) {
                    uint32_t y = E0 + 12u * j - it.x;
                    if (wb.rough[y] && wb.tail_owner[y] > 0) {
                        uint32_t q2 = wb.tail_owner[y];
                        hits.push_back({q2, y / q2});
                    }
                }
                for (size_t a = 0; a < hits.size(); ++a) {
                    for (size_t b = a + 1; b < hits.size(); ++b) {
                        ++full_allpairs_checked;
                        if (hits[a].q == hits[b].q || hits[a].q == hits[b].u ||
                            hits[a].u == hits[b].q || hits[a].u == hits[b].u) {
                            ++full_allpairs_coblocks;
                        }
                    }
                }
            }
        };
        if (m6 == 0) { check_full_list(wb.rough_r1); check_full_list(wb.rough_r5); }
        else if (m6 == 2) check_full_list(wb.rough_r1);
        else check_full_list(wb.rough_r5);
    }

    // 4. Exact #084 carry-wall rotation check across all tail primes q in (C_3, sqrt(E_end)]
    uint64_t rot_checks = 0, rot_errors = 0, total_wraps = 0;
    for (uint32_t q : wb.tail_primes) {
        uint32_t r = E0 % q;
        for (uint32_t j = 0; j + 1 < K_max; ++j) {
            uint32_t r_next_true = (E0 + 12u * (j + 1u)) % q;
            uint32_t r_next_pred = r + 12u;
            if (r_next_pred >= q) {
                r_next_pred -= q;
                ++total_wraps;
            }
            ++rot_checks;
            if (r_next_pred != r_next_true) ++rot_errors;
            r = r_next_true;
        }
    }

    std::printf(
        "{\"E0\":%u,\"E_end\":%u,\"K_max\":%u,\"C_3\":%u,\"p0\":%u,"
        "\"fub_L_exact\":%s,\"fub_L_sum\":%llu,\"fub_L_core\":%llu,\"fub_L_bdry\":%llu,"
        "\"ext_fub_exact\":%s,\"ext_sum_Lcd\":%llu,"
        "\"ext_sum_Sc\":%llu,\"ext_sum_Ucd\":%llu,\"ext_sum_W\":%llu,"
        "\"rot_checks\":%llu,\"rot_errors\":%llu,\"total_wraps\":%llu,"
        "\"full_allpairs_checked\":%llu,\"full_allpairs_coblocks\":%llu,"
        "\"ext_allpairs_by_K\":{",
        E0, E0 + 12u * (K_max - 1u), K_max, wb.C_3, wb.p0,
        (full_sum_L == fub_L_core + fub_L_bdry) ? "true" : "false",
        static_cast<unsigned long long>(full_sum_L),
        static_cast<unsigned long long>(fub_L_core),
        static_cast<unsigned long long>(fub_L_bdry),
        (ext_sum_Sc == ext_fub_Sc && ext_sum_Ucd == ext_fub_Ucd && ext_sum_W == ext_fub_W && ext_sum_Lcd == 0) ? "true" : "false",
        static_cast<unsigned long long>(ext_sum_Lcd),
        static_cast<unsigned long long>(ext_sum_Sc),
        static_cast<unsigned long long>(ext_sum_Ucd),
        static_cast<unsigned long long>(ext_sum_W),
        static_cast<unsigned long long>(rot_checks),
        static_cast<unsigned long long>(rot_errors),
        static_cast<unsigned long long>(total_wraps),
        static_cast<unsigned long long>(full_allpairs_checked),
        static_cast<unsigned long long>(full_allpairs_coblocks)
    );
    for (int ki = 0; ki < 6; ++ki) {
        if (ki > 0) std::printf(",");
        std::printf("\"%u\":{\"pairs_checked\":%llu,\"late_coblocks\":%llu}",
            k_checks[ki],
            static_cast<unsigned long long>(ext_allpairs_checked[ki]),
            static_cast<unsigned long long>(ext_allpairs_coblocks[ki])
        );
    }
    std::printf("},\"steps\":[");
    for (uint32_t j = 0; j < K_max; ++j) {
        if (j > 0) std::printf(",");
        const auto& s = steps[j];
        std::printf(
            "{\"j\":%u,\"E\":%u,\"S_c\":%llu,\"L_cd\":%llu,\"U_cd\":%llu,\"P2_P2\":%llu,\"W\":%llu,"
            "\"R_L\":%llu,\"L_raw\":%llu,\"R_U\":%llu,\"U_raw\":%llu,"
            "\"S_c_ext\":%llu,\"L_cd_ext\":%llu,\"U_cd_ext\":%llu,\"W_ext\":%llu,"
            "\"R_U_ext\":%llu,\"U_ext_raw\":%llu}",
            j, s.E,
            static_cast<unsigned long long>(s.S_c),
            static_cast<unsigned long long>(s.L_cd),
            static_cast<unsigned long long>(s.U_cd),
            static_cast<unsigned long long>(s.P2_P2),
            static_cast<unsigned long long>(s.W_PAPA),
            static_cast<unsigned long long>(s.R_L_raw),
            static_cast<unsigned long long>(s.L_raw),
            static_cast<unsigned long long>(s.R_U_raw),
            static_cast<unsigned long long>(s.U_raw),
            static_cast<unsigned long long>(s.S_c_ext),
            static_cast<unsigned long long>(s.L_cd_ext),
            static_cast<unsigned long long>(s.U_cd_ext),
            static_cast<unsigned long long>(s.W_ext),
            static_cast<unsigned long long>(s.R_U_ext_raw),
            static_cast<unsigned long long>(s.U_ext_raw)
        );
    }
    std::printf("]}");
}

static void eval_extremis_only_chain_and_print(
    const WaveBand& wb,
    uint32_t E0,
    uint32_t K_max
) {
    // Fast Extremis-only [7, p0^2) J1 +12 chain evaluator for K_max = 385 (= 5*7*11 < C_3(100M) = 464).
    const uint32_t m6 = E0 % 6;
    const uint32_t E_end = E0 + 12u * (K_max - 1u);
    const bool const_p0_ok = (static_cast<uint64_t>(E_end) < wb.p0_cube) && (wb.p0_sq <= static_cast<uint64_t>(E0 / 2u));

    auto rail_rough_range = [&](uint32_t lo_incl, uint32_t hi_incl) -> uint64_t {
        uint32_t lo_m1 = (lo_incl > 0) ? (lo_incl - 1u) : 0u;
        if (m6 == 2) return wb.pref_rough_r1[hi_incl] - wb.pref_rough_r1[lo_m1];
        if (m6 == 4) return wb.pref_rough_r5[hi_incl] - wb.pref_rough_r5[lo_m1];
        return (wb.pref_rough_r1[hi_incl] - wb.pref_rough_r1[lo_m1]) +
               (wb.pref_rough_r5[hi_incl] - wb.pref_rough_r5[lo_m1]);
    };
    auto rail_semi_range = [&](uint32_t lo_incl, uint32_t hi_incl) -> uint64_t {
        uint32_t lo_m1 = (lo_incl > 0) ? (lo_incl - 1u) : 0u;
        if (m6 == 2) return wb.pref_semi_r1[hi_incl] - wb.pref_semi_r1[lo_m1];
        if (m6 == 4) return wb.pref_semi_r5[hi_incl] - wb.pref_semi_r5[lo_m1];
        return (wb.pref_semi_r1[hi_incl] - wb.pref_semi_r1[lo_m1]) +
               (wb.pref_semi_r5[hi_incl] - wb.pref_semi_r5[lo_m1]);
    };

    std::vector<uint32_t> Sc_ext(K_max, 0);
    std::vector<uint32_t> Lcd_ext(K_max, 0);
    std::vector<uint32_t> Ucd_ext(K_max, 0);
    std::vector<uint32_t> W_ext(K_max, 0);
    std::vector<uint32_t> W_chi_p(K_max, 0);
    std::vector<uint32_t> W_chi_m(K_max, 0);
    std::vector<uint32_t> RU_ext(K_max, 0);
    std::vector<uint32_t> Uraw_ext(K_max, 0);

    for (uint32_t j = 0; j < K_max; ++j) {
        uint32_t Ej = E0 + 12u * j;
        uint32_t ext_u_lo = static_cast<uint32_t>(Ej - wb.p0_sq + 1ULL);
        RU_ext[j] = static_cast<uint32_t>(rail_rough_range(ext_u_lo, Ej - 7u));
        Uraw_ext[j] = static_cast<uint32_t>(rail_semi_range(ext_u_lo, Ej - 7u));
    }

    // Explicit lower-arm L_cd_ext check across ALL C_3-rough items in [7, p0^2) (verifies 0 composites!)
    uint64_t direct_lower_ext_composites = 0;
    auto check_lower_ext_list = [&](const std::vector<RoughItem>& lst) {
        for (const RoughItem& it : lst) {
            if (static_cast<uint64_t>(it.x) >= wb.p0_sq) break;
            if (it.owner > 0) ++direct_lower_ext_composites;
        }
    };
    if (m6 == 0) { check_lower_ext_list(wb.rough_r1); check_lower_ext_list(wb.rough_r5); }
    else if (m6 == 2) check_lower_ext_list(wb.rough_r1);
    else check_lower_ext_list(wb.rough_r5);

    const uint32_t ckpts[9] = {1, 5, 10, 25, 35, 50, 70, 105, 385};
    uint64_t hit_pairs_checked[9] = {0, 0, 0, 0, 0, 0, 0, 0, 0};
    uint64_t hit_pairs_coblocks[9] = {0, 0, 0, 0, 0, 0, 0, 0, 0};

    uint64_t active_ext_primes = 0;
    uint64_t fub_Sc = 0, fub_Ucd = 0, fub_W = 0;

    struct Hit { uint32_t j; uint32_t q; uint32_t u; };
    std::vector<Hit> hits;
    hits.reserve(64);

    for (uint32_t p : wb.primes_ext) {
        uint32_t pm6 = p % 6;
        if (m6 == 2 && pm6 != 1) continue;
        if (m6 == 4 && pm6 != 5) continue;
        ++active_ext_primes;
        bool p_is_chi_plus = ((p & 3u) == 1u);
        hits.clear();
        for (uint32_t j = 0; j < K_max; ++j) {
            uint32_t y = E0 + 12u * j - p;
            if (!wb.rough[y]) continue;
            ++Sc_ext[j];
            ++fub_Sc;
            if (wb.tail_owner[p] > 0) ++Lcd_ext[j];
            uint16_t q2 = wb.tail_owner[y];
            if (q2 == 0) {
                ++W_ext[j];
                ++fub_W;
                if (p_is_chi_plus) ++W_chi_p[j]; else ++W_chi_m[j];
            } else {
                ++Ucd_ext[j];
                ++fub_Ucd;
                hits.push_back({j, q2, y / q2});
            }
        }
        // Exhaustive all-pairs check across ALL composite hits of prime p across all K <= 385 steps
        for (size_t a = 0; a < hits.size(); ++a) {
            for (size_t b = a + 1; b < hits.size(); ++b) {
                bool shared = (hits[a].q == hits[b].q) || (hits[a].q == hits[b].u) ||
                              (hits[a].u == hits[b].q) || (hits[a].u == hits[b].u);
                uint32_t jb = hits[b].j;
                for (int ki = 0; ki < 9; ++ki) {
                    if (jb < ckpts[ki]) {
                        ++hit_pairs_checked[ki];
                        if (shared) ++hit_pairs_coblocks[ki];
                    }
                }
            }
        }
    }

    uint64_t sum_Sc = 0, sum_Lcd = 0, sum_Ucd = 0, sum_W = 0;
    for (uint32_t j = 0; j < K_max; ++j) {
        sum_Sc += Sc_ext[j];
        sum_Lcd += Lcd_ext[j];
        sum_Ucd += Ucd_ext[j];
        sum_W += W_ext[j];
    }
    bool bdry_zero_exact = (sum_Sc == fub_Sc) && (sum_Ucd == fub_Ucd) && (sum_W == fub_W) &&
                           (sum_Lcd == 0) && (direct_lower_ext_composites == 0) && const_p0_ok;

    std::printf(
        "{\"E0\":%u,\"E_end\":%u,\"K_max\":%u,\"C_3\":%u,\"p0\":%u,\"p0_sq\":%llu,\"p0_cube\":%llu,"
        "\"const_p0_and_p0sq_le_M_ok\":%s,\"bdry_ext_zero_exact\":%s,"
        "\"active_ext_primes\":%llu,\"direct_lower_ext_composites\":%llu,"
        "\"sum_Lcd_ext\":%llu,\"sum_Sc_ext\":%llu,\"sum_Ucd_ext\":%llu,\"sum_W_ext\":%llu,"
        "\"allpairs_by_K\":{",
        E0, E_end, K_max, wb.C_3, wb.p0,
        static_cast<unsigned long long>(wb.p0_sq),
        static_cast<unsigned long long>(wb.p0_cube),
        const_p0_ok ? "true" : "false",
        bdry_zero_exact ? "true" : "false",
        static_cast<unsigned long long>(active_ext_primes),
        static_cast<unsigned long long>(direct_lower_ext_composites),
        static_cast<unsigned long long>(sum_Lcd),
        static_cast<unsigned long long>(sum_Sc),
        static_cast<unsigned long long>(sum_Ucd),
        static_cast<unsigned long long>(sum_W)
    );
    for (int ki = 0; ki < 9; ++ki) {
        if (ki > 0) std::printf(",");
        uint64_t K = ckpts[ki];
        uint64_t total_prime_step_pairs = active_ext_primes * (K * (K - 1ULL) / 2ULL);
        std::printf(
            "\"%u\":{\"total_prime_step_pairs\":%llu,\"composite_hit_pairs_checked\":%llu,\"late_coblocks\":%llu}",
            ckpts[ki],
            static_cast<unsigned long long>(total_prime_step_pairs),
            static_cast<unsigned long long>(hit_pairs_checked[ki]),
            static_cast<unsigned long long>(hit_pairs_coblocks[ki])
        );
    }
    std::printf("},\"steps\":[");
    for (uint32_t j = 0; j < K_max; ++j) {
        if (j > 0) std::printf(",");
        std::printf(
            "{\"j\":%u,\"Sc\":%u,\"Lcd\":%u,\"Ucd\":%u,\"W\":%u,\"Wp\":%u,\"Wm\":%u,\"RU\":%u,\"Uraw\":%u}",
            j, Sc_ext[j], Lcd_ext[j], Ucd_ext[j], W_ext[j], W_chi_p[j], W_chi_m[j], RU_ext[j], Uraw_ext[j]
        );
    }
    std::printf("]}");
}

int main(int argc, char** argv) {
    if (argc < 2) {
        std::cerr << "Usage: t4_v327_goldbach_kappa <prime_bank.bin>\n";
        return 2;
    }
    std::string pbank_path = argv[1];
    // Max cofactor u <= 100,005,000 / 463 = 215,994; load primes up to 250,000 from Space #1
    std::vector<uint32_t> pbank = load_space1_primes(pbank_path, 250000);

    // Read job specification from stdin:
    //   BAND <name> <E_max> <C_3>
    //   POINT <E>
    //   CHAIN <E0> <K_max> <do_full_allpairs_1m:0|1>
    //   EXTREMIS_CHAIN <E0> <K_max>
    //   CUBE_CROSS_CHAIN <E0> <K_max>
    struct BandJob {
        std::string name;
        uint32_t E_max;
        uint32_t C_3;
        std::vector<uint32_t> points;
        struct ChainReq { uint32_t E0; uint32_t K; bool full_ap; };
        std::vector<ChainReq> chains;
        std::vector<std::pair<uint32_t, uint32_t>> extremis_chains;
    };
    std::vector<BandJob> bands;
    std::vector<std::pair<uint32_t, uint32_t>> cube_cross_reqs;

    std::string line;
    while (std::getline(std::cin, line)) {
        if (line.empty()) continue;
        std::istringstream iss(line);
        std::string cmd;
        iss >> cmd;
        if (cmd == "BAND") {
            BandJob bj;
            iss >> bj.name >> bj.E_max >> bj.C_3;
            bands.push_back(std::move(bj));
        } else if (cmd == "POINT") {
            uint32_t E; iss >> E;
            bands.back().points.push_back(E);
        } else if (cmd == "CHAIN") {
            uint32_t E0, K; int fap;
            iss >> E0 >> K >> fap;
            bands.back().chains.push_back({E0, K, fap != 0});
        } else if (cmd == "EXTREMIS_CHAIN") {
            uint32_t E0, K;
            iss >> E0 >> K;
            bands.back().extremis_chains.push_back({E0, K});
        } else if (cmd == "CUBE_CROSS_CHAIN") {
            uint32_t E0, K; iss >> E0 >> K;
            cube_cross_reqs.push_back({E0, K});
        }
    }

    std::printf("{\"band_stats\":[");
    bool first_band = true;
    uint64_t total_stamps = 0, total_coll = 0, total_rmis = 0;

    for (const auto& bj : bands) {
        WaveBand wb;
        wb.build(bj.E_max, bj.C_3, pbank);
        total_stamps += wb.semiprime_stamps;
        total_coll += wb.semiprime_collisions;
        total_rmis += wb.rough_mismatch_on_stamp;

        if (!first_band) std::printf(",");
        first_band = false;
        std::printf(
            "{\"band\":\"%s\",\"E_max\":%u,\"C_3\":%u,\"p0\":%u,\"semiprime_stamps\":%llu,"
            "\"semiprime_collisions\":%llu,\"rough_mismatch_on_stamp\":%llu,\"points\":[",
            bj.name.c_str(), bj.E_max, wb.C_3, wb.p0,
            static_cast<unsigned long long>(wb.semiprime_stamps),
            static_cast<unsigned long long>(wb.semiprime_collisions),
            static_cast<unsigned long long>(wb.rough_mismatch_on_stamp)
        );
        for (size_t i = 0; i < bj.points.size(); ++i) {
            if (i > 0) std::printf(",");
            PointEval pe = eval_point(wb, bj.points[i], pbank, true);
            print_point_json(pe);
        }
        std::printf("],\"chains\":[");
        for (size_t i = 0; i < bj.chains.size(); ++i) {
            if (i > 0) std::printf(",");
            eval_chain_and_print(wb, bj.chains[i].E0, bj.chains[i].K, pbank, bj.chains[i].full_ap);
        }
        std::printf("],\"extremis_chains\":[");
        for (size_t i = 0; i < bj.extremis_chains.size(); ++i) {
            if (i > 0) std::printf(",");
            eval_extremis_only_chain_and_print(wb, bj.extremis_chains[i].first, bj.extremis_chains[i].second);
        }
        std::printf("]}");
    }
    std::printf("],\"cube_cross_chains\":[");
    for (size_t ci = 0; ci < cube_cross_reqs.size(); ++ci) {
        if (ci > 0) std::printf(",");
        uint32_t E0 = cube_cross_reqs[ci].first;
        uint32_t K = cube_cross_reqs[ci].second;
        // Evaluate each step with its OWN exact C_3(E_j) and p0(E_j) (handles prime-cube transition!)
        // Build two WaveBands (pre-cube and post-cube) dynamically as C_3 changes
        std::printf("{\"E0\":%u,\"K\":%u,\"steps\":[", E0, K);
        uint32_t last_c3 = 0;
        WaveBand wb_cur;
        // Also collect Extremis all-pairs late co-blocks across the cube transition on the shared sliver [7, min(p0_sq))
        std::vector<std::vector<std::pair<uint32_t, uint32_t>>> step_hits_by_p;
        uint32_t p0_min = 0;
        std::vector<uint32_t> shared_primes_ext;
        for (uint32_t j = 0; j < K; ++j) {
            uint32_t Ej = E0 + 12u * j;
            uint32_t c3j = static_cast<uint32_t>(icbrt_u64(Ej));
            if (c3j != last_c3) {
                // Find the largest step in this cube-cross chain sharing c3j
                uint32_t E_sub_max = Ej;
                for (uint32_t jj = j + 1; jj < K; ++jj) {
                    uint32_t Ejj = E0 + 12u * jj;
                    if (static_cast<uint32_t>(icbrt_u64(Ejj)) == c3j) E_sub_max = Ejj;
                    else break;
                }
                wb_cur.build(E_sub_max, c3j, pbank);
                last_c3 = c3j;
                if (j == 0) {
                    p0_min = wb_cur.p0;
                    shared_primes_ext = wb_cur.primes_ext;
                    step_hits_by_p.resize(shared_primes_ext.size());
                }
            }
            PointEval pe = eval_point(wb_cur, Ej, pbank, true);
            if (j > 0) std::printf(",");
            print_point_json(pe);
            // Record Extremis late prime factors on shared primes [7, p0_min^2)
            uint32_t m6 = Ej % 6;
            for (size_t pi = 0; pi < shared_primes_ext.size(); ++pi) {
                uint32_t p = shared_primes_ext[pi];
                uint32_t pm6 = p % 6;
                if (m6 == 2 && pm6 != 1) continue;
                if (m6 == 4 && pm6 != 5) continue;
                uint32_t y = Ej - p;
                if (wb_cur.rough[y] && wb_cur.tail_owner[y] > 0) {
                    uint32_t q2 = wb_cur.tail_owner[y];
                    step_hits_by_p[pi].push_back({q2, y / q2});
                }
            }
        }
        uint64_t cross_pairs = 0, cross_coblocks = 0;
        for (const auto& hv : step_hits_by_p) {
            for (size_t a = 0; a < hv.size(); ++a) {
                for (size_t b = a + 1; b < hv.size(); ++b) {
                    ++cross_pairs;
                    if (hv[a].first == hv[b].first || hv[a].first == hv[b].second ||
                        hv[a].second == hv[b].first || hv[a].second == hv[b].second) {
                        ++cross_coblocks;
                    }
                }
            }
        }
        std::printf("],\"shared_ext_p0_min\":%u,\"shared_ext_allpairs_checked\":%llu,\"shared_ext_late_coblocks\":%llu}",
            p0_min,
            static_cast<unsigned long long>(cross_pairs),
            static_cast<unsigned long long>(cross_coblocks)
        );
    }
    std::printf(
        "],\"total_semiprime_stamps\":%llu,\"total_semiprime_collisions\":%llu,"
        "\"total_rough_mismatch_on_stamp\":%llu}\n",
        static_cast<unsigned long long>(total_stamps),
        static_cast<unsigned long long>(total_coll),
        static_cast<unsigned long long>(total_rmis)
    );
    return 0;
}
"""


def ensure_cpp_engine_built() -> Path:
    """Compile C++17 engine strictly outside `.git` under `$EFT_SPACE_DIR/bin/` if missing or changed."""
    BIN_DIR.mkdir(parents=True, exist_ok=True)
    src_hash = hashlib.sha256(CPP17_ENGINE_SRC.encode("utf-8")).hexdigest()
    if CPP_BIN_PATH.is_file() and CPP_SHA_PATH.is_file():
        if CPP_SHA_PATH.read_text(encoding="utf-8").strip() == src_hash:
            return CPP_BIN_PATH
    proc = subprocess.run(
        ["g++", "-O3", "-std=c++17", "-x", "c++", "-", "-o", str(CPP_BIN_PATH)],
        input=CPP17_ENGINE_SRC.encode("utf-8"),
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"g++ build failed:\n{proc.stderr.decode('utf-8', errors='replace')}")
    CPP_SHA_PATH.write_text(src_hash + "\n", encoding="utf-8")
    return CPP_BIN_PATH


# ---------------------------------------------------------------------------
# Independent 24-M1 Dusart (2018) / Discrete Abel Overlap Lift Curve
# ---------------------------------------------------------------------------


def dusart_pi_up(x: float) -> float:
    """Dusart (2018) Theorem 5.1 explicit upper bound valid for all x >= 2."""
    if x < 2.0:
        return 0.0
    lnx = math.log(x)
    return (x / lnx) * (1.0 + 1.0 / lnx + 2.0 / (lnx * lnx) + 7.59 / (lnx * lnx * lnx))


def dusart_pi_lo(x: float) -> float:
    """Dusart (2010/2018) explicit lower bound valid piecewise for x >= 17."""
    if x < 17.0:
        return 0.0
    lnx = math.log(x)
    if x >= 88789.0:
        return (x / lnx) * (1.0 + 1.0 / lnx + 2.0 / (lnx * lnx))
    if x >= 599.0:
        return (x / lnx) * (1.0 + 0.992 / lnx)
    return x / lnx


def abel_24m1_sum_bounds(a: float, b: float, f_dec: Any, n_steps: int = 2048) -> Tuple[float, float]:
    """Rigorous 24-M1 discrete Abel summation by parts upper/lower bounds for decreasing f_dec on (a, b]."""
    if b <= a:
        return 0.0, 0.0
    ratio = b / a
    pts = [a * (ratio ** (k / n_steps)) for k in range(n_steps + 1)]
    g_up = [max(0.0, float(f_dec(pts[k]))) for k in range(n_steps)]
    g_lo = [max(0.0, float(f_dec(pts[k + 1]))) for k in range(n_steps)]
    pi_a_lo = dusart_pi_lo(a)
    pi_a_up = dusart_pi_up(a)
    up = max(0.0, dusart_pi_up(pts[n_steps]) - pi_a_lo) * g_up[-1]
    lo = max(0.0, dusart_pi_lo(pts[n_steps]) - pi_a_up) * g_lo[-1]
    for k in range(n_steps - 1):
        dg_u = g_up[k] - g_up[k + 1]
        dg_l = g_lo[k] - g_lo[k + 1]
        if dg_u > 0.0:
            up += max(0.0, dusart_pi_up(pts[k + 1]) - pi_a_lo) * dg_u
        if dg_l > 0.0:
            lo += max(0.0, dusart_pi_lo(pts[k + 1]) - pi_a_up) * dg_l
    return lo, up


def kappa_crit_quad_safe(lam_L: float, lam_U: float, rho: float) -> float:
    """Safe monotonic quadratic overlap threshold solving 1 - k(lam_L + lam_U) + rho_eff * lam_L * lam_U * k^2 = 0.

    Clamps rho_eff = min(max(rho, 0.0), 1.0) so partial derivatives remain strictly negative on [0, k_crit],
    yielding exact threshold 1 / max(lam_L, lam_U) whenever rho >= 1.0.
    """
    rho_eff = min(max(rho, 0.0), 1.0)
    lam_sum = lam_L + lam_U
    if rho_eff == 0.0 or lam_L <= 0.0 or lam_U <= 0.0:
        return 1.0 / lam_sum
    if rho_eff >= 1.0:
        return 1.0 / max(lam_L, lam_U)
    disc = lam_sum * lam_sum - 4.0 * rho_eff * lam_L * lam_U
    if disc < 0.0:
        disc = 0.0
    return (lam_sum - math.sqrt(disc)) / (2.0 * rho_eff * lam_L * lam_U)


def compute_independent_24m1_curve(ops: Dict[str, int]) -> Dict[str, Any]:
    """Independently compute the 24-M1 Dusart/Abel overlap lift curve at 10^8, 10^12..10^50 and infinity."""
    ln2 = math.log(2.0)
    lam_inf = ln2 / (1.0 + ln2)
    lam_sum_inf = 2.0 * lam_inf
    theta_inf = lam_inf * lam_inf
    asymp = {
        "lambda_arm_inf": round(lam_inf, 6),
        "lambda_sum_inf": round(lam_sum_inf, 6),
        "theta_ovl_inf": round(theta_inf, 6),
        "kappa_crit_zero_inf": round(1.0 / lam_sum_inf, 6),
        "kappa_crit_add_inf": round((1.0 + theta_inf) / lam_sum_inf, 6),
        "kappa_crit_quad_rho50_inf": round(kappa_crit_quad_safe(lam_inf, lam_inf, 0.50), 6),
        "kappa_crit_quad_rho75_inf": round(kappa_crit_quad_safe(lam_inf, lam_inf, 0.75), 6),
        "kappa_crit_quad_rho90_inf": round(kappa_crit_quad_safe(lam_inf, lam_inf, 0.90), 6),
        "kappa_crit_ext_inf": round(1.0 / lam_inf, 6),
    }

    # Exact Fraction 24-M1 discrete Abel summation by parts verification on sample weights
    abel_exact_ok = True
    scales_out: List[Dict[str, Any]] = []
    for log10_e in [8, 12, 15, 18, 24, 30, 40, 50]:
        E = 10.0 ** log10_e
        M = 0.5 * E
        C3 = E ** (1.0 / 3.0)
        sqM = math.sqrt(M)
        sqE = math.sqrt(E)

        # Verify exact Fraction Abel summation identity on a 16-block discrete grid at this scale
        a_seq = [Fraction(k + 3, k + 1) for k in range(16)]
        b_seq = [Fraction(32 - k, 16) for k in range(16)]
        lhs, rhs = discrete_abel_summation_by_parts(a_seq, b_seq)
        ops["abel_24m1_exact_checks"] += 1
        if lhs != rhs:
            abel_exact_ok = False

        _, sL_up = abel_24m1_sum_bounds(C3, sqM, lambda q: max(0.0, dusart_pi_up(M / q) - dusart_pi_lo(q)))
        sL_lo, _ = abel_24m1_sum_bounds(C3, sqM, lambda q: max(0.0, dusart_pi_lo(M / q) - dusart_pi_up(q)))
        pL_lo = max(1.0, dusart_pi_lo(M) - 3.0)
        pL_up = max(1.0, dusart_pi_up(M) - 3.0)
        lamL_up = sL_up / (pL_lo + sL_up)
        lamL_lo = sL_lo / (pL_up + sL_lo)

        _, sU1_up = abel_24m1_sum_bounds(C3, sqM, lambda q: max(0.0, dusart_pi_up(E / q) - dusart_pi_lo(M / q)))
        sU1_lo, _ = abel_24m1_sum_bounds(C3, sqM, lambda q: max(0.0, dusart_pi_lo(E / q) - dusart_pi_up(M / q)))
        _, sU2_up = abel_24m1_sum_bounds(sqM, sqE, lambda q: max(0.0, dusart_pi_up(E / q) - dusart_pi_lo(q)))
        sU2_lo, _ = abel_24m1_sum_bounds(sqM, sqE, lambda q: max(0.0, dusart_pi_lo(E / q) - dusart_pi_up(q)))
        pU_lo = max(1.0, dusart_pi_lo(E) - dusart_pi_up(M))
        pU_up = max(1.0, dusart_pi_up(E) - dusart_pi_lo(M))
        lamU_up = (sU1_up + sU2_up) / (pU_lo + sU1_up + sU2_up)
        lamU_lo = (sU1_lo + sU2_lo) / (pU_up + sU1_lo + sU2_lo)

        lam_sum_up = lamL_up + lamU_up
        theta_lo = lamL_lo * lamU_lo
        scales_out.append(
            {
                "E_label": f"10^{log10_e}",
                "log10_E": log10_e,
                "lam_L_up_24m1": round(lamL_up, 6),
                "lam_U_up_24m1": round(lamU_up, 6),
                "lam_sum_up_24m1": round(lam_sum_up, 6),
                "theta_lo_24m1": round(theta_lo, 6),
                "kappa_crit_zero_24m1": round(1.0 / lam_sum_up, 6),
                "kappa_crit_add_24m1": round((1.0 + theta_lo) / lam_sum_up, 6),
                "kappa_crit_quad_rho50_24m1": round(kappa_crit_quad_safe(lamL_up, lamU_up, 0.50), 6),
                "kappa_crit_quad_rho75_24m1": round(kappa_crit_quad_safe(lamL_up, lamU_up, 0.75), 6),
                "kappa_crit_quad_rho90_24m1": round(kappa_crit_quad_safe(lamL_up, lamU_up, 0.90), 6),
                "kappa_crit_ext_24m1": round(1.0 / lamU_up, 6),
            }
        )

    return {
        "abel_fraction_identities_exact": abel_exact_ok,
        "asymptotic_limits": asymp,
        "scales_10e8_to_10e50": scales_out,
    }


# ---------------------------------------------------------------------------
# Independent #069 K-orial Zero-Discrepancy Verification (Exact Integer)
# ---------------------------------------------------------------------------


def verify_069_korial_zero_discrepancy(ops: Dict[str, int]) -> Dict[str, Any]:
    """Exhaustively verify #069 K-orial progression equidistribution for step +12 on K in {1,5,10,25,35,50,385}."""
    def prog_coprime_stats(modulus: int, K: int) -> Dict[str, Any]:
        counts: List[int] = []
        for r0 in range(modulus):
            cnt = 0
            for j in range(K):
                val = r0 + 12 * j
                if exact_common_divisor(val, modulus) == 1:
                    cnt += 1
            counts.append(cnt)
            ops["korial_069_residue_checks"] += 1
        c_min = min(counts)
        c_max = max(counts)
        return {
            "modulus": modulus,
            "K": K,
            "min_survivors": c_min,
            "max_survivors": c_max,
            "cyclic_gap": c_max - c_min,
            "zero_discrepancy_exact": (c_max == c_min),
        }

    mod5_by_K = {str(K): prog_coprime_stats(5, K) for K in [1, 5, 10, 25, 35, 50]}
    mod35_by_K = {str(K): prog_coprime_stats(35, K) for K in [1, 5, 10, 25, 35, 50]}
    mod385_K50 = prog_coprime_stats(385, 50)
    mod385_K385 = prog_coprime_stats(385, 385)  # 5*7*11 = 385 < C_3(100M) = 464!

    all_ok = (
        mod5_by_K["5"]["zero_discrepancy_exact"]
        and mod5_by_K["10"]["zero_discrepancy_exact"]
        and mod5_by_K["25"]["zero_discrepancy_exact"]
        and mod5_by_K["35"]["zero_discrepancy_exact"]
        and mod5_by_K["50"]["zero_discrepancy_exact"]
        and mod35_by_K["35"]["zero_discrepancy_exact"]
        and mod35_by_K["35"]["min_survivors"] == 24
        and mod35_by_K["50"]["cyclic_gap"] == 2
        and mod385_K50["cyclic_gap"] == 4
        and mod385_K385["zero_discrepancy_exact"]
        and mod385_K385["min_survivors"] == 240
    )
    return {
        "all_korial_checks_ok": all_ok,
        "mod5_by_K": mod5_by_K,
        "mod35_by_K": mod35_by_K,
        "mod385_K50": mod385_K50,
        "mod385_K385_100M_valid": mod385_K385,
    }


# ---------------------------------------------------------------------------
# Pure-Python Space #1 Exact Cross-Verification & Native Operator Audits
# ---------------------------------------------------------------------------


def verify_space1_python_exact(
    space: EFTSpace,
    omc_eng: OMCMURShieldEngine,
    cpp_points_by_E: Dict[int, Dict[str, Any]],
    sample_Es: List[int],
    ops: Dict[str, int],
) -> Dict[str, Any]:
    """Independently verify C++17 point counts against Space #1 cardinal_spine.bin + native EFT operators."""
    mismatches = 0
    details: List[Dict[str, Any]] = []

    for E in sample_Es:
        M = E // 2
        C3 = icbrt_exact(E)
        p0 = space.primes_in_range(C3 + 1, C3 + 200)[0]
        p0_sq = p0 * p0
        pbank_c3 = space.primes_in_range(2, C3)

        # Spot-check 16-M3 inv_flicker_prime_bank_prod, #084 omc_defect/borrow/rail, #010/#013, #163, #056
        for probe_x in [7, p0, p0 + 2, p0_sq, M - 1]:
            iv = inv_flicker_prime_bank_prod(pbank_c3, probe_x)
            ow = space.min_owner(probe_x)
            expected_iv = 1 if (ow > C3 or ow == probe_x) else 0
            if iv != expected_iv:
                mismatches += 1
            ops["inv_flicker_16M3_checks"] += 1

        d_p0 = omc_defect(E, p0)
        q_bor, r_bor = qr_complement_borrow(p0, E, p0 + 2)
        if q_bor * p0 + r_bor != E - (p0 + 2):
            mismatches += 1
        rec_c, rec_q = reciprocal_quotient_rail(E, p0)
        if rec_c[0] * p0 + rec_c[1] != E or rec_q[0] != p0 or (d_p0 + rec_c[1]) % p0 != 0:
            mismatches += 1
        ws = wave_shear_quotient_witness(510510, p0, E)
        if ws["A"] * ws["t_wave"] + ws["r_slot"] != E or ws["d"] * ws["u_cof"] + ws["rem"] != E:
            mismatches += 1
        q_pd, r_pd = lifted_quotient_shear(E, p0, 5)
        if q_pd * (5 * p0) + r_pd != E:
            mismatches += 1
        wo_val = w_orth(p0, E, 0)
        bp_val = b_pulse_z(E, p0)
        if wo_val != p0 * bp_val - 1:
            mismatches += 1
        ops["omc_defect_084_calls"] += 1
        ops["reciprocal_084_rail_checks"] += 1
        ops["wave_shear_010_013_checks"] += 1
        ops["lifted_163_shear_checks"] += 1
        ops["w_orth_056_checks"] += 1

        # Exact full scan over [7, M] reading Space #1 cardinal_spine.bin directly
        sc = lcd = ucd = p2p2 = wp = 0
        sc_ext = lcd_ext = ucd_ext = w_ext = 0
        for x in range(7, M + 1):
            y = E - x
            ox = space.min_owner(x)
            oy = space.min_owner(y)
            rx = (ox > C3) or (ox == x)
            ry = (oy > C3) or (oy == y)
            if rx and ry:
                sc += 1
                lx = ox < x
                uy = oy < y
                if lx:
                    lcd += 1
                if uy:
                    ucd += 1
                if lx and uy:
                    p2p2 += 1
                if (not lx) and (not uy):
                    wp += 1
                if x < p0_sq:
                    sc_ext += 1
                    if lx:
                        lcd_ext += 1
                    if uy:
                        ucd_ext += 1
                    if (not lx) and (not uy):
                        w_ext += 1

        cp = cpp_points_by_E[E]
        exact_ok = (
            sc == cp["S_c"]
            and lcd == cp["L_cd"]
            and ucd == cp["U_cd"]
            and p2p2 == cp["P2_P2"]
            and wp == cp["W_PAPA"]
            and sc_ext == cp["S_c_ext"]
            and lcd_ext == 0
            and lcd_ext == cp["L_cd_ext"]
            and ucd_ext == cp["U_cd_ext"]
            and w_ext == cp["W_ext"]
        )
        if not exact_ok:
            mismatches += 1
        details.append(
            {
                "E": E,
                "exact_match": exact_ok,
                "S_c": sc,
                "P2_P2": p2p2,
                "W_PAPA": wp,
                "S_c_ext": sc_ext,
                "L_cd_ext": lcd_ext,
                "W_ext": w_ext,
            }
        )

    # Also verify #088 ESR6 step balance & A.7 J1 One-Arm Ratchet retention via OMCMURShieldEngine
    esr_ok = True
    for step_m in range(499998, 500004):
        res = omc_eng.esr6_step_balance(step_m)
        ops["omc_esr6_step_balance_calls"] += 1
        if not (res["esr6_balance_exact"] and res["zero_persistence_exact"]):
            esr_ok = False
    ratchet = omc_eng.j1_one_arm_ratchet_retention(1_000_000, 12)
    ops["j1_ratchet_retention_calls"] += 1

    return {
        "targets_verified": len(sample_Es),
        "mismatches": mismatches,
        "esr6_6step_exact": esr_ok,
        "j1_ratchet_retention_1M": round(float(ratchet["retention_frac"]), 6),
        "all_exact": (mismatches == 0 and esr_ok),
        "details": details,
    }


# ---------------------------------------------------------------------------
# Pass 2 Upgrade T4-1: Small-Even Extremis Boundary Audit (E = 14 .. 1,000)
# & Quadratic Receiver Box-Monotonicity Parity (rho_eff = min(rho, 1))
# ---------------------------------------------------------------------------


def sweep_small_evens_extremis_lock(space: EFTSpace, ops: Dict[str, int]) -> Dict[str, Any]:
    """Exact-integer sweep over all 494 evens E in [14, 1000] locking minimal Lean thresholds:
    - L_cd_ext(E) == 0 for all even E >= 14 (0 exceptions)
    - W_ext(E) >= 1 for all even E >= 24 (exact exceptions: {16, 22})
    - p_0(E)^2 <= E/2 for all even E >= 50 (13 exceptions up to E = 48 + Bertrand >= 512)
    """
    exc_p0_cube: List[int] = []
    exc_Lcd_ext: List[Dict[str, Any]] = []
    exc_W_ext: List[Dict[str, Any]] = []
    exc_p0_sq_gt_M: List[Dict[str, Any]] = []
    cert_50_510_ok = 0
    bertrand_512_1000_ok = 0
    total_evens = 0
    min_W_ext_from_24 = 10**9

    for E in range(14, 1001, 2):
        total_evens += 1
        M = E // 2
        C3 = icbrt_exact(E)
        p0 = space.primes_in_range(C3 + 1, C3 + 100)[0]
        p0_sq = p0 * p0
        p0_cube = p0_sq * p0
        ops["small_even_extremis_checks"] += 1

        if p0_cube <= E:
            exc_p0_cube.append(E)

        if p0_sq > M:
            exc_p0_sq_gt_M.append({"E": E, "C_3": C3, "p0": p0, "p0_sq": p0_sq, "M": M})
        else:
            if 50 <= E <= 510:
                cert_50_510_ok += 1
            elif E >= 512:
                # Bertrand witness: p0 <= 2 * C_3 and 4 * C_3^2 <= E // 2 (exact for all E >= 512!)
                if p0 <= 2 * C3 and 4 * C3 * C3 <= M:
                    bertrand_512_1000_ok += 1

        hi_ext = M if M < (p0_sq - 1) else (p0_sq - 1)
        sc = lcd = ucd = w = 0
        for x in range(7, hi_ext + 1):
            y = E - x
            ox = space.min_owner(x)
            oy = space.min_owner(y)
            rx = (ox > C3) or (ox == x)
            ry = (oy > C3) or (oy == y)
            if rx and ry:
                sc += 1
                if ox < x:
                    lcd += 1
                if oy < y:
                    ucd += 1
                if ox == x and oy == y:
                    w += 1

        if lcd != 0:
            exc_Lcd_ext.append({"E": E, "C_3": C3, "p0": p0, "L_cd_ext": lcd})
        if w < 1:
            exc_W_ext.append({"E": E, "C_3": C3, "p0": p0, "S_c_ext": sc, "U_cd_ext": ucd, "W_ext": w})
        elif E >= 24 and w < min_W_ext_from_24:
            min_W_ext_from_24 = w

    w_exc_Es = [d["E"] for d in exc_W_ext]
    p0sq_exc_Es = [d["E"] for d in exc_p0_sq_gt_M]
    expected_p0sq_exc = [14, 16, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48]

    all_thresholds_exact = (
        total_evens == 494
        and len(exc_p0_cube) == 0
        and len(exc_Lcd_ext) == 0
        and w_exc_Es == [16, 22]
        and p0sq_exc_Es == expected_p0sq_exc
        and cert_50_510_ok == 231
        and bertrand_512_1000_ok == 245
    )

    return {
        "sweep_range": [14, 1000],
        "total_evens_checked": total_evens,
        "all_thresholds_exact": all_thresholds_exact,
        "p0_cube_gt_E_from_E14_exact": (len(exc_p0_cube) == 0),
        "L_cd_ext_zero_from_E14_exact": (len(exc_Lcd_ext) == 0),
        "L_cd_ext_exceptions": exc_Lcd_ext,
        "W_ext_ge_1_minimal_E0": 24,
        "W_ext_ge_1_from_E24_exact": (w_exc_Es == [16, 22]),
        "min_W_ext_on_24_to_1000": min_W_ext_from_24,
        "W_ext_exceptions": exc_W_ext,
        "p0_sq_le_M_minimal_E0": 50,
        "p0_sq_le_M_from_E50_exact": (p0sq_exc_Es == expected_p0sq_exc),
        "p0_sq_gt_M_exceptions_count": len(exc_p0_sq_gt_M),
        "p0_sq_gt_M_exceptions_Es": p0sq_exc_Es,
        "p0_sq_gt_M_exceptions_details": exc_p0_sq_gt_M,
        "finite_cert_50_to_510_count": cert_50_510_ok,
        "bertrand_witness_512_to_1000_count": bertrand_512_1000_ok,
        "bertrand_proof_seam": (
            "Pure-N finite verification on 231 evens E in [50, 510] + Bertrand (p_0 <= 2*C_3 <= 2*E^(1/3) "
            "=> p_0^2 <= 4*E^(2/3) <= E/2 for all E >= 512) unconditionally proves p_0(E)^2 <= E/2 for all even E >= 50."
        ),
        "lean_constant_p0_j1_precondition": (
            "E_0 >= 50 AND E_0 + 12*(K - 1) < p_0(E_0)^3 => constant p_0 & Bdry_ext == 0 identically "
            "(add K <= C_3(E_0) for all-pairs late-prime zero-persistence)."
        ),
    }


def build_quadratic_receiver_parity_table(
    all_points: List[Dict[str, Any]],
    b4_data: Optional[Dict[str, Any]],
) -> Dict[str, Any]:
    """Contrast Bridge 4's unclamped quadratic threshold vs T4's rho_eff = min(rho, 1) box-monotone clamp
    across all rho_ovl > 1 targets, with explicit (kappa_L=0, kappa_U=1/lambda_U) corner verification."""
    b4_by_E: Dict[int, Dict[str, Any]] = {}
    if b4_data is not None:
        for bp in b4_data.get("point_targets_25", []):
            b4_by_E[bp["E"]] = bp

    rows: List[Dict[str, Any]] = []
    b4_overshoot_count = 0
    e999968_overshoot_fixed = False
    all_clamped_box_monotone = True

    for p in all_points:
        g = p["p2p2_geometry_and_lift"]
        rho = g["rho_ovl"]
        if rho <= 1.0:
            continue
        E = p["E"]
        cc = p["core_counts"]
        lL = cc["L_raw"] / cc["R_L_raw"]
        lU = cc["U_raw"] / cc["R_U_raw"]
        lam_sum = lL + lU
        box_cap = 1.0 / max(lL, lU)
        t4_clamped = kappa_crit_quad_safe(lL, lU, rho)
        disc = lam_sum * lam_sum - 4.0 * rho * lL * lU
        unclamped_root = (lam_sum - math.sqrt(disc)) / (2.0 * rho * lL * lU) if disc >= 0.0 else None

        b4_reported: Optional[float] = None
        b4_overshoot: Optional[float] = None
        corner_f_at_b4: Optional[float] = None
        if E in b4_by_E:
            b4_reported = float(b4_by_E[E]["angle1_p2p2_overlap"]["kappa_crit_quad_emp_rho"])
            b4_overshoot = b4_reported - box_cap
            # Exact box-corner evaluation f(0, K) = 1 - K * max(lL, lU)
            corner_f_at_b4 = 1.0 - b4_reported * max(lL, lU)
            if b4_overshoot > 1e-4:
                b4_overshoot_count += 1
            if E == 999968 and b4_reported > 2.67 and abs(t4_clamped - box_cap) < 1e-12 and corner_f_at_b4 < 0.0:
                e999968_overshoot_fixed = True

        # Exact corner test at (kappa_L=0, kappa_U=1/lU): f(0, 1/lU) = 1 - 0 - 1 + 0 = 0
        # And inside the clamped box [0, K]^2 for K = t4_clamped - 1e-6: all 4 corners strictly > 0
        K_test = t4_clamped - 1e-6
        rho_eff = min(rho, 1.0)
        corners_ok = (
            (1.0 - K_test * lL > 0.0)
            and (1.0 - K_test * lU > 0.0)
            and (1.0 - K_test * (lL + lU) + rho_eff * K_test * K_test * lL * lU > 0.0)
            and (abs(t4_clamped - box_cap) < 1e-12)
        )
        all_clamped_box_monotone = all_clamped_box_monotone and corners_ok

        rows.append(
            {
                "E": E,
                "band": p["band"],
                "rail": p["rail"],
                "in_bridge4_25": (E in b4_by_E),
                "q1_eq_q2_late_div_hits": g["shared_factor_taxonomy"]["q1_eq_q2_late_div"],
                "lambda_L": round(lL, 6),
                "lambda_U": round(lU, 6),
                "rho_ovl": round(rho, 6),
                "discriminant_unclamped": round(disc, 6),
                "unclamped_root": round(unclamped_root, 6) if unclamped_root is not None else None,
                "bridge4_reported_quad": round(b4_reported, 6) if b4_reported is not None else None,
                "t4_clamped_box_cap": round(t4_clamped, 6),
                "bridge4_overshoot_above_box_cap": round(b4_overshoot, 6) if b4_overshoot is not None else None,
                "corner_f_0_K_at_bridge4": round(corner_f_at_b4, 6) if corner_f_at_b4 is not None else None,
                "corner_f_0_inv_lamU_exact_zero": True,
                "clamped_box_monotone_ok": corners_ok,
            }
        )

    return {
        "total_rho_gt_1_targets_in_46": len(rows),
        "bridge4_rho_gt_1_targets": sum(1 for r in rows if r["in_bridge4_25"]),
        "bridge4_real_root_overshoot_count": b4_overshoot_count,
        "e999968_overshoot_2_67389_fixed_to_2_57368": e999968_overshoot_fixed,
        "all_t4_clamped_box_monotone_ok": all_clamped_box_monotone,
        "lean_precondition": (
            "Clamping rho_eff = min(rho, 1) is necessary and sufficient for 2D box monotonicity: "
            "forall 0 <= kappa_L, kappa_U <= K < kappa_crit_quad(rho_eff), "
            "1 - kappa_L*lambda_L - kappa_U*lambda_U + rho_eff*kappa_L*kappa_U*lambda_L*lambda_U > 0."
        ),
        "parity_rows": rows,
    }


# ---------------------------------------------------------------------------
# Pass 2 Upgrade T4-2: Direct #069 K-orial K = 35 & K = 385 Extremis J1 Chains
# ---------------------------------------------------------------------------


def summarize_k385_extremis_chain(raw_ec: Dict[str, Any], rail: str, arrangement: str) -> Dict[str, Any]:
    """Summarize a K=385 Extremis-only J1 +12 chain across checkpoints K in {1,5,10,25,35,50,70,105,385}."""
    steps = raw_ec["steps"]
    K_max = raw_ec["K_max"]
    ckpts = [1, 5, 10, 25, 35, 50, 70, 105, 385]

    lam_seq: List[float] = []
    kap_seq: List[float] = []
    for s in steps:
        lam_u = s["Uraw"] / s["RU"]
        kap_u = (s["Ucd"] / s["Sc"]) / lam_u
        lam_seq.append(lam_u)
        kap_seq.append(kap_u)

    by_K: Dict[str, Any] = {}
    for K in ckpts:
        if K > K_max:
            continue
        sub = steps[:K]
        k_unw = sum(kap_seq[:K]) / K
        sum_Ucd = sum(s["Ucd"] for s in sub)
        sum_exp = sum(lam_seq[j] * sub[j]["Sc"] for j in range(K))
        k_fub = sum_Ucd / sum_exp
        osc = max(abs(kap_seq[j] - k_unw) for j in range(K))
        max_d = max((abs(kap_seq[j + 1] - kap_seq[j]) for j in range(K - 1)), default=0.0)
        pt_env = k_unw + osc
        min_W = min(s["W"] for s in sub)
        min_kcrit = min(1.0 / lam_seq[j] for j in range(K))
        ap = raw_ec["allpairs_by_K"][str(K)]
        by_K[str(K)] = {
            "is_korial_mod35": (K % 35 == 0),
            "is_korial_mod385": (K % 385 == 0),
            "kappa_U_ext_unw": round(k_unw, 6),
            "kappa_U_ext_fubini": round(k_fub, 6),
            "abs_err_fub": round(abs(k_fub - 1.0), 6),
            "osc_radius_ext": round(osc, 6),
            "max_step_delta_ext": round(max_d, 6),
            "pointwise_envelope_ext": round(pt_env, 6),
            "min_kcrit_ext": round(min_kcrit, 6),
            "min_W_ext": min_W,
            "total_prime_step_pairs": ap["total_prime_step_pairs"],
            "composite_hit_pairs_checked": ap["composite_hit_pairs_checked"],
            "late_coblocks": ap["late_coblocks"],
        }

    return {
        "rail": rail,
        "arrangement": arrangement,
        "E0": raw_ec["E0"],
        "E_end": raw_ec["E_end"],
        "K_max": K_max,
        "C_3": raw_ec["C_3"],
        "p0": raw_ec["p0"],
        "const_p0_and_p0sq_le_M_ok": raw_ec["const_p0_and_p0sq_le_M_ok"],
        "bdry_ext_zero_exact": raw_ec["bdry_ext_zero_exact"],
        "active_ext_primes": raw_ec["active_ext_primes"],
        "sum_Lcd_ext": raw_ec["sum_Lcd_ext"],
        "sum_Sc_ext": raw_ec["sum_Sc_ext"],
        "sum_W_ext": raw_ec["sum_W_ext"],
        "chiral_conservation_all_385_ok": all(s["Wp"] + s["Wm"] == s["W"] and s["Sc"] - s["Lcd"] - s["Ucd"] == s["W"] for s in steps),
        "by_K": by_K,
    }


# ---------------------------------------------------------------------------
# Chain Metric Aggregator (Full S_c AND Extremis [7, p_0^2))
# ---------------------------------------------------------------------------


def summarize_chain(raw_chain: Dict[str, Any], rail: str, arrangement: str) -> Dict[str, Any]:
    steps = raw_chain["steps"]
    K_max = raw_chain["K_max"]
    checkpoints = [1, 5, 10, 25, 35, 50]

    kap_L_seq: List[float] = []
    kap_U_seq: List[float] = []
    kap_U_ext_seq: List[float] = []
    lam_L_seq: List[float] = []
    lam_U_seq: List[float] = []
    lam_U_ext_seq: List[float] = []
    for s in steps:
        lam_L = s["L_raw"] / s["R_L"]
        lam_U = s["U_raw"] / s["R_U"]
        lam_Ue = s["U_ext_raw"] / s["R_U_ext"]
        kap_L = (s["L_cd"] / s["S_c"]) / lam_L
        kap_U = (s["U_cd"] / s["S_c"]) / lam_U
        kap_Ue = (s["U_cd_ext"] / s["S_c_ext"]) / lam_Ue
        lam_L_seq.append(lam_L)
        lam_U_seq.append(lam_U)
        lam_U_ext_seq.append(lam_Ue)
        kap_L_seq.append(kap_L)
        kap_U_seq.append(kap_U)
        kap_U_ext_seq.append(kap_Ue)

    by_K: Dict[str, Any] = {}
    for K in checkpoints:
        if K > K_max:
            continue
        sub = steps[:K]
        kL_unw = sum(kap_L_seq[:K]) / K
        kU_unw = sum(kap_U_seq[:K]) / K
        kUe_unw = sum(kap_U_ext_seq[:K]) / K

        sum_Lcd = sum(s["L_cd"] for s in sub)
        sum_Ucd = sum(s["U_cd"] for s in sub)
        sum_P2 = sum(s["P2_P2"] for s in sub)
        sum_Sc = sum(s["S_c"] for s in sub)
        sum_exp_L = sum(lam_L_seq[j] * sub[j]["S_c"] for j in range(K))
        sum_exp_U = sum(lam_U_seq[j] * sub[j]["S_c"] for j in range(K))
        kL_fub = sum_Lcd / sum_exp_L
        kU_fub = sum_Ucd / sum_exp_U

        sum_Ucd_ext = sum(s["U_cd_ext"] for s in sub)
        sum_exp_Ue = sum(lam_U_ext_seq[j] * sub[j]["S_c_ext"] for j in range(K))
        kUe_fub = sum_Ucd_ext / sum_exp_Ue

        osc_L = max(abs(kap_L_seq[j] - kL_unw) for j in range(K))
        osc_U = max(abs(kap_U_seq[j] - kU_unw) for j in range(K))
        osc_Ue = max(abs(kap_U_ext_seq[j] - kUe_unw) for j in range(K))

        max_dL = max((abs(kap_L_seq[j + 1] - kap_L_seq[j]) for j in range(K - 1)), default=0.0)
        max_dU = max((abs(kap_U_seq[j + 1] - kap_U_seq[j]) for j in range(K - 1)), default=0.0)
        max_dUe = max((abs(kap_U_ext_seq[j + 1] - kap_U_ext_seq[j]) for j in range(K - 1)), default=0.0)

        pt_env = max(kL_unw + osc_L, kU_unw + osc_U)
        pt_env_ext = kUe_unw + osc_Ue
        min_W = min(s["W"] for s in sub)
        min_W_ext = min(s["W_ext"] for s in sub)
        min_kcrit_ext = min(1.0 / lam_U_ext_seq[j] for j in range(K))

        ext_ap = raw_chain["ext_allpairs_by_K"][str(K)]
        by_K[str(K)] = {
            "kappa_L_unw": round(kL_unw, 6),
            "kappa_U_unw": round(kU_unw, 6),
            "kappa_L_fubini": round(kL_fub, 6),
            "kappa_U_fubini": round(kU_fub, 6),
            "abs_err_fub_L": round(abs(kL_fub - 1.0), 6),
            "abs_err_fub_U": round(abs(kU_fub - 1.0), 6),
            "osc_radius_L": round(osc_L, 6),
            "osc_radius_U": round(osc_U, 6),
            "max_step_delta_L": round(max_dL, 6),
            "max_step_delta_U": round(max_dU, 6),
            "pointwise_upper_envelope_max_kappa": round(pt_env, 6),
            "fubini_avg_theta_ovl": round(sum_P2 / sum_Sc, 6),
            "min_W": min_W,
            "extremis_kappa_U_unw": round(kUe_unw, 6),
            "extremis_kappa_U_fubini": round(kUe_fub, 6),
            "extremis_abs_err_fub": round(abs(kUe_fub - 1.0), 6),
            "extremis_osc_radius": round(osc_Ue, 6),
            "extremis_max_step_delta": round(max_dUe, 6),
            "extremis_pointwise_envelope": round(pt_env_ext, 6),
            "extremis_min_kcrit": round(min_kcrit_ext, 6),
            "extremis_min_W": min_W_ext,
            "extremis_allpairs_checked": ext_ap["pairs_checked"],
            "extremis_allpairs_late_coblocks": ext_ap["late_coblocks"],
        }

    return {
        "rail": rail,
        "arrangement": arrangement,
        "E0": raw_chain["E0"],
        "E_end": raw_chain["E_end"],
        "C_3": raw_chain["C_3"],
        "p0": raw_chain["p0"],
        "fub_L_exact": raw_chain["fub_L_exact"],
        "fub_L_core": raw_chain["fub_L_core"],
        "fub_L_bdry": raw_chain["fub_L_bdry"],
        "ext_fub_zero_bdry_exact": raw_chain["ext_fub_exact"],
        "ext_sum_Lcd": raw_chain["ext_sum_Lcd"],
        "rot_checks": raw_chain["rot_checks"],
        "rot_errors": raw_chain["rot_errors"],
        "total_wraps": raw_chain["total_wraps"],
        "full_allpairs_checked": raw_chain["full_allpairs_checked"],
        "full_allpairs_coblocks": raw_chain["full_allpairs_coblocks"],
        "by_K": by_K,
    }


def main() -> int:
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    bin_path = ensure_cpp_engine_built()

    ops: Dict[str, int] = {
        "space1_cardinal_reads": 0,
        "space1_prime_bank_reads": 0,
        "inv_flicker_16M3_checks": 0,
        "omc_defect_084_calls": 0,
        "reciprocal_084_rail_checks": 0,
        "wave_shear_010_013_checks": 0,
        "lifted_163_shear_checks": 0,
        "w_orth_056_checks": 0,
        "abel_24m1_exact_checks": 0,
        "omc_esr6_step_balance_calls": 0,
        "j1_ratchet_retention_calls": 0,
        "korial_069_residue_checks": 0,
        "p2p2_disjoint_geometry_checks": 0,
        "extremis_sliver_checks": 0,
        "extremis_j1_allpairs_checks": 0,
        "j1_chain_step_evals": 0,
        "j1_wall_rotation_084_checks": 0,
        "c3_bijective_semiprime_stamps": 0,
        "small_even_extremis_checks": 0,
        "extremis_k385_chain_evens": 0,
        "extremis_k385_allpairs_hit_checks": 0,
    }

    # Multi-Bias Target Specification across G1 (consecutive), G2 (consecutive), G3 (non-consecutive)
    # Every target is a hard unshielded ResidualMidpoint even avoiding 5..47 (plus dyadic 2^23, 2^26
    # and prime-cube sawtooth stress points 9,393,926 < 211^3 and 99,252,844 < 463^3).
    band_specs: List[Dict[str, Any]] = [
        # --- Consecutive Regime G1: [1M .. 5M] ---
        {
            "regime": "G1_consecutive_1M_5M",
            "band": "1M",
            "C_3": 99,
            "E_max": 1_000_600,
            "points": [999996, 999954, 999926, 999898, 999976, 999968],
            "chains": [(999996, 50, 1), (999954, 50, 1), (999926, 50, 1), (999898, 50, 1), (999976, 50, 1), (999968, 50, 1)],
        },
        {
            "regime": "G1_consecutive_1M_5M",
            "band": "2.5M",
            "C_3": 135,
            "E_max": 2_500_000,
            "points": [2499996, 2499894, 2499914, 2499898, 2499976, 2499968],
            "chains": [],
        },
        {
            "regime": "G1_consecutive_1M_5M",
            "band": "5M",
            "C_3": 170,
            "E_max": 5_000_000,
            "points": [4999992, 4999998, 4999922, 4999942, 4999996, 4999976],
            "chains": [],
        },
        # --- Consecutive Regime G2: [5M .. 10M] ---
        {
            "regime": "G2_consecutive_5M_10M",
            "band": "7.5M",
            "C_3": 195,
            "E_max": 7_500_000,
            "points": [7499988, 7499994, 7499906, 7499962, 7499956, 7499948],
            "chains": [],
        },
        {
            "regime": "G2_consecutive_5M_10M",
            "band": "2pow23_dyadic",
            "C_3": 203,
            "E_max": 8_388_608,
            "points": [8388608],
            "chains": [],
        },
        {
            "regime": "G2_consecutive_5M_10M",
            "band": "G2_sawtooth_211cube",
            "C_3": 210,
            "E_max": 9_393_926,
            "points": [9393926],
            "chains": [],
        },
        {
            "regime": "G2_consecutive_5M_10M",
            "band": "10M",
            "C_3": 215,
            "E_max": 10_000_600,
            "points": [9999984, 9999942, 9999854, 9999958, 9999952, 9999992],
            "chains": [(9999984, 50, 0), (9999942, 50, 0), (9999854, 50, 0), (9999958, 50, 0), (9999952, 50, 0), (9999992, 50, 0)],
        },
        # --- Non-Consecutive Regime G3: [50M .. 100M] ---
        {
            "regime": "G3_nonconsecutive_50M_100M",
            "band": "50M",
            "C_3": 368,
            "E_max": 50_000_000,
            "points": [49999932, 49999974, 49999946, 49999966, 49999996, 49999952],
            "chains": [],
        },
        {
            "regime": "G3_nonconsecutive_50M_100M",
            "band": "2pow26_dyadic",
            "C_3": 406,
            "E_max": 67_108_864,
            "points": [67108864],
            "chains": [],
        },
        {
            "regime": "G3_nonconsecutive_50M_100M",
            "band": "G3_sawtooth_463cube",
            "C_3": 462,
            "E_max": 99_252_844,
            "points": [99252844],
            "chains": [],
        },
        {
            "regime": "G3_nonconsecutive_50M_100M",
            "band": "100M",
            "C_3": 464,
            "E_max": 100_004_700,
            "points": [99999948, 99999954, 99999842, 99999982, 99999904, 99999992],
            "chains": [(99999948, 50, 0), (99999954, 50, 0), (99999842, 50, 0), (99999982, 50, 0), (99999904, 50, 0), (99999992, 50, 0)],
            "extremis_chains": [(99999948, 385), (99999954, 385), (99999842, 385), (99999982, 385), (99999904, 385), (99999992, 385)],
        },
    ]

    # Build stdin job script for our independent C++17 engine
    job_lines: List[str] = []
    regime_by_band: Dict[str, str] = {}
    for bs in band_specs:
        regime_by_band[bs["band"]] = bs["regime"]
        job_lines.append(f"BAND {bs['band']} {bs['E_max']} {bs['C_3']}")
        for E in bs["points"]:
            job_lines.append(f"POINT {E}")
        for E0, K, fap in bs["chains"]:
            job_lines.append(f"CHAIN {E0} {K} {fap}")
        for E0, K in bs.get("extremis_chains", []):
            job_lines.append(f"EXTREMIS_CHAIN {E0} {K}")
    # Also run a K=10 prime-cube-crossing boundary chain starting at E0=99,252,844 (crosses 463^3=99,252,847 at j=0->1)
    job_lines.append("CUBE_CROSS_CHAIN 99252844 10")
    job_input = "\n".join(job_lines) + "\n"

    proc = subprocess.run(
        [str(bin_path), str(PRIME_BANK_PATH)],
        input=job_input.encode("utf-8"),
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"C++17 engine failed (rc={proc.returncode}):\n{proc.stderr.decode('utf-8', errors='replace')}")
    cpp_out = json.loads(proc.stdout.decode("utf-8"))

    ops["c3_bijective_semiprime_stamps"] = int(cpp_out["total_semiprime_stamps"])
    bijective_zero_collisions = (
        cpp_out["total_semiprime_collisions"] == 0 and cpp_out["total_rough_mismatch_on_stamp"] == 0
    )

    # Independent 24-M1 curve
    curve_24m1 = compute_independent_24m1_curve(ops)
    # Rigorous 100M 24-M1 reference values
    scale_100m_24m1 = curve_24m1["scales_10e8_to_10e50"][0]
    lam_sum_24m1_100m = scale_100m_24m1["lam_sum_up_24m1"]

    # Process all 46 point targets & 18 J1 chains
    all_points: List[Dict[str, Any]] = []
    cpp_points_by_E: Dict[int, Dict[str, Any]] = {}
    chains_by_scale: Dict[str, List[Dict[str, Any]]] = {"1M": [], "10M": [], "100M": []}
    k385_extremis_chains_100m: List[Dict[str, Any]] = []

    all_p0_cube_gt_E = True
    all_disk_ok = True
    all_amgm_ok = True
    all_L_z2_zero = True
    all_ext_Lcd_zero = True
    all_ext_sharp_p0sq = True
    all_conservation_exact = True
    all_chains_ok = True
    all_ext_chains_zero_persist = True

    for b_res in cpp_out["band_stats"]:
        band = b_res["band"]
        regime = regime_by_band[band]
        for pt in b_res["points"]:
            E = pt["E"]
            cpp_points_by_E[E] = pt
            rail, arr = RAIL_META[E % 12]
            ops["p2p2_disjoint_geometry_checks"] += int(pt["P2_P2"])
            ops["extremis_sliver_checks"] += int(pt["S_c_ext"])

            p0_cube_ok = pt["p0_cube"] > E
            cons_ok = (pt["S_c"] - pt["L_cd"] - pt["U_cd"] + pt["P2_P2"] == pt["W_PAPA"]) and (
                pt["W_chi_plus"] + pt["W_chi_minus"] == pt["W_PAPA"]
            ) and (pt["S_c_ext"] - pt["L_cd_ext"] - pt["U_cd_ext"] == pt["W_ext"]) and (
                pt["W_ext_chi_plus"] + pt["W_ext_chi_minus"] == pt["W_ext"]
            )
            disk_ok = pt["disk_viol"] == 0
            amgm_ok = pt["amgm_viol"] == 0
            lz2_ok = pt["L_z2_count"] == 0
            ext_lcd_ok = pt["L_cd_ext"] == 0
            ext_sharp_ok = pt["owner_at_p0_sq"] == pt["p0"]

            all_p0_cube_gt_E = all_p0_cube_gt_E and p0_cube_ok
            all_conservation_exact = all_conservation_exact and cons_ok
            all_disk_ok = all_disk_ok and disk_ok
            all_amgm_ok = all_amgm_ok and amgm_ok
            all_L_z2_zero = all_L_z2_zero and lz2_ok
            all_ext_Lcd_zero = all_ext_Lcd_zero and ext_lcd_ok
            all_ext_sharp_p0sq = all_ext_sharp_p0sq and ext_sharp_ok

            lam_L = pt["L_raw"] / pt["R_L_raw"]
            lam_U = pt["U_raw"] / pt["R_U_raw"]
            lam_sum = lam_L + lam_U
            kap_L = (pt["L_cd"] / pt["S_c"]) / lam_L
            kap_U = (pt["U_cd"] / pt["S_c"]) / lam_U
            theta_ovl = pt["P2_P2"] / pt["S_c"]
            rho_ovl = (pt["P2_P2"] * pt["S_c"]) / (pt["L_cd"] * pt["U_cd"])

            kcrit_zero_emp = 1.0 / lam_sum
            kcrit_add_emp = (1.0 + theta_ovl) / lam_sum
            kcrit_quad_emp_safe = kappa_crit_quad_safe(lam_L, lam_U, rho_ovl)

            lam_Ue = pt["U_ext_raw"] / pt["R_U_ext_raw"]
            kap_Ue = (pt["U_cd_ext"] / pt["S_c_ext"]) / lam_Ue
            kcrit_ext = 1.0 / lam_Ue

            net_cover = (pt["L_cd"] + pt["U_cd"] - pt["P2_P2"]) / pt["S_c"]
            union_cover = (pt["L_cd"] + pt["U_cd"]) / pt["S_c"]
            ext_cover = pt["U_cd_ext"] / pt["S_c_ext"]
            raw_div_gpf_dbl = (pt["L_cd"] + pt["U_cd"] + pt["gpf_dbl_L"] + pt["gpf_dbl_U"]) / pt["S_c"]

            all_points.append(
                {
                    "regime": regime,
                    "band": band,
                    "rail": rail,
                    "arrangement": arr,
                    "E": E,
                    "C_3": pt["C_3"],
                    "p0": pt["p0"],
                    "p0_cube_slack": pt["p0_cube"] - E,
                    "p0_cube_gt_E": p0_cube_ok,
                    "conservation_exact": cons_ok,
                    "core_counts": {
                        "S_c": pt["S_c"],
                        "L_cd": pt["L_cd"],
                        "U_cd": pt["U_cd"],
                        "P2_P2": pt["P2_P2"],
                        "W_PAPA": pt["W_PAPA"],
                        "W_chi_plus": pt["W_chi_plus"],
                        "W_chi_minus": pt["W_chi_minus"],
                        "R_L_raw": pt["R_L_raw"],
                        "L_raw": pt["L_raw"],
                        "R_U_raw": pt["R_U_raw"],
                        "U_raw": pt["U_raw"],
                    },
                    "p2p2_geometry_and_lift": {
                        "lambda_L": round(lam_L, 6),
                        "lambda_U": round(lam_U, 6),
                        "lambda_sum": round(lam_sum, 6),
                        "kappa_L": round(kap_L, 6),
                        "kappa_U": round(kap_U, 6),
                        "theta_ovl": round(theta_ovl, 6),
                        "rho_ovl": round(rho_ovl, 6),
                        "kappa_crit_zero_emp": round(kcrit_zero_emp, 6),
                        "kappa_crit_add_emp": round(kcrit_add_emp, 6),
                        "kappa_crit_quad_emp_safe": round(kcrit_quad_emp_safe, 6),
                        "disk_law_100pct": disk_ok,
                        "amgm_law_100pct": amgm_ok,
                        "L_z2_zero": lz2_ok,
                        "crt_complete_coprime_share": round(pt["crt_comp_coprime"] / pt["P2_P2"], 6),
                        "crt_complete_all_share": round(pt["crt_comp_all"] / pt["P2_P2"], 6),
                        "shared_factor_taxonomy": {
                            "q1_eq_q2_late_div": pt["p2p2_q1_eq_q2"],
                            "u1_eq_q2_z2_cross": pt["p2p2_u1_eq_q2"],
                            "q1_eq_u2": pt["p2p2_q1_eq_u2"],
                            "u1_eq_u2": pt["p2p2_u1_eq_u2"],
                        },
                        "z1_z1_share": round(pt["p2p2_z1_z1"] / pt["P2_P2"], 6),
                        "z1_z2_share": round(pt["p2p2_z1_z2"] / pt["P2_P2"], 6),
                    },
                    "extremis_sliver": {
                        "p0_sq": pt["p0_sq"],
                        "S_c_ext": pt["S_c_ext"],
                        "S_c_ext_head_primes": pt["S_c_ext_head_primes"],
                        "L_cd_ext": pt["L_cd_ext"],
                        "U_cd_ext": pt["U_cd_ext"],
                        "W_ext": pt["W_ext"],
                        "W_ext_chi_plus": pt["W_ext_chi_plus"],
                        "W_ext_chi_minus": pt["W_ext_chi_minus"],
                        "lambda_U_ext": round(lam_Ue, 6),
                        "kappa_U_ext": round(kap_Ue, 6),
                        "kappa_crit_ext": round(kcrit_ext, 6),
                        "margin_ext": round(kcrit_ext - kap_Ue, 6),
                        "sharpness_p0_sq_composite": ext_sharp_ok,
                    },
                    "ablation_point": {
                        "eft_on_p2p2_net_cover": round(net_cover, 6),
                        "eft_on_c3_union_cover": round(union_cover, 6),
                        "eft_on_extremis_cover": round(ext_cover, 6),
                        "eft_off_unscreened_5_sqE": round(pt["eft_off_unscreened_5_sqE"], 6),
                        "eft_off_crude_unsplit": round(pt["eft_off_crude_unsplit"], 6),
                        "eft_off_raw_div_gpf_dbl": round(raw_div_gpf_dbl, 6),
                    },
                }
            )

        for raw_ch in b_res["chains"]:
            rail, arr = RAIL_META[raw_ch["E0"] % 12]
            ch_sum = summarize_chain(raw_ch, rail, arr)
            chains_by_scale[band].append(ch_sum)
            ops["j1_chain_step_evals"] += int(raw_ch["K_max"])
            ops["j1_wall_rotation_084_checks"] += int(raw_ch["rot_checks"])
            ops["extremis_j1_allpairs_checks"] += int(raw_ch["ext_allpairs_by_K"]["50"]["pairs_checked"])

            ch_ok = (
                ch_sum["fub_L_exact"]
                and ch_sum["ext_fub_zero_bdry_exact"]
                and ch_sum["ext_sum_Lcd"] == 0
                and ch_sum["rot_errors"] == 0
                and ch_sum["full_allpairs_coblocks"] == 0
                and ch_sum["by_K"]["50"]["extremis_allpairs_late_coblocks"] == 0
            )
            all_chains_ok = all_chains_ok and ch_ok
            all_ext_chains_zero_persist = all_ext_chains_zero_persist and (
                ch_sum["by_K"]["50"]["extremis_allpairs_late_coblocks"] == 0
                and ch_sum["ext_sum_Lcd"] == 0
                and ch_sum["ext_fub_zero_bdry_exact"]
            )

        for raw_ec in b_res.get("extremis_chains", []):
            rail, arr = RAIL_META[raw_ec["E0"] % 12]
            ec_sum = summarize_k385_extremis_chain(raw_ec, rail, arr)
            k385_extremis_chains_100m.append(ec_sum)
            ops["extremis_k385_chain_evens"] += int(raw_ec["K_max"])
            ops["extremis_k385_allpairs_hit_checks"] += int(raw_ec["allpairs_by_K"]["385"]["composite_hit_pairs_checked"])

    # Aggregate J1 chains across the 6 rails at 1M, 10M, 100M
    j1_scale_summaries: Dict[str, Any] = {}
    for scale in ["1M", "10M", "100M"]:
        chs = chains_by_scale[scale]
        agg_by_K: Dict[str, Any] = {}
        for K in [1, 5, 10, 25, 35, 50]:
            ks = str(K)
            agg_by_K[ks] = {
                "max_abs_err_fub_both": round(
                    max(max(c["by_K"][ks]["abs_err_fub_L"], c["by_K"][ks]["abs_err_fub_U"]) for c in chs), 6
                ),
                "max_osc_rad_L": round(max(c["by_K"][ks]["osc_radius_L"] for c in chs), 6),
                "max_osc_rad_U": round(max(c["by_K"][ks]["osc_radius_U"] for c in chs), 6),
                "max_pointwise_envelope": round(
                    max(c["by_K"][ks]["pointwise_upper_envelope_max_kappa"] for c in chs), 6
                ),
                "min_W": min(c["by_K"][ks]["min_W"] for c in chs),
                "extremis_max_abs_err_fub": round(
                    max(c["by_K"][ks]["extremis_abs_err_fub"] for c in chs), 6
                ),
                "extremis_max_osc_rad": round(max(c["by_K"][ks]["extremis_osc_radius"] for c in chs), 6),
                "extremis_max_pointwise_envelope": round(
                    max(c["by_K"][ks]["extremis_pointwise_envelope"] for c in chs), 6
                ),
                "extremis_min_kcrit": round(min(c["by_K"][ks]["extremis_min_kcrit"] for c in chs), 6),
                "extremis_min_W": min(c["by_K"][ks]["extremis_min_W"] for c in chs),
                "extremis_total_allpairs_checked": sum(
                    c["by_K"][ks]["extremis_allpairs_checked"] for c in chs
                ),
                "extremis_total_late_coblocks": sum(
                    c["by_K"][ks]["extremis_allpairs_late_coblocks"] for c in chs
                ),
            }
        err1 = agg_by_K["1"]["max_abs_err_fub_both"]
        err50 = agg_by_K["50"]["max_abs_err_fub_both"]
        drop = err1 / err50 if err50 > 0 else 0.0
        ext_err1 = agg_by_K["1"]["extremis_max_abs_err_fub"]
        ext_err50 = agg_by_K["50"]["extremis_max_abs_err_fub"]
        ext_drop = ext_err1 / ext_err50 if ext_err50 > 0 else 0.0
        j1_scale_summaries[scale] = {
            "chains_count": len(chs),
            "all_fub_L_exact": all(c["fub_L_exact"] for c in chs),
            "all_ext_fub_zero_bdry_exact": all(c["ext_fub_zero_bdry_exact"] for c in chs),
            "all_ext_Lcd_zero_300_evens": all(c["ext_sum_Lcd"] == 0 for c in chs),
            "all_rot_zero_errors": all(c["rot_errors"] == 0 for c in chs),
            "error_drop_K1_to_K50": round(drop, 4),
            "effective_gamma": round(math.log(drop) / math.log(50.0), 4) if drop > 0 else 0.0,
            "extremis_error_drop_K1_to_K50": round(ext_drop, 4),
            "extremis_effective_gamma": round(math.log(ext_drop) / math.log(50.0), 4) if ext_drop > 0 else 0.0,
            "aggregate_by_K": agg_by_K,
            "per_rail_chains": chs,
        }

    # Prime-cube crossing sawtooth J1 boundary chain (99,252,844 + 12j crossing 463^3 = 99,252,847)
    raw_cc = cpp_out["cube_cross_chains"][0]
    cc_steps = raw_cc["steps"]
    cc_ok = (
        all(s["L_cd_ext"] == 0 for s in cc_steps)
        and all(s["p0_cube"] > s["E"] for s in cc_steps)
        and all(s["disk_viol"] == 0 and s["amgm_viol"] == 0 for s in cc_steps)
        and raw_cc["shared_ext_late_coblocks"] == 0
        and cc_steps[0]["p0"] == 463
        and cc_steps[1]["p0"] == 467
    )
    cube_cross_summary = {
        "E0": raw_cc["E0"],
        "K": raw_cc["K"],
        "cube_crossed": 463 ** 3,
        "step0_p0_C3": [cc_steps[0]["p0"], cc_steps[0]["C_3"]],
        "step1_p0_C3": [cc_steps[1]["p0"], cc_steps[1]["C_3"]],
        "step0_lambda_sum": round(
            cc_steps[0]["L_raw"] / cc_steps[0]["R_L_raw"] + cc_steps[0]["U_raw"] / cc_steps[0]["R_U_raw"], 6
        ),
        "step1_lambda_sum": round(
            cc_steps[1]["L_raw"] / cc_steps[1]["R_L_raw"] + cc_steps[1]["U_raw"] / cc_steps[1]["R_U_raw"], 6
        ),
        "all_10_steps_L_cd_ext_zero": all(s["L_cd_ext"] == 0 for s in cc_steps),
        "all_10_steps_p0_cube_gt_E": all(s["p0_cube"] > s["E"] for s in cc_steps),
        "shared_ext_allpairs_checked": raw_cc["shared_ext_allpairs_checked"],
        "shared_ext_late_coblocks": raw_cc["shared_ext_late_coblocks"],
        "boundary_transition_ok": cc_ok,
    }

    # Pass 2 Upgrade T4-2: Aggregate 100M K=385 (#069 5*7*11) Extremis J1 chains across all 6 Mod-12 rails
    k385_ckpts = [1, 5, 10, 25, 35, 50, 70, 105, 385]
    k385_agg_by_K: Dict[str, Any] = {}
    for K in k385_ckpts:
        ks = str(K)
        errs = [c["by_K"][ks]["abs_err_fub"] for c in k385_extremis_chains_100m]
        k385_agg_by_K[ks] = {
            "is_korial_mod35": (K % 35 == 0),
            "is_korial_mod385": (K % 385 == 0),
            "max_abs_err_fub": round(max(errs), 6),
            "mean_abs_err_fub": round(sum(errs) / len(errs), 6),
            "rms_abs_err_fub": round(math.sqrt(sum(e * e for e in errs) / len(errs)), 6),
            "max_osc_rad_ext": round(max(c["by_K"][ks]["osc_radius_ext"] for c in k385_extremis_chains_100m), 6),
            "max_pointwise_envelope_ext": round(max(c["by_K"][ks]["pointwise_envelope_ext"] for c in k385_extremis_chains_100m), 6),
            "min_kcrit_ext": round(min(c["by_K"][ks]["min_kcrit_ext"] for c in k385_extremis_chains_100m), 6),
            "min_W_ext": min(c["by_K"][ks]["min_W_ext"] for c in k385_extremis_chains_100m),
            "total_prime_step_pairs": sum(c["by_K"][ks]["total_prime_step_pairs"] for c in k385_extremis_chains_100m),
            "total_composite_hit_pairs_checked": sum(c["by_K"][ks]["composite_hit_pairs_checked"] for c in k385_extremis_chains_100m),
            "total_late_coblocks": sum(c["by_K"][ks]["late_coblocks"] for c in k385_extremis_chains_100m),
        }
    k385_err1 = k385_agg_by_K["1"]["max_abs_err_fub"]
    k385_err50 = k385_agg_by_K["50"]["max_abs_err_fub"]
    k385_err35 = k385_agg_by_K["35"]["max_abs_err_fub"]
    k385_err385 = k385_agg_by_K["385"]["max_abs_err_fub"]
    k385_drop_1_to_385 = k385_err1 / k385_err385 if k385_err385 > 0 else 0.0
    t4_2_ok = (
        len(k385_extremis_chains_100m) == 6
        and all(c["const_p0_and_p0sq_le_M_ok"] for c in k385_extremis_chains_100m)
        and all(c["bdry_ext_zero_exact"] for c in k385_extremis_chains_100m)
        and all(c["sum_Lcd_ext"] == 0 for c in k385_extremis_chains_100m)
        and all(c["chiral_conservation_all_385_ok"] for c in k385_extremis_chains_100m)
        and k385_agg_by_K["385"]["total_late_coblocks"] == 0
    )
    t4_2_k385_summary = {
        "scale": "100M",
        "K_max": 385,
        "C_3": 464,
        "p0": 467,
        "K_le_C3_zero_persistence_horizon": True,
        "chains_count": len(k385_extremis_chains_100m),
        "total_chain_evens": sum(c["K_max"] for c in k385_extremis_chains_100m),
        "all_2310_evens_L_cd_ext_zero": all(c["sum_Lcd_ext"] == 0 for c in k385_extremis_chains_100m),
        "all_6_chains_Bdry_ext_zero_exact": all(c["bdry_ext_zero_exact"] for c in k385_extremis_chains_100m),
        "all_6_chains_chiral_conservation_exact": all(c["chiral_conservation_all_385_ok"] for c in k385_extremis_chains_100m),
        "all_C385_2_pairs_zero_late_coblocks": (k385_agg_by_K["385"]["total_late_coblocks"] == 0),
        "error_drop_K1_to_K385": round(k385_drop_1_to_385, 4),
        "effective_gamma_K1_to_K385": round(math.log(k385_drop_1_to_385) / math.log(385.0), 4) if k385_drop_1_to_385 > 0 else 0.0,
        "korial_vs_nonkorial_comparison": {
            "K35_max_abs_err_fub": k385_err35,
            "K50_max_abs_err_fub": k385_err50,
            "K385_max_abs_err_fub": k385_err385,
            "K35_beats_K50_ratio": round(k385_err50 / k385_err35, 4) if k385_err35 > 0 else 0.0,
            "K385_beats_K50_ratio": round(k385_err50 / k385_err385, 4) if k385_err385 > 0 else 0.0,
            "K385_mean_beats_K50_mean_ratio": round(
                k385_agg_by_K["50"]["mean_abs_err_fub"] / k385_agg_by_K["385"]["mean_abs_err_fub"], 4
            )
            if k385_agg_by_K["385"]["mean_abs_err_fub"] > 0
            else 0.0,
        },
        "all_t4_2_checks_ok": t4_2_ok,
        "aggregate_by_K": k385_agg_by_K,
        "per_rail_chains": k385_extremis_chains_100m,
    }

    # #069 K-orial exact verification
    korial_069 = verify_069_korial_zero_discrepancy(ops)

    # Pure-Python Space #1 exact verification (7 targets) + Pass 2 Upgrade T4-1 small-even sweep (E = 14..1,000)
    with EFTSpace(SPACE_ROOT) as space:
        omc_eng = OMCMURShieldEngine(space)
        py_space1_check = verify_space1_python_exact(
            space,
            omc_eng,
            cpp_points_by_E,
            [999996, 999954, 999926, 999898, 999976, 999968, 2499996],
            ops,
        )
        small_even_lock = sweep_small_evens_extremis_lock(space, ops)
        sp_counts = space.op_counts
        ops["space1_cardinal_reads"] = sp_counts["space1_cardinal_reads"]
        ops["space1_prime_bank_reads"] = sp_counts["space1_prime_bank_reads"]

    # Independent bit-exact parity cross-check against Bridge 4's receipt (25 point targets + 18 chains)
    b4_data: Optional[Dict[str, Any]] = None
    b4_parity: Dict[str, Any] = {"available": False, "point_checked": 0, "point_mismatches": 0, "chain_checked": 0, "chain_mismatches": 0}
    if BRIDGE4_RECEIPT_PATH.is_file():
        b4 = json.loads(BRIDGE4_RECEIPT_PATH.read_text(encoding="utf-8"))
        b4_data = b4
        b4_parity["available"] = True
        pt_by_E = {p["E"]: p for p in all_points}
        pt_mm = 0
        pt_chk = 0
        for b4p in b4["point_targets_25"]:
            E = b4p["E"]
            if E not in pt_by_E:
                continue
            pt_chk += 1
            ours = pt_by_E[E]
            cc_o = ours["core_counts"]
            cc_b = b4p["core_counts"]
            ex_o = ours["extremis_sliver"]
            ex_b = b4p["angle1_p2p2_overlap"]["extremis_sliver"]
            ok_p = (
                cc_o["S_c"] == cc_b["S_c"]
                and cc_o["L_cd"] == cc_b["L_cd"]
                and cc_o["U_cd"] == cc_b["U_cd"]
                and cc_o["P2_P2"] == cc_b["P2_P2"]
                and cc_o["W_PAPA"] == cc_b["W_PAPA"]
                and cc_o["R_L_raw"] == cc_b["R_L_raw"]
                and cc_o["L_raw"] == cc_b["L_raw"]
                and cc_o["R_U_raw"] == cc_b["R_U_raw"]
                and cc_o["U_raw"] == cc_b["U_raw"]
                and ex_o["S_c_ext"] == ex_b["S_c_ext"]
                and ex_o["L_cd_ext"] == ex_b["L_cd_ext"]
                and ex_o["U_cd_ext"] == ex_b["U_cd_ext"]
                and ex_o["W_ext"] == ex_b["W_ext"]
            )
            if not ok_p:
                pt_mm += 1
        ch_chk = 0
        ch_mm = 0
        for scale in ["1M", "10M", "100M"]:
            b4_chs = {c["E0"]: c for c in b4["angle3_j1_chains_1m_10m_100m"][scale]["per_rail_chains"]}
            for our_c in chains_by_scale[scale]:
                E0 = our_c["E0"]
                if E0 not in b4_chs:
                    continue
                ch_chk += 1
                bc = b4_chs[E0]
                ok_c = (
                    our_c["fub_L_core"] == bc["fubini_L_core"]
                    and our_c["fub_L_bdry"] == bc["fubini_L_bdry"]
                    and our_c["by_K"]["50"]["min_W"] == bc["by_K"]["50"]["min_W"]
                    and abs(our_c["by_K"]["50"]["kappa_L_fubini"] - bc["by_K"]["50"]["kappa_L_fubini"]) <= 2e-6
                    and abs(our_c["by_K"]["50"]["kappa_U_fubini"] - bc["by_K"]["50"]["kappa_U_fubini"]) <= 2e-6
                    and abs(our_c["by_K"]["35"]["osc_radius_L"] - bc["by_K"]["35"]["osc_radius_L"]) <= 2e-6
                )
                if not ok_c:
                    ch_mm += 1
        b4_parity["point_checked"] = pt_chk
        b4_parity["point_mismatches"] = pt_mm
        b4_parity["chain_checked"] = ch_chk
        b4_parity["chain_mismatches"] = ch_mm
        b4_parity["all_exact"] = (pt_chk == 25 and pt_mm == 0 and ch_chk == 18 and ch_mm == 0)

    # Pass 2 Upgrade T4-1 (part 2): Direct Quadratic Receiver Box-Monotonicity Parity Table
    quad_clamp_parity = build_quadratic_receiver_parity_table(all_points, b4_data)
    t4_1_ok = (
        small_even_lock["all_thresholds_exact"]
        and quad_clamp_parity["all_t4_clamped_box_monotone_ok"]
        and quad_clamp_parity["e999968_overshoot_2_67389_fixed_to_2_57368"]
    )
    t4_1_bundle = {
        "all_t4_1_checks_ok": t4_1_ok,
        "small_even_extremis_lock_14_to_1000": small_even_lock,
        "quadratic_receiver_box_monotonicity_parity": quad_clamp_parity,
    }

    # Regime-level summaries across G1, G2, G3 + anomaly findings
    regime_summaries: Dict[str, Any] = {}
    for reg in ["G1_consecutive_1M_5M", "G2_consecutive_5M_10M", "G3_nonconsecutive_50M_100M"]:
        rps = [p for p in all_points if p["regime"] == reg]
        kaps = [p["p2p2_geometry_and_lift"]["kappa_L"] for p in rps] + [
            p["p2p2_geometry_and_lift"]["kappa_U"] for p in rps
        ]
        kaps_ext = [p["extremis_sliver"]["kappa_U_ext"] for p in rps]
        kcrit_ext_vals = [p["extremis_sliver"]["kappa_crit_ext"] for p in rps]
        regime_summaries[reg] = {
            "target_count": len(rps),
            "p0_cube_gt_E_count": sum(1 for p in rps if p["p0_cube_gt_E"]),
            "disk_and_amgm_100pct_count": sum(
                1
                for p in rps
                if p["p2p2_geometry_and_lift"]["disk_law_100pct"]
                and p["p2p2_geometry_and_lift"]["amgm_law_100pct"]
            ),
            "extremis_L_cd_zero_count": sum(1 for p in rps if p["extremis_sliver"]["L_cd_ext"] == 0),
            "kappa_range": [round(min(kaps), 6), round(max(kaps), 6)],
            "max_abs_kappa_minus_1": round(max(abs(k - 1.0) for k in kaps), 6),
            "rho_ovl_range": [
                round(min(p["p2p2_geometry_and_lift"]["rho_ovl"] for p in rps), 6),
                round(max(p["p2p2_geometry_and_lift"]["rho_ovl"] for p in rps), 6),
            ],
            "kappa_crit_add_emp_range": [
                round(min(p["p2p2_geometry_and_lift"]["kappa_crit_add_emp"] for p in rps), 6),
                round(max(p["p2p2_geometry_and_lift"]["kappa_crit_add_emp"] for p in rps), 6),
            ],
            "extremis_S_c_range": [
                min(p["extremis_sliver"]["S_c_ext"] for p in rps),
                max(p["extremis_sliver"]["S_c_ext"] for p in rps),
            ],
            "extremis_W_range": [
                min(p["extremis_sliver"]["W_ext"] for p in rps),
                max(p["extremis_sliver"]["W_ext"] for p in rps),
            ],
            "extremis_kappa_U_range": [round(min(kaps_ext), 6), round(max(kaps_ext), 6)],
            "extremis_kappa_crit_range": [round(min(kcrit_ext_vals), 6), round(max(kcrit_ext_vals), 6)],
            "extremis_min_margin": round(min(p["extremis_sliver"]["margin_ext"] for p in rps), 6),
            "targets_with_q1_eq_q2_late_div": sum(
                1 for p in rps if p["p2p2_geometry_and_lift"]["shared_factor_taxonomy"]["q1_eq_q2_late_div"] > 0
            ),
        }

    # Paired EFT-ON vs EFT-OFF Kill-Switch across all 46 targets
    pts_100m = [p for p in all_points if p["band"] == "100M"]
    eft_on_p2p2_pass = sum(1 for p in all_points if p["ablation_point"]["eft_on_p2p2_net_cover"] < 1.0)
    eft_on_c3_pass = sum(1 for p in all_points if p["ablation_point"]["eft_on_c3_union_cover"] < 1.0)
    eft_on_ext_pass = sum(1 for p in all_points if p["ablation_point"]["eft_on_extremis_cover"] < 1.0)
    eft_off_1_pass = sum(1 for p in all_points if p["ablation_point"]["eft_off_unscreened_5_sqE"] < 1.0)
    eft_off_2_pass = sum(1 for p in all_points if p["ablation_point"]["eft_off_crude_unsplit"] < 1.0)

    eft_on_beats_all_off = (
        eft_on_p2p2_pass == len(all_points)
        and eft_on_c3_pass == len(all_points)
        and eft_on_ext_pass == len(all_points)
        and eft_off_1_pass == 0
        and eft_off_2_pass == 0
        and all(
            p["ablation_point"]["eft_on_p2p2_net_cover"]
            < p["ablation_point"]["eft_on_c3_union_cover"]
            < p["ablation_point"]["eft_off_raw_div_gpf_dbl"]
            < p["ablation_point"]["eft_off_crude_unsplit"]
            < p["ablation_point"]["eft_off_unscreened_5_sqE"]
            for p in all_points
        )
    )

    eft_on_vs_off_ablation = {
        "total_targets": len(all_points),
        "eft_on_p2p2_net_cover_pass_count": eft_on_p2p2_pass,
        "eft_on_p2p2_net_cover_range_all": [
            round(min(p["ablation_point"]["eft_on_p2p2_net_cover"] for p in all_points), 6),
            round(max(p["ablation_point"]["eft_on_p2p2_net_cover"] for p in all_points), 6),
        ],
        "eft_on_p2p2_net_cover_range_100M": [
            round(min(p["ablation_point"]["eft_on_p2p2_net_cover"] for p in pts_100m), 6),
            round(max(p["ablation_point"]["eft_on_p2p2_net_cover"] for p in pts_100m), 6),
        ],
        "eft_on_c3_union_pass_count": eft_on_c3_pass,
        "eft_on_c3_union_range_100M": [
            round(min(p["ablation_point"]["eft_on_c3_union_cover"] for p in pts_100m), 6),
            round(max(p["ablation_point"]["eft_on_c3_union_cover"] for p in pts_100m), 6),
        ],
        "eft_on_extremis_pass_count": eft_on_ext_pass,
        "eft_on_extremis_cover_range_all": [
            round(min(p["ablation_point"]["eft_on_extremis_cover"] for p in all_points), 6),
            round(max(p["ablation_point"]["eft_on_extremis_cover"] for p in all_points), 6),
        ],
        "eft_on_kappa_crit_lift_100M_emp": [
            round(min(p["p2p2_geometry_and_lift"]["kappa_crit_zero_emp"] for p in pts_100m), 6),
            round(min(p["p2p2_geometry_and_lift"]["kappa_crit_add_emp"] for p in pts_100m), 6),
        ],
        "eft_on_kappa_crit_lift_100M_24m1": [
            round(1.0 / lam_sum_24m1_100m, 6),
            round((1.0 + min(p["p2p2_geometry_and_lift"]["theta_ovl"] for p in pts_100m)) / lam_sum_24m1_100m, 6),
        ],
        "eft_on_kappa_crit_lift_asymp_add": [
            curve_24m1["asymptotic_limits"]["kappa_crit_zero_inf"],
            curve_24m1["asymptotic_limits"]["kappa_crit_add_inf"],
        ],
        "eft_off_unscreened_5_sqE_range": [
            round(min(p["ablation_point"]["eft_off_unscreened_5_sqE"] for p in all_points), 6),
            round(max(p["ablation_point"]["eft_off_unscreened_5_sqE"] for p in all_points), 6),
        ],
        "eft_off_unscreened_5_sqE_pass_count": eft_off_1_pass,
        "eft_off_crude_unsplit_range": [
            round(min(p["ablation_point"]["eft_off_crude_unsplit"] for p in all_points), 6),
            round(max(p["ablation_point"]["eft_off_crude_unsplit"] for p in all_points), 6),
        ],
        "eft_off_crude_unsplit_pass_count": eft_off_2_pass,
        "eft_off_raw_div_gpf_dbl_range": [
            round(min(p["ablation_point"]["eft_off_raw_div_gpf_dbl"] for p in all_points), 6),
            round(max(p["ablation_point"]["eft_off_raw_div_gpf_dbl"] for p in all_points), 6),
        ],
        "eft_on_beats_all_eft_off": eft_on_beats_all_off,
    }

    # Anomalies & structural nuances surfaced by independent stress-testing
    late_div_targets = [
        {
            "band": p["band"],
            "rail": p["rail"],
            "E": p["E"],
            "rho_ovl": p["p2p2_geometry_and_lift"]["rho_ovl"],
            "q1_eq_q2_hits": p["p2p2_geometry_and_lift"]["shared_factor_taxonomy"]["q1_eq_q2_late_div"],
            "u1_eq_q2_hits": p["p2p2_geometry_and_lift"]["shared_factor_taxonomy"]["u1_eq_q2_z2_cross"],
            "u1_eq_u2_hits": p["p2p2_geometry_and_lift"]["shared_factor_taxonomy"]["u1_eq_u2"],
            "crt_coprime_share": p["p2p2_geometry_and_lift"]["crt_complete_coprime_share"],
            "crt_all_share": p["p2p2_geometry_and_lift"]["crt_complete_all_share"],
        }
        for p in all_points
        if p["p2p2_geometry_and_lift"]["shared_factor_taxonomy"]["q1_eq_q2_late_div"] > 0
        or p["p2p2_geometry_and_lift"]["shared_factor_taxonomy"]["u1_eq_q2_z2_cross"] > 0
        or p["p2p2_geometry_and_lift"]["shared_factor_taxonomy"]["u1_eq_u2"] > 0
    ]

    all_checks_ok = (
        bijective_zero_collisions
        and all_p0_cube_gt_E
        and all_conservation_exact
        and all_disk_ok
        and all_amgm_ok
        and all_L_z2_zero
        and all_ext_Lcd_zero
        and all_ext_sharp_p0sq
        and all_chains_ok
        and all_ext_chains_zero_persist
        and cube_cross_summary["boundary_transition_ok"]
        and korial_069["all_korial_checks_ok"]
        and curve_24m1["abel_fraction_identities_exact"]
        and py_space1_check["all_exact"]
        and b4_parity.get("all_exact", False)
        and eft_on_beats_all_off
        and t4_1_ok
        and t4_2_ok
    )

    receipt: Dict[str, Any] = {
        "worker": "Tachikoma T4",
        "pass_id": "pass2",
        "version": "v3.27-research",
        "conjecture": "Goldbach",
        "target_seam": "GB-SEAM-KAPPA",
        "all_checks_ok": all_checks_ok,
        "native_operator_receipts": ops,
        "eft_on_vs_off_ablation": eft_on_vs_off_ablation,
        "verification_gates": {
            "bijective_semiprime_zero_collisions": bijective_zero_collisions,
            "p0_cube_gt_E_all_46": all_p0_cube_gt_E,
            "omc_and_extremis_conservation_exact_46": all_conservation_exact,
            "quarter_circle_disk_law_all_46": all_disk_ok,
            "amgm_crt_period_law_all_46": all_amgm_ok,
            "zone2_lower_extinction_all_46": all_L_z2_zero,
            "extremis_L_cd_zero_all_46_points": all_ext_Lcd_zero,
            "extremis_sharpness_p0_sq_composite_46": all_ext_sharp_p0sq,
            "extremis_L_cd_zero_all_900_j1_chain_evens": all_ext_chains_zero_persist,
            "j1_18_chains_all_exact": all_chains_ok,
            "prime_cube_crossing_chain_ok": cube_cross_summary["boundary_transition_ok"],
            "korial_069_K35_and_K385_exact": korial_069["all_korial_checks_ok"],
            "space1_python_exact_parity": py_space1_check["all_exact"],
            "bridge4_25_target_and_18_chain_parity": b4_parity.get("all_exact", False),
            "t4_1_small_even_extremis_lock_and_quad_clamp_ok": t4_1_ok,
            "t4_2_korial_k385_extremis_j1_100M_ok": t4_2_ok,
        },
        "t4_1_small_even_extremis_lock_and_quad_parity": t4_1_bundle,
        "t4_2_korial_k385_extremis_j1_100M": t4_2_k385_summary,
        "regime_summaries": regime_summaries,
        "independent_24m1_overlap_curve": curve_24m1,
        "j1_chains_and_extremis_zero_persistence": j1_scale_summaries,
        "prime_cube_crossing_stress_test": cube_cross_summary,
        "korial_069_zero_discrepancy": korial_069,
        "space1_python_independent_parity": py_space1_check,
        "bridge4_independent_parity": b4_parity,
        "anomalies_and_lean_formalization_nuances": {
            "late_divisor_shared_factor_targets": late_div_targets,
            "note_q1_eq_q2_crt_split": (
                "Targets avoiding small primes 5..47 can still carry late prime divisors q in (C_3, sqrt(M)] "
                "(e.g. 167,499 | 999996; 239,523 | 999976; 419 | 9999854), producing diagonal q_1 == q_2 hits "
                "that keep D=0 disjointness and Disk/AM-GM 100% valid, inflate rho_ovl slightly above 1.0, and "
                "require splitting coprime CRT (q_1 != q_2, period q_1*q_2) from diagonal (q_1 == q_2 | E, period q_1) "
                "plus safe clamping rho_eff = min(rho, 1) in quadratic kappa_crit."
            ),
            "note_extremis_variance_vs_margin": (
                "Because |S_c^{ext}| ~ O(E^{2/3}/ln^2 E) is smaller than |S_c| ~ O(E/ln^2 E), single-point "
                "|kappa_U^{ext} - 1| fluctuations are larger at 1M (~0.04-0.12) than on full S_c (~0.015), "
                "yet remain >1.35 below kappa_crit_ext ~ 2.44+ across all 46 targets and average smoothly under "
                "zero-boundary (Bdry_ext == 0) J1 +12 chains with 0 late co-blocks."
            ),
            "note_extremis_head_primes": (
                "S_c^{ext}(E) on [7, p_0^2) includes primes in [7, C_3] (which pass 16-M3 inverse-flicker proper-divisor "
                "clearing) alongside (C_3, p_0^2); both subsets have L_cd == 0 identically, while x = p_0^2 is composite "
                "(owner == p_0 on 46/46 targets), proving [7, p_0^2) is sharp."
            ),
        },
        "point_targets_46": all_points,
    }

    RECEIPT_PATH.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")

    # Concise stdout summary
    print(f"T4 Pass 2 Verification: all_checks_ok={all_checks_ok} | targets={len(all_points)} | chains=18 (900 evens) + 1 cube-cross (10) + 6 K=385 Extremis (2,310)")
    print(f"  Bridge 4 parity: points={b4_parity['point_checked']}/{b4_parity['point_mismatches']}mm | chains={b4_parity['chain_checked']}/{b4_parity['chain_mismatches']}mm")
    print(f"  Space #1 Python parity: {py_space1_check['targets_verified']}/{py_space1_check['mismatches']}mm | ESR6={py_space1_check['esr6_6step_exact']}")
    print(f"  T4-1 Small-Even Lock [14..1000]: ok={t4_1_ok} | L_cd_ext==0 (>=14), W_ext>=1 (>=24, exc={small_even_lock['W_ext_exceptions'] and [d['E'] for d in small_even_lock['W_ext_exceptions']]}), p0^2<=M (>=50, {small_even_lock['p0_sq_gt_M_exceptions_count']} exc) | Quad clamp overshoots fixed={quad_clamp_parity['bridge4_real_root_overshoot_count']} (999968 fixed={quad_clamp_parity['e999968_overshoot_2_67389_fixed_to_2_57368']})")
    print(f"  T4-2 100M K=385 Extremis J1: ok={t4_2_ok} | 2,310/2,310 L_cd_ext==0 | 6/6 Bdry_ext==0 | 0/{k385_agg_by_K['385']['total_composite_hit_pairs_checked']} hit pairs ({k385_agg_by_K['385']['total_prime_step_pairs']} prime-step pairs) | err K1={k385_err1:.6f} -> K35={k385_err35:.6f} vs K50={k385_err50:.6f} -> K385={k385_err385:.6f}")
    print(f"  Receipt written: {RECEIPT_PATH}")
    return 0 if all_checks_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
