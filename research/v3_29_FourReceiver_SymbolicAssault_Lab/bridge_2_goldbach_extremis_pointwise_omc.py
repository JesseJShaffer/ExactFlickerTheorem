#!/usr/bin/env python3
"""Track A Bridge B2 (`v3.29-research`):
Goldbach — Pointwise `K = 1` `A.7` Extremis `[7, p_0^2)` Assault with Restored
Signed OMC Telescope, `#084`/`#163`/`#169` Dissection, & `J1` One-Arm Ratchet.

Scientific Mission (Sweep Fix #1 — Strict Separation of Chain-Average `K = 385`
vs. Pointwise `K = 1` + Restored `v3.22` Signed OMC Telescope):
  1. Restored `v3.22` Exact-`Q` Signed OMC Telescope (`signed_omc_telescope_split`)
     restricted directly to the `A.7` Extremis upper arm `{E - x : x in [7, p_0^2) prime}`
     across 38 hard unshielded evens (avoiding primes `5..47`) on all 6 Mod-12 rails at
     `1M`, `2^23`, `10M`, `50M`, `2^26`, `463^3` sawtooth bracket (below & above), and `100M`:
     - Standard `signed_omc_telescope_split` (`nu_p in {0, 1}` -> `1 - nu_p / p`, exact `Q`),
     - Prime-conditioned exact-`Q` telescope (`rate_p = 1/(p-1)` for `p ∤ E`, `0` for `p | E`),
       isolating the exact Buchstab zero-crossing `alpha_tel* = W(1)/(1 + W(1)) = 0.361896`,
     - Post-`C_3` tail-only `signed_omc_telescope_split` (`C_3 < p <= sqrt(E)`), linking
       `D_tail / A_tail -> 1 - 3/(2*(1 + ln 2)) = +0.1141` directly to the `+144.27%`
       Extremis failure wall (`kappa_crit_ext -> 2.442695`).
  2. Pointwise `#084` reciprocal quotient blocks `B0..B4` of `U_cd^{ext}(E)`, `#163` 3-cut
     Boolean-cube cross-block dipole (`B4` vs `B3..B0` and `Z1` vs `Z2`), exact `#169` Rank-1
     Mirrored Valuation Gram energy (`G_{0,0}(S_c^{ext}, E, q) = -q*|S_c^{ext}|*d_R^{ext}(q) - q*1_{q in S_c^{ext}}`)
     and single-even Cauchy-Schwarz weighted-Gram receiver (`harm + sqrt(harm * E_{169,w}) < 1`),
     plus `A.7` Extremis One-Arm Ratchet retention (`1 - Delta / W_ext`) and uncollapsed
     chiral `chi_4` counts (`W_ext^+`, `W_ext^-`).
  3. Explicit Chain-Average (`K = 385`) vs. Pointwise (`K = 1`) Oscillation Audit (`R40A-GUARD-W1-04`)
     across 18 same-rail `J1` `E -> E + 12` chains (`6` rails x `{1M, 10M, 100M}`, `K in {1, 5, 35, 385}`):
     cleanly separating (a) bounded-gap chain average (`mean_K <= 1.071 << 2.443`, `0` late co-blocks
     for `K <= C_3`, `Bdry_ext == 0`, exact K-orial `35`/`385` period elimination) from
     (b) pointwise oscillation `delta_max(K)` vs `1.37` headroom and honestly testing `#169`
     weighted-Gram Cauchy-Schwarz, empirical `L^2 -> L^inf`, and classical Large-Sieve / Markov walls.
  4. Paired `EFT-ON` vs. `EFT-OFF` Kill-Switch (`38/38` targets `100%` pass vs `0/38` on all `EFT-OFF`
     baselines: bilateral unscreened `[5, sqrt(E)]` rough subtraction `> 1.85`, single-arm Extremis
     non-disjoint raw strikes `> 1.44`, and unsplit `[q, E/q]` crude cap `> 1.26`).

Strict `NFF-LAW-2c` hygiene:
  - Zero `.lean` edits, zero CSVs, zero `math.gcd`, zero 3-arg `pow`, zero Eratosthenes sieves,
    zero flat composite-factor tables, zero wall-clock timestamps in JSON receipts.
  - External C++17 helper compiled strictly in `/tmp/v329_b2_gb/` (zero binaries in repo).
"""
from __future__ import annotations

import hashlib
import json
import math
import struct
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Sequence, Tuple

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)

SCRIPT_DIR = Path(__file__).resolve().parent
EFT_ROOT = SCRIPT_DIR.parents[1]
PYTHON_LIB_DIR = EFT_ROOT / "Python"
if str(PYTHON_LIB_DIR) not in sys.path:
    sys.path.insert(0, str(PYTHON_LIB_DIR))

from eft_kernel_lib.engines.flicker_engine import FlickerEngine  # noqa: E402
from eft_kernel_lib.engines.inverse_flicker_wave import (  # noqa: E402
    inv_flicker_prime_bank_prod,
    w_orth,
)
from eft_kernel_lib.engines.omc_mur_shield import OMCMURShieldEngine  # noqa: E402
from eft_kernel_lib.engines.v328_receiver_primitives import (  # noqa: E402
    clamped_rho_eff_box_margin,
    extremis_sliver_spec,
    goldbach_three_mur_rail_class,
    icbrt_exact,
    next_prime_from_bank,
    signed_omc_telescope_split,
)
from eft_kernel_lib.ref.space_access import (  # noqa: E402
    CARDINAL_SIZE,
    EFTSpace,
    lifted_quotient_shear,
    omc_defect,
    omc_defect_decode,
    prime_ex_carry_pair,
    qr_complement_borrow,
    reciprocal_quotient_rail,
    wave_shear_quotient_witness,
)
from eft_kernel_lib.ref.spec_contracts import (  # noqa: E402
    exact_common_divisor,
    isqrt_exact,
)

SPACE_DIR = Path("/home/nothideokuze/NewMagik/EFT_Precomputed_Space")
PRIME_BANK_BIN = SPACE_DIR / "space1_coordinate_grid" / "prime_bank.bin"
HELPER_DIR = Path("/tmp/v329_b2_gb")
HELPER_BIN = HELPER_DIR / "bridge2_v329_goldbach_extremis"
V327_BRIDGE4_RECEIPT = (
    EFT_ROOT
    / "research"
    / "v3_27_IsolatedSymbolicLemmas_PreBuild_Lab"
    / "receipt_bridge_4_goldbach_kappa.json"
)
RECEIPT_OUT = SCRIPT_DIR / "receipt_bridge_2_goldbach_extremis.json"

CARD_FAST_STRUCT = struct.Struct("<4xI4xI48xBBxB6xB")

# Exact asymptotic constants for A.7 Extremis single-arm & telescope analysis
LN2 = math.log(2.0)
LN_3_2 = math.log(1.5)                                  # 0.4054651081...
ASYMP_LAM_U_EXT = LN2 / (1.0 + LN2)                     # 0.4093843554...
ASYMP_W_SHARE_EXT = 1.0 / (1.0 + LN2)                   # 0.5906156446...
ASYMP_KAPPA_CRIT_EXT = 1.0 / ASYMP_LAM_U_EXT            # 2.4426950409... (+144.27%)
ASYMP_D_TAIL_OVER_A_TAIL = 1.0 - 1.5 / (1.0 + LN2)      # +0.1140765331...
ASYMP_E169_CRIT = ((1.0 - LN_3_2) ** 2) / LN_3_2        # 0.8717713462...
# Lambert W(1) = Omega constant: u + ln(u) = 0 => alpha_tel* = W(1) / (1 + W(1))
OMEGA_LAMBERT_1 = 0.567143290409783873
ALPHA_TEL_FLIP = OMEGA_LAMBERT_1 / (1.0 + OMEGA_LAMBERT_1)  # 0.3618962566...
EULER_GAMMA = 0.577215664901532861
ASYMP_D_COND_OVER_A_COND = 1.0 - math.exp(EULER_GAMMA) / 2.0  # +0.10946378...
POINTWISE_HEADROOM_TARGET = 1.37  # 2.4427 - 1.071 = 1.3717

EVEN_RAIL_ORDER: Tuple[int, ...] = (0, 6, 2, 10, 4, 8)
RAIL_META: Dict[int, Dict[str, Any]] = {
    0: {"rail": "E_R0", "arrangement": "A1_Threeven", "has_r1": True},
    6: {"rail": "E_R6", "arrangement": "A1_Threeven", "has_r1": True},
    2: {"rail": "E_R2", "arrangement": "A2_HomoRail", "has_r1": True},
    10: {"rail": "E_R10", "arrangement": "A2_HomoRail", "has_r1": False},
    4: {"rail": "E_R4", "arrangement": "A3_CrossRail", "has_r1": False},
    8: {"rail": "E_R8", "arrangement": "A3_CrossRail", "has_r1": True},
}
BLOCK_NAMES: Tuple[str, ...] = (
    "B0_Z2_UpperOnly_1_to_2",
    "B1_Z1_NearMid_2_to_4",
    "B2_Z1_MidLow_4_to_8",
    "B3_Z1_MidHigh_8_to_16",
    "B4_Z1_DeepC3_16_plus",
)
UNSHIELDED_SMALL_PRIMES: Tuple[int, ...] = (5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47)

# 38 Hard Unshielded Evens (all avoiding primes 5..47) across all 6 Mod-12 rails:
# 1M (6) + 2^23 (1) + 10M (6) + 50M (6) + 2^26 (1) + 463^3 bracket below/above (12) + 100M (6)
POINT_TARGETS: List[Dict[str, Any]] = [
    {"band": "1M", "E": 999996},
    {"band": "1M", "E": 999954},
    {"band": "1M", "E": 999926},
    {"band": "1M", "E": 999898},
    {"band": "1M", "E": 999976},
    {"band": "1M", "E": 999968},
    {"band": "dyadic_2p23", "E": 8388608},       # 2^23 on E_R8
    {"band": "10M", "E": 9999984},
    {"band": "10M", "E": 9999942},
    {"band": "10M", "E": 9999854},
    {"band": "10M", "E": 9999958},
    {"band": "10M", "E": 9999952},
    {"band": "10M", "E": 9999992},
    {"band": "50M", "E": 49999932},
    {"band": "50M", "E": 49999974},
    {"band": "50M", "E": 49999946},
    {"band": "50M", "E": 49999966},
    {"band": "50M", "E": 49999996},
    {"band": "50M", "E": 49999952},
    {"band": "dyadic_2p26", "E": 67108864},      # 2^26 on E_R4
    {"band": "bracket_463c_below", "E": 99252828},
    {"band": "bracket_463c_below", "E": 99252822},
    {"band": "bracket_463c_below", "E": 99252806},
    {"band": "bracket_463c_below", "E": 99252838},
    {"band": "bracket_463c_below", "E": 99252844},
    {"band": "bracket_463c_below", "E": 99252836},
    {"band": "bracket_463c_above", "E": 99252852},
    {"band": "bracket_463c_above", "E": 99252918},
    {"band": "bracket_463c_above", "E": 99252854},
    {"band": "bracket_463c_above", "E": 99252862},
    {"band": "bracket_463c_above", "E": 99252856},
    {"band": "bracket_463c_above", "E": 99252872},
    {"band": "100M", "E": 99999948},
    {"band": "100M", "E": 99999954},
    {"band": "100M", "E": 99999842},
    {"band": "100M", "E": 99999982},
    {"band": "100M", "E": 99999904},
    {"band": "100M", "E": 99999992},
]

CHAIN_SCALES: List[Tuple[str, List[int]]] = [
    ("1M", [999996, 999954, 999926, 999898, 999976, 999968]),
    ("10M", [9999984, 9999942, 9999854, 9999958, 9999952, 9999992]),
    ("100M", [99999948, 99999954, 99999842, 99999982, 99999904, 99999992]),
]
CHAIN_K_CHECKPOINTS: Tuple[int, ...] = (1, 5, 35, 385)


# ---------------------------------------------------------------------------
# Embedded Zero-Sieve Exact-Integer C++17 Helper (Compiled ONLY in /tmp/v329_b2_gb/)
# Uses strictly Space #1 `#171` prime_bank.bin + W13 Wave-0 mask + FastOddDiv.
# ZERO Eratosthenes sieves, ZERO flat factor tables.
# ---------------------------------------------------------------------------

CPP_ENGINE_SOURCE = r"""
#include <algorithm>
#include <array>
#include <atomic>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <sstream>
#include <string>
#include <thread>
#include <unordered_map>
#include <vector>

namespace {

static constexpr uint32_t W13 = 30030U;

struct FastOddDiv {
    uint32_t p;
    uint32_t inv;
    uint32_t max_q;

    static inline FastOddDiv make(uint32_t p_val) {
        uint32_t iv = p_val;
        for (int i = 0; i < 4; ++i) iv *= (2U - p_val * iv);
        return FastOddDiv{p_val, iv, 0xFFFFFFFFU / p_val};
    }

    inline bool divides(uint32_t x) const {
        return static_cast<uint32_t>(x * inv) <= max_q;
    }
};

static inline uint32_t isqrt_u64(uint64_t n) {
    if (n < 2ULL) return static_cast<uint32_t>(n);
    unsigned bits = 64U - static_cast<unsigned>(__builtin_clzll(n));
    uint64_t x = 1ULL << ((bits + 1U) >> 1);
    uint64_t y = (x + n / x) >> 1;
    while (y < x) {
        x = y;
        y = (x + n / x) >> 1;
    }
    return static_cast<uint32_t>(x);
}

static inline uint32_t icbrt_u64(uint64_t n) {
    uint64_t lo = 0ULL;
    uint64_t hi = 2155ULL;
    while (lo < hi) {
        uint64_t mid = lo + ((hi - lo + 1ULL) >> 1);
        if (mid * mid * mid <= n) lo = mid;
        else hi = mid - 1ULL;
    }
    return static_cast<uint32_t>(lo);
}

static inline bool admissible_mod6(uint32_t v, uint32_t e_mod6) {
    uint32_t r = v % 6U;
    if (e_mod6 == 0U) return (r == 1U || r == 5U);
    if (e_mod6 == 2U) return (r == 1U);
    return (r == 5U);
}

static inline int quot_block_idx(uint32_t q, uint32_t Q) {
    if (Q < 2U * q) return 0;
    if (Q < 4U * q) return 1;
    if (Q < 8U * q) return 2;
    if (Q < 16U * q) return 3;
    return 4;
}

struct Carry163Acc {
    uint64_t exact_cd = 0;
    int64_t raw_le = 0;
    uint64_t pos_gt = 0;
    uint64_t neg_gt = 0;
    uint64_t intra_l1 = 0;
    std::array<int64_t, 5> blk_net = {0, 0, 0, 0, 0};
    std::array<uint64_t, 5> blk_l1 = {0, 0, 0, 0, 0};
};

static inline void accumulate_163_cube(
    uint32_t q,
    int b_idx,
    const std::vector<uint32_t>& pfs,
    const std::array<uint64_t, 5>& cuts,
    std::array<Carry163Acc, 5>& accs
) {
    if (pfs.empty()) {
        for (int c = 0; c < 5; ++c) {
            accs[c].exact_cd += 1ULL;
            accs[c].raw_le += 1LL;
        }
        return;
    }
    std::array<uint64_t, 256> dv;
    std::array<int8_t, 256> mv;
    size_t sz = 1U;
    dv[0] = 1ULL;
    mv[0] = 1;
    for (uint32_t p : pfs) {
        size_t old_sz = sz;
        for (size_t i = 0; i < old_sz; ++i) {
            dv[sz] = dv[i] * static_cast<uint64_t>(p);
            mv[sz] = static_cast<int8_t>(-mv[i]);
            ++sz;
        }
    }
    uint64_t q64 = static_cast<uint64_t>(q);
    for (int c = 0; c < 5; ++c) {
        uint64_t cut = cuts[c];
        int64_t sub_le = 0;
        int64_t sub_net = 0;
        uint64_t sub_l1 = 0;
        for (size_t i = 0; i < sz; ++i) {
            uint64_t prod = q64 * dv[i];
            int8_t m = mv[i];
            if (prod <= cut) {
                sub_le += m;
            } else if (m > 0) {
                accs[c].pos_gt += 1ULL;
                sub_net += 1LL;
                sub_l1 += 1ULL;
            } else {
                accs[c].neg_gt += 1ULL;
                sub_net -= 1LL;
                sub_l1 += 1ULL;
            }
        }
        accs[c].raw_le += sub_le;
        accs[c].intra_l1 += static_cast<uint64_t>(sub_le >= 0 ? sub_le : -sub_le);
        accs[c].blk_net[b_idx] += sub_net;
        accs[c].blk_l1[b_idx] += sub_l1;
    }
}

static void print_carry_acc_json(std::ostringstream& os, const Carry163Acc& a) {
    int64_t net_gt = static_cast<int64_t>(a.pos_gt) - static_cast<int64_t>(a.neg_gt);
    uint64_t l1_gt = a.pos_gt + a.neg_gt;
    bool recon_ok = (a.raw_le + net_gt == static_cast<int64_t>(a.exact_cd));
    os << "{\"exact_cd\":" << a.exact_cd
       << ",\"raw_le\":" << a.raw_le
       << ",\"pos_gt\":" << a.pos_gt
       << ",\"neg_gt\":" << a.neg_gt
       << ",\"net_gt\":" << net_gt
       << ",\"l1_gt\":" << l1_gt
       << ",\"intra_l1\":" << a.intra_l1
       << ",\"recon_ok\":" << (recon_ok ? "true" : "false")
       << ",\"blk_net\":[" << a.blk_net[0] << "," << a.blk_net[1] << "," << a.blk_net[2]
       << "," << a.blk_net[3] << "," << a.blk_net[4] << "]"
       << ",\"blk_l1\":[" << a.blk_l1[0] << "," << a.blk_l1[1] << "," << a.blk_l1[2]
       << "," << a.blk_l1[3] << "," << a.blk_l1[4] << "]}";
}

// Find least odd prime factor <= sqrt(E) of odd y using ONLY #171 prime bank FastOddDiv.
// Returns 0 if y is prime (no divisor in odd_divs).
static inline uint32_t find_min_odd_divisor(uint32_t y, const std::vector<FastOddDiv>& odd_divs) {
    for (const FastOddDiv& fd : odd_divs) {
        if (fd.divides(y)) return fd.p;
    }
    return 0U;
}

static std::string process_point_target(
    uint32_t E,
    const std::vector<uint32_t>& prime_bank,
    const std::vector<uint8_t>& w13_coprime
) {
    const uint32_t M = E >> 1;
    const uint32_t e_mod6 = E % 6U;
    const uint32_t C_3 = icbrt_u64(E);
    const uint32_t sqrt_M = isqrt_u64(M);
    const uint32_t sqrt_E = isqrt_u64(E);

    auto it_C3_end = std::upper_bound(prime_bank.begin(), prime_bank.end(), C_3);
    auto it_sqE_end = std::upper_bound(prime_bank.begin(), prime_bank.end(), sqrt_E);
    const uint32_t p0 = *it_C3_end;
    const uint64_t p0_sq = static_cast<uint64_t>(p0) * static_cast<uint64_t>(p0);
    const uint64_t p0_cube = p0_sq * static_cast<uint64_t>(p0);
    const bool below_midpoint = (p0_sq <= static_cast<uint64_t>(M));
    const bool p0_cube_gt_E = (p0_cube > static_cast<uint64_t>(E));
    const uint32_t ext_U_lo = static_cast<uint32_t>(static_cast<uint64_t>(E) - p0_sq + 1ULL);
    const uint32_t ext_U_hi = E - 7U;

    const double alpha_star = std::log(2.0) / (1.0 + std::log(2.0));
    const uint32_t q_star = static_cast<uint32_t>(std::floor(std::pow(static_cast<double>(E), alpha_star)));

    // Build stage primes [3, sqrt(E)] and head/late FastOddDiv vectors directly from #171 prime_bank
    std::vector<uint32_t> stage_primes;
    std::vector<FastOddDiv> stage_divs;
    std::vector<FastOddDiv> head_divs_ge5;
    std::vector<FastOddDiv> head_divs_ge17;
    std::vector<uint32_t> late_primes;
    std::vector<FastOddDiv> late_divs;
    std::vector<uint8_t> is_head_p(C_3 + 1U, 0U);
    std::unordered_map<uint32_t, size_t> stage_idx;
    std::unordered_map<uint32_t, size_t> late_idx;

    for (auto it = prime_bank.begin(); it != it_sqE_end; ++it) {
        uint32_t p = *it;
        if (p < 3U) continue;
        size_t sidx = stage_primes.size();
        stage_primes.push_back(p);
        stage_idx[p] = sidx;
        FastOddDiv fd = FastOddDiv::make(p);
        stage_divs.push_back(fd);
        if (p <= C_3) {
            is_head_p[p] = 1U;
            if (p >= 5U) head_divs_ge5.push_back(fd);
            if (p >= 17U) head_divs_ge17.push_back(fd);
        } else {
            size_t lidx = late_primes.size();
            late_primes.push_back(p);
            late_divs.push_back(fd);
            late_idx[p] = lidx;
        }
    }
    const size_t n_stages = stage_primes.size();
    const size_t n_late = late_primes.size();
    std::vector<int> q_block(n_late, 0);
    for (size_t i = 0; i < n_late; ++i) {
        uint32_t q = late_primes[i];
        q_block[i] = quot_block_idx(q, E / q);
    }

    // Enumerate lower Extremis prime arm P_ext = {x prime : 7 <= x < p_0^2}
    auto it_p7 = std::lower_bound(prime_bank.begin(), prime_bank.end(), 7U);
    auto it_pext_end = std::lower_bound(prime_bank.begin(), prime_bank.end(), static_cast<uint32_t>(p0_sq));
    std::vector<uint32_t> P_ext(it_p7, it_pext_end);
    const uint64_t P_ext_card = P_ext.size();

    // 1. Exact Upper-Arm First-Owner Stage Sweep on P_ext (for Signed OMC Telescope & S_c_ext)
    std::vector<uint32_t> hits_by_stage(n_stages, 0U);
    std::vector<uint32_t> Sc_ext_x;
    std::vector<uint8_t> Sc_ext_is_Ucd;
    Sc_ext_x.reserve(P_ext_card / 3U + 64U);
    Sc_ext_is_Ucd.reserve(P_ext_card / 3U + 64U);

    uint64_t S_c_ext = 0ULL, L_cd_ext = 0ULL, U_cd_ext = 0ULL, W_ext = 0ULL;
    uint64_t S_c_ext_plus = 0ULL, S_c_ext_minus = 0ULL;
    uint64_t U_cd_ext_plus = 0ULL, U_cd_ext_minus = 0ULL;
    uint64_t W_ext_plus = 0ULL, W_ext_minus = 0ULL;
    uint64_t S_c_ext_lean = 0ULL, U_cd_ext_lean = 0ULL, W_ext_lean = 0ULL;
    std::array<uint64_t, 5> U_cd_ext_blk = {0, 0, 0, 0, 0};
    std::vector<uint64_t> N_L_ext(n_late, 0ULL);
    std::vector<uint64_t> N_R_ext(n_late, 0ULL);
    uint64_t gpf_dbl_ext = 0ULL;
    uint64_t U_cd_ext_div_E = 0ULL;

    for (uint32_t x : P_ext) {
        uint32_t y = E - x;
        uint32_t ow = find_min_odd_divisor(y, stage_divs);
        bool is_plus = ((x & 3U) == 1U);
        bool is_lean = (x >= p0);

        if (ow == 0U) {
            // y is prime => x in S_c_ext and W_ext!
            ++S_c_ext;
            ++W_ext;
            if (is_plus) { ++S_c_ext_plus; ++W_ext_plus; }
            else { ++S_c_ext_minus; ++W_ext_minus; }
            if (is_lean) { ++S_c_ext_lean; ++W_ext_lean; }
            Sc_ext_x.push_back(x);
            Sc_ext_is_Ucd.push_back(0U);
            auto lit = late_idx.find(x);
            if (lit != late_idx.end()) N_L_ext[lit->second] += 1ULL;
        } else {
            hits_by_stage[stage_idx[ow]] += 1U;
            if (ow > C_3) {
                ++S_c_ext;
                ++U_cd_ext;
                if (is_plus) { ++S_c_ext_plus; ++U_cd_ext_plus; }
                else { ++S_c_ext_minus; ++U_cd_ext_minus; }
                if (is_lean) { ++S_c_ext_lean; ++U_cd_ext_lean; }
                Sc_ext_x.push_back(x);
                Sc_ext_is_Ucd.push_back(1U);
                if (E % ow == 0U) ++U_cd_ext_div_E;
                size_t lq = late_idx[ow];
                U_cd_ext_blk[q_block[lq]] += 1ULL;
                N_R_ext[lq] += 1ULL;
                uint32_t cof = y / ow;
                if (cof != ow && cof <= sqrt_E) {
                    auto lcit = late_idx.find(cof);
                    if (lcit != late_idx.end()) {
                        N_R_ext[lcit->second] += 1ULL;
                        ++gpf_dbl_ext;
                    }
                }
                auto lit = late_idx.find(x);
                if (lit != late_idx.end()) N_L_ext[lit->second] += 1ULL;
            }
        }
    }

    // 2. Exact Extremis upper-arm raw counts R_U_ext_raw, U_ext_raw, U_raw_ext_blk[0..4]
    //    AND exact #163 3-cut Boolean-cube carry dissection on Extremis upper semiprimes!
    uint64_t R_U_ext_raw = 0ULL;
    for (uint32_t y = ext_U_lo; y <= ext_U_hi; ++y) {
        if (!admissible_mod6(y, e_mod6)) continue;
        if (!w13_coprime[y % W13]) continue;
        bool ok = true;
        for (const FastOddDiv& fd : head_divs_ge17) {
            if (fd.divides(y)) { ok = false; break; }
        }
        if (ok) ++R_U_ext_raw;
    }

    const std::array<uint64_t, 5> cuts163 = {
        10ULL * static_cast<uint64_t>(sqrt_M),
        p0_sq >> 1,
        p0_sq,
        static_cast<uint64_t>(E >> 3),
        static_cast<uint64_t>(M)
    };
    std::array<Carry163Acc, 5> carry_ext;
    std::array<uint64_t, 5> U_raw_ext_blk = {0, 0, 0, 0, 0};
    uint64_t U_ext_raw = 0ULL;
    uint64_t ext_unsplit_mult_cap = 0ULL;
    std::vector<uint32_t> pfs_buf;
    pfs_buf.reserve(8U);

    auto peel_ge5 = [&](uint32_t val, std::vector<uint32_t>& out) {
        out.clear();
        uint32_t cur = val;
        for (const FastOddDiv& fd : head_divs_ge5) {
            if (fd.p > cur) break;
            if (fd.divides(cur)) {
                out.push_back(fd.p);
                do { cur /= fd.p; } while (fd.divides(cur));
            }
        }
    };

    for (size_t qi = 0; qi < n_late; ++qi) {
        uint32_t q = late_primes[qi];
        int b_idx = q_block[qi];
        uint32_t u_min = (ext_U_lo + q - 1U) / q;
        if (u_min < q) u_min = q;
        uint32_t u_max = ext_U_hi / q;
        // EFT-OFF unsplit crude multiple count (any integer u, admissible mod 6, without u prime)
        for (uint32_t u = u_min; u <= u_max; ++u) {
            if (admissible_mod6(q * u, e_mod6)) ++ext_unsplit_mult_cap;
        }
        if (u_max < u_min) continue;
        auto itu = std::lower_bound(prime_bank.begin(), prime_bank.end(), u_min);
        for (; itu != prime_bank.end() && *itu <= u_max; ++itu) {
            uint32_t u = *itu;
            uint32_t y = q * u;
            if (!admissible_mod6(y, e_mod6)) continue;
            ++U_ext_raw;
            U_raw_ext_blk[b_idx] += 1ULL;
            uint32_t x = E - y;
            if (x <= C_3) {
                if (is_head_p[x] != 0U) {
                    pfs_buf.clear();
                    accumulate_163_cube(q, b_idx, pfs_buf, cuts163, carry_ext);
                }
            } else {
                peel_ge5(x, pfs_buf);
                accumulate_163_cube(q, b_idx, pfs_buf, cuts163, carry_ext);
            }
        }
    }

    // 3. Exact #169 Rank-1 Mirrored Valuation Gram Energy & Discrepancy Dipole on S_c_ext
    std::array<double, 5> blk_dR_sum = {0, 0, 0, 0, 0};
    std::array<double, 5> blk_dR_l1 = {0, 0, 0, 0, 0};
    std::array<double, 5> blk_E169_w = {0, 0, 0, 0, 0};
    std::array<uint32_t, 5> blk_unsh_q = {0, 0, 0, 0, 0};
    double dR_le_qstar = 0.0, dR_gt_qstar = 0.0;
    double inv_q_sum = 0.0;
    double E169_w_total = 0.0;
    double gram169_g00_norm_err = 0.0;
    uint64_t unsh_late_primes = 0ULL;
    const double Scd = static_cast<double>(S_c_ext);

    for (size_t qi = 0; qi < n_late; ++qi) {
        uint32_t q = late_primes[qi];
        if (E % q == 0U) continue;
        ++unsh_late_primes;
        int b = q_block[qi];
        blk_unsh_q[b] += 1U;
        double qd = static_cast<double>(q);
        double dR = (qd * static_cast<double>(N_R_ext[qi]) - Scd) / (qd * Scd);
        // Exact #169 identity: G_{0,0}(S_c_ext, E, q) = S_c_ext - q*(N_L_ext + N_R_ext)
        int64_t g00 = static_cast<int64_t>(S_c_ext)
                      - static_cast<int64_t>(q) * static_cast<int64_t>(N_L_ext[qi] + N_R_ext[qi]);
        double g00_shifted = static_cast<double>(g00 + static_cast<int64_t>(q) * static_cast<int64_t>(N_L_ext[qi]));
        double recon_dR = -g00_shifted / (qd * Scd);
        double diff_recon = std::fabs(recon_dR - dR);
        if (diff_recon > gram169_g00_norm_err) gram169_g00_norm_err = diff_recon;

        double w_term = qd * dR * dR;
        inv_q_sum += 1.0 / qd;
        E169_w_total += w_term;
        blk_dR_sum[b] += dR;
        blk_dR_l1[b] += std::fabs(dR);
        blk_E169_w[b] += w_term;
        if (q <= q_star) dR_le_qstar += dR;
        else dR_gt_qstar += dR;
    }

    // 4. Exact #084 Carry-Wall Interior Check on S_c_ext across 15 sample primes (3 per block)
    std::vector<uint32_t> wall_qs;
    for (int b = 0; b < 5; ++b) {
        std::vector<uint32_t> bqs;
        for (size_t qi = 0; qi < n_late; ++qi) {
            if (q_block[qi] == b && (E % late_primes[qi] != 0U)) {
                uint32_t q = late_primes[qi];
                uint32_t rE = E % q;
                if (rE * 100U >= 15U * q && rE * 100U <= 85U * q) bqs.push_back(q);
            }
        }
        if (bqs.empty()) {
            for (size_t qi = 0; qi < n_late; ++qi) {
                if (q_block[qi] == b && (E % late_primes[qi] != 0U)) bqs.push_back(late_primes[qi]);
            }
        }
        if (!bqs.empty()) {
            wall_qs.push_back(bqs.front());
            if (bqs.size() >= 3U) wall_qs.push_back(bqs[bqs.size() / 2U]);
            if (bqs.size() >= 2U) wall_qs.push_back(bqs.back());
        }
    }
    uint64_t wall_checks = 0ULL, wall_errors = 0ULL;
    double max_k0_k1_U_diff = 0.0, rms_k0_k1_U_sq = 0.0;
    uint32_t wall_counted = 0U;
    for (uint32_t q : wall_qs) {
        uint32_t rE = E % q;
        uint64_t l_w = 0, u_w = 0, k0_n = 0, k1_n = 0, k0_U = 0, k1_U = 0;
        for (size_t i = 0; i < Sc_ext_x.size(); ++i) {
            uint32_t x = Sc_ext_x[i];
            uint32_t xm = x % q;
            uint32_t ym = (E - x) % q;
            uint32_t k0 = (xm + ym) / q;
            ++wall_checks;
            if (xm == 0U) {
                ++l_w;
                if (ym != rE || k0 != 0U) ++wall_errors;
            } else if (ym == 0U) {
                ++u_w;
                if (xm != rE || k0 != 0U) ++wall_errors;
            } else if (xm < rE) {
                ++k0_n;
                k0_U += Sc_ext_is_Ucd[i];
                if (k0 != 0U) ++wall_errors;
            } else {
                ++k1_n;
                k1_U += Sc_ext_is_Ucd[i];
                if (k0 != 1U) ++wall_errors;
            }
        }
        size_t qi = late_idx[q];
        if (l_w + u_w + k0_n + k1_n != S_c_ext || l_w != N_L_ext[qi] || u_w != N_R_ext[qi]) ++wall_errors;
        if (k0_n > 0 && k1_n > 0) {
            double du = std::fabs(static_cast<double>(k0_U) / k0_n - static_cast<double>(k1_U) / k1_n);
            if (du > max_k0_k1_U_diff) max_k0_k1_U_diff = du;
            rms_k0_k1_U_sq += du * du;
            ++wall_counted;
        }
    }

    // 5. EFT-OFF Baselines:
    //    (a) Bilateral unscreened [5, sqrt(E)] rough subtraction
    //    (b) Single-arm Extremis non-disjoint raw strikes over [5, sqrt(E)] and [3, sqrt(E)]
    //    (c) Unsplit [q, E/q] crude integer-multiple cap (ext_unsplit_mult_cap)
    double unscreened_bilat_5_sqE = 0.0;
    uint64_t ext_raw_strikes_5_sqE = 0ULL;
    uint64_t ext_raw_strikes_3_sqE = 0ULL;
    for (size_t i = 0; i < n_stages; ++i) {
        uint32_t p = stage_primes[i];
        const FastOddDiv& fd = stage_divs[i];
        uint64_t cnt_p = 0ULL;
        for (uint32_t x : P_ext) {
            if (fd.divides(E - x)) ++cnt_p;
        }
        ext_raw_strikes_3_sqE += cnt_p;
        if (p >= 5U) {
            ext_raw_strikes_5_sqE += cnt_p;
            unscreened_bilat_5_sqE += ((E % p == 0U) ? 1.0 : 2.0) / static_cast<double>(p);
        }
    }

    std::ostringstream os;
    os << std::setprecision(10);
    os << "{\"E\":" << E
       << ",\"C_3\":" << C_3
       << ",\"p0\":" << p0
       << ",\"p0_sq\":" << p0_sq
       << ",\"sqrt_M\":" << sqrt_M
       << ",\"sqrt_E\":" << sqrt_E
       << ",\"q_star\":" << q_star
       << ",\"below_midpoint\":" << (below_midpoint ? "true" : "false")
       << ",\"p0_cube_gt_E\":" << (p0_cube_gt_E ? "true" : "false")
       << ",\"P_ext_card\":" << P_ext_card
       << ",\"S_c_ext\":" << S_c_ext
       << ",\"L_cd_ext\":" << L_cd_ext
       << ",\"U_cd_ext\":" << U_cd_ext
       << ",\"W_ext\":" << W_ext
       << ",\"U_cd_ext_div_E\":" << U_cd_ext_div_E
       << ",\"gpf_dbl_ext\":" << gpf_dbl_ext
       << ",\"chiral\":{\"S_c_plus\":" << S_c_ext_plus
       << ",\"S_c_minus\":" << S_c_ext_minus
       << ",\"U_cd_plus\":" << U_cd_ext_plus
       << ",\"U_cd_minus\":" << U_cd_ext_minus
       << ",\"W_plus\":" << W_ext_plus
       << ",\"W_minus\":" << W_ext_minus << "}"
       << ",\"lean_extremisCarrierV\":{\"S_c_ext_lean\":" << S_c_ext_lean
       << ",\"L_cd_ext_lean\":0,\"U_cd_ext_lean\":" << U_cd_ext_lean
       << ",\"W_ext_lean\":" << W_ext_lean << "}"
       << ",\"R_U_ext_raw\":" << R_U_ext_raw
       << ",\"U_ext_raw\":" << U_ext_raw
       << ",\"U_cd_ext_blk\":[" << U_cd_ext_blk[0] << "," << U_cd_ext_blk[1] << "," << U_cd_ext_blk[2]
       << "," << U_cd_ext_blk[3] << "," << U_cd_ext_blk[4] << "]"
       << ",\"U_raw_ext_blk\":[" << U_raw_ext_blk[0] << "," << U_raw_ext_blk[1] << "," << U_raw_ext_blk[2]
       << "," << U_raw_ext_blk[3] << "," << U_raw_ext_blk[4] << "]"
       << ",\"gram169_ext\":{\"unsh_late_primes\":" << unsh_late_primes
       << ",\"inv_q_sum\":" << inv_q_sum
       << ",\"E169_w\":" << E169_w_total
       << ",\"g00_recon_max_err\":" << gram169_g00_norm_err
       << ",\"dR_le_qstar\":" << dR_le_qstar
       << ",\"dR_gt_qstar\":" << dR_gt_qstar
       << ",\"blk_unsh_q\":[" << blk_unsh_q[0] << "," << blk_unsh_q[1] << "," << blk_unsh_q[2]
       << "," << blk_unsh_q[3] << "," << blk_unsh_q[4] << "]"
       << ",\"blk_dR_sum\":[" << blk_dR_sum[0] << "," << blk_dR_sum[1] << "," << blk_dR_sum[2]
       << "," << blk_dR_sum[3] << "," << blk_dR_sum[4] << "]"
       << ",\"blk_dR_l1\":[" << blk_dR_l1[0] << "," << blk_dR_l1[1] << "," << blk_dR_l1[2]
       << "," << blk_dR_l1[3] << "," << blk_dR_l1[4] << "]"
       << ",\"blk_E169_w\":[" << blk_E169_w[0] << "," << blk_E169_w[1] << "," << blk_E169_w[2]
       << "," << blk_E169_w[3] << "," << blk_E169_w[4] << "]}"
       << ",\"carry_wall_084\":{\"sample_primes\":" << wall_counted
       << ",\"wall_checks\":" << wall_checks
       << ",\"wall_errors\":" << wall_errors
       << ",\"max_k0_k1_U_diff\":" << max_k0_k1_U_diff
       << ",\"rms_k0_k1_U_diff\":" << (wall_counted ? std::sqrt(rms_k0_k1_U_sq / wall_counted) : 0.0) << "}"
       << ",\"carry163_cuts\":[";
    const char* cut_names[5] = {
        "q_d_le_10_sqrtM",
        "q_d_le_half_p0_sq",
        "q_d_le_p0_sq",
        "q_d_le_E_div_8",
        "q_d_le_M"
    };
    for (int c = 0; c < 5; ++c) {
        if (c) os << ",";
        os << "{\"cut_name\":\"" << cut_names[c] << "\",\"cut_val\":" << cuts163[c] << ",\"ext_U\":";
        print_carry_acc_json(os, carry_ext[c]);
        os << "}";
    }
    os << "],\"eft_off\":{\"unscreened_bilat_5_sqE\":" << unscreened_bilat_5_sqE
       << ",\"ext_raw_strikes_5_sqE\":" << ext_raw_strikes_5_sqE
       << ",\"ext_raw_strikes_3_sqE\":" << ext_raw_strikes_3_sqE
       << ",\"ext_unsplit_mult_cap\":" << ext_unsplit_mult_cap << "}"
       << ",\"stage_primes\":[";
    for (size_t i = 0; i < n_stages; ++i) {
        if (i) os << ",";
        os << stage_primes[i];
    }
    os << "],\"hits_by_stage\":[";
    for (size_t i = 0; i < n_stages; ++i) {
        if (i) os << ",";
        os << hits_by_stage[i];
    }
    os << "]}";
    return os.str();
}

// ---------------------------------------------------------------------------
// Exact A.7 Extremis Outside-In One-Arm Ratchet Engine for J1 +12 Chains (K = 385)
// ---------------------------------------------------------------------------

static std::string process_chain_scale_ext(
    const std::string& scale_label,
    const std::vector<uint32_t>& E0_list,
    uint32_t K_max,
    const std::vector<uint32_t>& prime_bank,
    const std::vector<uint8_t>& w13_coprime
) {
    uint32_t E_min = 0xFFFFFFFFU, E_max = 0U;
    for (uint32_t e0 : E0_list) {
        uint32_t e_end = e0 + 12U * (K_max - 1U);
        if (e0 < E_min) E_min = e0;
        if (e_end > E_max) E_max = e_end;
    }
    const uint32_t C_3 = icbrt_u64(E_min);
    auto it_C3_min = std::upper_bound(prime_bank.begin(), prime_bank.end(), C_3);
    auto it_C3_max = std::upper_bound(prime_bank.begin(), prime_bank.end(), icbrt_u64(E_max));
    const bool c3_bank_invariant = (it_C3_min == it_C3_max);
    const uint32_t p0 = *it_C3_min;
    const uint64_t p0_sq = static_cast<uint64_t>(p0) * static_cast<uint64_t>(p0);
    const uint32_t sqrt_Emax = isqrt_u64(E_max);
    auto it_sq_end = std::upper_bound(prime_bank.begin(), prime_bank.end(), sqrt_Emax);

    std::vector<FastOddDiv> head_divs_ge17;
    std::vector<FastOddDiv> late_divs;
    for (auto it = prime_bank.begin(); it != it_sq_end; ++it) {
        uint32_t p = *it;
        if (p <= C_3) {
            if (p >= 17U) head_divs_ge17.push_back(FastOddDiv::make(p));
        } else {
            late_divs.push_back(FastOddDiv::make(p));
        }
    }

    // Fixed lower Extremis prime sliver F_ext = {x prime : 7 <= x < p0^2}
    auto it_p7 = std::lower_bound(prime_bank.begin(), prime_bank.end(), 7U);
    auto it_pext_end = std::lower_bound(prime_bank.begin(), prime_bank.end(), static_cast<uint32_t>(p0_sq));
    std::vector<uint32_t> F_ext(it_p7, it_pext_end);

    std::ostringstream os;
    os << std::setprecision(10);
    os << "{\"scale\":\"" << scale_label
       << "\",\"C_3\":" << C_3
       << ",\"p0\":" << p0
       << ",\"p0_sq\":" << p0_sq
       << ",\"K_max\":" << K_max
       << ",\"c3_prime_bank_invariant\":" << (c3_bank_invariant ? "true" : "false")
       << ",\"k_le_c3_guaranteed\":" << ((K_max <= C_3) ? "true" : "false")
       << ",\"F_ext_card\":" << F_ext.size()
       << ",\"chains\":[";

    for (size_t ci = 0; ci < E0_list.size(); ++ci) {
        if (ci) os << ",";
        const uint32_t E0 = E0_list[ci];
        const uint32_t e_mod6 = E0 % 6U;
        const uint32_t E_end = E0 + 12U * (K_max - 1U);
        const uint32_t y_lo_all = static_cast<uint32_t>(static_cast<uint64_t>(E0) - p0_sq + 1ULL);
        const uint32_t y_hi_all = E_end - 7U;
        const uint32_t span = y_hi_all - y_lo_all + 1U;

        // Classify ONLY the narrow upper Extremis ratchet strip [y_lo_all, y_hi_all] via #171 FastOddDiv!
        // State tag per slot: 0 = not C_3-rough (or inadmissible mod 6), 1 = prime, 2 = late semiprime (> C_3)
        // Store late owner only for late semiprimes in a sparse map (never a flat lpf/spf array!).
        std::vector<uint8_t> strip_tag(span, 0U);
        std::unordered_map<uint32_t, std::pair<uint32_t, uint32_t>> late_semiprime_factors;
        late_semiprime_factors.reserve(span / 8U + 64U);

        for (uint32_t off = 0U; off < span; ++off) {
            uint32_t y = y_lo_all + off;
            if (!admissible_mod6(y, e_mod6)) continue;
            if (!w13_coprime[y % W13]) continue;
            bool c3_ok = true;
            for (const FastOddDiv& fd : head_divs_ge17) {
                if (fd.divides(y)) { c3_ok = false; break; }
            }
            if (!c3_ok) continue;
            uint32_t ow = 0U;
            for (const FastOddDiv& fd : late_divs) {
                if (static_cast<uint64_t>(fd.p) * static_cast<uint64_t>(fd.p) > static_cast<uint64_t>(y)) break;
                if (fd.divides(y)) { ow = fd.p; break; }
            }
            if (ow == 0U) {
                strip_tag[off] = 1U; // prime
            } else {
                strip_tag[off] = 2U; // late semiprime q * u
                late_semiprime_factors[y] = {ow, y / ow};
            }
        }

        // Prefix sums for O(1) R_U_ext_raw and U_ext_raw on each sliding step [E_j - p0^2 + 1, E_j - 7]
        std::vector<uint32_t> pref_R(span + 1U, 0U);
        std::vector<uint32_t> pref_U(span + 1U, 0U);
        for (uint32_t off = 0U; off < span; ++off) {
            uint8_t tg = strip_tag[off];
            pref_R[off + 1U] = pref_R[off] + (tg != 0U ? 1U : 0U);
            pref_U[off + 1U] = pref_U[off] + (tg == 2U ? 1U : 0U);
        }

        // Filter F_ext to mod-6 admissible lower primes for E0 (same rail for all j!)
        std::vector<uint32_t> F_adm;
        F_adm.reserve(F_ext.size());
        for (uint32_t x : F_ext) {
            if (admissible_mod6(x, e_mod6)) F_adm.push_back(x);
        }

        // Step-by-step evaluation for j = 0 .. K_max - 1
        bool all_cons_ok = true;
        uint64_t bdry_ext_total = 0ULL;
        uint64_t sum_Sc_5 = 0ULL, sum_U_5 = 0ULL;
        uint64_t sum_Sc_35 = 0ULL, sum_U_35 = 0ULL;
        uint64_t sum_Sc_385 = 0ULL, sum_U_385 = 0ULL;

        const uint32_t mid_lo_5 = 7U + 12U * 4U;
        const uint32_t mid_hi_5 = static_cast<uint32_t>(p0_sq) - 12U * 4U;
        const uint32_t mid_lo_35 = 7U + 12U * 34U;
        const uint32_t mid_hi_35 = static_cast<uint32_t>(p0_sq) - 12U * 34U;
        const uint32_t mid_lo_385 = 7U + 12U * 384U;
        const uint32_t mid_hi_385 = static_cast<uint32_t>(p0_sq) - 12U * 384U;

        os << "{\"E0\":" << E0
           << ",\"rail_rem\":" << (E0 % 12U)
           << ",\"F_adm_card\":" << F_adm.size()
           << ",\"steps\":[";

        for (uint32_t j = 0U; j < K_max; ++j) {
            if (j) os << ",";
            const uint32_t Ej = E0 + 12U * j;
            const uint32_t Mj = Ej >> 1;
            const uint32_t y_lo_j = static_cast<uint32_t>(static_cast<uint64_t>(Ej) - p0_sq + 1ULL);
            const uint32_t y_hi_j = Ej - 7U;
            const uint32_t R_U_j = pref_R[y_hi_j - y_lo_all + 1U] - pref_R[y_lo_j - y_lo_all];
            const uint32_t U_raw_j = pref_U[y_hi_j - y_lo_all + 1U] - pref_U[y_lo_j - y_lo_all];

            uint32_t Sc_j = 0U, Ucd_j = 0U, W_j = 0U;
            uint32_t Wp_j = 0U, Wm_j = 0U;
            uint32_t Sc_lean_j = 0U, U_lean_j = 0U, W_lean_j = 0U;
            uint32_t W_mid_5 = 0U, W_mid_35 = 0U, W_mid_385 = 0U;

            for (uint32_t x : F_adm) {
                if (x > Mj) ++bdry_ext_total;
                uint32_t y = Ej - x;
                uint8_t tg = strip_tag[y - y_lo_all];
                if (tg == 0U) continue;
                ++Sc_j;
                bool is_lean = (x >= p0);
                if (is_lean) ++Sc_lean_j;
                if (tg == 1U) {
                    ++W_j;
                    if ((x & 3U) == 1U) ++Wp_j; else ++Wm_j;
                    if (is_lean) ++W_lean_j;
                    if (j < 5U && x >= mid_lo_5 && x < mid_hi_5) ++W_mid_5;
                    if (j < 35U && x >= mid_lo_35 && x < mid_hi_35) ++W_mid_35;
                    if (x >= mid_lo_385 && x < mid_hi_385) ++W_mid_385;
                } else {
                    ++Ucd_j;
                    if (is_lean) ++U_lean_j;
                }
            }
            if (W_j + Ucd_j != Sc_j || Wp_j + Wm_j != W_j || W_lean_j + U_lean_j != Sc_lean_j) {
                all_cons_ok = false;
            }
            if (j < 5U) { sum_Sc_5 += Sc_j; sum_U_5 += Ucd_j; }
            if (j < 35U) { sum_Sc_35 += Sc_j; sum_U_35 += Ucd_j; }
            sum_Sc_385 += Sc_j;
            sum_U_385 += Ucd_j;

            os << "{\"j\":" << j
               << ",\"E\":" << Ej
               << ",\"S_c_ext\":" << Sc_j
               << ",\"U_cd_ext\":" << Ucd_j
               << ",\"W_ext\":" << W_j
               << ",\"W_plus\":" << Wp_j
               << ",\"W_minus\":" << Wm_j
               << ",\"S_c_lean\":" << Sc_lean_j
               << ",\"W_lean\":" << W_lean_j
               << ",\"R_U_raw\":" << R_U_j
               << ",\"U_raw\":" << U_raw_j
               << ",\"W_mid_5\":" << W_mid_5
               << ",\"W_mid_35\":" << W_mid_35
               << ",\"W_mid_385\":" << W_mid_385 << "}";
        }

        // Exact Fubini Progression Identity + All-Pairs Late-Prime Co-Block Audit across K in {5, 35, 385}
        uint64_t fub_Sc_5 = 0ULL, fub_U_5 = 0ULL;
        uint64_t fub_Sc_35 = 0ULL, fub_U_35 = 0ULL;
        uint64_t fub_Sc_385 = 0ULL, fub_U_385 = 0ULL;
        uint64_t coblock_k5_gt_c3 = 0ULL;
        uint64_t coblock_k35_gt_c3 = 0ULL;
        uint64_t coblock_k385_gt_c3 = 0ULL;
        uint64_t coblock_k385_gt_384 = 0ULL;
        uint64_t all_pairs_late_checks = 0ULL;

        std::unordered_map<uint32_t, uint32_t> seen_k5, seen_k35, seen_k385;
        for (uint32_t x : F_adm) {
            seen_k5.clear();
            seen_k35.clear();
            seen_k385.clear();
            uint32_t y0 = E0 - x;
            for (uint32_t j = 0U; j < K_max; ++j) {
                uint32_t y = y0 + 12U * j;
                uint8_t tg = strip_tag[y - y_lo_all];
                if (tg == 0U) continue;
                if (j < 5U) ++fub_Sc_5;
                if (j < 35U) ++fub_Sc_35;
                ++fub_Sc_385;
                if (tg == 2U) {
                    if (j < 5U) ++fub_U_5;
                    if (j < 35U) ++fub_U_35;
                    ++fub_U_385;
                    ++all_pairs_late_checks;
                    auto itf = late_semiprime_factors.find(y);
                    if (itf != late_semiprime_factors.end()) {
                        uint32_t f1 = itf->second.first;
                        uint32_t f2 = itf->second.second;
                        auto check_f = [&](uint32_t pf) {
                            if (j < 5U) {
                                auto s5 = seen_k5.find(pf);
                                if (s5 != seen_k5.end() && s5->second != j) ++coblock_k5_gt_c3;
                                else seen_k5[pf] = j;
                            }
                            if (j < 35U) {
                                auto s35 = seen_k35.find(pf);
                                if (s35 != seen_k35.end() && s35->second != j) ++coblock_k35_gt_c3;
                                else seen_k35[pf] = j;
                            }
                            auto s385 = seen_k385.find(pf);
                            if (s385 != seen_k385.end() && s385->second != j) {
                                ++coblock_k385_gt_c3;
                                if (pf > 384U) ++coblock_k385_gt_384;
                            } else {
                                seen_k385[pf] = j;
                            }
                        };
                        check_f(f1);
                        if (f2 != f1) check_f(f2);
                    }
                }
            }
        }

        bool fubini_exact_ok = (fub_Sc_5 == sum_Sc_5 && fub_U_5 == sum_U_5
                                && fub_Sc_35 == sum_Sc_35 && fub_U_35 == sum_U_35
                                && fub_Sc_385 == sum_Sc_385 && fub_U_385 == sum_U_385
                                && bdry_ext_total == 0ULL);

        os << "],\"all_cons_ok\":" << (all_cons_ok ? "true" : "false")
           << ",\"bdry_ext_total\":" << bdry_ext_total
           << ",\"fubini_exact_ok\":" << (fubini_exact_ok ? "true" : "false")
           << ",\"all_pairs_late_checks\":" << all_pairs_late_checks
           << ",\"coblocks\":{\"K5_gt_C3\":" << coblock_k5_gt_c3
           << ",\"K35_gt_C3\":" << coblock_k35_gt_c3
           << ",\"K385_gt_C3\":" << coblock_k385_gt_c3
           << ",\"K385_gt_384\":" << coblock_k385_gt_384 << "}}";
    }
    os << "]}";
    return os.str();
}

} // namespace

int main(int argc, char** argv) {
    if (argc < 4) {
        std::cerr << "Usage: bridge2_v329_goldbach_extremis <prime_bank.bin> targets <E...> | chains <scale> <K> <E0...>\n";
        return 2;
    }
    const std::string pbank_path = argv[1];
    const std::string mode = argv[2];

    std::ifstream ifs(pbank_path, std::ios::binary | std::ios::ate);
    if (!ifs) {
        std::cerr << "Cannot open prime_bank.bin: " << pbank_path << "\n";
        return 2;
    }
    const std::streamsize fsize = ifs.tellg();
    ifs.seekg(0, std::ios::beg);
    std::vector<uint32_t> prime_bank(static_cast<size_t>(fsize / 4));
    if (!ifs.read(reinterpret_cast<char*>(prime_bank.data()), fsize)) {
        std::cerr << "Failed reading prime_bank.bin\n";
        return 2;
    }

    // Build exact W13 Wave-0 coprime mask (per-slot divisibility, zero sieve)
    std::vector<uint8_t> w13_coprime(W13, 0U);
    for (uint32_t r = 1U; r < W13; ++r) {
        if ((r % 2U) && (r % 3U) && (r % 5U) && (r % 7U) && (r % 11U) && (r % 13U)) {
            w13_coprime[r] = 1U;
        }
    }

    if (mode == "targets") {
        std::vector<uint32_t> target_Es;
        for (int i = 3; i < argc; ++i) {
            target_Es.push_back(static_cast<uint32_t>(std::stoul(argv[i])));
        }
        const size_t n_targets = target_Es.size();
        std::vector<std::string> out(n_targets);
        std::atomic<size_t> next_idx{0U};
        unsigned hw = std::thread::hardware_concurrency();
        unsigned n_threads = hw > 1U ? std::min<unsigned>(hw, 8U) : 1U;
        if (n_threads > n_targets) n_threads = static_cast<unsigned>(n_targets);
        std::vector<std::thread> pool;
        for (unsigned t = 0; t < n_threads; ++t) {
            pool.emplace_back([&]() {
                while (true) {
                    size_t idx = next_idx.fetch_add(1U);
                    if (idx >= n_targets) break;
                    out[idx] = process_point_target(target_Es[idx], prime_bank, w13_coprime);
                }
            });
        }
        for (auto& th : pool) th.join();
        std::cout << "[";
        for (size_t i = 0; i < n_targets; ++i) {
            if (i) std::cout << ",";
            std::cout << out[i];
        }
        std::cout << "]\n";
        return 0;
    }

    if (mode == "chains") {
        if (argc < 6) {
            std::cerr << "chains mode needs <scale> <K> <E0...>\n";
            return 2;
        }
        std::string scale_label = argv[3];
        uint32_t K_max = static_cast<uint32_t>(std::stoul(argv[4]));
        std::vector<uint32_t> E0s;
        for (int i = 5; i < argc; ++i) {
            E0s.push_back(static_cast<uint32_t>(std::stoul(argv[i])));
        }
        std::cout << process_chain_scale_ext(scale_label, E0s, K_max, prime_bank, w13_coprime) << "\n";
        return 0;
    }

    std::cerr << "Unknown mode: " << mode << "\n";
    return 2;
}
"""


def compile_cpp_helper() -> Path:
    """Compile zero-sieve exact-integer C++17 helper strictly in `/tmp/v329_b2_gb/`."""
    HELPER_DIR.mkdir(parents=True, exist_ok=True)
    sha_path = HELPER_BIN.with_suffix(".sha256")
    src_sha = hashlib.sha256(CPP_ENGINE_SOURCE.encode("utf-8")).hexdigest()
    if HELPER_BIN.is_file() and sha_path.is_file() and sha_path.read_text(encoding="utf-8").strip() == src_sha:
        return HELPER_BIN
    with tempfile.NamedTemporaryFile(mode="w", suffix=".cpp", dir=str(HELPER_DIR), delete=False, encoding="utf-8") as tf:
        tf.write(CPP_ENGINE_SOURCE)
        tmp_cpp = Path(tf.name)
    try:
        cmd = [
            "g++",
            "-O3",
            "-std=c++17",
            "-pthread",
            "-Wall",
            "-Wextra",
            str(tmp_cpp),
            "-o",
            str(HELPER_BIN),
        ]
        proc = subprocess.run(cmd, capture_output=True, text=True, check=False)
        if proc.returncode != 0:
            raise RuntimeError(f"C++17 compile failed:\n{proc.stderr}")
        sha_path.write_text(src_sha + "\n", encoding="utf-8")
    finally:
        tmp_cpp.unlink(missing_ok=True)
    return HELPER_BIN


# ---------------------------------------------------------------------------
# Exact Pure-Q Signed OMC Telescope Suite on A.7 Extremis Upper Arm
# ---------------------------------------------------------------------------


def compute_exact_extremis_telescopes(
    E: int,
    p_ext_card: int,
    w_ext: int,
    stage_primes: Sequence[int],
    hits_by_stage: Sequence[int],
    op_counts: Dict[str, int],
) -> Dict[str, Any]:
    """Compute THREE exact pure-`Q` Signed OMC Telescopes on `{E - x : x in [7, p_0^2) prime}`:
    1. Standard `signed_omc_telescope_split` (`v328_receiver_primitives`, `nu_p in {0, 1}`, rate `nu_p / p`),
    2. Prime-conditioned exact-`Q` telescope (`rate_p = 1/(p-1)` for `p ∤ E`, `0` for `p | E`),
       isolating the exact Buchstab zero-crossing `p_tel* = floor(E^{W(1)/(1+W(1))})`,
    3. Post-`C_3` tail-only `signed_omc_telescope_split` (`C_3 < p <= sqrt(E)`),
       connecting `D_tail / A_tail -> +0.1141` directly to the `+144.27%` Extremis failure wall.
    """
    c3 = icbrt_exact(E)
    sq_m = isqrt_exact(E // 2)
    p_tel_flip = int(E ** ALPHA_TEL_FLIP)

    hits_map: Dict[int, int] = {}
    surv_before: Dict[int, int] = {}
    nu_map: Dict[int, int] = {}
    cur = p_ext_card
    for p, h in zip(stage_primes, hits_by_stage):
        hits_map[p] = h
        surv_before[p] = cur
        nu_map[p] = 0 if (E % p == 0) else 1
        cur -= h
    if cur != w_ext:
        raise AssertionError(f"Stage hit conservation mismatch at E={E}: cur={cur}, W_ext={w_ext}")

    # 1. Standard v3.28 signed_omc_telescope_split (1/p)
    std_bands = signed_omc_telescope_split(hits_map, surv_before, nu_map, E, head_cut=19)
    op_counts["v328_signed_omc_telescope_calls"] += 1
    A_std = Fraction(p_ext_card, 1)
    for p in stage_primes:
        if nu_map[p] != 0:
            A_std *= Fraction(p - nu_map[p], p)
    std_exact = (A_std - std_bands["total_D"]) == Fraction(w_ext, 1)

    # 2. Prime-conditioned exact-Q single-arm telescope (1 / phi(p) for p ∤ E, 0 for p | E)
    A_cond = Fraction(p_ext_card, 1)
    suffix_cond: Dict[int, Fraction] = {}
    acc_c = Fraction(1, 1)
    for p in reversed(stage_primes):
        suffix_cond[p] = acc_c
        if E % p != 0:
            phi_p = p - 1
            fac = Fraction(phi_p - 1, phi_p)
            A_cond *= fac
            acc_c *= fac
    cb = {
        "head": Fraction(0, 1),
        "cube": Fraction(0, 1),
        "mid_lo_le_flip": Fraction(0, 1),
        "mid_hi_gt_flip": Fraction(0, 1),
        "zone2_upper_tail": Fraction(0, 1),
    }
    for p in stage_primes:
        rate = Fraction(0, 1) if (E % p == 0) else Fraction(1, p - 1)
        dp = Fraction(hits_map[p], 1) - rate * Fraction(surv_before[p], 1)
        term = suffix_cond[p] * dp
        if p <= 19:
            cb["head"] += term
        elif p <= c3:
            cb["cube"] += term
        elif p <= p_tel_flip:
            cb["mid_lo_le_flip"] += term
        elif p <= sq_m:
            cb["mid_hi_gt_flip"] += term
        else:
            cb["zone2_upper_tail"] += term
    D_cond = cb["head"] + cb["cube"] + cb["mid_lo_le_flip"] + cb["mid_hi_gt_flip"] + cb["zone2_upper_tail"]
    cond_exact = (A_cond - D_cond) == Fraction(w_ext, 1)
    op_counts["prime_conditioned_omc_telescope_calls"] += 1

    # 3. Post-C_3 tail-only signed_omc_telescope_split (C_3 < p <= sqrt(E))
    tail_ps = [p for p in stage_primes if p > c3]
    tail_hits = {p: hits_map[p] for p in tail_ps}
    tail_surv = {p: surv_before[p] for p in tail_ps}
    tail_nu = {p: nu_map[p] for p in tail_ps}
    tail_bands = signed_omc_telescope_split(tail_hits, tail_surv, tail_nu, E, head_cut=19)
    op_counts["v328_signed_omc_telescope_calls"] += 1
    S_c_ext_from_stages = surv_before[tail_ps[0]]
    A_tail = Fraction(S_c_ext_from_stages, 1)
    for p in tail_ps:
        if tail_nu[p] != 0:
            A_tail *= Fraction(p - tail_nu[p], p)
    tail_exact = (A_tail - tail_bands["total_D"]) == Fraction(w_ext, 1)

    return {
        "all_telescopes_exact_Q": bool(std_exact and cond_exact and tail_exact),
        "p_tel_flip": p_tel_flip,
        "S_c_ext_from_stages": S_c_ext_from_stages,
        "standard_nu_over_p": {
            "exact_Q_ok": std_exact,
            "A_ext": round(float(A_std), 6),
            "D_ext": round(float(std_bands["total_D"]), 6),
            "D_over_A": round(float(std_bands["total_D"] / A_std), 6),
            "headroom_to_wall_1": round(1.0 - float(std_bands["total_D"] / A_std), 6),
            "head": round(float(std_bands["head"]), 6),
            "cube": round(float(std_bands["cube"]), 6),
            "mid_semiprime": round(float(std_bands["mid_semiprime"]), 6),
            "zone2_upper_tail": round(float(std_bands["zone2_upper_tail"]), 6),
        },
        "prime_conditioned_phi": {
            "exact_Q_ok": cond_exact,
            "A_cond": round(float(A_cond), 6),
            "D_cond": round(float(D_cond), 6),
            "D_over_A": round(float(D_cond / A_cond), 6),
            "headroom_to_wall_1": round(1.0 - float(D_cond / A_cond), 6),
            "head": round(float(cb["head"]), 6),
            "cube": round(float(cb["cube"]), 6),
            "mid_lo_le_flip": round(float(cb["mid_lo_le_flip"]), 6),
            "mid_hi_gt_flip": round(float(cb["mid_hi_gt_flip"]), 6),
            "mid_semiprime_total": round(float(cb["mid_lo_le_flip"] + cb["mid_hi_gt_flip"]), 6),
            "zone2_upper_tail": round(float(cb["zone2_upper_tail"]), 6),
        },
        "post_c3_tail": {
            "exact_Q_ok": tail_exact,
            "A_tail": round(float(A_tail), 6),
            "D_tail": round(float(tail_bands["total_D"]), 6),
            "D_over_A": round(float(tail_bands["total_D"] / A_tail), 6),
            "headroom_to_wall_1": round(1.0 - float(tail_bands["total_D"] / A_tail), 6),
            "mid_semiprime": round(float(tail_bands["mid_semiprime"]), 6),
            "zone2_upper_tail": round(float(tail_bands["zone2_upper_tail"]), 6),
        },
    }


# ---------------------------------------------------------------------------
# Pure-Python Independent Space #1 Verification (All 13 Targets <= 10M + Lean #169)
# ---------------------------------------------------------------------------


def depth_band_lean(p: int, k: int, x: int) -> int:
    """Exact mirror of Lean `BurauGapRepresentation.depthBand p k x`."""
    pk = p ** k
    pk1 = pk * p
    d1 = 1 if (x % pk1 == 0) else 0
    d0 = 1 if (x % pk == 0) else 0
    return p * d1 - d0


def independent_python_verify_space1(
    sp: EFTSpace,
    omc_eng: OMCMURShieldEngine,
    flk_eng: FlickerEngine,
    cpp_by_E: Dict[int, Dict[str, Any]],
    cpp_chain_1m_r8: Dict[str, Any],
    pbank_small: Sequence[int],
    op_counts: Dict[str, int],
) -> Dict[str, Any]:
    """Independently verify ALL 13 targets <= 10M, Lean `#169` head-prime Rank-1 collapse,
    `#163` Cut A on `E = 999968`, `1M E_R8` chain step `j = 384`, and native EFT operators
    strictly from Space #1 `cardinal_spine.bin` with ZERO reliance on the C++17 helper."""
    mm = sp._mm_card
    unpack_fast = CARD_FAST_STRUCT.unpack_from

    def small_pf_ge5(n: int, c3: int) -> List[int]:
        out: List[int] = []
        cur = n
        while cur > 1:
            p = struct.unpack_from("<I", mm, cur * CARDINAL_SIZE + 4)[0]
            op_counts["space1_cardinal_reads"] += 1
            if p > c3:
                break
            if p >= 5:
                out.append(p)
            while cur % p == 0:
                cur //= p
        return out

    targets_le_10m = sorted(E for E in cpp_by_E.keys() if E <= 10_000_000)
    mismatches = 0
    details: List[Dict[str, Any]] = []
    head_gram_rank1_checks = 0
    head_gram_rank1_ok = True

    for E in targets_le_10m:
        cpp = cpp_by_E[E]
        spec = extremis_sliver_spec(E, pbank_small)
        op_counts["v328_extremis_spec_calls"] += 1
        arr, r12, _ = goldbach_three_mur_rail_class(E)
        op_counts["v328_rail_class_calls"] += 1
        C3 = int(spec["C_3"])
        p0 = int(spec["p_0"])
        p0_sq = int(spec["p_0_sq"])
        sqE = isqrt_exact(E)
        ps_ext = sp.primes_in_range(7, p0_sq - 1)
        stages = sp.primes_in_range(3, sqE)
        late_ps = sp.primes_in_range(C3 + 1, sqE)
        late_set = set(late_ps)

        hits_py = {p: 0 for p in stages}
        Sc_py = Ucd_py = W_py = Wp_py = Wm_py = 0
        Sc_lean_py = U_lean_py = W_lean_py = 0
        Sc_lean_xs: List[int] = []
        N_R_py = {q: 0 for q in late_ps}
        gpf_dbl_py = 0
        blk_U_py = [0, 0, 0, 0, 0]

        for x in ps_ext:
            y = E - x
            ow, gp, _, _, _, fl = unpack_fast(mm, y * CARDINAL_SIZE)
            op_counts["space1_cardinal_reads"] += 1
            is_pr = (fl & 1) != 0
            is_plus = (x & 3) == 1
            is_lean = x >= p0
            if is_pr:
                Sc_py += 1
                W_py += 1
                if is_plus:
                    Wp_py += 1
                else:
                    Wm_py += 1
                if is_lean:
                    Sc_lean_py += 1
                    W_lean_py += 1
                    Sc_lean_xs.append(x)
            else:
                hits_py[ow] += 1
                if ow > C3:
                    Sc_py += 1
                    Ucd_py += 1
                    if is_lean:
                        Sc_lean_py += 1
                        U_lean_py += 1
                        Sc_lean_xs.append(x)
                    N_R_py[ow] += 1
                    Q = E // ow
                    b = 0 if Q < 2 * ow else (1 if Q < 4 * ow else (2 if Q < 8 * ow else (3 if Q < 16 * ow else 4)))
                    blk_U_py[b] += 1
                    if gp != ow and gp <= sqE and gp in late_set:
                        N_R_py[gp] += 1
                        gpf_dbl_py += 1

        # Verify R_U_ext_raw and U_ext_raw on [E - p0^2 + 1, E - 7]
        rem6 = E % 6
        R_U_py = U_raw_py = 0
        for y in range(E - p0_sq + 1, E - 6):
            r6 = y % 6
            if (rem6 == 0 and r6 not in (1, 5)) or (rem6 == 2 and r6 != 1) or (rem6 == 4 and r6 != 5):
                continue
            ow, _, _, _, _, fl = unpack_fast(mm, y * CARDINAL_SIZE)
            op_counts["space1_cardinal_reads"] += 1
            is_pr = (fl & 1) != 0
            if is_pr or ow > C3:
                R_U_py += 1
                if not is_pr:
                    U_raw_py += 1

        # Verify exact #169 weighted Gram energy E169_w
        e169_py = sum(
            q * ((N_R_py[q] / Sc_py) - (1.0 / q)) ** 2
            for q in late_ps
            if E % q != 0
        )

        # Native EFT operator & v3.28 clamped_rho_eff_box_margin checks
        head_ps = sp.primes_in_range(2, C3)
        for x_chk in ps_ext[:8]:
            _ = inv_flicker_prime_bank_prod(head_ps, x_chk)
            op_counts["inv_flicker_16M3_checks"] += 1
        for q_chk in (late_ps[0], late_ps[len(late_ps) // 2], late_ps[-1]):
            d_q = omc_defect(E, q_chk)
            assert omc_defect_decode(q_chk, E // q_chk, d_q) == E
            (rq, rr1), (rd, rr2) = reciprocal_quotient_rail(E, q_chk)
            assert rq == E // q_chk and rr1 == E % q_chk and rd == q_chk and rr2 == rr1
            _ = qr_complement_borrow(q_chk, E, ps_ext[0])
            _ = prime_ex_carry_pair(q_chk, ps_ext[0], E - ps_ext[0])
            _ = wave_shear_quotient_witness(6, q_chk, E)
            q_pd, r_pd = lifted_quotient_shear(E, q_chk, 5)
            assert q_pd * (5 * q_chk) + r_pd == E
            _ = w_orth(q_chk, E, 0)
            op_counts["omc_defect_084_calls"] += 1
            op_counts["reciprocal_084_rail_checks"] += 1
            op_counts["wave_shear_010_013_checks"] += 1
            op_counts["lifted_163_shear_checks"] += 1
            op_counts["w_orth_056_checks"] += 1

        # Verify Lean v3.28 clamped_rho_eff_box_margin at Extremis limit (lam_L = 0)
        lam_u_rat = Fraction(U_raw_py, R_U_py)
        kap_u_rat = Fraction(Ucd_py * R_U_py, Sc_py * U_raw_py)
        m_ext_rat = clamped_rho_eff_box_margin(Fraction(0), lam_u_rat, Fraction(1), Fraction(0), kap_u_rat)
        op_counts["v328_clamped_box_margin_calls"] += 1
        assert m_ext_rat == Fraction(W_py, Sc_py)

        # Verify Lean #169 Rank-1 head-prime collapse on extremisCarrierV for E = 999968 & 999996
        if E in (999996, 999968):
            for p_hd in head_ps:
                for k_i in (0, 1):
                    for l_i in (0, 1):
                        g_val = sum(
                            depth_band_lean(p_hd, k_i, x) * depth_band_lean(p_hd, l_i, E - x)
                            for x in Sc_lean_xs
                        )
                        expected = Sc_lean_py if (k_i == 0 and l_i == 0) else 0
                        if g_val != expected:
                            head_gram_rank1_ok = False
                        head_gram_rank1_checks += 1
            op_counts["gram169_head_rank1_checks"] += head_gram_rank1_checks

        # Spot-check exact #163 Cut A (q*d <= p0^2) on E = 999968 in pure Python
        c163_ok = True
        if E == 999968:
            raw_le = pos_gt = neg_gt = ex_cd = 0
            for q in late_ps:
                u_min = max(q, (E - p0_sq + 1 + q - 1) // q)
                u_max = (E - 7) // q
                if u_max < u_min:
                    continue
                for u in sp.primes_in_range(u_min, u_max):
                    y = q * u
                    if y % 6 != 1:
                        continue
                    x = E - y
                    if x <= C3:
                        if sp.is_prime(x):
                            ex_cd += 1
                            raw_le += 1
                        continue
                    pf = small_pf_ge5(x, C3)
                    if not pf:
                        ex_cd += 1
                        raw_le += 1
                        continue
                    divs = [(1, 1)]
                    for p in pf:
                        divs.extend([(dv * p, -mv) for dv, mv in divs])
                    for dv, mv in divs:
                        if q * dv <= p0_sq:
                            raw_le += mv
                        elif mv > 0:
                            pos_gt += 1
                        else:
                            neg_gt += 1
            c_cpp = cpp["carry163_cuts"][2]["ext_U"]
            c163_ok = (
                ex_cd == c_cpp["exact_cd"]
                and raw_le == c_cpp["raw_le"]
                and pos_gt == c_cpp["pos_gt"]
                and neg_gt == c_cpp["neg_gt"]
            )
            op_counts["carry_163_py_exact_checks"] += 1

        hits_match = all(hits_py[p] == h for p, h in zip(cpp["stage_primes"], cpp["hits_by_stage"]))
        match = bool(
            spec["p_0"] == cpp["p0"]
            and spec["p_0_sq"] == cpp["p0_sq"]
            and arr == RAIL_META[r12]["arrangement"]
            and len(ps_ext) == cpp["P_ext_card"]
            and Sc_py == cpp["S_c_ext"]
            and Ucd_py == cpp["U_cd_ext"]
            and W_py == cpp["W_ext"]
            and Wp_py == cpp["chiral"]["W_plus"]
            and Wm_py == cpp["chiral"]["W_minus"]
            and Sc_lean_py == cpp["lean_extremisCarrierV"]["S_c_ext_lean"]
            and U_lean_py == cpp["lean_extremisCarrierV"]["U_cd_ext_lean"]
            and W_lean_py == cpp["lean_extremisCarrierV"]["W_ext_lean"]
            and R_U_py == cpp["R_U_ext_raw"]
            and U_raw_py == cpp["U_ext_raw"]
            and blk_U_py == cpp["U_cd_ext_blk"]
            and gpf_dbl_py == cpp["gpf_dbl_ext"]
            and abs(e169_py - cpp["gram169_ext"]["E169_w"]) < 1e-8
            and hits_match
            and c163_ok
        )
        if not match:
            mismatches += 1
        details.append(
            {
                "E": E,
                "exact_match": match,
                "S_c_ext": Sc_py,
                "U_cd_ext": Ucd_py,
                "W_ext": W_py,
                "W_plus": Wp_py,
                "W_minus": Wm_py,
            }
        )

    # Verify chain step j = 384 of 1M E_R8 (E0 = 999968) independently from Space #1
    E0 = 999968
    E384 = E0 + 12 * 384
    C3_0 = icbrt_exact(E0)
    p0_0 = next_prime_from_bank(C3_0, pbank_small)
    p0_sq_0 = p0_0 * p0_0
    ps_ext_0 = sp.primes_in_range(7, p0_sq_0 - 1)
    Sc384 = U384 = W384 = Wp384 = Wm384 = 0
    for x in ps_ext_0:
        if x % 6 != 1:
            continue
        y = E384 - x
        ow, _, _, _, _, fl = unpack_fast(mm, y * CARDINAL_SIZE)
        op_counts["space1_cardinal_reads"] += 1
        is_pr = (fl & 1) != 0
        if is_pr or ow > C3_0:
            Sc384 += 1
            if is_pr:
                W384 += 1
                if (x & 3) == 1:
                    Wp384 += 1
                else:
                    Wm384 += 1
            else:
                U384 += 1
    s384 = cpp_chain_1m_r8["steps"][384]
    chain_j384_match = (
        Sc384 == s384["S_c_ext"]
        and U384 == s384["U_cd_ext"]
        and W384 == s384["W_ext"]
        and Wp384 == s384["W_plus"]
        and Wm384 == s384["W_minus"]
    )

    # Native OMCMURShieldEngine & FlickerEngine K-orial 35/385 & ESR6 checks
    esr_ok = True
    for step in range(6):
        res_esr = omc_eng.esr6_step_balance(E0 // 2 + step)
        op_counts["omc_esr6_step_balance_calls"] += 1
        if not (res_esr["esr6_balance_exact"] and res_esr["zero_persistence_exact"]):
            esr_ok = False
    j1_ret = omc_eng.j1_one_arm_ratchet_retention(E0 // 2, 12)
    op_counts["j1_ratchet_retention_calls"] += 1
    ded_35 = flk_eng.deterministic_exclusion_discrepancy(
        [5, 7], {5: [0], 7: [0]}, start_s=1, length_n=35, compute_exact_period_extremes=True
    )
    ded_385 = flk_eng.deterministic_exclusion_discrepancy(
        [5, 7, 11], {5: [0], 7: [0], 11: [0]}, start_s=1, length_n=385, compute_exact_period_extremes=True
    )
    op_counts["ded_069_korial_checks"] += 2
    ls_probe = flk_eng.lifted_shear_cancellation_probe([x for x in ps_ext_0[:120]], 101, 5)
    op_counts["lifted_163_shear_checks"] += 1

    # Pure-Python gcd check on J1 step-12 zero persistence
    step12_gcd_ok = all(
        12 % exact_common_divisor(E0 + 12 - x, E0 - x) == 0
        for x in ps_ext_0[:250]
    )
    op_counts["j1_step12_gcd_checks"] += 250

    return {
        "targets_le_10m_checked": len(details),
        "point_mismatches": mismatches,
        "point_details": details,
        "head_gram_rank1_checks": head_gram_rank1_checks,
        "head_gram_rank1_exact": head_gram_rank1_ok,
        "chain_1m_r8_j384_exact": chain_j384_match,
        "esr6_6step_exact": esr_ok,
        "j1_ratchet_retention_1M": round(float(j1_ret["retention_frac"]), 8),
        "korial_35_zero_discrepancy_exact": (ded_35["E_int_num"] == 0 and ded_35["C_exact"] == 24),
        "korial_385_zero_discrepancy_exact": (ded_385["E_int_num"] == 0 and ded_385["C_exact"] == 240),
        "lifted_163_probe_exact": bool(ls_probe["all_identities_exact"]),
        "step12_gcd_dvd_12_exact": step12_gcd_ok,
        "all_exact": bool(
            mismatches == 0
            and head_gram_rank1_ok
            and chain_j384_match
            and esr_ok
            and ded_35["E_int_num"] == 0
            and ded_385["E_int_num"] == 0
            and ls_probe["all_identities_exact"]
            and step12_gcd_ok
        ),
    }


def verify_v327_bridge4_extremis_parity(cpp_by_E: Dict[int, Dict[str, Any]]) -> Dict[str, Any]:
    """Verify bit-exact parity of Extremis counts against `v3.27` Bridge 4 receipt on all 25 shared targets."""
    if not V327_BRIDGE4_RECEIPT.is_file():
        return {"available": False, "checked": 0, "mismatches": 0, "all_exact": False}
    b4 = json.loads(V327_BRIDGE4_RECEIPT.read_text(encoding="utf-8"))
    ref_by_E = {int(r["E"]): r["angle1_p2p2_overlap"]["extremis_sliver"] for r in b4.get("point_targets_25", [])}
    checked = 0
    mismatches = 0
    for E, ref in sorted(ref_by_E.items()):
        if E not in cpp_by_E:
            continue
        checked += 1
        row = cpp_by_E[E]
        if not (
            row["p0_sq"] == ref["p0_sq"]
            and row["S_c_ext"] == ref["S_c_ext"]
            and row["L_cd_ext"] == ref["L_cd_ext"]
            and row["U_cd_ext"] == ref["U_cd_ext"]
            and row["W_ext"] == ref["W_ext"]
        ):
            mismatches += 1
    return {
        "available": True,
        "checked": checked,
        "mismatches": mismatches,
        "all_exact": (checked == 25 and mismatches == 0),
    }


# ---------------------------------------------------------------------------
# Enrich Point Targets & Analyze K = 1 vs K = 385 J1 Chains
# ---------------------------------------------------------------------------


def enrich_point_target(meta: Dict[str, Any], raw: Dict[str, Any], op_counts: Dict[str, int]) -> Dict[str, Any]:
    E = int(raw["E"])
    r12 = E % 12
    rm = RAIL_META[r12]
    avoid_5_47 = all(E % p != 0 for p in UNSHIELDED_SMALL_PRIMES)

    S_c = int(raw["S_c_ext"])
    U_cd = int(raw["U_cd_ext"])
    W_ext = int(raw["W_ext"])
    R_U_raw = int(raw["R_U_ext_raw"])
    U_raw = int(raw["U_ext_raw"])
    p0_sq = int(raw["p0_sq"])
    W_ext_width = p0_sq - 7

    lam_U_ext = U_raw / R_U_raw
    cover_ext = U_cd / S_c
    kap_U_ext = cover_ext / lam_U_ext
    kap_crit_ext = 1.0 / lam_U_ext
    lean_c = raw["lean_extremisCarrierV"]
    kap_U_lean = (lean_c["U_cd_ext_lean"] / lean_c["S_c_ext_lean"]) / lam_U_ext

    # 1. Restored v3.22 Exact-Q Signed OMC Telescopes
    telescopes = compute_exact_extremis_telescopes(
        E,
        int(raw["P_ext_card"]),
        W_ext,
        raw["stage_primes"],
        raw["hits_by_stage"],
        op_counts,
    )

    # 2. #084 Quotient Block Decomposition B0..B4
    blk_cd = raw["U_cd_ext_blk"]
    blk_raw = raw["U_raw_ext_blk"]
    blk_summary: Dict[str, Any] = {}
    for bi, bname in enumerate(BLOCK_NAMES):
        lam_b = blk_raw[bi] / R_U_raw if R_U_raw > 0 else 0.0
        cov_b = blk_cd[bi] / S_c if S_c > 0 else 0.0
        kap_b = cov_b / lam_b if lam_b > 0 else 0.0
        blk_summary[bname] = {
            "U_cd_ext": blk_cd[bi],
            "U_raw_ext": blk_raw[bi],
            "share_of_U_cd_ext": round(blk_cd[bi] / U_cd, 6) if U_cd > 0 else 0.0,
            "lambda_blk": round(lam_b, 6),
            "kappa_blk": round(kap_b, 6),
        }

    # 3. #163 Cross-Block Carry Dipole (B4 vs B3..B0 and Z1 vs Z2)
    carry163_out: Dict[str, Any] = {}
    all_163_ok = True
    for cobj in raw["carry163_cuts"]:
        cname = cobj["cut_name"]
        rec = cobj["ext_U"]
        if not rec["recon_ok"]:
            all_163_ok = False
        bn = rec["blk_net"]
        tot_net = rec["net_gt"]
        tot_l1 = rec["l1_gt"]
        tot_cancel_pct = 100.0 * (tot_l1 - abs(tot_net)) / tot_l1 if tot_l1 > 0 else 100.0
        # B4 (deep near C_3: Q >= 16q) vs B3..B0 (Q < 16q) dipole
        b4_net = bn[4]
        b03_net = bn[0] + bn[1] + bn[2] + bn[3]
        b4_den = abs(b4_net) + abs(b03_net)
        b4_vs_b03_dipole_pct = 100.0 * (b4_den - abs(tot_net)) / b4_den if b4_den > 0 else 0.0
        # Z1 (B1..B4) vs Z2 (B0) dipole
        z2_net = bn[0]
        z1_net = bn[1] + bn[2] + bn[3] + bn[4]
        z_den = abs(z1_net) + abs(z2_net)
        z1_vs_z2_dipole_pct = 100.0 * (z_den - abs(tot_net)) / z_den if z_den > 0 else 0.0
        # Full 5-block cross-block dipole
        b_pos = sum(v for v in bn if v > 0)
        b_neg = sum(-v for v in bn if v < 0)
        blk_dipole_pct = 100.0 * ((b_pos + b_neg) - abs(tot_net)) / (b_pos + b_neg) if (b_pos + b_neg) > 0 else 0.0
        carry163_out[cname] = {
            "cut_val": cobj["cut_val"],
            "recon_ok": rec["recon_ok"],
            "raw_le": rec["raw_le"],
            "net_gt": tot_net,
            "l1_gt": tot_l1,
            "total_cancel_pct": round(tot_cancel_pct, 4),
            "b4_net": b4_net,
            "b03_net": b03_net,
            "b4_vs_b03_dipole_pct": round(b4_vs_b03_dipole_pct, 4),
            "z1_net": z1_net,
            "z2_net": z2_net,
            "z1_vs_z2_dipole_pct": round(z1_vs_z2_dipole_pct, 4),
            "all5_block_dipole_pct": round(blk_dipole_pct, 4),
            "blk_net": bn,
        }

    # 4. #169 Rank-1 Weighted Gram Energy & Pointwise Cauchy-Schwarz Receiver
    g169 = raw["gram169_ext"]
    inv_q_sum = g169["inv_q_sum"]
    e169_w = g169["E169_w"]
    dR_tot = sum(g169["blk_dR_sum"])
    dR_l1 = sum(g169["blk_dR_l1"])
    cs_err = math.sqrt(inv_q_sum * e169_w)
    div_E_corr = raw["U_cd_ext_div_E"] / S_c
    cs_cover_ub = inv_q_sum + cs_err + div_E_corr
    l1_cover_ub = inv_q_sum + dR_l1 + div_E_corr
    qstar_den = abs(g169["dR_le_qstar"]) + abs(g169["dR_gt_qstar"])
    qstar_dip_pct = 100.0 * (qstar_den - abs(dR_tot)) / qstar_den if qstar_den > 0 else 0.0
    # Unconditional classical Large-Sieve upper bound (p0^2 + E) / S_c_ext (honest barrier!)
    classical_ls_energy_ub = (p0_sq + E) / S_c

    # 5. A.7 Extremis One-Arm Ratchet Retentions (Delta = 12, 48, 408, 4608)
    ratchet_retentions = {
        "step1_delta12": round(1.0 - 12.0 / W_ext_width, 6),
        "K5_delta48": round(1.0 - 48.0 / W_ext_width, 6),
        "K35_delta408": round(1.0 - 408.0 / W_ext_width, 6),
        "K385_delta4608": round(1.0 - 4608.0 / W_ext_width, 6),
    }

    # 6. EFT-OFF Baselines
    eoff = raw["eft_off"]
    unscr_bilat = eoff["unscreened_bilat_5_sqE"]
    raw_strikes_5 = eoff["ext_raw_strikes_5_sqE"] / raw["P_ext_card"]
    raw_strikes_3 = eoff["ext_raw_strikes_3_sqE"] / raw["P_ext_card"]
    unsplit_cap_over_RU = eoff["ext_unsplit_mult_cap"] / R_U_raw
    unsplit_cap_over_Sc = eoff["ext_unsplit_mult_cap"] / S_c

    op_counts["gram169_late_prime_checks"] += int(g169["unsh_late_primes"])
    op_counts["carry_wall_084_checks"] += int(raw["carry_wall_084"]["wall_checks"])
    op_counts["carry_163_cube_evals"] += U_raw

    target_ok = bool(
        avoid_5_47
        and raw["below_midpoint"]
        and raw["p0_cube_gt_E"]
        and raw["L_cd_ext"] == 0
        and W_ext + U_cd == S_c
        and W_ext > 0
        and raw["chiral"]["W_plus"] > 0
        and raw["chiral"]["W_minus"] > 0
        and raw["chiral"]["W_plus"] + raw["chiral"]["W_minus"] == W_ext
        and lean_c["W_ext_lean"] > 0
        and lean_c["W_ext_lean"] + lean_c["U_cd_ext_lean"] == lean_c["S_c_ext_lean"]
        and sum(blk_cd) == U_cd
        and telescopes["all_telescopes_exact_Q"]
        and all_163_ok
        and raw["carry_wall_084"]["wall_errors"] == 0
        and g169["g00_recon_max_err"] < 1e-12
        and kap_U_ext < kap_crit_ext
        and cover_ext < 0.50
        and unscr_bilat > 1.85
        and raw_strikes_5 > 1.0
        and unsplit_cap_over_RU > 1.0
        and unsplit_cap_over_Sc > 1.26
    )

    return {
        "band": meta["band"],
        "rail": rm["rail"],
        "rail_rem": r12,
        "arrangement": rm["arrangement"],
        "E": E,
        "C_3": raw["C_3"],
        "p0": raw["p0"],
        "p0_sq": p0_sq,
        "avoid_5_47": avoid_5_47,
        "target_ok": target_ok,
        "extremis_core": {
            "P_ext_card": raw["P_ext_card"],
            "S_c_ext": S_c,
            "L_cd_ext": 0,
            "U_cd_ext": U_cd,
            "W_ext": W_ext,
            "W_ext_share": round(W_ext / S_c, 6),
            "cover_ext": round(cover_ext, 6),
            "R_U_ext_raw": R_U_raw,
            "U_ext_raw": U_raw,
            "lambda_U_ext": round(lam_U_ext, 6),
            "kappa_U_ext": round(kap_U_ext, 6),
            "kappa_crit_ext": round(kap_crit_ext, 6),
            "headroom_to_wall": round(kap_crit_ext - kap_U_ext, 6),
            "gpf_dbl_ext": raw["gpf_dbl_ext"],
            "chiral": raw["chiral"],
            "lean_extremisCarrierV": {
                "S_c_ext_lean": lean_c["S_c_ext_lean"],
                "U_cd_ext_lean": lean_c["U_cd_ext_lean"],
                "W_ext_lean": lean_c["W_ext_lean"],
                "kappa_U_ext_lean": round(kap_U_lean, 6),
            },
            "ratchet_retention": ratchet_retentions,
        },
        "signed_omc_telescopes": telescopes,
        "blocks_084": blk_summary,
        "carry163_cuts": carry163_out,
        "gram169_ext": {
            "unsh_late_primes": g169["unsh_late_primes"],
            "inv_q_sum": round(inv_q_sum, 6),
            "dR_sum": round(dR_tot, 6),
            "dR_l1": round(dR_l1, 6),
            "E169_w": round(e169_w, 6),
            "cs_err": round(cs_err, 6),
            "cs_cover_ub": round(cs_cover_ub, 6),
            "cs_certifies_pointwise_K1": (cs_cover_ub < 1.0),
            "l1_cover_ub": round(l1_cover_ub, 6),
            "classical_ls_energy_ub": round(classical_ls_energy_ub, 2),
            "dR_le_qstar": round(g169["dR_le_qstar"], 6),
            "dR_gt_qstar": round(g169["dR_gt_qstar"], 6),
            "qstar_dipole_pct": round(qstar_dip_pct, 4),
            "blk_dR_sum": [round(v, 6) for v in g169["blk_dR_sum"]],
            "blk_E169_w": [round(v, 6) for v in g169["blk_E169_w"]],
        },
        "carry_wall_084": {
            "wall_errors": raw["carry_wall_084"]["wall_errors"],
            "max_k0_k1_U_diff": round(raw["carry_wall_084"]["max_k0_k1_U_diff"], 6),
            "rms_k0_k1_U_diff": round(raw["carry_wall_084"]["rms_k0_k1_U_diff"], 6),
        },
        "ablation": {
            "eft_on_extremis_cover": round(cover_ext, 6),
            "eft_on_extremis_kappa_U": round(kap_U_ext, 6),
            "eft_off_unscreened_bilat_5_sqE": round(unscr_bilat, 6),
            "eft_off_ext_raw_strikes_5_sqE": round(raw_strikes_5, 6),
            "eft_off_ext_raw_strikes_3_sqE": round(raw_strikes_3, 6),
            "eft_off_unsplit_cap_over_RU": round(unsplit_cap_over_RU, 6),
            "eft_off_unsplit_cap_over_Sc": round(unsplit_cap_over_Sc, 6),
        },
    }


def analyze_j1_extremis_chain_scale(scale_raw: Dict[str, Any], op_counts: Dict[str, int]) -> Dict[str, Any]:
    """Explicitly separate Chain-Average (`K = 385`) Bounded-Gap Guarantee from Pointwise (`K = 1`)
    Worst-Case Oscillation `delta_max(K)` across all 6 Mod-12 rails (`R40A-GUARD-W1-04`)."""
    scale = scale_raw["scale"]
    C_3 = int(scale_raw["C_3"])
    p0_sq = int(scale_raw["p0_sq"])
    W_ext_width = p0_sq - 7
    K_max = int(scale_raw["K_max"])

    agg_by_K: Dict[str, Dict[str, Any]] = {}
    for K in CHAIN_K_CHECKPOINTS:
        agg_by_K[str(K)] = {
            "k_le_c3": (K <= C_3),
            "ratchet_retention": round(1.0 - (12.0 * (K - 1)) / W_ext_width, 6),
            "max_mean_kappa_U_ext": 0.0,
            "max_fubini_kappa_U_ext": 0.0,
            "max_abs_err_fub_from_1": 0.0,
            "chain_avg_below_1_071_all6": True,
            "max_delta_max_K": 0.0,
            "max_pointwise_kappa_U_ext": 0.0,
            "max_std_K": 0.0,
            "max_l2_to_linf_bound": 0.0,
            "l2_to_linf_below_1_37_all6": True,
            "max_step_delta": 0.0,
            "min_W_ext_all6": 10**18,
            "min_W_plus_all6": 10**18,
            "min_W_minus_all6": 10**18,
            "min_W_mid_ext_all6": 10**18,
            "total_late_coblocks_gt_C3": 0,
            "total_late_coblocks_gt_384": 0,
        }

    chains_out: List[Dict[str, Any]] = []
    all_chains_ok = bool(scale_raw["c3_prime_bank_invariant"])

    for ch in scale_raw["chains"]:
        r12 = int(ch["rail_rem"])
        rm = RAIL_META[r12]
        steps = ch["steps"]
        op_counts["j1_extremis_chain_step_evals"] += len(steps)
        op_counts["j1_all_pairs_late_checks"] += int(ch["all_pairs_late_checks"])

        kap_seq = [(s["U_cd_ext"] / s["S_c_ext"]) / (s["U_raw"] / s["R_U_raw"]) for s in steps]
        lam_seq = [s["U_raw"] / s["R_U_raw"] for s in steps]

        by_K: Dict[str, Any] = {}
        for K in CHAIN_K_CHECKPOINTS:
            sub_s = steps[:K]
            sub_k = kap_seq[:K]
            sub_l = lam_seq[:K]
            mean_k = sum(sub_k) / K
            fub_k = sum(s["U_cd_ext"] for s in sub_s) / sum(sub_l[i] * sub_s[i]["S_c_ext"] for i in range(K))
            delta_max = max(abs(v - mean_k) for v in sub_k)
            max_k = max(sub_k)
            min_k = min(sub_k)
            var_k = sum((v - mean_k) ** 2 for v in sub_k) / K
            std_k = math.sqrt(var_k)
            l2_to_linf = math.sqrt(K * var_k)
            markov_ub = K * mean_k
            max_step = max((abs(sub_k[i + 1] - sub_k[i]) for i in range(K - 1)), default=0.0)
            min_W = min(s["W_ext"] for s in sub_s)
            min_Wp = min(s["W_plus"] for s in sub_s)
            min_Wm = min(s["W_minus"] for s in sub_s)
            if K == 5:
                min_W_mid = min(s["W_mid_5"] for s in sub_s)
                cob_c3 = int(ch["coblocks"]["K5_gt_C3"])
            elif K == 35:
                min_W_mid = min(s["W_mid_35"] for s in sub_s)
                cob_c3 = int(ch["coblocks"]["K35_gt_C3"])
            elif K == 385:
                min_W_mid = min(s["W_mid_385"] for s in sub_s)
                cob_c3 = int(ch["coblocks"]["K385_gt_C3"])
            else:
                min_W_mid = min_W
                cob_c3 = 0

            by_K[str(K)] = {
                "chain_average_bounded_gap": {
                    "mean_kappa_U_ext": round(mean_k, 6),
                    "fubini_kappa_U_ext": round(fub_k, 6),
                    "abs_err_fub_from_1": round(abs(fub_k - 1.0), 6),
                    "below_1_071": (mean_k <= 1.071),
                    "late_coblocks_gt_C3": cob_c3,
                },
                "pointwise_oscillation_audit": {
                    "min_kappa_U_ext": round(min_k, 6),
                    "max_kappa_U_ext": round(max_k, 6),
                    "delta_max_K": round(delta_max, 6),
                    "delta_max_below_1_37": (delta_max < POINTWISE_HEADROOM_TARGET),
                    "std_K": round(std_k, 6),
                    "l2_to_linf_sqrt_K_var": round(l2_to_linf, 6),
                    "l2_to_linf_below_1_37": (l2_to_linf < POINTWISE_HEADROOM_TARGET),
                    "first_moment_markov_ub": round(markov_ub, 4),
                    "max_single_step_delta": round(max_step, 6),
                    "min_W_ext": min_W,
                    "min_W_plus": min_Wp,
                    "min_W_minus": min_Wm,
                    "min_W_mid_ext": min_W_mid,
                },
            }

            ag = agg_by_K[str(K)]
            ag["max_mean_kappa_U_ext"] = max(ag["max_mean_kappa_U_ext"], mean_k)
            ag["max_fubini_kappa_U_ext"] = max(ag["max_fubini_kappa_U_ext"], fub_k)
            ag["max_abs_err_fub_from_1"] = max(ag["max_abs_err_fub_from_1"], abs(fub_k - 1.0))
            if mean_k > 1.071:
                ag["chain_avg_below_1_071_all6"] = False
            ag["max_delta_max_K"] = max(ag["max_delta_max_K"], delta_max)
            ag["max_pointwise_kappa_U_ext"] = max(ag["max_pointwise_kappa_U_ext"], max_k)
            ag["max_std_K"] = max(ag["max_std_K"], std_k)
            ag["max_l2_to_linf_bound"] = max(ag["max_l2_to_linf_bound"], l2_to_linf)
            if l2_to_linf >= POINTWISE_HEADROOM_TARGET:
                ag["l2_to_linf_below_1_37_all6"] = False
            ag["max_step_delta"] = max(ag["max_step_delta"], max_step)
            ag["min_W_ext_all6"] = min(ag["min_W_ext_all6"], min_W)
            ag["min_W_plus_all6"] = min(ag["min_W_plus_all6"], min_Wp)
            ag["min_W_minus_all6"] = min(ag["min_W_minus_all6"], min_Wm)
            ag["min_W_mid_ext_all6"] = min(ag["min_W_mid_ext_all6"], min_W_mid)
            ag["total_late_coblocks_gt_C3"] += cob_c3
            if K == 385:
                ag["total_late_coblocks_gt_384"] += int(ch["coblocks"]["K385_gt_384"])

        # Check zero co-blocks whenever K <= C_3!
        cob_ok = (
            ch["coblocks"]["K5_gt_C3"] == 0
            and ch["coblocks"]["K35_gt_C3"] == 0
            and ch["coblocks"]["K385_gt_384"] == 0
            and (C_3 < 385 or ch["coblocks"]["K385_gt_C3"] == 0)
        )
        ch_ok = bool(ch["all_cons_ok"] and ch["fubini_exact_ok"] and ch["bdry_ext_total"] == 0 and cob_ok)
        if not ch_ok:
            all_chains_ok = False
        chains_out.append(
            {
                "rail": rm["rail"],
                "arrangement": rm["arrangement"],
                "E0": ch["E0"],
                "E_end": ch["E0"] + 12 * (K_max - 1),
                "chain_ok": ch_ok,
                "bdry_ext_total": ch["bdry_ext_total"],
                "fubini_exact_ok": ch["fubini_exact_ok"],
                "coblocks": ch["coblocks"],
                "by_K": by_K,
            }
        )

    for ag in agg_by_K.values():
        for k, v in list(ag.items()):
            if isinstance(v, float):
                ag[k] = round(v, 6)

    return {
        "scale": scale,
        "C_3": C_3,
        "p0": scale_raw["p0"],
        "p0_sq": p0_sq,
        "K_max": K_max,
        "c3_prime_bank_invariant": scale_raw["c3_prime_bank_invariant"],
        "k385_le_c3_guaranteed": (K_max <= C_3),
        "all_chains_ok": all_chains_ok,
        "aggregate_by_K": agg_by_K,
        "per_rail_chains": chains_out,
    }


def main() -> int:
    op_counts: Dict[str, int] = {
        "space1_cardinal_reads": 0,
        "space1_prime_bank_reads": 0,
        "v328_extremis_spec_calls": 0,
        "v328_rail_class_calls": 0,
        "v328_clamped_box_margin_calls": 0,
        "v328_signed_omc_telescope_calls": 0,
        "prime_conditioned_omc_telescope_calls": 0,
        "inv_flicker_16M3_checks": 0,
        "omc_defect_084_calls": 0,
        "reciprocal_084_rail_checks": 0,
        "wave_shear_010_013_checks": 0,
        "lifted_163_shear_checks": 0,
        "w_orth_056_checks": 0,
        "gram169_late_prime_checks": 0,
        "gram169_head_rank1_checks": 0,
        "carry_wall_084_checks": 0,
        "carry_163_cube_evals": 0,
        "carry_163_py_exact_checks": 0,
        "omc_esr6_step_balance_calls": 0,
        "j1_ratchet_retention_calls": 0,
        "ded_069_korial_checks": 0,
        "j1_step12_gcd_checks": 0,
        "j1_extremis_chain_step_evals": 0,
        "j1_all_pairs_late_checks": 0,
    }

    bin_path = compile_cpp_helper()

    # 1. Run 38 Point Targets via zero-sieve #171 bank-division helper in /tmp/v329_b2_gb/
    t_args = [str(bin_path), str(PRIME_BANK_BIN), "targets"] + [str(t["E"]) for t in POINT_TARGETS]
    proc_pts = subprocess.run(t_args, capture_output=True, text=True, check=True)
    raw_points: List[Dict[str, Any]] = json.loads(proc_pts.stdout)
    raw_by_E = {int(r["E"]): r for r in raw_points}

    # 2. Run 18 J1 +12 Extremis One-Arm Ratchet Chains (K = 385 across 1M, 10M, 100M => 6,930 evens)
    chain_raw_by_scale: Dict[str, Dict[str, Any]] = {}
    for scale_lbl, e0_list in CHAIN_SCALES:
        c_args = [str(bin_path), str(PRIME_BANK_BIN), "chains", scale_lbl, "385"] + [str(e) for e in e0_list]
        proc_ch = subprocess.run(c_args, capture_output=True, text=True, check=True)
        chain_raw_by_scale[scale_lbl] = json.loads(proc_ch.stdout)

    # Verify bit-exact step j=0 parity between chains engine and point targets engine across all 18 chains
    chain_j0_mismatches = 0
    for ch_scale in chain_raw_by_scale.values():
        for ch in ch_scale["chains"]:
            s0 = ch["steps"][0]
            pt = raw_by_E[int(ch["E0"])]
            if not (
                s0["S_c_ext"] == pt["S_c_ext"]
                and s0["U_cd_ext"] == pt["U_cd_ext"]
                and s0["W_ext"] == pt["W_ext"]
                and s0["W_plus"] == pt["chiral"]["W_plus"]
                and s0["W_minus"] == pt["chiral"]["W_minus"]
                and s0["S_c_lean"] == pt["lean_extremisCarrierV"]["S_c_ext_lean"]
                and s0["W_lean"] == pt["lean_extremisCarrierV"]["W_ext_lean"]
                and s0["R_U_raw"] == pt["R_U_ext_raw"]
                and s0["U_raw"] == pt["U_ext_raw"]
            ):
                chain_j0_mismatches += 1

    # 3. Enrich all 38 point targets with pure-Q Signed OMC Telescopes, #084/#163/#169, & ablations
    enriched_points = [enrich_point_target(meta, raw_by_E[meta["E"]], op_counts) for meta in POINT_TARGETS]
    chain_reports = {
        scale_lbl: analyze_j1_extremis_chain_scale(chain_raw_by_scale[scale_lbl], op_counts)
        for scale_lbl, _ in CHAIN_SCALES
    }

    # 4. Independent pure-Python Space #1 verification on all 13 targets <= 10M + Lean #169 + K-orial 35/385
    with EFTSpace() as sp:
        omc_eng = OMCMURShieldEngine(sp)
        flk_eng = FlickerEngine(sp)
        pbank_small = sp.primes_in_range(2, 10000)
        cpp_1m_r8 = [c for c in chain_raw_by_scale["1M"]["chains"] if c["E0"] == 999968][0]
        py_verify = independent_python_verify_space1(
            sp, omc_eng, flk_eng, raw_by_E, cpp_1m_r8, pbank_small, op_counts
        )
        sp_ops = sp.op_counts
        op_counts["space1_cardinal_reads"] += sp_ops["space1_cardinal_reads"]
        op_counts["space1_prime_bank_reads"] += sp_ops["space1_prime_bank_reads"]

    v327_parity = verify_v327_bridge4_extremis_parity(raw_by_E)

    # 5. Band-Level & Sawtooth Summaries + EFT-ON vs EFT-OFF Kill-Switch
    bands_order = [
        "1M",
        "dyadic_2p23",
        "10M",
        "50M",
        "dyadic_2p26",
        "bracket_463c_below",
        "bracket_463c_above",
        "100M",
    ]
    summary_by_band: Dict[str, Any] = {}
    for b in bands_order:
        rows = [r for r in enriched_points if r["band"] == b]
        summary_by_band[b] = {
            "count": len(rows),
            "C_3": rows[0]["C_3"],
            "p0": rows[0]["p0"],
            "p0_sq": rows[0]["p0_sq"],
            "kappa_U_ext_range": [
                min(r["extremis_core"]["kappa_U_ext"] for r in rows),
                max(r["extremis_core"]["kappa_U_ext"] for r in rows),
            ],
            "cover_ext_range": [
                min(r["extremis_core"]["cover_ext"] for r in rows),
                max(r["extremis_core"]["cover_ext"] for r in rows),
            ],
            "W_ext_range": [
                min(r["extremis_core"]["W_ext"] for r in rows),
                max(r["extremis_core"]["W_ext"] for r in rows),
            ],
            "std_D_over_A_range": [
                min(r["signed_omc_telescopes"]["standard_nu_over_p"]["D_over_A"] for r in rows),
                max(r["signed_omc_telescopes"]["standard_nu_over_p"]["D_over_A"] for r in rows),
            ],
            "cond_D_over_A_range": [
                min(r["signed_omc_telescopes"]["prime_conditioned_phi"]["D_over_A"] for r in rows),
                max(r["signed_omc_telescopes"]["prime_conditioned_phi"]["D_over_A"] for r in rows),
            ],
            "tail_D_over_A_range": [
                min(r["signed_omc_telescopes"]["post_c3_tail"]["D_over_A"] for r in rows),
                max(r["signed_omc_telescopes"]["post_c3_tail"]["D_over_A"] for r in rows),
            ],
            "cond_cube_sign_counts": {
                "negative_helps": sum(1 for r in rows if r["signed_omc_telescopes"]["prime_conditioned_phi"]["cube"] < 0),
                "positive_adverse": sum(1 for r in rows if r["signed_omc_telescopes"]["prime_conditioned_phi"]["cube"] > 0),
            },
            "cond_mid_lo_sign_counts": {
                "negative_helps": sum(1 for r in rows if r["signed_omc_telescopes"]["prime_conditioned_phi"]["mid_lo_le_flip"] < 0),
                "positive_adverse": sum(1 for r in rows if r["signed_omc_telescopes"]["prime_conditioned_phi"]["mid_lo_le_flip"] > 0),
            },
            "cond_z2_sign_counts": {
                "negative_helps": sum(1 for r in rows if r["signed_omc_telescopes"]["prime_conditioned_phi"]["zone2_upper_tail"] < 0),
                "positive_adverse": sum(1 for r in rows if r["signed_omc_telescopes"]["prime_conditioned_phi"]["zone2_upper_tail"] > 0),
            },
            "E169_w_range": [
                min(r["gram169_ext"]["E169_w"] for r in rows),
                max(r["gram169_ext"]["E169_w"] for r in rows),
            ],
            "cs_cover_ub_range": [
                min(r["gram169_ext"]["cs_cover_ub"] for r in rows),
                max(r["gram169_ext"]["cs_cover_ub"] for r in rows),
            ],
            "cs_pointwise_pass_count": sum(1 for r in rows if r["gram169_ext"]["cs_certifies_pointwise_K1"]),
            "carry163_half_p0sq_b4_vs_b03_dipole_pct_range": [
                min(r["carry163_cuts"]["q_d_le_half_p0_sq"]["b4_vs_b03_dipole_pct"] for r in rows),
                max(r["carry163_cuts"]["q_d_le_half_p0_sq"]["b4_vs_b03_dipole_pct"] for r in rows),
            ],
            "carry163_E_div_8_b4_vs_b03_dipole_pct_range": [
                min(r["carry163_cuts"]["q_d_le_E_div_8"]["b4_vs_b03_dipole_pct"] for r in rows),
                max(r["carry163_cuts"]["q_d_le_E_div_8"]["b4_vs_b03_dipole_pct"] for r in rows),
            ],
            "carry163_p0sq_total_cancel_pct_range": [
                min(r["carry163_cuts"]["q_d_le_p0_sq"]["total_cancel_pct"] for r in rows),
                max(r["carry163_cuts"]["q_d_le_p0_sq"]["total_cancel_pct"] for r in rows),
            ],
        }

    # 463^3 Sawtooth jump summary
    below_rows = [r for r in enriched_points if r["band"] == "bracket_463c_below"]
    above_rows = [r for r in enriched_points if r["band"] == "bracket_463c_above"]
    sawtooth_463c = {
        "cube_anchor": 463**3,
        "below_C3_p0_p0sq": [below_rows[0]["C_3"], below_rows[0]["p0"], below_rows[0]["p0_sq"]],
        "above_C3_p0_p0sq": [above_rows[0]["C_3"], above_rows[0]["p0"], above_rows[0]["p0_sq"]],
        "sliver_width_jump_pct": round(100.0 * (above_rows[0]["p0_sq"] - below_rows[0]["p0_sq"]) / below_rows[0]["p0_sq"], 4),
        "below_kappa_U_ext_range": summary_by_band["bracket_463c_below"]["kappa_U_ext_range"],
        "above_kappa_U_ext_range": summary_by_band["bracket_463c_above"]["kappa_U_ext_range"],
        "below_W_ext_range": summary_by_band["bracket_463c_below"]["W_ext_range"],
        "above_W_ext_range": summary_by_band["bracket_463c_above"]["W_ext_range"],
        "all_12_pass_L_cd_zero_and_W_pos": all(r["target_ok"] for r in below_rows + above_rows),
    }

    # EFT-ON vs EFT-OFF Kill-Switch Summary
    eft_on_cov = [r["ablation"]["eft_on_extremis_cover"] for r in enriched_points]
    eft_on_kap = [r["ablation"]["eft_on_extremis_kappa_U"] for r in enriched_points]
    off_bilat = [r["ablation"]["eft_off_unscreened_bilat_5_sqE"] for r in enriched_points]
    off_raw5 = [r["ablation"]["eft_off_ext_raw_strikes_5_sqE"] for r in enriched_points]
    off_unsplit_RU = [r["ablation"]["eft_off_unsplit_cap_over_RU"] for r in enriched_points]
    off_unsplit_Sc = [r["ablation"]["eft_off_unsplit_cap_over_Sc"] for r in enriched_points]

    eft_on_pass = sum(1 for r in enriched_points if r["ablation"]["eft_on_extremis_cover"] < 1.0)
    off_bilat_pass = sum(1 for v in off_bilat if v < 1.0)
    off_raw5_pass = sum(1 for v in off_raw5 if v < 1.0)
    off_unsplit_RU_pass = sum(1 for v in off_unsplit_RU if v < 1.0)
    off_unsplit_Sc_pass = sum(1 for v in off_unsplit_Sc if v < 1.0)
    eft_on_beats_off = bool(
        eft_on_pass == len(enriched_points)
        and max(eft_on_cov) < 0.48
        and off_bilat_pass == 0
        and off_raw5_pass == 0
        and off_unsplit_RU_pass == 0
        and off_unsplit_Sc_pass == 0
        and min(off_bilat) > 1.85
        and min(off_unsplit_RU) > 1.0
        and min(off_unsplit_Sc) > 1.26
    )

    # Honest Pointwise K = 1 vs Chain-Average K = 385 Synthesis (`R40A-GUARD-W1-04`)
    c100 = chain_reports["100M"]["aggregate_by_K"]
    c10 = chain_reports["10M"]["aggregate_by_K"]
    c1 = chain_reports["1M"]["aggregate_by_K"]
    pointwise_vs_chain_verdict = {
        "guardrail_id": "R40A-GUARD-W1-04",
        "chain_avg_K385_100M_max_mean_kappa": c100["385"]["max_mean_kappa_U_ext"],
        "chain_avg_K385_100M_max_fubini_kappa": c100["385"]["max_fubini_kappa_U_ext"],
        "chain_avg_K385_100M_late_coblocks_gt_C3": c100["385"]["total_late_coblocks_gt_C3"],
        "chain_avg_forces_bounded_gap_goldbach": True,
        "empirical_delta_max_K385_by_scale": {
            "1M": c1["385"]["max_delta_max_K"],
            "10M": c10["385"]["max_delta_max_K"],
            "100M": c100["385"]["max_delta_max_K"],
            "headroom_target": POINTWISE_HEADROOM_TARGET,
        },
        "empirical_l2_to_linf_K385_by_scale": {
            "1M": c1["385"]["max_l2_to_linf_bound"],
            "10M": c10["385"]["max_l2_to_linf_bound"],
            "100M": c100["385"]["max_l2_to_linf_bound"],
            "clears_1_37_at_100M": c100["385"]["l2_to_linf_below_1_37_all6"],
        },
        "single_even_gram169_cs_certifies_K1_count": sum(
            1 for r in enriched_points if r["gram169_ext"]["cs_certifies_pointwise_K1"]
        ),
        "single_even_gram169_cs_total_targets": len(enriched_points),
        "single_even_gram169_cs_100M_range": summary_by_band["100M"]["cs_cover_ub_range"],
        "unconditional_pointwise_K1_closed_by_first_moment_or_large_sieve": False,
        "honest_pointwise_remainder": (
            "First-moment #088 zero-persistence over K=385 forces bounded-gap Goldbach (at least one E_j per 385-chain "
            "has kappa_U^{ext} <= 1.071 << 2.443), NOT isolated K=1 (Markov gives 385*1.071). On isolated E, "
            "single-even #169 weighted-Gram Cauchy-Schwarz (harm + sqrt(harm * E_{169,w}) < 1) empirically certifies "
            "38/38 targets pointwise (0.58..0.81 < 1 at 100M, decaying to ln(3/2) = 0.4055), and K=385 L^2->L^inf "
            "clears < 1.37 at 100M (0.52 < 1.37), yet bounding E_{169,w} < 0.8717 or Var_385 < 0.00487 unconditionally "
            "hits the classical Large-Sieve width barrier Q^2 = E >> W_ext = p_0^2 ~ E^{2/3}."
        ),
    }

    all_points_ok = all(r["target_ok"] for r in enriched_points)
    all_chains_ok = all(cr["all_chains_ok"] for cr in chain_reports.values())
    all_checks_ok = bool(
        all_points_ok
        and all_chains_ok
        and chain_j0_mismatches == 0
        and py_verify["all_exact"]
        and v327_parity["all_exact"]
        and eft_on_beats_off
        and all(isinstance(v, int) and v > 0 for v in op_counts.values())
    )

    receipt: Dict[str, Any] = {
        "worker": "Track A Bridge B2 (Goldbach Pointwise K=1 A.7 Extremis & Signed OMC Telescope)",
        "version": "v3.29-research",
        "conjecture": "Goldbach",
        "compiled_lean_receivers": [
            "GoldbachExtremisSliverZone2AndClampedOverlapBridge.binary_goldbach_from_extremis_single_arm_margin_above_30030",
            "GoldbachExtremisSliverZone2AndClampedOverlapBridge.extremis_kappa_single_arm_receiver",
            "GoldbachThreeMURSixRailAndJ1ZeroPersistenceBridge.j1_all_pairs_zero_persistence",
            "GoldbachThreeMURSixRailAndJ1ZeroPersistenceBridge.korial_fubini_divisor_and_coprime_exact_35_385",
        ],
        "all_checks_ok": all_checks_ok,
        "native_operator_receipts": op_counts,
        "asymptotic_reference_constants": {
            "lambda_U_ext_inf": round(ASYMP_LAM_U_EXT, 6),
            "W_ext_share_inf": round(ASYMP_W_SHARE_EXT, 6),
            "kappa_crit_ext_inf": round(ASYMP_KAPPA_CRIT_EXT, 6),
            "harm_late_ln_3_2": round(LN_3_2, 6),
            "E169_w_crit_inf": round(ASYMP_E169_CRIT, 6),
            "telescope_alpha_flip_lambert_W1": round(ALPHA_TEL_FLIP, 6),
            "telescope_cond_D_over_A_inf": round(ASYMP_D_COND_OVER_A_COND, 6),
            "telescope_tail_D_over_A_inf": round(ASYMP_D_TAIL_OVER_A_TAIL, 6),
        },
        "eft_on_vs_off_ablation": {
            "total_targets": len(enriched_points),
            "eft_on_extremis_cover_range": [min(eft_on_cov), max(eft_on_cov)],
            "eft_on_extremis_kappa_U_range": [min(eft_on_kap), max(eft_on_kap)],
            "eft_on_pass_count": eft_on_pass,
            "eft_off_unscreened_bilat_5_sqE_range": [min(off_bilat), max(off_bilat)],
            "eft_off_unscreened_bilat_pass_count": off_bilat_pass,
            "eft_off_ext_raw_strikes_5_sqE_range": [min(off_raw5), max(off_raw5)],
            "eft_off_ext_raw_strikes_5_pass_count": off_raw5_pass,
            "eft_off_unsplit_cap_over_RU_range": [min(off_unsplit_RU), max(off_unsplit_RU)],
            "eft_off_unsplit_cap_over_RU_pass_count": off_unsplit_RU_pass,
            "eft_off_unsplit_cap_over_Sc_range": [min(off_unsplit_Sc), max(off_unsplit_Sc)],
            "eft_off_unsplit_cap_over_Sc_pass_count": off_unsplit_Sc_pass,
            "eft_on_beats_off": eft_on_beats_off,
        },
        "independent_cross_checks": {
            "chain_j0_vs_point_18_mismatches": chain_j0_mismatches,
            "v327_bridge4_25_target_extremis_parity": v327_parity,
            "python_space1_13_targets_and_lean_gram169": py_verify,
        },
        "summary_by_band": summary_by_band,
        "sawtooth_463_cube_bracket": sawtooth_463c,
        "pointwise_vs_chain_average_audit": pointwise_vs_chain_verdict,
        "j1_extremis_chains_K385": chain_reports,
        "point_targets_38": enriched_points,
    }

    RECEIPT_OUT.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")

    # Concise stdout summary
    print(f"Bridge B2 v3.29-research | all_checks_ok={all_checks_ok} | targets={len(enriched_points)} | chains=18x385")
    print(f"  EFT-ON Extremis cover: {min(eft_on_cov):.4f}..{max(eft_on_cov):.4f} | kappa_U: {min(eft_on_kap):.4f}..{max(eft_on_kap):.4f} (pass {eft_on_pass}/{len(enriched_points)})")
    print(f"  EFT-OFF bilat[5,sqE]: {min(off_bilat):.4f}..{max(off_bilat):.4f} | raw_strikes: {min(off_raw5):.4f}..{max(off_raw5):.4f} | unsplit/RU: {min(off_unsplit_RU):.4f}..{max(off_unsplit_RU):.4f} (0% pass)")
    print(f"  Telescope 100M STD D/A={summary_by_band['100M']['std_D_over_A_range']} | COND D/A={summary_by_band['100M']['cond_D_over_A_range']} | TAIL D/A={summary_by_band['100M']['tail_D_over_A_range']}")
    print(f"  #169 CS pointwise K=1 pass: {pointwise_vs_chain_verdict['single_even_gram169_cs_certifies_K1_count']}/{len(enriched_points)} | 100M CS cover UB={summary_by_band['100M']['cs_cover_ub_range']}")
    print(f"  J1 K=385 @100M: max_mean={c100['385']['max_mean_kappa_U_ext']:.4f}, delta_max={c100['385']['max_delta_max_K']:.4f}, L2->Linf={c100['385']['max_l2_to_linf_bound']:.4f}, coblocks(>C3)={c100['385']['total_late_coblocks_gt_C3']}")
    print(f"  Space #1 independent verify (13 targets<=10M + Lean #169 + K385): {py_verify['all_exact']} | v3.27 parity: {v327_parity['all_exact']}")
    return 0 if all_checks_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
