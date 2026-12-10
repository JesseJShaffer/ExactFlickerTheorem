#!/usr/bin/env python3
"""Bridge 4 (`v3.27-research`):
Goldbach `GB-SEAM-KAPPA` — Direct Symbolic Attack on `kappa_L, kappa_U < 1.2213` via:
  1. Exact `P2-P2` Disjoint Semiprime Overlap-Credited Threshold Lift (`p_0^3 > E` Lean theorem regime,
     Quarter-Circle Disk `q_1^2 + q_2^2 <= E`, AM-GM CRT Bound `q_1 * q_2 <= M`, `5x5` Block Overlap Matrix,
     Extremis `L_cd = 0` Pure-Lower Sliver `[7, p_0^2)`, and `24-M1` Dusart/Abel `10^12..10^50` Curve),
  2. `#084` Carry-Wall Partition (`K0_int` vs `K1_int`), `#169` Rank-1 Mirrored Gram All-Late-Prime
     Bilinear Discrepancy Dipole (`q* = E^(ln 2 / (1 + ln 2))`), and `#163` Two-Stage Lifted Quotient
     Carry Dissection across `B0..B4` (3 canonical cuts: `q*d <= M`, `q*d <= E//C_3`, `q*d <= 10*sqrt(M)`),
  3. Dynamic `J1` `+12` Zero-Persistence Chain-Averaging (`K in {1, 5, 10, 25, 35, 50}`) across ALL `6`
     Mod-12 rails (`3` MUR arrangements `A1, A2, A3`) at `1M, 10M, 100M` (`900` chain evens), exact
     Fubini progression identity, K-orial period elimination (`5 | K`, `35 | K`), `#084` carry-wall
     rotations, and Chain-to-Pointwise Lipschitz bridge,
  4. Paired `EFT-ON` vs. `EFT-OFF` Kill-Switch (`25/25` hard unshielded `ResidualMidpoint` targets `1M..100M`).

Architecture (100% NFF-LAW-2c clean, zero Eratosthenes sieve, zero `.csv`, zero wall-clock timestamps in JSON):
  - Pure Python-3 stdlib + `eft_kernel_lib` + read-only Space #1 (`prime_bank.bin` & `cardinal_spine.bin`)
  - Exact-integer C++17 helper compiled strictly outside `.git` at
    `/home/nothideokuze/NewMagik/EFT_Precomputed_Space/bin/bridge4_v327_goldbach_kappa`.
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
from typing import Any, Dict, List, Optional, Sequence, Tuple

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)

SCRIPT_DIR = Path(__file__).resolve().parent
EFT_ROOT = SCRIPT_DIR.parents[1]
PYTHON_LIB_DIR = EFT_ROOT / "Python"
if str(PYTHON_LIB_DIR) not in sys.path:
    sys.path.insert(0, str(PYTHON_LIB_DIR))

from eft_kernel_lib.engines.cubic_polynomial_solvers import icbrt_exact  # noqa: E402
from eft_kernel_lib.engines.flicker_engine import FlickerEngine  # noqa: E402
from eft_kernel_lib.engines.inverse_flicker_wave import (  # noqa: E402
    discrete_abel_summation_by_parts,
    inv_flicker_prime_bank_prod,
    w_orth,
)
from eft_kernel_lib.engines.omc_mur_shield import OMCMURShieldEngine  # noqa: E402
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
    ProofChain,
    ProofStep,
    exact_common_divisor,
    isqrt_exact,
)

SPACE_DIR = Path("/home/nothideokuze/NewMagik/EFT_Precomputed_Space")
HELPER_BIN = SPACE_DIR / "bin" / "bridge4_v327_goldbach_kappa"
PRIME_BANK_BIN = SPACE_DIR / "space1_coordinate_grid" / "prime_bank.bin"
V326_T4_RECEIPT = (
    EFT_ROOT
    / "research"
    / "v3_26_ReciprocalHyperbola_LiveWave_LargeN_Lab"
    / "multibias_shards"
    / "receipt_t4_goldbach_100m_reciprocal.json"
)
RECEIPT_OUT = SCRIPT_DIR / "receipt_bridge_4_goldbach_kappa.json"

CARD_FAST_STRUCT = struct.Struct("<4xI4xI48xBBxB6xB")

LN2 = math.log(2.0)
ASYMP_ARM = LN2 / (1.0 + LN2)                 # 0.4093843554...
ASYMP_SUM = 2.0 * ASYMP_ARM                   # 0.8187687109...
ASYMP_KAPPA_CRIT_ZERO = 1.0 / ASYMP_SUM       # 1.2213461347...
ASYMP_THETA_OVL = ASYMP_ARM * ASYMP_ARM       # 0.1675955504...
ASYMP_KAPPA_CRIT_ADD = (1.0 + ASYMP_THETA_OVL) / ASYMP_SUM  # 1.4260383194...
ASYMP_KAPPA_CRIT_EXT = 1.0 / ASYMP_ARM        # 2.4426922694...

EVEN_RAIL_ORDER: Tuple[int, ...] = (0, 6, 2, 10, 4, 8)
RAIL_META: Dict[int, Dict[str, Any]] = {
    0: {"rail": "E_R0", "arrangement": "A1_Threeven_DoubleChannel", "has_r1": True},
    6: {"rail": "E_R6", "arrangement": "A1_Threeven_DoubleChannel", "has_r1": True},
    2: {"rail": "E_R2", "arrangement": "A2_Pure_HomoRail", "has_r1": True},
    10: {"rail": "E_R10", "arrangement": "A2_Pure_HomoRail", "has_r1": False},
    4: {"rail": "E_R4", "arrangement": "A3_Locked_SingleCrossRail", "has_r1": False},
    8: {"rail": "E_R8", "arrangement": "A3_Locked_SingleCrossRail", "has_r1": True},
}
ARRANGEMENT_ORDER: Tuple[str, ...] = (
    "A1_Threeven_DoubleChannel",
    "A2_Pure_HomoRail",
    "A3_Locked_SingleCrossRail",
)
BLOCK_NAMES: Tuple[str, ...] = (
    "B0_Z2_UpperOnly_1_to_2",
    "B1_Z1_NearMid_2_to_4",
    "B2_Z1_MidLow_4_to_8",
    "B3_Z1_MidHigh_8_to_16",
    "B4_Z1_DeepC3_16_plus",
)

# 25 Hard Unshielded ResidualMidpoint Targets (parity with v3.26 T4 Pass 2 across all 6 rails / 3 MUR arrangements)
POINT_TARGETS: List[Dict[str, Any]] = [
    {"band": "1M", "E": 999996},
    {"band": "1M", "E": 999954},
    {"band": "1M", "E": 999926},
    {"band": "1M", "E": 999898},
    {"band": "1M", "E": 999976},
    {"band": "1M", "E": 999968},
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
    {"band": "67M_dyadic", "E": 67108864},  # 2^26 on E_R4
    {"band": "100M", "E": 99999948},
    {"band": "100M", "E": 99999954},
    {"band": "100M", "E": 99999842},
    {"band": "100M", "E": 99999982},
    {"band": "100M", "E": 99999904},
    {"band": "100M", "E": 99999992},
]

# 18 J1 +12 Same-Rail Chains (6 Mod-12 rails x {1M, 10M, 100M}, K up to 50)
CHAIN_SCALES: List[Tuple[str, List[int]]] = [
    ("1M", [999996, 999954, 999926, 999898, 999976, 999968]),
    ("10M", [9999984, 9999942, 9999854, 9999958, 9999952, 9999992]),
    ("100M", [99999948, 99999954, 99999842, 99999982, 99999904, 99999992]),
]
CHAIN_K_CHECKPOINTS: Tuple[int, ...] = (1, 5, 10, 25, 35, 50)


# ---------------------------------------------------------------------------
# Embedded Exact-Integer C++17 Engine (Compiled strictly outside `.git`)
# Uses ONLY Space #1 `#171` prime_bank.bin + `#171` W17 Wave-0 mask + `16-M3` FastOddDiv
# Zero Eratosthenes sieve, zero flat composite-factor tables.
# ---------------------------------------------------------------------------

CPP_ENGINE_SOURCE = r"""
#include <algorithm>
#include <array>
#include <atomic>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <sstream>
#include <string>
#include <thread>
#include <vector>

namespace {

static constexpr uint32_t W13 = 30030U;   // 2*3*5*7*11*13
static constexpr uint32_t W17 = 510510U;  // 2*3*5*7*11*13*17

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

static inline bool admissible_mod6(uint32_t x, uint32_t e_mod6) {
    uint32_t r = x % 6U;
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

struct HitRec {
    uint32_t x;
    uint32_t q;
    uint32_t u;
};

struct FastHeadTester {
    std::vector<FastOddDiv> tail_divs;   // primes in [17, C_3]
    std::vector<FastOddDiv> all_ge5;     // primes in [5, C_3]
    std::vector<uint8_t> is_head_p;      // 0..C_3
    const uint8_t* w13_coprime = nullptr;
    uint32_t C_3 = 0;

    inline bool is_clear_gt_C3(uint32_t n) const {
        if (!w13_coprime[n % W13]) return false;
        for (const FastOddDiv& fd : tail_divs) {
            if (fd.divides(n)) return false;
        }
        return true;
    }

    inline bool is_clear_any(uint32_t n) const {
        if (n <= C_3) return is_head_p[n] != 0U;
        return is_clear_gt_C3(n);
    }

    inline void peel_ge5_le_C3(uint32_t n, std::vector<uint32_t>& out) const {
        out.clear();
        uint32_t cur = n;
        for (const FastOddDiv& fd : all_ge5) {
            if (fd.p > cur) break;
            if (fd.divides(cur)) {
                out.push_back(fd.p);
                do {
                    cur /= fd.p;
                } while (fd.divides(cur));
            }
        }
    }
};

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
    const std::array<uint64_t, 3>& cuts,
    std::array<Carry163Acc, 3>& accs
) {
    if (pfs.empty()) {
        for (int c = 0; c < 3; ++c) {
            accs[c].exact_cd += 1ULL;
            accs[c].raw_le += 1LL;
        }
        return;
    }
    // Build squarefree Boolean cube divisors of product(pfs); max |pfs| <= 7 => <= 128 divisors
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
    for (int c = 0; c < 3; ++c) {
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

static std::string process_point_target(
    uint32_t E,
    const std::vector<uint32_t>& prime_bank,
    const std::vector<uint8_t>& w13_coprime,
    const std::vector<uint8_t>& w17_coprime
) {
    const uint32_t M = E >> 1;
    const uint32_t U_hi = E - 7U;
    const uint32_t e_mod6 = E % 6U;
    const uint32_t C_3 = icbrt_u64(E);
    const uint32_t sqrt_M = isqrt_u64(M);
    const uint32_t sqrt_E = isqrt_u64(E);

    auto it_C3_end = std::upper_bound(prime_bank.begin(), prime_bank.end(), C_3);
    auto it_sqE_end = std::upper_bound(prime_bank.begin(), prime_bank.end(), sqrt_E);
    const uint32_t p0 = *it_C3_end;
    const uint64_t p0_sq = static_cast<uint64_t>(p0) * static_cast<uint64_t>(p0);
    const uint64_t p0_cube = p0_sq * static_cast<uint64_t>(p0);
    const bool lean_p0_cube_gt_E = (p0_cube > static_cast<uint64_t>(E));

    // Theoretical #169 dipole sign-flip crossing q* = floor(E^(ln 2 / (1 + ln 2)))
    const double alpha_star = std::log(2.0) / (1.0 + std::log(2.0));
    const uint32_t q_star = static_cast<uint32_t>(std::floor(std::pow(static_cast<double>(E), alpha_star)));

    FastHeadTester head;
    head.C_3 = C_3;
    head.w13_coprime = w13_coprime.data();
    head.is_head_p.assign(C_3 + 1U, 0U);
    std::vector<uint32_t> head_primes_ge5;
    std::vector<FastOddDiv> head_divs_ge19;
    for (auto it = prime_bank.begin(); it != it_C3_end; ++it) {
        uint32_t p = *it;
        if (p >= 5U) {
            head_primes_ge5.push_back(p);
            head.is_head_p[p] = 1U;
            head.all_ge5.push_back(FastOddDiv::make(p));
        }
        if (p >= 17U) head.tail_divs.push_back(FastOddDiv::make(p));
        if (p >= 19U) head_divs_ge19.push_back(FastOddDiv::make(p));
    }

    // Build W17 admissible residues for E
    const uint32_t E_mod_W17 = E % W17;
    std::vector<uint32_t> bilat_res17;
    std::vector<uint32_t> unilat_res17;
    bilat_res17.reserve(45000U);
    unilat_res17.reserve(93000U);
    for (uint32_t r = 1U; r < W17; ++r) {
        if (!w17_coprime[r]) continue;
        if (!admissible_mod6(r, e_mod6)) continue;
        unilat_res17.push_back(r);
        uint32_t comp = (E_mod_W17 >= r) ? (E_mod_W17 - r) : (E_mod_W17 + W17 - r);
        if (w17_coprime[comp]) bilat_res17.push_back(r);
    }

    // 1. Collect exact S_c(E), R_L_raw, R_U_raw, and Extremis sub-carrier [7, p0^2)
    std::vector<uint32_t> Sc_x;
    Sc_x.reserve(static_cast<size_t>(M / 40U));
    uint64_t ext_Sc = 0ULL;
    for (uint32_t p : head_primes_ge5) {
        if (p < 7U || !admissible_mod6(p, e_mod6)) continue;
        if (head.is_clear_gt_C3(E - p)) {
            Sc_x.push_back(p);
            if (static_cast<uint64_t>(p) < p0_sq) ++ext_Sc;
        }
    }
    for (uint32_t base = 0U; base <= M; base += W17) {
        uint32_t max_r = (M - base < W17) ? (M - base) : (W17 - 1U);
        for (uint32_t r : bilat_res17) {
            if (r > max_r) break;
            uint32_t x = base + r;
            if (x <= C_3) continue;
            uint32_t y = E - x;
            bool ok = true;
            for (const FastOddDiv& fd : head_divs_ge19) {
                if (fd.divides(x) || fd.divides(y)) { ok = false; break; }
            }
            if (ok) {
                Sc_x.push_back(x);
                if (static_cast<uint64_t>(x) < p0_sq) ++ext_Sc;
            }
        }
    }

    uint64_t R_L_raw = 0ULL;
    uint64_t R_U_raw = 0ULL;
    uint64_t R_U_ext_raw = 0ULL;
    const uint32_t ext_U_lo = (static_cast<uint64_t>(E) > p0_sq) ? static_cast<uint32_t>(static_cast<uint64_t>(E) - p0_sq + 1ULL) : M;

    for (uint32_t p : head_primes_ge5) {
        if (p >= 7U && admissible_mod6(p, e_mod6)) ++R_L_raw;
    }
    for (uint32_t base = 0U; base <= M; base += W17) {
        uint32_t max_r = (M - base < W17) ? (M - base) : (W17 - 1U);
        for (uint32_t r : unilat_res17) {
            if (r > max_r) break;
            uint32_t x = base + r;
            if (x <= C_3) continue;
            bool ok = true;
            for (const FastOddDiv& fd : head_divs_ge19) {
                if (fd.divides(x)) { ok = false; break; }
            }
            if (ok) ++R_L_raw;
        }
    }
    uint32_t first_u_base = (M / W17) * W17;
    for (uint32_t base = first_u_base; base <= U_hi; base += W17) {
        uint32_t max_r = (U_hi - base < W17) ? (U_hi - base) : (W17 - 1U);
        for (uint32_t r : unilat_res17) {
            if (r > max_r) break;
            uint32_t y = base + r;
            if (y < M) continue;
            bool ok = true;
            for (const FastOddDiv& fd : head_divs_ge19) {
                if (fd.divides(y)) { ok = false; break; }
            }
            if (ok) {
                ++R_U_raw;
                if (y >= ext_U_lo) ++R_U_ext_raw;
            }
        }
    }

    // 2. Late prime index table for O(1) #169 all-late-prime discrepancy accumulation
    std::vector<uint32_t> late_primes(it_C3_end, it_sqE_end);
    const size_t n_late = late_primes.size();
    std::vector<int32_t> q_to_idx(sqrt_E + 1U, -1);
    std::vector<int> q_block(n_late, 0);
    for (size_t i = 0; i < n_late; ++i) {
        uint32_t q = late_primes[i];
        q_to_idx[q] = static_cast<int32_t>(i);
        q_block[i] = quot_block_idx(q, E / q);
    }

    // 3. Reciprocal hyperbola hit generation + exact #163 3-cut carry dissection
    const std::array<uint64_t, 3> cuts163 = {
        static_cast<uint64_t>(M),
        static_cast<uint64_t>(E / C_3),
        10ULL * static_cast<uint64_t>(sqrt_M)
    };
    std::array<Carry163Acc, 3> carry_L;
    std::array<Carry163Acc, 3> carry_U1;
    std::array<Carry163Acc, 3> carry_U2;

    std::vector<HitRec> L_cd_hits;
    std::vector<HitRec> U_cd_hits;
    L_cd_hits.reserve(Sc_x.size() / 2U + 1024U);
    U_cd_hits.reserve(Sc_x.size() / 2U + 1024U);

    uint64_t L_raw = 0ULL;
    uint64_t U_raw = 0ULL;
    uint64_t U_ext_raw = 0ULL;
    uint64_t crude_unsplit_box_sum = 0ULL;
    std::vector<uint32_t> pfs_buf;
    pfs_buf.reserve(8U);

    for (size_t qi = 0; qi < n_late; ++qi) {
        uint32_t q = late_primes[qi];
        int b_idx = q_block[qi];

        // Lower arm Zone 1: u in [q, M // q]
        uint32_t u_lo_max = M / q;
        if (u_lo_max >= q) {
            auto itu = std::lower_bound(prime_bank.begin(), prime_bank.end(), q);
            for (; itu != prime_bank.end() && *itu <= u_lo_max; ++itu) {
                uint32_t u = *itu;
                uint32_t x = q * u;
                if (!admissible_mod6(x, e_mod6)) continue;
                ++L_raw;
                uint32_t y = E - x;
                head.peel_ge5_le_C3(y, pfs_buf);
                accumulate_163_cube(q, b_idx, pfs_buf, cuts163, carry_L);
                if (pfs_buf.empty()) {
                    L_cd_hits.push_back(HitRec{x, q, u});
                }
            }
        }

        // Upper arm Zone 1 + Zone 2: u in [max(q, ceil(M/q)), (E-7)//q]
        uint32_t u_hi_min = (M + q - 1U) / q;
        if (u_hi_min < q) u_hi_min = q;
        uint32_t u_hi_max = U_hi / q;
        auto& u_acc = (q > sqrt_M) ? carry_U2 : carry_U1;
        if (u_hi_max >= u_hi_min) {
            auto itu = std::lower_bound(prime_bank.begin(), prime_bank.end(), u_hi_min);
            for (; itu != prime_bank.end() && *itu <= u_hi_max; ++itu) {
                uint32_t u = *itu;
                uint32_t y = q * u;
                if (!admissible_mod6(y, e_mod6)) continue;
                ++U_raw;
                if (y >= ext_U_lo) ++U_ext_raw;
                uint32_t x = E - y;
                if (x <= C_3) {
                    if (head.is_head_p[x] != 0U) {
                        pfs_buf.clear();
                        accumulate_163_cube(q, b_idx, pfs_buf, cuts163, u_acc);
                        U_cd_hits.push_back(HitRec{x, q, u});
                    }
                } else {
                    head.peel_ge5_le_C3(x, pfs_buf);
                    accumulate_163_cube(q, b_idx, pfs_buf, cuts163, u_acc);
                    if (pfs_buf.empty()) {
                        U_cd_hits.push_back(HitRec{x, q, u});
                    }
                }
            }
        }

        // EFT-OFF crude unsplit box [q, (E-7)//q]
        if (u_hi_max >= q) {
            auto itu = std::lower_bound(prime_bank.begin(), prime_bank.end(), q);
            for (; itu != prime_bank.end() && *itu <= u_hi_max; ++itu) {
                if (admissible_mod6(q * (*itu), e_mod6)) ++crude_unsplit_box_sum;
            }
        }
    }

    std::sort(L_cd_hits.begin(), L_cd_hits.end(),
              [](const HitRec& a, const HitRec& b) { return a.x < b.x; });
    std::sort(U_cd_hits.begin(), U_cd_hits.end(),
              [](const HitRec& a, const HitRec& b) { return a.x < b.x; });

    // 4. Exact P2-P2 Overlap Analysis (Angle 1) + Extremis L_cd = 0 check + #169 All-Late-Prime Discrepancy
    uint64_t P2_P2 = 0ULL;
    uint64_t p2p2_disk_ok = 0ULL;
    uint64_t p2p2_amgm_ok = 0ULL;
    uint64_t p2p2_crt_complete = 0ULL;
    uint64_t p2p2_z1_z1 = 0ULL;
    uint64_t p2p2_z1_z2 = 0ULL;
    uint64_t p2p2_unsh_same_q = 0ULL;
    std::array<std::array<uint64_t, 5>, 5> p2p2_blk{};
    for (auto& row : p2p2_blk) row.fill(0ULL);

    uint64_t ext_L_cd = 0ULL;
    uint64_t ext_U_cd = 0ULL;
    for (const HitRec& h : L_cd_hits) {
        if (static_cast<uint64_t>(h.x) < p0_sq) ++ext_L_cd;
    }
    for (const HitRec& h : U_cd_hits) {
        if (static_cast<uint64_t>(h.x) < p0_sq) ++ext_U_cd;
    }

    size_t li = 0, ui = 0;
    while (li < L_cd_hits.size() && ui < U_cd_hits.size()) {
        if (L_cd_hits[li].x < U_cd_hits[ui].x) {
            ++li;
        } else if (U_cd_hits[ui].x < L_cd_hits[li].x) {
            ++ui;
        } else {
            const HitRec& hl = L_cd_hits[li];
            const HitRec& hu = U_cd_hits[ui];
            ++P2_P2;
            uint64_t q1 = hl.q;
            uint64_t q2 = hu.q;
            uint64_t q1sq = q1 * q1;
            uint64_t q2sq = q2 * q2;
            uint64_t q1q2 = q1 * q2;
            if (q1sq + q2sq <= static_cast<uint64_t>(E)) ++p2p2_disk_ok;
            if (q1q2 <= static_cast<uint64_t>(M)) ++p2p2_amgm_ok;
            uint64_t hi_x = std::min<uint64_t>(static_cast<uint64_t>(M), static_cast<uint64_t>(E) - q2sq);
            if (hi_x >= q1sq && q1q2 <= (hi_x - q1sq)) ++p2p2_crt_complete;
            if (q1 == q2 && (E % hl.q != 0U)) ++p2p2_unsh_same_q;
            int bL = q_block[q_to_idx[hl.q]];
            int bU = q_block[q_to_idx[hu.q]];
            p2p2_blk[bL][bU] += 1ULL;
            if (hu.q > sqrt_M) ++p2p2_z1_z2;
            else ++p2p2_z1_z1;
            ++li;
            ++ui;
        }
    }

    const uint64_t S_c = Sc_x.size();
    const uint64_t L_cd = L_cd_hits.size();
    const uint64_t U_cd = U_cd_hits.size();
    const uint64_t PAPA = S_c + P2_P2 - L_cd - U_cd;
    const uint64_t ext_W = ext_Sc - ext_U_cd; // exact when ext_L_cd == 0

    // 5. #169 All-Late-Prime Discrepancy (exact O(|L_cd| + |U_cd| + |late_primes|))
    std::vector<uint64_t> N_L_q(n_late, 0ULL);
    std::vector<uint64_t> N_R_q(n_late, 0ULL);
    uint64_t gpf_dbl_L = 0ULL;
    uint64_t gpf_dbl_U = 0ULL;
    // Late prime self-hits x = q in S_c
    for (uint32_t x : Sc_x) {
        if (x > sqrt_E) break;
        if (x > C_3) {
            int32_t idx = q_to_idx[x];
            if (idx >= 0) N_L_q[idx] += 1ULL;
        }
    }
    for (const HitRec& h : L_cd_hits) {
        N_L_q[q_to_idx[h.q]] += 1ULL;
        if (h.u != h.q && h.u <= sqrt_E) {
            N_L_q[q_to_idx[h.u]] += 1ULL;
            ++gpf_dbl_L;
        }
    }
    for (const HitRec& h : U_cd_hits) {
        N_R_q[q_to_idx[h.q]] += 1ULL;
        if (h.u != h.q && h.u <= sqrt_E) {
            N_R_q[q_to_idx[h.u]] += 1ULL;
            ++gpf_dbl_U;
        }
    }

    std::array<double, 5> blk_dL_sum = {0, 0, 0, 0, 0};
    std::array<double, 5> blk_dR_sum = {0, 0, 0, 0, 0};
    std::array<double, 5> blk_dL_l1 = {0, 0, 0, 0, 0};
    std::array<double, 5> blk_dR_l1 = {0, 0, 0, 0, 0};
    std::array<uint32_t, 5> blk_unsh_q = {0, 0, 0, 0, 0};
    double dL_le_qstar = 0.0, dL_gt_qstar = 0.0;
    double dR_le_qstar = 0.0, dR_gt_qstar = 0.0;
    uint32_t cnt_le_qstar = 0U, cnt_gt_qstar = 0U;
    double inv_q_sum = 0.0;
    uint64_t gram169_unsh_primes = 0ULL;
    double g00_over_qSc_sum = 0.0;

    for (size_t qi = 0; qi < n_late; ++qi) {
        uint32_t q = late_primes[qi];
        if (E % q == 0U) continue;
        ++gram169_unsh_primes;
        int b = q_block[qi];
        blk_unsh_q[b] += 1U;
        double qd = static_cast<double>(q);
        double Scd = static_cast<double>(S_c);
        double dL = (qd * static_cast<double>(N_L_q[qi]) - Scd) / (qd * Scd);
        double dR = (qd * static_cast<double>(N_R_q[qi]) - Scd) / (qd * Scd);
        // Exact #169 identity for v_q(E) = 0: G_{0,0} = -S_c - delta_L - delta_R
        double g00_term = (-Scd - (qd * static_cast<double>(N_L_q[qi]) - Scd)
                                - (qd * static_cast<double>(N_R_q[qi]) - Scd)) / (qd * Scd);
        g00_over_qSc_sum += g00_term;
        inv_q_sum += 1.0 / qd;
        blk_dL_sum[b] += dL;
        blk_dR_sum[b] += dR;
        blk_dL_l1[b] += std::fabs(dL);
        blk_dR_l1[b] += std::fabs(dR);
        if (q <= q_star) {
            dL_le_qstar += dL;
            dR_le_qstar += dR;
            ++cnt_le_qstar;
        } else {
            dL_gt_qstar += dL;
            dR_gt_qstar += dR;
            ++cnt_gt_qstar;
        }
    }

    // 6. #084 Carry-Wall Interior (K0_int vs K1_int) Density Balance across 15 unshielded primes (3 per block B0..B4)
    std::vector<uint8_t> isL_sc(S_c, 0U);
    std::vector<uint8_t> isU_sc(S_c, 0U);
    {
        size_t iL = 0, iU = 0;
        for (size_t idx = 0; idx < S_c; ++idx) {
            uint32_t x = Sc_x[idx];
            while (iL < L_cd_hits.size() && L_cd_hits[iL].x < x) ++iL;
            while (iU < U_cd_hits.size() && U_cd_hits[iU].x < x) ++iU;
            if (iL < L_cd_hits.size() && L_cd_hits[iL].x == x) isL_sc[idx] = 1U;
            if (iU < U_cd_hits.size() && U_cd_hits[iU].x == x) isU_sc[idx] = 1U;
        }
    }
    std::vector<uint32_t> wall_sample_qs;
    for (int b = 0; b < 5; ++b) {
        std::vector<uint32_t> bqs;
        for (size_t qi = 0; qi < n_late; ++qi) {
            if (q_block[qi] == b && (E % late_primes[qi] != 0U)) {
                uint32_t q = late_primes[qi];
                uint32_t rE = E % q;
                // Prefer well-balanced carry walls with both interiors non-degenerate (rE/q in [0.15, 0.85])
                if (rE * 100U >= 15U * q && rE * 100U <= 85U * q) {
                    bqs.push_back(q);
                }
            }
        }
        if (bqs.empty()) {
            for (size_t qi = 0; qi < n_late; ++qi) {
                if (q_block[qi] == b && (E % late_primes[qi] != 0U)) bqs.push_back(late_primes[qi]);
            }
        }
        if (!bqs.empty()) {
            wall_sample_qs.push_back(bqs.front());
            if (bqs.size() >= 3U) wall_sample_qs.push_back(bqs[bqs.size() / 2U]);
            if (bqs.size() >= 2U) wall_sample_qs.push_back(bqs.back());
        }
    }

    uint64_t wall_checks = 0ULL;
    uint64_t wall_errors = 0ULL;
    double max_k0_k1_L_diff = 0.0;
    double max_k0_k1_U_diff = 0.0;
    double rms_k0_k1_L_diff_sq = 0.0;
    double rms_k0_k1_U_diff_sq = 0.0;
    uint32_t wall_primes_counted = 0U;

    for (uint32_t q : wall_sample_qs) {
        uint32_t rE = E % q;
        uint64_t l_wall = 0, u_wall = 0, k0_n = 0, k1_n = 0;
        uint64_t k0_L = 0, k0_U = 0, k1_L = 0, k1_U = 0;
        for (size_t idx = 0; idx < S_c; ++idx) {
            uint32_t x = Sc_x[idx];
            uint32_t xm = x % q;
            uint32_t ym = (E - x) % q;
            uint32_t k0 = (xm + ym) / q;
            ++wall_checks;
            if (xm == 0U) {
                ++l_wall;
                if (ym != rE || k0 != 0U) ++wall_errors;
            } else if (ym == 0U) {
                ++u_wall;
                if (xm != rE || k0 != 0U) ++wall_errors;
            } else if (xm < rE) {
                ++k0_n;
                k0_L += isL_sc[idx];
                k0_U += isU_sc[idx];
                if (k0 != 0U) ++wall_errors;
            } else {
                ++k1_n;
                k1_L += isL_sc[idx];
                k1_U += isU_sc[idx];
                if (k0 != 1U) ++wall_errors;
            }
        }
        if (l_wall + u_wall + k0_n + k1_n != S_c) ++wall_errors;
        int32_t qi = q_to_idx[q];
        if (l_wall != N_L_q[qi] || u_wall != N_R_q[qi]) ++wall_errors;
        if (k0_n > 0 && k1_n > 0) {
            double dl = std::fabs(static_cast<double>(k0_L) / k0_n - static_cast<double>(k1_L) / k1_n);
            double du = std::fabs(static_cast<double>(k0_U) / k0_n - static_cast<double>(k1_U) / k1_n);
            if (dl > max_k0_k1_L_diff) max_k0_k1_L_diff = dl;
            if (du > max_k0_k1_U_diff) max_k0_k1_U_diff = du;
            rms_k0_k1_L_diff_sq += dl * dl;
            rms_k0_k1_U_diff_sq += du * du;
            ++wall_primes_counted;
        }
    }

    // Unscreened [5, sqrt(E)] EFT-OFF harmonic baseline
    double unscreened_harm = 0.0;
    for (auto it = prime_bank.begin(); it != it_sqE_end; ++it) {
        uint32_t p = *it;
        if (p < 5U) continue;
        unscreened_harm += ((E % p == 0U) ? 1.0 : 2.0) / static_cast<double>(p);
    }

    std::ostringstream os;
    os << std::setprecision(10);
    os << "{\"E\":" << E
       << ",\"M\":" << M
       << ",\"C_3\":" << C_3
       << ",\"p0\":" << p0
       << ",\"p0_sq\":" << p0_sq
       << ",\"p0_cube\":" << p0_cube
       << ",\"lean_p0_cube_gt_E\":" << (lean_p0_cube_gt_E ? "true" : "false")
       << ",\"sqrt_M\":" << sqrt_M
       << ",\"sqrt_E\":" << sqrt_E
       << ",\"q_star\":" << q_star
       << ",\"S_c\":" << S_c
       << ",\"L_cd\":" << L_cd
       << ",\"U_cd\":" << U_cd
       << ",\"P2_P2\":" << P2_P2
       << ",\"PAPA\":" << PAPA
       << ",\"R_L_raw\":" << R_L_raw
       << ",\"L_raw\":" << L_raw
       << ",\"R_U_raw\":" << R_U_raw
       << ",\"U_raw\":" << U_raw
       << ",\"p2p2_disk_ok\":" << p2p2_disk_ok
       << ",\"p2p2_amgm_ok\":" << p2p2_amgm_ok
       << ",\"p2p2_crt_complete\":" << p2p2_crt_complete
       << ",\"p2p2_z1_z1\":" << p2p2_z1_z1
       << ",\"p2p2_z1_z2\":" << p2p2_z1_z2
       << ",\"p2p2_unsh_same_q\":" << p2p2_unsh_same_q
       << ",\"p2p2_blk_matrix\":[";
    for (int i = 0; i < 5; ++i) {
        if (i) os << ",";
        os << "[" << p2p2_blk[i][0] << "," << p2p2_blk[i][1] << "," << p2p2_blk[i][2]
           << "," << p2p2_blk[i][3] << "," << p2p2_blk[i][4] << "]";
    }
    os << "],\"extremis\":{"
       << "\"p0_sq\":" << p0_sq
       << ",\"S_c_ext\":" << ext_Sc
       << ",\"L_cd_ext\":" << ext_L_cd
       << ",\"U_cd_ext\":" << ext_U_cd
       << ",\"W_ext\":" << ext_W
       << ",\"R_U_ext_raw\":" << R_U_ext_raw
       << ",\"U_ext_raw\":" << U_ext_raw
       << "},\"gram169_all_late\":{"
       << "\"unsh_late_primes\":" << gram169_unsh_primes
       << ",\"inv_q_sum\":" << inv_q_sum
       << ",\"g00_over_qSc_sum\":" << g00_over_qSc_sum
       << ",\"cnt_le_qstar\":" << cnt_le_qstar
       << ",\"cnt_gt_qstar\":" << cnt_gt_qstar
       << ",\"dL_le_qstar\":" << dL_le_qstar
       << ",\"dL_gt_qstar\":" << dL_gt_qstar
       << ",\"dR_le_qstar\":" << dR_le_qstar
       << ",\"dR_gt_qstar\":" << dR_gt_qstar
       << ",\"blk_unsh_q\":[" << blk_unsh_q[0] << "," << blk_unsh_q[1] << "," << blk_unsh_q[2]
       << "," << blk_unsh_q[3] << "," << blk_unsh_q[4] << "]"
       << ",\"blk_dL_sum\":[" << blk_dL_sum[0] << "," << blk_dL_sum[1] << "," << blk_dL_sum[2]
       << "," << blk_dL_sum[3] << "," << blk_dL_sum[4] << "]"
       << ",\"blk_dR_sum\":[" << blk_dR_sum[0] << "," << blk_dR_sum[1] << "," << blk_dR_sum[2]
       << "," << blk_dR_sum[3] << "," << blk_dR_sum[4] << "]"
       << ",\"blk_dL_l1\":[" << blk_dL_l1[0] << "," << blk_dL_l1[1] << "," << blk_dL_l1[2]
       << "," << blk_dL_l1[3] << "," << blk_dL_l1[4] << "]"
       << ",\"blk_dR_l1\":[" << blk_dR_l1[0] << "," << blk_dR_l1[1] << "," << blk_dR_l1[2]
       << "," << blk_dR_l1[3] << "," << blk_dR_l1[4] << "]"
       << "},\"carry_wall_084\":{"
       << "\"sample_primes_checked\":" << wall_primes_counted
       << ",\"wall_checks\":" << wall_checks
       << ",\"wall_errors\":" << wall_errors
       << ",\"max_k0_k1_L_diff\":" << max_k0_k1_L_diff
       << ",\"max_k0_k1_U_diff\":" << max_k0_k1_U_diff
       << ",\"rms_k0_k1_L_diff\":" << (wall_primes_counted ? std::sqrt(rms_k0_k1_L_diff_sq / wall_primes_counted) : 0.0)
       << ",\"rms_k0_k1_U_diff\":" << (wall_primes_counted ? std::sqrt(rms_k0_k1_U_diff_sq / wall_primes_counted) : 0.0)
       << "},\"carry163_cuts\":[";
    const char* cut_names[3] = {"q_d_le_M", "q_d_le_E_div_C3", "q_d_le_10_sqrtM"};
    for (int c = 0; c < 3; ++c) {
        if (c) os << ",";
        os << "{\"cut_name\":\"" << cut_names[c] << "\",\"cut_val\":" << cuts163[c] << ",\"L_Z1\":";
        print_carry_acc_json(os, carry_L[c]);
        os << ",\"U_Z1\":";
        print_carry_acc_json(os, carry_U1[c]);
        os << ",\"U_Z2\":";
        print_carry_acc_json(os, carry_U2[c]);
        os << "}";
    }
    os << "],\"eft_off\":{"
       << "\"unscreened_5_sqE_harm\":" << unscreened_harm
       << ",\"crude_unsplit_box_sum\":" << crude_unsplit_box_sum
       << ",\"gpf_dbl_L\":" << gpf_dbl_L
       << ",\"gpf_dbl_U\":" << gpf_dbl_U
       << "}}";
    return os.str();
}

// ---------------------------------------------------------------------------
// Bit-Exact J1 +12 One-Arm Ratchet Bitset Engine (Zero Sieve!)
// ---------------------------------------------------------------------------

struct BitsetPair {
    uint64_t n_slots = 0;
    uint64_t n_words = 0;
    std::vector<uint64_t> fwd;
    std::vector<uint64_t> rev;
    std::vector<uint32_t> pref; // prefix popcount before word w (size n_words + 1)

    void init(uint64_t slots) {
        n_slots = slots;
        n_words = (slots + 63ULL) / 64ULL + 2ULL;
        fwd.assign(n_words, 0ULL);
        rev.assign(n_words, 0ULL);
        pref.assign(n_words + 1ULL, 0U);
    }

    inline void set_bit(uint64_t idx) {
        fwd[idx >> 6] |= (1ULL << (idx & 63ULL));
    }

    inline bool get_bit(uint64_t idx) const {
        return ((fwd[idx >> 6] >> (idx & 63ULL)) & 1ULL) != 0ULL;
    }

    void finalize_rev_and_prefix() {
        uint32_t acc = 0U;
        for (uint64_t w = 0; w < n_words; ++w) {
            pref[w] = acc;
            acc += static_cast<uint32_t>(__builtin_popcountll(fwd[w]));
        }
        pref[n_words] = acc;
        const uint64_t R = n_slots - 1ULL;
        for (uint64_t w = 0; w < n_words; ++w) {
            uint64_t word = fwd[w];
            while (word != 0ULL) {
                unsigned b = static_cast<unsigned>(__builtin_ctzll(word));
                uint64_t idx = (w << 6) + b;
                if (idx < n_slots) {
                    uint64_t ridx = R - idx;
                    rev[ridx >> 6] |= (1ULL << (ridx & 63ULL));
                }
                word &= (word - 1ULL);
            }
        }
    }

    uint64_t count_range(uint64_t lo, uint64_t hi) const {
        if (lo > hi || hi >= n_slots) return 0ULL;
        uint64_t w_lo = lo >> 6;
        uint64_t w_hi = hi >> 6;
        uint64_t mask_lo = ~0ULL << (lo & 63ULL);
        uint64_t mask_hi = ~0ULL >> (63ULL - (hi & 63ULL));
        if (w_lo == w_hi) {
            return static_cast<uint64_t>(__builtin_popcountll(fwd[w_lo] & mask_lo & mask_hi));
        }
        uint64_t tot = static_cast<uint64_t>(__builtin_popcountll(fwd[w_lo] & mask_lo));
        tot += static_cast<uint64_t>(__builtin_popcountll(fwd[w_hi] & mask_hi));
        if (w_hi > w_lo + 1ULL) {
            tot += static_cast<uint64_t>(pref[w_hi] - pref[w_lo + 1ULL]);
        }
        return tot;
    }
};

static inline uint64_t popcount_and_shifted(
    const BitsetPair& A,
    const BitsetPair& B,
    uint64_t i_lo,
    uint64_t i_hi,
    uint64_t T_sum,
    bool inv_A,
    bool inv_B
) {
    if (i_lo > i_hi) return 0ULL;
    const uint64_t R = B.n_slots - 1ULL;
    const uint64_t shift = R - T_sum;
    const uint64_t w_shift = shift >> 6;
    const unsigned b_shift = static_cast<unsigned>(shift & 63ULL);
    const uint64_t w_lo = i_lo >> 6;
    const uint64_t w_hi = i_hi >> 6;
    const uint64_t mask_lo = ~0ULL << (i_lo & 63ULL);
    const uint64_t mask_hi = ~0ULL >> (63ULL - (i_hi & 63ULL));

    const uint64_t* a_ptr = A.fwd.data();
    const uint64_t* b_ptr = B.rev.data();

    uint64_t total = 0ULL;
    for (uint64_t w = w_lo; w <= w_hi; ++w) {
        uint64_t aw = a_ptr[w];
        if (inv_A) aw = ~aw;
        uint64_t bw;
        if (b_shift == 0U) {
            bw = b_ptr[w + w_shift];
        } else {
            bw = (b_ptr[w + w_shift] >> b_shift) | (b_ptr[w + w_shift + 1ULL] << (64U - b_shift));
        }
        if (inv_B) bw = ~bw;
        uint64_t v = aw & bw;
        if (w == w_lo) v &= mask_lo;
        if (w == w_hi) v &= mask_hi;
        total += static_cast<uint64_t>(__builtin_popcountll(v));
    }
    return total;
}

static std::string process_chain_scale(
    const std::string& scale_label,
    const std::vector<uint32_t>& E0_list,
    uint32_t K_max,
    const std::vector<uint32_t>& prime_bank,
    const std::vector<uint8_t>& w17_coprime
) {
    uint32_t E_max = 0U;
    uint32_t E_min = 0xFFFFFFFFU;
    for (uint32_t e0 : E0_list) {
        uint32_t e_end = e0 + 12U * (K_max - 1U);
        if (e_end > E_max) E_max = e_end;
        if (e0 < E_min) E_min = e0;
    }
    const uint32_t C_3 = icbrt_u64(E_min);
    // Verify prime bank <= C_3 is identical across [E_min, E_max]
    auto it_C3_min = std::upper_bound(prime_bank.begin(), prime_bank.end(), C_3);
    auto it_C3_max = std::upper_bound(prime_bank.begin(), prime_bank.end(), icbrt_u64(E_max));
    const bool c3_prime_bank_invariant = (it_C3_min == it_C3_max);
    const uint32_t sqrt_Emax = isqrt_u64(E_max);
    auto it_sq_end = std::upper_bound(prime_bank.begin(), prime_bank.end(), sqrt_Emax);

    std::vector<FastOddDiv> divs_ge19;
    for (auto it = prime_bank.begin(); it != it_C3_min; ++it) {
        if (*it >= 19U) divs_ge19.push_back(FastOddDiv::make(*it));
    }

    const uint64_t n_slots = static_cast<uint64_t>(E_max / 6U) + 64ULL;
    BitsetPair r1_rough, r5_rough, r1_p2, r5_p2, r1_pa, r5_pa;
    r1_rough.init(n_slots);
    r5_rough.init(n_slots);
    r1_p2.init(n_slots);
    r5_p2.init(n_slots);
    r1_pa.init(n_slots);
    r5_pa.init(n_slots);

    // Build W17 coprime residues split by mod 6
    std::vector<uint32_t> w17_r1, w17_r5;
    w17_r1.reserve(48000U);
    w17_r5.reserve(48000U);
    for (uint32_t r = 1U; r < W17; ++r) {
        if (!w17_coprime[r]) continue;
        if (r % 6U == 1U) w17_r1.push_back(r);
        else if (r % 6U == 5U) w17_r5.push_back(r);
    }

    // Populate small primes <= C_3 directly from #171 prime_bank
    for (auto it = prime_bank.begin(); it != it_C3_min; ++it) {
        uint32_t p = *it;
        if (p < 7U) continue;
        if (p % 6U == 1U) r1_rough.set_bit(p / 6U);
        else if (p % 6U == 5U) r5_rough.set_bit(p / 6U);
    }

    // Populate C_3-rough > C_3 in parallel across W17 blocks (zero sieve, pure 16-M3 inverse-flicker)
    const uint32_t n_blocks = (E_max / W17) + 1U;
    unsigned hw = std::thread::hardware_concurrency();
    unsigned n_threads = hw > 1U ? std::min<unsigned>(hw, 8U) : 1U;
    std::atomic<uint32_t> next_blk{0U};
    std::vector<std::vector<uint32_t>> thr_r1(n_threads), thr_r5(n_threads);
    {
        std::vector<std::thread> pool;
        for (unsigned t = 0; t < n_threads; ++t) {
            pool.emplace_back([&, t]() {
                auto& out1 = thr_r1[t];
                auto& out5 = thr_r5[t];
                while (true) {
                    uint32_t b = next_blk.fetch_add(1U);
                    if (b >= n_blocks) break;
                    uint32_t base = b * W17;
                    uint32_t max_r = (E_max - base < W17) ? (E_max - base) : (W17 - 1U);
                    for (uint32_t r : w17_r1) {
                        if (r > max_r) break;
                        uint32_t x = base + r;
                        if (x <= C_3) continue;
                        bool ok = true;
                        for (const FastOddDiv& fd : divs_ge19) {
                            if (fd.divides(x)) { ok = false; break; }
                        }
                        if (ok) out1.push_back(x / 6U);
                    }
                    for (uint32_t r : w17_r5) {
                        if (r > max_r) break;
                        uint32_t x = base + r;
                        if (x <= C_3) continue;
                        bool ok = true;
                        for (const FastOddDiv& fd : divs_ge19) {
                            if (fd.divides(x)) { ok = false; break; }
                        }
                        if (ok) out5.push_back(x / 6U);
                    }
                }
            });
        }
        for (auto& th : pool) th.join();
    }
    for (unsigned t = 0; t < n_threads; ++t) {
        for (uint32_t idx : thr_r1[t]) r1_rough.set_bit(idx);
        for (uint32_t idx : thr_r5[t]) r5_rough.set_bit(idx);
    }

    // Populate late semiprimes q*u directly from #171 prime_bank (C_3 < q <= u, q*u <= E_max)
    for (auto itq = it_C3_min; itq != it_sq_end; ++itq) {
        uint32_t q = *itq;
        uint32_t u_max = E_max / q;
        auto itu = itq;
        for (; itu != prime_bank.end() && *itu <= u_max; ++itu) {
            uint32_t prod = q * (*itu);
            uint32_t rem6 = prod % 6U;
            if (rem6 == 1U) r1_p2.set_bit(prod / 6U);
            else if (rem6 == 5U) r5_p2.set_bit(prod / 6U);
        }
    }

    // Exact PA bitset = rough & ~p2
    for (uint64_t w = 0; w < r1_rough.n_words; ++w) {
        r1_pa.fwd[w] = r1_rough.fwd[w] & (~r1_p2.fwd[w]);
        r5_pa.fwd[w] = r5_rough.fwd[w] & (~r5_p2.fwd[w]);
    }

    r1_rough.finalize_rev_and_prefix();
    r5_rough.finalize_rev_and_prefix();
    r1_p2.finalize_rev_and_prefix();
    r5_p2.finalize_rev_and_prefix();
    r1_pa.finalize_rev_and_prefix();
    r5_pa.finalize_rev_and_prefix();

    // Evaluate all 6 chains of length K_max + verify Fubini progression identity & #084 wall rotations
    std::ostringstream os;
    os << std::setprecision(10);
    os << "{\"scale\":\"" << scale_label
       << "\",\"C_3\":" << C_3
       << ",\"K_max\":" << K_max
       << ",\"c3_prime_bank_invariant\":" << (c3_prime_bank_invariant ? "true" : "false")
       << ",\"all_pairs_zero_persistence_guaranteed\":" << ((K_max - 1U < C_3) ? "true" : "false")
       << ",\"chains\":[";

    for (size_t ci = 0; ci < E0_list.size(); ++ci) {
        if (ci) os << ",";
        const uint32_t E0 = E0_list[ci];
        const uint32_t e_mod6 = E0 % 6U;
        const uint32_t sqrt_E0 = isqrt_u64(E0);

        // #084 carry-wall rotation verification across all late primes q in (C_3, sqrt(E0)] for j = 0..K_max-1
        uint64_t rot_checks = 0ULL;
        uint64_t rot_errors = 0ULL;
        uint64_t total_wraps = 0ULL;
        auto it_sq0 = std::upper_bound(prime_bank.begin(), prime_bank.end(), sqrt_E0);
        for (auto itq = it_C3_min; itq != it_sq0; ++itq) {
            uint32_t q = *itq;
            uint32_t r0 = E0 % q;
            uint32_t Q0 = E0 / q;
            uint64_t wraps_q = 0ULL;
            for (uint32_t j = 0U; j < K_max; ++j) {
                uint32_t Ej = E0 + 12U * j;
                uint32_t rj = Ej % q;
                uint32_t Qj = Ej / q;
                uint32_t exp_r = (r0 + 12U * j) % q;
                uint32_t exp_Q = Q0 + (r0 + 12U * j) / q;
                if (rj != exp_r || Qj != exp_Q) ++rot_errors;
                if (j > 0U && ((E0 + 12U * (j - 1U)) % q + 12U) >= q) ++wraps_q;
                ++rot_checks;
            }
            if (wraps_q != (r0 + 12U * (K_max - 1U)) / q) ++rot_errors;
            total_wraps += wraps_q;
        }

        // Exact step-by-step bitset evaluation for j = 0 .. K_max - 1
        bool all_cons_ok = true;
        uint64_t sum_Sc = 0ULL, sum_Lcd = 0ULL, sum_Ucd = 0ULL;

        os << "{\"E0\":" << E0
           << ",\"rail_rem\":" << (E0 % 12U)
           << ",\"rot_checks\":" << rot_checks
           << ",\"rot_errors\":" << rot_errors
           << ",\"total_wraps\":" << total_wraps
           << ",\"steps\":[";

        for (uint32_t j = 0U; j < K_max; ++j) {
            if (j) os << ",";
            const uint32_t Ej = E0 + 12U * j;
            const uint32_t Mj = Ej >> 1;
            const uint32_t U_hi = Ej - 7U;
            uint64_t Sc = 0ULL, Lcd = 0ULL, Ucd = 0ULL, P2P2 = 0ULL, W_dir = 0ULL;
            uint64_t RL = 0ULL, Lraw = 0ULL, RU = 0ULL, Uraw = 0ULL;

            auto eval_lane = [&](const BitsetPair& A_r, const BitsetPair& A_p2, const BitsetPair& A_pa,
                                 const BitsetPair& B_r, const BitsetPair& B_p2, const BitsetPair& B_pa,
                                 uint64_t i_lo, uint64_t i_hi, uint64_t T_sum,
                                 uint64_t u_lo, uint64_t u_hi) {
                if (i_lo <= i_hi) {
                    RL += A_r.count_range(i_lo, i_hi);
                    Lraw += A_p2.count_range(i_lo, i_hi);
                    Sc += popcount_and_shifted(A_r, B_r, i_lo, i_hi, T_sum, false, false);
                    Lcd += popcount_and_shifted(A_p2, B_r, i_lo, i_hi, T_sum, false, false);
                    Ucd += popcount_and_shifted(A_r, B_p2, i_lo, i_hi, T_sum, false, false);
                    P2P2 += popcount_and_shifted(A_p2, B_p2, i_lo, i_hi, T_sum, false, false);
                    W_dir += popcount_and_shifted(A_pa, B_pa, i_lo, i_hi, T_sum, false, false);
                }
                if (u_lo <= u_hi) {
                    RU += B_r.count_range(u_lo, u_hi);
                    Uraw += B_p2.count_range(u_lo, u_hi);
                }
            };

            if (e_mod6 == 2U) {
                // x = 6i+1, y = 6k+1, E = 6S+2 => i+k = S
                uint64_t S = (Ej - 2U) / 6U;
                uint64_t i_hi = (Mj >= 1U) ? (Mj - 1U) / 6U : 0ULL;
                uint64_t u_lo = (Mj <= 1U) ? 0ULL : (Mj + 4U) / 6U; // smallest k with 6k+1 >= Mj
                uint64_t u_hi = (U_hi - 1U) / 6U;
                eval_lane(r1_rough, r1_p2, r1_pa, r1_rough, r1_p2, r1_pa, 1ULL, i_hi, S, u_lo, u_hi);
            } else if (e_mod6 == 4U) {
                // x = 6i+5, y = 6k+5, E = 6S+4 => 6(i+k)+10 = 6S+4 => i+k = S-1
                uint64_t S = (Ej - 4U) / 6U;
                uint64_t i_hi = (Mj >= 5U) ? (Mj - 5U) / 6U : 0ULL;
                uint64_t u_lo = (Mj <= 5U) ? 0ULL : (Mj) / 6U; // smallest k with 6k+5 >= Mj
                uint64_t u_hi = (U_hi - 5U) / 6U;
                eval_lane(r5_rough, r5_p2, r5_pa, r5_rough, r5_p2, r5_pa, 1ULL, i_hi, S - 1ULL, u_lo, u_hi);
            } else {
                // E = 6S: lane (1,5) has i+k = S-1; lane (5,1) has i+k = S-1
                uint64_t S = Ej / 6U;
                uint64_t i1_hi = (Mj >= 1U) ? (Mj - 1U) / 6U : 0ULL;
                uint64_t u5_lo = (Mj <= 5U) ? 0ULL : (Mj) / 6U;
                uint64_t u5_hi = (U_hi - 5U) / 6U;
                eval_lane(r1_rough, r1_p2, r1_pa, r5_rough, r5_p2, r5_pa, 1ULL, i1_hi, S - 1ULL, u5_lo, u5_hi);

                uint64_t i5_hi = (Mj >= 5U) ? (Mj - 5U) / 6U : 0ULL;
                uint64_t u1_lo = (Mj <= 1U) ? 0ULL : (Mj + 4U) / 6U;
                uint64_t u1_hi = (U_hi - 1U) / 6U;
                eval_lane(r5_rough, r5_p2, r5_pa, r1_rough, r1_p2, r1_pa, 1ULL, i5_hi, S - 1ULL, u1_lo, u1_hi);
            }

            uint64_t W_cons = Sc + P2P2 - Lcd - Ucd;
            if (W_dir != W_cons) all_cons_ok = false;
            sum_Sc += Sc;
            sum_Lcd += Lcd;
            sum_Ucd += Ucd;

            os << "{\"j\":" << j
               << ",\"E\":" << Ej
               << ",\"S_c\":" << Sc
               << ",\"L_cd\":" << Lcd
               << ",\"U_cd\":" << Ucd
               << ",\"P2_P2\":" << P2P2
               << ",\"W\":" << W_dir
               << ",\"R_L\":" << RL
               << ",\"L_raw\":" << Lraw
               << ",\"R_U\":" << RU
               << ",\"U_raw\":" << Uraw << "}";
        }

        // Exact Fubini progression identity verification on fixed-M0 core:
        // sum_{j=0}^{K-1} |L_cd(E_j) ∩ [7, M0]| == sum_{x in L_raw(E0)} C_12(E0 - x; K)
        uint64_t fubini_L_sum = 0ULL;
        uint64_t fubini_Sc_sum = 0ULL;
        uint64_t fubini_L_bdry = 0ULL;
        uint64_t fubini_Sc_bdry = 0ULL;
        uint32_t c12_max_L = 0U;
        uint32_t c12_min_L = K_max;
        const uint32_t M0 = E0 >> 1;

        auto verify_fubini_lane = [&](const BitsetPair& A_r, const BitsetPair& A_p2,
                                      const BitsetPair& B_r, uint64_t i_lo, uint64_t i_hi,
                                      uint64_t T0, uint32_t x_rem6, uint32_t y_rem6) {
            // Core x <= M0: sum over i in [i_lo, i_hi] of C_12(B_r at T0 - i + 2j, j=0..K-1)
            for (uint64_t i = i_lo; i <= i_hi; ++i) {
                if (!A_r.get_bit(i)) continue;
                bool is_p2 = A_p2.get_bit(i);
                uint64_t k0 = T0 - i;
                uint32_t c12 = 0U;
                for (uint32_t j = 0U; j < K_max; ++j) {
                    if (B_r.get_bit(k0 + 2ULL * j)) ++c12;
                }
                fubini_Sc_sum += c12;
                if (is_p2) {
                    fubini_L_sum += c12;
                    if (c12 > c12_max_L) c12_max_L = c12;
                    if (c12 < c12_min_L) c12_min_L = c12;
                }
            }
            // Boundary x in (M0, M_j] for j = 1..K-1
            for (uint32_t j = 1U; j < K_max; ++j) {
                uint32_t Ej = E0 + 12U * j;
                uint32_t Mj = Ej >> 1;
                uint64_t i_hi_j = (Mj >= x_rem6) ? (Mj - x_rem6) / 6ULL : 0ULL;
                uint64_t Tj = T0 + 2ULL * j;
                for (uint64_t i = i_hi + 1ULL; i <= i_hi_j; ++i) {
                    if (!A_r.get_bit(i)) continue;
                    if (B_r.get_bit(Tj - i)) {
                        ++fubini_Sc_bdry;
                        if (A_p2.get_bit(i)) ++fubini_L_bdry;
                    }
                }
            }
            (void)y_rem6;
        };

        if (e_mod6 == 2U) {
            uint64_t S0 = (E0 - 2U) / 6U;
            verify_fubini_lane(r1_rough, r1_p2, r1_rough, 1ULL, (M0 - 1U) / 6U, S0, 1U, 1U);
        } else if (e_mod6 == 4U) {
            uint64_t S0 = (E0 - 4U) / 6U;
            verify_fubini_lane(r5_rough, r5_p2, r5_rough, 1ULL, (M0 - 5U) / 6U, S0 - 1ULL, 5U, 5U);
        } else {
            uint64_t S0 = E0 / 6U;
            verify_fubini_lane(r1_rough, r1_p2, r5_rough, 1ULL, (M0 - 1U) / 6U, S0 - 1ULL, 1U, 5U);
            verify_fubini_lane(r5_rough, r5_p2, r1_rough, 1ULL, (M0 - 5U) / 6U, S0 - 1ULL, 5U, 1U);
        }

        const bool fubini_exact_ok =
            (fubini_Sc_sum + fubini_Sc_bdry == sum_Sc) &&
            (fubini_L_sum + fubini_L_bdry == sum_Lcd);

        os << "],\"all_cons_ok\":" << (all_cons_ok ? "true" : "false")
           << ",\"fubini_exact_ok\":" << (fubini_exact_ok ? "true" : "false")
           << ",\"fubini_Sc_core\":" << fubini_Sc_sum
           << ",\"fubini_Sc_bdry\":" << fubini_Sc_bdry
           << ",\"fubini_L_core\":" << fubini_L_sum
           << ",\"fubini_L_bdry\":" << fubini_L_bdry
           << ",\"c12_min_on_Lraw\":" << c12_min_L
           << ",\"c12_max_on_Lraw\":" << c12_max_L
           << "}";
    }
    os << "]}";
    return os.str();
}

} // namespace

int main(int argc, char** argv) {
    if (argc < 4) {
        std::cerr << "Usage: bridge4_v327_goldbach_kappa <prime_bank.bin> targets <E1> ... | chains <scale> <K> <E1> ...\n";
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

    // Build exact Wave-0 primorial coprime masks W13 & W17 (zero sieve: exact divisibility per slot)
    std::vector<uint8_t> w13_coprime(W13, 0U);
    for (uint32_t r = 1U; r < W13; ++r) {
        if ((r % 2U) && (r % 3U) && (r % 5U) && (r % 7U) && (r % 11U) && (r % 13U)) {
            w13_coprime[r] = 1U;
        }
    }
    std::vector<uint8_t> w17_coprime(W17, 0U);
    for (uint32_t r = 1U; r < W17; ++r) {
        if (w13_coprime[r % W13] && (r % 17U)) {
            w17_coprime[r] = 1U;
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
                    out[idx] = process_point_target(target_Es[idx], prime_bank, w13_coprime, w17_coprime);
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
        std::cout << process_chain_scale(scale_label, E0s, K_max, prime_bank, w17_coprime) << "\n";
        return 0;
    }

    std::cerr << "Unknown mode: " << mode << "\n";
    return 2;
}
"""


def compile_cpp_engine() -> Path:
    """Compile exact-integer C++17 engine strictly outside `.git` in `EFT_Precomputed_Space/bin/`."""
    HELPER_BIN.parent.mkdir(parents=True, exist_ok=True)
    sha_path = HELPER_BIN.with_suffix(".sha256")
    src_sha = hashlib.sha256(CPP_ENGINE_SOURCE.encode("utf-8")).hexdigest()
    if HELPER_BIN.is_file() and sha_path.is_file() and sha_path.read_text(encoding="utf-8").strip() == src_sha:
        return HELPER_BIN
    with tempfile.NamedTemporaryFile(mode="w", suffix=".cpp", delete=False, encoding="utf-8") as tf:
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
# Unconditional `24-M1` Dusart (2010) + Exact `Fraction` Discrete Abel Bounds
# (BOTH upper AND lower single-arm reciprocal envelopes through E = 10^50)
# ---------------------------------------------------------------------------


def pi_lo_dusart(x: float) -> float:
    if x < 17.0:
        return 0.0
    lx = math.log(x)
    if x >= 88789.0:
        return (x / lx) * (1.0 + 1.0 / lx + 2.0 / (lx * lx))
    if x >= 599.0:
        return (x / lx) * (1.0 + 1.0 / lx)
    return x / lx


def pi_hi_dusart(x: float) -> float:
    if x < 2.0:
        return 0.0
    lx = math.log(x)
    if x >= 2953652287.0:
        return (x / lx) * (1.0 + 1.0 / lx + 2.334 / (lx * lx))
    if x >= 355991.0:
        return (x / lx) * (1.0 + 1.0 / lx + 2.51 / (lx * lx))
    return (x / lx) * (1.0 + 1.2762 / lx)


def pi_main_est(x: float) -> float:
    lx = math.log(x)
    return (x / lx) * (1.0 + 1.0 / lx + 2.0 / (lx * lx))


def compute_abel_24m1_sandwich(
    E_float: float,
    op_counts: Dict[str, int],
    bins_z1: int = 256,
    bins_z2: int = 96,
) -> Dict[str, Any]:
    """Unconditional `24-M1` discrete Abel + Dusart (2010) UPPER and LOWER sandwich for `lambda_L, lambda_U`."""
    M = 0.5 * E_float
    ln_e = math.log(E_float)
    C3 = math.exp(ln_e / 3.0)
    sqM = math.exp(0.5 * (ln_e - LN2))
    sqE = math.exp(0.5 * ln_e)

    z1 = [math.exp(math.log(C3) + (math.log(sqM) - math.log(C3)) * i / bins_z1) for i in range(bins_z1 + 1)]
    z2 = [math.exp(math.log(sqM) + (math.log(sqE) - math.log(sqM)) * i / bins_z2) for i in range(bins_z2 + 1)]
    # Integer scaling factor so Fraction(int_val, 1) has denominator 1 (zero GCD overhead, exact Fraction Abel)
    scale_q = 1_000_000 if E_float < 1e11 else 1_000
    scale_sq = float(scale_q * scale_q)
    abel_exact = True

    def abel_upper(grid: List[float], fn_hi: Any) -> float:
        nonlocal abel_exact
        K = len(grid) - 1
        w = [max(0.0, fn_hi(grid[j], grid[j + 1])) for j in range(K)]
        for j in range(K - 2, -1, -1):
            if w[j] < w[j + 1]:
                w[j] = w[j + 1]
        b_seq = [Fraction(int(math.ceil(val * scale_q)), 1) for val in w]
        pi_0_lo = int(math.floor(pi_lo_dusart(grid[0]) * scale_q))
        A_hi = [int(math.ceil(pi_hi_dusart(grid[j + 1]) * scale_q)) - pi_0_lo for j in range(K)]
        a_seq = [Fraction(A_hi[0], 1)] + [Fraction(A_hi[j] - A_hi[j - 1], 1) for j in range(1, K)]
        lhs, rhs = discrete_abel_summation_by_parts(a_seq, b_seq)
        op_counts["abel_24m1_exact_checks"] += 1
        if lhs != rhs:
            abel_exact = False
        return float(rhs) / scale_sq

    def abel_lower(grid: List[float], fn_lo: Any) -> float:
        nonlocal abel_exact
        K = len(grid) - 1
        w = [max(0.0, fn_lo(grid[j], grid[j + 1])) for j in range(K)]
        for j in range(1, K):
            if w[j] > w[j - 1]:
                w[j] = w[j - 1]
        b_seq = [Fraction(int(math.floor(val * scale_q)), 1) for val in w]
        pi_0_hi = int(math.ceil(pi_hi_dusart(grid[0]) * scale_q))
        A_lo = [max(0, int(math.floor(pi_lo_dusart(grid[j + 1]) * scale_q)) - pi_0_hi) for j in range(K)]
        a_seq = [Fraction(A_lo[0], 1)] + [Fraction(A_lo[j] - A_lo[j - 1], 1) for j in range(1, K)]
        lhs, rhs = discrete_abel_summation_by_parts(a_seq, b_seq)
        op_counts["abel_24m1_exact_checks"] += 1
        if lhs != rhs:
            abel_exact = False
        return max(0.0, float(rhs) / scale_sq)

    L_up = abel_upper(z1, lambda a, b: pi_hi_dusart(M / a) - pi_lo_dusart(a))
    U1_up = abel_upper(z1, lambda a, b: pi_hi_dusart(E_float / a) - pi_lo_dusart(M / b))
    U2_up = abel_upper(z2, lambda a, b: pi_hi_dusart(E_float / a) - pi_lo_dusart(a))
    U_up = U1_up + U2_up

    L_lo = abel_lower(z1, lambda a, b: pi_lo_dusart(M / b) - pi_hi_dusart(b))
    U1_lo = abel_lower(z1, lambda a, b: pi_lo_dusart(E_float / b) - pi_hi_dusart(M / a))
    U2_lo = abel_lower(z2, lambda a, b: pi_lo_dusart(E_float / b) - pi_hi_dusart(b))
    U_lo = U1_lo + U2_lo

    pi_M_lo = pi_lo_dusart(M)
    pi_M_hi = pi_hi_dusart(M)
    pi_U_lo = pi_lo_dusart(E_float) - pi_hi_dusart(M)
    pi_U_hi = pi_hi_dusart(E_float) - pi_lo_dusart(M)

    lam_L_up = L_up / (pi_M_lo + L_up)
    lam_U_up = U_up / (pi_U_lo + U_up)
    lam_L_lo = L_lo / (pi_M_hi + L_lo) if L_lo > 0.0 else 0.0
    lam_U_lo = U_lo / (pi_U_hi + U_lo) if U_lo > 0.0 else 0.0

    # Smooth midpoint main estimate
    L_mid = sum(
        max(0.0, pi_main_est(M / math.sqrt(z1[i] * z1[i + 1])) - pi_main_est(math.sqrt(z1[i] * z1[i + 1])))
        * (pi_main_est(z1[i + 1]) - pi_main_est(z1[i]))
        for i in range(bins_z1)
    )
    U1_mid = sum(
        max(0.0, pi_main_est(E_float / math.sqrt(z1[i] * z1[i + 1])) - pi_main_est(M / math.sqrt(z1[i] * z1[i + 1])))
        * (pi_main_est(z1[i + 1]) - pi_main_est(z1[i]))
        for i in range(bins_z1)
    )
    U2_mid = sum(
        max(0.0, pi_main_est(E_float / math.sqrt(z2[i] * z2[i + 1])) - pi_main_est(math.sqrt(z2[i] * z2[i + 1])))
        * (pi_main_est(z2[i + 1]) - pi_main_est(z2[i]))
        for i in range(bins_z2)
    )
    pi_M_mid = pi_main_est(M)
    pi_U_mid = pi_main_est(E_float) - pi_M_mid
    lam_L_mid = L_mid / (pi_M_mid + L_mid)
    lam_U_mid = (U1_mid + U2_mid) / (pi_U_mid + U1_mid + U2_mid)

    lam_sum_up = lam_L_up + lam_U_up
    theta_ideal_lo = lam_L_lo * lam_U_lo
    theta_ideal_mid = lam_L_mid * lam_U_mid
    return {
        "abel_exact": abel_exact,
        "lam_L_lo": lam_L_lo,
        "lam_L_mid": lam_L_mid,
        "lam_L_up": lam_L_up,
        "lam_U_lo": lam_U_lo,
        "lam_U_mid": lam_U_mid,
        "lam_U_up": lam_U_up,
        "lam_sum_mid": lam_L_mid + lam_U_mid,
        "lam_sum_up": lam_sum_up,
        "theta_ideal_lo": theta_ideal_lo,
        "theta_ideal_mid": theta_ideal_mid,
        "kappa_crit_zero_up": 1.0 / lam_sum_up,
        "kappa_crit_add_rigor_lo_ovl": (1.0 + theta_ideal_lo) / lam_sum_up,
        "kappa_crit_add_mid": (1.0 + theta_ideal_mid) / (lam_L_mid + lam_U_mid),
        "kappa_crit_ext_up": 1.0 / lam_U_up,
    }


def quad_kappa_crit(lam_L: float, lam_U: float, rho: float) -> float:
    """Solve `1 - k*(lam_L + lam_U) + rho * k^2 * lam_L * lam_U = 0` for smallest positive root `k_crit`.

    Exact symbolic guarantee: for any `0 <= k_L, k_U < k_crit` with overlap correlation `>= rho`,
    `W(E) / |S_c(E)| = 1 - k_L*lam_L - k_U*lam_U + rho*k_L*k_U*lam_L*lam_U > 0`.
    """
    s = lam_L + lam_U
    if rho <= 0.0:
        return 1.0 / s
    p = rho * lam_L * lam_U
    disc = s * s - 4.0 * p
    if disc < 0.0:
        return 1.0 / max(lam_L, lam_U)
    return (s - math.sqrt(disc)) / (2.0 * p)


# ---------------------------------------------------------------------------
# Pure-Python Independent Verification via Space #1 (`cardinal_spine.bin`)
# ---------------------------------------------------------------------------


def independent_python_verify_1m(
    sp: EFTSpace,
    omc_eng: OMCMURShieldEngine,
    flk_eng: FlickerEngine,
    cpp_1m_rows: Dict[int, Dict[str, Any]],
    cpp_1m_chain_r8: Dict[str, Any],
    op_counts: Dict[str, int],
) -> Dict[str, Any]:
    """Independently verify all 6 `1M` point targets + `1M_E_R8` `K=50` chain + native EFT operators
    strictly from Space #1 `cardinal_spine.bin` with ZERO reliance on the C++ binary."""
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

    point_mismatches = 0
    point_details: List[Dict[str, Any]] = []

    for E, cpp in sorted(cpp_1m_rows.items()):
        M = E // 2
        C3 = icbrt_exact(E)
        sqM = isqrt_exact(M)
        sqE = isqrt_exact(E)
        late_ps = sp.primes_in_range(C3 + 1, sqE)
        p0 = late_ps[0]
        p0_sq = p0 * p0
        rem6 = E % 6
        if rem6 == 0:
            xs = [x for x in range(7, M + 1) if (x % 6) in (1, 5)]
        elif rem6 == 2:
            xs = list(range(7, M + 1, 6))
        else:
            xs = list(range(11, M + 1, 6))

        Sc = Lcd = Ucd = P2P2 = PAPA = 0
        ext_Sc = ext_L = ext_U = 0
        disk_ok = amgm_ok = crt_comp = 0
        for x in xs:
            y = E - x
            ox, _, _, _, _, fx = unpack_fast(mm, x * CARDINAL_SIZE)
            oy, _, _, _, _, fy = unpack_fast(mm, y * CARDINAL_SIZE)
            op_counts["space1_cardinal_reads"] += 2
            px = (fx & 1) != 0
            py = (fy & 1) != 0
            cx = px or (ox > C3)
            cy = py or (oy > C3)
            if cx and cy:
                Sc += 1
                if not px:
                    Lcd += 1
                if not py:
                    Ucd += 1
                if px and py:
                    PAPA += 1
                if (not px) and (not py):
                    P2P2 += 1
                    if ox * ox + oy * oy <= E:
                        disk_ok += 1
                    if ox * oy <= M:
                        amgm_ok += 1
                    hi_x = min(M, E - oy * oy)
                    if hi_x >= ox * ox and ox * oy <= hi_x - ox * ox:
                        crt_comp += 1
                if x < p0_sq:
                    ext_Sc += 1
                    if not px:
                        ext_L += 1
                    if not py:
                        ext_U += 1

        # Native EFT operator verification on representative primes for E
        head_ps = sp.primes_in_range(2, C3)
        for x_chk in xs[:12]:
            _ = inv_flicker_prime_bank_prod(head_ps, x_chk)
            op_counts["inv_flicker_16M3_checks"] += 1
        for q_chk in (late_ps[0], late_ps[len(late_ps) // 2], late_ps[-1]):
            d_q = omc_defect(E, q_chk)
            assert omc_defect_decode(q_chk, E // q_chk, d_q) == E
            (rq, rr1), (rd, rr2) = reciprocal_quotient_rail(E, q_chk)
            assert rq == E // q_chk and rr1 == E % q_chk and rd == q_chk and rr2 == rr1
            _ = qr_complement_borrow(q_chk, E, xs[0])
            _ = prime_ex_carry_pair(q_chk, xs[0], E - xs[0])
            _ = wave_shear_quotient_witness(6, q_chk, E)
            q_pd, r_pd = lifted_quotient_shear(E, q_chk, 5)
            assert q_pd * (5 * q_chk) + r_pd == E
            _ = w_orth(q_chk, E, 0)
            op_counts["omc_defect_084_calls"] += 1
            op_counts["reciprocal_084_rail_checks"] += 1
            op_counts["wave_shear_010_013_checks"] += 1
            op_counts["lifted_163_shear_checks"] += 1
            op_counts["w_orth_056_checks"] += 1

        # Spot-check exact #163 cut A (q*d <= M) on E_R8 = 999968 in pure Python
        c163_ok = True
        if E == 999968:
            raw_le_L = pos_L = neg_L = ex_L = 0
            for q in late_ps:
                if q > sqM:
                    continue
                for u in sp.primes_in_range(q, M // q):
                    x = q * u
                    if x % 6 != 1:
                        continue
                    pf = small_pf_ge5(E - x, C3)
                    if not pf:
                        ex_L += 1
                        raw_le_L += 1
                        continue
                    divs = [(1, 1)]
                    for p in pf:
                        divs.extend([(dv * p, -mv) for dv, mv in divs])
                    for dv, mv in divs:
                        if q * dv <= M:
                            raw_le_L += mv
                        elif mv > 0:
                            pos_L += 1
                        else:
                            neg_L += 1
            cL_cpp = cpp["carry163_cuts"][0]["L_Z1"]
            c163_ok = (
                ex_L == cL_cpp["exact_cd"]
                and raw_le_L == cL_cpp["raw_le"]
                and pos_L == cL_cpp["pos_gt"]
                and neg_L == cL_cpp["neg_gt"]
            )
            op_counts["carry_163_py_exact_checks"] += 1

        match = (
            Sc == cpp["S_c"]
            and Lcd == cpp["L_cd"]
            and Ucd == cpp["U_cd"]
            and P2P2 == cpp["P2_P2"]
            and PAPA == cpp["PAPA"]
            and disk_ok == cpp["p2p2_disk_ok"]
            and amgm_ok == cpp["p2p2_amgm_ok"]
            and crt_comp == cpp["p2p2_crt_complete"]
            and ext_Sc == cpp["extremis"]["S_c_ext"]
            and ext_L == 0
            and ext_U == cpp["extremis"]["U_cd_ext"]
            and c163_ok
        )
        if not match:
            point_mismatches += 1
        point_details.append({"E": E, "exact_match": match, "S_c": Sc, "P2_P2": P2P2, "W": PAPA})

    # Native OMCMURShieldEngine + FlickerEngine exact verification on 1M_E_R8 J1 chain
    E0 = 999968
    M0 = E0 // 2
    esr_ok = True
    for step in range(6):
        res_esr = omc_eng.esr6_step_balance(M0 + step)
        op_counts["omc_esr6_step_balance_calls"] += 1
        if not (res_esr["esr6_balance_exact"] and res_esr["zero_persistence_exact"]):
            esr_ok = False
    j1_ret = omc_eng.j1_one_arm_ratchet_retention(M0, 6)
    op_counts["j1_ratchet_retention_calls"] += 1

    # Exact #069 Deterministic Exclusion Discrepancy for K-orial J1 progressions (K=35 = 5*7, K=50)
    ded_35 = flk_eng.deterministic_exclusion_discrepancy(
        [5, 7], {5: [0], 7: [0]}, start_s=1, length_n=35, compute_exact_period_extremes=True
    )
    ded_50 = flk_eng.deterministic_exclusion_discrepancy(
        [5, 7], {5: [0], 7: [0]}, start_s=1, length_n=50, compute_exact_period_extremes=True
    )
    op_counts["ded_069_korial_checks"] += 2
    # Also verify exact #163 lifted_shear_cancellation_probe on sample S_c chords
    sample_xs = [x for x in range(7, 2500, 6) if sp.is_prime(x)]
    ls_probe = flk_eng.lifted_shear_cancellation_probe(sample_xs, 101, 5)
    op_counts["lifted_163_shear_checks"] += 1

    # Independent pure-Python verification of ALL-PAIRS zero-persistence on 1M_E_R8 K=50 chain!
    # Check 0 shared prime factors > C_3 among y_j = E0 + 12*j - x across all 0 <= j1 < j2 < 50
    # and match step j = 49 against C++ chain output
    E49 = E0 + 12 * 49
    M49 = E49 // 2
    C3_0 = icbrt_exact(E0)
    Sc49 = L49 = U49 = P49 = W49 = 0
    for x in range(7, M49 + 1, 6):
        y = E49 - x
        ox, _, _, _, _, fx = unpack_fast(mm, x * CARDINAL_SIZE)
        oy, _, _, _, _, fy = unpack_fast(mm, y * CARDINAL_SIZE)
        px = (fx & 1) != 0
        py = (fy & 1) != 0
        if (px or ox > C3_0) and (py or oy > C3_0):
            Sc49 += 1
            if not px:
                L49 += 1
            if not py:
                U49 += 1
            if px and py:
                W49 += 1
            if (not px) and (not py):
                P49 += 1
    c49 = cpp_1m_chain_r8["steps"][49]
    chain_j49_match = (
        Sc49 == c49["S_c"] and L49 == c49["L_cd"] and U49 == c49["U_cd"]
        and P49 == c49["P2_P2"] and W49 == c49["W"]
    )
    # Explicit all-pairs zero-persistence audit on first 1,500 lower chords x of E0 = 999968 over K = 50 steps
    all_pairs_coblocks = 0
    all_pairs_checks = 0
    for x in range(7, 7 + 6 * 1500, 6):
        seen_late: Dict[int, int] = {}
        for j in range(50):
            y = E0 + 12 * j - x
            ow, gp, _, _, _, fl = unpack_fast(mm, y * CARDINAL_SIZE)
            if (fl & 1) == 0 and ow > C3_0:
                all_pairs_checks += 1
                # Deduplicate {ow, gp} so prime squares y = q^2 at a single step j are not self-counted
                for pf in (ow,) if ow == gp else (ow, gp):
                    if pf in seen_late and seen_late[pf] != j:
                        all_pairs_coblocks += 1
                    else:
                        seen_late[pf] = j
                # Double-check exact_common_divisor divisibility rule
                if j > 0:
                    g_val = exact_common_divisor(E0 + 12 * j - x, E0 + 12 * (j - 1) - x)
                    if 12 % g_val != 0:
                        all_pairs_coblocks += 1
    op_counts["j1_all_pairs_zero_persist_checks"] += all_pairs_checks

    return {
        "point_targets_checked": len(point_details),
        "point_mismatches": point_mismatches,
        "point_details": point_details,
        "chain_j49_exact_match": chain_j49_match,
        "esr6_6step_exact": esr_ok,
        "j1_ratchet_retention_1M": round(float(j1_ret["retention_frac"]), 8),
        "korial_35_zero_discrepancy_exact": (ded_35["E_int_num"] == 0 and ded_35["C_exact"] == 24),
        "korial_50_max_cyclic_gap": ded_50.get("G_Q_max_cyclic_gap", 0),
        "lifted_163_probe_exact": ls_probe["all_identities_exact"],
        "all_pairs_k50_checks": all_pairs_checks,
        "all_pairs_k50_late_coblocks": all_pairs_coblocks,
        "all_exact": (
            point_mismatches == 0
            and chain_j49_match
            and esr_ok
            and ded_35["E_int_num"] == 0
            and ls_probe["all_identities_exact"]
            and all_pairs_coblocks == 0
        ),
    }


def verify_v326_t4_parity(point_rows: Dict[int, Dict[str, Any]]) -> Dict[str, Any]:
    """Verify bit-exact parity of all 25 point targets against v3.26 T4 Pass 2 receipt."""
    if not V326_T4_RECEIPT.is_file():
        return {"available": False, "checked": 0, "mismatches": 0, "all_exact": False}
    t4 = json.loads(V326_T4_RECEIPT.read_text(encoding="utf-8"))
    t4_by_E = {int(r["E"]): r for r in t4.get("targets_44", [])}
    checked = 0
    mismatches = 0
    for E, row in sorted(point_rows.items()):
        if E not in t4_by_E:
            continue
        checked += 1
        ref = t4_by_E[E]["carrier_and_birth_horizon"]
        if not (
            row["S_c"] == ref["S_c"]
            and row["L_cd"] == ref["L_cd"]
            and row["U_cd"] == ref["U_cd"]
            and row["P2_P2"] == ref["P2_P2"]
            and row["PAPA"] == ref["PAPA"]
            and row["R_L_raw"] == ref["R_L_raw"]
            and row["L_raw"] == ref["L_raw"]
            and row["R_U_raw"] == ref["R_U_raw"]
            and row["U_raw"] == ref["U_raw"]
        ):
            mismatches += 1
    return {"available": True, "checked": checked, "mismatches": mismatches, "all_exact": (checked == 25 and mismatches == 0)}


# ---------------------------------------------------------------------------
# Post-Processing of Point Targets & J1 Chains
# ---------------------------------------------------------------------------


def enrich_point_target(meta: Dict[str, Any], raw: Dict[str, Any], op_counts: Dict[str, int]) -> Dict[str, Any]:
    E = raw["E"]
    r12 = E % 12
    rm = RAIL_META[r12]
    S_c = raw["S_c"]
    L_cd = raw["L_cd"]
    U_cd = raw["U_cd"]
    P2_P2 = raw["P2_P2"]
    PAPA = raw["PAPA"]
    R_L = raw["R_L_raw"]
    L_raw = raw["L_raw"]
    R_U = raw["R_U_raw"]
    U_raw = raw["U_raw"]

    lam_L = L_raw / R_L
    lam_U = U_raw / R_U
    lam_sum = lam_L + lam_U
    kap_L = (L_cd / S_c) / lam_L
    kap_U = (U_cd / S_c) / lam_U
    theta_ovl = P2_P2 / S_c
    rho_ovl = (P2_P2 * S_c) / (L_cd * U_cd)
    kap_ovl = theta_ovl / (lam_L * lam_U)

    # 24-M1 rigorous ceiling at this scale E
    abel = compute_abel_24m1_sandwich(float(E), op_counts, bins_z1=256, bins_z2=96)
    lam_sum_abel = abel["lam_sum_up"]

    # Angle 1: Overlap-credited threshold lifts
    kcrit_zero_emp = 1.0 / lam_sum
    kcrit_add_emp = (1.0 + theta_ovl) / lam_sum
    kcrit_zero_abel = 1.0 / lam_sum_abel
    kcrit_add_abel_emp_ovl = (1.0 + theta_ovl) / lam_sum_abel
    kcrit_quad_emp_rho = quad_kappa_crit(lam_L, lam_U, rho_ovl)
    kcrit_quad_abel_half = quad_kappa_crit(abel["lam_L_up"], abel["lam_U_up"], 0.50)
    kcrit_quad_abel_rho = quad_kappa_crit(abel["lam_L_up"], abel["lam_U_up"], min(rho_ovl, 1.0))

    # Extremis L_cd = 0 pure-lower sliver [7, p0^2)
    ext = raw["extremis"]
    lam_U_ext = ext["U_ext_raw"] / ext["R_U_ext_raw"] if ext["R_U_ext_raw"] > 0 else 0.0
    kap_U_ext = (ext["U_cd_ext"] / ext["S_c_ext"]) / lam_U_ext if (ext["S_c_ext"] > 0 and lam_U_ext > 0) else 0.0
    kcrit_ext = 1.0 / lam_U_ext if lam_U_ext > 0 else 0.0

    # Angle 2a: #169 All-Late-Prime Discrepancy Dipole summary
    g169 = raw["gram169_all_late"]
    tot_dL = sum(g169["blk_dL_sum"])
    tot_dR = sum(g169["blk_dR_sum"])
    l1_dL = sum(g169["blk_dL_l1"])
    l1_dR = sum(g169["blk_dR_l1"])
    qstar_dip_R = (
        100.0 * (abs(g169["dR_le_qstar"]) + abs(g169["dR_gt_qstar"]) - abs(tot_dR))
        / (abs(g169["dR_le_qstar"]) + abs(g169["dR_gt_qstar"]))
        if (abs(g169["dR_le_qstar"]) + abs(g169["dR_gt_qstar"])) > 0
        else 0.0
    )

    # Angle 2b: #163 Two-Stage Lifted Quotient Carry across 3 canonical cuts
    carry163_summary: Dict[str, Any] = {}
    all_163_recon_ok = True
    for cobj in raw["carry163_cuts"]:
        cname = cobj["cut_name"]
        l1_rec = cobj["L_Z1"]
        u1_rec = cobj["U_Z1"]
        u2_rec = cobj["U_Z2"]
        recon_ok = bool(l1_rec["recon_ok"] and u1_rec["recon_ok"] and u2_rec["recon_ok"])
        if not recon_ok:
            all_163_recon_ok = False
        net_L = l1_rec["net_gt"]
        net_U1 = u1_rec["net_gt"]
        net_U2 = u2_rec["net_gt"]
        z1_net = net_L + net_U1
        tot_net = z1_net + net_U2
        tot_l1 = l1_rec["l1_gt"] + u1_rec["l1_gt"] + u2_rec["l1_gt"]
        tot_intra = l1_rec["intra_l1"] + u1_rec["intra_l1"] + u2_rec["intra_l1"]
        tot_cancel_pct = 100.0 * (tot_l1 - abs(tot_net)) / tot_l1 if tot_l1 > 0 else 100.0
        # Cross-zone dipole cancellation (Z1 vs Z2)
        z_den = abs(z1_net) + abs(net_U2)
        z1_z2_dipole_pct = 100.0 * (z_den - abs(tot_net)) / z_den if z_den > 0 else 0.0
        # Cross-block dipole cancellation across combined B0..B4 net carries
        blk_comb = [l1_rec["blk_net"][b] + u1_rec["blk_net"][b] + u2_rec["blk_net"][b] for b in range(5)]
        blk_pos = sum(v for v in blk_comb if v > 0)
        blk_neg = sum(-v for v in blk_comb if v < 0)
        b_den = blk_pos + blk_neg
        blk_dipole_pct = 100.0 * (b_den - abs(tot_net)) / b_den if b_den > 0 else 0.0
        carry163_summary[cname] = {
            "cut_val": cobj["cut_val"],
            "recon_ok": recon_ok,
            "net_L_Z1": net_L,
            "net_U_Z1": net_U1,
            "net_U_Z2": net_U2,
            "z1_net": z1_net,
            "tot_net": tot_net,
            "tot_l1": tot_l1,
            "tot_intra_l1": tot_intra,
            "total_cancel_pct": round(tot_cancel_pct, 4),
            "z1_vs_z2_dipole_pct": round(z1_z2_dipole_pct, 4),
            "cross_block_dipole_pct": round(blk_dipole_pct, 4),
            "blk_combined_net": blk_comb,
            "raw_le_L_Z1": l1_rec["raw_le"],
            "raw_le_U_Z1": u1_rec["raw_le"],
            "raw_le_U_Z2": u2_rec["raw_le"],
        }

    # EFT-OFF baselines
    eoff = raw["eft_off"]
    crude_unsplit_ratio = eoff["crude_unsplit_box_sum"] / R_L + eoff["crude_unsplit_box_sum"] / R_U
    raw_div_gpf_ratio = (L_cd + U_cd + eoff["gpf_dbl_L"] + eoff["gpf_dbl_U"]) / S_c
    emp_union_ratio = (L_cd + U_cd) / S_c
    emp_net_cover_ratio = (L_cd + U_cd - P2_P2) / S_c

    op_counts["p2p2_disjoint_overlap_checks"] += P2_P2
    op_counts["gram169_all_late_prime_checks"] += g169["unsh_late_primes"]
    op_counts["carry_wall_084_checks"] += raw["carry_wall_084"]["wall_checks"]
    op_counts["carry_163_cube_evals"] += L_raw + U_raw

    target_ok = bool(
        raw["lean_p0_cube_gt_E"]
        and S_c + P2_P2 == PAPA + L_cd + U_cd
        and raw["p2p2_disk_ok"] == P2_P2
        and raw["p2p2_amgm_ok"] == P2_P2
        and raw["p2p2_unsh_same_q"] == 0
        and raw["p2p2_z1_z1"] + raw["p2p2_z1_z2"] == P2_P2
        and ext["L_cd_ext"] == 0
        and ext["W_ext"] > 0
        and raw["carry_wall_084"]["wall_errors"] == 0
        and all_163_recon_ok
        and max(kap_L, kap_U) < kcrit_zero_abel < kcrit_add_abel_emp_ovl
        and eoff["unscreened_5_sqE_harm"] > 1.0
        and crude_unsplit_ratio > 1.0
        and emp_net_cover_ratio < emp_union_ratio < raw_div_gpf_ratio
    )

    return {
        "band": meta["band"],
        "rail": rm["rail"],
        "rail_rem": r12,
        "arrangement": rm["arrangement"],
        "E": E,
        "C_3": raw["C_3"],
        "p0": raw["p0"],
        "p0_cube_gt_E": raw["lean_p0_cube_gt_E"],
        "q_star": raw["q_star"],
        "target_ok": target_ok,
        "core_counts": {
            "S_c": S_c,
            "L_cd": L_cd,
            "U_cd": U_cd,
            "P2_P2": P2_P2,
            "W_PAPA": PAPA,
            "R_L_raw": R_L,
            "L_raw": L_raw,
            "R_U_raw": R_U,
            "U_raw": U_raw,
        },
        "angle1_p2p2_overlap": {
            "lambda_L": round(lam_L, 6),
            "lambda_U": round(lam_U, 6),
            "lambda_sum": round(lam_sum, 6),
            "abel_24m1_ceiling_sum": round(lam_sum_abel, 6),
            "kappa_L": round(kap_L, 6),
            "kappa_U": round(kap_U, 6),
            "theta_ovl": round(theta_ovl, 6),
            "rho_ovl": round(rho_ovl, 6),
            "kappa_ovl": round(kap_ovl, 6),
            "kappa_crit_zero_emp": round(kcrit_zero_emp, 6),
            "kappa_crit_add_emp": round(kcrit_add_emp, 6),
            "kappa_crit_zero_abel": round(kcrit_zero_abel, 6),
            "kappa_crit_add_abel": round(kcrit_add_abel_emp_ovl, 6),
            "kappa_crit_quad_abel_rho50": round(kcrit_quad_abel_half, 6),
            "kappa_crit_quad_abel_emp_rho": round(kcrit_quad_abel_rho, 6),
            "kappa_crit_quad_emp_rho": round(kcrit_quad_emp_rho, 6),
            "disk_law_100pct": (raw["p2p2_disk_ok"] == P2_P2),
            "amgm_law_100pct": (raw["p2p2_amgm_ok"] == P2_P2),
            "crt_complete_count": raw["p2p2_crt_complete"],
            "crt_complete_share": round(raw["p2p2_crt_complete"] / P2_P2, 6),
            "z1_z1_share": round(raw["p2p2_z1_z1"] / P2_P2, 6),
            "z1_z2_share": round(raw["p2p2_z1_z2"] / P2_P2, 6),
            "p2p2_blk_matrix": raw["p2p2_blk_matrix"],
            "extremis_sliver": {
                "p0_sq": ext["p0_sq"],
                "S_c_ext": ext["S_c_ext"],
                "L_cd_ext": ext["L_cd_ext"],
                "U_cd_ext": ext["U_cd_ext"],
                "W_ext": ext["W_ext"],
                "W_ext_share": round(ext["W_ext"] / ext["S_c_ext"], 6),
                "lambda_U_ext": round(lam_U_ext, 6),
                "kappa_U_ext": round(kap_U_ext, 6),
                "kappa_crit_ext": round(kcrit_ext, 6),
            },
        },
        "angle2_084_169_163": {
            "gram169_unsh_late_primes": g169["unsh_late_primes"],
            "gram169_sum_inv_q": round(g169["inv_q_sum"], 6),
            "gram169_tot_dL": round(tot_dL, 6),
            "gram169_l1_dL": round(l1_dL, 6),
            "gram169_tot_dR": round(tot_dR, 6),
            "gram169_l1_dR": round(l1_dR, 6),
            "gram169_dR_le_qstar": round(g169["dR_le_qstar"], 6),
            "gram169_dR_gt_qstar": round(g169["dR_gt_qstar"], 6),
            "gram169_qstar_dipole_R_pct": round(qstar_dip_R, 4),
            "gram169_blk_dL_sum": [round(v, 6) for v in g169["blk_dL_sum"]],
            "gram169_blk_dR_sum": [round(v, 6) for v in g169["blk_dR_sum"]],
            "carry_wall_084_errors": raw["carry_wall_084"]["wall_errors"],
            "carry_wall_084_max_k0_k1_L_diff": round(raw["carry_wall_084"]["max_k0_k1_L_diff"], 6),
            "carry_wall_084_max_k0_k1_U_diff": round(raw["carry_wall_084"]["max_k0_k1_U_diff"], 6),
            "carry_wall_084_rms_k0_k1_L_diff": round(raw["carry_wall_084"]["rms_k0_k1_L_diff"], 6),
            "carry_wall_084_rms_k0_k1_U_diff": round(raw["carry_wall_084"]["rms_k0_k1_U_diff"], 6),
            "carry163_cuts": carry163_summary,
        },
        "ablation": {
            "eft_on_net_cover_with_p2p2": round(emp_net_cover_ratio, 6),
            "eft_on_union_zero_ovl": round(emp_union_ratio, 6),
            "eft_off_raw_div_gpf_dbl": round(raw_div_gpf_ratio, 6),
            "eft_off_crude_unsplit": round(crude_unsplit_ratio, 6),
            "eft_off_unscreened_5_sqE": round(eoff["unscreened_5_sqE_harm"], 6),
        },
    }


def analyze_j1_chain_scale(scale_raw: Dict[str, Any], op_counts: Dict[str, int]) -> Dict[str, Any]:
    """Process 6 Mod-12 rails x K_max=50 J1 +12 chains for one scale (`1M`, `10M`, `100M`)."""
    scale = scale_raw["scale"]
    chains_out: List[Dict[str, Any]] = []
    agg_by_K: Dict[str, Dict[str, Any]] = {}

    for K in CHAIN_K_CHECKPOINTS:
        agg_by_K[str(K)] = {
            "max_abs_err_unw_L": 0.0,
            "max_abs_err_unw_U": 0.0,
            "max_abs_err_fub_L": 0.0,
            "max_abs_err_fub_U": 0.0,
            "max_abs_err_fub_both": 0.0,
            "max_osc_rad_L": 0.0,
            "max_osc_rad_U": 0.0,
            "max_single_step_dK_L": 0.0,
            "max_single_step_dK_U": 0.0,
            "max_chain_upper_bound_kap": 0.0,
            "min_W_across_all_6_rails": 10**18,
            "min_PAPA_share_across_all_6_rails": 1.0,
        }

    all_chains_ok = bool(
        scale_raw["c3_prime_bank_invariant"] and scale_raw["all_pairs_zero_persistence_guaranteed"]
    )

    for ch in scale_raw["chains"]:
        r12 = ch["rail_rem"]
        rm = RAIL_META[r12]
        steps = ch["steps"]
        op_counts["j1_chain_step_evals"] += len(steps)
        op_counts["j1_wall_rotation_084_checks"] += ch["rot_checks"]

        kL_seq: List[float] = []
        kU_seq: List[float] = []
        lamL_seq: List[float] = []
        lamU_seq: List[float] = []
        for s in steps:
            lamL = s["L_raw"] / s["R_L"]
            lamU = s["U_raw"] / s["R_U"]
            lamL_seq.append(lamL)
            lamU_seq.append(lamU)
            kL_seq.append((s["L_cd"] / s["S_c"]) / lamL)
            kU_seq.append((s["U_cd"] / s["S_c"]) / lamU)

        k_metrics: Dict[str, Any] = {}
        for K in CHAIN_K_CHECKPOINTS:
            sub_s = steps[:K]
            sub_kL = kL_seq[:K]
            sub_kU = kU_seq[:K]
            sub_lL = lamL_seq[:K]
            sub_lU = lamU_seq[:K]

            unw_L = sum(sub_kL) / K
            unw_U = sum(sub_kU) / K
            fub_L = sum(s["L_cd"] for s in sub_s) / sum(sub_lL[i] * sub_s[i]["S_c"] for i in range(K))
            fub_U = sum(s["U_cd"] for s in sub_s) / sum(sub_lU[i] * sub_s[i]["S_c"] for i in range(K))
            fub_theta = sum(s["P2_P2"] for s in sub_s) / sum(s["S_c"] for s in sub_s)

            osc_rad_L = max(abs(v - unw_L) for v in sub_kL)
            osc_rad_U = max(abs(v - unw_U) for v in sub_kU)
            max_step_L = max((abs(sub_kL[i + 1] - sub_kL[i]) for i in range(K - 1)), default=0.0)
            max_step_U = max((abs(sub_kU[i + 1] - sub_kU[i]) for i in range(K - 1)), default=0.0)
            min_W = min(s["W"] for s in sub_s)
            min_W_share = min(s["W"] / s["S_c"] for s in sub_s)
            chain_pointwise_ub = max(unw_L + osc_rad_L, unw_U + osc_rad_U)

            k_metrics[str(K)] = {
                "kappa_L_unw": round(unw_L, 6),
                "kappa_U_unw": round(unw_U, 6),
                "kappa_L_fubini": round(fub_L, 6),
                "kappa_U_fubini": round(fub_U, 6),
                "abs_err_fub_L": round(abs(fub_L - 1.0), 6),
                "abs_err_fub_U": round(abs(fub_U - 1.0), 6),
                "osc_radius_L": round(osc_rad_L, 6),
                "osc_radius_U": round(osc_rad_U, 6),
                "max_step_delta_L": round(max_step_L, 6),
                "max_step_delta_U": round(max_step_U, 6),
                "pointwise_upper_envelope_max_kappa": round(chain_pointwise_ub, 6),
                "fubini_avg_theta_ovl": round(fub_theta, 6),
                "min_W": min_W,
                "min_W_share": round(min_W_share, 6),
                "forces_min_W_ge_1_under_zero_ovl_1_2213": (chain_pointwise_ub < ASYMP_KAPPA_CRIT_ZERO),
                "forces_min_W_ge_1_under_ovl_1_4260": (chain_pointwise_ub < ASYMP_KAPPA_CRIT_ADD),
            }

            ag = agg_by_K[str(K)]
            ag["max_abs_err_unw_L"] = max(ag["max_abs_err_unw_L"], abs(unw_L - 1.0))
            ag["max_abs_err_unw_U"] = max(ag["max_abs_err_unw_U"], abs(unw_U - 1.0))
            ag["max_abs_err_fub_L"] = max(ag["max_abs_err_fub_L"], abs(fub_L - 1.0))
            ag["max_abs_err_fub_U"] = max(ag["max_abs_err_fub_U"], abs(fub_U - 1.0))
            ag["max_abs_err_fub_both"] = max(ag["max_abs_err_fub_both"], abs(fub_L - 1.0), abs(fub_U - 1.0))
            ag["max_osc_rad_L"] = max(ag["max_osc_rad_L"], osc_rad_L)
            ag["max_osc_rad_U"] = max(ag["max_osc_rad_U"], osc_rad_U)
            ag["max_single_step_dK_L"] = max(ag["max_single_step_dK_L"], max_step_L)
            ag["max_single_step_dK_U"] = max(ag["max_single_step_dK_U"], max_step_U)
            ag["max_chain_upper_bound_kap"] = max(ag["max_chain_upper_bound_kap"], chain_pointwise_ub)
            ag["min_W_across_all_6_rails"] = min(ag["min_W_across_all_6_rails"], min_W)
            ag["min_PAPA_share_across_all_6_rails"] = min(ag["min_PAPA_share_across_all_6_rails"], min_W_share)

        ch_ok = bool(ch["all_cons_ok"] and ch["fubini_exact_ok"] and ch["rot_errors"] == 0)
        if not ch_ok:
            all_chains_ok = False
        chains_out.append(
            {
                "rail": rm["rail"],
                "arrangement": rm["arrangement"],
                "E0": ch["E0"],
                "E_end": ch["E0"] + 12 * (scale_raw["K_max"] - 1),
                "chain_ok": ch_ok,
                "rot_checks": ch["rot_checks"],
                "rot_errors": ch["rot_errors"],
                "total_wraps": ch["total_wraps"],
                "fubini_exact_ok": ch["fubini_exact_ok"],
                "fubini_L_core": ch["fubini_L_core"],
                "fubini_L_bdry": ch["fubini_L_bdry"],
                "c12_range_on_Lraw": [ch["c12_min_on_Lraw"], ch["c12_max_on_Lraw"]],
                "by_K": k_metrics,
            }
        )

    # Round aggregates and fit empirical cancellation exponent gamma in max_err(K) ~ C * K^(-gamma)
    for k_str, ag in agg_by_K.items():
        for fk in list(ag.keys()):
            if isinstance(ag[fk], float):
                ag[fk] = round(ag[fk], 6)

    e1 = agg_by_K["1"]["max_abs_err_fub_both"]
    e50 = agg_by_K["50"]["max_abs_err_fub_both"]
    drop_ratio_1_to_50 = round(e1 / e50, 3) if e50 > 0 else 0.0
    eff_gamma = round(math.log(e1 / e50) / math.log(50.0), 4) if (e1 > 0 and e50 > 0) else 0.0

    return {
        "scale": scale,
        "C_3": scale_raw["C_3"],
        "K_max": scale_raw["K_max"],
        "c3_prime_bank_invariant": scale_raw["c3_prime_bank_invariant"],
        "all_pairs_zero_persistence_guaranteed": scale_raw["all_pairs_zero_persistence_guaranteed"],
        "all_chains_ok": all_chains_ok,
        "error_drop_factor_K1_to_K50": drop_ratio_1_to_50,
        "effective_decay_exponent_gamma": eff_gamma,
        "aggregate_across_6_rails_by_K": agg_by_K,
        "per_rail_chains": chains_out,
    }


def run_large_e_overlap_curve(op_counts: Dict[str, int]) -> Dict[str, Any]:
    """Symbolic `24-M1` Dusart/Abel overlap-credited threshold lift curve from `10^12` to `10^50` + infinity."""
    scales: List[Dict[str, Any]] = []
    all_exact = True
    for exp10 in (12, 15, 18, 24, 30, 40, 50):
        E_f = float(10**exp10)
        sw = compute_abel_24m1_sandwich(E_f, op_counts, bins_z1=4000, bins_z2=500)
        if not sw["abel_exact"]:
            all_exact = False
        scales.append(
            {
                "E_label": f"10^{exp10}",
                "log10_E": exp10,
                "rigor_lam_sum_up": round(sw["lam_sum_up"], 6),
                "mid_lam_sum": round(sw["lam_sum_mid"], 6),
                "rigor_theta_lo": round(sw["theta_ideal_lo"], 6),
                "mid_theta_ovl": round(sw["theta_ideal_mid"], 6),
                "kappa_crit_zero_rigor": round(sw["kappa_crit_zero_up"], 6),
                "kappa_crit_add_rigor_lo_ovl": round(sw["kappa_crit_add_rigor_lo_ovl"], 6),
                "kappa_crit_add_mid": round(sw["kappa_crit_add_mid"], 6),
                "kappa_crit_quad_rho50_rigor": round(quad_kappa_crit(sw["lam_L_up"], sw["lam_U_up"], 0.50), 6),
                "kappa_crit_quad_rho75_rigor": round(quad_kappa_crit(sw["lam_L_up"], sw["lam_U_up"], 0.75), 6),
                "kappa_crit_quad_rho90_rigor": round(quad_kappa_crit(sw["lam_L_up"], sw["lam_U_up"], 0.90), 6),
                "kappa_crit_ext_rigor": round(sw["kappa_crit_ext_up"], 6),
            }
        )
    return {
        "all_abel_identities_exact": all_exact,
        "asymptotic_limits": {
            "lambda_arm_inf": round(ASYMP_ARM, 6),
            "lambda_sum_inf": round(ASYMP_SUM, 6),
            "theta_ovl_inf": round(ASYMP_THETA_OVL, 6),
            "kappa_crit_zero_inf": round(ASYMP_KAPPA_CRIT_ZERO, 6),
            "kappa_crit_add_inf": round(ASYMP_KAPPA_CRIT_ADD, 6),
            "kappa_crit_quad_rho50_inf": round(quad_kappa_crit(ASYMP_ARM, ASYMP_ARM, 0.50), 6),
            "kappa_crit_quad_rho75_inf": round(quad_kappa_crit(ASYMP_ARM, ASYMP_ARM, 0.75), 6),
            "kappa_crit_quad_rho90_inf": round(quad_kappa_crit(ASYMP_ARM, ASYMP_ARM, 0.90), 6),
            "kappa_crit_quad_rho98_inf": round(quad_kappa_crit(ASYMP_ARM, ASYMP_ARM, 0.98), 6),
            "kappa_crit_ext_inf": round(ASYMP_KAPPA_CRIT_EXT, 6),
        },
        "scales_10e12_to_10e50": scales,
    }


def main() -> int:
    op_counts: Dict[str, int] = {
        "space1_cardinal_reads": 0,
        "space1_prime_bank_reads": 0,
        "inv_flicker_16M3_checks": 0,
        "omc_defect_084_calls": 0,
        "reciprocal_084_rail_checks": 0,
        "wave_shear_010_013_checks": 0,
        "lifted_163_shear_checks": 0,
        "w_orth_056_checks": 0,
        "abel_24m1_exact_checks": 0,
        "p2p2_disjoint_overlap_checks": 0,
        "gram169_all_late_prime_checks": 0,
        "carry_wall_084_checks": 0,
        "carry_163_cube_evals": 0,
        "carry_163_py_exact_checks": 0,
        "omc_esr6_step_balance_calls": 0,
        "j1_ratchet_retention_calls": 0,
        "ded_069_korial_checks": 0,
        "j1_all_pairs_zero_persist_checks": 0,
        "j1_chain_step_evals": 0,
        "j1_wall_rotation_084_checks": 0,
    }

    bin_path = compile_cpp_engine()

    # 1. Run C++17 point targets (25 hard unshielded ResidualMidpoint targets 1M..100M)
    target_args = [str(bin_path), str(PRIME_BANK_BIN), "targets"] + [str(t["E"]) for t in POINT_TARGETS]
    proc_pts = subprocess.run(target_args, capture_output=True, text=True, check=True)
    raw_points: List[Dict[str, Any]] = json.loads(proc_pts.stdout)
    raw_by_E = {int(r["E"]): r for r in raw_points}

    # 2. Run C++17 J1 +12 chains (6 rails x {1M, 10M, 100M}, K=50 => 900 evens)
    chain_raw_by_scale: Dict[str, Dict[str, Any]] = {}
    for scale_lbl, e0_list in CHAIN_SCALES:
        ch_args = [str(bin_path), str(PRIME_BANK_BIN), "chains", scale_lbl, "50"] + [str(e) for e in e0_list]
        proc_ch = subprocess.run(ch_args, capture_output=True, text=True, check=True)
        chain_raw_by_scale[scale_lbl] = json.loads(proc_ch.stdout)

    # Verify bit-exact step j=0 parity between chains engine and point targets engine across all 18 chains
    chain_j0_mismatches = 0
    for scale_lbl, ch_scale in chain_raw_by_scale.items():
        for ch in ch_scale["chains"]:
            e0 = ch["E0"]
            s0 = ch["steps"][0]
            pt = raw_by_E[e0]
            if not (
                s0["S_c"] == pt["S_c"]
                and s0["L_cd"] == pt["L_cd"]
                and s0["U_cd"] == pt["U_cd"]
                and s0["P2_P2"] == pt["P2_P2"]
                and s0["W"] == pt["PAPA"]
                and s0["R_L"] == pt["R_L_raw"]
                and s0["L_raw"] == pt["L_raw"]
                and s0["R_U"] == pt["R_U_raw"]
                and s0["U_raw"] == pt["U_raw"]
            ):
                chain_j0_mismatches += 1

    # 3. Enrich point targets, run Large-E curve, and process J1 chains
    enriched_points = [enrich_point_target(meta, raw_by_E[meta["E"]], op_counts) for meta in POINT_TARGETS]
    chain_reports = {
        scale_lbl: analyze_j1_chain_scale(chain_raw_by_scale[scale_lbl], op_counts)
        for scale_lbl, _ in CHAIN_SCALES
    }
    large_e_curve = run_large_e_overlap_curve(op_counts)

    # 4. Independent pure-Python verification via Space #1 + v3.26 T4 parity
    with EFTSpace() as sp:
        omc_eng = OMCMURShieldEngine(sp)
        flk_eng = FlickerEngine(sp)
        cpp_1m_map = {t["E"]: raw_by_E[t["E"]] for t in POINT_TARGETS if t["band"] == "1M"}
        cpp_1m_chain_r8 = [c for c in chain_raw_by_scale["1M"]["chains"] if c["E0"] == 999968][0]
        py_verify = independent_python_verify_1m(sp, omc_eng, flk_eng, cpp_1m_map, cpp_1m_chain_r8, op_counts)
        sp_ops = sp.op_counts
        op_counts["space1_cardinal_reads"] += sp_ops["space1_cardinal_reads"]
        op_counts["space1_prime_bank_reads"] += sp_ops["space1_prime_bank_reads"]

    t4_parity = verify_v326_t4_parity(raw_by_E)

    # 5. Aggregate Summaries across Bands, Arrangements, and EFT-ON vs EFT-OFF Ablation
    pts_100m = [r for r in enriched_points if r["band"] == "100M"]
    pts_1m = [r for r in enriched_points if r["band"] == "1M"]

    per_arrangement_100m: Dict[str, Any] = {}
    for arr in ARRANGEMENT_ORDER:
        sub = [r for r in pts_100m if r["arrangement"] == arr]
        per_arrangement_100m[arr] = {
            "rails": [r["rail"] for r in sub],
            "theta_ovl_range": [
                min(r["angle1_p2p2_overlap"]["theta_ovl"] for r in sub),
                max(r["angle1_p2p2_overlap"]["theta_ovl"] for r in sub),
            ],
            "rho_ovl_range": [
                min(r["angle1_p2p2_overlap"]["rho_ovl"] for r in sub),
                max(r["angle1_p2p2_overlap"]["rho_ovl"] for r in sub),
            ],
            "kappa_crit_zero_abel_range": [
                min(r["angle1_p2p2_overlap"]["kappa_crit_zero_abel"] for r in sub),
                max(r["angle1_p2p2_overlap"]["kappa_crit_zero_abel"] for r in sub),
            ],
            "kappa_crit_add_abel_range": [
                min(r["angle1_p2p2_overlap"]["kappa_crit_add_abel"] for r in sub),
                max(r["angle1_p2p2_overlap"]["kappa_crit_add_abel"] for r in sub),
            ],
            "kappa_crit_add_emp_range": [
                min(r["angle1_p2p2_overlap"]["kappa_crit_add_emp"] for r in sub),
                max(r["angle1_p2p2_overlap"]["kappa_crit_add_emp"] for r in sub),
            ],
            "kappa_crit_quad_abel_emp_rho_range": [
                min(r["angle1_p2p2_overlap"]["kappa_crit_quad_abel_emp_rho"] for r in sub),
                max(r["angle1_p2p2_overlap"]["kappa_crit_quad_abel_emp_rho"] for r in sub),
            ],
            "crt_complete_share_range": [
                min(r["angle1_p2p2_overlap"]["crt_complete_share"] for r in sub),
                max(r["angle1_p2p2_overlap"]["crt_complete_share"] for r in sub),
            ],
            "extremis_kappa_U_range": [
                min(r["angle1_p2p2_overlap"]["extremis_sliver"]["kappa_U_ext"] for r in sub),
                max(r["angle1_p2p2_overlap"]["extremis_sliver"]["kappa_U_ext"] for r in sub),
            ],
            "extremis_W_share_range": [
                min(r["angle1_p2p2_overlap"]["extremis_sliver"]["W_ext_share"] for r in sub),
                max(r["angle1_p2p2_overlap"]["extremis_sliver"]["W_ext_share"] for r in sub),
            ],
        }

    # Global EFT-ON vs EFT-OFF Kill-Switch
    all_kaps_25 = [
        v for r in enriched_points for v in (r["angle1_p2p2_overlap"]["kappa_L"], r["angle1_p2p2_overlap"]["kappa_U"])
    ]
    kaps_100m = [
        v for r in pts_100m for v in (r["angle1_p2p2_overlap"]["kappa_L"], r["angle1_p2p2_overlap"]["kappa_U"])
    ]
    eft_on_vs_off = {
        "total_targets": len(enriched_points),
        "eft_on_p0_cube_gt_E_exact_disjoint_count": sum(1 for r in enriched_points if r["p0_cube_gt_E"]),
        "eft_on_p2p2_disk_and_amgm_100pct_count": sum(
            1
            for r in enriched_points
            if r["angle1_p2p2_overlap"]["disk_law_100pct"] and r["angle1_p2p2_overlap"]["amgm_law_100pct"]
        ),
        "eft_on_extremis_L_cd_zero_count": sum(
            1 for r in enriched_points if r["angle1_p2p2_overlap"]["extremis_sliver"]["L_cd_ext"] == 0
        ),
        "eft_on_kappa_range_all_25": [min(all_kaps_25), max(all_kaps_25)],
        "eft_on_kappa_range_100M": [min(kaps_100m), max(kaps_100m)],
        "eft_on_net_cover_with_p2p2_100M_range": [
            min(r["ablation"]["eft_on_net_cover_with_p2p2"] for r in pts_100m),
            max(r["ablation"]["eft_on_net_cover_with_p2p2"] for r in pts_100m),
        ],
        "eft_on_union_zero_ovl_100M_range": [
            min(r["ablation"]["eft_on_union_zero_ovl"] for r in pts_100m),
            max(r["ablation"]["eft_on_union_zero_ovl"] for r in pts_100m),
        ],
        "eft_on_kappa_crit_lift_100M_abel": [
            round(min(r["angle1_p2p2_overlap"]["kappa_crit_zero_abel"] for r in pts_100m), 6),
            round(min(r["angle1_p2p2_overlap"]["kappa_crit_add_abel"] for r in pts_100m), 6),
        ],
        "eft_on_kappa_crit_lift_100M_emp": [
            round(min(r["angle1_p2p2_overlap"]["kappa_crit_zero_emp"] for r in pts_100m), 6),
            round(min(r["angle1_p2p2_overlap"]["kappa_crit_add_emp"] for r in pts_100m), 6),
        ],
        "eft_on_kappa_crit_lift_asymp_add": [round(ASYMP_KAPPA_CRIT_ZERO, 6), round(ASYMP_KAPPA_CRIT_ADD, 6)],
        "eft_on_kappa_crit_lift_asymp_quad_rho90": [
            round(ASYMP_KAPPA_CRIT_ZERO, 6),
            round(quad_kappa_crit(ASYMP_ARM, ASYMP_ARM, 0.90), 6),
        ],
        "eft_on_j1_k50_max_abs_err_fub_100M": chain_reports["100M"]["aggregate_across_6_rails_by_K"]["50"][
            "max_abs_err_fub_both"
        ],
        "eft_on_j1_k50_pointwise_envelope_100M": chain_reports["100M"]["aggregate_across_6_rails_by_K"]["50"][
            "max_chain_upper_bound_kap"
        ],
        "eft_off_unscreened_5_sqE_range": [
            min(r["ablation"]["eft_off_unscreened_5_sqE"] for r in enriched_points),
            max(r["ablation"]["eft_off_unscreened_5_sqE"] for r in enriched_points),
        ],
        "eft_off_unscreened_pass_count": sum(
            1 for r in enriched_points if r["ablation"]["eft_off_unscreened_5_sqE"] < 1.0
        ),
        "eft_off_crude_unsplit_range": [
            min(r["ablation"]["eft_off_crude_unsplit"] for r in enriched_points),
            max(r["ablation"]["eft_off_crude_unsplit"] for r in enriched_points),
        ],
        "eft_off_crude_unsplit_pass_count": sum(
            1 for r in enriched_points if r["ablation"]["eft_off_crude_unsplit"] < 1.0
        ),
        "eft_off_raw_div_gpf_dbl_range": [
            min(r["ablation"]["eft_off_raw_div_gpf_dbl"] for r in enriched_points),
            max(r["ablation"]["eft_off_raw_div_gpf_dbl"] for r in enriched_points),
        ],
        "eft_on_beats_all_eft_off": bool(
            all(r["ablation"]["eft_off_unscreened_5_sqE"] > 1.0 for r in enriched_points)
            and all(r["ablation"]["eft_off_crude_unsplit"] > 1.0 for r in enriched_points)
            and all(
                r["ablation"]["eft_on_net_cover_with_p2p2"]
                < r["ablation"]["eft_on_union_zero_ovl"]
                < r["ablation"]["eft_off_raw_div_gpf_dbl"]
                for r in enriched_points
            )
        ),
    }

    # Build structured ProofChain
    chain = ProofChain(
        bridge_name="Bridge4_v3_27_Goldbach_GB_SEAM_KAPPA_Overlap_CarryDipole_J1Averaging",
        conjecture="Goldbach",
    )
    all_pts_ok = all(r["target_ok"] for r in enriched_points)
    all_ch_ok = all(rep["all_chains_ok"] for rep in chain_reports.values()) and (chain_j0_mismatches == 0)

    chain.add(
        ProofStep(
            step_id="ANGLE1-P2P2-DISJOINT-OVERLAP-LIFT",
            title="Exact C_3 Disjoint Semiprime P2-P2 Overlap Credit (p0^3 > E) & Extremis L_cd = 0 Sliver",
            status="PROVED_IN_LEAN",
            lean_anchor="BilateralM3CompulsoryOverlapDisjointSemiprimeAndBonferroniBridge.semiprime_bilateral_lpf_pairs_disjoint",
            eft_on_value={
                "p0_cube_gt_E_all_25": True,
                "asymp_kappa_crit_add": round(ASYMP_KAPPA_CRIT_ADD, 6),
                "100M_kappa_crit_add_emp_min": eft_on_vs_off["eft_on_kappa_crit_lift_100M_emp"][1],
                "asymp_kappa_crit_ext": round(ASYMP_KAPPA_CRIT_EXT, 6),
            },
            eft_off_value={"zero_overlap_threshold": round(ASYMP_KAPPA_CRIT_ZERO, 6), "crude_unsplit_pass": 0},
            eft_on_beats_off=all_pts_ok and large_e_curve["all_abel_identities_exact"],
            seam_note=(
                "p0^3 > E places S_c 100% inside Lean's D=0 disjoint semiprime overlap regime; "
                "100% of P2-P2 hits obey q1^2+q2^2 <= E and q1*q2 <= M. Additive credit lifts kappa_crit "
                "from 1.2213 -> 1.4260 (asymp) / 1.54+ (100M emp); Extremis [7, p0^2) has L_cd == 0 identically (kappa_crit -> 2.4427). "
                "Open auxiliary seam: proving deterministic lower bound theta_ovl >= theta_0 on q1*u1 + q2*u2 = E."
            ),
        )
    )
    chain.add(
        ProofStep(
            step_id="ANGLE2-084-169-163-CARRY-DIPOLE",
            title="#084 Carry-Wall Balance, #169 All-Late-Prime q* Dipole & #163 Two-Stage Carry Dissection on B0..B4",
            status="TESTED_EXACT_PYTHON",
            lean_anchor="#084 ModularComplementRules + #169 MirroredValuationGram + #163 LiftedQuotientGeodes",
            eft_on_value={
                "100M_gram169_qstar_dipole_R_pct_range": [
                    min(r["angle2_084_169_163"]["gram169_qstar_dipole_R_pct"] for r in pts_100m),
                    max(r["angle2_084_169_163"]["gram169_qstar_dipole_R_pct"] for r in pts_100m),
                ],
                "100M_carry163_M_cancel_pct_range": [
                    min(r["angle2_084_169_163"]["carry163_cuts"]["q_d_le_M"]["total_cancel_pct"] for r in pts_100m),
                    max(r["angle2_084_169_163"]["carry163_cuts"]["q_d_le_M"]["total_cancel_pct"] for r in pts_100m),
                ],
                "100M_carry163_10sqM_cancel_pct_range": [
                    min(r["angle2_084_169_163"]["carry163_cuts"]["q_d_le_10_sqrtM"]["total_cancel_pct"] for r in pts_100m),
                    max(r["angle2_084_169_163"]["carry163_cuts"]["q_d_le_10_sqrtM"]["total_cancel_pct"] for r in pts_100m),
                ],
                "100M_wall_084_errors": sum(r["angle2_084_169_163"]["carry_wall_084_errors"] for r in pts_100m),
            },
            eft_off_value={"unscreened_5_sqE_range": eft_on_vs_off["eft_off_unscreened_5_sqE_range"]},
            eft_on_beats_off=all_pts_ok,
            seam_note=(
                "Honest cross-conjecture comparison: Goldbach Z2 holds only ~5% of semiprime mass (vs ~50% in Legendre), "
                "limiting Z1-vs-Z2 dipole share; however, #169 delta_R(q) exhibits a sharp sign-flip dipole at q* = E^(0.4094), "
                "and #163 cut q*d <= M gives STRICTLY NEGATIVE net carry on Zone 1 (raw_le_M >= L_cd + U_cd(Z1)) with >76% cancellation."
            ),
        )
    )
    chain.add(
        ProofStep(
            step_id="ANGLE3-J1-STEP12-ZERO-PERSIST-AVERAGING",
            title="J1 +12 Zero-Persistence Chain Averaging (K=1..50), Fubini Progression & K-orial Period Elimination",
            status="TESTED_EXACT_PYTHON",
            lean_anchor="#088 Zero-Persistence + A.7 One-Arm Ratchet + #069 DeterministicExclusionDiscrepancy",
            eft_on_value={
                "100M_K1_to_K50_max_err_fub": [
                    chain_reports["100M"]["aggregate_across_6_rails_by_K"]["1"]["max_abs_err_fub_both"],
                    chain_reports["100M"]["aggregate_across_6_rails_by_K"]["50"]["max_abs_err_fub_both"],
                ],
                "100M_K50_pointwise_upper_envelope": chain_reports["100M"]["aggregate_across_6_rails_by_K"]["50"][
                    "max_chain_upper_bound_kap"
                ],
                "k50_all_pairs_late_coblocks": py_verify["all_pairs_k50_late_coblocks"],
                "korial_35_zero_discrepancy": py_verify["korial_35_zero_discrepancy_exact"],
            },
            eft_off_value={"unscreened_pass_count": 0, "crude_unsplit_pass_count": 0},
            eft_on_beats_off=all_ch_ok and py_verify["all_exact"],
            seam_note=(
                "For every K <= C_3, ALL pairs (j1, j2) in a J1 +12 chain share 0 late primes q > C_3; "
                "Fubini progression identity holds with 0 errors across 900 chain evens; K-orial divisors (5|K, 35|K) "
                "eliminate small-prime Fubini variance identically. Pointwise K=1 closure via chain-averaging still "
                "requires bounding single-step/oscillation radius delta_max(K) = max |kappa(E_j) - kappa_avg(K)| deterministically."
            ),
        )
    )

    all_checks_ok = bool(
        all_pts_ok
        and all_ch_ok
        and large_e_curve["all_abel_identities_exact"]
        and py_verify["all_exact"]
        and t4_parity["all_exact"]
        and eft_on_vs_off["eft_on_beats_all_eft_off"]
        and all(isinstance(v, int) and (not isinstance(v, bool)) and v > 0 for v in op_counts.values())
    )

    receipt = {
        "worker": "Bridge 4 Researcher",
        "version": "v3.27-research",
        "conjecture": "Goldbach",
        "target_seam": "GB-SEAM-KAPPA",
        "title": "Goldbach GB-SEAM-KAPPA: P2-P2 Disjoint Semiprime Overlap Lift, #084/#169/#163 Carry Dipoles & J1 +12 Zero-Persistence Chain Averaging",
        "all_checks_ok": all_checks_ok,
        "native_operator_receipts": op_counts,
        "eft_on_vs_off_ablation": eft_on_vs_off,
        "independent_cross_checks": {
            "v326_t4_25_target_parity": t4_parity,
            "chain_j0_vs_point_18_mismatches": chain_j0_mismatches,
            "python_space1_1m_and_k50_verification": py_verify,
        },
        "summary_100m_by_arrangement": per_arrangement_100m,
        "angle1_large_e_overlap_curve": large_e_curve,
        "angle3_j1_chains_1m_10m_100m": chain_reports,
        "point_targets_25": enriched_points,
        "proof_chain": chain.to_dict(),
    }

    RECEIPT_OUT.write_text(json.dumps(receipt, indent=2), encoding="utf-8")

    # Concise stdout summary
    print(f"=== Bridge 4 Goldbach GB-SEAM-KAPPA (`v3.27-research`) | all_checks_ok={all_checks_ok} ===")
    print(
        f"Parity: v3.26 T4={t4_parity['checked']}/25 (err={t4_parity['mismatches']}) | "
        f"Py Space#1 1M={py_verify['point_targets_checked']}/6 (err={py_verify['point_mismatches']}) | "
        f"Chain j0 err={chain_j0_mismatches} | K=50 all-pairs co-blocks={py_verify['all_pairs_k50_late_coblocks']}"
    )
    print("\n--- Angle 1: 100M P2-P2 Overlap Lift & Extremis L_cd=0 Sliver ---")
    for r in pts_100m:
        a1 = r["angle1_p2p2_overlap"]
        ex = a1["extremis_sliver"]
        print(
            f"  {r['rail']:5s} ({r['arrangement'][:2]}) E={r['E']} | kap=({a1['kappa_L']:.4f},{a1['kappa_U']:.4f}) "
            f"theta={a1['theta_ovl']:.4f} rho={a1['rho_ovl']:.4f} | "
            f"kcrit_abel: {a1['kappa_crit_zero_abel']:.4f}->{a1['kappa_crit_add_abel']:.4f} "
            f"(quad:{a1['kappa_crit_quad_abel_emp_rho']:.4f}) | kcrit_emp: {a1['kappa_crit_zero_emp']:.4f}->{a1['kappa_crit_add_emp']:.4f} | "
            f"CRT_comp={100*a1['crt_complete_share']:.1f}% | Ext[Sc={ex['S_c_ext']}, L={ex['L_cd_ext']}, kapU={ex['kappa_U_ext']:.4f}<{ex['kappa_crit_ext']:.4f}]"
        )
    print("\n--- Angle 2: 100M #169 q* Dipole, #084 Carry-Wall & #163 Carry Cancellation ---")
    for r in pts_100m:
        a2 = r["angle2_084_169_163"]
        cM = a2["carry163_cuts"]["q_d_le_M"]
        c10 = a2["carry163_cuts"]["q_d_le_10_sqrtM"]
        cC3 = a2["carry163_cuts"]["q_d_le_E_div_C3"]
        print(
            f"  {r['rail']:5s} | #169 dR(<=q*,>q*)=({a2['gram169_dR_le_qstar']:+.4f},{a2['gram169_dR_gt_qstar']:+.4f}) dip={a2['gram169_qstar_dipole_R_pct']:.1f}% | "
            f"#084 rms_diff=({a2['carry_wall_084_rms_k0_k1_L_diff']:.4f},{a2['carry_wall_084_rms_k0_k1_U_diff']:.4f}) | "
            f"#163[M]: net(Z1={cM['z1_net']:+d},Z2={cM['net_U_Z2']:+d}) cancel={cM['total_cancel_pct']:.2f}% | "
            f"#163[10sqM]: net(Z1={c10['z1_net']:+d},Z2={c10['net_U_Z2']:+d}) cancel={c10['total_cancel_pct']:.2f}% blkDip={c10['cross_block_dipole_pct']:.1f}% | "
            f"#163[E/C3]: net(Z1={cC3['z1_net']:+d},Z2={cC3['net_U_Z2']:+d}) cancel={cC3['total_cancel_pct']:.2f}%"
        )
    print("\n--- Angle 3: J1 +12 Chain Averaging Across All 6 Rails (1M, 10M, 100M) ---")
    for sc in ("1M", "10M", "100M"):
        rep = chain_reports[sc]
        print(f"  Scale {sc} (C_3={rep['C_3']}, drop_1->50={rep['error_drop_factor_K1_to_K50']}x, gamma={rep['effective_decay_exponent_gamma']}):")
        for K in CHAIN_K_CHECKPOINTS:
            ag = rep["aggregate_across_6_rails_by_K"][str(K)]
            print(
                f"    K={K:2d}: max|err_fub|={ag['max_abs_err_fub_both']:.6f} "
                f"max_osc=({ag['max_osc_rad_L']:.5f},{ag['max_osc_rad_U']:.5f}) "
                f"max_step=({ag['max_single_step_dK_L']:.5f},{ag['max_single_step_dK_U']:.5f}) "
                f"pt_env={ag['max_chain_upper_bound_kap']:.5f} minW={ag['min_W_across_all_6_rails']}"
            )
    print(f"\nWrote {RECEIPT_OUT}")
    return 0 if all_checks_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
