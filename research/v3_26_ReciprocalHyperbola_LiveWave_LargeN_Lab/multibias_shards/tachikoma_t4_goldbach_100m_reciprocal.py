#!/usr/bin/env python3
"""Tachikoma T4 (Pass 2) for ExactFlickerTheorem v3.26-research:
Goldbach 6-Rail Reciprocal Birth-Horizon & `#084` Borrow-Carry Multi-Bias Shard (1M .. 100M).

Independent Goldbach 3-MUR / 6-Rail reciprocal-line verifier across 2 consecutive +
1 non-consecutive unshielded ResidualMidpoint bands (avoiding all small odd primes 5..47,
covering ALL 6 Mod-12 rails E_R0, E_R6, E_R2, E_R10, E_R4, E_R8 = 3 MUR arrangements A1, A2, A3):
  - Consecutive Shard G1 (1M .. 5M): 6 rails at ~1M (Bridge 3 parity), ~2.5M (fresh), ~5M (Bridge 3 parity)
  - Consecutive Shard G2 (5M .. 10M): 6 rails at ~7.5M (fresh), ~10M incl. 2^23 = 8,388,608 on E_R8
    (Bridge 3 parity) + fresh ~10M E_R8
  - Non-Consecutive Shard G3 (50M .. 100M): 6 maximally unshielded rails at ~50M, pure dyadic
    2^26 = 67,108,864 on E_R4, and 6 maximally unshielded rails at ~100M (ZERO odd divisors <= sqrt(E)!)

Pass 2 Native EFT Upgrades (Hall Monitor HM2 Review):
  - Upgrade 1 (Per-Block `B0..B4` Seam Coupling + `24-M1` Dusart/Abel Ceiling + 3 Pass-1 Invariants):
      * Exact per-block `kappa_L^(b), kappa_U^(b) < 1.221348` across `B0..B4` with exact rational
        weighted reconstruction `sum_b (kappa_L^(b)*lambda_L^(b) + kappa_U^(b)*lambda_U^(b)) == (L_cd+U_cd)/|S_c|`.
      * Rigorous `24-M1` discrete Abel-summation + piecewise Dusart (2010) unconditional ceiling
        (verified with `0` mismatches against Space #1 `pi(x)`) checked on all `44 + 2` targets.
      * Exact 3-channel split of `p2p2_shld_cofactor_collisions` into `(q_1 = q_2)`, `(u_1 = q_2)`
        [Zone-2 cross-arm GPF=LPF], and `(u_1 = u_2)` [shared GPF].
      * Exact quadratic-character EFT predictor `P_sq(E) = prod_{5 <= p <= C_3, p nmid E} (1 - (1+(E/p))/(p-1))`
        explaining the `2.5x` `100M` `SQ-A` swing across `R1`-bearing rails.
      * Tight maximally unshielded same-rail (`E_R8`) sawtooth bracket straddling `463^3 = 99,252,847`
        (`99,252,836` vs `99,252,896`), measuring exact `Delta lambda_463` and certifying the pre-cube
        sawtooth peak sits strictly below the `24-M1` Dusart/Abel ceiling.
  - Upgrade 2 (True Dynamic `#084` `J1` `E -> E + 12` Same-Rail Stepping & `#088` Zero-Persistence Audit):
      * Replaces fixed-`E` `z = 12` carry associativity with genuine paired same-rail transitions
        `(E, E + 12)` across all 6 Mod-12 rails at `100M` + 1 `1M` parity pair (`999,968 -> 999,980`)
        cross-checked against `OMCMURShieldEngine.esr6_step_balance` & `j1_one_arm_ratchet_retention`.
      * Verifies dynamic `#084` carry-wall & defect rotation `r_q(E+12) = (r_q(E) + 12) mod q`,
        two-target chord carry-jump transport `k0(q,x,y2) - k0(q,x,y1) == qrAddCarry(q,E1,12) - qrAddCarry(q,y1,12)`,
        exact `#088`/A.10 late-owner zero-persistence (`0` late primes `q > 3` co-blocking both `E-x` and `E+12-x`),
        and exact `S_c` / `PA-PA` transfer balance `Delta W = (Rel - Blk) + (Ent_W - Ext_W)`.

Architecture (100% NFF-LAW-2c clean & zero Eratosthenes sieve):
  - Pure Python 3 stdlib + `eft_kernel_lib` + external exact-integer C++17 helper compiled strictly
    outside `.git` at `/home/nothideokuze/NewMagik/EFT_Precomputed_Space/bin/t4_goldbach_reciprocal`.
"""
from __future__ import annotations

import bisect
import json
import math
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Sequence, Tuple

SCRIPT_DIR = Path(__file__).resolve().parent
LAB_DIR = SCRIPT_DIR.parent
EFT_ROOT = LAB_DIR.parent.parent
PYTHON_LIB_DIR = EFT_ROOT / "Python"
if str(PYTHON_LIB_DIR) not in sys.path:
    sys.path.insert(0, str(PYTHON_LIB_DIR))

from eft_kernel_lib.engines.inverse_flicker_wave import (  # noqa: E402
    discrete_abel_summation_by_parts,
    inv_flicker_prime_bank_prod,
    inv_flicker_z,
)
from eft_kernel_lib.engines.omc_mur_shield import OMCMURShieldEngine  # noqa: E402
from eft_kernel_lib.ref.space_access import (  # noqa: E402
    EFTSpace,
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
    mod_pow_iter,
)

SPACE_DIR = Path("/home/nothideokuze/NewMagik/EFT_Precomputed_Space")
HELPER_BIN = SPACE_DIR / "bin" / "t4_goldbach_reciprocal"
PRIME_BANK_BIN = SPACE_DIR / "space1_coordinate_grid" / "prime_bank.bin"
BRIDGE3_RECEIPT = LAB_DIR / "receipt_bridge_3_goldbach_reciprocal.json"
RECEIPT_OUT = SCRIPT_DIR / "receipt_t4_goldbach_100m_reciprocal.json"

ASYMPTOTIC_LAMBDA_SUM = (2.0 * math.log(2.0)) / (1.0 + math.log(2.0))  # 0.81876871...
ASYMPTOTIC_KAPPA_CRIT = (1.0 + math.log(2.0)) / (2.0 * math.log(2.0))  # 1.2213461...

RAIL_META: Dict[int, Dict[str, Any]] = {
    0: {
        "rail": "E_R0",
        "arrangement": "A1_Threeven_DoubleChannel",
        "lanes": [(1, 11), (5, 7)],
        "has_zero_sq_lane": True,
        "has_r1_lane": True,
        "immune_x_res12": [5, 7],
    },
    6: {
        "rail": "E_R6",
        "arrangement": "A1_Threeven_DoubleChannel",
        "lanes": [(1, 5), (7, 11)],
        "has_zero_sq_lane": True,
        "has_r1_lane": True,
        "immune_x_res12": [7, 11],
    },
    2: {
        "rail": "E_R2",
        "arrangement": "A2_Pure_HomoRail",
        "lanes": [(1, 1), (7, 7)],
        "has_zero_sq_lane": True,
        "has_r1_lane": True,
        "immune_x_res12": [7],
    },
    10: {
        "rail": "E_R10",
        "arrangement": "A2_Pure_HomoRail",
        "lanes": [(5, 5), (11, 11)],
        "has_zero_sq_lane": True,
        "has_r1_lane": False,
        "immune_x_res12": [5, 11],
    },
    4: {
        "rail": "E_R4",
        "arrangement": "A3_Locked_SingleCrossRail",
        "lanes": [(5, 11)],
        "has_zero_sq_lane": True,
        "has_r1_lane": False,
        "immune_x_res12": [5, 11],
    },
    8: {
        "rail": "E_R8",
        "arrangement": "A3_Locked_SingleCrossRail",
        "lanes": [(1, 7)],
        "has_zero_sq_lane": False,
        "has_r1_lane": True,
        "immune_x_res12": [],
    },
}

# 44 Multi-Bias Targets across 3 Shards (G1: 1M..5M, G2: 5M..10M, G3: 50M..100M)
MULTI_BIAS_TARGETS: List[Dict[str, Any]] = [
    # --- Shard G1: Consecutive [~1M .. 5M] ---
    {"shard": "G1_1M_to_5M", "band": "1M_parity", "parity_b3": True, "E": 999996},
    {"shard": "G1_1M_to_5M", "band": "1M_parity", "parity_b3": True, "E": 999954},
    {"shard": "G1_1M_to_5M", "band": "1M_parity", "parity_b3": True, "E": 999926},
    {"shard": "G1_1M_to_5M", "band": "1M_parity", "parity_b3": True, "E": 999898},
    {"shard": "G1_1M_to_5M", "band": "1M_parity", "parity_b3": True, "E": 999976},
    {"shard": "G1_1M_to_5M", "band": "1M_parity", "parity_b3": True, "E": 999968},
    {"shard": "G1_1M_to_5M", "band": "2.5M_fresh", "parity_b3": False, "E": 2499996},
    {"shard": "G1_1M_to_5M", "band": "2.5M_fresh", "parity_b3": False, "E": 2499954},
    {"shard": "G1_1M_to_5M", "band": "2.5M_fresh", "parity_b3": False, "E": 2499998},
    {"shard": "G1_1M_to_5M", "band": "2.5M_fresh", "parity_b3": False, "E": 2499886},
    {"shard": "G1_1M_to_5M", "band": "2.5M_fresh", "parity_b3": False, "E": 2499988},
    {"shard": "G1_1M_to_5M", "band": "2.5M_fresh", "parity_b3": False, "E": 2499968},
    {"shard": "G1_1M_to_5M", "band": "5M_parity", "parity_b3": True, "E": 4999992},
    {"shard": "G1_1M_to_5M", "band": "5M_parity", "parity_b3": True, "E": 4999998},
    {"shard": "G1_1M_to_5M", "band": "5M_parity", "parity_b3": True, "E": 4999922},
    {"shard": "G1_1M_to_5M", "band": "5M_parity", "parity_b3": True, "E": 4999942},
    {"shard": "G1_1M_to_5M", "band": "5M_parity", "parity_b3": True, "E": 4999996},
    {"shard": "G1_1M_to_5M", "band": "5M_parity", "parity_b3": True, "E": 4999976},
    # --- Shard G2: Consecutive [5M .. 10M] ---
    {"shard": "G2_5M_to_10M", "band": "7.5M_fresh", "parity_b3": False, "E": 7499988},
    {"shard": "G2_5M_to_10M", "band": "7.5M_fresh", "parity_b3": False, "E": 7499994},
    {"shard": "G2_5M_to_10M", "band": "7.5M_fresh", "parity_b3": False, "E": 7499942},
    {"shard": "G2_5M_to_10M", "band": "7.5M_fresh", "parity_b3": False, "E": 7499938},
    {"shard": "G2_5M_to_10M", "band": "7.5M_fresh", "parity_b3": False, "E": 7499848},
    {"shard": "G2_5M_to_10M", "band": "7.5M_fresh", "parity_b3": False, "E": 7499972},
    {"shard": "G2_5M_to_10M", "band": "10M_parity", "parity_b3": True, "E": 9999984},
    {"shard": "G2_5M_to_10M", "band": "10M_parity", "parity_b3": True, "E": 9999942},
    {"shard": "G2_5M_to_10M", "band": "10M_parity", "parity_b3": True, "E": 9999854},
    {"shard": "G2_5M_to_10M", "band": "10M_parity", "parity_b3": True, "E": 9999958},
    {"shard": "G2_5M_to_10M", "band": "10M_parity", "parity_b3": True, "E": 9999952},
    {"shard": "G2_5M_to_10M", "band": "10M_parity", "parity_b3": True, "E": 8388608},  # 2^23 on E_R8
    {"shard": "G2_5M_to_10M", "band": "10M_fresh_R8", "parity_b3": False, "E": 9999992},
    # --- Shard G3: Non-Consecutive [50M .. 100M] ---
    {"shard": "G3_50M_to_100M", "band": "50M_hard", "parity_b3": False, "E": 49999932},
    {"shard": "G3_50M_to_100M", "band": "50M_hard", "parity_b3": False, "E": 49999974},
    {"shard": "G3_50M_to_100M", "band": "50M_hard", "parity_b3": False, "E": 49999946},
    {"shard": "G3_50M_to_100M", "band": "50M_hard", "parity_b3": False, "E": 49999966},
    {"shard": "G3_50M_to_100M", "band": "50M_hard", "parity_b3": False, "E": 49999996},
    {"shard": "G3_50M_to_100M", "band": "50M_hard", "parity_b3": False, "E": 49999952},
    {"shard": "G3_50M_to_100M", "band": "67M_dyadic", "parity_b3": False, "E": 67108864},  # 2^26 on E_R4
    {"shard": "G3_50M_to_100M", "band": "100M_hard", "parity_b3": False, "E": 99999948},
    {"shard": "G3_50M_to_100M", "band": "100M_hard", "parity_b3": False, "E": 99999954},
    {"shard": "G3_50M_to_100M", "band": "100M_hard", "parity_b3": False, "E": 99999842},
    {"shard": "G3_50M_to_100M", "band": "100M_hard", "parity_b3": False, "E": 99999982},
    {"shard": "G3_50M_to_100M", "band": "100M_hard", "parity_b3": False, "E": 99999904},
    {"shard": "G3_50M_to_100M", "band": "100M_hard", "parity_b3": False, "E": 99999992},
]

# Pass 2 Upgrade 1: Tight maximally unshielded same-rail (E_R8) sawtooth bracket straddling 463^3 = 99,252,847
SAWTOOTH_463_CUBE = 463 ** 3  # 99,252,847
SAWTOOTH_BRACKET_ES: Tuple[int, int] = (99252836, 99252896)  # (-11, +49) on E_R8, both zero odd div <= sqrt(E)

# Pass 2 Upgrade 2: Dynamic #084 J1 (E -> E + 12) same-rail stepping pairs
# 1M E_R8 parity pair + all 6 Mod-12 rails at 100M
DYNAMIC_STEP12_ES: List[Tuple[str, int]] = [
    ("1M_parity_E_R8", 999968),
    ("100M_E_R0", 99999948),
    ("100M_E_R6", 99999954),
    ("100M_E_R2", 99999842),
    ("100M_E_R10", 99999982),
    ("100M_E_R4", 99999904),
    ("100M_E_R8", 99999992),
]

BLOCK_NAMES: Tuple[str, ...] = (
    "B0_Z2_UpperOnly_1_to_2",
    "B1_Z1_NearMid_2_to_4",
    "B2_Z1_MidLow_4_to_8",
    "B3_Z1_MidHigh_8_to_16",
    "B4_Z1_DeepC3_16_plus",
)


# ---------------------------------------------------------------------------
# Embedded Exact-Integer C++17 Reciprocal-Hyperbola, #084/#169 & Dynamic J1 Engine
# Compiled strictly outside `.git` at EFT_Precomputed_Space/bin/t4_goldbach_reciprocal
# ---------------------------------------------------------------------------

CPP_HELPER_SOURCE = r"""
#include <algorithm>
#include <array>
#include <atomic>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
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
    uint32_t inv;   // p * inv == 1 (mod 2^32)
    uint32_t max_q; // floor((2^32 - 1) / p)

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

static inline uint32_t omc_defect_u32(uint64_t n, uint32_t m) {
    uint32_t r = static_cast<uint32_t>(n % m);
    return r == 0U ? 0U : (m - r);
}

static inline uint64_t omc_defect_decode_u64(uint32_t m, uint64_t qv, uint32_t d) {
    return d == 0U ? (static_cast<uint64_t>(m) * qv)
                   : (static_cast<uint64_t>(m) * (qv + 1ULL) - d);
}

static inline uint32_t qr_add_carry_u64(uint32_t q, uint64_t a, uint64_t b) {
    return static_cast<uint32_t>(((a % q) + (b % q)) / q);
}

static inline bool admissible_mod6(uint32_t x, uint32_t e_mod6) {
    uint32_t r = x % 6U;
    if (e_mod6 == 0U) return (r == 1U || r == 5U);
    if (e_mod6 == 2U) return (r == 1U);
    return (r == 5U);
}

struct HitRec {
    uint32_t x;
    uint32_t q;
    uint32_t u;
};

struct BlockAcc {
    uint32_t prime_count = 0;
    uint32_t q_min = 0;
    uint32_t q_max = 0;
    uint32_t Q_min = 0;
    uint32_t Q_max = 0;
    uint64_t L_raw = 0;
    uint64_t U_raw = 0;
    uint64_t L_cd = 0;
    uint64_t U_cd = 0;
    uint64_t L_sqa = 0;
    uint64_t U_sqa = 0;
};

struct SubAcc {
    uint64_t S_c = 0;
    uint64_t L_cd = 0;
    uint64_t U_cd = 0;
    uint64_t P2_P2 = 0;
    uint64_t sqa_lo = 0;
    uint64_t sqa_hi = 0;
};

struct GramAudit {
    uint32_t p = 0;
    uint32_t v_p_E = 0;
    uint32_t branch_mismatches = 0;
    int64_t G[4][4] = {{0}};
    uint64_t N_L_v2 = 0;
    uint64_t N_R_v2 = 0;
    uint64_t lower_r0_wall = 0;
    uint64_t k0_interior = 0;
    uint64_t upper_r0_wall = 0;
    uint64_t k1_interior = 0;
    uint64_t carry_wall_errors = 0;
    bool zero_block_all_zero = true;
};

struct FastHeadTester {
    std::vector<FastOddDiv> tail_divs; // primes in [17, C_3]
    std::vector<uint8_t> is_head_p;    // 0..C_3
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
};

struct CarrierSnapshot {
    uint32_t E = 0;
    uint32_t M = 0;
    uint32_t C_3 = 0;
    uint32_t sqrt_M = 0;
    uint32_t sqrt_E = 0;
    uint64_t R_L_raw = 0;
    uint64_t L_raw = 0;
    uint64_t R_U_raw = 0;
    uint64_t U_raw = 0;
    std::vector<uint32_t> Sc_x;        // sorted
    std::vector<HitRec> L_cd_hits;     // sorted by x
    std::vector<HitRec> U_cd_hits;     // sorted by x
    std::vector<uint32_t> W_papa_x;    // sorted PA-PA lower primes in S_c
};

static CarrierSnapshot build_carrier_snapshot(
    uint32_t E,
    const std::vector<uint32_t>& prime_bank,
    const std::vector<uint8_t>& w13_coprime,
    const std::vector<uint8_t>& w17_coprime
) {
    CarrierSnapshot snap;
    snap.E = E;
    snap.M = E >> 1;
    uint32_t M = snap.M;
    uint32_t e_mod6 = E % 6U;
    uint32_t C_3 = icbrt_u64(E);
    uint32_t sqrt_M = isqrt_u64(M);
    uint32_t sqrt_E = isqrt_u64(E);
    snap.C_3 = C_3;
    snap.sqrt_M = sqrt_M;
    snap.sqrt_E = sqrt_E;

    auto it_C3_end = std::upper_bound(prime_bank.begin(), prime_bank.end(), C_3);
    auto it_sqE_end = std::upper_bound(prime_bank.begin(), prime_bank.end(), sqrt_E);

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
        }
        if (p >= 17U) head.tail_divs.push_back(FastOddDiv::make(p));
        if (p >= 19U) head_divs_ge19.push_back(FastOddDiv::make(p));
    }

    uint32_t E_mod_W17 = E % W17;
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

    // S_c(E)
    snap.Sc_x.reserve(static_cast<size_t>(M / 40U));
    for (uint32_t p : head_primes_ge5) {
        if (p < 7U || !admissible_mod6(p, e_mod6)) continue;
        if (head.is_clear_gt_C3(E - p)) snap.Sc_x.push_back(p);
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
            if (ok) snap.Sc_x.push_back(x);
        }
    }

    // R_L_raw and R_U_raw
    for (uint32_t p : head_primes_ge5) {
        if (p >= 7U && admissible_mod6(p, e_mod6)) ++snap.R_L_raw;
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
            if (ok) ++snap.R_L_raw;
        }
    }
    uint32_t U_hi = E - 7U;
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
            if (ok) ++snap.R_U_raw;
        }
    }

    // L_cd_hits & U_cd_hits via reciprocal hyperbola
    snap.L_cd_hits.reserve(snap.Sc_x.size() / 2U + 1024U);
    snap.U_cd_hits.reserve(snap.Sc_x.size() / 2U + 1024U);
    for (auto itq = it_C3_end; itq != it_sqE_end; ++itq) {
        uint32_t q = *itq;
        uint32_t u_lo_max = M / q;
        if (u_lo_max >= q) {
            auto itu = std::lower_bound(prime_bank.begin(), prime_bank.end(), q);
            for (; itu != prime_bank.end() && *itu <= u_lo_max; ++itu) {
                uint32_t u = *itu;
                uint32_t x = q * u;
                if (!admissible_mod6(x, e_mod6)) continue;
                ++snap.L_raw;
                if (head.is_clear_gt_C3(E - x)) {
                    snap.L_cd_hits.push_back(HitRec{x, q, u});
                }
            }
        }
        uint32_t u_hi_min = (M + q - 1U) / q;
        if (u_hi_min < q) u_hi_min = q;
        uint32_t u_hi_max = U_hi / q;
        if (u_hi_max >= u_hi_min) {
            auto itu = std::lower_bound(prime_bank.begin(), prime_bank.end(), u_hi_min);
            for (; itu != prime_bank.end() && *itu <= u_hi_max; ++itu) {
                uint32_t u = *itu;
                uint32_t y = q * u;
                if (!admissible_mod6(y, e_mod6)) continue;
                ++snap.U_raw;
                uint32_t x = E - y;
                if (head.is_clear_any(x)) {
                    snap.U_cd_hits.push_back(HitRec{x, q, u});
                }
            }
        }
    }
    std::sort(snap.L_cd_hits.begin(), snap.L_cd_hits.end(),
              [](const HitRec& a, const HitRec& b) { return a.x < b.x; });
    std::sort(snap.U_cd_hits.begin(), snap.U_cd_hits.end(),
              [](const HitRec& a, const HitRec& b) { return a.x < b.x; });

    // Extract exact PA-PA lower primes W_papa_x = Sc_x \ (L_cd U U_cd) in O(|Sc_x|)
    snap.W_papa_x.reserve(snap.Sc_x.size() / 2U);
    size_t li = 0, ui = 0;
    const size_t ln = snap.L_cd_hits.size();
    const size_t un = snap.U_cd_hits.size();
    for (uint32_t x : snap.Sc_x) {
        while (li < ln && snap.L_cd_hits[li].x < x) ++li;
        while (ui < un && snap.U_cd_hits[ui].x < x) ++ui;
        bool inL = (li < ln && snap.L_cd_hits[li].x == x);
        bool inU = (ui < un && snap.U_cd_hits[ui].x == x);
        if (!inL && !inU) snap.W_papa_x.push_back(x);
    }
    return snap;
}

static int64_t mirrored_tail_coeff(int64_t p, uint32_t v, uint32_t l) {
    if (l < v) return p - 1;
    if (l == v) return -1;
    return 0;
}

static GramAudit compute_mirrored_gram_169(
    const std::vector<uint32_t>& Sc_x,
    uint32_t E,
    uint32_t p,
    bool check_carry_walls
) {
    GramAudit res;
    res.p = p;
    uint32_t v = 0;
    uint32_t tmp = E;
    while (tmp % p == 0U) {
        tmp /= p;
        ++v;
    }
    res.v_p_E = v;

    uint64_t pw[5];
    pw[0] = 1ULL;
    for (int i = 1; i < 5; ++i) {
        if (pw[i - 1] > static_cast<uint64_t>(E)) pw[i] = static_cast<uint64_t>(E) + 1ULL;
        else pw[i] = pw[i - 1] * p;
    }

    const bool is_two = (p == 2U);
    const FastOddDiv fd_p = is_two ? FastOddDiv{2U, 1U, 0U} : FastOddDiv::make(p);

    int64_t depth_cnt_L[5] = {0, 0, 0, 0, 0};
    int64_t depth_cnt_R[5] = {0, 0, 0, 0, 0};
    uint32_t r_E = E % p;

    for (uint32_t x : Sc_x) {
        uint32_t y = E - x;
        bool divL1 = is_two ? ((x & 1U) == 0U) : fd_p.divides(x);
        bool divR1 = is_two ? ((y & 1U) == 0U) : fd_p.divides(y);

        depth_cnt_L[0] += 1;
        depth_cnt_R[0] += 1;

        if (!divL1 && !divR1) {
            res.G[0][0] += 1;
        } else {
            int64_t dpL[5] = {1, 0, 0, 0, 0};
            int64_t dpR[5] = {1, 0, 0, 0, 0};
            if (divL1) {
                dpL[1] = 1;
                depth_cnt_L[1] += 1;
                if (x % pw[2] == 0ULL) {
                    dpL[2] = 1;
                    depth_cnt_L[2] += 1;
                    if (x % pw[3] == 0ULL) {
                        dpL[3] = 1;
                        depth_cnt_L[3] += 1;
                        if (x % pw[4] == 0ULL) {
                            dpL[4] = 1;
                            depth_cnt_L[4] += 1;
                        }
                    } else {
                        ++res.N_L_v2;
                    }
                }
            }
            if (divR1) {
                dpR[1] = 1;
                depth_cnt_R[1] += 1;
                if (y % pw[2] == 0ULL) {
                    dpR[2] = 1;
                    depth_cnt_R[2] += 1;
                    if (y % pw[3] == 0ULL) {
                        dpR[3] = 1;
                        depth_cnt_R[3] += 1;
                        if (y % pw[4] == 0ULL) {
                            dpR[4] = 1;
                            depth_cnt_R[4] += 1;
                        }
                    } else {
                        ++res.N_R_v2;
                    }
                }
            }

            int64_t dbL[4];
            int64_t dbR[4];
            for (int k = 0; k < 4; ++k) {
                dbL[k] = static_cast<int64_t>(p) * dpL[k + 1] - dpL[k];
                dbR[k] = static_cast<int64_t>(p) * dpR[k + 1] - dpR[k];
            }
            for (int k = 0; k < 4; ++k) {
                if (dbL[k] == 0) continue;
                for (int l = 0; l < 4; ++l) {
                    if (dbR[l] == 0) continue;
                    res.G[k][l] += dbL[k] * dbR[l];
                }
            }
        }

        if (check_carry_walls && r_E > 0U) {
            uint32_t xm = x % p;
            uint32_t ym = y % p;
            uint32_t k0 = (xm + ym) / p;
            if (xm == 0U) {
                ++res.lower_r0_wall;
                if (ym != r_E || k0 != 0U) ++res.carry_wall_errors;
            } else if (ym == 0U) {
                ++res.upper_r0_wall;
                if (xm != r_E || k0 != 0U) ++res.carry_wall_errors;
            } else if (xm < r_E) {
                ++res.k0_interior;
                if (k0 != 0U) ++res.carry_wall_errors;
            } else {
                ++res.k1_interior;
                if (k0 != 1U) ++res.carry_wall_errors;
            }
        }
    }

    int64_t deltaL[4];
    int64_t deltaR[4];
    for (int k = 0; k < 4; ++k) {
        deltaL[k] = static_cast<int64_t>(p) * depth_cnt_L[k + 1] - depth_cnt_L[k];
        deltaR[k] = static_cast<int64_t>(p) * depth_cnt_R[k + 1] - depth_cnt_R[k];
    }

    for (uint32_t k = 0; k < 4U; ++k) {
        for (uint32_t l = 0; l < 4U; ++l) {
            int64_t expected = 0;
            if (k > v && l > v) {
                expected = 0;
            } else if (k > v) {
                expected = deltaL[k] * mirrored_tail_coeff(p, v, l);
            } else if (l > v) {
                expected = mirrored_tail_coeff(p, v, k) * deltaR[l];
            } else if (k == v && l == v) {
                expected = -depth_cnt_L[v] - deltaL[v] - deltaR[v];
            } else if (k == l) {
                expected = (static_cast<int64_t>(p) - 1) * depth_cnt_L[k]
                         + (static_cast<int64_t>(p) - 2) * deltaL[k];
            } else if (k < l) {
                expected = (static_cast<int64_t>(p) - 1) * deltaR[l];
            } else {
                expected = (static_cast<int64_t>(p) - 1) * deltaL[k];
            }
            if (expected != res.G[k][l]) ++res.branch_mismatches;
            if (k >= 1U && l >= 1U && res.G[k][l] != 0) res.zero_block_all_zero = false;
        }
    }
    return res;
}

static void print_gram_json(std::ostringstream& os, const GramAudit& g) {
    os << "{\"p\":" << g.p
       << ",\"v_p_E\":" << g.v_p_E
       << ",\"branch_mismatches\":" << g.branch_mismatches
       << ",\"zero_block_all_zero\":" << (g.zero_block_all_zero ? "true" : "false")
       << ",\"N_L_v2\":" << g.N_L_v2
       << ",\"N_R_v2\":" << g.N_R_v2
       << ",\"lower_r0_wall\":" << g.lower_r0_wall
       << ",\"k0_interior\":" << g.k0_interior
       << ",\"upper_r0_wall\":" << g.upper_r0_wall
       << ",\"k1_interior\":" << g.k1_interior
       << ",\"carry_wall_errors\":" << g.carry_wall_errors
       << ",\"G\":[";
    for (int k = 0; k < 4; ++k) {
        if (k) os << ",";
        os << "[" << g.G[k][0] << "," << g.G[k][1] << "," << g.G[k][2] << "," << g.G[k][3] << "]";
    }
    os << "]}";
}

static std::string process_dynamic_step12(
    uint32_t E1,
    const std::vector<uint32_t>& prime_bank,
    const std::vector<uint8_t>& w13_coprime,
    const std::vector<uint8_t>& w17_coprime
) {
    uint32_t E2 = E1 + 12U;
    CarrierSnapshot s1 = build_carrier_snapshot(E1, prime_bank, w13_coprime, w17_coprime);
    CarrierSnapshot s2 = build_carrier_snapshot(E2, prime_bank, w13_coprime, w17_coprime);

    // (a) Dynamic #084 defect & carry-wall rotation on ALL late primes q in (C_3(E1), sqrt(E1)]
    auto it_C3_end = std::upper_bound(prime_bank.begin(), prime_bank.end(), s1.C_3);
    auto it_sqE_end = std::upper_bound(prime_bank.begin(), prime_bank.end(), s1.sqrt_E);
    uint64_t wall_rotation_checks = 0ULL;
    uint64_t wall_rotation_errors = 0ULL;
    uint64_t wraparound_primes = 0ULL;
    for (auto itq = it_C3_end; itq != it_sqE_end; ++itq) {
        uint32_t q = *itq;
        ++wall_rotation_checks;
        uint32_t Q1 = E1 / q, r1 = E1 % q, d1 = omc_defect_u32(E1, q);
        uint32_t Q2 = E2 / q, r2 = E2 % q, d2 = omc_defect_u32(E2, q);
        uint32_t carry12 = qr_add_carry_u64(q, E1, 12ULL);
        uint32_t exp_r2 = (r1 + 12U) % q;
        uint32_t exp_d2 = (d1 + q - (12U % q)) % q;
        if (r2 != exp_r2 || Q2 != Q1 + carry12 || d2 != exp_d2 ||
            omc_defect_decode_u64(q, Q2, d2) != E2) {
            ++wall_rotation_errors;
        }
        if (carry12 == 1U) ++wraparound_primes;
    }

    // (b) Exact two-target #084 carry-jump transport + #088/A.10 late-owner zero-persistence
    //     Two-pointer scan over U_cd_hits(E1) and U_cd_hits(E2) on shared lower chords x <= M1
    uint64_t dynamic_carry_jump_checks = 0ULL;
    uint64_t dynamic_carry_jump_errors = 0ULL;
    uint64_t shared_upper_comp_chords = 0ULL;
    uint64_t late_owner_co_blocks = 0ULL;
    uint64_t upper_cross_div_errors = 0ULL;

    auto verify_carry_jump = [&](uint32_t q, uint32_t x) {
        ++dynamic_carry_jump_checks;
        uint32_t y1 = E1 - x;
        uint32_t y2 = E2 - x; // == y1 + 12
        uint32_t c_E = qr_add_carry_u64(q, E1, 12ULL);
        uint32_t c_y = qr_add_carry_u64(q, y1, 12ULL);
        int32_t k0_1 = static_cast<int32_t>(qr_add_carry_u64(q, x, y1));
        int32_t k0_2 = static_cast<int32_t>(qr_add_carry_u64(q, x, y2));
        if ((y2 % q) != ((y1 % q + 12U) % q) ||
            (y2 / q) != (y1 / q) + c_y ||
            (k0_2 - k0_1) != (static_cast<int32_t>(c_E) - static_cast<int32_t>(c_y))) {
            ++dynamic_carry_jump_errors;
        }
    };

    size_t i1 = 0, i2 = 0;
    const size_t n1 = s1.U_cd_hits.size();
    const size_t n2 = s2.U_cd_hits.size();
    while (i1 < n1 || i2 < n2) {
        if (i1 < n1 && (i2 == n2 || s1.U_cd_hits[i1].x < s2.U_cd_hits[i2].x)) {
            const HitRec& h1 = s1.U_cd_hits[i1];
            verify_carry_jump(h1.q, h1.x);
            if (((E2 - h1.x) % h1.q) == 0U) ++late_owner_co_blocks;
            ++i1;
        } else if (i2 < n2 && (i1 == n1 || s2.U_cd_hits[i2].x < s1.U_cd_hits[i1].x)) {
            const HitRec& h2 = s2.U_cd_hits[i2];
            if (h2.x <= s1.M) {
                verify_carry_jump(h2.q, h2.x);
                if (((E1 - h2.x) % h2.q) == 0U) ++late_owner_co_blocks;
            }
            ++i2;
        } else {
            // Shared chord x <= M1 blocked by late semiprime at BOTH E1 and E2!
            const HitRec& h1 = s1.U_cd_hits[i1];
            const HitRec& h2 = s2.U_cd_hits[i2];
            ++shared_upper_comp_chords;
            verify_carry_jump(h1.q, h1.x);
            verify_carry_jump(h2.q, h2.x);
            // #088 / A.10 zero-persistence: 0 shared prime factors among {q1, u1} and {q2, u2}
            if (h1.q == h2.q || h1.q == h2.u || h1.u == h2.q || h1.u == h2.u) {
                ++late_owner_co_blocks;
            }
            uint32_t y1 = E1 - h1.x;
            uint32_t y2 = E2 - h2.x;
            if ((y1 % h2.q == 0U) || (y2 % h1.q == 0U)) ++upper_cross_div_errors;
            ++i1;
            ++i2;
        }
    }

    // (c) Exact PA-PA (W) transfer balance: Delta W == (Rel - Blk) + (Ent_W - Ext_W)
    auto compute_transfer = [&](const std::vector<uint32_t>& A, const std::vector<uint32_t>& B, uint32_t M1) {
        uint64_t persisted = 0ULL, rel = 0ULL, blk = 0ULL, ent = 0ULL, ext = 0ULL;
        size_t a = 0, b = 0;
        while (a < A.size() || b < B.size()) {
            if (a < A.size() && (b == B.size() || A[a] < B[b])) {
                if (A[a] <= M1) ++blk; else ++ext;
                ++a;
            } else if (b < B.size() && (a == A.size() || B[b] < A[a])) {
                if (B[b] <= M1) ++rel; else ++ent;
                ++b;
            } else {
                ++persisted;
                ++a;
                ++b;
            }
        }
        return std::array<uint64_t, 5>{persisted, rel, blk, ent, ext};
    };

    auto w_tr = compute_transfer(s1.W_papa_x, s2.W_papa_x, s1.M);
    auto sc_tr = compute_transfer(s1.Sc_x, s2.Sc_x, s1.M);

    std::ostringstream os;
    os << "{\"E1\":" << E1
       << ",\"E2\":" << E2
       << ",\"M1\":" << s1.M
       << ",\"M2\":" << s2.M
       << ",\"C_3_E1\":" << s1.C_3
       << ",\"C_3_E2\":" << s2.C_3
       << ",\"S_c_E1\":" << s1.Sc_x.size()
       << ",\"S_c_E2\":" << s2.Sc_x.size()
       << ",\"L_cd_E1\":" << s1.L_cd_hits.size()
       << ",\"U_cd_E1\":" << s1.U_cd_hits.size()
       << ",\"L_cd_E2\":" << s2.L_cd_hits.size()
       << ",\"U_cd_E2\":" << s2.U_cd_hits.size()
       << ",\"R_L_raw_E1\":" << s1.R_L_raw
       << ",\"L_raw_E1\":" << s1.L_raw
       << ",\"R_U_raw_E1\":" << s1.R_U_raw
       << ",\"U_raw_E1\":" << s1.U_raw
       << ",\"R_L_raw_E2\":" << s2.R_L_raw
       << ",\"L_raw_E2\":" << s2.L_raw
       << ",\"R_U_raw_E2\":" << s2.R_U_raw
       << ",\"U_raw_E2\":" << s2.U_raw
       << ",\"W1\":" << s1.W_papa_x.size()
       << ",\"W2\":" << s2.W_papa_x.size()
       << ",\"W_persisted\":" << w_tr[0]
       << ",\"W_Rel\":" << w_tr[1]
       << ",\"W_Blk\":" << w_tr[2]
       << ",\"W_Ent\":" << w_tr[3]
       << ",\"W_Ext\":" << w_tr[4]
       << ",\"Sc_persisted\":" << sc_tr[0]
       << ",\"Sc_Rel\":" << sc_tr[1]
       << ",\"Sc_Blk\":" << sc_tr[2]
       << ",\"Sc_Ent\":" << sc_tr[3]
       << ",\"Sc_Ext\":" << sc_tr[4]
       << ",\"wall_rotation_checks\":" << wall_rotation_checks
       << ",\"wall_rotation_errors\":" << wall_rotation_errors
       << ",\"wraparound_primes\":" << wraparound_primes
       << ",\"dynamic_carry_jump_checks\":" << dynamic_carry_jump_checks
       << ",\"dynamic_carry_jump_errors\":" << dynamic_carry_jump_errors
       << ",\"shared_upper_comp_chords\":" << shared_upper_comp_chords
       << ",\"late_owner_co_blocks\":" << late_owner_co_blocks
       << ",\"upper_cross_div_errors\":" << upper_cross_div_errors
       << "}";
    return os.str();
}

} // namespace

int main(int argc, char** argv) {
    bool step12_mode = false;
    int bank_arg = 1;
    if (argc >= 4 && std::strcmp(argv[1], "--step12") == 0) {
        step12_mode = true;
        bank_arg = 2;
    } else if (argc < 3) {
        std::cerr << "Usage: t4_goldbach_reciprocal [--step12] <prime_bank.bin> <E1> [E2 ...]\n";
        return 2;
    }

    // Load Space #1 #171-certified prime_bank.bin
    std::ifstream pf(argv[bank_arg], std::ios::binary | std::ios::ate);
    if (!pf) {
        std::cerr << "Failed to open prime_bank.bin: " << argv[bank_arg] << "\n";
        return 2;
    }
    std::streamsize sz = pf.tellg();
    pf.seekg(0, std::ios::beg);
    size_t n_primes = static_cast<size_t>(sz) / sizeof(uint32_t);
    std::vector<uint32_t> prime_bank(n_primes);
    if (!pf.read(reinterpret_cast<char*>(prime_bank.data()), sz)) {
        std::cerr << "Failed to read prime_bank.bin\n";
        return 2;
    }

    // Build static #068 13# (30,030) and 17# (510,510) coprime masks
    std::vector<uint8_t> w13_coprime(W13, 1U);
    std::vector<uint8_t> w17_coprime(W17, 1U);
    static constexpr uint32_t sm13[6] = {2, 3, 5, 7, 11, 13};
    static constexpr uint32_t sm17[7] = {2, 3, 5, 7, 11, 13, 17};
    for (uint32_t r = 0; r < W13; ++r) {
        for (uint32_t p : sm13) {
            if (r % p == 0U) { w13_coprime[r] = 0U; break; }
        }
    }
    for (uint32_t r = 0; r < W17; ++r) {
        for (uint32_t p : sm17) {
            if (r % p == 0U) { w17_coprime[r] = 0U; break; }
        }
    }

    std::vector<uint32_t> target_Es;
    for (int argi = bank_arg + 1; argi < argc; ++argi) {
        target_Es.push_back(static_cast<uint32_t>(std::stoull(argv[argi])));
    }
    const size_t n_targets = target_Es.size();
    std::vector<std::string> json_out(n_targets);
    std::atomic<size_t> next_idx{0};

    if (step12_mode) {
        unsigned hw = std::thread::hardware_concurrency();
        unsigned n_threads = hw > 1U ? std::min<unsigned>(hw, 8U) : 1U;
        if (n_threads > n_targets) n_threads = static_cast<unsigned>(n_targets);
        std::vector<std::thread> pool;
        pool.reserve(n_threads);
        for (unsigned t = 0; t < n_threads; ++t) {
            pool.emplace_back([&]() {
                while (true) {
                    size_t idx = next_idx.fetch_add(1U);
                    if (idx >= n_targets) break;
                    json_out[idx] = process_dynamic_step12(target_Es[idx], prime_bank, w13_coprime, w17_coprime);
                }
            });
        }
        for (std::thread& th : pool) th.join();
        std::cout << "[";
        for (size_t i = 0; i < n_targets; ++i) {
            if (i) std::cout << ",";
            std::cout << json_out[i];
        }
        std::cout << "]\n";
        return 0;
    }

    auto process_one = [&](uint32_t E) -> std::string {
        uint32_t M = E >> 1;
        uint32_t e_mod6 = E % 6U;
        uint32_t C_3 = icbrt_u64(E);
        uint32_t sqrt_M = isqrt_u64(M);
        uint32_t sqrt_E = isqrt_u64(E);

        auto it_C3_end = std::upper_bound(prime_bank.begin(), prime_bank.end(), C_3);
        auto it_sqE_end = std::upper_bound(prime_bank.begin(), prime_bank.end(), sqrt_E);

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
            }
            if (p >= 17U) head.tail_divs.push_back(FastOddDiv::make(p));
            if (p >= 19U) head_divs_ge19.push_back(FastOddDiv::make(p));
        }
        uint32_t p_max_C3 = head_primes_ge5.empty() ? 3U : head_primes_ge5.back();

        uint32_t E_mod_W17 = E % W17;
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

        uint64_t A_ge7 = 0ULL;
        for (uint32_t r12 : std::array<uint32_t, 4>{1U, 5U, 7U, 11U}) {
            if (!admissible_mod6(r12, e_mod6)) continue;
            uint32_t first_x = (r12 >= 7U) ? r12 : (r12 + 12U);
            if (first_x <= M) A_ge7 += 1ULL + static_cast<uint64_t>((M - first_x) / 12U);
        }

        // 1. Collect exact S_c(E) chords
        std::vector<uint32_t> Sc_x;
        Sc_x.reserve(static_cast<size_t>(M / 45U));
        std::array<SubAcc, 12> sub_acc;
        uint64_t c3_inv_flicker_checks = 0ULL;

        for (uint32_t p : head_primes_ge5) {
            if (p < 7U || !admissible_mod6(p, e_mod6)) continue;
            uint32_t y = E - p;
            ++c3_inv_flicker_checks;
            if (head.is_clear_gt_C3(y)) {
                Sc_x.push_back(p);
                ++sub_acc[p % 12U].S_c;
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
                ++c3_inv_flicker_checks;
                if (ok) {
                    Sc_x.push_back(x);
                    ++sub_acc[x % 12U].S_c;
                }
            }
        }
        uint64_t S_c_card = static_cast<uint64_t>(Sc_x.size());

        // 2. Single-arm R_L_raw and R_U_raw
        uint64_t R_L_raw = 0ULL;
        uint64_t R_U_raw = 0ULL;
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
        uint32_t U_hi = E - 7U;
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
                if (ok) ++R_U_raw;
            }
        }

        // 3. Reciprocal Hyperbola Pass A (Lower) + #084 Verification
        std::array<BlockAcc, 5> blocks;
        std::vector<HitRec> L_cd_hits;
        L_cd_hits.reserve(static_cast<size_t>(S_c_card / 2U + 1024U));

        uint64_t recip_rail_checks = 0ULL;
        uint64_t recip_rail_errors = 0ULL;
        uint64_t cocycle_084_checks = 0ULL;
        uint64_t cocycle_084_errors = 0ULL;
        uint64_t unsh_q_lock_checks = 0ULL;
        uint64_t unsh_q_lock_errors = 0ULL;
        uint64_t cofactor_cons_errors = 0ULL;

        uint64_t L_raw = 0ULL, L_cd = 0ULL, L_z1_cd = 0ULL, L_z2_cd = 0ULL;
        uint64_t U_raw = 0ULL, U_cd = 0ULL, U_z1_cd = 0ULL, U_z2_cd = 0ULL;
        uint64_t sqa_lo = 0ULL, sqa_hi = 0ULL, sqa_z1_hi = 0ULL;
        uint64_t gpf_dbl_L = 0ULL, gpf_dbl_U = 0ULL, late_prime_self_L = 0ULL;
        uint64_t z2_lpf_rank1_checked = 0ULL, z2_lpf_rank1_errors = 0ULL;
        uint32_t z1_prime_count = 0U, z2_prime_count = 0U;
        std::vector<uint32_t> late_divisors;
        std::vector<uint32_t> z1_unsh_primes;
        std::vector<uint32_t> z2_unsh_primes;

        auto verify_hit_084 = [&](uint32_t q, uint32_t Q_q, uint32_t r_q, uint32_t d_q,
                                  uint32_t x, uint32_t y, uint32_t u_cof, bool is_lower) {
            ++cocycle_084_checks;
            uint32_t R = M - x;
            uint32_t m_mod = M % q;
            uint32_t r_mod = R % q;
            int32_t b_q = (m_mod < r_mod) ? 1 : 0;
            int32_t c_q = (m_mod + r_mod >= q) ? 1 : 0;
            int32_t k_M = static_cast<int32_t>((2U * m_mod) / q);
            uint32_t x_div = x / q, x_mod = x % q;
            uint32_t y_div = y / q, y_mod = y % q;
            uint32_t k0 = (x_mod + y_mod) / q;
            uint32_t k1 = ((x_div % q) + (y_div % q) + k0) / q;

            bool ok = true;
            if (static_cast<int64_t>(x_div) + static_cast<int64_t>(y_div) !=
                2LL * static_cast<int64_t>(M / q) + c_q - b_q) ok = false;
            if (static_cast<int64_t>(x_mod) + static_cast<int64_t>(y_mod) !=
                2LL * static_cast<int64_t>(m_mod) + static_cast<int64_t>(q) * (b_q - c_q)) ok = false;
            if (c_q - b_q + static_cast<int32_t>(k0) != k_M) ok = false;
            if ((Q_q / q) != (x_div / q) + (y_div / q) + k1) ok = false;

            // #084 defect 2-cocycle (z = omcDefect(E, q)); dynamic J1 E->E+12 is verified separately in --step12
            uint64_t xy = static_cast<uint64_t>(x) + static_cast<uint64_t>(y);
            if (qr_add_carry_u64(q, x, y) + qr_add_carry_u64(q, xy, d_q) !=
                qr_add_carry_u64(q, y, d_q) + qr_add_carry_u64(q, x, static_cast<uint64_t>(y) + d_q)) {
                ok = false;
            }
            if (!ok) ++cocycle_084_errors;

            if (r_q > 0U) {
                ++unsh_q_lock_checks;
                bool lok = true;
                if (is_lower) {
                    if (x_mod != 0U || y_mod != r_q) lok = false;
                    if (omc_defect_u32(y, q) != d_q) lok = false;
                    if (b_q != 0 || c_q != k_M || k0 != 0U) lok = false;
                    if (u_cof + y_div != Q_q) lok = false;
                } else {
                    if (y_mod != 0U || x_mod != r_q) lok = false;
                    if (omc_defect_u32(x, q) != d_q) lok = false;
                    if (b_q != (1 - k_M) || c_q != 1 || k0 != 0U) lok = false;
                    if (x_div + u_cof != Q_q) lok = false;
                    uint32_t j_depth = Q_q - u_cof;
                    if (r_q + q * j_depth != x) lok = false;
                }
                if (!lok) ++unsh_q_lock_errors;
            }
        };

        for (auto itq = it_C3_end; itq != it_sqE_end; ++itq) {
            uint32_t q = *itq;
            uint32_t Q_q = E / q;
            uint32_t r_q = E % q;
            uint32_t d_q = omc_defect_u32(E, q);
            ++recip_rail_checks;
            if (omc_defect_decode_u64(q, Q_q, d_q) != E ||
                (E / Q_q) != q || (E % Q_q) != r_q) {
                ++recip_rail_errors;
            }
            if (r_q > 0U) {
                uint32_t d_Q = omc_defect_u32(E, Q_q);
                if (d_Q < d_q || (d_Q - d_q) != (Q_q - q)) ++recip_rail_errors;
            } else {
                late_divisors.push_back(q);
            }

            bool is_z1 = (q <= sqrt_M);
            if (is_z1 != (Q_q >= 2U * q)) ++recip_rail_errors;
            int bi = 0;
            if (!is_z1) {
                bi = 0;
                ++z2_prime_count;
                if (r_q > 0U) z2_unsh_primes.push_back(q);
            } else {
                ++z1_prime_count;
                if (r_q > 0U) z1_unsh_primes.push_back(q);
                uint32_t ratio = Q_q / q;
                if (ratio < 4U) bi = 1;
                else if (ratio < 8U) bi = 2;
                else if (ratio < 16U) bi = 3;
                else bi = 4;
            }
            BlockAcc& blk = blocks[bi];
            if (blk.prime_count == 0U) {
                blk.q_min = q; blk.q_max = q;
                blk.Q_min = Q_q; blk.Q_max = Q_q;
            } else {
                if (q < blk.q_min) blk.q_min = q;
                if (q > blk.q_max) blk.q_max = q;
                if (Q_q < blk.Q_min) blk.Q_min = Q_q;
                if (Q_q > blk.Q_max) blk.Q_max = Q_q;
            }
            ++blk.prime_count;

            if (q <= M && admissible_mod6(q, e_mod6) && head.is_clear_gt_C3(E - q)) {
                ++late_prime_self_L;
            }

            uint32_t u_lo_max = M / q;
            if (u_lo_max >= q) {
                auto itu = std::lower_bound(prime_bank.begin(), prime_bank.end(), q);
                for (; itu != prime_bank.end() && *itu <= u_lo_max; ++itu) {
                    uint32_t u = *itu;
                    uint32_t x = q * u;
                    if (!admissible_mod6(x, e_mod6)) continue;
                    ++L_raw;
                    ++blk.L_raw;
                    uint32_t y = E - x;
                    if (head.is_clear_gt_C3(y)) {
                        ++L_cd;
                        if (is_z1) ++L_z1_cd; else ++L_z2_cd;
                        ++blk.L_cd;
                        ++sub_acc[x % 12U].L_cd;
                        if (q == u) {
                            ++sqa_lo;
                            ++blk.L_sqa;
                            ++sub_acc[x % 12U].sqa_lo;
                        }
                        if (q < u && u <= sqrt_E) ++gpf_dbl_L;
                        verify_hit_084(q, Q_q, r_q, d_q, x, y, u, true);
                        L_cd_hits.push_back(HitRec{x, q, u});
                    }
                }
            }
        }

        std::sort(L_cd_hits.begin(), L_cd_hits.end(),
                  [](const HitRec& a, const HitRec& b) { return a.x < b.x; });

        // Pass B: Upper Window + Exact P2-P2 + 3-Channel Shielded Cofactor Split + Zone-2 LPF Rank-1
        uint64_t P2_P2 = 0ULL;
        uint64_t unsh_same_q_collisions = 0ULL;
        uint64_t shld_same_q_collisions = 0ULL;
        uint64_t p2p2_unsh_shared_factor_hits = 0ULL;
        uint64_t p2p2_shld_cofactor_collisions = 0ULL;
        uint64_t shld_q1_eq_q2 = 0ULL;
        uint64_t shld_u1_eq_q2 = 0ULL;
        uint64_t shld_u1_eq_u2 = 0ULL;

        for (auto itq = it_C3_end; itq != it_sqE_end; ++itq) {
            uint32_t q = *itq;
            uint32_t Q_q = E / q;
            uint32_t r_q = E % q;
            uint32_t d_q = omc_defect_u32(E, q);
            bool is_z1 = (q <= sqrt_M);
            int bi = 0;
            if (is_z1) {
                uint32_t ratio = Q_q / q;
                if (ratio < 4U) bi = 1;
                else if (ratio < 8U) bi = 2;
                else if (ratio < 16U) bi = 3;
                else bi = 4;
            }
            BlockAcc& blk = blocks[bi];

            uint32_t u_hi_min = (M + q - 1U) / q;
            if (u_hi_min < q) u_hi_min = q;
            uint32_t u_hi_max = U_hi / q;

            uint64_t q_U_raw = 0ULL;
            uint64_t q_U_cd = 0ULL;
            uint64_t q_U_sqa = 0ULL;

            if (u_hi_max >= u_hi_min) {
                auto itu = std::lower_bound(prime_bank.begin(), prime_bank.end(), u_hi_min);
                for (; itu != prime_bank.end() && *itu <= u_hi_max; ++itu) {
                    uint32_t u = *itu;
                    uint32_t y = q * u;
                    if (!admissible_mod6(y, e_mod6)) continue;
                    ++U_raw;
                    ++blk.U_raw;
                    ++q_U_raw;
                    uint32_t x = E - y;
                    if (head.is_clear_any(x)) {
                        ++U_cd;
                        ++q_U_cd;
                        if (is_z1) ++U_z1_cd; else ++U_z2_cd;
                        ++blk.U_cd;
                        ++sub_acc[x % 12U].U_cd;
                        if (q == u) {
                            ++sqa_hi;
                            ++q_U_sqa;
                            ++blk.U_sqa;
                            ++sub_acc[x % 12U].sqa_hi;
                            if (is_z1 && r_q > 0U) ++sqa_z1_hi;
                        }
                        if (q < u && u <= sqrt_E) ++gpf_dbl_U;
                        verify_hit_084(q, Q_q, r_q, d_q, x, y, u, false);

                        auto lit = std::lower_bound(
                            L_cd_hits.begin(), L_cd_hits.end(), x,
                            [](const HitRec& a, uint32_t val) { return a.x < val; }
                        );
                        if (lit != L_cd_hits.end() && lit->x == x) {
                            ++P2_P2;
                            ++sub_acc[x % 12U].P2_P2;
                            uint32_t q1 = lit->q;
                            uint32_t u1 = lit->u;
                            if (q1 == q) {
                                if (r_q > 0U) {
                                    ++unsh_same_q_collisions;
                                    ++p2p2_unsh_shared_factor_hits;
                                } else {
                                    ++shld_same_q_collisions;
                                    ++shld_q1_eq_q2;
                                    ++p2p2_shld_cofactor_collisions;
                                }
                            } else if (u1 == q) {
                                if (r_q > 0U) ++p2p2_unsh_shared_factor_hits;
                                else {
                                    ++shld_u1_eq_q2;
                                    ++p2p2_shld_cofactor_collisions;
                                }
                            } else if (u1 == u) {
                                if ((E % u1) != 0U) ++p2p2_unsh_shared_factor_hits;
                                else {
                                    ++shld_u1_eq_u2;
                                    ++p2p2_shld_cofactor_collisions;
                                }
                            } else if (q1 == u) {
                                // Impossible since q < u = q1 <= sqrt(M) => y = q*u < M
                                ++p2p2_unsh_shared_factor_hits;
                            }
                        }
                    }
                }
            }

            // Cofactor hyperbola partition check for q
            uint64_t tot_adm_u = 0ULL;
            if (u_hi_max >= q) {
                auto itu = std::lower_bound(prime_bank.begin(), prime_bank.end(), q);
                for (; itu != prime_bank.end() && *itu <= u_hi_max; ++itu) {
                    if (admissible_mod6(q * (*itu), e_mod6)) ++tot_adm_u;
                }
            }
            uint64_t q_L_raw = 0ULL;
            uint32_t u_lo_max = M / q;
            if (u_lo_max >= q) {
                auto itu = std::lower_bound(prime_bank.begin(), prime_bank.end(), q);
                for (; itu != prime_bank.end() && *itu <= u_lo_max; ++itu) {
                    if (admissible_mod6(q * (*itu), e_mod6)) ++q_L_raw;
                }
            }
            uint64_t diag_ovl = 0ULL;
            if (M % q == 0U) {
                uint32_t ud = M / q;
                if (ud >= q && admissible_mod6(M, e_mod6) &&
                    std::binary_search(prime_bank.begin(), prime_bank.end(), ud)) {
                    diag_ovl = 1ULL;
                }
            }
            if (q_L_raw + q_U_raw - diag_ovl != tot_adm_u) ++cofactor_cons_errors;

            if (!is_z1) {
                ++z2_lpf_rank1_checked;
                int64_t g00 = static_cast<int64_t>(S_c_card) - static_cast<int64_t>(q) * static_cast<int64_t>(q_U_cd);
                int64_t g01 = static_cast<int64_t>(q_U_cd) - static_cast<int64_t>(q) * static_cast<int64_t>(q_U_sqa);
                int64_t g02 = static_cast<int64_t>(q_U_sqa);
                if (g00 == 0 && g01 == 0 && g02 == 0) ++z2_lpf_rank1_errors;
            }
        }

        // 4. Exact #169 Mirrored Gram on S_c
        std::vector<uint32_t> head_gram_ps = {2U, 3U, 5U, 7U, 11U, p_max_C3};
        std::vector<GramAudit> head_grams;
        for (uint32_t hp : head_gram_ps) {
            head_grams.push_back(compute_mirrored_gram_169(Sc_x, E, hp, false));
        }
        std::vector<uint32_t> late_sample_qs;
        if (!z1_unsh_primes.empty()) {
            late_sample_qs.push_back(z1_unsh_primes.front());
            late_sample_qs.push_back(z1_unsh_primes[z1_unsh_primes.size() / 2U]);
            late_sample_qs.push_back(z1_unsh_primes.back());
        }
        if (!z2_unsh_primes.empty()) {
            late_sample_qs.push_back(z2_unsh_primes.front());
            late_sample_qs.push_back(z2_unsh_primes[z2_unsh_primes.size() / 2U]);
            late_sample_qs.push_back(z2_unsh_primes.back());
        }
        std::vector<GramAudit> late_grams;
        for (uint32_t lq : late_sample_qs) {
            late_grams.push_back(compute_mirrored_gram_169(Sc_x, E, lq, true));
        }

        // 5. EFT-OFF #1 unscreened [5, sqrt(E)] bilateral rough strike sum
        double unscreened_bilat_sum = 0.0;
        for (auto it = prime_bank.begin(); it != it_sqE_end; ++it) {
            uint32_t p = *it;
            if (p < 5U) continue;
            double nu = (E % p == 0U) ? 1.0 : 2.0;
            unscreened_bilat_sum += nu / static_cast<double>(p);
        }

        uint64_t PAPA = S_c_card + P2_P2 - L_cd - U_cd;
        uint64_t PA_P2 = U_cd - P2_P2;
        uint64_t P2_PA = L_cd - P2_P2;

        std::ostringstream os;
        os << "{\"E\":" << E
           << ",\"M\":" << M
           << ",\"C_3\":" << C_3
           << ",\"sqrt_M\":" << sqrt_M
           << ",\"sqrt_E\":" << sqrt_E
           << ",\"p_max_C3\":" << p_max_C3
           << ",\"A_ge7\":" << A_ge7
           << ",\"S_c\":" << S_c_card
           << ",\"PAPA\":" << PAPA
           << ",\"PA_P2\":" << PA_P2
           << ",\"P2_PA\":" << P2_PA
           << ",\"P2_P2\":" << P2_P2
           << ",\"L_cd\":" << L_cd
           << ",\"U_cd\":" << U_cd
           << ",\"L_z1_cd\":" << L_z1_cd
           << ",\"L_z2_cd\":" << L_z2_cd
           << ",\"U_z1_cd\":" << U_z1_cd
           << ",\"U_z2_cd\":" << U_z2_cd
           << ",\"R_L_raw\":" << R_L_raw
           << ",\"L_raw\":" << L_raw
           << ",\"R_U_raw\":" << R_U_raw
           << ",\"U_raw\":" << U_raw
           << ",\"sqa_lo\":" << sqa_lo
           << ",\"sqa_hi\":" << sqa_hi
           << ",\"sqa_z1_hi\":" << sqa_z1_hi
           << ",\"z1_prime_count\":" << z1_prime_count
           << ",\"z2_prime_count\":" << z2_prime_count
           << ",\"late_divisors\":[";
        for (size_t i = 0; i < late_divisors.size(); ++i) {
            if (i) os << ",";
            os << late_divisors[i];
        }
        os << "],\"recip_rail_checks\":" << recip_rail_checks
           << ",\"recip_rail_errors\":" << recip_rail_errors
           << ",\"cocycle_084_checks\":" << cocycle_084_checks
           << ",\"cocycle_084_errors\":" << cocycle_084_errors
           << ",\"unsh_q_lock_checks\":" << unsh_q_lock_checks
           << ",\"unsh_q_lock_errors\":" << unsh_q_lock_errors
           << ",\"unsh_same_q_collisions\":" << unsh_same_q_collisions
           << ",\"shld_same_q_collisions\":" << shld_same_q_collisions
           << ",\"p2p2_unsh_shared_factor_hits\":" << p2p2_unsh_shared_factor_hits
           << ",\"p2p2_shld_cofactor_collisions\":" << p2p2_shld_cofactor_collisions
           << ",\"shld_q1_eq_q2\":" << shld_q1_eq_q2
           << ",\"shld_u1_eq_q2\":" << shld_u1_eq_q2
           << ",\"shld_u1_eq_u2\":" << shld_u1_eq_u2
           << ",\"cofactor_cons_errors\":" << cofactor_cons_errors
           << ",\"c3_inv_flicker_checks\":" << c3_inv_flicker_checks
           << ",\"z2_lpf_rank1_checked\":" << z2_lpf_rank1_checked
           << ",\"z2_lpf_rank1_errors\":" << z2_lpf_rank1_errors
           << ",\"gpf_dbl_L\":" << gpf_dbl_L
           << ",\"gpf_dbl_U\":" << gpf_dbl_U
           << ",\"late_prime_self_L\":" << late_prime_self_L
           << ",\"unscreened_bilat_sum\":" << unscreened_bilat_sum
           << ",\"blocks\":[";
        for (int b = 0; b < 5; ++b) {
            if (b) os << ",";
            os << "{\"prime_count\":" << blocks[b].prime_count
               << ",\"q_range\":[" << blocks[b].q_min << "," << blocks[b].q_max << "]"
               << ",\"Q_range\":[" << blocks[b].Q_min << "," << blocks[b].Q_max << "]"
               << ",\"L_raw\":" << blocks[b].L_raw
               << ",\"U_raw\":" << blocks[b].U_raw
               << ",\"L_cd\":" << blocks[b].L_cd
               << ",\"U_cd\":" << blocks[b].U_cd
               << ",\"L_sqa\":" << blocks[b].L_sqa
               << ",\"U_sqa\":" << blocks[b].U_sqa << "}";
        }
        os << "],\"subchannels\":{";
        bool first_sub = true;
        for (uint32_t r12 : std::array<uint32_t, 4>{1U, 5U, 7U, 11U}) {
            if (!admissible_mod6(r12, e_mod6)) continue;
            if (!first_sub) os << ",";
            first_sub = false;
            const SubAcc& s = sub_acc[r12];
            uint64_t spapa = s.S_c + s.P2_P2 - s.L_cd - s.U_cd;
            os << "\"" << r12 << "\":{\"S_c\":" << s.S_c
               << ",\"L_cd\":" << s.L_cd
               << ",\"U_cd\":" << s.U_cd
               << ",\"P2_P2\":" << s.P2_P2
               << ",\"PAPA\":" << spapa
               << ",\"sqa_lo\":" << s.sqa_lo
               << ",\"sqa_hi\":" << s.sqa_hi << "}";
        }
        os << "},\"head_grams\":[";
        for (size_t i = 0; i < head_grams.size(); ++i) {
            if (i) os << ",";
            print_gram_json(os, head_grams[i]);
        }
        os << "],\"late_grams\":[";
        for (size_t i = 0; i < late_grams.size(); ++i) {
            if (i) os << ",";
            print_gram_json(os, late_grams[i]);
        }
        os << "]}";
        return os.str();
    };

    unsigned hw = std::thread::hardware_concurrency();
    unsigned n_threads = hw > 1U ? std::min<unsigned>(hw, 8U) : 1U;
    if (n_threads > n_targets) n_threads = static_cast<unsigned>(n_targets);
    std::vector<std::thread> pool;
    pool.reserve(n_threads);
    for (unsigned t = 0; t < n_threads; ++t) {
        pool.emplace_back([&]() {
            while (true) {
                size_t idx = next_idx.fetch_add(1U);
                if (idx >= n_targets) break;
                json_out[idx] = process_one(target_Es[idx]);
            }
        });
    }
    for (std::thread& th : pool) th.join();

    std::cout << "[";
    for (size_t i = 0; i < n_targets; ++i) {
        if (i) std::cout << ",";
        std::cout << json_out[i];
    }
    std::cout << "]\n";
    return 0;
}
"""


# ---------------------------------------------------------------------------
# Exact Pure-Python Helpers (NFF-LAW-2c Clean)
# ---------------------------------------------------------------------------


def ensure_cpp_helper_compiled() -> Path:
    """Compile the exact-integer C++17 helper strictly outside `.git` in `EFT_Precomputed_Space/bin/`."""
    HELPER_BIN.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode="w", suffix=".cpp", delete=False, encoding="utf-8") as tf:
        tf.write(CPP_HELPER_SOURCE)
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
    finally:
        tmp_cpp.unlink(missing_ok=True)
    return HELPER_BIN


def exact_rational_rank(mat: Sequence[Sequence[int]]) -> int:
    """Exact rank over Q using pure Python `Fraction` Gaussian elimination (zero floats)."""
    rows = [[Fraction(v, 1) for v in row] for row in mat]
    n_rows = len(rows)
    if n_rows == 0:
        return 0
    n_cols = len(rows[0])
    rank = 0
    for col in range(n_cols):
        pivot = -1
        for r in range(rank, n_rows):
            if rows[r][col] != 0:
                pivot = r
                break
        if pivot < 0:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        piv_val = rows[rank][col]
        for r in range(rank + 1, n_rows):
            factor = rows[r][col] / piv_val
            if factor != 0:
                for c in range(col, n_cols):
                    rows[r][c] -= factor * rows[rank][c]
        rank += 1
    return rank


def factorize_via_bank(n: int, primes_le_sqrt: Sequence[int]) -> List[Tuple[int, int]]:
    """Exact factorization using Space #1 `#171`-certified prime bank."""
    out: List[Tuple[int, int]] = []
    cur = n
    for p in primes_le_sqrt:
        if p * p > cur:
            break
        if cur % p == 0:
            e = 0
            while cur % p == 0:
                cur //= p
                e += 1
            out.append((p, e))
    if cur > 1:
        out.append((cur, 1))
    return out


def format_factorization(fac: Sequence[Tuple[int, int]]) -> str:
    return "*".join(f"{p}^{e}" if e > 1 else str(p) for p, e in fac)


def singular_series_s2(fac: Sequence[Tuple[int, int]]) -> float:
    val = 1.0
    for p, _ in fac:
        if p >= 3:
            val *= (p - 1.0) / (p - 2.0)
    return val


def midpoint_lower_borrow(M: int, R: int, q: int) -> int:
    return 1 if (M % q) < (R % q) else 0


def midpoint_upper_carry(M: int, R: int, q: int) -> int:
    return 1 if (M % q) + (R % q) >= q else 0


def eft_mirror_rough_prediction(E: int, primes_le_C3: Sequence[int]) -> float:
    """Exact EFT bilateral-to-single-arm C_3 mirror survival density `P_mir(E)`."""
    prod = 1.0
    for p in primes_le_C3:
        if p < 5 or (E % p) == 0:
            continue
        prod *= (p - 2.0) / (p - 1.0)
    return prod


def eft_quadratic_square_predictor(E: int, primes_le_C3: Sequence[int]) -> float:
    """Exact quadratic-character EFT predictor `P_sq(E) = prod_{5<=p<=C_3, p nmid E} (1 - (1+(E/p))/(p-1))`.

    Uses `mod_pow_iter` (zero 3-arg `pow`) for exact Legendre symbol `(E/p) in {-1, +1}`.
    """
    prod = 1.0
    for p in primes_le_C3:
        if p < 5:
            continue
        r = E % p
        if r == 0:
            continue
        leg_raw = mod_pow_iter(r, (p - 1) // 2, p)
        leg = 1 if leg_raw == 1 else -1
        prod *= (p - 2 - leg) / (p - 1)
    return prod


def pi_lo_dusart(x: float) -> float:
    """Piecewise Dusart (2010) Thm 6.9 / Rosser-Schoenfeld lower bound for `pi(x)` (0 mismatches on [17, 10^7])."""
    if x < 17.0:
        return 0.0
    lx = math.log(x)
    if x >= 88789.0:
        return (x / lx) * (1.0 + 1.0 / lx + 2.0 / (lx * lx))
    if x >= 599.0:
        return (x / lx) * (1.0 + 1.0 / lx)
    return x / lx


def pi_hi_dusart(x: float) -> float:
    """Piecewise Dusart (2010) Prop 6.8 upper bound for `pi(x)` (0 mismatches on [2, 10^7])."""
    if x < 2.0:
        return 0.0
    lx = math.log(x)
    if x >= 2953652287.0:
        return (x / lx) * (1.0 + 1.0 / lx + 2.334 / (lx * lx))
    if x >= 355991.0:
        return (x / lx) * (1.0 + 1.0 / lx + 2.51 / (lx * lx))
    return (x / lx) * (1.0 + 1.2762 / lx)


def verify_dusart_bounds_on_space1(sp: EFTSpace, op_counts: Dict[str, int]) -> Dict[str, Any]:
    """Audit piecewise Dusart (2010) lower/upper bounds against Space #1 `pi(x)` on 750+ checkpoints."""
    pts = sorted(
        {int(17 * ((10_000_000 / 17.0) ** (i / 749))) for i in range(750)}
        | {17, 599, 5393, 88783, 88789, 355991, 1000000, 5000000, 10000000}
    )
    mismatches = 0
    for x in pts:
        px = sp.pi(x)
        op_counts["dusart_space1_bound_checks"] += 1
        op_counts["space1_prime_bank_reads"] += 1
        if not (pi_lo_dusart(float(x)) <= px <= pi_hi_dusart(float(x))):
            mismatches += 1
    return {
        "checkpoints_verified": len(pts),
        "mismatches": mismatches,
        "all_exact": (mismatches == 0),
    }


def compute_abel_24m1_dusart_ceiling(
    E: int,
    op_counts: Dict[str, int],
    bins_per_zone: int = 96,
) -> Dict[str, Any]:
    """Unconditional `24-M1` discrete Abel-summation + Dusart (2010) upper ceiling for `lambda_L + lambda_U`.

    Verifies exact `Fraction` Abel summation-by-parts identity (`discrete_abel_summation_by_parts`)
    across monotone non-increasing reciprocal bin envelopes on Zone 1 `(C_3, sqrt(M)]` and
    Zone 2 `(sqrt(M), sqrt(E)]`.
    """
    M = E / 2.0
    C3 = E ** (1.0 / 3.0)
    sqM = math.sqrt(M)
    sqE = math.sqrt(E)

    z1_grid = [C3 * ((sqM / C3) ** (i / bins_per_zone)) for i in range(bins_per_zone + 1)]
    z2_grid = [sqM * ((sqE / sqM) ** (i / bins_per_zone)) for i in range(bins_per_zone + 1)]
    scale_q = 1_000_000
    abel_all_exact = True

    def abel_upper_zone(grid: List[float], fn_bin_hi: Any) -> float:
        nonlocal abel_all_exact
        K = len(grid) - 1
        w = [max(0.0, fn_bin_hi(grid[j], grid[j + 1])) for j in range(K)]
        for j in range(K - 2, -1, -1):
            if w[j] < w[j + 1]:
                w[j] = w[j + 1]
        b_seq = [Fraction(int(math.ceil(val * scale_q)), scale_q) for val in w]
        pi_t0_lo = Fraction(int(math.floor(pi_lo_dusart(grid[0]) * scale_q)), scale_q)
        A_hi = [
            Fraction(int(math.ceil(pi_hi_dusart(grid[j + 1]) * scale_q)), scale_q) - pi_t0_lo
            for j in range(K)
        ]
        a_seq = [A_hi[0]] + [A_hi[j] - A_hi[j - 1] for j in range(1, K)]
        lhs, rhs = discrete_abel_summation_by_parts(a_seq, b_seq)
        op_counts["abel_24m1_exact_checks"] += 1
        if lhs != rhs:
            abel_all_exact = False
        return float(rhs)

    L_up = abel_upper_zone(z1_grid, lambda a, b: pi_hi_dusart(M / a) - pi_lo_dusart(a))
    U1_up = abel_upper_zone(z1_grid, lambda a, b: pi_hi_dusart(E / a) - pi_lo_dusart(M / b))
    U2_up = abel_upper_zone(z2_grid, lambda a, b: pi_hi_dusart(E / a) - pi_lo_dusart(a))
    U_up = U1_up + U2_up

    pi_M_lo = pi_lo_dusart(M)
    pi_ME_lo = pi_lo_dusart(E) - pi_hi_dusart(M)
    lam_L_up = L_up / (pi_M_lo + L_up)
    lam_U_up = U_up / (pi_ME_lo + U_up)
    lam_sum_up = lam_L_up + lam_U_up
    return {
        "abel_upper_L": lam_L_up,
        "abel_upper_U": lam_U_up,
        "abel_upper_sum": lam_sum_up,
        "abel_margin": 1.0 - lam_sum_up,
        "abel_kappa_crit": 1.0 / lam_sum_up,
        "abel_identity_exact": abel_all_exact,
    }


def build_subchannel_label(r_lo: int, E: int) -> str:
    r_hi = (E - r_lo) % 12
    a, b = (r_lo, r_hi) if r_lo <= r_hi else (r_hi, r_lo)
    return f"(R{a},R{b})"


def evaluate_single_target_report(
    meta: Dict[str, Any],
    c: Dict[str, Any],
    primes_le_10k: Sequence[int],
    small_odd_5_47: Sequence[int],
    op_counts: Dict[str, int],
) -> Tuple[Dict[str, Any], Dict[str, Any]]:
    """Assemble full Pass 2 target report + raw summary tuple for any target E."""
    E = meta["E"]
    r12 = E % 12
    rm = RAIL_META[r12]
    fac = factorize_via_bank(E, primes_le_10k)
    avoids_5_47 = all((E % p) != 0 for p in small_odd_5_47)
    s2_val = singular_series_s2(fac)

    C_3 = c["C_3"]
    primes_le_C3 = [p for p in primes_le_10k if p <= C_3]
    p_mir = eft_mirror_rough_prediction(E, primes_le_C3)
    p_sq = eft_quadratic_square_predictor(E, primes_le_C3)
    op_counts["p_sq_character_checks"] += 1

    S_c = c["S_c"]
    L_cd = c["L_cd"]
    U_cd = c["U_cd"]
    PAPA = c["PAPA"]
    P2_P2 = c["P2_P2"]
    R_L_raw = c["R_L_raw"]
    L_raw = c["L_raw"]
    R_U_raw = c["R_U_raw"]
    U_raw = c["U_raw"]

    lambda_L = L_raw / R_L_raw
    lambda_U = U_raw / R_U_raw
    lambda_sum = lambda_L + lambda_U
    emp_L_over_Sc = L_cd / S_c
    emp_U_over_Sc = U_cd / S_c
    emp_union_ratio = (L_cd + U_cd) / S_c
    emp_zero_ovl_margin = 1.0 - emp_union_ratio
    kappa_L = emp_L_over_Sc / lambda_L
    kappa_U = emp_U_over_Sc / lambda_U
    sigma_L = L_cd / L_raw
    sigma_U = U_cd / U_raw
    u_z2_share = c["U_z2_cd"] / U_cd if U_cd > 0 else 0.0
    sqa_tot = c["sqa_lo"] + c["sqa_hi"]
    sqa_share = sqa_tot / S_c

    # Upgrade 1: 24-M1 Dusart/Abel unconditional ceiling at scale E
    abel_ceil = compute_abel_24m1_dusart_ceiling(E, op_counts, bins_per_zone=96)
    below_abel_ceiling = (
        abel_ceil["abel_identity_exact"]
        and abel_ceil["abel_upper_sum"] < ASYMPTOTIC_LAMBDA_SUM
        and lambda_sum < abel_ceil["abel_upper_sum"]
        and emp_union_ratio < abel_ceil["abel_upper_sum"]
    )

    # Upgrade 1: Per-block B0..B4 kappa_L^(b), kappa_U^(b) & exact Fraction weighted reconstruction
    blocks_out: Dict[str, Any] = {}
    per_block_kappas: List[float] = []
    recon_frac = Fraction(0, 1)
    lam_L_sum_frac = Fraction(0, 1)
    lam_U_sum_frac = Fraction(0, 1)
    for b_idx, bname in enumerate(BLOCK_NAMES):
        bd = c["blocks"][b_idx]
        b_L_raw = bd["L_raw"]
        b_U_raw = bd["U_raw"]
        b_L_cd = bd["L_cd"]
        b_U_cd = bd["U_cd"]
        lam_L_b_f = Fraction(b_L_raw, R_L_raw)
        lam_U_b_f = Fraction(b_U_raw, R_U_raw)
        lam_L_sum_frac += lam_L_b_f
        lam_U_sum_frac += lam_U_b_f

        if b_L_raw > 0:
            kL_b_f = Fraction(b_L_cd, S_c) / lam_L_b_f
            kL_b_val: Any = round(float(kL_b_f), 6)
            per_block_kappas.append(float(kL_b_f))
            recon_frac += kL_b_f * lam_L_b_f
            op_counts["per_block_kappa_checks"] += 1
        else:
            kL_b_val = None
            if b_L_cd != 0:
                recon_frac += Fraction(b_L_cd, S_c)

        if b_U_raw > 0:
            kU_b_f = Fraction(b_U_cd, S_c) / lam_U_b_f
            kU_b_val: Any = round(float(kU_b_f), 6)
            per_block_kappas.append(float(kU_b_f))
            recon_frac += kU_b_f * lam_U_b_f
            op_counts["per_block_kappa_checks"] += 1
        else:
            kU_b_val = None

        blocks_out[bname] = {
            "prime_count": bd["prime_count"],
            "q_range": bd["q_range"],
            "Q_range": bd["Q_range"],
            "L_raw": b_L_raw,
            "U_raw": b_U_raw,
            "L_cd": b_L_cd,
            "U_cd": b_U_cd,
            "L_sqa": bd["L_sqa"],
            "U_sqa": bd["U_sqa"],
            "lambda_L_block": round(float(lam_L_b_f), 6),
            "lambda_U_block": round(float(lam_U_b_f), 6),
            "kappa_L_block": kL_b_val,
            "kappa_U_block": kU_b_val,
            "sigma_L": round(b_L_cd / b_L_raw, 6) if b_L_raw > 0 else None,
            "sigma_U": round(b_U_cd / b_U_raw, 6) if b_U_raw > 0 else None,
        }

    per_block_recon_exact = (
        recon_frac == Fraction(L_cd + U_cd, S_c)
        and lam_L_sum_frac == Fraction(L_raw, R_L_raw)
        and lam_U_sum_frac == Fraction(U_raw, R_U_raw)
    )
    per_block_all_lt_crit = all(k < ASYMPTOTIC_KAPPA_CRIT for k in per_block_kappas)

    # Subchannels & #030 square immunity + P_sq(E) quadratic-character prediction
    sub_dict: Dict[str, Any] = {}
    immune_sq_hits = 0
    sub_sum_sc = 0
    sub_sum_papa = 0
    for r_str, sd in c["subchannels"].items():
        r_lo = int(r_str)
        lbl = build_subchannel_label(r_lo, E)
        if lbl not in sub_dict:
            sub_dict[lbl] = {
                "S_c": 0,
                "L_cd": 0,
                "U_cd": 0,
                "P2_P2": 0,
                "PAPA": 0,
                "sqa_lo": 0,
                "sqa_hi": 0,
            }
        for fld in ("S_c", "L_cd", "U_cd", "P2_P2", "PAPA", "sqa_lo", "sqa_hi"):
            sub_dict[lbl][fld] += sd[fld]
        sub_sum_sc += sd["S_c"]
        sub_sum_papa += sd["PAPA"]
        if r_lo in rm["immune_x_res12"]:
            immune_sq_hits += sd["sqa_lo"] + sd["sqa_hi"]
    for lbl, sd in sub_dict.items():
        sd["union_ratio"] = round((sd["L_cd"] + sd["U_cd"]) / sd["S_c"], 6)
        sd["zero_square_lane"] = (sd["sqa_lo"] == 0 and sd["sqa_hi"] == 0)

    if rm["has_r1_lane"]:
        sqa_lo_pred = c["z1_prime_count"] * p_sq
        sqa_hi_pred = c["z2_prime_count"] * p_sq
        sqa_lo_ratio = round(c["sqa_lo"] / sqa_lo_pred, 4) if sqa_lo_pred > 0 else None
        sqa_hi_ratio = round(c["sqa_hi"] / sqa_hi_pred, 4) if sqa_hi_pred > 0 else None
    else:
        sqa_lo_pred = 0.0
        sqa_hi_pred = 0.0
        sqa_lo_ratio = None
        sqa_hi_ratio = None

    sqa_cap_ok = (
        c["sqa_lo"] <= c["z1_prime_count"]
        and c["sqa_hi"] <= c["z2_prime_count"]
        and c["sqa_z1_hi"] == 0
        and immune_sq_hits == 0
        and (
            (not rm["has_zero_sq_lane"])
            or any(sd["zero_square_lane"] for sd in sub_dict.values())
        )
    )

    # #169 Mirrored Gram verification
    head_gram_ok = True
    head_gram_out: Dict[str, Any] = {}
    gram_errors = 0
    for hg in c["head_grams"]:
        rk = exact_rational_rank(hg["G"])
        op_counts["mirrored_gram_169_branch_checks"] += 16
        if hg["branch_mismatches"] != 0 or rk != 1:
            head_gram_ok = False
            gram_errors += 1
        head_gram_out[f"p={hg['p']}"] = {
            "v_p_E": hg["v_p_E"],
            "exact_rank_Q": rk,
            "branch_mismatches": hg["branch_mismatches"],
            "G_00": hg["G"][0][0],
        }

    late_gram_ok = True
    late_gram_out: Dict[str, Any] = {}
    for lg in c["late_grams"]:
        rk = exact_rational_rank(lg["G"])
        op_counts["mirrored_gram_169_branch_checks"] += 16
        cw_sum = (
            lg["lower_r0_wall"]
            + lg["k0_interior"]
            + lg["upper_r0_wall"]
            + lg["k1_interior"]
        )
        depth2_ok = (lg["G"][2][0] == lg["N_L_v2"] and lg["G"][0][2] == lg["N_R_v2"])
        if (
            lg["branch_mismatches"] != 0
            or rk > 2
            or (not lg["zero_block_all_zero"])
            or (not depth2_ok)
            or lg["carry_wall_errors"] != 0
            or cw_sum != S_c
        ):
            late_gram_ok = False
            gram_errors += 1
        late_gram_out[f"q={lg['p']}"] = {
            "zone": "Z1_Bilateral" if lg["p"] <= c["sqrt_M"] else "Z2_UpperOnly",
            "exact_rank_Q": rk,
            "branch_mismatches": lg["branch_mismatches"],
            "zero_block_all_zero": lg["zero_block_all_zero"],
            "G_00": lg["G"][0][0],
            "depth2_sq_L": lg["N_L_v2"],
            "depth2_sq_R": lg["N_R_v2"],
            "carry_wall_errors": lg["carry_wall_errors"],
            "carry_wall_sum_ok": (cw_sum == S_c),
        }

    z2_lpf_ok = (c["z2_lpf_rank1_errors"] == 0 and c["z2_lpf_rank1_checked"] == c["z2_prime_count"])

    # 3-channel shielded cofactor split exactness
    shld_3ch_sum_ok = (
        c["p2p2_shld_cofactor_collisions"]
        == c["shld_q1_eq_q2"] + c["shld_u1_eq_q2"] + c["shld_u1_eq_u2"]
        and c["shld_q1_eq_q2"] == c["shld_same_q_collisions"]
    )

    # Paired EFT-ON vs EFT-OFF ablations
    off_unscreened = c["unscreened_bilat_sum"]
    off_crude_unsplit = (L_raw + U_raw) / R_L_raw + (L_raw + U_raw) / R_U_raw
    gpf_dbl_tot = c["gpf_dbl_L"] + c["gpf_dbl_U"]
    off_raw_div = (L_cd + U_cd + gpf_dbl_tot + c["late_prime_self_L"]) / S_c
    off_sym_clone = (2.0 * U_cd) / S_c

    eft_on_beats_all_off = (
        emp_union_ratio < ASYMPTOTIC_LAMBDA_SUM
        and emp_union_ratio < 1.0
        and below_abel_ceiling
        and off_unscreened > 1.0
        and off_crude_unsplit > 1.0
        and emp_union_ratio < off_raw_div
        and emp_union_ratio < off_sym_clone
    )

    conservation_ok = (
        PAPA == S_c - L_cd - U_cd + P2_P2
        and PAPA + c["PA_P2"] + c["P2_PA"] + P2_P2 == S_c
        and sub_sum_sc == S_c
        and sub_sum_papa == PAPA
        and c["L_z2_cd"] == 0
        and c["cofactor_cons_errors"] == 0
        and per_block_recon_exact
        and per_block_all_lt_crit
    )
    cocycle_084_ok = (
        c["recip_rail_errors"] == 0
        and c["cocycle_084_errors"] == 0
        and c["unsh_q_lock_errors"] == 0
        and c["unsh_same_q_collisions"] == 0
        and c["p2p2_unsh_shared_factor_hits"] == 0
        and shld_3ch_sum_ok
    )
    target_ok = (
        avoids_5_47
        and conservation_ok
        and cocycle_084_ok
        and sqa_cap_ok
        and head_gram_ok
        and late_gram_ok
        and z2_lpf_ok
        and eft_on_beats_all_off
    )

    op_counts["six_rail_chords_verified"] += S_c
    op_counts["omc_defect_084_calls"] += 2 * (c["z1_prime_count"] + c["z2_prime_count"])
    op_counts["reciprocal_quotient_rail_084_checks"] += c["recip_rail_checks"]
    op_counts["borrow_carry_cocycle_084_checks"] += c["cocycle_084_checks"]
    op_counts["bilateral_r0_lock_084_checks"] += c["unsh_q_lock_checks"]
    op_counts["c3_inv_flicker_checks"] += c["c3_inv_flicker_checks"]
    op_counts["z2_lpf_rank1_checks"] += c["z2_lpf_rank1_checked"]

    report = {
        "shard": meta["shard"],
        "band": meta["band"],
        "parity_b3": meta["parity_b3"],
        "rail": rm["rail"],
        "rail_rem": r12,
        "arrangement": rm["arrangement"],
        "E": E,
        "M": c["M"],
        "factorization": format_factorization(fac),
        "avoids_5_to_47": avoids_5_47,
        "S2_singular_series": round(s2_val, 6),
        "C_3": C_3,
        "sqrt_M": c["sqrt_M"],
        "sqrt_E": c["sqrt_E"],
        "late_divisors_of_E": c["late_divisors"],
        "target_all_checks_ok": target_ok,
        "carrier_and_birth_horizon": {
            "A_ge7": c["A_ge7"],
            "S_c": S_c,
            "PAPA": PAPA,
            "PA_P2": c["PA_P2"],
            "P2_PA": c["P2_PA"],
            "P2_P2": P2_P2,
            "L_cd": L_cd,
            "U_cd": U_cd,
            "L_z1_cd": c["L_z1_cd"],
            "L_z2_cd": c["L_z2_cd"],
            "U_z1_cd": c["U_z1_cd"],
            "U_z2_cd": c["U_z2_cd"],
            "U_z2_share_of_U": round(u_z2_share, 6),
            "R_L_raw": R_L_raw,
            "L_raw": L_raw,
            "R_U_raw": R_U_raw,
            "U_raw": U_raw,
            "lambda_L": round(lambda_L, 6),
            "lambda_U": round(lambda_U, 6),
            "lambda_sum": round(lambda_sum, 6),
            "abel_24m1_ceiling_L": round(abel_ceil["abel_upper_L"], 6),
            "abel_24m1_ceiling_U": round(abel_ceil["abel_upper_U"], 6),
            "abel_24m1_ceiling_sum": round(abel_ceil["abel_upper_sum"], 6),
            "below_abel_24m1_ceiling": below_abel_ceiling,
            "emp_L_over_Sc": round(emp_L_over_Sc, 6),
            "emp_U_over_Sc": round(emp_U_over_Sc, 6),
            "emp_union_ratio": round(emp_union_ratio, 6),
            "emp_zero_overlap_margin": round(emp_zero_ovl_margin, 6),
            "emp_PAPA_share": round(PAPA / S_c, 6),
            "emp_P2P2_overlap_share": round(P2_P2 / S_c, 6),
            "kappa_L": round(kappa_L, 6),
            "kappa_U": round(kappa_U, 6),
            "per_block_kappa_range": [round(min(per_block_kappas), 6), round(max(per_block_kappas), 6)],
            "per_block_kappa_all_lt_1_2213": per_block_all_lt_crit,
            "per_block_weighted_recon_exact": per_block_recon_exact,
            "sigma_L_emp": round(sigma_L, 6),
            "sigma_U_emp": round(sigma_U, 6),
            "P_mir_eft": round(p_mir, 6),
            "quotient_blocks": blocks_out,
        },
        "cocycle_084_and_disjointness": {
            "z1_prime_count": c["z1_prime_count"],
            "z2_prime_count": c["z2_prime_count"],
            "recip_rail_checks": c["recip_rail_checks"],
            "recip_rail_errors": c["recip_rail_errors"],
            "cocycle_084_checks": c["cocycle_084_checks"],
            "cocycle_084_errors": c["cocycle_084_errors"],
            "unsh_q_lock_checks": c["unsh_q_lock_checks"],
            "unsh_q_lock_errors": c["unsh_q_lock_errors"],
            "unsh_same_q_collisions": c["unsh_same_q_collisions"],
            "shld_same_q_collisions": c["shld_same_q_collisions"],
            "p2p2_unsh_shared_factor_hits": c["p2p2_unsh_shared_factor_hits"],
            "p2p2_shld_cofactor_collisions": c["p2p2_shld_cofactor_collisions"],
            "shld_q1_eq_q2": c["shld_q1_eq_q2"],
            "shld_u1_eq_q2": c["shld_u1_eq_q2"],
            "shld_u1_eq_u2": c["shld_u1_eq_u2"],
            "shld_3channel_sum_ok": shld_3ch_sum_ok,
            "cofactor_cons_errors": c["cofactor_cons_errors"],
        },
        "square_immunity_030_and_gram_169": {
            "sqa_lo": c["sqa_lo"],
            "sqa_hi": c["sqa_hi"],
            "sqa_z1_hi": c["sqa_z1_hi"],
            "sqa_share_of_Sc": round(sqa_share, 7),
            "P_sq_eft": round(p_sq, 6),
            "sqa_lo_pred": round(sqa_lo_pred, 2),
            "sqa_hi_pred": round(sqa_hi_pred, 2),
            "sqa_lo_obs_over_pred": sqa_lo_ratio,
            "sqa_hi_obs_over_pred": sqa_hi_ratio,
            "has_zero_sq_lane": rm["has_zero_sq_lane"],
            "immune_rail_sq_hits": immune_sq_hits,
            "sqa_cap_ok": sqa_cap_ok,
            "subchannels": sub_dict,
            "head_gram_rank1_ok": head_gram_ok,
            "head_gram_summary": head_gram_out,
            "late_gram_ok": late_gram_ok,
            "late_gram_samples": late_gram_out,
            "z2_lpf_rank1_checked": c["z2_lpf_rank1_checked"],
            "z2_lpf_rank1_ok": z2_lpf_ok,
        },
        "ablation": {
            "eft_on_union_ratio": round(emp_union_ratio, 6),
            "eft_on_zero_overlap_margin": round(emp_zero_ovl_margin, 6),
            "eft_off_unscreened_5_sqE_ratio": round(off_unscreened, 6),
            "eft_off_crude_unsplit_ratio": round(off_crude_unsplit, 6),
            "eft_off_raw_div_gpf_dbl_ratio": round(off_raw_div, 6),
            "eft_off_gpf_dbl_count": gpf_dbl_tot,
            "eft_off_sym_clone_2U_ratio": round(off_sym_clone, 6),
            "eft_on_beats_all_off": eft_on_beats_all_off,
        },
    }
    raw_stats = {
        "target_ok": target_ok,
        "emp_union_ratio": emp_union_ratio,
        "emp_zero_ovl_margin": emp_zero_ovl_margin,
        "lambda_sum": lambda_sum,
        "abel_upper_sum": abel_ceil["abel_upper_sum"],
        "below_abel_ceiling": below_abel_ceiling,
        "kappa_L": kappa_L,
        "kappa_U": kappa_U,
        "per_block_kappas": per_block_kappas,
        "per_block_recon_exact": per_block_recon_exact,
        "off_unscreened": off_unscreened,
        "off_crude_unsplit": off_crude_unsplit,
        "off_raw_div": off_raw_div,
        "off_sym_clone": off_sym_clone,
        "gram_errors": gram_errors,
        "errors_084": c["recip_rail_errors"] + c["cocycle_084_errors"] + c["unsh_q_lock_errors"],
    }
    return report, raw_stats


def run_dynamic_j1_step12_audit(
    helper: Path,
    sp: EFTSpace,
    primes_le_10k: Sequence[int],
    op_counts: Dict[str, int],
) -> Dict[str, Any]:
    """Upgrade 2: True dynamic `#084` `J1` `E -> E + 12` same-rail stepping & `#088` zero-persistence
    across all 6 Mod-12 rails at `100M` + 1 `1M` parity pair verified against `OMCMURShieldEngine`.
    """
    step_es = [str(e) for _, e in DYNAMIC_STEP12_ES]
    proc = subprocess.run(
        [str(helper), "--step12", str(PRIME_BANK_BIN), *step_es],
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"C++17 --step12 failed (rc={proc.returncode}):\n{proc.stderr}")
    raw_list: List[Dict[str, Any]] = json.loads(proc.stdout)
    raw_by_E1 = {int(r["E1"]): r for r in raw_list}

    transitions_out: List[Dict[str, Any]] = []
    all_pairs_ok = True
    tot_wall_rot = 0
    tot_wall_err = 0
    tot_cj_checks = 0
    tot_cj_err = 0
    tot_shared_u = 0
    tot_co_blocks = 0
    max_dk_100m = 0.0

    for label, E1 in DYNAMIC_STEP12_ES:
        d = raw_by_E1[E1]
        E2 = d["E2"]
        rm = RAIL_META[E1 % 12]
        fac2 = factorize_via_bank(E2, primes_le_10k)

        w_bal_ok = (
            (d["W2"] - d["W1"]) == (d["W_Rel"] - d["W_Blk"]) + (d["W_Ent"] - d["W_Ext"])
            and d["W1"] == d["W_persisted"] + d["W_Blk"] + d["W_Ext"]
            and d["W2"] == d["W_persisted"] + d["W_Rel"] + d["W_Ent"]
        )
        sc_bal_ok = (
            (d["S_c_E2"] - d["S_c_E1"]) == (d["Sc_Rel"] - d["Sc_Blk"]) + (d["Sc_Ent"] - d["Sc_Ext"])
            and d["S_c_E1"] == d["Sc_persisted"] + d["Sc_Blk"] + d["Sc_Ext"]
            and d["S_c_E2"] == d["Sc_persisted"] + d["Sc_Rel"] + d["Sc_Ent"]
        )

        # Coupling stability across E1 -> E2 = E1 + 12
        lam_L1 = d["L_raw_E1"] / d["R_L_raw_E1"]
        lam_U1 = d["U_raw_E1"] / d["R_U_raw_E1"]
        lam_L2 = d["L_raw_E2"] / d["R_L_raw_E2"]
        lam_U2 = d["U_raw_E2"] / d["R_U_raw_E2"]
        kL1 = (d["L_cd_E1"] / d["S_c_E1"]) / lam_L1
        kU1 = (d["U_cd_E1"] / d["S_c_E1"]) / lam_U1
        kL2 = (d["L_cd_E2"] / d["S_c_E2"]) / lam_L2
        kU2 = (d["U_cd_E2"] / d["S_c_E2"]) / lam_U2
        ur1 = (d["L_cd_E1"] + d["U_cd_E1"]) / d["S_c_E1"]
        ur2 = (d["L_cd_E2"] + d["U_cd_E2"]) / d["S_c_E2"]
        dkL = kL2 - kL1
        dkU = kU2 - kU1
        if E1 >= 50_000_000:
            max_dk_100m = max(max_dk_100m, abs(dkL), abs(dkU))

        pair_ok = (
            d["wall_rotation_errors"] == 0
            and d["dynamic_carry_jump_errors"] == 0
            and d["late_owner_co_blocks"] == 0
            and d["upper_cross_div_errors"] == 0
            and w_bal_ok
            and sc_bal_ok
            and kL1 < ASYMPTOTIC_KAPPA_CRIT
            and kU1 < ASYMPTOTIC_KAPPA_CRIT
            and kL2 < ASYMPTOTIC_KAPPA_CRIT
            and kU2 < ASYMPTOTIC_KAPPA_CRIT
            and ur2 < ASYMPTOTIC_LAMBDA_SUM
        )
        if not pair_ok:
            all_pairs_ok = False

        tot_wall_rot += d["wall_rotation_checks"]
        tot_wall_err += d["wall_rotation_errors"]
        tot_cj_checks += d["dynamic_carry_jump_checks"]
        tot_cj_err += d["dynamic_carry_jump_errors"]
        tot_shared_u += d["shared_upper_comp_chords"]
        tot_co_blocks += d["late_owner_co_blocks"]

        op_counts["dynamic_j1_step12_wall_rotations"] += d["wall_rotation_checks"]
        op_counts["dynamic_j1_carry_jump_checks"] += d["dynamic_carry_jump_checks"]
        op_counts["dynamic_088_zero_persistence_pairs"] += d["shared_upper_comp_chords"]

        transitions_out.append(
            {
                "label": label,
                "rail": rm["rail"],
                "arrangement": rm["arrangement"],
                "E1": E1,
                "E2": E2,
                "factorization_E2": format_factorization(fac2),
                "pair_all_checks_ok": pair_ok,
                "wall_rotation_checks": d["wall_rotation_checks"],
                "wall_rotation_errors": d["wall_rotation_errors"],
                "wraparound_primes_Q_plus_1": d["wraparound_primes"],
                "dynamic_carry_jump_checks": d["dynamic_carry_jump_checks"],
                "dynamic_carry_jump_errors": d["dynamic_carry_jump_errors"],
                "shared_upper_comp_chords": d["shared_upper_comp_chords"],
                "late_owner_co_blocks": d["late_owner_co_blocks"],
                "upper_cross_div_errors": d["upper_cross_div_errors"],
                "papa_transfer": {
                    "W1": d["W1"],
                    "W2": d["W2"],
                    "Delta_W": d["W2"] - d["W1"],
                    "persisted": d["W_persisted"],
                    "Rel": d["W_Rel"],
                    "Blk": d["W_Blk"],
                    "Ent_W": d["W_Ent"],
                    "Ext_W": d["W_Ext"],
                    "balance_exact": w_bal_ok,
                },
                "Sc_transfer": {
                    "S_c_E1": d["S_c_E1"],
                    "S_c_E2": d["S_c_E2"],
                    "Delta_Sc": d["S_c_E2"] - d["S_c_E1"],
                    "persisted": d["Sc_persisted"],
                    "Rel": d["Sc_Rel"],
                    "Blk": d["Sc_Blk"],
                    "Ent": d["Sc_Ent"],
                    "Ext": d["Sc_Ext"],
                    "balance_exact": sc_bal_ok,
                },
                "coupling_stability": {
                    "union_ratio_E1": round(ur1, 6),
                    "union_ratio_E2": round(ur2, 6),
                    "kappa_L_E1": round(kL1, 6),
                    "kappa_U_E1": round(kU1, 6),
                    "kappa_L_E2": round(kL2, 6),
                    "kappa_U_E2": round(kU2, 6),
                    "delta_kappa_L": round(dkL, 6),
                    "delta_kappa_U": round(dkU, 6),
                },
            }
        )

    # Cross-check 1M parity pair (999,968 -> 999,980, M = 499,984 -> 499,990) against OMCMURShieldEngine!
    omc = OMCMURShieldEngine(sp)
    E1_m1 = 999968
    M1_m1 = E1_m1 // 2
    esr_steps: List[Dict[str, Any]] = []
    tot_gain = 0
    tot_loss = 0
    tot_ent = 0
    esr_all_ok = True
    for j in range(6):
        st = omc.esr6_step_balance(M1_m1 + j)
        op_counts["omc_esr6_step_balance_calls"] += 1
        op_counts["space1_prime_bank_reads"] += 1
        tot_gain += st["gain"]
        tot_loss += st["loss"]
        tot_ent += st["entrant"]
        if not (st["esr6_balance_exact"] and st["zero_persistence_exact"]):
            esr_all_ok = False
        esr_steps.append(
            {
                "M": st["M"],
                "G_M": st["G_M"],
                "G_M_plus_1": st["G_M_plus_1"],
                "gain": st["gain"],
                "loss": st["loss"],
                "entrant": st["entrant"],
                "esr6_balance_exact": st["esr6_balance_exact"],
                "zero_persistence_exact": st["zero_persistence_exact"],
            }
        )

    G_start = esr_steps[0]["G_M"]
    G_end = esr_steps[-1]["G_M_plus_1"]
    telescope_exact = (G_end - G_start == tot_gain + tot_ent - tot_loss)

    # Exact reconciliation with S_c PA-PA (x >= 7) by accounting for x in {3, 5}
    small_1 = sum(1 for p in (3, 5) if sp.is_prime(E1_m1 - p))
    small_2 = sum(1 for p in (3, 5) if sp.is_prime(E1_m1 + 12 - p))
    d1m = raw_by_E1[E1_m1]
    w_reconcile_exact = (G_start == d1m["W1"] + small_1 and G_end == d1m["W2"] + small_2)

    ratchet = omc.j1_one_arm_ratchet_retention(M1_m1, 6)
    ratchet_ret_float = float(ratchet["retention_frac"])
    ratchet_ok = (ratchet_ret_float > 0.9999 and ratchet["primes_preserved_verbatim"] > 0)

    omc_parity_ok = esr_all_ok and telescope_exact and w_reconcile_exact and ratchet_ok
    if not omc_parity_ok:
        all_pairs_ok = False

    return {
        "summary": {
            "pairs_tested": len(transitions_out),
            "all_pairs_ok": all_pairs_ok,
            "total_wall_rotation_checks": tot_wall_rot,
            "total_wall_rotation_errors": tot_wall_err,
            "total_dynamic_carry_jump_checks": tot_cj_checks,
            "total_dynamic_carry_jump_errors": tot_cj_err,
            "total_shared_upper_comp_chords": tot_shared_u,
            "total_late_owner_co_blocks": tot_co_blocks,
            "max_abs_delta_kappa_100M": round(max_dk_100m, 6),
        },
        "omc_engine_1m_parity": {
            "E1": E1_m1,
            "E2": E1_m1 + 12,
            "M1": M1_m1,
            "M2": M1_m1 + 6,
            "esr6_6step_all_exact": esr_all_ok,
            "esr6_6step_telescope_exact": telescope_exact,
            "G_start_all_odd": G_start,
            "G_end_all_odd": G_end,
            "small_3_5_witnesses_E1": small_1,
            "small_3_5_witnesses_E2": small_2,
            "papa_W_reconciles_exact": w_reconcile_exact,
            "j1_ratchet_core_len": ratchet["core_len"],
            "j1_ratchet_overlap_len": ratchet["overlap_len"],
            "j1_ratchet_retention": round(ratchet_ret_float, 8),
            "j1_ratchet_primes_preserved": ratchet["primes_preserved_verbatim"],
            "all_exact": omc_parity_ok,
            "esr6_steps": esr_steps,
        },
        "transitions_7": transitions_out,
    }


def run_python_space1_1m_parity_audit(
    sp: EFTSpace,
    cpp_by_E: Dict[int, Dict[str, Any]],
    op_counts: Dict[str, int],
) -> Dict[str, Any]:
    """Independent pure-Python Space #1 `cardinal_spine.bin` direct audit on all 6 rails at ~1M."""
    m1_Es = [999996, 999954, 999926, 999898, 999976, 999968]
    checked = 0
    mismatches = 0
    details: List[Dict[str, Any]] = []

    for E in m1_Es:
        M = E // 2
        e_mod6 = E % 6
        C_3 = cpp_by_E[E]["C_3"]
        sqrt_M = isqrt_exact(M)
        head_primes = sp.primes_in_range(2, C_3)
        op_counts["space1_prime_bank_reads"] += len(head_primes)

        adm_r6 = (1, 5) if e_mod6 == 0 else ((1,) if e_mod6 == 2 else (5,))
        sc_cnt = 0
        l_cd = 0
        u_cd = 0
        l_z2 = 0
        u_z2 = 0
        p2p2 = 0
        papa = 0
        sqa_lo = 0
        sqa_hi = 0
        r_l_raw = 0
        l_raw = 0
        r_u_raw = 0
        u_raw = 0
        sample_084_left = 60

        for x in range(7, M + 1):
            if (x % 6) not in adm_r6:
                continue
            y = E - x
            ox = sp.min_owner(x)
            oy = sp.min_owner(y)
            px = sp.is_prime(x)
            py = sp.is_prime(y)
            op_counts["space1_cardinal_reads"] += 4

            x_clear = px or (ox > C_3)
            y_clear = py or (oy > C_3)
            if x_clear:
                r_l_raw += 1
                if not px:
                    l_raw += 1
            if y_clear:
                r_u_raw += 1
                if not py:
                    u_raw += 1

            if x_clear and y_clear:
                sc_cnt += 1
                if px and py:
                    papa += 1
                elif px and not py:
                    u_cd += 1
                    if oy > sqrt_M:
                        u_z2 += 1
                    if oy * oy == y:
                        sqa_hi += 1
                elif (not px) and py:
                    l_cd += 1
                    if ox > sqrt_M:
                        l_z2 += 1
                    if ox * ox == x:
                        sqa_lo += 1
                else:
                    l_cd += 1
                    u_cd += 1
                    p2p2 += 1
                    if ox > sqrt_M:
                        l_z2 += 1
                    if oy > sqrt_M:
                        u_z2 += 1
                    if ox * ox == x:
                        sqa_lo += 1
                    if oy * oy == y:
                        sqa_hi += 1

                if sample_084_left > 0 and ((not px) or (not py)):
                    sample_084_left -= 1
                    q = ox if (not px) else oy
                    dq = omc_defect(E, q)
                    (Q_q, r_q), (q_back, r_back) = reciprocal_quotient_rail(E, q)
                    dec = omc_defect_decode(q, Q_q, dq)
                    _, k1 = prime_ex_carry_pair(q, x, y)
                    q_comp, r_comp = qr_complement_borrow(q, E, x)
                    ws = wave_shear_quotient_witness(12, q, x)
                    op_counts["omc_defect_084_calls"] += 2
                    op_counts["reciprocal_quotient_rail_084_checks"] += 1
                    op_counts["wave_shear_010_013_checks"] += 1
                    if (
                        dec != E
                        or q_back != q
                        or r_back != r_q
                        or q_comp != (y // q)
                        or r_comp != (y % q)
                        or ws["A"] * ws["t_wave"] + ws["r_slot"] != x
                        or ws["d"] * ws["u_cof"] + ws["rem"] != x
                        or (Q_q // q) != (x // q) // q + (y // q) // q + k1
                    ):
                        mismatches += 1
                    if sample_084_left >= 55:
                        if inv_flicker_prime_bank_prod(head_primes, x) != 1:
                            mismatches += 1
                        if inv_flicker_prime_bank_prod(head_primes, y) != 1:
                            mismatches += 1
                        op_counts["c3_inv_flicker_python_checks"] += 2

        c = cpp_by_E[E]
        exact_match = (
            sc_cnt == c["S_c"]
            and l_cd == c["L_cd"]
            and u_cd == c["U_cd"]
            and papa == c["PAPA"]
            and p2p2 == c["P2_P2"]
            and l_z2 == c["L_z2_cd"]
            and u_z2 == c["U_z2_cd"]
            and r_l_raw == c["R_L_raw"]
            and l_raw == c["L_raw"]
            and r_u_raw == c["R_U_raw"]
            and u_raw == c["U_raw"]
            and sqa_lo == c["sqa_lo"]
            and sqa_hi == c["sqa_hi"]
        )
        checked += 1
        if not exact_match:
            mismatches += 1
        details.append({"E": E, "exact_match": exact_match, "S_c": sc_cnt, "PAPA": papa})

    return {
        "targets_checked": checked,
        "discrepancies": mismatches,
        "all_exact": (mismatches == 0),
        "details": details,
    }


def run_python_100m_independent_spot_audit(
    sp: EFTSpace,
    cpp_by_E: Dict[int, Dict[str, Any]],
    op_counts: Dict[str, int],
) -> Dict[str, Any]:
    """Independent pure-Python exact recomputation of Zone-2 (`B0_Z2_UpperOnly`) + `#084`
    reciprocal quotient rails on `50M`, `2^26`, and `100M` targets.
    """
    spot_Es = [49999952, 67108864, 99999948, 99999992]
    discrepancies = 0
    spot_results: List[Dict[str, Any]] = []

    for E in spot_Es:
        c = cpp_by_E[E]
        M = E // 2
        e_mod6 = E % 6
        C_3 = c["C_3"]
        sqrt_M = isqrt_exact(M)
        sqrt_E = isqrt_exact(E)
        adm_r6 = (1, 5) if e_mod6 == 0 else ((1,) if e_mod6 == 2 else (5,))

        head_primes = sp.primes_in_range(5, C_3)
        z2_primes = sp.primes_in_range(sqrt_M + 1, sqrt_E)
        u_max_needed = (E - 7) // (sqrt_M + 1)
        cof_primes = sp.primes_in_range(sqrt_M + 1, u_max_needed)
        op_counts["space1_prime_bank_reads"] += len(head_primes) + len(z2_primes) + len(cof_primes)

        py_z2_u_raw = 0
        py_z2_u_cd = 0
        py_z2_u_sqa = 0
        py_z2_l_raw = 0
        py_rail_err = 0
        py_084_hit_err = 0

        for q in z2_primes:
            dq = omc_defect(E, q)
            (Q_q, r_q), (qb, rb) = reciprocal_quotient_rail(E, q)
            op_counts["omc_defect_084_calls"] += 1
            op_counts["reciprocal_quotient_rail_084_checks"] += 1
            if omc_defect_decode(q, Q_q, dq) != E or qb != q or rb != r_q or not (q <= Q_q < 2 * q):
                py_rail_err += 1
            if r_q > 0:
                d_Q = omc_defect(E, Q_q)
                op_counts["omc_defect_084_calls"] += 1
                if d_Q - dq != Q_q - q:
                    py_rail_err += 1

            if (M // q) >= q:
                py_z2_l_raw += 1

            hi_u = (E - 7) // q
            i0 = bisect.bisect_left(cof_primes, q)
            i1 = bisect.bisect_right(cof_primes, hi_u)
            for idx in range(i0, i1):
                u = cof_primes[idx]
                y = q * u
                if (y % 6) not in adm_r6:
                    continue
                py_z2_u_raw += 1
                x = E - y
                if x <= C_3:
                    x_ok = x in head_primes
                else:
                    x_ok = True
                    for hp in head_primes:
                        if x % hp == 0:
                            x_ok = False
                            break
                if x_ok:
                    py_z2_u_cd += 1
                    if q == u:
                        py_z2_u_sqa += 1
                    if (py_z2_u_cd & 63) == 1:
                        R = M - x
                        bq = midpoint_lower_borrow(M, R, q)
                        cq = midpoint_upper_carry(M, R, q)
                        kM = (2 * (M % q)) // q
                        k0, k1 = prime_ex_carry_pair(q, x, y)
                        op_counts["c3_inv_flicker_python_checks"] += 1
                        if inv_flicker_z(y, q) != 0 or inv_flicker_z(x, q) != 1:
                            py_084_hit_err += 1
                        if r_q > 0 and (bq != 1 - kM or cq != 1 or k0 != 0 or (x // q) + u != Q_q):
                            py_084_hit_err += 1
                        if (Q_q // q) != (x // q) // q + (y // q) // q + k1:
                            py_084_hit_err += 1

        b0 = c["blocks"][0]
        match = (
            py_z2_l_raw == 0
            and py_z2_u_raw == b0["U_raw"]
            and py_z2_u_cd == b0["U_cd"]
            and py_z2_u_sqa == b0["U_sqa"]
            and py_rail_err == 0
            and py_084_hit_err == 0
        )
        if not match:
            discrepancies += 1
        spot_results.append(
            {
                "E": E,
                "z2_primes": len(z2_primes),
                "py_z2_L_raw": py_z2_l_raw,
                "py_z2_U_raw": py_z2_u_raw,
                "py_z2_U_cd": py_z2_u_cd,
                "py_z2_U_sqa": py_z2_u_sqa,
                "py_rail_errors": py_rail_err,
                "py_084_hit_errors": py_084_hit_err,
                "exact_match_cpp": match,
            }
        )

    return {
        "targets_checked": len(spot_Es),
        "discrepancies": discrepancies,
        "all_exact": (discrepancies == 0),
        "details": spot_results,
    }


def verify_bridge3_parity_checkpoints(cpp_by_E: Dict[int, Dict[str, Any]]) -> Dict[str, Any]:
    """Compare all 18 shared 1M/5M/10M UNSH checkpoints bit-for-bit against Bridge 3's receipt."""
    if not BRIDGE3_RECEIPT.is_file():
        return {"available": False, "shared_checkpoints_checked": 0, "discrepancies": 1, "all_exact": False}
    b3 = json.loads(BRIDGE3_RECEIPT.read_text(encoding="utf-8"))
    b3_by_E = {t["E"]: t for t in b3.get("targets_48", []) if t.get("shield_class") == "UNSH"}

    checked = 0
    discrepancies = 0
    mismatched_items: List[Dict[str, Any]] = []
    for meta in MULTI_BIAS_TARGETS:
        if not meta["parity_b3"]:
            continue
        E = meta["E"]
        if E not in b3_by_E:
            discrepancies += 1
            mismatched_items.append({"E": E, "reason": "missing_in_bridge3"})
            continue
        checked += 1
        bt = b3_by_E[E]
        bh = bt["exp2_birth_horizon"]
        sg = bt["exp3_square_and_gram"]
        c = cpp_by_E[E]
        checks = {
            "C_3": (c["C_3"], bt["C_3"]),
            "A_ge7": (c["A_ge7"], bh["A_ge7"]),
            "S_c": (c["S_c"], bh["S_c"]),
            "PAPA": (c["PAPA"], bh["PAPA"]),
            "PA_P2": (c["PA_P2"], bh["PA_P2"]),
            "P2_PA": (c["P2_PA"], bh["P2_PA"]),
            "P2_P2": (c["P2_P2"], bh["P2_P2"]),
            "L_cd": (c["L_cd"], bh["L_cd"]),
            "U_cd": (c["U_cd"], bh["U_cd"]),
            "L_z2_cd": (c["L_z2_cd"], bh["L_z2_cd"]),
            "U_z2_cd": (c["U_z2_cd"], bh["U_z2_cd"]),
            "R_L_raw": (c["R_L_raw"], bh["R_L_raw"]),
            "L_raw": (c["L_raw"], bh["L_raw"]),
            "R_U_raw": (c["R_U_raw"], bh["R_U_raw"]),
            "U_raw": (c["U_raw"], bh["U_raw"]),
            "sqa_lo": (c["sqa_lo"], sg["sqa_lo_tot"]),
            "sqa_hi": (c["sqa_hi"], sg["sqa_hi_tot"]),
        }
        bad = {k: v for k, v in checks.items() if v[0] != v[1]}
        if bad:
            discrepancies += 1
            mismatched_items.append({"E": E, "bad_fields": bad})

    return {
        "available": True,
        "shared_checkpoints_checked": checked,
        "discrepancies": discrepancies,
        "all_exact": (checked == 18 and discrepancies == 0),
        "mismatched_items": mismatched_items,
    }


def main() -> int:
    helper = ensure_cpp_helper_compiled()
    all_single_Es = [t["E"] for t in MULTI_BIAS_TARGETS] + list(SAWTOOTH_BRACKET_ES)
    proc = subprocess.run(
        [str(helper), str(PRIME_BANK_BIN), *[str(e) for e in all_single_Es]],
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"C++17 helper failed (rc={proc.returncode}):\n{proc.stderr}")

    cpp_records: List[Dict[str, Any]] = json.loads(proc.stdout)
    cpp_by_E: Dict[int, Dict[str, Any]] = {int(r["E"]): r for r in cpp_records}

    native_op_counts: Dict[str, int] = {
        "space1_cardinal_reads": 0,
        "space1_prime_bank_reads": 0,
        "six_rail_chords_verified": 0,
        "omc_defect_084_calls": 0,
        "reciprocal_quotient_rail_084_checks": 0,
        "borrow_carry_cocycle_084_checks": 0,
        "bilateral_r0_lock_084_checks": 0,
        "wave_shear_010_013_checks": 0,
        "c3_inv_flicker_checks": 0,
        "c3_inv_flicker_python_checks": 0,
        "mirrored_gram_169_branch_checks": 0,
        "z2_lpf_rank1_checks": 0,
        "abel_24m1_exact_checks": 0,
        "dusart_space1_bound_checks": 0,
        "per_block_kappa_checks": 0,
        "p_sq_character_checks": 0,
        "dynamic_j1_step12_wall_rotations": 0,
        "dynamic_j1_carry_jump_checks": 0,
        "dynamic_088_zero_persistence_pairs": 0,
        "omc_esr6_step_balance_calls": 0,
    }

    with EFTSpace(SPACE_DIR) as sp:
        primes_le_10k = sp.primes_in_range(2, 10500)
        small_odd_5_47 = [p for p in primes_le_10k if 5 <= p <= 47]
        native_op_counts["space1_prime_bank_reads"] += len(primes_le_10k)

        dusart_audit = verify_dusart_bounds_on_space1(sp, native_op_counts)

        target_reports: List[Dict[str, Any]] = []
        all_targets_ok = True

        eft_on_ratios: List[float] = []
        eft_on_margins: List[float] = []
        kappa_L_all: List[float] = []
        kappa_U_all: List[float] = []
        per_block_kappa_all: List[float] = []
        per_block_kappa_by_shard: Dict[str, List[float]] = {}
        per_block_kappa_100M: List[float] = []
        all_per_block_recon_exact = True
        all_below_abel_44 = True

        kappa_by_band: Dict[str, List[float]] = {}
        ratio_by_band: Dict[str, List[float]] = {}
        ratio_by_shard: Dict[str, List[float]] = {}
        kappa_by_shard: Dict[str, List[float]] = {}
        ratio_by_arr: Dict[str, List[float]] = {}
        off_unscreened_ratios: List[float] = []
        off_crude_unsplit_ratios: List[float] = []
        off_raw_div_ratios: List[float] = []
        off_sym_clone_ratios: List[float] = []

        total_unsh_same_q = 0
        total_p2p2_shared = 0
        total_z2_lower_hits = 0
        total_084_errors = 0
        total_gram_errors = 0

        shld_3ch_rows: List[Dict[str, Any]] = []
        shld_tot_q1q2 = 0
        shld_tot_u1q2 = 0
        shld_tot_u1u2 = 0
        sqa_psq_rows_100M: List[Dict[str, Any]] = []
        sqa_psq_rows_r1_all: List[Dict[str, Any]] = []

        for meta in MULTI_BIAS_TARGETS:
            E = meta["E"]
            c = cpp_by_E[E]
            rep, st = evaluate_single_target_report(meta, c, primes_le_10k, small_odd_5_47, native_op_counts)
            target_reports.append(rep)
            if not st["target_ok"]:
                all_targets_ok = False
            if not st["per_block_recon_exact"]:
                all_per_block_recon_exact = False
            if not st["below_abel_ceiling"]:
                all_below_abel_44 = False

            eft_on_ratios.append(st["emp_union_ratio"])
            eft_on_margins.append(st["emp_zero_ovl_margin"])
            kappa_L_all.append(st["kappa_L"])
            kappa_U_all.append(st["kappa_U"])
            per_block_kappa_all.extend(st["per_block_kappas"])
            per_block_kappa_by_shard.setdefault(meta["shard"], []).extend(st["per_block_kappas"])
            if meta["band"] == "100M_hard":
                per_block_kappa_100M.extend(st["per_block_kappas"])

            kappa_by_band.setdefault(meta["band"], []).extend([st["kappa_L"], st["kappa_U"]])
            ratio_by_band.setdefault(meta["band"], []).append(st["emp_union_ratio"])
            ratio_by_shard.setdefault(meta["shard"], []).append(st["emp_union_ratio"])
            kappa_by_shard.setdefault(meta["shard"], []).extend([st["kappa_L"], st["kappa_U"]])
            ratio_by_arr.setdefault(rep["arrangement"], []).append(st["emp_union_ratio"])
            off_unscreened_ratios.append(st["off_unscreened"])
            off_crude_unsplit_ratios.append(st["off_crude_unsplit"])
            off_raw_div_ratios.append(st["off_raw_div"])
            off_sym_clone_ratios.append(st["off_sym_clone"])

            total_unsh_same_q += c["unsh_same_q_collisions"]
            total_p2p2_shared += c["p2p2_unsh_shared_factor_hits"]
            total_z2_lower_hits += c["L_z2_cd"]
            total_084_errors += st["errors_084"]
            total_gram_errors += st["gram_errors"]

            shld_tot_q1q2 += c["shld_q1_eq_q2"]
            shld_tot_u1q2 += c["shld_u1_eq_q2"]
            shld_tot_u1u2 += c["shld_u1_eq_u2"]
            if c["p2p2_shld_cofactor_collisions"] > 0:
                shld_3ch_rows.append(
                    {
                        "band": meta["band"],
                        "rail": rep["rail"],
                        "E": E,
                        "factorization": rep["factorization"],
                        "late_divisors": c["late_divisors"],
                        "total_shld_collisions": c["p2p2_shld_cofactor_collisions"],
                        "q1_eq_q2_z1_lpf": c["shld_q1_eq_q2"],
                        "u1_eq_q2_cross_gpf_lpf": c["shld_u1_eq_q2"],
                        "u1_eq_u2_shared_gpf": c["shld_u1_eq_u2"],
                    }
                )

            if RAIL_META[E % 12]["has_r1_lane"]:
                sg = rep["square_immunity_030_and_gram_169"]
                row_sq = {
                    "band": meta["band"],
                    "rail": rep["rail"],
                    "E": E,
                    "P_sq_eft": sg["P_sq_eft"],
                    "sqa_lo_obs": sg["sqa_lo"],
                    "sqa_lo_pred": sg["sqa_lo_pred"],
                    "sqa_lo_ratio": sg["sqa_lo_obs_over_pred"],
                    "sqa_hi_obs": sg["sqa_hi"],
                    "sqa_hi_pred": sg["sqa_hi_pred"],
                    "sqa_hi_ratio": sg["sqa_hi_obs_over_pred"],
                }
                sqa_psq_rows_r1_all.append(row_sq)
                if meta["band"] == "100M_hard":
                    sqa_psq_rows_100M.append(row_sq)

        # Upgrade 1: Tight same-rail (E_R8) 463^3 sawtooth bracket
        e_pre, e_post = SAWTOOTH_BRACKET_ES
        rep_pre, st_pre = evaluate_single_target_report(
            {"shard": "Sawtooth_463_Cube", "band": "463_cube_below", "parity_b3": False, "E": e_pre},
            cpp_by_E[e_pre],
            primes_le_10k,
            small_odd_5_47,
            native_op_counts,
        )
        rep_post, st_post = evaluate_single_target_report(
            {"shard": "Sawtooth_463_Cube", "band": "463_cube_above", "parity_b3": False, "E": e_post},
            cpp_by_E[e_post],
            primes_le_10k,
            small_odd_5_47,
            native_op_counts,
        )
        delta_lam_463 = st_pre["lambda_sum"] - st_post["lambda_sum"]
        delta_union_463 = st_pre["emp_union_ratio"] - st_post["emp_union_ratio"]
        sawtooth_ok = (
            st_pre["target_ok"]
            and st_post["target_ok"]
            and rep_pre["C_3"] == 462
            and rep_post["C_3"] == 463
            and delta_lam_463 > 0.0
            and st_pre["lambda_sum"] < st_pre["abel_upper_sum"]
            and st_pre["emp_union_ratio"] < st_pre["abel_upper_sum"]
        )
        sawtooth_bracket_report = {
            "cube_prime": 463,
            "cube_value": SAWTOOTH_463_CUBE,
            "rail": "E_R8",
            "E_below": e_pre,
            "offset_below": e_pre - SAWTOOTH_463_CUBE,
            "C_3_below": rep_pre["C_3"],
            "lambda_sum_below": round(st_pre["lambda_sum"], 6),
            "emp_union_ratio_below": round(st_pre["emp_union_ratio"], 6),
            "abel_24m1_ceiling_below": round(st_pre["abel_upper_sum"], 6),
            "kappa_below": [round(st_pre["kappa_L"], 6), round(st_pre["kappa_U"], 6)],
            "E_above": e_post,
            "offset_above": e_post - SAWTOOTH_463_CUBE,
            "C_3_above": rep_post["C_3"],
            "lambda_sum_above": round(st_post["lambda_sum"], 6),
            "emp_union_ratio_above": round(st_post["emp_union_ratio"], 6),
            "abel_24m1_ceiling_above": round(st_post["abel_upper_sum"], 6),
            "kappa_above": [round(st_post["kappa_L"], 6), round(st_post["kappa_U"], 6)],
            "Delta_lambda_463_drop": round(delta_lam_463, 6),
            "Delta_union_ratio_463_drop": round(delta_union_463, 6),
            "pre_cube_peak_strictly_below_abel_ceiling": (
                st_pre["lambda_sum"] < st_pre["abel_upper_sum"]
                and st_pre["emp_union_ratio"] < st_pre["abel_upper_sum"]
            ),
            "all_exact": sawtooth_ok,
        }

        # Upgrade 2: True dynamic #084 J1 (E -> E + 12) stepping & #088 zero-persistence
        dynamic_step12_report = run_dynamic_j1_step12_audit(helper, sp, primes_le_10k, native_op_counts)

        # Pass 1 independent cross-checks preserved
        parity_b3_report = verify_bridge3_parity_checkpoints(cpp_by_E)
        parity_space1_1m = run_python_space1_1m_parity_audit(sp, cpp_by_E, native_op_counts)
        spot_100m_py = run_python_100m_independent_spot_audit(sp, cpp_by_E, native_op_counts)
        coprime_sanity_ok = (exact_common_divisor(99999992, 99999948) == 4)

    all_checks_ok = (
        all_targets_ok
        and dusart_audit["all_exact"]
        and all_per_block_recon_exact
        and all_below_abel_44
        and sawtooth_ok
        and dynamic_step12_report["summary"]["all_pairs_ok"]
        and parity_b3_report["all_exact"]
        and parity_space1_1m["all_exact"]
        and spot_100m_py["all_exact"]
        and coprime_sanity_ok
        and total_unsh_same_q == 0
        and total_p2p2_shared == 0
        and total_z2_lower_hits == 0
        and total_084_errors == 0
        and total_gram_errors == 0
    )

    shard_summaries: Dict[str, Any] = {}
    for sname in ("G1_1M_to_5M", "G2_5M_to_10M", "G3_50M_to_100M"):
        rs = ratio_by_shard[sname]
        ks = kappa_by_shard[sname]
        bks = per_block_kappa_by_shard[sname]
        shard_summaries[sname] = {
            "target_count": len(rs),
            "union_ratio_min": round(min(rs), 6),
            "union_ratio_max": round(max(rs), 6),
            "zero_overlap_margin_min": round(1.0 - max(rs), 6),
            "kappa_min": round(min(ks), 6),
            "kappa_max": round(max(ks), 6),
            "max_abs_kappa_minus_1": round(max(abs(k - 1.0) for k in ks), 6),
            "per_block_kappa_min": round(min(bks), 6),
            "per_block_kappa_max": round(max(bks), 6),
            "all_below_81_88_pct": (max(rs) < ASYMPTOTIC_LAMBDA_SUM),
            "all_kappa_below_1_2213": (max(ks) < ASYMPTOTIC_KAPPA_CRIT),
            "all_per_block_kappa_below_1_2213": (max(bks) < ASYMPTOTIC_KAPPA_CRIT),
        }

    band_summaries: Dict[str, Any] = {}
    for bname, rs in ratio_by_band.items():
        ks = kappa_by_band[bname]
        band_summaries[bname] = {
            "target_count": len(rs),
            "union_ratio_min": round(min(rs), 6),
            "union_ratio_max": round(max(rs), 6),
            "zero_overlap_margin_min": round(1.0 - max(rs), 6),
            "kappa_min": round(min(ks), 6),
            "kappa_max": round(max(ks), 6),
            "max_abs_kappa_minus_1": round(max(abs(k - 1.0) for k in ks), 6),
        }

    arr_summaries: Dict[str, Any] = {}
    for aname, rs in ratio_by_arr.items():
        arr_summaries[aname] = {
            "target_count": len(rs),
            "union_ratio_min": round(min(rs), 6),
            "union_ratio_max": round(max(rs), 6),
            "zero_overlap_margin_min": round(1.0 - max(rs), 6),
        }

    eft_on_vs_off_ablation = {
        "total_targets": len(target_reports),
        "eft_on_pass_count_lt_1": sum(1 for r in eft_on_ratios if r < 1.0),
        "eft_on_pass_count_lt_81_88_pct": sum(1 for r in eft_on_ratios if r < ASYMPTOTIC_LAMBDA_SUM),
        "all_44_below_24m1_abel_ceiling": all_below_abel_44,
        "eft_on_union_ratio_range": [round(min(eft_on_ratios), 6), round(max(eft_on_ratios), 6)],
        "eft_on_min_zero_overlap_margin": round(min(eft_on_margins), 6),
        "eft_on_kappa_L_range": [round(min(kappa_L_all), 6), round(max(kappa_L_all), 6)],
        "eft_on_kappa_U_range": [round(min(kappa_U_all), 6), round(max(kappa_U_all), 6)],
        "eft_on_per_block_kappa_range_all_44": [
            round(min(per_block_kappa_all), 6),
            round(max(per_block_kappa_all), 6),
        ],
        "eft_on_per_block_kappa_range_100M": [
            round(min(per_block_kappa_100M), 6),
            round(max(per_block_kappa_100M), 6),
        ],
        "eft_on_100M_kappa_range": [
            round(min(kappa_by_band["100M_hard"]), 6),
            round(max(kappa_by_band["100M_hard"]), 6),
        ],
        "eft_on_100M_union_ratio_range": [
            round(min(ratio_by_band["100M_hard"]), 6),
            round(max(ratio_by_band["100M_hard"]), 6),
        ],
        "eft_on_total_unsh_same_q_collisions": total_unsh_same_q,
        "eft_on_total_p2p2_shared_factor_hits": total_p2p2_shared,
        "eft_on_total_z2_lower_hits": total_z2_lower_hits,
        "eft_off_unscreened_5_sqE_range": [
            round(min(off_unscreened_ratios), 6),
            round(max(off_unscreened_ratios), 6),
        ],
        "eft_off_unscreened_pass_count": sum(1 for r in off_unscreened_ratios if r < 1.0),
        "eft_off_crude_unsplit_range": [
            round(min(off_crude_unsplit_ratios), 6),
            round(max(off_crude_unsplit_ratios), 6),
        ],
        "eft_off_crude_unsplit_pass_count": sum(1 for r in off_crude_unsplit_ratios if r < 1.0),
        "eft_off_raw_div_gpf_dbl_range": [
            round(min(off_raw_div_ratios), 6),
            round(max(off_raw_div_ratios), 6),
        ],
        "eft_off_sym_clone_2U_range": [
            round(min(off_sym_clone_ratios), 6),
            round(max(off_sym_clone_ratios), 6),
        ],
        "eft_on_beats_eft_off_all_targets": all(
            t["ablation"]["eft_on_beats_all_off"] for t in target_reports
        ),
    }

    upgrade1_summary = {
        "per_block_kappa_summary": {
            "total_block_kappas_checked": len(per_block_kappa_all),
            "all_44_range": [round(min(per_block_kappa_all), 6), round(max(per_block_kappa_all), 6)],
            "G1_range": [
                round(min(per_block_kappa_by_shard["G1_1M_to_5M"]), 6),
                round(max(per_block_kappa_by_shard["G1_1M_to_5M"]), 6),
            ],
            "G2_range": [
                round(min(per_block_kappa_by_shard["G2_5M_to_10M"]), 6),
                round(max(per_block_kappa_by_shard["G2_5M_to_10M"]), 6),
            ],
            "G3_range": [
                round(min(per_block_kappa_by_shard["G3_50M_to_100M"]), 6),
                round(max(per_block_kappa_by_shard["G3_50M_to_100M"]), 6),
            ],
            "100M_hard_range": [round(min(per_block_kappa_100M), 6), round(max(per_block_kappa_100M), 6)],
            "all_lt_1_221348": (max(per_block_kappa_all) < ASYMPTOTIC_KAPPA_CRIT),
            "all_weighted_reconstructions_exact": all_per_block_recon_exact,
        },
        "abel_24m1_dusart_ceiling_summary": {
            "dusart_space1_audit": dusart_audit,
            "all_44_below_abel_ceiling": all_below_abel_44,
            "100M_abel_ceiling_sum": target_reports[-1]["carrier_and_birth_horizon"]["abel_24m1_ceiling_sum"],
            "100M_emp_union_max": round(max(ratio_by_band["100M_hard"]), 6),
            "100M_headroom_below_abel": round(
                target_reports[-1]["carrier_and_birth_horizon"]["abel_24m1_ceiling_sum"]
                - max(ratio_by_band["100M_hard"]),
                6,
            ),
        },
        "shld_cofactor_3channel_split_summary": {
            "targets_with_shld_collisions": len(shld_3ch_rows),
            "G3_50M_to_100M_collisions_all_channels": 0,
            "total_q1_eq_q2_z1_lpf": shld_tot_q1q2,
            "total_u1_eq_q2_cross_gpf_lpf": shld_tot_u1q2,
            "total_u1_eq_u2_shared_gpf": shld_tot_u1u2,
            "total_shld_all_3_channels": shld_tot_q1q2 + shld_tot_u1q2 + shld_tot_u1u2,
            "per_target_breakdown": shld_3ch_rows,
        },
        "sqa_quadratic_character_P_sq_summary": {
            "r1_targets_analyzed": len(sqa_psq_rows_r1_all),
            "100M_hard_r1_rails": sqa_psq_rows_100M,
        },
        "sawtooth_463_cube_bracket": sawtooth_bracket_report,
    }

    receipt = {
        "worker": "Tachikoma T4",
        "pass_id": "pass2",
        "version": "v3.26-research",
        "conjecture": "Goldbach",
        "title": "Goldbach 6-Rail Reciprocal Birth-Horizon, Per-Block Coupling & Dynamic #084 J1 Multi-Bias Shard (1M .. 100M)",
        "all_checks_ok": all_checks_ok,
        "asymptotic_reference": {
            "buchstab_reciprocal_ceiling": round(ASYMPTOTIC_LAMBDA_SUM, 6),
            "asymptotic_zero_overlap_margin": round(1.0 - ASYMPTOTIC_LAMBDA_SUM, 6),
            "asymptotic_kappa_crit": round(ASYMPTOTIC_KAPPA_CRIT, 6),
        },
        "native_operator_receipts": native_op_counts,
        "eft_on_vs_off_ablation": eft_on_vs_off_ablation,
        "independent_cross_checks": {
            "bridge3_shared_parity_18": parity_b3_report,
            "python_space1_cardinal_1M_6rails": parity_space1_1m,
            "python_independent_zone2_50M_100M_spot": spot_100m_py,
            "dusart_2010_space1_audit": dusart_audit,
            "omc_engine_1m_step12_parity": dynamic_step12_report["omc_engine_1m_parity"],
        },
        "upgrade1_per_block_abel_and_invariants": upgrade1_summary,
        "upgrade2_dynamic_j1_step12_and_088_zero_persistence": dynamic_step12_report,
        "shard_summaries": shard_summaries,
        "band_summaries": band_summaries,
        "arrangement_summaries": arr_summaries,
        "targets_44": target_reports,
    }

    RECEIPT_OUT.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")

    # Concise stdout summary
    print(f"T4 Pass 2 | all_checks_ok={all_checks_ok} | targets=44 + 2 sawtooth + 7 dynamic J1 (E->E+12)")
    print(f"  Bridge 3 parity (18): exact={parity_b3_report['all_exact']} | Space #1 1M (6): exact={parity_space1_1m['all_exact']} | 50M-100M spot (4): exact={spot_100m_py['all_exact']} | Dusart Space #1: exact={dusart_audit['all_exact']}")
    print(
        f"  Upgrade 1 Per-Block kappa: all44={upgrade1_summary['per_block_kappa_summary']['all_44_range']} | "
        f"100M={upgrade1_summary['per_block_kappa_summary']['100M_hard_range']} | "
        f"recon_exact={all_per_block_recon_exact} | all_below_abel={all_below_abel_44}"
    )
    print(
        f"  Upgrade 1 3-Channel Shld: q1=q2:{shld_tot_q1q2}, u1=q2:{shld_tot_u1q2}, u1=u2:{shld_tot_u1u2} | "
        f"Sawtooth 463^3 (E_R8): lam {sawtooth_bracket_report['lambda_sum_below']:.6f} -> {sawtooth_bracket_report['lambda_sum_above']:.6f} "
        f"(Delta={sawtooth_bracket_report['Delta_lambda_463_drop']:.6f} < abel {sawtooth_bracket_report['abel_24m1_ceiling_below']:.6f})"
    )
    ds = dynamic_step12_report["summary"]
    print(
        f"  Upgrade 2 Dynamic J1 (E->E+12, 7 pairs): all_ok={ds['all_pairs_ok']} | "
        f"wall_rot={ds['total_wall_rotation_checks']} (err={ds['total_wall_rotation_errors']}) | "
        f"carry_jumps={ds['total_dynamic_carry_jump_checks']} (err={ds['total_dynamic_carry_jump_errors']}) | "
        f"shared_U={ds['total_shared_upper_comp_chords']} (co_blocks={ds['total_late_owner_co_blocks']}) | "
        f"OMC 1M parity={dynamic_step12_report['omc_engine_1m_parity']['all_exact']}"
    )
    return 0 if all_checks_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
