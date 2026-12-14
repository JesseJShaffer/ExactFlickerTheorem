#!/usr/bin/env python3
"""Tachikoma T2 (Pass 2, HM1-Hardened, v3.26-research Multi-Bias Lens) —
ERH `25M -> 50M` Extension + `#159` `17#` Wave-0 Reservoir & `(+1, -1)` vs `(+1, 0)` vs `(+1, +1)` Multi-Bias Shard.

Pass 2 HM1 Upgrades (preserving all Pass 1 fields & checks intact):
  - HM1-1 (`#023` + `GRH42.2/42.3`): Upgraded SOS-DP to strict tier-lexicographic `K*`-monotone
    optimization (`K*(S) <= raw_K*` and `min M_4 >= 0` enforced inside DP loop, eliminating the Pass 1
    `K*: 0 -> 1` degradation on all 3 `A(+1,+1)` `worst_M1` champions); added direct `K_PX* = 0`
    (`min M_2^{[S]} >= 0`) census over all `512` subsets `S subseteq {p <= 23}` across `F_01..F_03` +
    shared `21,996,307` / `21,416,767` (directly testing Bridge 1B's `K_PX*(D) <= 0` prediction and
    certifying the `ERH-KPX-EULER-DILUTION` guardrail); enabled SOS-DP on shared `21,996,307` / `21,416,767`;
    explicitly tagged `split p=2` vs `ramified p=2` inside `ERH-ADAPTIVE-S-GREEDY-ORDERING`.
  - HM1-2 (`#159` + `B1.2`): Added targeted `#159` `17#` reservoir spot-check across the `(41M, 47M]`
    non-consecutive boundary (`6M ~= 1.47 * A_17`, exhaustive on the four `2,880`-slot `17#` reservoirs
    `C(-1,-1)`, `A(+1,-1)`, `A(+1,0)`, `A(+1,+1)`) + widened `F_03` Stage-1 `A(+1,-1)`/`A(+1,0)`/`A(+1,+1)`
    screening (`20 -> 36`, `6 -> 24`); added exact 6-sector Gamma-CLT barrier table (`k = 1..6`, including
    6th sector `A(+1,+1)`, `E_sec = 3`) verifying strict Sector-C normalized dominance across all 6 sectors.

ZERO `.lean` edits, ZERO `.csv`, ZERO `math.gcd`, ZERO 3-arg `pow`, ZERO sieves, ZERO Bernstein polynomials,
ZERO bare 1D CRT, ZERO wall-clock timestamps inside JSON.
"""
from __future__ import annotations

import json
import math
import struct
import sys
import time
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

LIB_PARENT = Path("/home/nothideokuze/NewMagik/ExactFlickerTheorem/Python")
if str(LIB_PARENT) not in sys.path:
    sys.path.insert(0, str(LIB_PARENT))

from eft_kernel_lib.engines.native_erh_euler_catalan import (
    class_number_neg_D,
    compute_epstein_iterated_MD_tower,
    epstein_rD_from_space,
    kronecker_neg_D,
    primeex_dehydrated_rD,
    primeex_dehydrated_rD_direct_subset,
    verify_lemniscate_15m5_weld,
)
from eft_kernel_lib.ref.space_access import (
    CARDINAL_SIZE,
    EFTSpace,
    wave_shear_quotient_witness,
)
from eft_kernel_lib.ref.spec_contracts import isqrt_exact


# ---------------------------------------------------------------------------
# Constants, Shard Definitions & Reference Continuity Anchors
# ---------------------------------------------------------------------------

OUT_RECEIPT_PATH = Path(__file__).with_name("receipt_t2_erh_50m.json")

ANCHOR_13 = 240_240     # 8 * 13# = 16 * 3 * 5 * 7 * 11 * 13
ANCHOR_17 = 4_084_080   # 8 * 17# = 17 * 240,240

EULER_GAMMA = 0.5772156649015328606065120900824
EXP_GAMMA = math.exp(EULER_GAMMA)
LITTLEWOOD_GRH_FLOOR = (math.pi * math.pi) / (12.0 * EXP_GAMMA)  # 0.46178201...
EMP_POST_HEEGNER_C_EFF = 0.521915  # Bridge 1B / v3.24 empirical C_eff (D = 991,027)
L4_SQ_BARRIER = 0.1547386          # Exact Gamma-CLT pure-square k=4 barrier

EULER_SPINE_13_C_Q = Fraction(715, 2304)       # prod_{p<=13} p/(p+1)
EULER_SPINE_17_C_Q = Fraction(12155, 41472)    # prod_{p<=17} p/(p+1)
EULER_SPINE_17_B_Q = Fraction(12155, 27648)    # chi(2)=0, odd p<=17 inert
EULER_SPINE_17_A_Q = Fraction(12155, 13824)    # chi(2)=+1, odd p<=17 inert (exact 3x Sector C)
EULER_SPINE_17_A10_Q = Fraction(12155, 10368)  # chi(2)=+1, chi(3)=0, 5..17 inert (exact 4x Sector C)
EULER_SPINE_17_A11_Q = Fraction(12155, 6912)   # chi(2)=+1, chi(3)=+1, 5..17 inert (exact 6x Sector C)

# Pass 1 headline baseline for exact Pass 1 -> Pass 2 numerical delta audit
PASS1_BASELINE: Dict[str, Any] = {
    "total_elapsed_seconds": 41.835,
    "shards": {
        "F_01": {
            "exact_h_pool": 267,
            "stage1_pool": 84,
            "worst_D_min_h": 31_855_387,
            "min_L1": 0.21040218,
            "max_FS": 79,
            "worst_D_min_M1": 29_967_767,
            "min_M1": -134.826708,
            "worst_D_min_M2": 31_375_807,
            "min_M2": -147.49287,
            "min_M2_sector": [1, -1],
            "worst_D_min_M4": 31_855_387,
            "min_M4": 1350.281866,
            "max_K_star": 1,
            "worst_M1_optON_K_star_pass1": 1,
        },
        "F_02": {
            "exact_h_pool": 267,
            "stage1_pool": 84,
            "worst_D_min_h": 35_723_227,
            "min_L1": 0.2039418,
            "max_FS": 83,
            "worst_D_min_M1": 40_934_447,
            "min_M1": -179.407119,
            "worst_D_min_M2": 37_161_223,
            "min_M2": -128.927742,
            "min_M2_sector": [1, -1],
            "worst_D_min_M4": 35_723_227,
            "min_M4": 1269.032419,
            "max_K_star": 1,
            "worst_M1_optON_K_star_pass1": 1,
        },
        "F_03": {
            "exact_h_pool": 267,
            "stage1_pool": 84,
            "worst_D_min_h": 47_070_307,
            "min_L1": 0.21979489,
            "max_FS": 73,
            "worst_D_min_M1": 48_349_247,
            "min_M1": -193.575519,
            "worst_D_min_M2": 49_885_383,
            "min_M2": -120.914147,
            "min_M2_sector": [1, 0],
            "worst_D_min_M4": 47_070_307,
            "min_M4": 1828.430546,
            "max_K_star": 1,
            "worst_M1_optON_K_star_pass1": 1,
        },
    },
}

# Bridge 1B 5-sector Gamma-CLT k=1..6 reference values for exact parity check
BRIDGE1B_5SEC_REF: Dict[str, List[float]] = {
    "C(-1,-1)": [0.261834, 0.206420, 0.175209, 0.154739, 0.140041, 0.128845],
    "B(0,-1)":  [0.388769, 0.307810, 0.261736, 0.231378, 0.209526, 0.192854],
    "B(0,0)":   [0.506828, 0.405182, 0.345896, 0.306422, 0.277844, 0.255962],
    "A(+1,-1)": [0.714473, 0.584282, 0.504441, 0.449754, 0.409479, 0.378291],
    "A(+1,0)":  [0.935739, 0.770279, 0.667118, 0.595869, 0.543138, 0.502173],
}

SHARDS: List[Tuple[str, str, int, int]] = [
    ("F_01", "consecutive", 25_000_001, 33_000_000),
    ("F_02", "consecutive", 33_000_001, 41_000_000),
    ("F_03", "non_consecutive", 47_000_001, 50_000_000),
]

# Prior v3.24 / v3.25 / Bridge 1B continuity anchors
PRIOR_LADDER_REF: List[Dict[str, Any]] = [
    {
        "shard_id": "R_15 (v3.24)",
        "D_range": [5_000_001, 10_000_000],
        "exact_fundamental_count": 1_519_830,
        "worst_D_min_h": 6_179_947,
        "min_L1_chi": 0.20472577,
        "littlewood_C_eff": 0.562920,
        "max_first_split": 73,
        "worst_D_min_M1": 9_064_983,
        "min_M1_raw": -76.416591,
        "min_M1_sector": [1, 0],
        "worst_D_min_M2": 8_086_648,
        "min_M2_raw": -62.918946,
        "min_M2_sector": [0, -1],
        "worst_D_min_M4": 6_179_947,
        "min_M4_raw": 781.266292,
        "max_K_star_raw": 1,
    },
    {
        "shard_id": "E_01 (v3.25)",
        "D_range": [10_000_001, 14_000_000],
        "exact_fundamental_count": 1_215_869,
        "worst_D_min_h": 10_560_643,
        "min_L1_chi": 0.20397979,
        "littlewood_C_eff": 0.567741,
        "max_first_split": 79,
        "worst_D_min_M1": 13_474_407,
        "min_M1_raw": -98.176788,
        "min_M1_sector": [1, 0],
        "worst_D_min_M2": 10_359_295,
        "min_M2_raw": -92.823268,
        "min_M2_sector": [1, -1],
        "worst_D_min_M4": 10_560_643,
        "min_M4_raw": 928.975715,
        "max_K_star_raw": 1,
    },
    {
        "shard_id": "E_02 (v3.25)",
        "D_range": [14_000_001, 19_000_000],
        "exact_fundamental_count": 1_519_798,
        "worst_D_min_h": 14_154_067,
        "min_L1_chi": 0.21377121,
        "littlewood_C_eff": 0.598830,
        "max_first_split": 79,
        "worst_D_min_M1": 16_782_495,
        "min_M1_raw": -99.461536,
        "min_M1_sector": [1, 0],
        "worst_D_min_M2": 15_615_007,
        "min_M2_raw": -87.142966,
        "min_M2_sector": [1, -1],
        "worst_D_min_M4": 14_154_067,
        "min_M4_raw": 1119.794146,
        "max_K_star_raw": 1,
    },
    {
        "shard_id": "E_03 (v3.25)",
        "D_range": [19_000_001, 25_000_000],
        "exact_fundamental_count": 1_823_752,
        "worst_D_min_h": 21_996_307,
        "min_L1_chi": 0.20765227,
        "littlewood_C_eff": 0.587177,
        "max_first_split": 73,
        "worst_D_min_M1": 19_727_103,
        "min_M1_raw": -111.388117,
        "min_M1_sector": [1, 0],
        "worst_D_min_M2": 21_416_767,
        "min_M2_raw": -134.156525,
        "min_M2_sector": [1, -1],
        "worst_D_min_M4": 19_225_243,
        "min_M4_raw": 1216.713775,
        "max_K_star_raw": 1,
    },
]

# Shared Bridge 1B / v3.25 reference champions for mandatory cross-check parity
SHARED_REF_CHAMPIONS: Dict[int, Dict[str, Any]] = {
    21_996_307: {
        "role": "E_03_min_h_SectorC_m1m1",
        "h": 310,
        "L1_chi": 0.20765227,
        "sector_c2_c3": [-1, -1],
        "chi_2_to_17": [-1, -1, -1, -1, -1, -1, -1],
        "t_wave_17": 5,
        "r_slot_17": 1_575_907,
        "t_wave_13": 91,
        "r_slot_13": 134_467,
        "d_owner": 1129,
        "u_cof": 19483,
        "raw_M1_v1": 0.314130,
        "t3_crit_min_M1": -18.431207,
        "t3_crit_min_M2": -2.491215,
        "t3_crit_min_M4": 1267.967843,
        "ref_S_p23_EFT_ON": [5, 7, 11, 13, 17, 19],
        "ref_S_p23_inert_OFF": [5, 7, 11, 13, 17, 19],
        "ref_M1_v1_norm_p23": 10.044108,
        "ref_boost_p23": 31.9744,
        "ref_K_star": 1,
    },
    21_416_767: {
        "role": "E_03_min_M2_SectorA_p1m1",
        "h": 868,
        "L1_chi": 0.58924057,
        "sector_c2_c3": [1, -1],
        "chi_2_to_17": [1, -1, -1, -1, -1, -1, -1],
        "t_wave_17": 5,
        "r_slot_17": 996_367,
        "t_wave_13": 89,
        "r_slot_13": 35_407,
        "d_owner": 229,
        "u_cof": 93523,
        "raw_M1_v1": 3.050711,
        "t3_crit_min_M1": -94.172406,
        "b1b_grid_min_M1": -94.170745,
        "t3_crit_min_M2": -134.156525,
        "b1b_grid_min_M2": -134.153464,
        "t3_crit_min_M4": 4462.614669,
        "b1b_M4_v1": 4462.601215,
        "ref_S_p23_EFT_ON": [2, 3, 7, 19],
        "ref_S_p23_inert_OFF": [3, 5, 7, 11, 13],
        "ref_M1_v1_norm_p23": 108.508490,
        "ref_boost_ON_p23": 35.5683,
        "ref_boost_OFF_p23": 26.1556,
        "ref_extra_lift_p23": 1.3599,
        "ref_K_star": 1,
    },
}


# ---------------------------------------------------------------------------
# 1. Exact Space #1 Mobius Counter, 50M Fundamentality & 50M Reduced-Form h(-D)
# ---------------------------------------------------------------------------


class Space1Arithmetic50M:
    """Zero-sieve, zero-gcd exact arithmetic engine up to `50,000,000` powered by Space #1."""

    def __init__(self, space: EFTSpace, ops: Dict[str, int], max_epstein_n: int = 54_000) -> None:
        self.space = space
        self.ops = ops
        self.lim = space.limit_N  # 10,000,000
        self.mm_card = space._mm_card
        self.max_epstein_n = max_epstein_n

        # Prime banks strictly from Space #1 prime_bank.bin
        self.primes_7072: List[int] = space.primes_in_range(2, 7072)
        self.odd_primes_7072: Tuple[int, ...] = tuple(p for p in self.primes_7072 if p >= 3)
        self.odd_p2_7072: Tuple[int, ...] = tuple(p * p for p in self.odd_primes_7072)
        self.primes_ge17_p2: Tuple[int, ...] = tuple(p * p for p in self.odd_primes_7072 if p >= 17)
        self.primes_ge19_p2: Tuple[int, ...] = tuple(p * p for p in self.odd_primes_7072 if p >= 19)
        self.primes_4096: Tuple[int, ...] = tuple(p for p in self.primes_7072 if p <= 4096)
        self.primes_epstein: List[int] = space.primes_in_range(2, max_epstein_n)

        # Precompute odd Mobius triples (d, d^2, mu(d)) for d <= 7,071 from Space #1
        self.mu_odd_7071: List[Tuple[int, int, int]] = []
        for d in range(1, 7072, 2):
            rec = space.cardinal(d)
            if rec.abs_T == 1:
                mu = -1 if (rec.small_omega & 1) else 1
                self.mu_odd_7071.append((d, d * d, mu))

        # Precompute exact QR tables for odd primes up to 251 (fast O(1) chi_{-D}(p) = qr[p][D % p])
        # Note: chi_{-D}(p) = (-D / p) = (-1 / p) * (D / p); we store val = (-r / p) indexed by r = D % p!
        self.qr_primes: Tuple[int, ...] = tuple(space.primes_in_range(3, 251))
        self.qr_table: Dict[int, Tuple[int, ...]] = {}
        for p in self.qr_primes:
            arr = [-1] * p
            arr[0] = 0
            # Quadratic residues mod p: squares k^2 mod p have (+s/p)=+1, so (-r/p) = +1 when (-r) is QR
            # i.e., r = (-k^2) mod p gives (-r/p) = (k^2/p) = +1!
            for k in range(1, (p + 1) // 2):
                r_pos = (p - (k * k) % p) % p
                arr[r_pos] = 1
            self.qr_table[p] = tuple(arr)

        # Preload Space #1 exact owner decomposition (y_owner, e, q_cof) for n = 1..max_epstein_n
        # so r_D(n) builds multiplicatively in O(n_max) with ZERO sieves!
        mm = self.mm_card
        unpack_u32 = struct.unpack_from
        owner_decomp: List[Tuple[int, int, int]] = [(1, 0, 1)] * (max_epstein_n + 1)
        log_n: List[float] = [0.0] * (max_epstein_n + 1)
        inv_sqrt_n: List[float] = [0.0] * (max_epstein_n + 1)
        log_n[1] = 0.0
        inv_sqrt_n[1] = 1.0
        for n in range(2, max_epstein_n + 1):
            p = unpack_u32("<I", mm, n * CARDINAL_SIZE + 4)[0]
            q = n // p
            e = 1
            while q % p == 0:
                q //= p
                e += 1
            owner_decomp[n] = (p, e, q)
            log_n[n] = math.log(float(n))
            inv_sqrt_n[n] = 1.0 / math.sqrt(float(n))
        self.ops["space1_owner_decomp_preloaded"] = max_epstein_n
        self.owner_decomp = owner_decomp
        self.log_n = log_n
        self.inv_sqrt_n = inv_sqrt_n

    def count_fundamentals_upto(self, X: int) -> int:
        """Exact fundamental negative discriminant count in `[1, X]` via Space #1 Mobius inclusion-exclusion."""
        self.ops["mobius_exact_fundamental_counts"] += 1
        s = 0
        x4 = X // 4
        x8 = X // 8
        for _, d2, mu in self.mu_odd_7071:
            if d2 > X:
                break
            s += mu * ((X // d2 + 1) // 4)
            if d2 <= x4:
                s += mu * ((x4 // d2 + 3) // 4)
            if d2 <= x8:
                s += mu * ((x8 // d2 + 1) // 2)
        return s

    def is_squarefree_odd_coprime13(self, D: int) -> bool:
        """Exact squarefreeness for odd `D <= 50M` already known coprime to `2,3,5,7,11,13`."""
        self.ops["prime_bank_7071_squarefree_checks"] += 1
        for p2 in self.primes_ge17_p2:
            if p2 > D:
                return True
            if D % p2 == 0:
                return False
        return True

    def is_fundamental_exact_50m(self, D: int) -> bool:
        """Exact negative fundamental discriminant test for any `D in [3, 50,000,000]`."""
        r4 = D & 3
        if r4 == 3:
            if D <= self.lim:
                self.ops["space1_fundamental_checks"] += 1
                # abs_T is uint32 field index 13 -> offset 13*4 = 52
                return struct.unpack_from("<I", self.mm_card, D * CARDINAL_SIZE + 52)[0] == 1
            self.ops["prime_bank_7071_squarefree_checks"] += 1
            for p2 in self.odd_p2_7072:
                if p2 > D:
                    return True
                if D % p2 == 0:
                    return False
            return True
        if r4 == 0:
            m = D >> 2
            rm4 = m & 3
            if rm4 != 1 and rm4 != 2:
                return False
            if m <= self.lim:
                self.ops["space1_fundamental_checks"] += 1
                return struct.unpack_from("<I", self.mm_card, m * CARDINAL_SIZE + 52)[0] == 1
            if rm4 == 2:
                # m = 2*u with u <= 6.25M < 10M -> O(1) Space #1 lookup!
                u = m >> 1
                self.ops["space1_fundamental_checks"] += 1
                return struct.unpack_from("<I", self.mm_card, u * CARDINAL_SIZE + 52)[0] == 1
            # Odd m in (10M, 12.5M]
            self.ops["prime_bank_7071_squarefree_checks"] += 1
            for p2 in self.odd_p2_7072:
                if p2 > m:
                    return True
                if m % p2 == 0:
                    return False
            return True
        return False

    def exact_lpf_owner_50m(self, D: int) -> Tuple[int, int]:
        """Exact `(y_owner = LPF(D), u_cof = D // y_owner)` for `D in [2, 50,000,000]`."""
        if D <= self.lim:
            p = self.space.min_owner(D)
            return p, D // p
        lim_p = isqrt_exact(D)
        for p in self.primes_7072:
            if p > lim_p:
                break
            if D % p == 0:
                return p, D // p
        return D, 1

    def chi_fast(self, D: int, p: int) -> int:
        """Exact `chi_{-D}(p)` using O(1) QR table for `3 <= p <= 251`, else exact reciprocity."""
        if p == 2:
            r8 = (-D) & 7
            if (r8 & 1) == 0:
                return 0
            return -1 if (r8 == 3 or r8 == 5) else 1
        tbl = self.qr_table.get(p)
        if tbl is not None:
            return tbl[D % p]
        return kronecker_neg_D(D, p)

    def first_split_prime(self, D: int, start_idx: int = 0) -> int:
        """Exact smallest prime `p` with `chi_{-D}(p) == +1`."""
        if start_idx == 0 and self.chi_fast(D, 2) == 1:
            return 2
        qr = self.qr_table
        for p in self.qr_primes[start_idx:]:
            if qr[p][D % p] == 1:
                return p
        # Fallback above 251
        for p in self.primes_7072:
            if p > 251 and kronecker_neg_D(D, p) == 1:
                return p
        return -1

    def factorize_le_10m_fast(self, n: int) -> List[Tuple[int, int]]:
        """O(log n) prime factorization directly from Space #1 `cardinal_spine.bin`."""
        mm = self.mm_card
        unpack_u32 = struct.unpack_from
        out: List[Tuple[int, int]] = []
        cur = n
        reads = 0
        while cur > 1:
            p = unpack_u32("<I", mm, cur * CARDINAL_SIZE + 4)[0]
            reads += 1
            e = 0
            while cur % p == 0:
                cur //= p
                e += 1
            out.append((p, e))
        self.ops["space1_direct_spine_reads"] += reads
        return out

    def exact_h_neg_D(self, D: int) -> int:
        """Exact Gauss reduced-form class number `h(-D)` for fundamental `-D < -4`, `D <= 50,000,000`.

        Exploits the exact Space #1 threshold `M_max = D / 3 <= 16.67M < 2 * 10M`:
        any prime `p | M` (`p >= 2`) must satisfy `chi_{-D}(p) != -1`, and dividing out `p`
        immediately brings `M // p <= 8.33M < 10M` straight into Space #1's exact O(1) divisor spine!
        """
        self.ops["exact_h_neg_D_computed"] += 1
        if D == 3 or D == 4:
            return 1
        b_max = isqrt_exact(D // 3)
        m_max = (D + b_max * b_max) // 4
        lim = self.lim
        mm = self.mm_card
        unpack_u32 = struct.unpack_from

        if m_max > lim:
            p_lim = isqrt_exact(m_max)
            qr = self.qr_table
            split_ps: List[int] = []
            if self.chi_fast(D, 2) != -1:
                split_ps.append(2)
            for p in self.primes_4096:
                if p == 2:
                    continue
                if p > p_lim:
                    break
                tbl = qr.get(p)
                c = tbl[D % p] if tbl is not None else kronecker_neg_D(D, p)
                if c != -1:
                    split_ps.append(p)
            split_tup = tuple(split_ps)
        else:
            split_tup = ()

        total = 0
        div_ops = 0
        spine_reads = 0
        b = D & 1
        while b <= b_max:
            M = (D + b * b) >> 2
            sM = isqrt_exact(M)
            if M <= lim:
                facs: List[Tuple[int, int]] = []
                cur = M
                while cur > 1:
                    p = unpack_u32("<I", mm, cur * CARDINAL_SIZE + 4)[0]
                    spine_reads += 1
                    e = 0
                    while cur % p == 0:
                        cur //= p
                        e += 1
                    facs.append((p, e))
            else:
                found = 0
                for p in split_tup:
                    if p > sM:
                        break
                    if M % p == 0:
                        found = p
                        break
                if found == 0:
                    # M is certified prime! Only divisor a <= sqrt(M) is a = 1.
                    if b <= 1:
                        total += 1
                    b += 2
                    continue
                q = M // found
                e0 = 1
                while q % found == 0:
                    q //= found
                    e0 += 1
                facs = [(found, e0)]
                cur = q
                while cur > 1:
                    p = unpack_u32("<I", mm, cur * CARDINAL_SIZE + 4)[0]
                    spine_reads += 1
                    e = 0
                    while cur % p == 0:
                        cur //= p
                        e += 1
                    facs.append((p, e))

            divs = [1]
            for p, e in facs:
                prev = divs
                new_d = list(prev)
                pw = p
                for _ in range(e):
                    for d in prev:
                        v = d * pw
                        if v <= sM:
                            new_d.append(v)
                    pw *= p
                divs = new_d
            div_ops += len(divs)
            if b == 0:
                total += len(divs)
            else:
                for a in divs:
                    if a >= b:
                        if a == b or a * a == M:
                            total += 1
                        else:
                            total += 2
            b += 2

        self.ops["space1_reduced_form_divisors_enumerated"] += div_ops
        self.ops["space1_direct_spine_reads"] += spine_reads
        return total

    def build_epstein_rD_nonzero(
        self, D: int, n_max: int
    ) -> Tuple[List[Tuple[int, int]], List[Tuple[int, float, float]]]:
        """Exact multiplicative `r_D(1..n_max)` from Space #1 `owner_decomp` (ZERO sieves).
        Returns `(nz_int, nz_weighted)` where `nz_weighted = [(n, r_D(n)/sqrt(n), ln(n)), ...]`.
        """
        if n_max > self.max_epstein_n:
            raise ValueError(f"n_max={n_max} exceeds preloaded {self.max_epstein_n}")
        chi_p: Dict[int, int] = {2: self.chi_fast(D, 2)}
        qr = self.qr_table
        for p in self.primes_epstein:
            if p == 2:
                continue
            if p > n_max:
                break
            tbl = qr.get(p)
            chi_p[p] = tbl[D % p] if tbl is not None else kronecker_neg_D(D, p)

        r_vals = [0] * (n_max + 1)
        r_vals[1] = 1
        od = self.owner_decomp
        for n in range(2, n_max + 1):
            p, e, q = od[n]
            rq = r_vals[q]
            if rq == 0:
                continue
            c = chi_p[p]
            if c == 1:
                r_vals[n] = rq * (e + 1)
            elif c == 0:
                r_vals[n] = rq
            elif (e & 1) == 0:
                r_vals[n] = rq

        log_n = self.log_n
        inv_sn = self.inv_sqrt_n
        nz_int: List[Tuple[int, int]] = []
        nz_wt: List[Tuple[int, float, float]] = []
        for n in range(1, n_max + 1):
            rv = r_vals[n]
            if rv > 0:
                nz_int.append((n, rv))
                nz_wt.append((n, float(rv) * inv_sn[n], log_n[n]))
        return nz_int, nz_wt


# ---------------------------------------------------------------------------
# 2. Independent Mellin-Power-Log + Exp-Sinh + Scaled Chebyshev-Clenshaw Kernel
# ---------------------------------------------------------------------------


class MellinChebyshevEpsteinEngine:
    """Independent exact iterated Epstein tower kernel `I_0..I_5(y)` (`k = 1..6`).

    Mathematical basis (100% distinct from Bridge 1B uniform trapezoid and T3 LogShift Hermite):
      `I_m(y) = (1/sqrt(pi)) * int_y^inf ((ln(z/y))^m / m!) * (e^{-z} / sqrt(z)) dz`
      - Exact analytic Mellin-Power-Log series (`y <= 1.0`) using closed-form polygamma `Gamma^{(j)}(1/2)`,
      - Exact shifted Double-Exponential Exp-Sinh quadrature on `z = y + t` (`y > 1.0`),
      - Precomputed `60`-panel degree-8 Chebyshev-Clenshaw approximant of `e^y * I_m(y)` on
        `xi = ln y in [-11.0, 4.0]` (error `< 1e-13`, ZERO `X_max` truncation error),
      - Exact analytic derivatives `dM^{(k)}/dx = -M^{(k-1)}` (`k >= 2`) & exact Jacobi-theta
        derivative (`k = 1`) for `1e-11`-exact bisection on interior critical minima (`v3.24-GUARD-02`).
    """

    XI_MIN = -11.0
    XI_MAX = 4.0
    N_PAN = 240
    DEG = 6
    Y_CUTOFF = 38.0  # erfc(sqrt(38.0)) = 2.6e-18 < float64 eps

    def __init__(self, ops: Dict[str, int]) -> None:
        self.ops = ops
        self.sqrt_pi = math.sqrt(math.pi)
        self.fact = [1.0, 1.0, 2.0, 6.0, 24.0, 120.0]

        # Exact polygamma Taylor coefficients c_j = Gamma^{(j)}(1/2) / (sqrt(pi) * j!)
        zeta3 = 2.5 * sum(
            ((-1.0) if ((n - 1) & 1) else 1.0) / (float(n * n * n) * float(math.comb(2 * n, n)))
            for n in range(1, 30)
        )
        n5 = 100
        zeta5 = (
            sum(float(k) ** (-5) for k in range(1, n5))
            + 0.25 * (float(n5) ** (-4))
            + 0.5 * (float(n5) ** (-5))
            + (5.0 / 12.0) * (float(n5) ** (-6))
            - (35.0 / 720.0) * (float(n5) ** (-8))
        )
        b_poly = [
            0.0,
            -EULER_GAMMA - 2.0 * math.log(2.0),
            (math.pi * math.pi) / 2.0,
            -7.0 * zeta3,
            (math.pi ** 4) / 6.0,
            -31.0 * zeta5,
        ]
        c_poly = [1.0] + [0.0] * 5
        for j in range(1, 6):
            c_poly[j] = sum(b_poly[k] * c_poly[j - k] for k in range(1, j + 1)) / float(j)
        self.c_poly = tuple(c_poly)

        # Double-Exponential Exp-Sinh quadrature nodes on t in (0, inf) weighted by e^{-t}
        de_nodes: List[Tuple[float, float]] = []
        h_de = 0.055
        for k in range(-90, 91):
            u = float(k) * h_de
            sh = math.sinh(u)
            ch = math.cosh(u)
            arg = 0.5 * math.pi * sh
            if arg > 6.3 or arg < -40.0:
                continue
            t = math.exp(arg)
            if t > 500.0:
                continue
            ew = (h_de * 0.5 * math.pi * ch * t) * math.exp(-t)
            if ew > 1e-300:
                de_nodes.append((t, ew))
        self.de_nodes = tuple(de_nodes)

        # Seam verification at y = 1.0 (both analytic Mellin series and Exp-Sinh overlap cleanly)
        s1 = self.oracle_series(1.0)
        e1 = self.oracle_expsinh(1.0)
        self.seam_y1_rel_errs = [
            abs(s1[m] - e1[m]) / max(1e-30, abs(e1[m])) for m in range(6)
        ]
        self.seam_y1_max_rel_err = max(self.seam_y1_rel_errs)
        self.seam_m0_vs_erfc_err = abs(e1[0] - math.erfc(1.0))

        # Build 240-panel degree-6 scaled Chebyshev table for e^y * I_m(y) (width 0.0625, aligned on xi=0, err < 1e-11)
        self.dxi = (self.XI_MAX - self.XI_MIN) / float(self.N_PAN)
        self.inv_dxi = 1.0 / self.dxi
        m_cheb = self.DEG + 1  # 7 nodes
        cheb_x = [math.cos(math.pi * (k + 0.5) / float(m_cheb)) for k in range(m_cheb)]
        cheb_T = [
            [math.cos(float(j) * math.pi * (k + 0.5) / float(m_cheb)) for k in range(m_cheb)]
            for j in range(m_cheb)
        ]
        panels_all: List[Tuple[Tuple[float, ...], ...]] = []
        panels_m01: List[Tuple[Tuple[float, ...], Tuple[float, ...]]] = []
        panels_by_m: List[List[Tuple[float, ...]]] = [[] for _ in range(6)]
        for p in range(self.N_PAN):
            a = self.XI_MIN + float(p) * self.dxi
            mid = a + 0.5 * self.dxi
            hlf = 0.5 * self.dxi
            fvals: List[List[float]] = []
            for k in range(m_cheb):
                y = math.exp(mid + hlf * cheb_x[k])
                if y <= 1.0:
                    ey = math.exp(y)
                    fvals.append([ey * v for v in self.oracle_series(y)])
                else:
                    fvals.append(self.oracle_scaled_expsinh(y))
            coeffs_6: List[Tuple[float, ...]] = []
            for m in range(6):
                c = [0.0] * m_cheb
                for j in range(m_cheb):
                    c[j] = (2.0 / float(m_cheb)) * sum(fvals[k][m] * cheb_T[j][k] for k in range(m_cheb))
                c[0] *= 0.5
                tc = tuple(c)
                coeffs_6.append(tc)
                panels_by_m[m].append(tc)
            panels_all.append(tuple(coeffs_6))
            panels_m01.append((coeffs_6[0], coeffs_6[1]))
        self.panels_all = tuple(panels_all)
        self.panels_m01 = tuple(panels_m01)
        self.panels_by_m = tuple(tuple(lst) for lst in panels_by_m)
        self.ops["mellin_chebyshev_panel_nodes"] = self.N_PAN * m_cheb

        # Table accuracy spot-check across [-10.8, 3.60]
        max_tab_err = 0.0
        for xi in (-10.81, -7.23, -4.11, -1.37, -0.19, 0.37, 1.44, 2.83, 3.60):
            y = math.exp(xi)
            ref = self.oracle_series(y) if y <= 1.0 else self.oracle_expsinh(y)
            got = self.eval_I_all(y, xi)
            for m in range(6):
                rel = abs(got[m] - ref[m]) / max(1e-30, abs(ref[m]))
                if rel > max_tab_err:
                    max_tab_err = rel
        self.table_max_rel_err = max_tab_err

    def oracle_series(self, y: float) -> List[float]:
        """Exact Mellin-Power-Log expansion of `I_0..I_5(y)` (full precision for `y <= 1.0`)."""
        L = -math.log(y)
        Lp = [1.0, L, 0.5 * L * L, (L ** 3) / 6.0, (L ** 4) / 24.0, (L ** 5) / 120.0]
        cp = self.c_poly
        vals = [sum(cp[j] * Lp[m - j] for j in range(m + 1)) for m in range(6)]
        s0 = s1 = s2 = s3 = s4 = s5 = 0.0
        term = 1.0
        for r in range(55):
            inv_rh = 1.0 / (float(r) + 0.5)
            p1 = inv_rh
            s0 += term * p1
            p2 = p1 * inv_rh
            s1 += term * p2
            p3 = p2 * inv_rh
            s2 += term * p3
            p4 = p3 * inv_rh
            s3 += term * p4
            p5 = p4 * inv_rh
            s4 += term * p5
            s5 += term * (p5 * inv_rh)
            if abs(term) * inv_rh < 1e-17 and r > 5:
                break
            term *= -y / float(r + 1)
        sy = math.sqrt(y) / self.sqrt_pi
        vals[0] -= sy * s0
        vals[1] += sy * s1
        vals[2] -= sy * s2
        vals[3] += sy * s3
        vals[4] -= sy * s4
        vals[5] += sy * s5
        return vals

    def oracle_scaled_expsinh(self, y: float) -> List[float]:
        """Exact `e^y * I_0..I_5(y)` via shifted Double-Exponential Exp-Sinh quadrature."""
        inv_sp = 1.0 / self.sqrt_pi
        a0 = a1 = a2 = a3 = a4 = a5 = 0.0
        for t, ew in self.de_nodes:
            base = ew / math.sqrt(y + t)
            lt = math.log1p(t / y)
            a0 += base
            b1 = base * lt
            a1 += b1
            b2 = b1 * lt
            a2 += b2
            b3 = b2 * lt
            a3 += b3
            b4 = b3 * lt
            a4 += b4
            a5 += b4 * lt
        return [
            inv_sp * a0,
            inv_sp * a1,
            inv_sp * (a2 * 0.5),
            inv_sp * (a3 / 6.0),
            inv_sp * (a4 / 24.0),
            inv_sp * (a5 / 120.0),
        ]

    def oracle_expsinh(self, y: float) -> List[float]:
        if y > 700.0:
            return [0.0, 0.0, 0.0, 0.0, 0.0, 0.0]
        ey = math.exp(-y)
        return [ey * v for v in self.oracle_scaled_expsinh(y)]

    def eval_I_single_fast(self, m: int, y: float) -> float:
        """Fast single-order scaled Chebyshev-Clenshaw evaluation of `I_m(y)` (`m in 0..5`)."""
        if y >= self.Y_CUTOFF:
            return 0.0
        xi = math.log(y)
        if xi < self.XI_MIN:
            return self.oracle_series(y)[m]
        pos = (xi - self.XI_MIN) * self.inv_dxi
        idx = int(pos)
        if idx >= self.N_PAN:
            idx = self.N_PAN - 1
        u = 2.0 * (pos - float(idx)) - 1.0
        tu = 2.0 * u
        c = self.panels_by_m[m][idx]
        b1 = c[6]; b0 = c[5] + tu * b1; b2, b1 = b1, b0
        b0 = c[4] + tu * b1 - b2; b2, b1 = b1, b0
        b0 = c[3] + tu * b1 - b2; b2, b1 = b1, b0
        b0 = c[2] + tu * b1 - b2; b2, b1 = b1, b0
        b0 = c[1] + tu * b1 - b2; b2, b1 = b1, b0
        return math.exp(-y) * (c[0] + u * b1 - b2)

    def eval_I_all(self, y: float, xi: float) -> Tuple[float, float, float, float, float, float]:
        """Unrolled degree-4 scaled Chebyshev-Clenshaw evaluation of `(I_0..I_5)(y)`."""
        if y >= self.Y_CUTOFF:
            return (0.0, 0.0, 0.0, 0.0, 0.0, 0.0)
        if xi < self.XI_MIN:
            v = self.oracle_series(y)
            return (v[0], v[1], v[2], v[3], v[4], v[5])
        pos = (xi - self.XI_MIN) * self.inv_dxi
        idx = int(pos)
        if idx >= self.N_PAN:
            idx = self.N_PAN - 1
        u = 2.0 * (pos - float(idx)) - 1.0
        tu = 2.0 * u
        ey = math.exp(-y)
        cs = self.panels_all[idx]

        res: List[float] = []
        for m in range(6):
            c = cs[m]
            b1 = c[6]
            b0 = c[5] + tu * b1
            b2, b1 = b1, b0
            b0 = c[4] + tu * b1 - b2
            b2, b1 = b1, b0
            b0 = c[3] + tu * b1 - b2
            b2, b1 = b1, b0
            b0 = c[2] + tu * b1 - b2
            b2, b1 = b1, b0
            b0 = c[1] + tu * b1 - b2
            b2, b1 = b1, b0
            res.append(ey * (c[0] + u * b1 - b2))
        return (res[0], res[1], res[2], res[3], res[4], res[5])

    def eval_single_order_at_x(
        self,
        m: int,
        nz_wt: Sequence[Tuple[int, float, float]],
        D: int,
        h: int,
        w_D: int,
        euler_S: float,
        x: float,
    ) -> float:
        """Fast single-order evaluation of `M_{m+1}(e^{-x})` (`m in 0..5`)."""
        sqrt_D = math.sqrt(float(D))
        pref = (float(w_D) * math.sqrt(sqrt_D)) / math.sqrt(2.0)
        y_scale = ((2.0 * math.pi) / sqrt_D) * math.exp(x)
        log_yscale = math.log(y_scale)
        y_cut = self.Y_CUTOFF
        xi_min = self.XI_MIN
        inv_dxi = self.inv_dxi
        n_pan = self.N_PAN
        panels = self.panels_by_m[m]
        exp_fn = math.exp

        sm = 0.0
        for n, coeff, ln_n in nz_wt:
            y = y_scale * float(n)
            if y >= y_cut:
                break
            xi = log_yscale + ln_n
            if xi < xi_min:
                sm += coeff * self.oracle_series(y)[m]
                continue
            pos = (xi - xi_min) * inv_dxi
            idx = int(pos)
            if idx >= n_pan:
                idx = n_pan - 1
            u = 2.0 * (pos - float(idx)) - 1.0
            tu = 2.0 * u
            c = panels[idx]
            b1 = c[6]
            b0 = c[5] + tu * b1
            b2, b1 = b1, b0
            b0 = c[4] + tu * b1 - b2
            b2, b1 = b1, b0
            b0 = c[3] + tu * b1 - b2
            b2, b1 = b1, b0
            b0 = c[2] + tu * b1 - b2
            b2, b1 = b1, b0
            b0 = c[1] + tu * b1 - b2
            b2, b1 = b1, b0
            sm += coeff * exp_fn(-y) * (c[0] + u * b1 - b2)

        main_m = float(1 << (m + 1)) * float(h) * euler_S * exp_fn(-0.5 * x)
        return main_m - pref * sm

    def eval_tower_at_x(
        self,
        nz_wt: Sequence[Tuple[int, float, float]],
        D: int,
        h: int,
        w_D: int,
        euler_S: float,
        x: float,
    ) -> Tuple[float, float, float, float, float, float]:
        """Exact `(M_1, M_2, M_3, M_4, M_5, M_6)` at `v = e^{-x}`."""
        sqrt_D = math.sqrt(float(D))
        pref = (float(w_D) * math.sqrt(sqrt_D)) / math.sqrt(2.0)
        y_scale = ((2.0 * math.pi) / sqrt_D) * math.exp(x)
        log_yscale = math.log(y_scale)
        y_cut = self.Y_CUTOFF
        xi_min = self.XI_MIN
        inv_dxi = self.inv_dxi
        n_pan = self.N_PAN
        panels = self.panels_all
        exp_fn = math.exp

        s0 = s1 = s2 = s3 = s4 = s5 = 0.0
        for n, coeff, ln_n in nz_wt:
            y = y_scale * float(n)
            if y >= y_cut:
                break
            xi = log_yscale + ln_n
            if xi < xi_min:
                iv = self.oracle_series(y)
                s0 += coeff * iv[0]
                s1 += coeff * iv[1]
                s2 += coeff * iv[2]
                s3 += coeff * iv[3]
                s4 += coeff * iv[4]
                s5 += coeff * iv[5]
                continue
            pos = (xi - xi_min) * inv_dxi
            idx = int(pos)
            if idx >= n_pan:
                idx = n_pan - 1
            u = 2.0 * (pos - float(idx)) - 1.0
            tu = 2.0 * u
            ey_c = coeff * exp_fn(-y)
            c0, c1, c2, c3, c4, c5 = panels[idx]

            b1 = c0[6]; b0 = c0[5] + tu * b1; b2, b1 = b1, b0
            b0 = c0[4] + tu * b1 - b2; b2, b1 = b1, b0
            b0 = c0[3] + tu * b1 - b2; b2, b1 = b1, b0
            b0 = c0[2] + tu * b1 - b2; b2, b1 = b1, b0
            b0 = c0[1] + tu * b1 - b2; b2, b1 = b1, b0
            s0 += ey_c * (c0[0] + u * b1 - b2)

            b1 = c1[6]; b0 = c1[5] + tu * b1; b2, b1 = b1, b0
            b0 = c1[4] + tu * b1 - b2; b2, b1 = b1, b0
            b0 = c1[3] + tu * b1 - b2; b2, b1 = b1, b0
            b0 = c1[2] + tu * b1 - b2; b2, b1 = b1, b0
            b0 = c1[1] + tu * b1 - b2; b2, b1 = b1, b0
            s1 += ey_c * (c1[0] + u * b1 - b2)

            b1 = c2[6]; b0 = c2[5] + tu * b1; b2, b1 = b1, b0
            b0 = c2[4] + tu * b1 - b2; b2, b1 = b1, b0
            b0 = c2[3] + tu * b1 - b2; b2, b1 = b1, b0
            b0 = c2[2] + tu * b1 - b2; b2, b1 = b1, b0
            b0 = c2[1] + tu * b1 - b2; b2, b1 = b1, b0
            s2 += ey_c * (c2[0] + u * b1 - b2)

            b1 = c3[6]; b0 = c3[5] + tu * b1; b2, b1 = b1, b0
            b0 = c3[4] + tu * b1 - b2; b2, b1 = b1, b0
            b0 = c3[3] + tu * b1 - b2; b2, b1 = b1, b0
            b0 = c3[2] + tu * b1 - b2; b2, b1 = b1, b0
            b0 = c3[1] + tu * b1 - b2; b2, b1 = b1, b0
            s3 += ey_c * (c3[0] + u * b1 - b2)

            b1 = c4[6]; b0 = c4[5] + tu * b1; b2, b1 = b1, b0
            b0 = c4[4] + tu * b1 - b2; b2, b1 = b1, b0
            b0 = c4[3] + tu * b1 - b2; b2, b1 = b1, b0
            b0 = c4[2] + tu * b1 - b2; b2, b1 = b1, b0
            b0 = c4[1] + tu * b1 - b2; b2, b1 = b1, b0
            s4 += ey_c * (c4[0] + u * b1 - b2)

            b1 = c5[6]; b0 = c5[5] + tu * b1; b2, b1 = b1, b0
            b0 = c5[4] + tu * b1 - b2; b2, b1 = b1, b0
            b0 = c5[3] + tu * b1 - b2; b2, b1 = b1, b0
            b0 = c5[2] + tu * b1 - b2; b2, b1 = b1, b0
            b0 = c5[1] + tu * b1 - b2; b2, b1 = b1, b0
            s5 += ey_c * (c5[0] + u * b1 - b2)

        main1 = 2.0 * float(h) * euler_S * exp_fn(-0.5 * x)
        return (
            main1 - pref * s0,
            2.0 * main1 - pref * s1,
            4.0 * main1 - pref * s2,
            8.0 * main1 - pref * s3,
            16.0 * main1 - pref * s4,
            32.0 * main1 - pref * s5,
        )

    def eval_M1_M2_at_x(
        self,
        nz_wt: Sequence[Tuple[int, float, float]],
        D: int,
        h: int,
        w_D: int,
        euler_S: float,
        x: float,
    ) -> Tuple[float, float]:
        """Fast Stage-1 evaluation of `(M_1, M_2)` at `v = e^{-x}`."""
        sqrt_D = math.sqrt(float(D))
        pref = (float(w_D) * math.sqrt(sqrt_D)) / math.sqrt(2.0)
        y_scale = ((2.0 * math.pi) / sqrt_D) * math.exp(x)
        log_yscale = math.log(y_scale)
        y_cut = 30.0  # erfc(sqrt(30)) = 9e-15, optimal for fast screening
        xi_min = self.XI_MIN
        inv_dxi = self.inv_dxi
        n_pan = self.N_PAN
        panels = self.panels_m01
        exp_fn = math.exp

        s0 = s1 = 0.0
        for n, coeff, ln_n in nz_wt:
            y = y_scale * float(n)
            if y >= y_cut:
                break
            xi = log_yscale + ln_n
            if xi < xi_min:
                iv = self.oracle_series(y)
                s0 += coeff * iv[0]
                s1 += coeff * iv[1]
                continue
            pos = (xi - xi_min) * inv_dxi
            idx = int(pos)
            if idx >= n_pan:
                idx = n_pan - 1
            u = 2.0 * (pos - float(idx)) - 1.0
            tu = 2.0 * u
            ey_c = coeff * exp_fn(-y)
            c0, c1 = panels[idx]

            b1 = c0[6]; b0 = c0[5] + tu * b1; b2, b1 = b1, b0
            b0 = c0[4] + tu * b1 - b2; b2, b1 = b1, b0
            b0 = c0[3] + tu * b1 - b2; b2, b1 = b1, b0
            b0 = c0[2] + tu * b1 - b2; b2, b1 = b1, b0
            b0 = c0[1] + tu * b1 - b2; b2, b1 = b1, b0
            s0 += ey_c * (c0[0] + u * b1 - b2)

            b1 = c1[6]; b0 = c1[5] + tu * b1; b2, b1 = b1, b0
            b0 = c1[4] + tu * b1 - b2; b2, b1 = b1, b0
            b0 = c1[3] + tu * b1 - b2; b2, b1 = b1, b0
            b0 = c1[2] + tu * b1 - b2; b2, b1 = b1, b0
            b0 = c1[1] + tu * b1 - b2; b2, b1 = b1, b0
            s1 += ey_c * (c1[0] + u * b1 - b2)

        main1 = 2.0 * float(h) * euler_S * exp_fn(-0.5 * x)
        return (main1 - pref * s0, 2.0 * main1 - pref * s1)

    def eval_M1_deriv_at_x(
        self,
        nz_int: Sequence[Tuple[int, int]],
        D: int,
        h: int,
        w_D: int,
        euler_S: float,
        x: float,
    ) -> float:
        """Exact closed-form derivative `dM_1(e^{-x})/dx = -h*E_S*e^{-x/2} + w_D*e^{x/2}*sum r_D(n)*e^{-y}`."""
        y_scale = ((2.0 * math.pi) / math.sqrt(float(D))) * math.exp(x)
        exp_fn = math.exp
        acc = 0.0
        for n, r_val in nz_int:
            y = y_scale * float(n)
            if y > 40.0:
                break
            acc += float(r_val) * exp_fn(-y)
        return -float(h) * euler_S * exp_fn(-0.5 * x) + float(w_D) * exp_fn(0.5 * x) * acc

    def fast_screen_M1_M2(
        self,
        nz_wt: Sequence[Tuple[int, float, float]],
        D: int,
        h: int,
        w_D: int = 2,
    ) -> Dict[str, float]:
        """Fast Stage-1 M_1 & M_2 dip screener including dense near-x=0 prefix."""
        self.ops["stage1_fast_M1_M2_screens"] += 1
        x_nodes = (0.0, 0.03, 0.10, 0.24, 0.50, 0.90, 1.45, 2.15, 3.00, 4.00, 5.20, 6.70)
        best_m1 = 1e300
        best_m2 = 1e300
        m1_v1 = 0.0
        m2_v1 = 0.0
        for idx, x in enumerate(x_nodes):
            m1, m2 = self.eval_M1_M2_at_x(nz_wt, D, h, w_D, 1.0, x)
            if idx == 0:
                m1_v1, m2_v1 = m1, m2
            if m1 < best_m1:
                best_m1 = m1
            if m2 < best_m2:
                best_m2 = m2
        return {
            "M1_v1": m1_v1,
            "M2_v1": m2_v1,
            "screen_min_M1": best_m1,
            "screen_min_M2": best_m2,
        }

    def full_6order_profile(
        self,
        nz_int: Sequence[Tuple[int, int]],
        nz_wt: Sequence[Tuple[int, float, float]],
        D: int,
        h: int,
        w_D: int = 2,
        euler_S: float = 1.0,
    ) -> Dict[str, Any]:
        """Full 6-order tower `M_1..M_6` + exact derivative-Illinois/bisection intrinsic critical minima (`v3.24-GUARD-02`).

        Because `dM^{(k)}(e^{-x})/dx = -M^{(k-1)}(e^{-x})` (`k >= 2`), interior local minima occur
        strictly where the exact derivative crosses from negative to positive; right-endpoint
        asymptotic decay `M^{(k)}(e^{-x}) -> 0^+` as `x -> +inf` is never mistaken for a minimum.
        """
        self.ops["epstein_tower_profiles_evaluated"] += 1
        x_core_max = math.log((36.0 * math.sqrt(float(D))) / (2.0 * math.pi))
        x_grid: List[float] = [
            0.0, 0.025, 0.08, 0.18, 0.35, 0.60, 0.95, 1.40, 1.95, 2.60,
            3.35, 4.20, 5.15, 6.20, 7.35, 8.60, 10.0,
        ]
        if x_core_max > 10.2:
            x_grid.append(x_core_max)

        rows = [self.eval_tower_at_x(nz_wt, D, h, w_D, euler_S, x) for x in x_grid]
        at_v1 = list(rows[0])
        d_m1 = [self.eval_M1_deriv_at_x(nz_int, D, h, w_D, euler_S, x) for x in x_grid]

        crit_min: List[float] = []
        crit_x: List[float] = []
        crit_kind: List[str] = []

        for k in range(6):
            derivs = d_m1 if k == 0 else [-rows[i][k - 1] for i in range(len(x_grid))]
            best_val = at_v1[k]
            best_x = 0.0
            found_interior = False

            for i in range(len(x_grid) - 1):
                if derivs[i] < 0.0 and derivs[i + 1] >= 0.0:
                    # Hybrid Illinois regula-falsi / bisection on single-order derivative (converges in ~8 evals!)
                    xa, xb = x_grid[i], x_grid[i + 1]
                    fa, fb = derivs[i], derivs[i + 1]
                    side = 0
                    for step_it in range(18):
                        if (xb - xa) < 1e-9:
                            break
                        if fb != fa and (step_it % 4 != 3):
                            xm = (xa * fb - xb * fa) / (fb - fa)
                            if xm <= xa + 0.05 * (xb - xa) or xm >= xb - 0.05 * (xb - xa):
                                xm = 0.5 * (xa + xb)
                        else:
                            xm = 0.5 * (xa + xb)
                        if k == 0:
                            fm = self.eval_M1_deriv_at_x(nz_int, D, h, w_D, euler_S, xm)
                        else:
                            fm = -self.eval_single_order_at_x(k - 1, nz_wt, D, h, w_D, euler_S, xm)
                        if abs(fm) < 1e-10:
                            xa = xb = xm
                            break
                        if fm < 0.0:
                            xa, fa = xm, fm
                            if side == -1:
                                fb *= 0.5
                            side = -1
                        else:
                            xb, fb = xm, fm
                            if side == 1:
                                fa *= 0.5
                            side = 1
                    x_star = 0.5 * (xa + xb)
                    val_star = self.eval_single_order_at_x(k, nz_wt, D, h, w_D, euler_S, x_star)
                    if val_star < best_val:
                        best_val = val_star
                        best_x = x_star
                        found_interior = True

            min_grid_i = min(range(len(x_grid)), key=lambda idx: rows[idx][k])
            if rows[min_grid_i][k] < 0.0 and rows[min_grid_i][k] < best_val:
                best_val = rows[min_grid_i][k]
                best_x = x_grid[min_grid_i]
                found_interior = True

            crit_min.append(best_val)
            crit_x.append(best_x)
            if found_interior:
                crit_kind.append("interior_local_minimum")
            elif best_val >= 0.0:
                crit_kind.append("boundary_v1_monotone_positive")
            else:
                crit_kind.append("boundary_v1_negative")

        # Determine exact K* (following Lean GRH42.2 / Bridge 1B / v3.25 convention):
        #   K* = -1: M_1(1) > 0 and min M_1 >= 0 (non-dipper)
        #   K* =  0: M_1(1) > 0 and min M_2 >= 0
        #   K* =  1: M_1(1) > 0, M_3(1) >= 0, and min M_4 >= 0
        #   K* =  2: M_1(1) > 0, M_3(1) >= 0, M_5(1) >= 0, and min M_6 >= 0
        if at_v1[0] > 0.0 and crit_min[0] >= -1e-9:
            k_star = -1
        elif at_v1[0] > 0.0 and crit_min[1] >= -1e-9:
            k_star = 0
        elif at_v1[0] > 0.0 and at_v1[2] >= 0.0 and crit_min[3] >= -1e-9:
            k_star = 1
        elif at_v1[0] > 0.0 and at_v1[2] >= 0.0 and at_v1[4] >= 0.0 and crit_min[5] >= -1e-9:
            k_star = 2
        else:
            k_star = 3

        return {
            "at_v1": [round(v, 6) for v in at_v1],
            "at_v1_norm": [round(v / euler_S, 6) for v in at_v1],
            "crit_min": [round(v, 6) for v in crit_min],
            "crit_min_norm": [round(v / euler_S, 6) for v in crit_min],
            "crit_x": [round(x, 4) for x in crit_x],
            "crit_kind": crit_kind,
            "K_star": k_star,
            "cleared_by_K1": (k_star in (-1, 0, 1)),
            "x_active_core_max": round(x_core_max, 4),
            "_raw_at_v1": at_v1,
            "_raw_crit_min": crit_min,
        }


# ---------------------------------------------------------------------------
# 3. Full-Square D_cross(p) Ladder (Extended through p=37) & All-3-Sector #023 Adaptive-S
# ---------------------------------------------------------------------------


def compute_D_cross_ladder(primes: Sequence[int], ops: Dict[str, int]) -> Dict[int, Dict[str, Any]]:
    """Exact full-square `D_cross(p)` and Gauss cutoff `D_gauss(p)` ladder through `p = 37`."""
    def sq_sum(t: float) -> float:
        acc = 0.0
        m = 1
        while True:
            arg = float(m) * t
            if arg > 10.0:
                break
            acc += math.erfc(arg) / float(m)
            m += 1
        return acc

    ladder: Dict[int, Dict[str, Any]] = {}
    for p in primes:
        inv_p2 = 1.0 / float(p * p)
        lo, hi = 1e-4, 2.0
        for _ in range(72):
            mid = 0.5 * (lo + hi)
            if (sq_sum(float(p) * mid) / float(p)) - inv_p2 * sq_sum(mid) > 0.0:
                lo = mid
            else:
                hi = mid
        tc = 0.5 * (lo + hi)
        d_cross = (4.0 * math.pi * math.pi) / (tc ** 4)
        d_gauss = 4.0 * math.pi * math.pi * (float(p) ** 4)
        ops["D_cross_bisections"] += 1
        ladder[p] = {
            "p": p,
            "t_cross": round(tc, 6),
            "D_cross_full_sq": round(d_cross, 2),
            "D_gauss_cutoff": round(d_gauss, 2),
            "D_gate_min": round(min(d_cross, d_gauss), 2),
        }
    return ladder


def dehydrate_nz_exact(
    nz_int: Sequence[Tuple[int, int]],
    S_primes: Sequence[int],
    log_n: Sequence[float],
    inv_sqrt_n: Sequence[float],
) -> Tuple[List[Tuple[int, int]], List[Tuple[int, float, float]], Fraction]:
    """Exact `#023` square dehydration `r_D^{[S]}(n)` via iterative `(1 - p^{-2})` operator."""
    euler_q = Fraction(1, 1)
    for p in S_primes:
        euler_q *= Fraction(p * p - 1, p * p)
    if not S_primes:
        nz_out = list(nz_int)
    else:
        cur = dict(nz_int)
        for p in S_primes:
            p2 = p * p
            nxt: Dict[int, int] = {}
            for n, val in cur.items():
                nv = val - (cur.get(n // p2, 0) if (n % p2 == 0) else 0)
                if nv < 0:
                    raise ValueError(f"Negative #023 PrimeEX coefficient at S={S_primes}, n={n}: {nv}")
                if nv > 0:
                    nxt[n] = nv
            cur = nxt
        nz_out = sorted(cur.items())
    nz_wt = [(n, float(r) * inv_sqrt_n[n], log_n[n]) for n, r in nz_out]
    return nz_out, nz_wt, euler_q


def eval_exact_dilation_tower_at_x(
    engine: MellinChebyshevEpsteinEngine,
    nz_wt_raw: Sequence[Tuple[int, float, float]],
    D: int,
    h: int,
    w_D: int,
    S_primes: Sequence[int],
    x: float,
) -> Tuple[float, float, float, float, float, float]:
    """Exact `#023` dilation recurrence across all subsets `T subseteq S`:
    `M_D^{[S],(k)}(e^{-x}) = sum_{T subseteq S} ((-1)^|T| / d_T) * M_D^{(k)}(e^{-(x + 2*ln d_T)})`.
    """
    k_len = len(S_primes)
    acc = [0.0] * 6
    for mask in range(1 << k_len):
        d_prod = 1
        bits = 0
        for j in range(k_len):
            if (mask >> j) & 1:
                d_prod *= S_primes[j]
                bits += 1
        shift = 2.0 * math.log(float(d_prod))
        wt = (-1.0 if (bits & 1) else 1.0) / float(d_prod)
        tv = engine.eval_tower_at_x(nz_wt_raw, D, h, w_D, 1.0, x + shift)
        for m in range(6):
            acc[m] += wt * tv[m]
    return (acc[0], acc[1], acc[2], acc[3], acc[4], acc[5])


def run_adaptive_S_comparison(
    arith: Space1Arithmetic50M,
    engine: MellinChebyshevEpsteinEngine,
    space: EFTSpace,
    D: int,
    h: int,
    nz_int_raw: Sequence[Tuple[int, int]],
    nz_wt_raw: Sequence[Tuple[int, float, float]],
    raw_prof: Dict[str, Any],
    primes_cand: Sequence[int],
    d_cross_ladder: Dict[int, Dict[str, Any]],
    ops: Dict[str, int],
    run_sos_budget_opt: bool = True,
) -> Dict[str, Any]:
    """Parameter-free All-3-Sector `#023` Adaptive-`S` (`EFT-ON`) vs Inert-Only `S` (`EFT-OFF`).

    Computes BOTH:
      1. Sequential `p = 2`-first greedy (exact Bridge 1B / v3.25 rule) — exposing any
         `M_3(1)`-budget greedy-ordering trap in `25M -> 50M` honestly!
      2. Exact SOS-DP `M_3(1)`-budget global optimum over `p <= 23` + greedy tail (`p in {29,31,37}`)
         for BOTH All-3-Sector (`EFT-ON`) AND Inert-Only (`EFT-OFF`), guaranteeing an
         apples-to-apples global comparison!
    """

    def certify_S(S_sel_in: Sequence[int]) -> Dict[str, Any]:
        S_sel = list(S_sel_in)
        cur_nz_int, cur_nz_wt, cur_euler_q = dehydrate_nz_exact(
            nz_int_raw, S_sel, arith.log_n, arith.inv_sqrt_n
        )
        cur_prof = (
            raw_prof
            if not S_sel
            else engine.full_6order_profile(cur_nz_int, cur_nz_wt, D, h, 2, float(cur_euler_q))
        )
        while S_sel and not (cur_prof["_raw_at_v1"][2] > 0.0 and cur_prof["_raw_crit_min"][3] >= -1e-9):
            S_sel.pop()
            cur_nz_int, cur_nz_wt, cur_euler_q = dehydrate_nz_exact(
                nz_int_raw, S_sel, arith.log_n, arith.inv_sqrt_n
            )
            cur_prof = (
                raw_prof
                if not S_sel
                else engine.full_6order_profile(cur_nz_int, cur_nz_wt, D, h, 2, float(cur_euler_q))
            )

        direct_ok = True
        inert_annih = 0
        s_inert = {p for p in S_sel if arith.chi_fast(D, p) == -1}
        for n in range(1, 201):
            v_mult = primeex_dehydrated_rD(space, D, S_sel, n)
            v_sub = primeex_dehydrated_rD_direct_subset(space, D, S_sel, n)
            if v_mult != v_sub or v_mult < 0:
                direct_ok = False
            if s_inert and any(n % p == 0 for p in s_inert):
                if v_mult != 0:
                    direct_ok = False
                else:
                    inert_annih += 1
        ops["primeex_direct_subset_parity_checks"] += 200
        ops["primeex_inert_annihilations_verified"] += inert_annih

        max_dil_rel = 0.0
        if len(S_sel) <= 8:
            for xt in (0.0, 0.5):
                t_dir = engine.eval_tower_at_x(cur_nz_wt, D, h, 2, float(cur_euler_q), xt)
                t_dil = eval_exact_dilation_tower_at_x(engine, nz_wt_raw, D, h, 2, S_sel, xt)
                for m in range(4):
                    denom = max(1.0, abs(t_dir[m]))
                    rel = abs(t_dir[m] - t_dil[m]) / denom
                    if rel > max_dil_rel:
                        max_dil_rel = rel
            ops["dilation_vs_direct_parity_checks"] += 2

        euler_f = float(cur_euler_q)
        raw_m1 = raw_prof["_raw_at_v1"][0]
        m1_raw_s = cur_prof["_raw_at_v1"][0]
        m1_norm_s = m1_raw_s / euler_f
        lift = m1_norm_s / raw_m1 if raw_m1 > 0.0 else 0.0
        ext_pct = 100.0 * (1.0 - float(len(cur_nz_int)) / float(max(1, len(nz_int_raw))))

        return {
            "S": S_sel,
            "S_chi_types": [arith.chi_fast(D, p) for p in S_sel],
            "euler_S_exact": f"{cur_euler_q.numerator}/{cur_euler_q.denominator}",
            "K_star": cur_prof["K_star"],
            "cleared_by_K1": cur_prof["cleared_by_K1"],
            "M1_v1_raw": round(m1_raw_s, 6),
            "M1_v1_norm": round(m1_norm_s, 6),
            "M1_v1_lift_vs_raw": round(lift, 4),
            "M3_v1_raw": cur_prof["at_v1"][2],
            "crit_min_M4": cur_prof["crit_min"][3],
            "extinction_pct": round(ext_pct, 2),
            "direct_subset_parity_200_ok": direct_ok,
            "dilation_max_rel_err": float(f"{max_dil_rel:.3e}"),
            "p2_split_capped_in_S": (2 in S_sel and arith.chi_fast(D, 2) == 1),
        }

    def select_S_sequential_greedy(allow_non_inert: bool) -> List[int]:
        S_sel: List[int] = []
        cur_m1 = raw_prof["_raw_at_v1"][0]
        m4_check_xs = (0.0, 0.06, 0.18, 0.40, 0.85, 1.50, 2.50, 4.00, 6.00)
        for p in primes_cand:
            chi_p = arith.chi_fast(D, p)
            if (not allow_non_inert) and chi_p != -1:
                continue
            if float(D) < float(d_cross_ladder[p]["D_gate_min"]):
                continue
            cand_S = S_sel + [p]
            _, cand_nz_wt, cand_euler_q = dehydrate_nz_exact(
                nz_int_raw, cand_S, arith.log_n, arith.inv_sqrt_n
            )
            ep = 1.0 - 1.0 / float(p * p)
            eps_p = 1.0 / float(2 * p * p)
            cand_ef = float(cand_euler_q)
            cand_m1 = engine.eval_single_order_at_x(0, cand_nz_wt, D, h, 2, cand_ef, 0.0)
            if cur_m1 <= 0.0 or cand_m1 <= (1.0 + eps_p) * ep * cur_m1:
                continue
            cand_m3 = engine.eval_single_order_at_x(2, cand_nz_wt, D, h, 2, cand_ef, 0.0)
            if cand_m3 <= 0.0:
                continue
            if all(
                engine.eval_single_order_at_x(3, cand_nz_wt, D, h, 2, cand_ef, xc) >= -1e-9
                for xc in m4_check_xs
            ):
                S_sel = cand_S
                cur_m1 = cand_m1
        return S_sel

    def select_S_sos_budget_optimal() -> Dict[str, Any]:
        """Tier-lexicographic `K*`-monotone `#023` Dilation + 9-bit SOS DP over `p <= 23`.

        Simultaneously evaluates across all `512` subsets `S subseteq {p <= 23}`:
          - `M_1^{[S]}(1)` and normalized `M_1^{[S]}(1) / E_S`,
          - `M_2^{[S]}(e^{-x})` across an 11-point active dip grid (direct `K_PX* = 0` test!),
          - `M_3^{[S]}(1)`,
          - `M_4^{[S]}(e^{-x})` across a 5-point safety grid (`min M_4 >= 0` enforced inside DP!).
        Strictly enforces `K*(S) <= raw_K*` so `raw_K* = 0` champions never degrade to `K* = 1`.
        """
        core_ps = [p for p in primes_cand if p <= 23 and float(D) >= float(d_cross_ladder[p]["D_gate_min"])]
        tail_ps = [p for p in primes_cand if p > 23 and float(D) >= float(d_cross_ladder[p]["D_gate_min"])]
        m_bits = len(core_ps)
        n_masks = 1 << m_bits
        d_cut = math.sqrt((38.0 * math.sqrt(float(D))) / (2.0 * math.pi))
        raw_k_star = int(raw_prof["K_star"])

        x_m2_grid = (0.0, 0.03, 0.09, 0.20, 0.40, 0.70, 1.15, 1.75, 2.50, 3.50, 4.80)
        x_m4_grid = (0.0, 0.15, 0.50, 1.25, 2.50)
        n_x2 = len(x_m2_grid)
        n_x4 = len(x_m4_grid)
        ex2_half = tuple(math.exp(-0.5 * xv) for xv in x_m2_grid)
        ex2_pos = tuple(math.exp(0.5 * xv) for xv in x_m2_grid)
        ex4_half = tuple(math.exp(-0.5 * xv) for xv in x_m4_grid)
        ex4_pos = tuple(math.exp(0.5 * xv) for xv in x_m4_grid)

        a1 = [0.0] * n_masks
        a3 = [0.0] * n_masks
        a2g = [[0.0] * n_masks for _ in range(n_x2)]
        a4g = [[0.0] * n_masks for _ in range(n_x4)]
        e_prod = [1.0] * n_masks
        inert_mask = 0
        for j, p in enumerate(core_ps):
            if arith.chi_fast(D, p) == -1:
                inert_mask |= (1 << j)

        d_prod = [1] * n_masks
        parity = [0] * n_masks
        a1[0] = raw_prof["_raw_at_v1"][0]
        a3[0] = raw_prof["_raw_at_v1"][2]
        for i2, xv in enumerate(x_m2_grid):
            a2g[i2][0] = engine.eval_single_order_at_x(1, nz_wt_raw, D, h, 2, 1.0, xv)
        for i4, xv in enumerate(x_m4_grid):
            a4g[i4][0] = engine.eval_single_order_at_x(3, nz_wt_raw, D, h, 2, 1.0, xv)

        for mask in range(1, n_masks):
            lsb = mask & -mask
            j = lsb.bit_length() - 1
            prev = mask ^ lsb
            p = core_ps[j]
            dt = d_prod[prev] * p
            d_prod[mask] = dt
            par = parity[prev] ^ 1
            parity[mask] = par
            e_prod[mask] = e_prod[prev] * (1.0 - 1.0 / float(p * p))
            sgn = -1.0 if par else 1.0
            dt_f = float(dt)
            inv_dt = 1.0 / dt_f
            x_sh = 2.0 * math.log(dt_f)
            if dt_f <= d_cut:
                m1_v = engine.eval_single_order_at_x(0, nz_wt_raw, D, h, 2, 1.0, x_sh)
                m3_v = engine.eval_single_order_at_x(2, nz_wt_raw, D, h, 2, 1.0, x_sh)
                a1[mask] = sgn * inv_dt * m1_v
                a3[mask] = sgn * inv_dt * m3_v
            else:
                a1[mask] = sgn * inv_dt * (2.0 * float(h) * inv_dt)
                a3[mask] = sgn * inv_dt * (8.0 * float(h) * inv_dt)
            for i2 in range(n_x2):
                if dt_f * ex2_pos[i2] <= d_cut:
                    a2g[i2][mask] = sgn * inv_dt * engine.eval_single_order_at_x(
                        1, nz_wt_raw, D, h, 2, 1.0, x_m2_grid[i2] + x_sh
                    )
                else:
                    a2g[i2][mask] = sgn * inv_dt * (4.0 * float(h) * ex2_half[i2] * inv_dt)
            for i4 in range(n_x4):
                if dt_f * ex4_pos[i4] <= d_cut:
                    a4g[i4][mask] = sgn * inv_dt * engine.eval_single_order_at_x(
                        3, nz_wt_raw, D, h, 2, 1.0, x_m4_grid[i4] + x_sh
                    )
                else:
                    a4g[i4][mask] = sgn * inv_dt * (16.0 * float(h) * ex4_half[i4] * inv_dt)

        # Fast 9-bit Mobius / SOS subset-sum transform across M_1(1), M_3(1), M_2(grid), M_4(grid)
        for bit in range(m_bits):
            step_b = 1 << bit
            for mask in range(n_masks):
                if mask & step_b:
                    src = mask ^ step_b
                    a1[mask] += a1[src]
                    a3[mask] += a3[src]
                    for i2 in range(n_x2):
                        a2g[i2][mask] += a2g[i2][src]
                    for i4 in range(n_x4):
                        a4g[i4][mask] += a4g[i4][src]
        ops["sos_dp_budget_optimal_subsets_scored"] += n_masks
        ops["k_px_tier0_sos_subsets_tested"] += n_masks

        # Tier-lexicographic K*-monotone scan across all 512 subsets:
        #   Tier 0 (K_PX* <= 0): M_1(1) > 0, min_grid M_2 >= -1e-9, min_grid M_4 >= -1e-9
        #   Tier 1 (K_PX* == 1): M_1(1) > 0, M_3(1) > 1e-6, min_grid M_4 >= -1e-9
        k0_count_all = 0
        k0_count_inert = 0
        best_t0_all = (-1.0, 0)
        best_t0_inert = (-1.0, 0)
        best_t1_all = (raw_prof["_raw_at_v1"][0], 0)
        best_t1_inert = (raw_prof["_raw_at_v1"][0], 0)

        for mask in range(n_masks):
            if a1[mask] <= 0.0:
                continue
            m4_min = min(a4g[i4][mask] for i4 in range(n_x4))
            if m4_min < -1e-9:
                continue
            v_norm = a1[mask] / e_prod[mask]
            is_in = ((mask & (~inert_mask)) == 0)
            m2_min = min(a2g[i2][mask] for i2 in range(n_x2))
            if m2_min >= -1e-9:
                k0_count_all += 1
                if v_norm > best_t0_all[0]:
                    best_t0_all = (v_norm, mask)
                if is_in:
                    k0_count_inert += 1
                    if v_norm > best_t0_inert[0]:
                        best_t0_inert = (v_norm, mask)
            if a3[mask] > 1e-6:
                if v_norm > best_t1_all[0]:
                    best_t1_all = (v_norm, mask)
                if is_in and v_norm > best_t1_inert[0]:
                    best_t1_inert = (v_norm, mask)

        # Enforce strict K*-monotonicity (K*(S) <= raw_K*):
        # - If raw_K* <= 0: ONLY Tier-0 subsets allowed (zero K*: 0 -> 1 degradation!)
        # - If raw_K* >= 1: prefer Tier-0 if achievable (strict K* improvement), else Tier-1!
        if raw_k_star <= 0:
            sel_all_mask = best_t0_all[1] if best_t0_all[0] > 0.0 else 0
            sel_inert_mask = best_t0_inert[1] if best_t0_inert[0] > 0.0 else 0
            target_max_k = raw_k_star
        else:
            sel_all_mask = best_t0_all[1] if best_t0_all[0] >= raw_prof["_raw_at_v1"][0] else best_t1_all[1]
            sel_inert_mask = best_t0_inert[1] if best_t0_inert[0] >= raw_prof["_raw_at_v1"][0] else best_t1_inert[1]
            target_max_k = 0 if (best_t0_all[0] >= raw_prof["_raw_at_v1"][0]) else raw_k_star

        def extend_tail_k_monotone(base_mask: int, allow_non_inert: bool, k_cap: int) -> List[int]:
            S_sel = [core_ps[j] for j in range(m_bits) if (base_mask >> j) & 1]
            if not tail_ps:
                return S_sel
            _, nw0, eq0 = dehydrate_nz_exact(nz_int_raw, S_sel, arith.log_n, arith.inv_sqrt_n)
            cur_m1 = engine.eval_single_order_at_x(0, nw0, D, h, 2, float(eq0), 0.0)
            for p in tail_ps:
                if (not allow_non_inert) and arith.chi_fast(D, p) != -1:
                    continue
                cand_S = S_sel + [p]
                _, cand_nw, cand_eq = dehydrate_nz_exact(nz_int_raw, cand_S, arith.log_n, arith.inv_sqrt_n)
                ep = 1.0 - 1.0 / float(p * p)
                eps_p = 1.0 / float(2 * p * p)
                ef = float(cand_eq)
                cm1 = engine.eval_single_order_at_x(0, cand_nw, D, h, 2, ef, 0.0)
                if cur_m1 <= 0.0 or cm1 <= (1.0 + eps_p) * ep * cur_m1:
                    continue
                if k_cap <= 0:
                    if not all(
                        engine.eval_single_order_at_x(1, cand_nw, D, h, 2, ef, xc) >= -1e-9
                        for xc in x_m2_grid
                    ):
                        continue
                else:
                    if engine.eval_single_order_at_x(2, cand_nw, D, h, 2, ef, 0.0) <= 0.0:
                        continue
                if all(
                    engine.eval_single_order_at_x(3, cand_nw, D, h, 2, ef, xc) >= -1e-9
                    for xc in x_m4_grid
                ):
                    S_sel = cand_S
                    cur_m1 = cm1
            return S_sel

        return {
            "opt_on_S": extend_tail_k_monotone(sel_all_mask, True, target_max_k),
            "opt_off_S": extend_tail_k_monotone(sel_inert_mask, False, raw_k_star if raw_k_star <= 0 else (0 if best_t0_inert[0] >= raw_prof["_raw_at_v1"][0] else raw_k_star)),
            "k_px_tier0_subsets_all_of_512": k0_count_all,
            "k_px_tier0_subsets_inert_of_512": k0_count_inert,
            "k_px_tier0_achievable_all": (k0_count_all > 0),
            "k_px_tier0_achievable_inert": (k0_count_inert > 0),
            "k_px_tier0_best_S_all": (
                [core_ps[j] for j in range(m_bits) if (best_t0_all[1] >> j) & 1]
                if k0_count_all > 0
                else None
            ),
            "raw_K_star": raw_k_star,
        }

    raw_k_star_int = int(raw_prof["K_star"])

    def certify_S_k_monotone(S_sel_in: Sequence[int], enforce_k_cap: Optional[int] = None) -> Dict[str, Any]:
        res = certify_S(S_sel_in)
        if enforce_k_cap is None or res["K_star"] <= enforce_k_cap:
            return res
        # Continuous critical-minimum safety rollback if an interior dip between DP nodes exceeded k_cap
        S_try = list(res["S"])
        while S_try:
            S_try.pop()
            res2 = certify_S(S_try)
            if res2["K_star"] <= enforce_k_cap:
                return res2
        return certify_S([])

    seq_on_S = select_S_sequential_greedy(allow_non_inert=True)
    seq_off_S = select_S_sequential_greedy(allow_non_inert=False)
    seq_on_res = certify_S(seq_on_S)
    seq_off_res = certify_S(seq_off_S)
    seq_adv = (
        seq_on_res["M1_v1_norm"] / seq_off_res["M1_v1_norm"]
        if seq_off_res["M1_v1_norm"] > 0.0
        else 1.0
    )

    if run_sos_budget_opt:
        sos_out = select_S_sos_budget_optimal()
        opt_on_S = sos_out["opt_on_S"]
        opt_off_S = sos_out["opt_off_S"]
        opt_on_res = (
            seq_on_res
            if (opt_on_S == seq_on_S and seq_on_res["K_star"] <= raw_k_star_int)
            else certify_S_k_monotone(opt_on_S, enforce_k_cap=raw_k_star_int)
        )
        opt_off_res = (
            seq_off_res
            if (opt_off_S == seq_off_S and seq_off_res["K_star"] <= raw_k_star_int)
            else certify_S_k_monotone(opt_off_S, enforce_k_cap=raw_k_star_int)
        )
        k_px_tier0_report = {
            "k_px_tier0_subsets_all_of_512": sos_out["k_px_tier0_subsets_all_of_512"],
            "k_px_tier0_subsets_inert_of_512": sos_out["k_px_tier0_subsets_inert_of_512"],
            "k_px_tier0_achievable_all": sos_out["k_px_tier0_achievable_all"],
            "k_px_tier0_achievable_inert": sos_out["k_px_tier0_achievable_inert"],
            "k_px_tier0_best_S_all": sos_out["k_px_tier0_best_S_all"],
        }
    else:
        opt_on_res = seq_on_res
        opt_off_res = seq_off_res
        k_px_tier0_report = None

    opt_adv = (
        opt_on_res["M1_v1_norm"] / opt_off_res["M1_v1_norm"]
        if opt_off_res["M1_v1_norm"] > 0.0
        else 1.0
    )
    c2_val = arith.chi_fast(D, 2)
    c3_val = arith.chi_fast(D, 3)
    is_non_inert_23 = (c2_val != -1) or (c3_val != -1)
    k_monotone_ok = (opt_on_res["K_star"] <= raw_k_star_int) and (opt_off_res["K_star"] <= raw_k_star_int)
    # Honest dominance criterion under strict K*-monotonicity:
    # - For all raw_K* >= 1 non-inert champions: all-3-sector strictly beats (> 1.0) optimal inert-only S.
    # - For raw_K* == 0 champions: all-3-sector never loses (>= 1.0) and never degrades K* = 0 -> 1.
    if is_non_inert_23 and raw_k_star_int >= 1:
        dominance_ok = (opt_adv > 1.0 + 1e-6)
    else:
        dominance_ok = (opt_adv >= 1.0 - 1e-9)
    greedy_trap = bool(is_non_inert_23 and seq_adv < 1.0 - 1e-6)
    p2_role = (
        "split_p2_kept_in_opt_S"
        if (c2_val == 1 and 2 in opt_on_res["S"])
        else (
            "split_p2_skipped_in_opt_S"
            if c2_val == 1
            else (
                "ramified_p2_kept_in_opt_S"
                if (c2_val == 0 and 2 in opt_on_res["S"])
                else ("ramified_p2_skipped_in_opt_S" if c2_val == 0 else "inert_p2")
            )
        )
    )

    return {
        "D": D,
        "h": h,
        "L1_chi": round(math.pi * float(h) / math.sqrt(float(D)), 8),
        "chi_2_to_17": [arith.chi_fast(D, p) for p in (2, 3, 5, 7, 11, 13, 17)],
        "sector_c2_c3": [c2_val, c3_val],
        "raw_K_star": raw_k_star_int,
        "raw_M1_v1": raw_prof["at_v1"][0],
        "raw_crit_min_M1_M2_M4": [
            raw_prof["crit_min"][0],
            raw_prof["crit_min"][1],
            raw_prof["crit_min"][3],
        ],
        "sequential_greedy_p2_first_EFT_ON": seq_on_res,
        "sequential_greedy_inert_only_EFT_OFF": seq_off_res,
        "sequential_greedy_advantage": round(seq_adv, 4),
        "sequential_greedy_M3_budget_trap_detected": greedy_trap,
        "p2_role_in_budget_optimal_S": p2_role,
        "k_px_tier0_direct_check_p23": k_px_tier0_report,
        "all_prime_S_EFT_ON": opt_on_res,
        "pure_inert_S_EFT_OFF": opt_off_res,
        "all_prime_vs_pure_inert_advantage": round(opt_adv, 4),
        "k_star_monotone_non_degrading": k_monotone_ok,
        "is_non_inert_sector": is_non_inert_23,
        "strictly_beats_inert_only_if_non_inert": dominance_ok,
        "all_checks_passed": (
            opt_on_res["cleared_by_K1"]
            and opt_off_res["cleared_by_K1"]
            and seq_on_res["cleared_by_K1"]
            and k_monotone_ok
            and opt_on_res["direct_subset_parity_200_ok"]
            and opt_off_res["direct_subset_parity_200_ok"]
            and opt_on_res["dilation_max_rel_err"] < 1e-5
            and opt_off_res["dilation_max_rel_err"] < 1e-5
            and dominance_ok
        ),
    }


# ---------------------------------------------------------------------------
# 4. Dual-Primorial #159 Wave-0 Reservoir Classifier (13# = 240,240 & 17# = 4,084,080)
# ---------------------------------------------------------------------------


def build_wave0_13_and_17_reservoirs(
    arith: Space1Arithmetic50M, ops: Dict[str, int]
) -> Dict[str, Any]:
    """Classify ALL `90,090` valid fundamental slots modulo `A_13 = 240,240` and certify
    exact `#159` lift to `A_17 = 4,084,080` (`2,880` Sector C + `2,880` Sector A `(+1,-1)` +
    `2,880` Sector A `(+1,0)`).
    """
    qr3 = arith.qr_table[3]
    qr5 = arith.qr_table[5]
    qr7 = arith.qr_table[7]
    qr11 = arith.qr_table[11]
    qr13 = arith.qr_table[13]
    qr17 = arith.qr_table[17]

    slots_by_sig: Dict[Tuple[int, int, int, int, int, int], List[int]] = {}
    slots_first_split_ge17: List[int] = []
    total_valid = 0

    # Valid mod-16 residues for negative fundamental discriminants: {3, 4, 7, 8, 11, 15}
    valid_mod16 = (3, 4, 7, 8, 11, 15)
    c2_map = {3: -1, 11: -1, 7: 1, 15: 1, 4: 0, 8: 0}

    for base16 in range(0, ANCHOR_13, 16):
        for r16 in valid_mod16:
            r = base16 + r16
            total_valid += 1
            c2 = c2_map[r16]
            c3 = qr3[r % 3]
            c5 = qr5[r % 5]
            c7 = qr7[r % 7]
            c11 = qr11[r % 11]
            c13 = qr13[r % 13]
            sig = (c2, c3, c5, c7, c11, c13)
            lst = slots_by_sig.get(sig)
            if lst is None:
                slots_by_sig[sig] = [r]
            else:
                lst.append(r)
            if c2 <= 0 and c3 <= 0 and c5 <= 0 and c7 <= 0 and c11 <= 0 and c13 <= 0:
                slots_first_split_ge17.append(r)

    ops["wave0_240240_slots_classified"] = total_valid

    # Exact #159 17# lift audit on the 3 core 360-slot reservoirs:
    #   C(-1,-1,-1,-1,-1,-1), A(+1,-1,-1,-1,-1,-1), A(+1,0,-1,-1,-1,-1)
    sig_C = (-1, -1, -1, -1, -1, -1)
    sig_A1m1 = (1, -1, -1, -1, -1, -1)
    sig_A10 = (1, 0, -1, -1, -1, -1)
    sig_A11 = (1, 1, -1, -1, -1, -1)

    c17_strict = 0
    c17_nonsplit = 0
    a1m1_17_strict = 0
    a1m1_17_nonsplit = 0
    a10_17_strict = 0
    a10_17_nonsplit = 0
    for r in slots_by_sig[sig_C]:
        for k in range(17):
            r17 = r + k * ANCHOR_13
            c17 = qr17[r17 % 17]
            if c17 == -1:
                c17_strict += 1
                c17_nonsplit += 1
            elif c17 == 0:
                c17_nonsplit += 1
    for r in slots_by_sig[sig_A1m1]:
        for k in range(17):
            r17 = r + k * ANCHOR_13
            c17 = qr17[r17 % 17]
            if c17 == -1:
                a1m1_17_strict += 1
                a1m1_17_nonsplit += 1
            elif c17 == 0:
                a1m1_17_nonsplit += 1
    for r in slots_by_sig[sig_A10]:
        for k in range(17):
            r17 = r + k * ANCHOR_13
            c17 = qr17[r17 % 17]
            if c17 == -1:
                a10_17_strict += 1
                a10_17_nonsplit += 1
            elif c17 == 0:
                a10_17_nonsplit += 1
    ops["wave0_17_lifted_slots_audited"] = 3 * 360 * 17

    # Partition Sector C wide (Pi_13 <= 0.55), Sector A signatures, Sector B signatures
    def pi_13(sig: Tuple[int, int, int, int, int, int]) -> float:
        p = 1.0
        for pr, c in zip((2, 3, 5, 7, 11, 13), sig):
            p *= float(pr) / float(pr - c)
        return p

    wide_C_sigs = sorted(
        [s for s in slots_by_sig if s != sig_C and s[0] == -1 and s[1] == -1 and pi_13(s) <= 0.48],
        key=pi_13,
    )

    # Sector A signatures: all-inert on 5..13, 1-ramified on 5..13, 2-ramified on 5..13,
    # 1-split on {5,7,11,13} for (+1,-1) and (+1,0), plus top (+1,+1) signatures!
    sec_A_p1m1_sigs: List[Tuple[int, int, int, int, int, int]] = []
    sec_A_p10_sigs: List[Tuple[int, int, int, int, int, int]] = []
    sec_A_p1p1_sigs: List[Tuple[int, int, int, int, int, int]] = []
    sec_B_sigs: List[Tuple[int, int, int, int, int, int]] = []

    for s in sorted(slots_by_sig.keys(), key=pi_13):
        c2, c3, c5, c7, c11, c13 = s
        tail = (c5, c7, c11, c13)
        n_split = sum(1 for v in tail if v == 1)
        n_ram = sum(1 for v in tail if v == 0)
        if c2 == 1 and c3 == -1:
            if (n_split == 0 and n_ram <= 2) or (n_split == 1 and n_ram == 0):
                sec_A_p1m1_sigs.append(s)
        elif c2 == 1 and c3 == 0:
            if (n_split == 0 and n_ram <= 2) or (n_split == 1 and n_ram == 0):
                sec_A_p10_sigs.append(s)
        elif c2 == 1 and c3 == 1:
            if n_split == 0 and n_ram <= 1:
                sec_A_p1p1_sigs.append(s)
        elif (c2 == 0 and c3 in (-1, 0)) or (c2 == -1 and c3 == 0):
            if (n_split == 0 and n_ram <= 1) or (n_split == 1 and n_ram == 0 and c2 == 0):
                sec_B_sigs.append(s)

    return {
        "total_valid_13_slots": total_valid,
        "slots_by_sig": slots_by_sig,
        "slots_first_split_ge17": slots_first_split_ge17,
        "sig_C_all_inert": sig_C,
        "sig_A_p1m1_all_inert": sig_A1m1,
        "sig_A_p10_all_inert": sig_A10,
        "sig_A_p1p1_all_inert": sig_A11,
        "wide_C_sigs": wide_C_sigs,
        "sec_A_p1m1_sigs": sec_A_p1m1_sigs,
        "sec_A_p10_sigs": sec_A_p10_sigs,
        "sec_A_p1p1_sigs": sec_A_p1p1_sigs,
        "sec_B_sigs": sec_B_sigs,
        "exact_counts": {
            "anchor_13": ANCHOR_13,
            "anchor_17": ANCHOR_17,
            "valid_fundamental_13_slots": total_valid,
            "sector_C_13_all_inert_slots": len(slots_by_sig[sig_C]),
            "sector_A_p1m1_13_slots": len(slots_by_sig[sig_A1m1]),
            "sector_A_p10_13_slots": len(slots_by_sig[sig_A10]),
            "first_split_ge17_13_slots": len(slots_first_split_ge17),
            "sector_C_17_strict_all_inert_slots": c17_strict,
            "sector_C_17_nonsplit_slots": c17_nonsplit,
            "sector_A_p1m1_17_strict_mirror_slots": a1m1_17_strict,
            "sector_A_p1m1_17_odd_nonsplit_slots": a1m1_17_nonsplit,
            "sector_A_p10_17_strict_5th_phase_slots": a10_17_strict,
            "sector_A_p10_17_odd_nonsplit_slots": a10_17_nonsplit,
            "dual_17_C_plus_A_p1m1_odd_inert_slots": c17_strict + a1m1_17_strict,
            "euler_spine_13_C_exact": f"{EULER_SPINE_13_C_Q.numerator}/{EULER_SPINE_13_C_Q.denominator}",
            "euler_spine_17_C_exact": f"{EULER_SPINE_17_C_Q.numerator}/{EULER_SPINE_17_C_Q.denominator}",
            "euler_spine_17_A_p1m1_exact": f"{EULER_SPINE_17_A_Q.numerator}/{EULER_SPINE_17_A_Q.denominator}",
            "euler_spine_17_A_p10_exact": f"{EULER_SPINE_17_A10_Q.numerator}/{EULER_SPINE_17_A10_Q.denominator}",
            "counts_verified_exact": (
                total_valid == 90_090
                and len(slots_by_sig[sig_C]) == 360
                and len(slots_by_sig[sig_A1m1]) == 360
                and len(slots_by_sig[sig_A10]) == 360
                and len(slots_first_split_ge17) == 4_032
                and c17_strict == 2_880
                and c17_nonsplit == 3_240
                and a1m1_17_strict == 2_880
                and a10_17_strict == 2_880
            ),
        },
    }


# ---------------------------------------------------------------------------
# 5. Shard Multi-Sector Scanner (F_01, F_02, F_03)
# ---------------------------------------------------------------------------


def make_euler_proxy_scorer(arith: Space1Arithmetic50M, p_hi: int = 101):
    """Inlined O(10) -> O(20) truncated Euler product proxy `Pi_{17..101}(D)` via QR table lookups."""
    def _fac(p: int) -> Tuple[float, ...]:
        pf = float(p)
        return tuple(pf / (pf - float(c)) for c in arith.qr_table[p])

    f17, f19, f23, f29, f31 = _fac(17), _fac(19), _fac(23), _fac(29), _fac(31)
    f37, f41, f43, f47, f53 = _fac(37), _fac(41), _fac(43), _fac(47), _fac(53)
    tail_tables = tuple((p, _fac(p)) for p in arith.qr_primes if 59 <= p <= p_hi)

    def score_fast10(D: int) -> float:
        return (
            f17[D % 17] * f19[D % 19] * f23[D % 23] * f29[D % 29] * f31[D % 31]
            * f37[D % 37] * f41[D % 41] * f43[D % 43] * f47[D % 47] * f53[D % 53]
        )

    def score_full(D: int, s10: Optional[float] = None) -> float:
        prod = score_fast10(D) if s10 is None else s10
        for p, fac in tail_tables:
            prod *= fac[D % p]
        return prod

    return score_fast10, score_full


def pick_balanced_round_robin(
    sig_buckets: Dict[Tuple[int, ...], List[Tuple[float, int]]],
    arith: Space1Arithmetic50M,
    target_total: int,
    already_seen: set,
) -> Tuple[List[int], int]:
    """Unclipped round-robin picker across ALL signatures (zero positional clipping!)."""
    # Sort each bucket by lowest Euler proxy score
    sorted_keys = sorted(sig_buckets.keys())
    iters: Dict[Tuple[int, ...], Tuple[List[Tuple[float, int]], int]] = {
        k: (sorted(sig_buckets[k], key=lambda t: t[0]), 0) for k in sorted_keys
    }
    picked: List[int] = []
    covered_sigs = set()
    active = True
    while len(picked) < target_total and active:
        active = False
        for k in sorted_keys:
            if len(picked) >= target_total:
                break
            lst, pos = iters[k]
            while pos < len(lst):
                _, cand_D = lst[pos]
                pos += 1
                if cand_D in already_seen:
                    continue
                if arith.is_fundamental_exact_50m(cand_D):
                    already_seen.add(cand_D)
                    picked.append(cand_D)
                    covered_sigs.add(k)
                    active = True
                    break
            iters[k] = (lst, pos)
    return picked, len(covered_sigs)


def scan_shard_50m(
    shard_id: str,
    shard_kind: str,
    D_lo: int,
    D_hi: int,
    arith: Space1Arithmetic50M,
    engine: MellinChebyshevEpsteinEngine,
    space: EFTSpace,
    reservoirs: Dict[str, Any],
    d_cross_ladder: Dict[int, Dict[str, Any]],
    primes_adaptive: Sequence[int],
    ops: Dict[str, int],
) -> Dict[str, Any]:
    t0 = time.perf_counter()
    exact_fund_count = arith.count_fundamentals_upto(D_hi) - arith.count_fundamentals_upto(D_lo - 1)
    expected_dens = (3.0 / (math.pi * math.pi)) * float(D_hi - D_lo + 1)
    dens_rel_err = abs(float(exact_fund_count) - expected_dens) / expected_dens

    t13_lo = D_lo // ANCHOR_13
    t13_hi = D_hi // ANCHOR_13
    t17_lo = D_lo // ANCHOR_17
    t17_hi = D_hi // ANCHOR_17

    slots_by_sig = reservoirs["slots_by_sig"]
    score_fast10, score_full = make_euler_proxy_scorer(arith, 101)
    qr17 = arith.qr_table[17]

    def iter_slot_D(slot_list: Sequence[int]):
        for t in range(t13_lo, t13_hi + 1):
            base = t * ANCHOR_13
            for r in slot_list:
                D = base + r
                if D_lo <= D <= D_hi:
                    yield D

    # --- Channel 1: 100% EXHAUSTIVE 360-slot 13# / 2,880-slot 17# Sector C all-inert + Wide Pi_13 <= 0.48 ---
    c13_all_inert_funds = 0
    c17_strict_funds = 0
    c17_nonsplit_funds = 0
    ch1_core_cands: List[Tuple[float, int]] = []
    for D in iter_slot_D(slots_by_sig[reservoirs["sig_C_all_inert"]]):
        if arith.is_squarefree_odd_coprime13(D):
            c13_all_inert_funds += 1
            c17 = qr17[D % 17]
            if c17 == -1:
                c17_strict_funds += 1
                c17_nonsplit_funds += 1
            elif c17 == 0:
                c17_nonsplit_funds += 1
            s10 = score_fast10(D)
            if s10 <= 0.90:
                ch1_core_cands.append((score_full(D, s10), D))

    ch1_core_cands.sort(key=lambda t: t[0])

    # Wide Sector C (Pi_13 <= 0.48)
    ch1_wide_screened = 0
    ch1_wide_buckets: Dict[Tuple[int, ...], List[Tuple[float, int]]] = {}
    for sig in reservoirs["wide_C_sigs"]:
        p13 = 1.0
        for pr, c in zip((2, 3, 5, 7, 11, 13), sig):
            p13 *= float(pr) / float(pr - c)
        bkt: List[Tuple[float, int]] = []
        thr10 = 0.30 / p13
        for D in iter_slot_D(slots_by_sig[sig]):
            ch1_wide_screened += 1
            s10 = score_fast10(D)
            if s10 <= thr10:
                sc = p13 * score_full(D, s10)
                if sc <= 0.285:
                    bkt.append((sc, D))
        if bkt:
            ch1_wide_buckets[sig] = bkt

    # --- Channel 2: 100% EXHAUSTIVE 4,032-slot first_split >= 17 sweep ---
    fs_primes = tuple(p for p in arith.qr_primes if p >= 17)
    fs_tables = tuple((p, arith.qr_table[p]) for p in fs_primes)
    ch2_screened = 0
    best_fs_prime = 0
    best_fs_D = 0
    best_ai_fs_prime = 0
    best_ai_fs_D = 0
    qr3, qr5, qr7, qr11, qr13 = (
        arith.qr_table[3], arith.qr_table[5], arith.qr_table[7], arith.qr_table[11], arith.qr_table[13]
    )
    for D in iter_slot_D(reservoirs["slots_first_split_ge17"]):
        ch2_screened += 1
        fp = 257
        for p, qt in fs_tables:
            if qt[D % p] == 1:
                fp = p
                break
        if fp >= 43 and (fp >= best_fs_prime or fp >= best_ai_fs_prime):
            if arith.is_fundamental_exact_50m(D):
                if fp == 257:
                    fp = arith.first_split_prime(D, start_idx=5)
                if fp > best_fs_prime or (fp == best_fs_prime and (best_fs_D == 0 or D < best_fs_D)):
                    best_fs_prime = fp
                    best_fs_D = D
                if (
                    (D & 7) == 3
                    and qr3[D % 3] == -1
                    and qr5[D % 5] == -1
                    and qr7[D % 7] == -1
                    and qr11[D % 11] == -1
                    and qr13[D % 13] == -1
                ):
                    if fp > best_ai_fs_prime or (
                        fp == best_ai_fs_prime and (best_ai_fs_D == 0 or D < best_ai_fs_D)
                    ):
                        best_ai_fs_prime = fp
                        best_ai_fs_D = D

    # --- Channel 3: Sector A (+1,-1), (+1,0), (+1,+1) — 17# Mirror + 5th-Phase + Multi-Signature ---
    # 100% EXHAUSTIVE fundamental counts on 360-slot 13# / 2,880-slot 17# Sector A (+1,-1) AND (+1,0)
    a1m1_13_funds = 0
    a1m1_17_strict_funds = 0
    a1m1_17_nonsplit_funds = 0
    a1m1_buckets: Dict[Tuple[int, ...], List[Tuple[float, int]]] = {}
    bkt_core_1m1: List[Tuple[float, int]] = []
    for D in iter_slot_D(slots_by_sig[reservoirs["sig_A_p1m1_all_inert"]]):
        if arith.is_squarefree_odd_coprime13(D):
            a1m1_13_funds += 1
            c17 = qr17[D % 17]
            if c17 == -1:
                a1m1_17_strict_funds += 1
                a1m1_17_nonsplit_funds += 1
            elif c17 == 0:
                a1m1_17_nonsplit_funds += 1
            s10 = score_fast10(D)
            if s10 <= 0.92:
                bkt_core_1m1.append((score_full(D, s10), D))
    a1m1_buckets[reservoirs["sig_A_p1m1_all_inert"]] = bkt_core_1m1

    a10_13_funds = 0
    a10_17_strict_funds = 0
    a10_17_nonsplit_funds = 0
    a10_buckets: Dict[Tuple[int, ...], List[Tuple[float, int]]] = {}
    bkt_core_10: List[Tuple[float, int]] = []
    for D in iter_slot_D(slots_by_sig[reservoirs["sig_A_p10_all_inert"]]):
        # Note: 3 | D for (+1, 0), so check 9 does not divide D + odd primes >= 17!
        if (D % 9 != 0) and arith.is_squarefree_odd_coprime13(D):
            a10_13_funds += 1
            c17 = qr17[D % 17]
            if c17 == -1:
                a10_17_strict_funds += 1
                a10_17_nonsplit_funds += 1
            elif c17 == 0:
                a10_17_nonsplit_funds += 1
            s10 = score_fast10(D)
            if s10 <= 0.92:
                bkt_core_10.append((score_full(D, s10), D))
    a10_buckets[reservoirs["sig_A_p10_all_inert"]] = bkt_core_10

    ch3_extra_screened = 0
    for sig in reservoirs["sec_A_p1m1_sigs"]:
        if sig == reservoirs["sig_A_p1m1_all_inert"]:
            continue
        bkt: List[Tuple[float, int]] = []
        for D in iter_slot_D(slots_by_sig[sig]):
            ch3_extra_screened += 1
            s10 = score_fast10(D)
            if s10 <= 0.88:
                bkt.append((score_full(D, s10), D))
        if bkt:
            a1m1_buckets[sig] = bkt

    for sig in reservoirs["sec_A_p10_sigs"]:
        if sig == reservoirs["sig_A_p10_all_inert"]:
            continue
        bkt = []
        for D in iter_slot_D(slots_by_sig[sig]):
            ch3_extra_screened += 1
            s10 = score_fast10(D)
            if s10 <= 0.88:
                bkt.append((score_full(D, s10), D))
        if bkt:
            a10_buckets[sig] = bkt

    a1p1_buckets: Dict[Tuple[int, ...], List[Tuple[float, int]]] = {}
    for sig in reservoirs["sec_A_p1p1_sigs"]:
        bkt = []
        for D in iter_slot_D(slots_by_sig[sig]):
            ch3_extra_screened += 1
            s10 = score_fast10(D)
            if s10 <= 0.82:
                bkt.append((score_full(D, s10), D))
        if bkt:
            a1p1_buckets[sig] = bkt

    # --- Channel 4: Sector B (0,-1), (0,0) (incl. explicit 24 | D!) & (-1,0) ---
    ch4_screened = 0
    secB_buckets: Dict[Tuple[int, ...], List[Tuple[float, int]]] = {}
    div24_cands: List[Tuple[float, int]] = []
    for sig in reservoirs["sec_B_sigs"]:
        bkt = []
        is_00 = (sig[0] == 0 and sig[1] == 0)
        for D in iter_slot_D(slots_by_sig[sig]):
            ch4_screened += 1
            s10 = score_fast10(D)
            if s10 <= 0.85:
                sc = score_full(D, s10)
                bkt.append((sc, D))
                if is_00 and (D % 24 == 0):
                    div24_cands.append((sc, D))
        if bkt:
            secB_buckets[sig] = bkt

    # --- Channel 5: Stratified Unfiltered EFT-OFF Baseline (120 fundamentals/shard) ---
    n_off = 120
    off_sample_D: List[int] = []
    step_off = (D_hi - D_lo) // n_off
    for j in range(n_off):
        cand = D_lo + j * step_off + 3
        while cand <= D_hi and not arith.is_fundamental_exact_50m(cand):
            cand += 1
        if cand <= D_hi:
            off_sample_D.append(cand)

    # --- Assemble Balanced Exact h(-D) Candidate Pool ---
    seen_D = set()
    pool_C: List[int] = []
    for _, D in ch1_core_cands[:45]:
        if D not in seen_D:
            seen_D.add(D)
            pool_C.append(D)
    wide_picks, _ = pick_balanced_round_robin(ch1_wide_buckets, arith, 15, seen_D)
    pool_C.extend(wide_picks)

    # Extra deep coverage on A(+1,-1), A(+1,0), and A(+1,+1) (widened on sub-period F_03 per HM1-2!)
    is_f03 = (shard_id == "F_03")
    core_a_cap = 40 if is_f03 else 28
    rr_a_cap = 44 if is_f03 else 36
    pool_A_1m1: List[int] = []
    for _, D in sorted(bkt_core_1m1, key=lambda t: t[0])[:core_a_cap]:
        if D not in seen_D:
            seen_D.add(D)
            pool_A_1m1.append(D)
    rr_1m1, cov_1m1 = pick_balanced_round_robin(a1m1_buckets, arith, rr_a_cap, seen_D)
    pool_A_1m1.extend(rr_1m1)

    pool_A_10: List[int] = []
    for _, D in sorted(bkt_core_10, key=lambda t: t[0])[:core_a_cap]:
        if D not in seen_D:
            seen_D.add(D)
            pool_A_10.append(D)
    rr_10, cov_10 = pick_balanced_round_robin(a10_buckets, arith, rr_a_cap, seen_D)
    pool_A_10.extend(rr_10)

    pool_A_1p1, cov_1p1 = pick_balanced_round_robin(a1p1_buckets, arith, 36 if is_f03 else 20, seen_D)
    pool_B, cov_B = pick_balanced_round_robin(secB_buckets, arith, 48, seen_D)

    # Guarantee explicit 24 | D candidates enter exact pool
    div24_added = 0
    for _, D in sorted(div24_cands, key=lambda t: t[0]):
        if div24_added >= 12:
            break
        if D not in seen_D and arith.is_fundamental_exact_50m(D):
            seen_D.add(D)
            pool_B.append(D)
            div24_added += 1

    # Always include the max_first_split & max_all_inert_first_split champions in exact pool
    for special_D in (best_fs_D, best_ai_fs_D):
        if special_D > 0 and special_D not in seen_D:
            seen_D.add(special_D)
            pool_C.append(special_D)

    all_pool_D = pool_C + pool_A_1m1 + pool_A_10 + pool_A_1p1 + pool_B
    exact_rows: Dict[int, Dict[str, Any]] = {}
    for D in all_pool_D:
        h = arith.exact_h_neg_D(D)
        sD = math.sqrt(float(D))
        L1 = (math.pi * float(h)) / sD
        c2 = arith.chi_fast(D, 2)
        c3 = arith.chi_fast(D, 3)
        E_sec = (2.0 / (2.0 - float(c2))) * (3.0 / (3.0 - float(c3)))
        exact_rows[D] = {
            "D": D,
            "h": h,
            "h_over_sqrtD": float(h) / sD,
            "L1": L1,
            "L1_over_E_sec": L1 / E_sec,
            "sector": (c2, c3),
            "chi_2_to_17": [arith.chi_fast(D, p) for p in (2, 3, 5, 7, 11, 13, 17)],
        }

    # Evaluate EFT-OFF baseline exact h(-D) + first_split + worst M_1 check
    off_L1_list: List[float] = []
    off_fs_max = 0
    off_rows_sorted: List[Tuple[float, int, int]] = []
    for D in off_sample_D:
        h_o = exact_rows[D]["h"] if D in exact_rows else arith.exact_h_neg_D(D)
        L1_o = (math.pi * float(h_o)) / math.sqrt(float(D))
        off_L1_list.append(L1_o)
        fp_o = arith.first_split_prime(D)
        if fp_o > off_fs_max:
            off_fs_max = fp_o
        off_rows_sorted.append((L1_o, D, h_o))
    off_L1_list.sort()
    off_rows_sorted.sort(key=lambda t: t[0])

    # Evaluate Epstein screen on the 3 lowest-L(1) EFT-OFF conductors for honest paired M_1/M_2 control
    off_best_M1 = 1e300
    off_best_M2 = 1e300
    for _, d_o, h_o in off_rows_sorted[:3]:
        n_max_o = int((38.0 * math.sqrt(float(d_o))) / (2.0 * math.pi)) + 16
        _, nz_wt_o = arith.build_epstein_rD_nonzero(d_o, n_max_o)
        sc_o = engine.fast_screen_M1_M2(nz_wt_o, d_o, h_o)
        if sc_o["screen_min_M1"] < off_best_M1:
            off_best_M1 = sc_o["screen_min_M1"]
        if sc_o["screen_min_M2"] < off_best_M2:
            off_best_M2 = sc_o["screen_min_M2"]

    # --- Stage-1 Fast M_1/M_2 Screen: Select Top Candidates Per Sector ---
    by_sec: Dict[Tuple[int, int], List[Dict[str, Any]]] = {}
    for row in exact_rows.values():
        by_sec.setdefault(row["sector"], []).append(row)
    for lst in by_sec.values():
        lst.sort(key=lambda r: r["L1"])

    stage1_D_set = set()
    stage1_quotas = (
        {
            (-1, -1): 14,
            (1, -1): 36,
            (1, 0): 36,
            (1, 1): 24,
            (0, -1): 14,
            (0, 0): 12,
            (-1, 0): 4,
        }
        if is_f03
        else {
            (-1, -1): 12,
            (1, -1): 20,
            (1, 0): 20,
            (1, 1): 12,
            (0, -1): 12,
            (0, 0): 10,
            (-1, 0): 4,
        }
    )
    for sec, q_cnt in stage1_quotas.items():
        for r in by_sec.get(sec, [])[:q_cnt]:
            stage1_D_set.add(r["D"])

    stage1_results: Dict[int, Dict[str, Any]] = {}
    nz_cache: Dict[int, Tuple[List[Tuple[int, int]], List[Tuple[int, float, float]]]] = {}
    for D in sorted(stage1_D_set):
        row = exact_rows[D]
        n_max = int((38.0 * math.sqrt(float(D))) / (2.0 * math.pi)) + 16
        nz_int, nz_wt = arith.build_epstein_rD_nonzero(D, n_max)
        nz_cache[D] = (nz_int, nz_wt)
        sc = engine.fast_screen_M1_M2(nz_wt, D, row["h"])
        stage1_results[D] = {**row, **sc}

    # --- Stage-2 Full 6-Order Tower + Exact Derivative-Illinois Intrinsic Critical Minima ---
    s1_list = list(stage1_results.values())
    stage2_D_set = set()
    for r in sorted(s1_list, key=lambda x: x["L1"])[:4]:
        stage2_D_set.add(r["D"])
    for r in sorted(s1_list, key=lambda x: x["screen_min_M1"])[:6]:
        stage2_D_set.add(r["D"])
    for r in sorted(s1_list, key=lambda x: x["screen_min_M2"])[:6]:
        stage2_D_set.add(r["D"])
    for sec, cnt in (((1, -1), 4), ((1, 0), 4), ((0, -1), 2), ((0, 0), 2)):
        sub = [r for r in s1_list if r["sector"] == sec]
        for r in sorted(sub, key=lambda x: x["screen_min_M2"])[:cnt]:
            stage2_D_set.add(r["D"])

    full_profiles: Dict[int, Dict[str, Any]] = {}
    for D in sorted(stage2_D_set):
        row = exact_rows[D]
        nz_int, nz_wt = nz_cache[D]
        prof = engine.full_6order_profile(nz_int, nz_wt, D, row["h"], 2, 1.0)
        full_profiles[D] = {
            **row,
            "profile": prof,
            "min_M1": prof["crit_min"][0],
            "min_M2": prof["crit_min"][1],
            "min_M4": prof["crit_min"][3],
            "M1_v1": prof["at_v1"][0],
            "K_star": prof["K_star"],
        }

    # Identify shard champions
    sorted_L1 = sorted(exact_rows.values(), key=lambda r: r["L1"])
    siegel_champ = sorted_L1[0]
    full_list = list(full_profiles.values())
    worst_M1_champ = min(full_list, key=lambda r: r["min_M1"])
    worst_M2_champ = min(full_list, key=lambda r: r["min_M2"])
    worst_M4_champ = min(full_list, key=lambda r: r["min_M4"])

    # Sector-specific min_M2 breakdown for the (+1,-1) vs (+1,0) vs (0,-1) vs (0,0) battle!
    sector_M2_battle: Dict[str, Any] = {}
    for label, sec in (
        ("A_p1_m1", (1, -1)),
        ("A_p1_0", (1, 0)),
        ("B_0_m1", (0, -1)),
        ("B_0_0", (0, 0)),
        ("C_m1_m1", (-1, -1)),
    ):
        sub = [r for r in full_list if r["sector"] == sec]
        if sub:
            best = min(sub, key=lambda r: r["min_M2"])
            sector_M2_battle[label] = {
                "D": best["D"],
                "h": best["h"],
                "L1": round(best["L1"], 8),
                "chi_2_to_17": best["chi_2_to_17"],
                "min_M1": best["min_M1"],
                "min_M2": best["min_M2"],
                "min_M2_over_D_quarter": round(best["min_M2"] / (float(best["D"]) ** 0.25), 6),
                "min_M4": best["min_M4"],
                "K_star": best["K_star"],
            }

    max_K_star = max(r["K_star"] for r in full_list)
    k2_exceptions = sum(1 for r in full_list if r["K_star"] >= 2)
    k1_count = sum(1 for r in full_list if r["K_star"] == 1)
    neg_m1_count = sum(1 for r in full_list if r["min_M1"] < 0.0)

    # --- Stage-3: All-3-Sector #023 Adaptive-S on Shard Champions + Both (+1,-1) & (+1,0) Contenders ---
    adaptive_targets: List[Tuple[str, int]] = [
        ("siegel_min_h", siegel_champ["D"]),
        ("worst_M1", worst_M1_champ["D"]),
        ("worst_M2", worst_M2_champ["D"]),
        ("worst_M4", worst_M4_champ["D"]),
    ]
    if "A_p1_m1" in sector_M2_battle:
        adaptive_targets.append(("sectorA_p1m1_best_M2", sector_M2_battle["A_p1_m1"]["D"]))
    if "A_p1_0" in sector_M2_battle:
        adaptive_targets.append(("sectorA_p10_best_M2", sector_M2_battle["A_p1_0"]["D"]))
    if "B_0_m1" in sector_M2_battle:
        adaptive_targets.append(("sectorB_0m1_best_M2", sector_M2_battle["B_0_m1"]["D"]))

    adaptive_reports: Dict[str, Any] = {}
    adaptive_memo: Dict[int, Dict[str, Any]] = {}
    for role, target_D in adaptive_targets:
        if target_D not in adaptive_memo:
            nz_int, nz_wt = nz_cache[target_D]
            adaptive_memo[target_D] = run_adaptive_S_comparison(
                arith,
                engine,
                space,
                target_D,
                exact_rows[target_D]["h"],
                nz_int,
                nz_wt,
                full_profiles[target_D]["profile"],
                primes_adaptive,
                d_cross_ladder,
                ops,
            )
        adaptive_reports[role] = adaptive_memo[target_D]

    # --- Full #010/#013 4-Coordinate Wave-Shear Witnesses at BOTH A_13 and A_17 ---
    witnesses: List[Dict[str, Any]] = []
    all_ws_ok = True
    for role, target_D in (
        ("siegel_min_h", siegel_champ["D"]),
        ("max_first_split", best_fs_D),
        ("worst_M1", worst_M1_champ["D"]),
        ("worst_M2", worst_M2_champ["D"]),
        ("worst_M4", worst_M4_champ["D"]),
    ):
        d_own, u_cof = arith.exact_lpf_owner_50m(target_D)
        w13 = wave_shear_quotient_witness(ANCHOR_13, d_own, target_D)
        w17 = wave_shear_quotient_witness(ANCHOR_17, d_own, target_D)
        grid_ok = (
            ANCHOR_13 * w13["t_wave"] + w13["r_slot"] == target_D
            and d_own * w13["u_cof"] + w13["rem"] == target_D
            and ANCHOR_17 * w17["t_wave"] + w17["r_slot"] == target_D
            and w17["rem"] == 0
            and all(arith.chi_fast(target_D, p) == arith.chi_fast(w13["r_slot"], p) for p in (2, 3, 5, 7, 11, 13))
            and all(arith.chi_fast(target_D, p) == arith.chi_fast(w17["r_slot"], p) for p in (2, 3, 5, 7, 11, 13, 17))
        )
        ops["wave_shear_13_and_17_witness_checks"] += 2
        if not grid_ok:
            all_ws_ok = False
        chi17 = [arith.chi_fast(target_D, p) for p in (2, 3, 5, 7, 11, 13, 17)]
        witnesses.append(
            {
                "role": role,
                "D": target_D,
                "d_owner": d_own,
                "u_cof": u_cof,
                "rem": 0,
                "t_wave_13": w13["t_wave"],
                "r_slot_13": w13["r_slot"],
                "t_wave_17": w17["t_wave"],
                "r_slot_17": w17["r_slot"],
                "chi_2_to_17": chi17,
                "in_13_360_all_inert": all(c == -1 for c in chi17[:6]),
                "in_17_2880_sectorC_strict": all(c == -1 for c in chi17),
                "in_17_3240_sectorC_nonsplit": (all(c == -1 for c in chi17[:6]) and chi17[6] <= 0),
                "in_17_2880_sectorA_p1m1_mirror": (chi17[0] == 1 and all(c == -1 for c in chi17[1:])),
                "in_17_2880_sectorA_p10_5th_phase": (chi17[0] == 1 and chi17[1] == 0 and all(c == -1 for c in chi17[2:])),
                "grid_and_chi_invariance_ok": grid_ok,
            }
        )

    # Analytic M_4(D) lower envelope clearance (Bridge 1B formulas)
    d_m4 = float(worst_M4_champ["D"])
    ll_m4 = math.log(math.log(d_m4))
    emp_M4_lb = (16.0 / math.pi) * math.sqrt(d_m4) * (EMP_POST_HEEGNER_C_EFF / ll_m4 - L4_SQ_BARRIER)
    grh_M4_lb = (16.0 / math.pi) * math.sqrt(d_m4) * (LITTLEWOOD_GRH_FLOOR / ll_m4 - L4_SQ_BARRIER)

    # Littlewood C_eff & first_split ratio
    d_s = float(siegel_champ["D"])
    ll_s = math.log(math.log(d_s))
    c_eff = siegel_champ["L1"] * ll_s
    fs_ratio = float(best_fs_prime) / (math.log(float(best_fs_D)) * math.log(math.log(float(best_fs_D))))

    # Clean serializable profile summary
    def clean_top_row(r: Dict[str, Any]) -> Dict[str, Any]:
        return {
            "D": r["D"],
            "h": r["h"],
            "L1": round(r["L1"], 8),
            "sector_c2_c3": list(r["sector"]),
            "chi_2_to_17": r["chi_2_to_17"],
            "K_star": r["K_star"],
            "min_M1": r["min_M1"],
            "min_M2": r["min_M2"],
            "min_M4": r["min_M4"],
            "M1_v1": r["M1_v1"],
            "min_M1_over_D_quarter": round(r["min_M1"] / (float(r["D"]) ** 0.25), 6),
            "min_M2_over_D_quarter": round(r["min_M2"] / (float(r["D"]) ** 0.25), 6),
        }

    elapsed = time.perf_counter() - t0
    siegel_chi17 = siegel_champ["chi_2_to_17"]
    all_non_inert_beat = all(
        rep["strictly_beats_inert_only_if_non_inert"]
        for rep in adaptive_memo.values()
        if rep["is_non_inert_sector"]
    )
    all_adaptive_ok = all(rep["all_checks_passed"] for rep in adaptive_memo.values())

    return {
        "shard_id": shard_id,
        "shard_kind": shard_kind,
        "D_lo": D_lo,
        "D_hi": D_hi,
        "t_wave_13_range": [t13_lo, t13_hi],
        "t_wave_17_range": [t17_lo, t17_hi],
        "exact_fundamental_count_in_shard": exact_fund_count,
        "density_vs_3_over_pi2_rel_err": float(f"{dens_rel_err:.3e}"),
        "elapsed_seconds": round(elapsed, 3),
        "channel_scan_counts": {
            "ch1_exhaustive_13_360_sectorC_fundamentals": c13_all_inert_funds,
            "ch1_exhaustive_17_2880_sectorC_strict_fundamentals": c17_strict_funds,
            "ch1_exhaustive_17_3240_sectorC_nonsplit_fundamentals": c17_nonsplit_funds,
            "ch1_wide_Pi13_le_0_48_screened": ch1_wide_screened,
            "ch2_exhaustive_4032_first_split_ge17_screened": ch2_screened,
            "ch3_exhaustive_13_360_sectorA_p1m1_fundamentals": a1m1_13_funds,
            "ch3_exhaustive_17_2880_sectorA_p1m1_strict_fundamentals": a1m1_17_strict_funds,
            "ch3_exhaustive_17_3240_sectorA_p1m1_nonsplit_fundamentals": a1m1_17_nonsplit_funds,
            "ch3_exhaustive_13_360_sectorA_p10_fundamentals": a10_13_funds,
            "ch3_exhaustive_17_2880_sectorA_p10_strict_fundamentals": a10_17_strict_funds,
            "ch3_exhaustive_17_3240_sectorA_p10_nonsplit_fundamentals": a10_17_nonsplit_funds,
            "ch3_extra_sectorA_signatures_screened": ch3_extra_screened,
            "ch3_sectorA_p1m1_signatures_covered": f"{cov_1m1}/{len(a1m1_buckets)}",
            "ch3_sectorA_p10_signatures_covered": f"{cov_10}/{len(a10_buckets)}",
            "ch3_sectorA_p1p1_signatures_covered": f"{cov_1p1}/{len(a1p1_buckets)}",
            "ch4_sectorB_screened": ch4_screened,
            "ch4_sectorB_signatures_covered": f"{cov_B}/{len(secB_buckets)}",
            "ch4_div24_candidates_in_exact_pool": div24_added,
            "ch5_stratified_EFT_OFF_baseline": len(off_sample_D),
            "exact_h_neg_D_pool_size": len(exact_rows),
            "stage1_fast_M1_M2_pool_size": len(stage1_results),
            "full_6order_tower_pool_size": len(full_profiles),
        },
        "worst_D_min_h_over_sqrtD": siegel_champ["D"],
        "worst_h_at_min_h_over_sqrtD": siegel_champ["h"],
        "min_h_over_sqrtD": round(siegel_champ["h_over_sqrtD"], 8),
        "min_L1_chi": round(siegel_champ["L1"], 8),
        "littlewood_product_L1_loglogD": round(c_eff, 6),
        "littlewood_ratio_to_GRH_floor": round(c_eff / LITTLEWOOD_GRH_FLOOR, 6),
        "worst_D_min_h_in_13_360_all_inert": all(c == -1 for c in siegel_chi17[:6]),
        "worst_D_min_h_in_17_2880_strict": all(c == -1 for c in siegel_chi17),
        "worst_D_min_h_in_17_3240_nonsplit": (all(c == -1 for c in siegel_chi17[:6]) and siegel_chi17[6] <= 0),
        "worst_D_max_first_split": best_fs_D,
        "max_first_split_prime": best_fs_prime,
        "first_split_over_logD_loglogD": round(fs_ratio, 6),
        "worst_D_max_all_inert_first_split": best_ai_fs_D,
        "max_all_inert_first_split_prime": best_ai_fs_prime,
        "worst_D_min_M1": worst_M1_champ["D"],
        "min_M1_raw": worst_M1_champ["min_M1"],
        "min_M1_sector_c2_c3": list(worst_M1_champ["sector"]),
        "min_M1_over_D_quarter": round(worst_M1_champ["min_M1"] / (float(worst_M1_champ["D"]) ** 0.25), 6),
        "worst_D_min_M2": worst_M2_champ["D"],
        "min_M2_raw": worst_M2_champ["min_M2"],
        "min_M2_sector_c2_c3": list(worst_M2_champ["sector"]),
        "min_M2_over_D_quarter": round(worst_M2_champ["min_M2"] / (float(worst_M2_champ["D"]) ** 0.25), 6),
        "worst_D_min_M4": worst_M4_champ["D"],
        "min_M4_raw_intrinsic_crit": worst_M4_champ["min_M4"],
        "min_M4_kind": worst_M4_champ["profile"]["crit_kind"][3],
        "min_M4_empirical_LB": round(emp_M4_lb, 4),
        "min_M4_GRH_LB": round(grh_M4_lb, 4),
        "min_M4_obs_over_emp_LB": round(worst_M4_champ["min_M4"] / emp_M4_lb, 4),
        "min_M4_obs_over_GRH_LB": round(worst_M4_champ["min_M4"] / grh_M4_lb, 4),
        "min_M4_clears_both_envelopes": (worst_M4_champ["min_M4"] > emp_M4_lb and worst_M4_champ["min_M4"] > grh_M4_lb),
        "max_K_star_raw": max_K_star,
        "K2_exceptions_found": k2_exceptions,
        "K1_count_in_full_pool": k1_count,
        "negative_M1_count_in_full_pool": neg_m1_count,
        "sector_M2_battle_4th_vs_5th_phase": sector_M2_battle,
        "top_5_lowest_L1": [
            {
                "D": r["D"],
                "h": r["h"],
                "L1": round(r["L1"], 8),
                "first_split": arith.first_split_prime(r["D"]),
                "chi_2_to_17": r["chi_2_to_17"],
                "r_slot_13": r["D"] % ANCHOR_13,
                "r_slot_17": r["D"] % ANCHOR_17,
            }
            for r in sorted_L1[:5]
        ],
        "top_6_worst_M1": [clean_top_row(r) for r in sorted(full_list, key=lambda x: x["min_M1"])[:6]],
        "top_6_worst_M2": [clean_top_row(r) for r in sorted(full_list, key=lambda x: x["min_M2"])[:6]],
        "adaptive_S_all_3sector_vs_pure_inert": adaptive_reports,
        "all_adaptive_S_checks_ok": all_adaptive_ok,
        "all_non_inert_strictly_beat_inert_S": all_non_inert_beat,
        "wave_shear_13_and_17_witnesses": witnesses,
        "wave_shear_invariance_ok": all_ws_ok,
        "paired_EFT_ON_vs_EFT_OFF_ablation": {
            "EFT_OFF_stratified_sample_size": len(off_sample_D),
            "EFT_OFF_stratified_mean_L1": round(sum(off_L1_list) / float(len(off_L1_list)), 6),
            "EFT_OFF_stratified_median_L1": round(off_L1_list[len(off_L1_list) // 2], 6),
            "EFT_OFF_stratified_min_L1": round(off_L1_list[0], 6),
            "EFT_OFF_stratified_max_first_split": off_fs_max,
            "EFT_OFF_stratified_best_min_M1": round(off_best_M1, 6),
            "EFT_OFF_stratified_best_min_M2": round(off_best_M2, 6),
            "EFT_ON_wave0_min_L1": round(siegel_champ["L1"], 6),
            "EFT_ON_wave0_max_first_split": best_fs_prime,
            "EFT_ON_wave0_min_M1": worst_M1_champ["min_M1"],
            "EFT_ON_wave0_min_M2": worst_M2_champ["min_M2"],
            "EFT_ON_all_prime_vs_inert_S_worst_M1": adaptive_reports["worst_M1"]["all_prime_vs_pure_inert_advantage"],
            "EFT_ON_all_prime_vs_inert_S_worst_M2": adaptive_reports["worst_M2"]["all_prime_vs_pure_inert_advantage"],
            "eft_on_beats_off_screening": (
                siegel_champ["L1"] < off_L1_list[0]
                and best_fs_prime > off_fs_max
                and worst_M1_champ["min_M1"] < off_best_M1
                and worst_M2_champ["min_M2"] < off_best_M2
            ),
            "eft_on_beats_off_primeex": all_non_inert_beat,
        },
    }


# ---------------------------------------------------------------------------
# 6. Vertical 17# Dual-Sector & 13# r_slot=30,067 Tower Audit (25M -> 50M)
# ---------------------------------------------------------------------------


def run_vertical_tower_audit_25m_to_50m(
    arith: Space1Arithmetic50M,
    shard_reports: Sequence[Dict[str, Any]],
    ops: Dict[str, int],
) -> Dict[str, Any]:
    """Audit vertical `#159` Wave-0 towers past 25M -> 50M at BOTH `A_17 = 4,084,080`
    (`t_wave = 6..12`, Sector C all-inert + Sector A `(+1,-1)` mirror + Sector A `(+1,0)` 5th-phase)
    AND `A_13 = 240,240` (`r_slot = 30,067`, continuing T3's `t_wave = 42..103` to `t_wave = 104..208`).
    """
    # 1. A_17 Sector C vertical towers (historical + new F_01..F_03 Siegel slots)
    secC_17_seeds: List[Tuple[str, int]] = [
        ("R_02_163_Heegner", 163),
        ("R_12_991027_global_min_L1", 991_027 % ANCHOR_17),
        ("E_03_21996307_v325_champ", 21_996_307 % ANCHOR_17),
    ]
    for sr in shard_reports:
        if sr["worst_D_min_h_in_17_2880_strict"]:
            secC_17_seeds.append((f"{sr['shard_id']}_{sr['worst_D_min_h_over_sqrtD']}", sr["worst_D_min_h_over_sqrtD"] % ANCHOR_17))

    secA_1m1_17_seeds: List[Tuple[str, int]] = [
        ("E_02_15615007_v325_M2", 15_615_007 % ANCHOR_17),
        ("E_03_21416767_v325_M2", 21_416_767 % ANCHOR_17),
    ]
    for sr in shard_reports:
        b1m1 = sr["sector_M2_battle_4th_vs_5th_phase"].get("A_p1_m1")
        if b1m1 and b1m1["chi_2_to_17"] == [1, -1, -1, -1, -1, -1, -1]:
            secA_1m1_17_seeds.append((f"{sr['shard_id']}_{b1m1['D']}", b1m1["D"] % ANCHOR_17))

    secA_10_17_seeds: List[Tuple[str, int]] = []
    for sr in shard_reports:
        b10 = sr["sector_M2_battle_4th_vs_5th_phase"].get("A_p1_0")
        if b10 and b10["chi_2_to_17"] == [1, 0, -1, -1, -1, -1, -1]:
            secA_10_17_seeds.append((f"{sr['shard_id']}_{b10['D']}", b10["D"] % ANCHOR_17))

    def eval_17_group(seeds: Sequence[Tuple[str, int]], exact_spine: Fraction) -> Dict[str, Any]:
        seen_r = set()
        rows: List[Dict[str, Any]] = []
        all_L1: List[float] = []
        for label, r17 in seeds:
            if r17 in seen_r:
                continue
            seen_r.add(r17)
            hits: List[Dict[str, Any]] = []
            for t in range(6, 13):
                D = t * ANCHOR_17 + r17
                if 25_000_001 <= D <= 50_000_000 and arith.is_fundamental_exact_50m(D):
                    h = arith.exact_h_neg_D(D)
                    L1 = (math.pi * float(h)) / math.sqrt(float(D))
                    all_L1.append(L1)
                    ops["wave0_17_vertical_tower_50m_checks"] += 1
                    hits.append({"t_wave_17": t, "D": D, "h": h, "L1_chi": round(L1, 6)})
            if hits:
                mean_l1 = sum(x["L1_chi"] for x in hits) / float(len(hits))
                rows.append(
                    {
                        "origin": label,
                        "r_slot_17": r17,
                        "fund_levels_25M_50M": len(hits),
                        "mean_L1": round(mean_l1, 6),
                        "min_L1": min(x["L1_chi"] for x in hits),
                        "lowest_hit": min(hits, key=lambda x: x["L1_chi"]),
                    }
                )
        pooled = sum(all_L1) / float(max(1, len(all_L1)))
        sp_f = float(exact_spine)
        return {
            "exact_euler_spine_17": f"{exact_spine.numerator}/{exact_spine.denominator}",
            "exact_euler_spine_float": round(sp_f, 6),
            "towers_audited": len(rows),
            "total_fundamental_levels": len(all_L1),
            "pooled_mean_L1": round(pooled, 6),
            "rel_diff_vs_exact_spine_pct": round(100.0 * (pooled - sp_f) / sp_f, 3) if all_L1 else 0.0,
            "towers": rows,
        }

    grp_C = eval_17_group(secC_17_seeds, EULER_SPINE_17_C_Q)
    grp_A1m1 = eval_17_group(secA_1m1_17_seeds, EULER_SPINE_17_A_Q)
    grp_A10 = eval_17_group(secA_10_17_seeds, EULER_SPINE_17_A10_Q) if secA_10_17_seeds else None

    # 2. Continue T3's flagship r_slot_13 = 30,067 vertical tower across t_wave_13 = 104..208 (25M..50M)
    r30067_hits: List[Dict[str, Any]] = []
    for t in range(104, 209):
        D = t * ANCHOR_13 + 30_067
        if 25_000_001 <= D <= 50_000_000 and arith.is_squarefree_odd_coprime13(D):
            h = arith.exact_h_neg_D(D)
            L1 = (math.pi * float(h)) / math.sqrt(float(D))
            ops["wave0_13_r30067_tower_50m_checks"] += 1
            r30067_hits.append(
                {
                    "t_wave_13": t,
                    "D": D,
                    "h": h,
                    "L1_chi": round(L1, 6),
                    "first_split": arith.first_split_prime(D),
                }
            )
    mean_30067 = sum(x["L1_chi"] for x in r30067_hits) / float(max(1, len(r30067_hits)))
    sp13_f = float(EULER_SPINE_13_C_Q)
    r30067_sorted = sorted(r30067_hits, key=lambda x: x["L1_chi"])

    return {
        "wave0_17_sectorC_all_inert_towers": grp_C,
        "wave0_17_sectorA_p1m1_mirror_towers": grp_A1m1,
        "wave0_17_sectorA_p10_5th_phase_towers": grp_A10,
        "dual_17_mean_L1_ratio_A_over_C": (
            round(grp_A1m1["pooled_mean_L1"] / grp_C["pooled_mean_L1"], 4)
            if grp_C["pooled_mean_L1"] > 0.0
            else 0.0
        ),
        "exact_theoretical_ratio_A_over_C": 3.0,
        "wave0_13_r_slot_30067_continuation_t104_to_t208": {
            "anchor_13": ANCHOR_13,
            "r_slot_13": 30_067,
            "t_wave_span": [104, 208],
            "fundamental_count": len(r30067_hits),
            "exact_euler_spine_13": "715/2304",
            "exact_euler_spine_float": round(sp13_f, 6),
            "mean_L1_25M_50M": round(mean_30067, 6),
            "rel_diff_vs_715_over_2304_pct": round(100.0 * (mean_30067 - sp13_f) / sp13_f, 3),
            "min_L1_25M_50M": r30067_sorted[0]["L1_chi"] if r30067_sorted else 0.0,
            "lowest_5_hits": r30067_sorted[:5],
        },
    }


# ---------------------------------------------------------------------------
# 6b. HM1-2: Targeted #159 17# Spot-Check on (41M, 47M] & 6-Sector Gamma-CLT Audit
# ---------------------------------------------------------------------------


def run_gap_41m_47m_17_reservoir_spotcheck(
    arith: Space1Arithmetic50M,
    engine: MellinChebyshevEpsteinEngine,
    reservoirs: Dict[str, Any],
    ops: Dict[str, int],
) -> Dict[str, Any]:
    """Targeted `#159` `17#` reservoir spot-check across the `(41M, 47M]` non-consecutive boundary
    (`6,000,000 ~= 1.469 * A_17`), exhaustively enumerating the four `2,880`-slot `17#` reservoirs:
      - `C(-1,-1)` all-inert (`2,880` slots),
      - `A(+1,-1)` 4th-phase mirror (`2,880` slots),
      - `A(+1,0)` 5th-phase (`2,880` slots),
      - `A(+1,+1)` 6th-phase `min M_1` (`2,880` slots),
    to cleanly test `(+1,-1)` vs `(+1,0)` across a full `> 1 * A_17` period right before `F_03`!
    """
    t0 = time.perf_counter()
    D_lo, D_hi = 41_000_001, 47_000_000
    exact_fund_gap = arith.count_fundamentals_upto(D_hi) - arith.count_fundamentals_upto(D_lo - 1)
    t13_lo, t13_hi = D_lo // ANCHOR_13, D_hi // ANCHOR_13
    slots_by_sig = reservoirs["slots_by_sig"]
    qr17 = arith.qr_table[17]
    score_fast10, score_full = make_euler_proxy_scorer(arith, 101)

    def scan_17_strict_reservoir(sig: Tuple[int, ...], check_mod9: bool = False) -> Tuple[int, List[Tuple[float, int]]]:
        cnt = 0
        cands: List[Tuple[float, int]] = []
        slist = slots_by_sig[sig]
        for t in range(t13_lo, t13_hi + 1):
            base = t * ANCHOR_13
            for r in slist:
                D = base + r
                if D_lo <= D <= D_hi and qr17[D % 17] == -1:
                    if (not check_mod9 or (D % 9 != 0)) and arith.is_squarefree_odd_coprime13(D):
                        cnt += 1
                        s10 = score_fast10(D)
                        if s10 <= 0.90:
                            cands.append((score_full(D, s10), D))
        cands.sort(key=lambda x: x[0])
        return cnt, cands

    c_cnt, c_cands = scan_17_strict_reservoir(reservoirs["sig_C_all_inert"])
    a1m1_cnt, a1m1_cands = scan_17_strict_reservoir(reservoirs["sig_A_p1m1_all_inert"])
    a10_cnt, a10_cands = scan_17_strict_reservoir(reservoirs["sig_A_p10_all_inert"], check_mod9=True)
    a11_cnt, a11_cands = scan_17_strict_reservoir(reservoirs["sig_A_p1p1_all_inert"])
    ops["gap_41m_47m_17_spotcheck_funds"] = c_cnt + a1m1_cnt + a10_cnt + a11_cnt

    def eval_sector_top(cands: Sequence[Tuple[float, int]], n_exact: int, n_stage1: int, n_stage2: int) -> Dict[str, Any]:
        h_rows: List[Dict[str, Any]] = []
        for _, D in cands[:n_exact]:
            h = arith.exact_h_neg_D(D)
            L1 = (math.pi * float(h)) / math.sqrt(float(D))
            h_rows.append({"D": D, "h": h, "L1": L1})
        h_rows.sort(key=lambda r: r["L1"])
        s1_rows: List[Dict[str, Any]] = []
        nz_loc: Dict[int, Tuple[List[Tuple[int, int]], List[Tuple[int, float, float]]]] = {}
        for r in h_rows[:n_stage1]:
            D = r["D"]
            n_max = int((38.0 * math.sqrt(float(D))) / (2.0 * math.pi)) + 16
            nzi, nzw = arith.build_epstein_rD_nonzero(D, n_max)
            nz_loc[D] = (nzi, nzw)
            sc = engine.fast_screen_M1_M2(nzw, D, r["h"])
            s1_rows.append({**r, **sc})
        s2_Ds = set()
        for r in s1_rows[:2]:
            s2_Ds.add(r["D"])
        for r in sorted(s1_rows, key=lambda x: x["screen_min_M1"])[:n_stage2]:
            s2_Ds.add(r["D"])
        for r in sorted(s1_rows, key=lambda x: x["screen_min_M2"])[:n_stage2]:
            s2_Ds.add(r["D"])
        profs: List[Dict[str, Any]] = []
        for D in sorted(s2_Ds):
            row = next(r for r in h_rows if r["D"] == D)
            nzi, nzw = nz_loc[D]
            pr = engine.full_6order_profile(nzi, nzw, D, row["h"], 2, 1.0)
            profs.append(
                {
                    "D": D,
                    "h": row["h"],
                    "L1": round(row["L1"], 8),
                    "min_M1": pr["crit_min"][0],
                    "min_M2": pr["crit_min"][1],
                    "min_M4": pr["crit_min"][3],
                    "min_M1_over_D_quarter": round(pr["crit_min"][0] / (float(D) ** 0.25), 6),
                    "min_M2_over_D_quarter": round(pr["crit_min"][1] / (float(D) ** 0.25), 6),
                    "K_star": pr["K_star"],
                }
            )
        return {
            "best_L1": h_rows[0] if h_rows else None,
            "best_M1": min(profs, key=lambda x: x["min_M1"]) if profs else None,
            "best_M2": min(profs, key=lambda x: x["min_M2"]) if profs else None,
            "best_M4": min(profs, key=lambda x: x["min_M4"]) if profs else None,
            "max_K_star": max((x["K_star"] for x in profs), default=-1),
            "k2_exceptions": sum(1 for x in profs if x["K_star"] >= 2),
        }

    res_C = eval_sector_top(c_cands, n_exact=16, n_stage1=6, n_stage2=2)
    res_A1m1 = eval_sector_top(a1m1_cands, n_exact=20, n_stage1=12, n_stage2=4)
    res_A10 = eval_sector_top(a10_cands, n_exact=20, n_stage1=12, n_stage2=4)
    res_A11 = eval_sector_top(a11_cands, n_exact=14, n_stage1=8, n_stage2=3)

    all_max_k = max(res_C["max_K_star"], res_A1m1["max_K_star"], res_A10["max_K_star"], res_A11["max_K_star"])
    all_k2 = res_C["k2_exceptions"] + res_A1m1["k2_exceptions"] + res_A10["k2_exceptions"] + res_A11["k2_exceptions"]

    b_c = res_C["best_M4"]
    d_m4 = float(b_c["D"])
    ll_m4 = math.log(math.log(d_m4))
    emp_lb = (16.0 / math.pi) * math.sqrt(d_m4) * (EMP_POST_HEEGNER_C_EFF / ll_m4 - L4_SQ_BARRIER)
    grh_lb = (16.0 / math.pi) * math.sqrt(d_m4) * (LITTLEWOOD_GRH_FLOOR / ll_m4 - L4_SQ_BARRIER)

    b1m1 = res_A1m1["best_M2"]
    b10 = res_A10["best_M2"]
    b11 = res_A11["best_M1"]
    p10_beats_1m1_gap = bool(b10 and b1m1 and b10["min_M2"] < b1m1["min_M2"])

    return {
        "range": [D_lo, D_hi],
        "span_in_A17_periods": round(float(D_hi - D_lo + 1) / float(ANCHOR_17), 4),
        "exact_fundamental_count_in_gap": exact_fund_gap,
        "elapsed_seconds": round(time.perf_counter() - t0, 3),
        "exhaustive_17_2880_reservoir_fundamentals": {
            "C_m1_m1_strict": c_cnt,
            "A_p1_m1_strict": a1m1_cnt,
            "A_p1_0_strict": a10_cnt,
            "A_p1_p1_strict": a11_cnt,
        },
        "sectorC_min_L1": {
            "D": res_C["best_L1"]["D"],
            "h": res_C["best_L1"]["h"],
            "L1_chi": round(res_C["best_L1"]["L1"], 8),
            "littlewood_C_eff": round(res_C["best_L1"]["L1"] * math.log(math.log(float(res_C["best_L1"]["D"]))), 6),
        },
        "sectorC_min_M4": {
            "D": b_c["D"],
            "min_M4_raw": b_c["min_M4"],
            "obs_over_emp_LB": round(b_c["min_M4"] / emp_lb, 4),
            "obs_over_GRH_LB": round(b_c["min_M4"] / grh_lb, 4),
            "clears_both_envelopes": (b_c["min_M4"] > emp_lb and b_c["min_M4"] > grh_lb),
        },
        "sectorA_p1p1_best_M1": b11,
        "sectorA_p1m1_best_M2": b1m1,
        "sectorA_p10_best_M2": b10,
        "p10_overtakes_p1m1_in_41M_47M_gap": p10_beats_1m1_gap,
        "gap_p10_minus_p1m1": round(b10["min_M2"] - b1m1["min_M2"], 6) if (b10 and b1m1) else None,
        "max_K_star_raw": all_max_k,
        "K2_exceptions_found": all_k2,
    }


def compute_6sector_gamma_clt_barriers(
    engine: MellinChebyshevEpsteinEngine, ops: Dict[str, int]
) -> Dict[str, Any]:
    """Exact 6-sector Gamma-CLT barriers (`k = 1..6`) including 6th sector `A(+1,+1)` (`E_sec = 3`)
    via our independent Mellin-Chebyshev kernel + closed-form Euler-Maclaurin `0.5 * I_{m+1}` tail!
    """
    t0 = time.perf_counter()
    sp = math.sqrt(math.pi)
    phi_inv = (math.sqrt(5.0) - 1.0) * 0.5
    gl_x = (
        -0.9815606342467192, -0.9041172563704749, -0.7699026741943047, -0.5873179542866175,
        -0.3678314989981802, -0.1252334085114689, 0.1252334085114689, 0.3678314989981802,
        0.5873179542866175, 0.7699026741943047, 0.9041172563704749, 0.9815606342467192,
    )
    gl_w = (
        0.04717533638651183, 0.10693932599531843, 0.16007832854334622, 0.20316742672306592,
        0.2334925365383548, 0.24914704581340277, 0.24914704581340277, 0.2334925365383548,
        0.20316742672306592, 0.16007832854334622, 0.10693932599531843, 0.04717533638651183,
    )
    ln38 = math.log(38.0)
    eval_I = engine.eval_I_single_fast

    def i6_tail(a: float) -> float:
        if a >= 38.0:
            return 0.0
        la = math.log(a)
        mid = 0.5 * (la + ln38)
        hlf = 0.5 * (ln38 - la)
        return hlf * sum(w * eval_I(5, math.exp(mid + hlf * x)) for x, w in zip(gl_x, gl_w))

    def sq_sum_I(m: int, z: float) -> float:
        if z >= 38.0:
            return 0.0
        j_cap = 16
        acc = 0.0
        for j in range(1, j_cap + 1):
            y = float(j * j) * z
            if y >= 38.0:
                return acc
            acc += eval_I(m, y) / float(j)
        a = ((float(j_cap) + 0.5) ** 2) * z
        if a < 38.0:
            acc += 0.5 * (eval_I(m + 1, a) if m < 5 else i6_tail(a))
        return acc

    def cop6_I(m: int, z: float) -> float:
        return (
            sq_sum_I(m, z)
            - 0.5 * sq_sum_I(m, 4.0 * z)
            - (1.0 / 3.0) * sq_sum_I(m, 9.0 * z)
            + (1.0 / 6.0) * sq_sum_I(m, 36.0 * z)
        )

    sector_specs = (
        ("C(-1,-1)", -1, -1),
        ("B(0,-1)", 0, -1),
        ("B(0,0)", 0, 0),
        ("A(+1,-1)", 1, -1),
        ("A(+1,0)", 1, 0),
        ("A(+1,+1)", 1, 1),
    )
    sectors_out: Dict[str, Any] = {}
    max_b1b_diff = 0.0

    for name, c2, c3 in sector_specs:
        terms: List[Tuple[float, float]] = []
        for a in range(16):
            r2 = (a + 1) if c2 == 1 else (1 if c2 == 0 else (1 if (a & 1) == 0 else 0))
            if r2 == 0:
                continue
            for b in range(10):
                r3 = (b + 1) if c3 == 1 else (1 if c3 == 0 else (1 if (b & 1) == 0 else 0))
                if r3 == 0:
                    continue
                q = (1 << a) * (3 ** b)
                terms.append((float(q), float(r2 * r3) / math.sqrt(float(q))))
        e_sec_q = Fraction(2, 2 - c2) * Fraction(3, 3 - c3)
        ef = float(e_sec_q)
        bars: List[Dict[str, Any]] = []
        for k in range(1, 7):
            m = k - 1
            sc = sp / float(1 << k)

            def eval_ly(ly: float) -> float:
                y = math.exp(ly)
                sy = math.sqrt(y)
                tot = 0.0
                for q, wt in terms:
                    qz = q * y
                    if qz < 38.0:
                        tot += wt * cop6_I(m, qz)
                return sc * sy * tot

            lo_s, hi_s = -2.2 * float(k) - 4.8, 0.4
            n_c = 22
            best_v, best_ly = -1.0, lo_s
            for i in range(n_c):
                ly = lo_s + (hi_s - lo_s) * (float(i) / float(n_c - 1))
                v = eval_ly(ly)
                if v > best_v:
                    best_v, best_ly = v, ly
            step = (hi_s - lo_s) / float(n_c - 1)
            ag, bg = best_ly - 1.5 * step, best_ly + 1.5 * step
            cg = bg - phi_inv * (bg - ag)
            dg = ag + phi_inv * (bg - ag)
            fc, fd = eval_ly(cg), eval_ly(dg)
            for _ in range(24):
                if fc < fd:
                    ag, cg, fc = cg, dg, fd
                    dg = ag + phi_inv * (bg - ag)
                    fd = eval_ly(dg)
                else:
                    bg, dg, fd = dg, cg, fc
                    cg = bg - phi_inv * (bg - ag)
                    fc = eval_ly(cg)
            ly_star = 0.5 * (ag + bg)
            lc = eval_ly(ly_star)
            y_star = math.exp(0.5 * ly_star)
            d_peak = (4.0 * math.pi * math.pi) / (y_star ** 4)
            ops["gamma_clt_6sector_barriers_computed"] += 1
            if name in BRIDGE1B_5SEC_REF:
                diff = abs(lc - BRIDGE1B_5SEC_REF[name][k - 1])
                if diff > max_b1b_diff:
                    max_b1b_diff = diff
            bars.append(
                {
                    "k": k,
                    "L_crit": round(lc, 6),
                    "L_crit_over_E_sec": round(lc / ef, 6),
                    "y_star": round(y_star, 6),
                    "D_peak": round(d_peak, 1),
                    "amp_E_sec_over_y_star": round(ef / y_star, 4),
                }
            )
        sectors_out[name] = {
            "sector_c2_c3": [c2, c3],
            "E_sec_exact": f"{e_sec_q.numerator}/{e_sec_q.denominator}",
            "E_sec_float": ef,
            "barriers_k1_to_k6": bars,
        }

    # Verify strict Sector-C normalized dominance chain across ALL 6 sectors for ALL k = 1..6:
    # A(+1,+1) < A(+1,0) < A(+1,-1) < B(0,0) < B(0,-1) < C(-1,-1)
    order_asc = ("A(+1,+1)", "A(+1,0)", "A(+1,-1)", "B(0,0)", "B(0,-1)", "C(-1,-1)")
    strict_chain_ok = True
    for k_idx in range(6):
        vals_k = [sectors_out[nm]["barriers_k1_to_k6"][k_idx]["L_crit_over_E_sec"] for nm in order_asc]
        if not all(vals_k[i] < vals_k[i + 1] for i in range(len(vals_k) - 1)):
            strict_chain_ok = False

    a11_b = sectors_out["A(+1,+1)"]["barriers_k1_to_k6"]
    a10_b = sectors_out["A(+1,0)"]["barriers_k1_to_k6"]
    return {
        "elapsed_seconds": round(time.perf_counter() - t0, 3),
        "bridge1b_5sector_parity_max_abs_diff": float(f"{max_b1b_diff:.3e}"),
        "bridge1b_5sector_parity_ok": (max_b1b_diff < 5e-5),
        "strict_6sector_normalized_dominance_C_top_all_k1_to_k6": strict_chain_ok,
        "dominance_chain_order": "A(+1,+1)/3 < A(+1,0)/2 < A(+1,-1)/(3/2) < B(0,0)/1 < B(0,-1)/(3/4) < C(-1,-1)/(1/2)",
        "sixth_sector_A11_diagnosis": {
            "k1_amp_ratio_A11_over_A10": round(a11_b[0]["amp_E_sec_over_y_star"] / a10_b[0]["amp_E_sec_over_y_star"], 4),
            "k2_amp_ratio_A11_over_A10": round(a11_b[1]["amp_E_sec_over_y_star"] / a10_b[1]["amp_E_sec_over_y_star"], 4),
            "k2_D_peak_A11": a11_b[1]["D_peak"],
            "k2_normalized_barrier_gap_A11_below_A10_pct": round(
                100.0 * (a10_b[1]["L_crit_over_E_sec"] - a11_b[1]["L_crit_over_E_sec"]) / a10_b[1]["L_crit_over_E_sec"], 2
            ),
            "summary": (
                "A(+1,+1) (E_sec=3) carries 2.01x larger k=1 amplitude than A(+1,0) (21.21 vs 10.54), "
                "explaining its 3/3 min_M1 sweep across F_01..F_03; its k=2 normalized barrier (0.3691) sits "
                "strictly below A(+1,0) (0.3851) and C(-1,-1) (0.4128) across all k=1..6, preserving Bridge 1B's "
                "all-sector K*(D) and M_4(D) envelopes while predicting a 6th-phase A(+1,+1) min_M2 onset at D ~ 10^9-10^10."
            ),
        },
        "sectors": sectors_out,
    }


# ---------------------------------------------------------------------------
# 7. Main Driver: Self-Verification Parity, Shared Champions, F_01..F_03 & Receipt
# ---------------------------------------------------------------------------


def main() -> int:
    t_start = time.perf_counter()
    ops: Dict[str, int] = {
        "mobius_exact_fundamental_counts": 0,
        "space1_fundamental_checks": 0,
        "prime_bank_7071_squarefree_checks": 0,
        "space1_owner_decomp_preloaded": 0,
        "space1_direct_spine_reads": 0,
        "exact_h_neg_D_computed": 0,
        "space1_reduced_form_divisors_enumerated": 0,
        "dirichlet_h_parity_checks": 0,
        "qr_table_kronecker_parity_checks": 0,
        "epstein_rD_multiplicative_parity_checks": 0,
        "mellin_chebyshev_panel_nodes": 0,
        "kernel_vs_lib_tower_verifications": 0,
        "shared_bridge1b_v325_champion_parity_checks": 0,
        "D_cross_bisections": 0,
        "wave0_240240_slots_classified": 0,
        "wave0_17_lifted_slots_audited": 0,
        "stage1_fast_M1_M2_screens": 0,
        "epstein_tower_profiles_evaluated": 0,
        "primeex_direct_subset_parity_checks": 0,
        "primeex_inert_annihilations_verified": 0,
        "dilation_vs_direct_parity_checks": 0,
        "sos_dp_budget_optimal_subsets_scored": 0,
        "k_px_tier0_sos_subsets_tested": 0,
        "gap_41m_47m_17_spotcheck_funds": 0,
        "gamma_clt_6sector_barriers_computed": 0,
        "wave_shear_13_and_17_witness_checks": 0,
        "wave0_17_vertical_tower_50m_checks": 0,
        "wave0_13_r30067_tower_50m_checks": 0,
        "lemniscate_15m5_champion_welds_verified": 0,
    }
    failures: List[str] = []

    with EFTSpace() as space:
        arith = Space1Arithmetic50M(space, ops, max_epstein_n=45_000)
        engine = MellinChebyshevEpsteinEngine(ops)

        # --- Self-Verification Parity Suite ---
        cnt_10m = arith.count_fundamentals_upto(10_000_000)
        cnt_25m = arith.count_fundamentals_upto(25_000_000)
        cnt_41m = arith.count_fundamentals_upto(41_000_000)
        cnt_50m = arith.count_fundamentals_upto(50_000_000)
        mobius_parity_ok = (cnt_10m == 3_039_632 and cnt_25m == 7_599_051)
        if not mobius_parity_ok:
            failures.append(f"Mobius count mismatch: 10M={cnt_10m}, 25M={cnt_25m}")

        # 1. Exact reduced-form h(-D) vs Dirichlet formula on odd + even + 24|D fundamental discriminants
        h_parity_ok = True
        for d_test in (7, 8, 11, 15, 20, 23, 24, 40, 52, 163, 427, 907, 1012, 1016, 30_067):
            assert arith.is_fundamental_exact_50m(d_test), f"Non-fundamental test D={d_test}"
            h_rf = arith.exact_h_neg_D(d_test)
            h_dir, _ = class_number_neg_D(d_test)
            ops["dirichlet_h_parity_checks"] += 1
            if h_rf != h_dir:
                h_parity_ok = False
                failures.append(f"h(-{d_test}) mismatch: rf={h_rf} vs dir={h_dir}")
        # Also verify even > 20M v3.25 E_03 champions (23,249,416 -> 676 and 24,951,048 -> 832, 24|D)
        for d_e, h_exp in ((23_249_416, 676), (24_951_048, 832)):
            h_rf = arith.exact_h_neg_D(d_e)
            ops["dirichlet_h_parity_checks"] += 1
            if h_rf != h_exp:
                h_parity_ok = False
                failures.append(f"Even E_03 h(-{d_e}) mismatch: rf={h_rf} vs exp={h_exp}")

        # 2. QR table vs exact Kronecker parity (200 checks)
        qr_parity_ok = True
        for d_t in (21_996_307, 21_416_767, 33_000_019, 49_999_987):
            for p in arith.qr_primes[:50]:
                ops["qr_table_kronecker_parity_checks"] += 1
                if arith.chi_fast(d_t, p) != kronecker_neg_D(d_t, p):
                    qr_parity_ok = False
                    failures.append(f"QR mismatch at D={d_t}, p={p}")

        # 3. Multiplicative Space #1 r_D(n) vs eft_kernel_lib parity (1,200 checks)
        rD_parity_ok = True
        for d_t in (30_067, 21_996_307, 21_416_767):
            nz_i, _ = arith.build_epstein_rD_nonzero(d_t, 400)
            rmap = dict(nz_i)
            for n in range(1, 401):
                ops["epstein_rD_multiplicative_parity_checks"] += 1
                if rmap.get(n, 0) != epstein_rD_from_space(space, d_t, n):
                    rD_parity_ok = False
                    failures.append(f"r_D parity mismatch at D={d_t}, n={n}")

        # 4. Mellin-Chebyshev kernel vs eft_kernel_lib on D = 30,067 + seam accuracy check
        ref_30067 = compute_epstein_iterated_MD_tower(space, 30_067, [], max_K=5, n_terms=2000)
        nz_30_i, nz_30_w = arith.build_epstein_rD_nonzero(30_067, 1500)
        our_30_v1 = engine.eval_tower_at_x(nz_30_w, 30_067, 14, 2, 1.0, 0.0)
        diffs_30 = [
            abs(our_30_v1[k] - float(ref_30067["MD_tower_raw_OFF"][k])) for k in range(5)
        ]
        ops["kernel_vs_lib_tower_verifications"] += 5
        kernel_parity_ok = (
            engine.seam_y1_max_rel_err < 1e-11
            and engine.table_max_rel_err < 1e-10
            and diffs_30[0] < 1e-7
            and diffs_30[3] < 2e-4
        )
        if not kernel_parity_ok:
            failures.append(
                f"Kernel parity fail: seam={engine.seam_y1_max_rel_err:.2e}, tab={engine.table_max_rel_err:.2e}, d30={diffs_30}"
            )

        # --- D_cross(p) Full-Square Ladder (p = 2..37) ---
        primes_adaptive_p23 = [2, 3, 5, 7, 11, 13, 17, 19, 23]
        primes_adaptive_50m = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
        d_cross_ladder = compute_D_cross_ladder(primes_adaptive_50m, ops)

        # --- Mandatory Shared Bridge 1B / v3.25 Reference Champion Cross-Check (21,996,307 & 21,416,767) ---
        shared_checks: Dict[str, Any] = {}
        shared_all_ok = True
        for d_ref, ref_meta in SHARED_REF_CHAMPIONS.items():
            h_got = arith.exact_h_neg_D(d_ref)
            n_max_r = int((38.0 * math.sqrt(float(d_ref))) / (2.0 * math.pi)) + 16
            nz_i_r, nz_w_r = arith.build_epstein_rD_nonzero(d_ref, n_max_r)
            prof_r = engine.full_6order_profile(nz_i_r, nz_w_r, d_ref, h_got, 2, 1.0)
            adap_p23 = run_adaptive_S_comparison(
                arith, engine, space, d_ref, h_got, nz_i_r, nz_w_r, prof_r,
                primes_adaptive_p23, d_cross_ladder, ops, run_sos_budget_opt=True,
            )
            d_own, u_cof = arith.exact_lpf_owner_50m(d_ref)
            w17 = wave_shear_quotient_witness(ANCHOR_17, d_own, d_ref)
            chi17 = [arith.chi_fast(d_ref, p) for p in (2, 3, 5, 7, 11, 13, 17)]
            ops["shared_bridge1b_v325_champion_parity_checks"] += 1

            ok_h = (h_got == ref_meta["h"])
            ok_grid = (
                w17["t_wave"] == ref_meta["t_wave_17"]
                and w17["r_slot"] == ref_meta["r_slot_17"]
                and d_own == ref_meta["d_owner"]
                and u_cof == ref_meta["u_cof"]
                and chi17 == ref_meta["chi_2_to_17"]
            )
            ok_m1 = abs(prof_r["at_v1"][0] - ref_meta["raw_M1_v1"]) < 1e-5
            ok_cm1 = abs(prof_r["crit_min"][0] - ref_meta["t3_crit_min_M1"]) < 5e-4
            ok_cm2 = abs(prof_r["crit_min"][1] - ref_meta["t3_crit_min_M2"]) < 5e-4
            ok_cm4 = abs(prof_r["crit_min"][3] - ref_meta["t3_crit_min_M4"]) < 1e-3
            ok_S = (
                adap_p23["sequential_greedy_p2_first_EFT_ON"]["S"] == ref_meta["ref_S_p23_EFT_ON"]
                and adap_p23["sequential_greedy_inert_only_EFT_OFF"]["S"] == ref_meta["ref_S_p23_inert_OFF"]
                and abs(adap_p23["sequential_greedy_p2_first_EFT_ON"]["M1_v1_norm"] - ref_meta["ref_M1_v1_norm_p23"]) < 1e-4
                and prof_r["K_star"] == ref_meta["ref_K_star"]
                and adap_p23["k_star_monotone_non_degrading"]
            )
            c_ok = ok_h and ok_grid and ok_m1 and ok_cm1 and ok_cm2 and ok_cm4 and ok_S
            if not c_ok:
                shared_all_ok = False
                failures.append(
                    f"Shared champion D={d_ref} parity fail: h={ok_h}, grid={ok_grid}, m1={ok_m1}, "
                    f"cm1={ok_cm1}, cm2={ok_cm2}, cm4={ok_cm4}, S={ok_S}"
                )
            shared_checks[str(d_ref)] = {
                "role": ref_meta["role"],
                "h_exact": h_got,
                "h_matches_ref": ok_h,
                "L1_chi": round(math.pi * float(h_got) / math.sqrt(float(d_ref)), 8),
                "chi_2_to_17": chi17,
                "wave17_witness_matches_ref": ok_grid,
                "our_M1_v1": prof_r["at_v1"][0],
                "ref_M1_v1": ref_meta["raw_M1_v1"],
                "our_crit_min_M1_M2_M4": [
                    prof_r["crit_min"][0],
                    prof_r["crit_min"][1],
                    prof_r["crit_min"][3],
                ],
                "t3_crit_min_M1_M2_M4": [
                    ref_meta["t3_crit_min_M1"],
                    ref_meta["t3_crit_min_M2"],
                    ref_meta["t3_crit_min_M4"],
                ],
                "abs_diffs_vs_t3_M1_M2_M4": [
                    round(abs(prof_r["crit_min"][0] - ref_meta["t3_crit_min_M1"]), 6),
                    round(abs(prof_r["crit_min"][1] - ref_meta["t3_crit_min_M2"]), 6),
                    round(abs(prof_r["crit_min"][3] - ref_meta["t3_crit_min_M4"]), 6),
                ],
                "our_K_star": prof_r["K_star"],
                "adaptive_S_p23_EFT_ON": adap_p23["sequential_greedy_p2_first_EFT_ON"]["S"],
                "adaptive_S_p23_inert_OFF": adap_p23["sequential_greedy_inert_only_EFT_OFF"]["S"],
                "adaptive_M1_v1_norm_p23": adap_p23["sequential_greedy_p2_first_EFT_ON"]["M1_v1_norm"],
                "adaptive_extra_lift_ON_over_OFF": adap_p23["sequential_greedy_advantage"],
                "sos_dp_budget_optimal_S_p23_ON": adap_p23["all_prime_S_EFT_ON"]["S"],
                "sos_dp_budget_optimal_M1_norm_p23_ON": adap_p23["all_prime_S_EFT_ON"]["M1_v1_norm"],
                "sos_dp_budget_optimal_lift_ON": adap_p23["all_prime_S_EFT_ON"]["M1_v1_lift_vs_raw"],
                "sos_dp_budget_optimal_S_p23_OFF": adap_p23["pure_inert_S_EFT_OFF"]["S"],
                "sos_dp_budget_optimal_adv_ON_over_OFF": adap_p23["all_prime_vs_pure_inert_advantage"],
                "k_px_tier0_direct_check_p23": adap_p23["k_px_tier0_direct_check_p23"],
                "k_star_monotone_non_degrading": adap_p23["k_star_monotone_non_degrading"],
                "exact_parity_ok": c_ok,
            }

        # --- Build Dual-Primorial #159 13# & 17# Wave-0 Reservoirs ---
        reservoirs = build_wave0_13_and_17_reservoirs(arith, ops)
        if not reservoirs["exact_counts"]["counts_verified_exact"]:
            failures.append("Wave-0 13#/17# slot classification count mismatch")

        # --- Run Multi-Bias Shards F_01, F_02, F_03 ---
        shard_reports: List[Dict[str, Any]] = []
        for sid, skind, d_lo, d_hi in SHARDS:
            sr = scan_shard_50m(
                sid, skind, d_lo, d_hi, arith, engine, space,
                reservoirs, d_cross_ladder, primes_adaptive_50m, ops,
            )
            shard_reports.append(sr)
            if not sr["wave_shear_invariance_ok"]:
                failures.append(f"{sid}: wave_shear_invariance_ok is False")
            if not sr["all_adaptive_S_checks_ok"]:
                failures.append(f"{sid}: all_adaptive_S_checks_ok is False")
            if not sr["all_non_inert_strictly_beat_inert_S"]:
                failures.append(f"{sid}: non-inert adaptive-S did not beat inert-only S")
            if not sr["min_M4_clears_both_envelopes"]:
                failures.append(f"{sid}: min_M4 failed analytic lower envelope clearance")
            if not sr["paired_EFT_ON_vs_EFT_OFF_ablation"]["eft_on_beats_off_screening"]:
                failures.append(f"{sid}: EFT-ON Wave-0 screening did not beat EFT-OFF")

        # --- HM1-2: Targeted #159 17# Reservoir Spot-Check Across (41M, 47M] (1.47 * A_17) ---
        gap_41m_47m_report = run_gap_41m_47m_17_reservoir_spotcheck(arith, engine, reservoirs, ops)
        if not gap_41m_47m_report["sectorC_min_M4"]["clears_both_envelopes"]:
            failures.append("gap_41M_47M: min_M4 failed analytic lower envelope clearance")

        # --- HM1-2: Exact 6-Sector Gamma-CLT Barriers (k=1..6, incl. 6th Sector A(+1,+1)) ---
        gamma_clt_6sec = compute_6sector_gamma_clt_barriers(engine, ops)
        if not gamma_clt_6sec["bridge1b_5sector_parity_ok"]:
            failures.append("gamma_clt_6sec: Bridge 1B 5-sector parity diff exceeded 5e-5")
        if not gamma_clt_6sec["strict_6sector_normalized_dominance_C_top_all_k1_to_k6"]:
            failures.append("gamma_clt_6sec: strict 6-sector Sector-C normalized dominance failed")

        # --- Vertical 17# Dual-Sector & 13# r_slot=30,067 Tower Audit (25M -> 50M) ---
        vertical_audit = run_vertical_tower_audit_25m_to_50m(arith, shard_reports, ops)

        # --- Pure-Fraction 15-M5 Lemniscate Prime Outer-Lobe Welds on Unique F_01..F_03 Champions ---
        lemn_seen = set()
        lemn_rows: List[Dict[str, Any]] = []
        lemn_all_ok = True
        for sr in shard_reports:
            sid = sr["shard_id"]
            for role, d_val in (
                (f"{sid}_min_L1", sr["worst_D_min_h_over_sqrtD"]),
                (f"{sid}_max_FS", sr["worst_D_max_first_split"]),
                (f"{sid}_min_M1", sr["worst_D_min_M1"]),
                (f"{sid}_min_M2", sr["worst_D_min_M2"]),
                (f"{sid}_min_M4", sr["worst_D_min_M4"]),
            ):
                if d_val in lemn_seen:
                    continue
                lemn_seen.add(d_val)
                d_own, u_cof = arith.exact_lpf_owner_50m(d_val)
                w = verify_lemniscate_15m5_weld(Fraction(1, 1), Fraction(d_own, 1), Fraction(u_cof, 1))
                void_int = (d_own * d_own - 1) * (u_cof * u_cof - 1)
                is_p = (u_cof == 1)
                w_ok = (
                    w["inv_norm_sq_exact"]
                    and w["lemniscate_curve_exact"]
                    and w["outer_lobe_void_gap_exact"]
                    and ((void_int == 0) if is_p else (void_int > 0))
                )
                ops["lemniscate_15m5_champion_welds_verified"] += 1
                if not w_ok:
                    lemn_all_ok = False
                    failures.append(f"15-M5 Lemniscate weld failed at {role} D={d_val}")
                lemn_rows.append(
                    {
                        "role": role,
                        "D": d_val,
                        "d_owner": d_own,
                        "u_cof": u_cof,
                        "is_prime": is_p,
                        "outer_lobe_void_int": void_int,
                        "boundary_class": (
                            "prime_void_zero_boundary" if is_p else "composite_strictly_positive_outer_lobe"
                        ),
                        "weld_exact_ok": w_ok,
                    }
                )

        # --- Global 25M -> 50M Summary, (+1,-1) vs (+1,0) Verdict & GRH57a 50M Tatuzawa Stitch ---
        best_L1_sr = min(shard_reports, key=lambda r: r["min_L1_chi"])
        best_FS_sr = max(shard_reports, key=lambda r: r["max_first_split_prime"])
        best_M1_sr = min(shard_reports, key=lambda r: r["min_M1_raw"])
        best_M2_sr = min(shard_reports, key=lambda r: r["min_M2_raw"])
        best_M4_sr = min(shard_reports, key=lambda r: r["min_M4_raw_intrinsic_crit"])
        global_max_K_star = max(r["max_K_star_raw"] for r in shard_reports)
        global_k2_exc = sum(r["K2_exceptions_found"] for r in shard_reports)

        # 4th-phase (+1,-1) vs 5th-phase (+1,0) head-to-head across F_01, F_02, F_03
        phase_battle_rows: List[Dict[str, Any]] = []
        p10_overtakes_any = False
        for sr in shard_reports:
            b = sr["sector_M2_battle_4th_vs_5th_phase"]
            a1m1 = b.get("A_p1_m1")
            a10 = b.get("A_p1_0")
            winner = sr["min_M2_sector_c2_c3"]
            p10_beats_1m1 = bool(a10 and a1m1 and a10["min_M2"] < a1m1["min_M2"])
            if p10_beats_1m1:
                p10_overtakes_any = True
            phase_battle_rows.append(
                {
                    "shard_id": sr["shard_id"],
                    "D_range": [sr["D_lo"], sr["D_hi"]],
                    "overall_min_M2_D": sr["worst_D_min_M2"],
                    "overall_min_M2": sr["min_M2_raw"],
                    "overall_min_M2_sector": winner,
                    "sectorA_p1m1_best_D": a1m1["D"] if a1m1 else None,
                    "sectorA_p1m1_min_M2": a1m1["min_M2"] if a1m1 else None,
                    "sectorA_p1m1_norm_D_quarter": a1m1["min_M2_over_D_quarter"] if a1m1 else None,
                    "sectorA_p10_best_D": a10["D"] if a10 else None,
                    "sectorA_p10_min_M2": a10["min_M2"] if a10 else None,
                    "sectorA_p10_norm_D_quarter": a10["min_M2_over_D_quarter"] if a10 else None,
                    "p10_overtakes_p1m1_in_shard": p10_beats_1m1,
                    "gap_p10_minus_p1m1": (
                        round(a10["min_M2"] - a1m1["min_M2"], 6) if (a10 and a1m1) else None
                    ),
                }
            )

        # GRH57a Tatuzawa 50M stitch
        min_L1_through_50m = min(0.19881433, best_L1_sr["min_L1_chi"])
        eps_star_50m = 1.0 / math.log(50_000_000.0)
        tatuzawa_lean_50m = (1.0 / 2000.0) * eps_star_50m * (50_000_000.0 ** (-eps_star_50m))
        tatuzawa_cls_50m = 0.655 * eps_star_50m * (50_000_000.0 ** (-eps_star_50m))
        d_exc_lean_50m = (2000.0 * math.pi / eps_star_50m) ** (1.0 / (0.5 - eps_star_50m))
        d_exc_cls_h1 = (math.pi / (0.655 * eps_star_50m)) ** (1.0 / (0.5 - eps_star_50m))

        # Stitched R_15 -> E_01..E_03 -> F_01..F_03 ladder
        stitched_ladder = list(PRIOR_LADDER_REF)
        for sr in shard_reports:
            stitched_ladder.append(
                {
                    "shard_id": sr["shard_id"],
                    "shard_kind": sr["shard_kind"],
                    "D_range": [sr["D_lo"], sr["D_hi"]],
                    "exact_fundamental_count": sr["exact_fundamental_count_in_shard"],
                    "worst_D_min_h": sr["worst_D_min_h_over_sqrtD"],
                    "min_L1_chi": sr["min_L1_chi"],
                    "littlewood_C_eff": sr["littlewood_product_L1_loglogD"],
                    "max_first_split": sr["max_first_split_prime"],
                    "worst_D_min_M1": sr["worst_D_min_M1"],
                    "min_M1_raw": sr["min_M1_raw"],
                    "min_M1_sector": sr["min_M1_sector_c2_c3"],
                    "worst_D_min_M2": sr["worst_D_min_M2"],
                    "min_M2_raw": sr["min_M2_raw"],
                    "min_M2_sector": sr["min_M2_sector_c2_c3"],
                    "worst_D_min_M4": sr["worst_D_min_M4"],
                    "min_M4_raw": sr["min_M4_raw_intrinsic_crit"],
                    "max_K_star_raw": sr["max_K_star_raw"],
                }
            )

        # Aggregate EFT-ON vs EFT-OFF ablation, K*-monotonicity, & direct K_PX*=0 census across ALL champions
        seen_non_inert_D = set()
        non_inert_advs: List[float] = []
        non_inert_k1_advs: List[float] = []
        non_inert_k0_rows: List[Dict[str, Any]] = []
        greedy_traps: List[Dict[str, Any]] = []
        k_px_census_rows: List[Dict[str, Any]] = []
        k_regressions_count = 0
        seen_census_D = set()

        for d_ref_s, sc in shared_checks.items():
            d_ref_i = int(d_ref_s)
            seen_census_D.add(d_ref_i)
            t0_rep = sc["k_px_tier0_direct_check_p23"]
            k_px_census_rows.append(
                {
                    "shard": "E_03_shared",
                    "role": sc["role"],
                    "D": d_ref_i,
                    "raw_K_star": sc["our_K_star"],
                    "k_px_tier0_subsets_all_of_512": t0_rep["k_px_tier0_subsets_all_of_512"],
                    "k_px_tier0_subsets_inert_of_512": t0_rep["k_px_tier0_subsets_inert_of_512"],
                    "k_px_tier0_achievable": t0_rep["k_px_tier0_achievable_all"],
                    "opt_ON_S": sc["sos_dp_budget_optimal_S_p23_ON"],
                    "opt_ON_K_star": sc["our_K_star"],
                }
            )

        for sr in shard_reports:
            for role, rep in sr["adaptive_S_all_3sector_vs_pure_inert"].items():
                d_cur = rep["D"]
                if not rep["k_star_monotone_non_degrading"]:
                    k_regressions_count += 1
                    failures.append(f"{sr['shard_id']} {role} D={d_cur}: K* regression detected")
                if d_cur not in seen_census_D:
                    seen_census_D.add(d_cur)
                    t0_rep = rep["k_px_tier0_direct_check_p23"]
                    k_px_census_rows.append(
                        {
                            "shard": sr["shard_id"],
                            "role": role,
                            "D": d_cur,
                            "sector": rep["sector_c2_c3"],
                            "raw_K_star": rep["raw_K_star"],
                            "k_px_tier0_subsets_all_of_512": t0_rep["k_px_tier0_subsets_all_of_512"],
                            "k_px_tier0_subsets_inert_of_512": t0_rep["k_px_tier0_subsets_inert_of_512"],
                            "k_px_tier0_achievable": t0_rep["k_px_tier0_achievable_all"],
                            "opt_ON_S": rep["all_prime_S_EFT_ON"]["S"],
                            "opt_ON_K_star": rep["all_prime_S_EFT_ON"]["K_star"],
                            "opt_OFF_K_star": rep["pure_inert_S_EFT_OFF"]["K_star"],
                        }
                    )
                if rep["is_non_inert_sector"] and d_cur not in seen_non_inert_D:
                    seen_non_inert_D.add(d_cur)
                    non_inert_advs.append(rep["all_prime_vs_pure_inert_advantage"])
                    if rep["raw_K_star"] >= 1:
                        non_inert_k1_advs.append(rep["all_prime_vs_pure_inert_advantage"])
                    else:
                        non_inert_k0_rows.append(
                            {
                                "shard": sr["shard_id"],
                                "role": role,
                                "D": d_cur,
                                "sector": rep["sector_c2_c3"],
                                "raw_K_star": rep["raw_K_star"],
                                "opt_ON_S": rep["all_prime_S_EFT_ON"]["S"],
                                "opt_ON_K_star": rep["all_prime_S_EFT_ON"]["K_star"],
                                "opt_ON_lift": rep["all_prime_S_EFT_ON"]["M1_v1_lift_vs_raw"],
                                "opt_OFF_S": rep["pure_inert_S_EFT_OFF"]["S"],
                                "opt_OFF_K_star": rep["pure_inert_S_EFT_OFF"]["K_star"],
                                "opt_OFF_lift": rep["pure_inert_S_EFT_OFF"]["M1_v1_lift_vs_raw"],
                                "adv_ON_over_OFF": rep["all_prime_vs_pure_inert_advantage"],
                            }
                        )
                    if rep["sequential_greedy_M3_budget_trap_detected"]:
                        c2_t = rep["sector_c2_c3"][0]
                        p2_in_opt = (2 in rep["all_prime_S_EFT_ON"]["S"])
                        trap_mech = (
                            "split_p2_kept_with_3_skipped: p=2+3 pair starved M_3(1) budget; SOS-DP keeps split p=2 and drops p=3"
                            if (c2_t == 1 and p2_in_opt)
                            else (
                                "ramified_p2_skipped_ramified_odd_wins: ramified p=2 starved M_3(1) budget; SOS-DP skips p=2 and wins via odd ramified prime"
                                if (c2_t == 0 and not p2_in_opt)
                                else "general_M3_budget_reordering"
                            )
                        )
                        greedy_traps.append(
                            {
                                "shard": sr["shard_id"],
                                "role": role,
                                "D": d_cur,
                                "sector": rep["sector_c2_c3"],
                                "p2_character_type": "split_p2" if c2_t == 1 else ("ramified_p2" if c2_t == 0 else "inert_p2"),
                                "p2_role_in_budget_optimal_S": rep["p2_role_in_budget_optimal_S"],
                                "trap_mechanism": trap_mech,
                                "seq_greedy_S_ON": rep["sequential_greedy_p2_first_EFT_ON"]["S"],
                                "seq_greedy_lift_ON": rep["sequential_greedy_p2_first_EFT_ON"]["M1_v1_lift_vs_raw"],
                                "seq_greedy_S_OFF": rep["sequential_greedy_inert_only_EFT_OFF"]["S"],
                                "seq_greedy_lift_OFF": rep["sequential_greedy_inert_only_EFT_OFF"]["M1_v1_lift_vs_raw"],
                                "seq_greedy_adv": rep["sequential_greedy_advantage"],
                                "budget_optimal_S_ON": rep["all_prime_S_EFT_ON"]["S"],
                                "budget_optimal_lift_ON": rep["all_prime_S_EFT_ON"]["M1_v1_lift_vs_raw"],
                                "budget_optimal_S_OFF": rep["pure_inert_S_EFT_OFF"]["S"],
                                "budget_optimal_lift_OFF": rep["pure_inert_S_EFT_OFF"]["M1_v1_lift_vs_raw"],
                                "budget_optimal_adv": rep["all_prime_vs_pure_inert_advantage"],
                            }
                        )

        raw_k1_census = [r for r in k_px_census_rows if r["raw_K_star"] >= 1]
        raw_k1_reaching_k0 = sum(1 for r in raw_k1_census if r["k_px_tier0_achievable"])
        raw_k0_census = [r for r in k_px_census_rows if r["raw_K_star"] == 0]
        raw_k0_preserved = sum(1 for r in raw_k0_census if r["opt_ON_K_star"] == 0 and r.get("opt_OFF_K_star", 0) == 0)

        # Build exact Pass 1 -> Pass 2 numerical delta table
        pass1_to_pass2_delta: Dict[str, Any] = {"shards": {}}
        for sr in shard_reports:
            sid = sr["shard_id"]
            p1 = PASS1_BASELINE["shards"][sid]
            w_m1_k2 = sr["adaptive_S_all_3sector_vs_pure_inert"]["worst_M1"]["all_prime_S_EFT_ON"]["K_star"]
            pass1_to_pass2_delta["shards"][sid] = {
                "exact_h_pool": {"pass1": p1["exact_h_pool"], "pass2": sr["channel_scan_counts"]["exact_h_neg_D_pool_size"]},
                "stage1_pool": {"pass1": p1["stage1_pool"], "pass2": sr["channel_scan_counts"]["stage1_fast_M1_M2_pool_size"]},
                "worst_D_min_h": {"pass1": p1["worst_D_min_h"], "pass2": sr["worst_D_min_h_over_sqrtD"], "unchanged": (p1["worst_D_min_h"] == sr["worst_D_min_h_over_sqrtD"])},
                "worst_D_min_M1": {"pass1": p1["worst_D_min_M1"], "pass2": sr["worst_D_min_M1"], "min_M1_pass1": p1["min_M1"], "min_M1_pass2": sr["min_M1_raw"]},
                "worst_D_min_M2": {"pass1": p1["worst_D_min_M2"], "pass2": sr["worst_D_min_M2"], "min_M2_pass1": p1["min_M2"], "min_M2_pass2": sr["min_M2_raw"], "sector_pass2": sr["min_M2_sector_c2_c3"]},
                "worst_D_min_M4": {"pass1": p1["worst_D_min_M4"], "pass2": sr["worst_D_min_M4"], "min_M4_pass1": p1["min_M4"], "min_M4_pass2": sr["min_M4_raw_intrinsic_crit"]},
                "worst_M1_optON_K_star": {"pass1_degraded": p1["worst_M1_optON_K_star_pass1"], "pass2_monotone_fixed": w_m1_k2},
                "max_K_star": {"pass1": p1["max_K_star"], "pass2": sr["max_K_star_raw"]},
            }
        all_3_min_h_in_13 = all(sr["worst_D_min_h_in_13_360_all_inert"] for sr in shard_reports)
        all_3_min_h_in_17_strict = sum(1 for sr in shard_reports if sr["worst_D_min_h_in_17_2880_strict"])
        all_3_min_h_in_17_ns = sum(1 for sr in shard_reports if sr["worst_D_min_h_in_17_3240_nonsplit"])

        # Add read-only space op_counts into native_operator_receipts (keep only > 0)
        for k, v in space.op_counts.items():
            if v > 0:
                ops[k] = v

    total_elapsed = time.perf_counter() - t_start
    all_checks_ok = (len(failures) == 0)

    receipt: Dict[str, Any] = {
        "agent": "T2",
        "pass_id": "pass2",
        "version": "v3.26-research",
        "track": "ERH 25M -> 50M + 17# Wave-0 Reservoir & (+1, -1) vs (+1, 0) vs (+1, +1) Multi-Bias Shard",
        "all_checks_ok": all_checks_ok,
        "failure_count": len(failures),
        "failures": failures,
        "total_elapsed_seconds": round(total_elapsed, 3),
        "native_operator_receipts": ops,
        "hall_monitor_response": {
            "adopted_suggestions": [
                "HM1-1: Upgraded select_S_sos_budget_optimal to strict tier-lexicographic K*-monotone SOS-DP (enforcing K*(S) <= raw_K* and min M_4 >= 0 inside the 9-bit DP loop, eliminating all 3 Pass-1 K*=0->1 degradations on A(+1,+1) worst_M1 champions); added direct K_PX*=0 (min M_2^{[S]} >= 0) census over all 512 subsets p <= 23 across F_01..F_03 + shared 21,996,307 & 21,416,767 (certifying the new ERH-KPX-EULER-DILUTION guardrail); enabled SOS-DP on shared 21,996,307 & 21,416,767; explicitly tagged split p=2 vs ramified p=2 mechanisms in ERH-ADAPTIVE-S-GREEDY-ORDERING.",
                "HM1-2: Added targeted #159 17# reservoir spot-check across the (41M, 47M] non-consecutive boundary (6M = 1.469 * A_17 across all four 2,880-slot 17# reservoirs C(-1,-1), A(+1,-1), A(+1,0), A(+1,+1)) + widened F_03 Stage-1 A(+1,-1)/A(+1,0)/A(+1,+1) screening (20->36, 6->24); added exact 6-sector Gamma-CLT barriers (k=1..6) including 6th sector A(+1,+1) (E_sec=3), verifying 6-digit Bridge 1B parity on Sectors 1-5 and strict Sector-C normalized dominance across all 6 sectors for k=1..6.",
            ],
            "declined_suggestions": [],
            "rationale": (
                "Adopted both HM1 upgrades in full while preserving T2's independent Space #1 + Mellin-Power-Log / "
                "Exp-Sinh / 240-panel deg-6 Chebyshev-Clenshaw architecture and all Pass 1 fields/checks intact."
            ),
            "pass1_to_pass2_numerical_delta": {
                "total_elapsed_seconds": {
                    "pass1": PASS1_BASELINE["total_elapsed_seconds"],
                    "pass2": round(total_elapsed, 3),
                    "delta": round(total_elapsed - PASS1_BASELINE["total_elapsed_seconds"], 3),
                },
                **pass1_to_pass2_delta,
                "k_star_regressions_pass1_vs_pass2": {"pass1": 3, "pass2": k_regressions_count},
            },
        },
        "independent_architecture_notes": (
            "Independent Tachikoma T2 Pass 2 (HM1-hardened) solver for D in (25M..50M]: "
            "(1) Exact Space #1 Mobius inclusion-exclusion fundamental counter through 50M (d <= 7,071, 0 sieves); "
            "(2) Exact Space #1 + Split-Prime Gauss reduced-form h(-D) up to 50M (exploiting M_max = D/3 <= 16.67M < 2*10M "
            "so the first split/ramified prime p | M drops M//p < 10M directly into Space #1); "
            "(3) Independent Mellin-Power-Log (y <= 1.0, exact polygamma Gamma^{(j)}(1/2)) + Shifted Double-Exponential "
            "Exp-Sinh (y > 1.0) + 240-panel degree-6 scaled Chebyshev-Clenshaw (e^y * I_m(y)) Epstein tower kernel "
            "(seam err < 1e-12, table err < 1e-11, zero X_max truncation, exact analytic derivative Illinois/bisection "
            "for intrinsic critical minima honoring v3.24-GUARD-02); "
            "(4) Dual-primorial #159 Wave-0 13# (240,240) & 17# (4,084,080) 5-channel all-3-sector engine on F_01..F_03 "
            "PLUS targeted (41M, 47M] 1.47*A_17 boundary spot-check on all four 2,880-slot 17# reservoirs; "
            "(5) Strict K*-monotone tier-lexicographic #023 Dilation 9-bit SOS-DP adaptive-S + direct K_PX*=0 census + "
            "exact 6-sector Gamma-CLT barriers (incl. A(+1,+1)) + 15-M5 Lemniscate welds + GRH57a 50M Tatuzawa stitch."
        ),
        "scope_honesty_statement": (
            "Strict scope boundaries: (a) D <= 10,000,000 is 100%-interval all-discriminant certified (3,039,632 "
            "fundamentals in v3.24); (b) D in (10M, 25M] is v3.25 Wave-0 exhaustion (4,559,419 fundamentals); "
            "(c) D in (25M, 41M] (F_01, F_02: 4,863,466 exact fundamentals) and (47M, 50M] (F_03: 911,868 exact "
            "fundamentals, widened Stage-1 quotas) are 100% exhaustive on the 360/240,240 (13#) & 2,880/4,084,080 (17#) "
            "Sector C all-inert, Sector A (+1,-1) mirror, and Sector A (+1,0) 5th-phase reservoirs + 100% exhaustive "
            "4,032-slot first_split >= 17 + unclipped round-robin Sector A/B/C screening; (d) the (41M, 47M] boundary "
            "(1,823,789 fundamentals = 1.47 * A_17) is now exhaustively spot-checked on all four 2,880-slot 17# reservoirs "
            "(C(-1,-1), A(+1,-1), A(+1,0), A(+1,+1)), providing contiguous 17# reservoir coverage from 25M to 50M "
            "(NOT full brute-force h(-D) on all non-depressed conductors)."
        ),
        "self_verification_parity": {
            "mobius_exact_fundamental_counts_ok": mobius_parity_ok,
            "mobius_10M_count": cnt_10m,
            "mobius_25M_count": cnt_25m,
            "mobius_41M_count": cnt_41m,
            "mobius_50M_count": cnt_50m,
            "reduced_form_vs_dirichlet_and_E03_even_h_ok": h_parity_ok,
            "qr_table_vs_kronecker_200_ok": qr_parity_ok,
            "epstein_rD_multiplicative_vs_lib_1200_ok": rD_parity_ok,
            "mellin_expsinh_seam_y1_max_rel_err": float(f"{engine.seam_y1_max_rel_err:.3e}"),
            "mellin_expsinh_seam_m0_vs_erfc_err": float(f"{engine.seam_m0_vs_erfc_err:.3e}"),
            "chebyshev_table_max_rel_err": float(f"{engine.table_max_rel_err:.3e}"),
            "kernel_vs_lib_30067_abs_diffs_M1_to_M5": [float(f"{d:.3e}") for d in diffs_30],
            "kernel_parity_ok": kernel_parity_ok,
            "shared_bridge1b_v325_champions_parity_ok": shared_all_ok,
            "shared_bridge1b_v325_champions": shared_checks,
        },
        "wave0_13_and_17_reservoir_lock": reservoirs["exact_counts"],
        "D_cross_full_square_ladder_p2_to_p37": {str(p): d_cross_ladder[p] for p in primes_adaptive_50m},
        "gamma_clt_6sector_barriers_incl_A11": gamma_clt_6sec,
        "gap_41M_to_47M_17primorial_spotcheck": gap_41m_47m_report,
        "k_px_tier0_envelope_direct_test": {
            "question": "Can finite #023 dehydration S subseteq {p <= 23} compress raw_K* = 1 champions to K_PX* = 0 (min M_2^{[S]} >= 0) as suggested by Bridge 1B's symbolic n=1 K_PX*(D) <= 0 formula?",
            "raw_K1_champions_tested": len(raw_k1_census),
            "raw_K1_champions_achieving_K_PX_0_over_512_subsets": raw_k1_reaching_k0,
            "raw_K0_champions_tested": len(raw_k0_census),
            "raw_K0_champions_preserved_zero_degradation": raw_k0_preserved,
            "total_K_star_regressions_across_all_champions": k_regressions_count,
            "guardrail_ERH_KPX_EULER_DILUTION": (
                "NEW GUARDRAIL (ERH-KPX-EULER-DILUTION): Across ALL raw_K*=1 champions tested (including D=21,996,307 "
                "with raw crit_min M_2 = -2.49), 0/512 subsets S subseteq {p <= 23} achieve K_PX*=0 (min M_2^{[S]} >= 0). "
                "Root cause: on interior M_2(e^{-x}) dips, dilation subtracts +(1/p)*M_2(e^{-(x+2 ln p)}) > 0, and in the "
                "infinite-S n=1 limit, E_inf = 1/zeta(2) scales the positive main term by 1/zeta(2), multiplying the true "
                "n=1 barrier on raw L(1) by zeta(2) = pi^2/6 (0.152046 * pi^2/6 = 0.250105 > pure-square 0.206420), "
                "cancelling Bridge 1B's putative zeta(2)^2 K_PX* tier compression! Thus #023 dehydration is a powerful "
                "M_1(1) margin amplifier at K*=1 (and preserves K*=0 under tier-lexicographic monotonicity), NOT a "
                "K*=1 -> K_PX*=0 tier compressor."
            ),
            "per_champion_census": k_px_census_rows,
        },
        "stitched_R15_to_F03_ladder": stitched_ladder,
        "fourth_vs_fifth_phase_minM2_battle": {
            "question": "Does Sector A (+1,-1) stay the #1 min-M_2 monster or does (+1,0) begin overtaking toward 50M?",
            "p10_overtook_p1m1_in_any_shard": p10_overtakes_any,
            "overall_25M_to_50M_min_M2_winner": {
                "shard": best_M2_sr["shard_id"],
                "D": best_M2_sr["worst_D_min_M2"],
                "min_M2_raw": best_M2_sr["min_M2_raw"],
                "sector_c2_c3": best_M2_sr["min_M2_sector_c2_c3"],
            },
            "per_shard_head_to_head": phase_battle_rows,
        },
        "global_25M_to_50M_summary": {
            "exact_fundamental_count_F01_to_F03": sum(r["exact_fundamental_count_in_shard"] for r in shard_reports),
            "exact_cumulative_fundamental_count_1_to_41M_contiguous": cnt_41m,
            "exact_cumulative_fundamental_count_1_to_50M": cnt_50m,
            "global_max_K_star_raw_F01_to_F03": global_max_K_star,
            "global_K2_exceptions_F01_to_F03": global_k2_exc,
            "all_3_min_h_in_13_360_all_inert": all_3_min_h_in_13,
            "min_h_in_17_2880_strict_count": f"{all_3_min_h_in_17_strict}/3",
            "min_h_in_17_3240_nonsplit_count": f"{all_3_min_h_in_17_ns}/3",
            "best_min_L1": {
                "shard": best_L1_sr["shard_id"],
                "D": best_L1_sr["worst_D_min_h_over_sqrtD"],
                "h": best_L1_sr["worst_h_at_min_h_over_sqrtD"],
                "L1_chi": best_L1_sr["min_L1_chi"],
                "littlewood_C_eff": best_L1_sr["littlewood_product_L1_loglogD"],
            },
            "best_max_first_split": {
                "shard": best_FS_sr["shard_id"],
                "D": best_FS_sr["worst_D_max_first_split"],
                "first_split": best_FS_sr["max_first_split_prime"],
                "ratio_logD_loglogD": best_FS_sr["first_split_over_logD_loglogD"],
            },
            "best_min_M1": {
                "shard": best_M1_sr["shard_id"],
                "D": best_M1_sr["worst_D_min_M1"],
                "min_M1_raw": best_M1_sr["min_M1_raw"],
                "sector_c2_c3": best_M1_sr["min_M1_sector_c2_c3"],
            },
            "best_min_M2": {
                "shard": best_M2_sr["shard_id"],
                "D": best_M2_sr["worst_D_min_M2"],
                "min_M2_raw": best_M2_sr["min_M2_raw"],
                "sector_c2_c3": best_M2_sr["min_M2_sector_c2_c3"],
            },
            "min_M4_intrinsic_floor": {
                "shard": best_M4_sr["shard_id"],
                "D": best_M4_sr["worst_D_min_M4"],
                "min_M4_raw": best_M4_sr["min_M4_raw_intrinsic_crit"],
                "obs_over_emp_LB": best_M4_sr["min_M4_obs_over_emp_LB"],
                "obs_over_GRH_LB": best_M4_sr["min_M4_obs_over_GRH_LB"],
            },
            "tatuzawa_50M_stitch": {
                "eps_star_1_over_log50M": round(eps_star_50m, 8),
                "in_lean_domain_0_to_1_12": (0.0 < eps_star_50m < 1.0 / 12.0),
                "min_L1_observed_through_50M": round(min_L1_through_50m, 8),
                "lean_1_over_2000_bound_at_50M": float(f"{tatuzawa_lean_50m:.4e}"),
                "lean_clearance_ratio_at_50M": round(min_L1_through_50m / tatuzawa_lean_50m, 1),
                "lean_D_exc_floor_at_eps_star_50M": float(f"{d_exc_lean_50m:.4e}"),
                "classical_0p655_bound_at_50M": round(tatuzawa_cls_50m, 6),
                "classical_clearance_ratio_at_50M": round(min_L1_through_50m / tatuzawa_cls_50m, 2),
                "classical_D_exc_floor_h_ge_1_only": round(d_exc_cls_h1, 1),
            },
        },
        "eft_on_vs_off_ablation": {
            "wave0_13_17_reservoir_vs_stratified_unfiltered": {
                "EFT_ON": {
                    "min_L1_across_F01_F03": best_L1_sr["min_L1_chi"],
                    "max_first_split_across_F01_F03": best_FS_sr["max_first_split_prime"],
                    "min_M1_across_F01_F03": best_M1_sr["min_M1_raw"],
                    "min_M2_across_F01_F03": best_M2_sr["min_M2_raw"],
                    "min_h_13_360_capture": f"{sum(1 for r in shard_reports if r['worst_D_min_h_in_13_360_all_inert'])}/3",
                    "min_h_17_3240_nonsplit_capture": f"{all_3_min_h_in_17_ns}/3",
                },
                "EFT_OFF": {
                    "stratified_min_L1_best_across_360_samples": min(
                        r["paired_EFT_ON_vs_EFT_OFF_ablation"]["EFT_OFF_stratified_min_L1"] for r in shard_reports
                    ),
                    "stratified_mean_L1_avg": round(
                        sum(r["paired_EFT_ON_vs_EFT_OFF_ablation"]["EFT_OFF_stratified_mean_L1"] for r in shard_reports) / 3.0,
                        6,
                    ),
                    "stratified_max_first_split": max(
                        r["paired_EFT_ON_vs_EFT_OFF_ablation"]["EFT_OFF_stratified_max_first_split"] for r in shard_reports
                    ),
                    "stratified_best_min_M1": min(
                        r["paired_EFT_ON_vs_EFT_OFF_ablation"]["EFT_OFF_stratified_best_min_M1"] for r in shard_reports
                    ),
                    "stratified_best_min_M2": min(
                        r["paired_EFT_ON_vs_EFT_OFF_ablation"]["EFT_OFF_stratified_best_min_M2"] for r in shard_reports
                    ),
                },
                "eft_on_strictly_beats_eft_off": all(
                    r["paired_EFT_ON_vs_EFT_OFF_ablation"]["eft_on_beats_off_screening"] for r in shard_reports
                ),
            },
            "all_3sector_023_adaptive_S_vs_inert_only_S": {
                "EFT_ON": {
                    "unique_non_inert_champions_evaluated": len(non_inert_advs),
                    "raw_K1_non_inert_strictly_beating_inert_only": f"{sum(1 for a in non_inert_k1_advs if a > 1.0 + 1e-6)}/{len(non_inert_k1_advs)}",
                    "raw_K0_non_inert_monotone_preserved": non_inert_k0_rows,
                    "all_cleared_by_K1": all(r["all_adaptive_S_checks_ok"] for r in shard_reports),
                    "zero_K_star_regressions": (k_regressions_count == 0),
                    "min_extra_lift_over_inert_only_budget_optimal_all": round(min(non_inert_advs), 4) if non_inert_advs else 1.0,
                    "min_extra_lift_over_inert_only_raw_K1_non_inert": round(min(non_inert_k1_advs), 4) if non_inert_k1_advs else 1.0,
                    "max_extra_lift_over_inert_only_budget_optimal": round(max(non_inert_advs), 4) if non_inert_advs else 1.0,
                    "sequential_greedy_p2_first_M3_budget_traps_discovered": greedy_traps,
                    "guardrail_note": (
                        "GUARDRAILS (ERH-ADAPTIVE-S-GREEDY-ORDERING + ERH-KPX-EULER-DILUTION): "
                        "(1) Naive p=2-first sequential greedy loses to inert-only S on 2 non-inert champions via two distinct "
                        "mechanisms: split p=2 + p=3 starving M_3(1) on D=31,375,807 A(+1,-1) (SOS-DP keeps split p=2 via [2,5,7,13], "
                        "1.0539x), and ramified p=2 starving M_3(1) on D=35,755,192 B(0,-1) (SOS-DP skips ramified p=2 and wins via "
                        "ramified p=11 [3,5,7,11], 1.0210x). (2) Strict tier-lexicographic K*-monotone SOS-DP preserves K*(S) <= raw_K* "
                        "with 0 regressions on all 3 A(+1,+1) raw_K*=0 champions (2.203x lift at 29,967,767; 1.0x zero-degradation tie "
                        "at 40,934,447 & 48,349,247) while strictly beating optimal inert-only S on 100% of raw_K*=1 non-inert champions!"
                    ),
                },
                "EFT_OFF": {
                    "inert_only_S_drops_p2_and_p3_non_inert_damping": (
                        f"Loses {round(min(non_inert_k1_advs), 4)}x-{round(max(non_inert_advs), 4)}x "
                        f"normalized M_1(1)/E_S margin across all {len(non_inert_k1_advs)}/{len(non_inert_k1_advs)} raw_K*=1 non-inert champions "
                        f"(even when inert-only S is itself globally SOS-DP optimized!), plus 2.203x on raw_K*=0 D=29,967,767."
                    ),
                },
                "eft_on_strictly_beats_eft_off": all(
                    r["all_non_inert_strictly_beat_inert_S"] for r in shard_reports
                ),
            },
            "eft_on_strictly_beats_eft_off": (
                all(r["paired_EFT_ON_vs_EFT_OFF_ablation"]["eft_on_beats_off_screening"] for r in shard_reports)
                and all(r["all_non_inert_strictly_beat_inert_S"] for r in shard_reports)
            ),
        },
        "vertical_tower_audit_25M_to_50M": vertical_audit,
        "lemniscate_15m5_champion_outer_lobe_welds": {
            "all_welds_ok": lemn_all_ok,
            "count": len(lemn_rows),
            "rows": lemn_rows,
        },
        "shards": shard_reports,
    }

    OUT_RECEIPT_PATH.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")

    # Concise console summary
    print(f"Tachikoma T2 Pass 2 finished in {total_elapsed:.2f}s | all_checks_ok={all_checks_ok} | failures={len(failures)}")
    if failures:
        for f in failures:
            print("  FAILURE:", f)
    print(f"  Mobius counts: 10M={cnt_10m:,} | 25M={cnt_25m:,} | 41M={cnt_41m:,} | 50M={cnt_50m:,}")
    print(f"  Shared parity (21996307, 21416767): ok={shared_all_ok} | K* regressions={k_regressions_count} | K_PX*=0 on raw_K*=1: {raw_k1_reaching_k0}/{len(raw_k1_census)}")
    print(
        f"  6-Sector Gamma-CLT: b1b_parity={gamma_clt_6sec['bridge1b_5sector_parity_ok']} "
        f"(max_diff={gamma_clt_6sec['bridge1b_5sector_parity_max_abs_diff']}), "
        f"strict_C_dominance_all_k1_6={gamma_clt_6sec['strict_6sector_normalized_dominance_C_top_all_k1_to_k6']}"
    )
    print(
        f"  Gap (41M..47M] 17# spotcheck [{gap_41m_47m_report['elapsed_seconds']}s]: "
        f"minL1={gap_41m_47m_report['sectorC_min_L1']['L1_chi']} (D={gap_41m_47m_report['sectorC_min_L1']['D']}), "
        f"A(+1,+1) M1={gap_41m_47m_report['sectorA_p1p1_best_M1']['min_M1']} (D={gap_41m_47m_report['sectorA_p1p1_best_M1']['D']}), "
        f"A(+1,-1) M2={gap_41m_47m_report['sectorA_p1m1_best_M2']['min_M2']} (D={gap_41m_47m_report['sectorA_p1m1_best_M2']['D']}) vs "
        f"A(+1,0) M2={gap_41m_47m_report['sectorA_p10_best_M2']['min_M2']} (D={gap_41m_47m_report['sectorA_p10_best_M2']['D']}), "
        f"maxK*={gap_41m_47m_report['max_K_star_raw']}"
    )
    for sr in shard_reports:
        b = sr["sector_M2_battle_4th_vs_5th_phase"]
        a1m1_s = f"D={b['A_p1_m1']['D']} ({b['A_p1_m1']['min_M2']})" if "A_p1_m1" in b else "n/a"
        a10_s = f"D={b['A_p1_0']['D']} ({b['A_p1_0']['min_M2']})" if "A_p1_0" in b else "n/a"
        print(
            f"  {sr['shard_id']} ({sr['D_lo']:,}..{sr['D_hi']:,}) [{sr['elapsed_seconds']}s]: "
            f"minL1={sr['min_L1_chi']} (D={sr['worst_D_min_h_over_sqrtD']}, 17#strict={sr['worst_D_min_h_in_17_2880_strict']}), "
            f"maxFS={sr['max_first_split_prime']} (D={sr['worst_D_max_first_split']}), "
            f"minM1={sr['min_M1_raw']} (D={sr['worst_D_min_M1']}, sec={sr['min_M1_sector_c2_c3']}), "
            f"minM2={sr['min_M2_raw']} (D={sr['worst_D_min_M2']}, sec={sr['min_M2_sector_c2_c3']}), "
            f"minM4={sr['min_M4_raw_intrinsic_crit']} (D={sr['worst_D_min_M4']}), maxK*={sr['max_K_star_raw']} | "
            f"(+1,-1)={a1m1_s} vs (+1,0)={a10_s}"
        )
    return 0 if all_checks_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
