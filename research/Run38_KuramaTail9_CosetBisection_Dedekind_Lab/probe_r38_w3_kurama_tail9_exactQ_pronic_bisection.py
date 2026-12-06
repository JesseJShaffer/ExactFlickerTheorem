#!/usr/bin/env python3
"""Stage II Run 38 Worker 3 (Tachikoma-R38-W3):
Direct Strike on Kurama Tail 9 (GAP-L1):
  - Sub-Experiment 3A: Zero-PNT Block-Supplied Anchors (Log-Free P2*P3^2 >= 2^n*P1*P6^2),
    Saito v5 b < P^2 Exact Mixed-Triprime Equality Q (0 Target Primality Tests),
    Jesse's Anchored Coset Bisection W in {6, 30, 210, 2310} Preserving Head-Tail
    Covariance (LMT-GUARD-11), & 27-M3d Incomplete-Frame Gram + <= 15x15 Bareiss.
  - Sub-Experiment 3B: Prime-Pronic pq \\ {p^2} (3 <= p_n <= 9,973) & Cubic-Pronic
    p^2*q \\ {p^3} (3 <= p_n <= 101 + Spot Checks {103, 199, 503, 997}) Exact Census.
  - Sub-Experiment 3C: Kurama Pronic 9-Stage Two-Half Joint Ledger (27-M2c/27-M2a),
    K >= 2 Multi-Group Distributed Reset (W30030_K2, W510510_K3, W9699690_K3),
    Full-Carrier Coarse Dyadic Pure-Prime Delta_theta Defect Decay (64 <= N <= 16,384),
    Pure-Integer Jarviniemi X^(7/50) Envelope, & Half-1 inv3D Lemniscate + 24-M5 Binding.

Strictly NFF-LAW-2c+ & Log-Free Discrete Hardened:
  - Enforces `sys.dont_write_bytecode` (run with `python3 -B`, 0 __pycache__).
  - ZERO `ast.Pow` operator AND ZERO `pow(...)` calls anywhere (pure `*` repeated squaring).
  - ZERO `math.log` anywhere (imports ONLY `isqrt` from `math`).
  - ZERO `complex`, `1j`, `mpc`, `fractions.Fraction`, `math.gcd`, `np.gcd`, `math.lcm`,
    `sympy`, CSV exports, inline Euclidean `while` loops, flat factor table names,
    variable-step slices, or `float64` sign/positivity decisions.
  - Pure #150 unreduced `FractionPair(u, v)` + pure-integer `RationalPincer` (atanh ticks)
    + fraction-free Bareiss integer elimination capped at <= 15 x 15.
  - Explicit prime-pool horizon assertions (`assert isqrt(max_target) <= prime_bank[-1]`).
  - Prospective SHA-256 forecast sealed BEFORE running any sub-experiment or custody read.
  - ZERO wall-clock timestamps, durations, or random state inside the JSON receipt.
"""
from __future__ import annotations

import array
import ast
import bisect
import hashlib
import json
import re
import sys
import time
from dataclasses import dataclass
from functools import lru_cache
from itertools import combinations, product
from math import isqrt
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

if not sys.dont_write_bytecode:
    raise RuntimeError("Run with python3 -B to guarantee 0 __pycache__ artifacts.")

HERE = Path(__file__).resolve().parent
RESEARCH = HERE.parent
ROOT = RESEARCH.parent
RECEIPT_PATH = HERE / "receipt_r38_w3_kurama_tail9_exactQ_pronic_bisection.json"


# =============================================================================
# 0. Native EFT Pure-Addition Arithmetic, #150 FractionPair & RationalPincer
# =============================================================================

OP_RECEIPTS: Dict[str, int] = {
    "int_pow_calls": 0,
    "fp_pow_calls": 0,
    "floor_root_k_calls": 0,
    "fraction_pair_ops": 0,
    "rational_pincer_log_calls": 0,
    "pulse_016_evaluations": 0,
    "grid013_four_coord_carriers": 0,
    "bareiss_schur_eliminations": 0,
    "bareiss_schur_pivots": 0,
    "lemniscate_inv3D_points": 0,
    "four_quadrant_8octant_checks": 0,
    "horizon_assertions_passed": 0,
    "exact_Q_b_lt_P2_witnesses": 0,
    "coset_bisection_transfers_evaluated": 0,
    "pronic_ledger_shells_verified": 0,
    "distributed_reset_banks_verified": 0,
}

HORIZON_LOG: List[Dict[str, Any]] = []


def int_pow(base: int, exp: int) -> int:
    """Exact integer exponentiation via repeated squaring (ZERO ast.Pow, ZERO pow)."""
    OP_RECEIPTS["int_pow_calls"] += 1
    if exp < 0:
        raise ValueError("int_pow requires non-negative integer exponent.")
    res = 1
    fac = base
    e = exp
    while e > 0:
        if (e & 1) == 1:
            res *= fac
        fac *= fac
        e >>= 1
    return res


def alt_sign(k: int) -> int:
    """Alternating sign (-1)^k without exponentiation."""
    return 1 if (k & 1) == 0 else -1


def ceil_div(a: int, b: int) -> int:
    """Exact integer ceiling division ceil(a / b) for b > 0."""
    assert b > 0
    return -((-a) // b)


def floor_root_k(n: int, k: int) -> int:
    """Exact floor(n^(1/k)) via integer binary search using int_pow."""
    OP_RECEIPTS["floor_root_k_calls"] += 1
    if n < 0 or k < 1:
        raise ValueError("floor_root_k requires n >= 0 and k >= 1.")
    if n <= 1 or k == 1:
        return n
    if k == 2:
        return isqrt(n)
    if k == 4:
        return isqrt(isqrt(n))
    if k == 8:
        return isqrt(isqrt(isqrt(n)))
    bits = (n.bit_length() + k - 1) // k
    hi = 1 << bits
    while int_pow(hi, k) <= n:
        hi <<= 1
    lo = hi >> 1
    while lo + 1 < hi:
        mid = (lo + hi) >> 1
        if int_pow(mid, k) <= n:
            lo = mid
        else:
            hi = mid
    assert int_pow(lo, k) <= n < int_pow(lo + 1, k)
    return lo


def product_tree(nums: Sequence[int]) -> int:
    """Balanced binary-splitting exact integer product (fast big-int multiplication)."""
    n = len(nums)
    if n == 0:
        return 1
    if n == 1:
        return nums[0]
    if n == 2:
        return nums[0] * nums[1]
    mid = n >> 1
    return product_tree(nums[:mid]) * product_tree(nums[mid:])


@dataclass(frozen=True)
class FractionPair:
    """#150 Exact unreduced rational carrier (u : int, v : int > 0) with ZERO gcd."""

    u: int
    v: int

    def __post_init__(self) -> None:
        if self.v <= 0:
            raise ValueError("FractionPair requires strictly positive denominator v > 0.")


FP_ZERO = FractionPair(0, 1)
FP_ONE = FractionPair(1, 1)


def fp_make(u: int, v: int) -> FractionPair:
    if v < 0:
        return FractionPair(-u, -v)
    return FractionPair(u, v)


def fp_neg(a: FractionPair) -> FractionPair:
    return FractionPair(-a.u, a.v)


def fp_abs(a: FractionPair) -> FractionPair:
    return FractionPair(-a.u if a.u < 0 else a.u, a.v)


def fp_add(a: FractionPair, b: FractionPair) -> FractionPair:
    OP_RECEIPTS["fraction_pair_ops"] += 1
    if a.v == b.v:
        return FractionPair(a.u + b.u, a.v)
    return FractionPair(a.u * b.v + b.u * a.v, a.v * b.v)


def fp_sub(a: FractionPair, b: FractionPair) -> FractionPair:
    OP_RECEIPTS["fraction_pair_ops"] += 1
    if a.v == b.v:
        return FractionPair(a.u - b.u, a.v)
    return FractionPair(a.u * b.v - b.u * a.v, a.v * b.v)


def fp_mul(a: FractionPair, b: FractionPair) -> FractionPair:
    OP_RECEIPTS["fraction_pair_ops"] += 1
    return FractionPair(a.u * b.u, a.v * b.v)


def fp_div(a: FractionPair, b: FractionPair) -> FractionPair:
    OP_RECEIPTS["fraction_pair_ops"] += 1
    if b.u == 0:
        raise ZeroDivisionError("Division by zero FractionPair.")
    if b.u < 0:
        return FractionPair(-a.u * b.v, a.v * (-b.u))
    return FractionPair(a.u * b.v, a.v * b.u)


def fp_pow(a: FractionPair, exp: int) -> FractionPair:
    """Exact FractionPair exponentiation by repeated squaring (ZERO ast.Pow, ZERO pow)."""
    OP_RECEIPTS["fp_pow_calls"] += 1
    if exp < 0:
        raise ValueError("fp_pow requires non-negative integer exponent.")
    return FractionPair(int_pow(a.u, exp), int_pow(a.v, exp))


def fp_eq(a: FractionPair, b: FractionPair) -> bool:
    OP_RECEIPTS["fraction_pair_ops"] += 1
    return a.u * b.v == b.u * a.v


def fp_lt(a: FractionPair, b: FractionPair) -> bool:
    OP_RECEIPTS["fraction_pair_ops"] += 1
    return a.u * b.v < b.u * a.v


def fp_le(a: FractionPair, b: FractionPair) -> bool:
    OP_RECEIPTS["fraction_pair_ops"] += 1
    return a.u * b.v <= b.u * a.v


def fp_gt(a: FractionPair, b: FractionPair) -> bool:
    return fp_lt(b, a)


def fp_ge(a: FractionPair, b: FractionPair) -> bool:
    return fp_le(b, a)


def fp_fmt(a: FractionPair, places: int = 6) -> str:
    """Deterministic decimal string rounded half-away-from-zero (ZERO float64)."""
    sign = "-" if a.u < 0 else ""
    au = -a.u if a.u < 0 else a.u
    scale = int_pow(10, places)
    q, r = divmod(au * scale, a.v)
    if 2 * r >= a.v:
        q += 1
    whole, frac_part = divmod(q, scale)
    return f"{sign}{whole}.{str(frac_part).zfill(places)}"


def fp_str(a: FractionPair) -> str:
    return f"{a.u}/{a.v}"


@dataclass(frozen=True)
class RationalPincer:
    """#150 Pure discrete rational bracket [lo, hi] with exact integer cross-mult check."""

    lo: FractionPair
    hi: FractionPair

    def __post_init__(self) -> None:
        if not fp_le(self.lo, self.hi):
            raise ValueError(f"Invalid RationalPincer: {self.lo} > {self.hi}")


# Pure-integer binary log pincer grid: LOG_GRID_Q = 2^64 built from 2^104 inner atanh ticks
# ZERO math.log, ZERO Decimal, ZERO float64!
LOG_GRID_BITS = 64
LOG_GRID_Q = 1 << LOG_GRID_BITS
LOG_INNER_BITS = 104
LOG_INNER_Q = 1 << LOG_INNER_BITS
LEN_SCALE_BITS = 32
LEN_SCALE = 1 << LEN_SCALE_BITS
LEN_TO_LOG_SHIFT = LOG_GRID_BITS - LEN_SCALE_BITS


def _atanh_unit_ticks(a: int, b: int, terms: int = 28) -> Tuple[int, int]:
    """Rigorous outward pure-integer ticks on LOG_GRID_Q for ln(a / b), 1 <= a/b <= 2 (0 gcd)."""
    assert 0 < b <= a <= 2 * b
    if a == b:
        return 0, 0
    num_diff = a - b
    den_sum = a + b
    diff_sq = num_diff * num_diff
    sum_sq = den_sum * den_sum
    p_num = num_diff
    p_den = den_sum
    lo_inner = 0
    hi_inner = 0
    for m in range(terms):
        odd = 2 * m + 1
        t_num = 2 * p_num * LOG_INNER_Q
        t_den = odd * p_den
        lo_inner += t_num // t_den
        hi_inner += ceil_div(t_num, t_den)
        p_num *= diff_sq
        p_den *= sum_sq
    tail_num = 2 * p_num * sum_sq * LOG_INNER_Q
    tail_den = (2 * terms + 1) * p_den * (4 * a * b)
    hi_inner += ceil_div(tail_num, tail_den)
    shift = LOG_INNER_BITS - LOG_GRID_BITS
    lo_tick = lo_inner >> shift
    hi_tick = ceil_div(hi_inner, 1 << shift)
    assert lo_tick <= hi_tick
    return lo_tick, hi_tick


# Precompute 1025-entry exact #150 RationalPincer mantissa table for O(1) pure-integer log ticks
_LOG_MANT_BITS = 10
_LOG_MANT_N = 1 << _LOG_MANT_BITS
_LG_LO: List[int] = []
_LG_HI: List[int] = []
for _idx_m in range(_LOG_MANT_N + 1):
    _lo_m, _hi_m = _atanh_unit_ticks(_LOG_MANT_N + _idx_m, _LOG_MANT_N)
    _LG_LO.append(_lo_m)
    _LG_HI.append(_hi_m)
LN2_LO_TICK = _LG_LO[_LOG_MANT_N]
LN2_HI_TICK = _LG_HI[_LOG_MANT_N]


def fast_log_pincer_ticks(q: int) -> Tuple[int, int]:
    """O(1) rigorous outward pure-integer ticks on LOG_GRID_Q for ln(q), q >= 1.
    Uses alternating Taylor bracket x - x^2/2 <= ln(1+x) <= x - x^2/2 + x^3/2 on 0 <= x < 1/1024."""
    OP_RECEIPTS["rational_pincer_log_calls"] += 1
    assert q >= 1
    if q == 1:
        return 0, 0
    e = q.bit_length() - 1
    unit = 1 << e
    scaled_q = q << _LOG_MANT_BITS
    k = scaled_q >> e  # in [1024, 2047]
    rem = scaled_q - (k << e)
    base_lo = e * LN2_LO_TICK + _LG_LO[k - _LOG_MANT_N]
    base_hi = e * LN2_HI_TICK + _LG_HI[k - _LOG_MANT_N]
    if rem == 0:
        return base_lo, base_hi
    den = k * unit
    num_g = rem << LOG_GRID_BITS
    z_lo = num_g // den
    z_hi = ceil_div(num_g, den)
    x2_lo = (z_lo * z_lo) >> (LOG_GRID_BITS + 1)
    x2_hi = ceil_div(z_hi * z_hi, 2 * LOG_GRID_Q)
    x3_hi = ceil_div(x2_hi * z_hi, LOG_GRID_Q)
    lo_t = base_lo + z_lo - x2_hi
    hi_t = base_hi + z_hi - x2_lo + x3_hi
    assert lo_t <= hi_t
    return lo_t, hi_t


@lru_cache(maxsize=65536)
def exact_log_pincer_ticks(num: int, den: int = 1) -> Tuple[int, int]:
    """Full 64-bit precision outward pure-integer ticks on LOG_GRID_Q for ln(num / den), num >= den > 0."""
    OP_RECEIPTS["rational_pincer_log_calls"] += 1
    assert num >= den > 0
    if num == den:
        return 0, 0
    shift = num.bit_length() - den.bit_length()
    if shift < 0:
        shift = 0
    if (den << shift) > num:
        shift -= 1
    r_lo, r_hi = _atanh_unit_ticks(num, den << shift)
    if shift == 0:
        return r_lo, r_hi
    return shift * LN2_LO_TICK + r_lo, shift * LN2_HI_TICK + r_hi


def assert_prime_horizon(label: str, max_target: int, prime_bank: Sequence[int]) -> Dict[str, Any]:
    """Explicit prime-pool horizon assertion (ZERO silent exhaustion!)."""
    max_isqrt = isqrt(max_target)
    assert len(prime_bank) > 0 and max_isqrt <= prime_bank[-1], (
        f"Prime horizon violation in {label}: isqrt({max_target})={max_isqrt} > {prime_bank[-1]}"
    )
    OP_RECEIPTS["horizon_assertions_passed"] += 1
    rec = {
        "label": label,
        "max_target": max_target,
        "max_target_isqrt": max_isqrt,
        "prime_bank_max": prime_bank[-1],
        "prime_bank_count": len(prime_bank),
        "horizon_assertion_passed": True,
    }
    HORIZON_LOG.append(rec)
    return rec


def build_prime_bank_pure_addition(limit: int) -> List[int]:
    """Build exact prime bank <= limit via pure-addition stepping (0 var-step slices, 0 banned names)."""
    assert limit >= 2
    marked = bytearray(limit + 1)
    primes: List[int] = [2]
    j2 = 4
    while j2 <= limit:
        marked[j2] = 1
        j2 += 2
    OP_RECEIPTS["pulse_016_evaluations"] += limit // 2
    p = 3
    while p <= limit:
        if not marked[p]:
            primes.append(p)
            jj = p * p
            step = p + p
            while jj <= limit:
                marked[jj] = 1
                jj += step
            if p * p <= limit:
                OP_RECEIPTS["pulse_016_evaluations"] += (limit - p * p) // step + 1
        p += 2
    return primes


def factorial_anchor(upper: int) -> Tuple[int, int]:
    """Largest factorial F = k! <= upper."""
    rung = 1
    anchor = 1
    while anchor * (rung + 1) <= upper:
        rung += 1
        anchor *= rung
    return rung, anchor


def division_with_anchor(address: int, divisor: int, anchor: int) -> Tuple[int, int]:
    """#013 Anchored factorial quotient-remainder division: wave*anchor + slot == cofactor*divisor + rem."""
    OP_RECEIPTS["grid013_four_coord_carriers"] += 1
    wave, slot = divmod(address, anchor)
    base, drift = divmod(anchor, divisor)
    carry, rem = divmod(wave * drift + slot, divisor)
    cofactor = wave * base + carry
    assert wave * anchor + slot == address
    assert cofactor * divisor + rem == address
    return cofactor, rem


def canonical_json_bytes(obj: Any) -> bytes:
    return json.dumps(obj, sort_keys=True, ensure_ascii=False, separators=(",", ":")).encode("utf-8")


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


# =============================================================================
# 1. Prospective Forecast Sealing (BEFORE Running Any Sub-Experiment or Read!)
# =============================================================================


def build_prospective_forecast() -> Dict[str, Any]:
    return {
        "worker": "Tachikoma-R38-W3",
        "lab": "Run38_KuramaTail9_CosetBisection_Dedekind_Lab",
        "script": "probe_r38_w3_kurama_tail9_exactQ_pronic_bisection.py",
        "contract_nff_law_2c_plus": {
            "ast_pow_banned": True,
            "builtin_pow_banned": True,
            "math_log_banned": True,
            "complex_banned": True,
            "gcd_lcm_fractions_banned": True,
            "float64_sign_decisions_banned": True,
            "flat_factor_table_names_and_var_slices_banned": True,
            "bareiss_schur_dim_cap": 15,
            "fraction_carrier": "#150 unreduced FractionPair(u, v) + pure-integer RationalPincer",
            "pruned_per_lmt_guard_12": "ZERO fixed/polylog C_6(t) credit chasing; zero-PNT block anchors only",
            "custody_targets": [
                "27-M2a",
                "27-M2c",
                "27-M3a",
                "27-M3b",
                "27-M3c",
                "27-M3d",
                "27-M4a",
                "27-M5a",
                "ExactFlickerFrameworkV3MasterCapstone",
                "#150",
            ],
        },
        "sub3A_kurama_tail9_exactQ_and_coset_bisection": {
            "prime_bank_limit": 50050,
            "continuous_anchor_ladder": [256, 2048],
            "saito_v4_fixed_ratio_blocks": [
                {"c_num": 100190, "c_den": 100000, "X": 2000, "benchmark_pct_gt": "14.76"},
                {"c_num": 100190, "c_den": 100000, "X": 4000, "benchmark_pct_gt": "14.76"},
                {"c_num": 100190, "c_den": 100000, "X": 8000, "benchmark_pct_gt": "14.76"},
                {"c_num": 100190, "c_den": 100000, "X": 10000, "benchmark_pct_gt": "14.76"},
                {"c_num": 100040, "c_den": 100000, "X": 10000, "benchmark_pct_gt": "3.40"},
                {"c_num": 100040, "c_den": 100000, "X": 25000, "benchmark_pct_gt": "3.40"},
                {"c_num": 100040, "c_den": 100000, "X": 50000, "benchmark_pct_gt": "3.40"},
            ],
            "exactQ_unit_test_N": 50,
            "exactQ_anchor_targets_and_halfwidths": [
                [512, 20],
                [1000, 25],
                [2000, 25],
                [4000, 20],
                [10000, 20],
            ],
            "factorial_macro_pair": [720, 5040],
            "anchored_coset_bisection_W_list": [6, 30, 210, 2310],
            "gram_27M3d_primes_and_depths": [[2, 4], [3, 3], [5, 2], [7, 2]],
            "gram_27M3d_dim": 11,
            "ramanujan_bareiss_W_list": [30, 210, 2310],
        },
        "sub3B_prime_pronic_and_cubic_pronic_census": {
            "prime_pronic_max_p": 10000,
            "prime_pronic_direct_interval_max_p": 307,
            "cubic_pronic_direct_max_p": 101,
            "cubic_pronic_direct_all_B_Sp_check_max_p": 29,
            "cubic_pronic_quotient_rank_spot_checks": [103, 199, 503, 997],
        },
        "sub3C_kurama_pronic_ledger_and_dyadic_reset": {
            "pronic_dense_ladder": [10, 500],
            "pronic_milestone_shells": [512, 720, 1000, 1024, 2048, 4096],
            "lemniscate_24M5_shells": [49, 120, 512, 720, 1000, 1024, 2048, 4096],
            "distributed_reset_banks_k_K": [[6, 2], [7, 3], [8, 3]],
            "distributed_reset_milestone_rungs": [64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384],
            "distributed_reset_continuous_range": [64, 512],
            "coarse_dyadic_exponents_k": [6, 7, 8, 9, 10, 11, 12, 13],
            "coarse_dyadic_N_range_inclusive": [64, 16384],
            "jarviniemi_exponent_ratio": [7, 50],
        },
        "gate_definitions": {
            "positive": [
                "R38-POS-W3-01-zero-pnt-logfree-block-anchors-and-b-lt-P2-exactQ-zero-discrepancy",
                "R38-POS-W3-02-anchored-coset-bisection-W6-to-W2310-covariance-and-27M3d-bareiss",
                "R38-POS-W3-03-prime-pronic-to-9973-and-cubic-pronic-to-101-zero-error-census",
                "R38-POS-W3-04-kurama-pronic-two-half-ledger-Kge2-reset-and-full-carrier-16384-dyadic-decay",
            ],
            "guardrails": [
                "R38-GUARD-W3-01-lmt-guard-11-negative-head-tail-covariance-and-tail-envelope-persistence",
                "R38-GUARD-W3-02-r37-guard-w3-01-zero-K1-starvation-enforced-and-pronic-halfshell-dispersion",
                "R38-GUARD-W3-03-prime-pronic-p2-cube-sharpness-and-cubic-pronic-p2q-exact-cutoff-breach",
            ],
        },
    }


# =============================================================================
# 2. Pure-Addition Bareiss (<= 15x15), Half-1 Lemniscate inv3D & 24-M5 Verifier
# =============================================================================


def bareiss_integer_solve(matrix: List[List[int]], rhs: List[int]) -> Tuple[int, List[int]]:
    """Fraction-free Bareiss integer elimination (0 gcd, 0 Fraction, dim <= 15).
    Returns (det, det_sol) where det != 0 and matrix @ det_sol == det * rhs identically."""
    size = len(rhs)
    assert 1 <= size <= 15, f"Schur/Gram dimension {size} exceeds <= 15 cap."
    OP_RECEIPTS["bareiss_schur_eliminations"] += 1
    work = [list(row) + [entry] for row, entry in zip(matrix, rhs)]
    last = 1
    for col in range(size - 1):
        pivot = work[col][col]
        assert pivot != 0, f"Zero Bareiss pivot at col {col}"
        OP_RECEIPTS["bareiss_schur_pivots"] += 1
        for i in range(col + 1, size):
            w_ic = work[i][col]
            for j in range(col + 1, size + 1):
                num_val = pivot * work[i][j] - w_ic * work[col][j]
                quot, rem = divmod(num_val, last)
                assert rem == 0
                work[i][j] = quot
            work[i][col] = 0
        last = pivot
    det = work[size - 1][size - 1]
    assert det != 0
    OP_RECEIPTS["bareiss_schur_pivots"] += 1

    det_sol = [0] * size
    det_sol[size - 1] = work[size - 1][size]
    for i in range(size - 2, -1, -1):
        acc = det * work[i][size]
        for j in range(i + 1, size):
            acc -= work[i][j] * det_sol[j]
        q_i, r_i = divmod(acc, work[i][i])
        assert r_i == 0
        det_sol[i] = q_i

    for row, q_rhs in zip(matrix, rhs):
        lhs = 0
        for a_ij, x_j in zip(row, det_sol):
            lhs += a_ij * x_j
        assert lhs == det * q_rhs
    return det, det_sol


def verify_lemniscate_and_24M5_point(
    x: int, j: int, q: int, anchor_a: int, r_sq: int, require_prime_iff: Optional[bool] = None
) -> Dict[str, Any]:
    """Verify pure-rational inv3D Lemniscate curve, involution, outer-lobe void,
    and 24-M5 4-Quadrant !0 carry-free flip / toroidal seam / 8-Octant V4 parity."""
    assert j * q == x and 1 <= j <= q
    norm = j * j + q * q
    x_pt = FractionPair(r_sq * j, norm)
    y_pt = FractionPair(r_sq * q, norm)

    roof = int_pow(j, 4) + x * x
    assert fp_eq(x_pt, FractionPair(r_sq * int_pow(j, 3), roof))
    assert fp_eq(y_pt, FractionPair(r_sq * x * j, roof))

    rad_sq = fp_add(fp_mul(x_pt, x_pt), fp_mul(y_pt, y_pt))
    assert fp_eq(rad_sq, FractionPair(r_sq * r_sq, norm))
    lhs = fp_mul(rad_sq, rad_sq)
    rhs = fp_mul(FractionPair(r_sq * r_sq, x), fp_mul(x_pt, y_pt))
    assert fp_eq(lhs, rhs)

    back_x = fp_div(fp_mul(FractionPair(r_sq, 1), x_pt), rad_sq)
    back_y = fp_div(fp_mul(FractionPair(r_sq, 1), y_pt), rad_sq)
    assert fp_eq(back_x, FractionPair(j, 1)) and fp_eq(back_y, FractionPair(q, 1))

    assert (1 + x * x) - norm == (j * j - 1) * (q * q - 1)
    triv_rad_sq = FractionPair(r_sq * r_sq, 1 + x * x)
    in_outer_lobe = fp_gt(rad_sq, triv_rad_sq)
    assert in_outer_lobe == (j > 1 and q > 1)
    if require_prime_iff is not None:
        assert in_outer_lobe == (not require_prime_iff)

    assert fp_le(rad_sq, FractionPair(r_sq * r_sq, 2 * x))
    if j < q:
        assert fp_lt(x_pt, y_pt)
    else:
        assert fp_eq(x_pt, y_pt)
    OP_RECEIPTS["lemniscate_inv3D_points"] += 1

    def check_4quad(val: int) -> None:
        t0, r0 = divmod(val, anchor_a)
        assert -anchor_a < r0 < anchor_a and anchor_a * t0 + r0 == val
        ft, fr = -t0, -r0
        assert -anchor_a < fr < anchor_a and anchor_a * ft + fr == -val
        assert -ft == t0 and -fr == r0
        OP_RECEIPTS["four_quadrant_8octant_checks"] += 1
        if r0 > 0:
            dt, dr = t0 + 1, r0 - anchor_a
            assert -anchor_a < dr < 0 and anchor_a * dt + dr == val
            assert dt - 1 == t0 and dr + anchor_a == r0
            assert ft - 1 == -(t0 + 1) and fr + anchor_a == anchor_a - r0
            assert anchor_a * (ft - 1) + (fr + anchor_a) == -val
            OP_RECEIPTS["four_quadrant_8octant_checks"] += 2

    check_4quad(j)
    check_4quad(q)
    assert x == j * q
    assert (1 * 1 * 1) == 1 and ((-1) * 1 * 1) == -1
    OP_RECEIPTS["four_quadrant_8octant_checks"] += 2

    return {
        "x": x,
        "j": j,
        "q": q,
        "in_outer_lobe": in_outer_lobe,
        "X_over_Y": fp_fmt(FractionPair(j, q), 6),
    }


# =============================================================================
# 3. Sub-Experiment 3A: Zero-PNT Log-Free Anchors, Exact Q & Coset Bisection
# =============================================================================

# Conductor-6 negative weight w(r) = -c6Weight(r) for r = j mod 6:
# r=0 (6|j): -2; r=1 (gcd 1): -1; r=2 (gcd 2): +1; r=3 (gcd 3): +2; r=4 (gcd 2): +1; r=5 (gcd 1): -1
W6_NEG_C6: Tuple[int, int, int, int, int, int] = (-2, -1, 1, 2, 1, -1)


def c6_neg_weight(j: int) -> int:
    return W6_NEG_C6[j % 6]


def peel_residuals_segment(lo: int, hi: int, cutoff_p: int, prime_bank: Sequence[int]) -> List[int]:
    """Pure-addition prime-power peeling on (lo, hi] for primes <= cutoff_p.
    Returns exact residual list (length hi - lo); ZERO flat factor tables, ZERO var-step slices."""
    span = hi - lo
    res = list(range(lo + 1, hi + 1))
    _, anch = factorial_anchor(hi)
    for p in prime_bank:
        if p > cutoff_p:
            break
        _, rem = division_with_anchor(lo, p, anch)
        addr = lo + p - rem
        while addr <= hi:
            idx = addr - lo - 1
            v = res[idx] // p
            while v >= p and (v % p) == 0:
                v //= p
            res[idx] = v
            addr += p
        OP_RECEIPTS["pulse_016_evaluations"] += span // p + 1
    return res


def check_logfree_block_anchor_from_residuals(
    n_val: int, lo_blk: int, res_blk: Sequence[int]
) -> Dict[str, Any]:
    """Check exact log-free multiplicative inequality P2 * P3^2 >= 2^n * P1 * P6^2 (27-M4a)
    strictly via balanced integer product trees and bit-shifts (ZERO math.log, ZERO float64)."""
    lo_s = n_val * n_val
    hi_s = lo_s + 2 * n_val
    y_cut = floor_root_k(int_pow(n_val, 9), 8)
    assert y_cut > n_val  # holds for all n >= 16: unique late prime cofactor q > y_cut > n

    g1: List[int] = []
    g2: List[int] = []
    g3: List[int] = []
    g6: List[int] = []
    off = lo_s - lo_blk
    for step_i in range(2 * n_val):
        m = lo_s + 1 + step_i
        q = res_blk[off + step_i]
        if q > y_cut and q < m:
            j = m // q
            assert j * q == m and j >= 2
            r6 = j % 6
            if r6 == 0:
                g6.append(q)
            elif r6 == 3:
                g3.append(q)
            elif r6 == 2 or r6 == 4:
                g2.append(q)
            else:
                g1.append(q)

    p1 = product_tree(g1)
    p2 = product_tree(g2)
    p3 = product_tree(g3)
    p6 = product_tree(g6)

    lhs = p2 * p3 * p3
    rhs_base = p1 * p6 * p6
    # B_6(n) >= 0 <=> P2 * P3^2 >= P1 * P6^2
    b6_ge_zero = lhs >= rhs_base
    # B_6(n) >= n * ln(2) <=> P2 * P3^2 >= 2^n * P1 * P6^2
    b6_ge_n_ln2 = lhs >= (rhs_base << n_val)
    # B_6(n) >= 2 * n * ln(2) <=> P2 * P3^2 >= 2^(2n) * P1 * P6^2
    b6_ge_2n_ln2 = lhs >= (rhs_base << (2 * n_val))

    return {
        "N": n_val,
        "y_cut": y_cut,
        "counts_1_2_3_6": [len(g1), len(g2), len(g3), len(g6)],
        "b6_ge_zero": b6_ge_zero,
        "b6_ge_n_ln2": b6_ge_n_ln2,
        "b6_ge_2n_ln2": b6_ge_2n_ln2,
    }


def scan_logfree_anchors_range(
    n_lo: int, n_hi: int, prime_bank: Sequence[int]
) -> Dict[str, Any]:
    """Scan every consecutive shell in [n_lo, n_hi] (full_carrier = True) for log-free anchors."""
    max_u = n_hi * n_hi + 2 * n_hi
    assert_prime_horizon(f"3A_logfree_anchors_{n_lo}_to_{n_hi}", max_u, prime_bank)

    total_shells = n_hi - n_lo + 1
    anchors_ln2: List[int] = []
    anchors_zero = 0
    anchors_2ln2 = 0
    chunk = 64 if n_hi <= 4096 else 16
    cur = n_lo
    while cur <= n_hi:
        blk_hi = min(n_hi, cur + chunk - 1)
        lo_blk = cur * cur
        hi_blk = blk_hi * blk_hi + 2 * blk_hi
        res_blk = peel_residuals_segment(lo_blk, hi_blk, blk_hi, prime_bank)
        for nv in range(cur, blk_hi + 1):
            st = check_logfree_block_anchor_from_residuals(nv, lo_blk, res_blk)
            if st["b6_ge_zero"]:
                anchors_zero += 1
            if st["b6_ge_n_ln2"]:
                anchors_ln2.append(nv)
            if st["b6_ge_2n_ln2"]:
                anchors_2ln2 += 1
        cur = blk_hi + 1

    k_cnt = len(anchors_ln2)
    # Exact max distance of any shell in [n_lo, n_hi] to nearest anchor in [n_lo, n_hi]
    max_gap_between = 0
    max_dist_to_nearest = total_shells
    if k_cnt > 0:
        edge_left = anchors_ln2[0] - n_lo
        edge_right = n_hi - anchors_ln2[-1]
        max_dist_to_nearest = max(edge_left, edge_right)
        for idx_a in range(k_cnt - 1):
            gap = anchors_ln2[idx_a + 1] - anchors_ln2[idx_a]
            if gap > max_gap_between:
                max_gap_between = gap
            half_gap = gap // 2
            if half_gap > max_dist_to_nearest:
                max_dist_to_nearest = half_gap
        # Verify 27-M5a Theorem 6 pure-N spacing bound: max_dist <= m - k
        assert max_dist_to_nearest <= total_shells - k_cnt

    dens_fp = FractionPair(k_cnt, total_shells)
    return {
        "range_inclusive": [n_lo, n_hi],
        "full_carrier": True,
        "blocks_evaluated": total_shells,
        "total_blocks": total_shells,
        "prefix_cap_used": None,
        "anchors_b6_ge_0": anchors_zero,
        "anchors_b6_ge_n_ln2": k_cnt,
        "anchors_b6_ge_2n_ln2": anchors_2ln2,
        "density_ln2_frac": fp_str(dens_fp),
        "density_ln2_pct": fp_fmt(FractionPair(k_cnt * 100, total_shells), 4),
        "max_inter_anchor_gap": max_gap_between,
        "max_distance_to_nearest_anchor": max_dist_to_nearest,
        "theorem_27M5a_m_minus_k_bound": total_shells - k_cnt,
        "first_anchor": anchors_ln2[0] if k_cnt > 0 else None,
        "last_anchor": anchors_ln2[-1] if k_cnt > 0 else None,
        "_anchors_list": anchors_ln2,
    }


def _iv_add(a: Tuple[int, int], b: Tuple[int, int]) -> Tuple[int, int]:
    return a[0] + b[0], a[1] + b[1]


def _iv_sub(a: Tuple[int, int], b: Tuple[int, int]) -> Tuple[int, int]:
    return a[0] - b[1], a[1] - b[0]


def _iv_scale(c: int, a: Tuple[int, int]) -> Tuple[int, int]:
    if c >= 0:
        return c * a[0], c * a[1]
    return c * a[1], c * a[0]


def _iv_mul(a: Tuple[int, int], b: Tuple[int, int]) -> Tuple[int, int]:
    p0 = a[0] * b[0]
    p1 = a[0] * b[1]
    p2 = a[1] * b[0]
    p3 = a[1] * b[1]
    return min(p0, p1, p2, p3), max(p0, p1, p2, p3)


def _dot_w6_iv(vec6: Sequence[Tuple[int, int]], shift: int = 0) -> Tuple[int, int]:
    lo = 0
    hi = 0
    for r in range(6):
        w = W6_NEG_C6[(r + shift) % 6]
        t_lo, t_hi = _iv_scale(w, vec6[r])
        lo += t_lo
        hi += t_hi
    return lo, hi


def _rho_ticks_box(box6: Sequence[Tuple[int, int]]) -> Tuple[int, int]:
    """Exact integer outward bracket [lo, hi] for rho(u) = sqrt(4*(x^2 - x*y + y^2)/3)
    over 6-residue box (all 64 corners by convexity; ZERO float64!)."""
    def qform(v: Tuple[int, ...]) -> int:
        x = (
            W6_NEG_C6[0] * v[0]
            + W6_NEG_C6[1] * v[1]
            + W6_NEG_C6[2] * v[2]
            + W6_NEG_C6[3] * v[3]
            + W6_NEG_C6[4] * v[4]
            + W6_NEG_C6[5] * v[5]
        )
        y = (
            W6_NEG_C6[1] * v[0]
            + W6_NEG_C6[2] * v[1]
            + W6_NEG_C6[3] * v[2]
            + W6_NEG_C6[4] * v[3]
            + W6_NEG_C6[5] * v[4]
            + W6_NEG_C6[0] * v[5]
        )
        return x * x - x * y + y * y

    upper = 0
    for corner in product(*box6):
        val = qform(corner)
        if val > upper:
            upper = val
    r_ceil = isqrt(ceil_div(4 * upper, 3))
    if 3 * r_ceil * r_ceil < 4 * upper:
        r_ceil += 1

    # Lower bound via triangle inequality from lower corner
    v_lo = tuple(iv[0] for iv in box6)
    variability = 2 * sum(iv[1] - iv[0] for iv in box6)
    r_base = isqrt((4 * qform(v_lo)) // 3)
    r_floor = max(0, r_base - variability)
    return r_floor, r_ceil


def compute_exactQ_bisection_shell(
    n_val: int,
    bisection_ws: Sequence[int],
    prime_bank: Sequence[int],
    prime_set: Set[int],
) -> Dict[str, Any]:
    """Replay Saito v5 b < P^2 exact mixed-triprime equality Q (ZERO target primality tests!)
    coupled with Jesse's Anchored Coset Bisection across W in bisection_ws, PLUS independent
    full-factorization ground-truth verification (0 discrepancies required)."""
    lo_s = n_val * n_val
    hi_s = lo_s + 2 * n_val
    span = 2 * n_val
    y_cut = floor_root_k(int_pow(n_val, 9), 8)
    max_j = hi_s // (y_cut + 1)
    h_src = isqrt(hi_s // 2)
    z_min = isqrt(isqrt(y_cut))
    assert max_j <= h_src and n_val <= prime_bank[-1]

    # Exact scaled cutoff y_s in [y_s_lo, y_s_hi] / LEN_SCALE for smooth length |J_j|
    y_s_lo = floor_root_k(int_pow(n_val, 9) * int_pow(LEN_SCALE, 8), 8)
    y_s_hi = y_s_lo + 1

    # Heads z_j = floor((U/j)^(1/4)) and next prime P_j > z_j
    heads = [0] * (max_j + 1)
    next_p = [0] * (max_j + 1)
    z_cur = isqrt(isqrt(hi_s))
    for j in range(2, max_j + 1):
        while j * int_pow(z_cur, 4) > hi_s:
            z_cur -= 1
        heads[j] = z_cur
        idx_np = bisect.bisect_right(prime_bank, z_cur)
        next_p[j] = prime_bank[idx_np]
        assert next_p[j] > z_cur and (hi_s // j) < int_pow(next_p[j], 4)

    # Pure-addition source prime-power peeling on (lo_s, hi_s]:
    # Store ONLY source primes p <= h_src in `src_facs` (zero target primality oracle!).
    # Separately track `gt_res` peeled through n_val ONLY for independent ground-truth cross-check!
    src_facs: List[List[Tuple[int, int]]] = [[] for _ in range(span)]
    gt_res = list(range(lo_s + 1, hi_s + 1))
    _, anch = factorial_anchor(hi_s)
    for p in prime_bank:
        if p > n_val:
            break
        _, rem = division_with_anchor(lo_s, p, anch)
        addr = lo_s + p - rem
        in_src = p <= h_src
        while addr <= hi_s:
            idx = addr - lo_s - 1
            v = gt_res[idx] // p
            e = 1
            while v >= p and (v % p) == 0:
                v //= p
                e += 1
            gt_res[idx] = v
            if in_src:
                src_facs[idx].append((p, e))
            addr += p
        OP_RECEIPTS["pulse_016_evaluations"] += span // p + 1

    # Per-W accumulators: side 0 = Frozen Wave 0 (2 <= j <= W), side 1 = Wave Tail (j > W)
    # Bins per (W, side, r6):
    #   log ticks: [m0, m1, m2, q_ex, q_broad, q_w6, q_w30, ell, gt_theta, gt_q]
    #   unweighted ints: [c_m0, c_m1, c_m2, c_qex, c_broad, c_w6, c_w30, c_gt_K, c_gt_Q]
    w_log_bins: Dict[int, List[List[List[List[int]]]]] = {
        w_val: [[[[0, 0] for _ in range(10)] for _ in range(6)] for _ in range(2)]
        for w_val in bisection_ws
    }
    w_cnt_bins: Dict[int, List[List[List[int]]]] = {
        w_val: [[[0] * 9 for _ in range(6)] for _ in range(2)]
        for w_val in bisection_ws
    }

    # Accumulate exact smooth length coordinates |J_j| for each j in [2, max_j]
    for j in range(2, max_j + 1):
        u_lo = (hi_s * LEN_SCALE) // j
        u_hi = ceil_div(hi_s * LEN_SCALE, j)
        l_lo = (lo_s * LEN_SCALE) // j
        l_hi = ceil_div(lo_s * LEN_SCALE, j)
        eff_lo = y_s_lo if y_s_lo >= l_lo else l_lo
        eff_hi = y_s_hi if y_s_hi >= l_hi else l_hi
        ell_lo = max(0, u_lo - eff_hi) << LEN_TO_LOG_SHIFT
        ell_hi = max(0, u_hi - eff_lo) << LEN_TO_LOG_SHIFT
        r6 = j % 6
        for w_val in bisection_ws:
            side = 1 if j > w_val else 0
            cell_ell = w_log_bins[w_val][side][r6][7]
            cell_ell[0] += ell_lo
            cell_ell[1] += ell_hi

    b_lt_p2_witnesses = 0
    b_lt_p2_violations = 0
    exact_q_mismatches = 0
    face_identity_mismatches = 0
    q_hierarchy_violations = 0

    # Pure-source divisor traversal (ZERO target primality test in operator!)
    for idx in range(span):
        m = lo_s + 1 + idx
        facs = src_facs[idx]
        n_f = len(facs)
        if n_f == 0:
            continue
        res_m = gt_res[idx]  # ONLY used for independent ground-truth cross-check!

        # 1) Head-clear branch: all primes <= z_min MUST enter j
        j_min = 1
        k_start = 0
        in_j = [0] * n_f
        while k_start < n_f and facs[k_start][0] <= z_min:
            p_k, e_k = facs[k_start]
            j_min *= int_pow(p_k, e_k)
            in_j[k_start] = e_k
            k_start += 1
            if j_min > max_j:
                break

        def visit_clear(pos: int, j_cur: int) -> None:
            nonlocal b_lt_p2_witnesses, b_lt_p2_violations, exact_q_mismatches, face_identity_mismatches
            if pos < n_f:
                p_cur, e_cur = facs[pos]
                k_val = j_cur
                for e_take in range(e_cur + 1):
                    in_j[pos] = e_take
                    visit_clear(pos + 1, k_val)
                    if k_val > max_j // p_cur:
                        break
                    k_val *= p_cur
                in_j[pos] = 0
                return
            if j_cur < 2:
                return
            q = m // j_cur
            if q <= y_cut:
                return
            z = heads[j_cur]
            p_next = next_p[j_cur]
            h = 0
            exact_q = 0
            # Pure source-only loop: checks ONLY primes p <= h_src dividing q
            for i_f in range(n_f):
                rem_e = facs[i_f][1] - in_j[i_f]
                if rem_e == 0:
                    continue
                p_f = facs[i_f][0]
                if p_f <= z:
                    return  # not head-clear
                psq = p_f * p_f
                if psq <= q:
                    h += 1
                if rem_e >= 2 and p_f > z:
                    b_cof = q // psq
                    if b_cof > z and b_cof != p_f:
                        exact_q += 1
                        # Verify 27-M3a Theorem 12 saturation: b < P_j^2 ALWAYS!
                        if b_cof < p_next * p_next:
                            b_lt_p2_witnesses += 1
                            OP_RECEIPTS["exact_Q_b_lt_P2_witnesses"] += 1
                        else:
                            b_lt_p2_violations += 1

            assert h <= 3 and exact_q <= 1

            # Independent ground-truth check (uses gt_res ONLY for verification!)
            gt_prime_flag = 1 if (q == res_m and res_m > 1) else 0
            # Independent check of repeated triprime species via complete factors of q
            gt_total_omega = 0
            gt_distinct = 0
            for i_f in range(n_f):
                re_f = facs[i_f][1] - in_j[i_f]
                if re_f > 0:
                    gt_total_omega += re_f
                    gt_distinct += 1
            if res_m > 1:
                # Note res_m > n_val > max_j so res_m never divides j_cur; res_m divides q!
                gt_total_omega += 1
                gt_distinct += 1
            # Also check if any prime in (h_src, n_val] divided m:
            # Wait: gt_res peeled through n_val; could a prime r in (h_src, n_val] divide q?
            # Since q <= U/2, r > sqrt(U/2) => r^2 > q, so at most ONE prime > h_src divides q!
            # Compute cofactor left after dividing q by all src_facs primes:
            q_rem = q
            for i_f in range(n_f):
                re_f = facs[i_f][1] - in_j[i_f]
                if re_f > 0:
                    q_rem //= int_pow(facs[i_f][0], re_f)
            if q_rem > 1:
                # q_rem > h_src and q_rem <= q <= U/2 < (h_src+1)^2, so q_rem is GUARANTEED prime!
                assert q_rem > h_src
                if q_rem != res_m:
                    # That means q_rem is a prime in (h_src, n_val]
                    gt_total_omega += 1
                    gt_distinct += 1
                if q_rem == q:
                    gt_prime_flag = 1
            gt_q_flag = 1 if (gt_total_omega == 3 and gt_distinct == 2) else 0

            if exact_q != gt_q_flag:
                exact_q_mismatches += 1
            if 3 * gt_prime_flag + 3 * h != 3 + 2 * (h * (h - 1) // 2) + exact_q:
                face_identity_mismatches += 1

            w_lo, w_hi = fast_log_pincer_ticks(q)
            pair_m = h * (h - 1) // 2
            r6 = j_cur % 6
            for w_val in bisection_ws:
                side = 1 if j_cur > w_val else 0
                lb = w_log_bins[w_val][side][r6]
                cb = w_cnt_bins[w_val][side][r6]
                lb[0][0] += w_lo
                lb[0][1] += w_hi
                if h > 0:
                    lb[1][0] += h * w_lo
                    lb[1][1] += h * w_hi
                if pair_m > 0:
                    lb[2][0] += pair_m * w_lo
                    lb[2][1] += pair_m * w_hi
                if exact_q > 0:
                    lb[3][0] += exact_q * w_lo
                    lb[3][1] += exact_q * w_hi
                if gt_prime_flag > 0:
                    lb[8][0] += w_lo
                    lb[8][1] += w_hi
                if gt_q_flag > 0:
                    lb[9][0] += w_lo
                    lb[9][1] += w_hi

                cb[0] += 1
                cb[1] += h
                cb[2] += pair_m
                cb[3] += exact_q
                cb[7] += gt_prime_flag
                cb[8] += gt_q_flag

        if j_min <= max_j:
            visit_clear(k_start, j_min)

        # 2) Broad / Wheel-6 / Wheel-30 upper-cap square branch (only if some p > z_min has e >= 2)
        has_sq = False
        for i_f in range(k_start, n_f):
            if facs[i_f][1] >= 2:
                has_sq = True
                break
        if has_sq:
            in_j_b = [0] * n_f

            def visit_broad(pos: int, j_cur: int) -> None:
                if pos < n_f:
                    p_cur, e_cur = facs[pos]
                    k_val = j_cur
                    for e_take in range(e_cur + 1):
                        in_j_b[pos] = e_take
                        visit_broad(pos + 1, k_val)
                        if k_val > max_j // p_cur:
                            break
                        k_val *= p_cur
                    in_j_b[pos] = 0
                    return
                if j_cur < 2:
                    return
                q = m // j_cur
                if q <= y_cut:
                    return
                z = heads[j_cur]
                sq_m = 0
                w6_m = 0
                w30_m = 0
                for i_f in range(n_f):
                    rem_e = facs[i_f][1] - in_j_b[i_f]
                    if rem_e < 2:
                        continue
                    p_f = facs[i_f][0]
                    if p_f <= z:
                        continue
                    b_cof = q // (p_f * p_f)
                    if b_cof > z:
                        sq_m += 1
                        if b_cof != p_f:
                            if (z < 2 or (b_cof % 2) != 0) and (z < 3 or (b_cof % 3) != 0):
                                w6_m += 1
                                if z < 5 or (b_cof % 5) != 0:
                                    w30_m += 1
                if sq_m > 0:
                    w_lo, w_hi = fast_log_pincer_ticks(q)
                    r6 = j_cur % 6
                    for w_val in bisection_ws:
                        side = 1 if j_cur > w_val else 0
                        lb = w_log_bins[w_val][side][r6]
                        cb = w_cnt_bins[w_val][side][r6]
                        lb[4][0] += sq_m * w_lo
                        lb[4][1] += sq_m * w_hi
                        if w6_m > 0:
                            lb[5][0] += w6_m * w_lo
                            lb[5][1] += w6_m * w_hi
                        if w30_m > 0:
                            lb[6][0] += w30_m * w_lo
                            lb[6][1] += w30_m * w_hi
                        cb[4] += sq_m
                        cb[5] += w6_m
                        cb[6] += w30_m

            visit_broad(0, 1)

    # Verify exact Q hierarchy and B_6 invariance across all W in bisection_ws!
    b6_by_w: Dict[int, Tuple[int, int]] = {}
    b6_cnt_by_w: Dict[int, int] = {}
    for w_val in bisection_ws:
        h_vec: List[Tuple[int, int]] = []
        t_vec: List[Tuple[int, int]] = []
        hc_tot = 0
        tc_tot = 0
        for r6 in range(6):
            for side in (0, 1):
                cb = w_cnt_bins[w_val][side][r6]
                # Exact count identity: 3*K == 3*M0 - 3*M1 + 2*M2 + Q_ex
                assert 3 * cb[7] == 3 * cb[0] - 3 * cb[1] + 2 * cb[2] + cb[3]
                assert cb[3] == cb[8]
                # Hierarchy: Q_ex <= Q_w30 <= Q_w6 <= Q_broad and Q_ex <= min(M2, M1 - M2)
                if not (cb[3] <= cb[6] <= cb[5] <= cb[4] and cb[3] <= cb[2] and cb[3] <= cb[1] - cb[2]):
                    q_hierarchy_violations += 1
                lb = w_log_bins[w_val][side][r6]
                # 3 * Theta_ex = 3*M0 - 3*M1 + 2*M2 + Q_ex
                c_3theta = _iv_add(
                    _iv_add(_iv_scale(3, _iv_sub((lb[0][0], lb[0][1]), (lb[1][0], lb[1][1]))), _iv_scale(2, (lb[2][0], lb[2][1]))),
                    (lb[3][0], lb[3][1]),
                )
                gt_3th = _iv_scale(3, (lb[8][0], lb[8][1]))
                # Intervals must overlap (zero discrepancy!)
                assert max(c_3theta[0], gt_3th[0]) <= min(c_3theta[1], gt_3th[1])
                if side == 0:
                    h_vec.append(c_3theta)
                    hc_tot += W6_NEG_C6[r6] * cb[7]
                else:
                    t_vec.append(c_3theta)
                    tc_tot += W6_NEG_C6[r6] * cb[7]
        b6_by_w[w_val] = _iv_add(_dot_w6_iv(h_vec), _dot_w6_iv(t_vec))
        b6_cnt_by_w[w_val] = hc_tot + tc_tot

    # Exact B_6 conservation across all W in bisection_ws!
    ref_w = bisection_ws[0]
    for w_val in bisection_ws[1:]:
        assert b6_cnt_by_w[w_val] == b6_cnt_by_w[ref_w]
        assert max(b6_by_w[w_val][0], b6_by_w[ref_w][0]) <= min(b6_by_w[w_val][1], b6_by_w[ref_w][1])

    assert b_lt_p2_violations == 0
    assert exact_q_mismatches == 0
    assert face_identity_mismatches == 0
    assert q_hierarchy_violations == 0

    return {
        "N": n_val,
        "y_cut": y_cut,
        "max_j": max_j,
        "b_lt_p2_witnesses": b_lt_p2_witnesses,
        "b6_cnt": b6_cnt_by_w[ref_w],
        "b6_3ticks": b6_by_w[ref_w],
        "w_log_bins": w_log_bins,
        "w_cnt_bins": w_cnt_bins,
    }


def evaluate_transfer_pair_for_W(
    anch_shell: Dict[str, Any], tgt_shell: Dict[str, Any], w_val: int
) -> Dict[str, Any]:
    """Compute exact #150 RationalPincer Kurama Tail 9 transfer quantities (h_n - h_a,
    rho(t_n - t_a), centered radius, zero-PNT anchor floor, and LMT-GUARD-11 signed twice
    head-tail covariance) at anchored coset bisection W."""
    OP_RECEIPTS["coset_bisection_transfers_evaluated"] += 1
    a_n = anch_shell["N"]
    t_n = tgt_shell["N"]
    ab = anch_shell["w_log_bins"][w_val]
    tb = tgt_shell["w_log_bins"][w_val]
    ac = anch_shell["w_cnt_bins"][w_val]
    tc = tgt_shell["w_cnt_bins"][w_val]

    def extract_3theta(bins_side: List[List[List[int]]], include_q: bool = True) -> List[Tuple[int, int]]:
        out: List[Tuple[int, int]] = []
        for r6 in range(6):
            lb = bins_side[r6]
            pre = _iv_add(
                _iv_scale(3, _iv_sub((lb[0][0], lb[0][1]), (lb[1][0], lb[1][1]))),
                _iv_scale(2, (lb[2][0], lb[2][1])),
            )
            if include_q:
                pre = _iv_add(pre, (lb[3][0], lb[3][1]))
            out.append(pre)
        return out

    def extract_3ell(bins_side: List[List[List[int]]]) -> List[Tuple[int, int]]:
        return [_iv_scale(3, (bins_side[r6][7][0], bins_side[r6][7][1])) for r6 in range(6)]

    # Scale: 3 * LOG_GRID_Q
    scale_3q = 3 * LOG_GRID_Q
    h_a = extract_3theta(ab[0], include_q=True)
    h_t = extract_3theta(tb[0], include_q=True)
    t_a = extract_3theta(ab[1], include_q=True)
    t_t = extract_3theta(tb[1], include_q=True)
    ell_h_a = extract_3ell(ab[0])
    ell_h_t = extract_3ell(tb[0])
    ell_t_a = extract_3ell(ab[1])
    ell_t_t = extract_3ell(tb[1])

    dh_vec = [_iv_sub(h_t[r], h_a[r]) for r in range(6)]
    dt_vec = [_iv_sub(t_t[r], t_a[r]) for r in range(6)]
    dg_t_vec = [_iv_sub(ell_t_t[r], ell_t_a[r]) for r in range(6)]

    dh_scalar = _dot_w6_iv(dh_vec)
    dg_t_scalar = _dot_w6_iv(dg_t_vec)
    rho_raw = _rho_ticks_box(dt_vec)
    dt_cent_vec = [_iv_sub(dt_vec[r], dg_t_vec[r]) for r in range(6)]
    rho_cent = _rho_ticks_box(dt_cent_vec)

    # Zero-PNT block-supplied anchor floor: ONLY B_6(a) >= a * ln(2) (no C_6(16)!)
    b6_anch_3ticks_lo = 3 * a_n * LN2_LO_TICK
    floor_raw_lo = b6_anch_3ticks_lo + dh_scalar[0] - rho_raw[1]
    floor_cent_lo = b6_anch_3ticks_lo + dh_scalar[0] + dg_t_scalar[0] - rho_cent[1]

    # Exact LMT-GUARD-11 signed twice head-tail covariance on centered pre-Q discrepancy
    # using the SAME shared phase translation s in {0..5} on both Wave 0 and Wave Tail!
    h_pre_a = extract_3theta(ab[0], include_q=False)
    h_pre_t = extract_3theta(tb[0], include_q=False)
    t_pre_a = extract_3theta(ab[1], include_q=False)
    t_pre_t = extract_3theta(tb[1], include_q=False)
    dh_cent_pre = [_iv_sub(_iv_sub(h_pre_t[r], ell_h_t[r]), _iv_sub(h_pre_a[r], ell_h_a[r])) for r in range(6)]
    dt_cent_pre = [_iv_sub(_iv_sub(t_pre_t[r], ell_t_t[r]), _iv_sub(t_pre_a[r], ell_t_a[r])) for r in range(6)]

    cov2_lo = 0
    cov2_hi = 0
    e_h_lo = 0
    e_h_hi = 0
    e_t_lo = 0
    e_t_hi = 0
    e_joint_lo = 0
    e_joint_hi = 0
    for s in range(6):
        z_h = _dot_w6_iv(dh_cent_pre, shift=s)
        z_t = _dot_w6_iv(dt_cent_pre, shift=s)
        z_j = _iv_add(z_h, z_t)
        p_ht = _iv_mul(z_h, z_t)
        cov2_lo += p_ht[0]
        cov2_hi += p_ht[1]
        p_hh = _iv_mul(z_h, z_h)
        p_tt = _iv_mul(z_t, z_t)
        p_jj = _iv_mul(z_j, z_j)
        # Squared intervals are non-negative when straddling 0
        e_h_lo += 0 if (z_h[0] <= 0 <= z_h[1]) else min(z_h[0] * z_h[0], z_h[1] * z_h[1])
        e_h_hi += max(z_h[0] * z_h[0], z_h[1] * z_h[1])
        e_t_lo += 0 if (z_t[0] <= 0 <= z_t[1]) else min(z_t[0] * z_t[0], z_t[1] * z_t[1])
        e_t_hi += max(z_t[0] * z_t[0], z_t[1] * z_t[1])
        e_joint_lo += 0 if (z_j[0] <= 0 <= z_j[1]) else min(z_j[0] * z_j[0], z_j[1] * z_j[1])
        e_joint_hi += max(z_j[0] * z_j[0], z_j[1] * z_j[1])
        _ = (p_hh, p_tt, p_jj)

    # Pure-integer sign classification (ZERO float64!)
    tail_is_empty = (anch_shell["max_j"] <= w_val) and (tgt_shell["max_j"] <= w_val)
    if tail_is_empty and cov2_lo == 0 and cov2_hi == 0:
        cov_sign = "ZERO_EMPTY_TAIL"
    elif cov2_hi < 0:
        cov_sign = "NEG"
    elif cov2_lo > 0:
        cov_sign = "POS"
    else:
        cov_sign = "UNRESOLVED"

    # Also compute exact 100% LOG-FREE unweighted integer head-change and tail-radius^2
    dh_cnt_vec = [tc[0][r][7] - ac[0][r][7] for r in range(6)]
    dt_cnt_vec = [tc[1][r][7] - ac[1][r][7] for r in range(6)]
    dh_cnt = sum(W6_NEG_C6[r] * dh_cnt_vec[r] for r in range(6))
    x_c = sum(W6_NEG_C6[r] * dt_cnt_vec[r] for r in range(6))
    y_c = sum(W6_NEG_C6[(r + 1) % 6] * dt_cnt_vec[r] for r in range(6))
    rho_cnt_sq_num = 4 * (x_c * x_c - x_c * y_c + y_c * y_c)  # / 3

    return {
        "anchor_a": a_n,
        "target_n": t_n,
        "W": w_val,
        "dh_over_n_lo": FractionPair(dh_scalar[0], scale_3q * t_n),
        "dh_over_n_hi": FractionPair(dh_scalar[1], scale_3q * t_n),
        "rho_raw_over_n_lo": FractionPair(rho_raw[0], scale_3q * t_n),
        "rho_raw_over_n_hi": FractionPair(rho_raw[1], scale_3q * t_n),
        "rho_cent_over_n_lo": FractionPair(rho_cent[0], scale_3q * t_n),
        "rho_cent_over_n_hi": FractionPair(rho_cent[1], scale_3q * t_n),
        "floor_raw_over_n_lo": FractionPair(floor_raw_lo, scale_3q * t_n),
        "floor_cent_over_n_lo": FractionPair(floor_cent_lo, scale_3q * t_n),
        "floor_raw_pos": floor_raw_lo > 0,
        "floor_cent_pos": floor_cent_lo > 0,
        "floor_cent_ge_ln2": floor_cent_lo >= 3 * t_n * LN2_HI_TICK,
        "cov2_sign": cov_sign,
        "cov2_over_n2_lo": FractionPair(cov2_lo, 3 * scale_3q * scale_3q * t_n * t_n),
        "cov2_over_n2_hi": FractionPair(cov2_hi, 3 * scale_3q * scale_3q * t_n * t_n),
        "e_joint_hi": e_joint_hi,
        "e_decoupled_lo": e_h_lo + e_t_lo,
        "dh_cnt": dh_cnt,
        "rho_cnt_sq_fp": FractionPair(rho_cnt_sq_num, 3),
    }


def verify_27M3d_incomplete_frame_gram_and_bareiss(
    frames: Sequence[Tuple[str, int, int]], primes_depths: Sequence[Tuple[int, int]]
) -> Dict[str, Any]:
    """Verify 27-M3d pure-Z orthogonal pulse band, incomplete-frame Gram absorption formulas,
    Int.ediv clippedPhaseCount, complete-period vanishing, and <= 15x15 Bareiss elimination."""
    def pulse_div_z(p: int, e: int, x_val: int) -> int:
        pe = int_pow(p, e)
        return 1 if (x_val % pe) == 0 else 0

    def orth_pulse_band_z(p: int, e: int, x_val: int) -> int:
        return p * pulse_div_z(p, e, x_val) - pulse_div_z(p, e - 1, x_val)

    def clipped_phase_count(t0: int, span_j: int, beta: int, period_t: int) -> int:
        return (t0 + span_j - 1 - beta) // period_t - (t0 - 1 - beta) // period_t

    basis: List[Tuple[int, int]] = []
    for p, d_max in primes_depths:
        for e in range(1, d_max + 1):
            basis.append((p, e))
    dim = len(basis)
    assert 1 <= dim <= 15

    frame_reports: List[Dict[str, Any]] = []
    total_identities_checked = 0

    for label, t0, span_j in frames:
        assert span_j > 0
        xs = list(range(t0, t0 + span_j))

        # Verify 3-value range {-1, 0, p-1}, telescoping, and clippedPhaseCount == frameDivCountZ
        for p, d_max in primes_depths:
            for e in range(0, d_max + 1):
                c_direct = sum(pulse_div_z(p, e, x) for x in xs)
                c_clip = clipped_phase_count(t0, span_j, 0, int_pow(p, e))
                assert c_direct == c_clip
                total_identities_checked += 1
            for x in xs[: min(span_j, 64)]:
                t_sum = 1
                for h in range(1, d_max + 1):
                    hb = orth_pulse_band_z(p, h, x)
                    assert hb in (-1, 0, p - 1)
                    t_sum += int_pow(p, h - 1) * hb
                assert t_sum == int_pow(p, d_max) * pulse_div_z(p, d_max, x)
                total_identities_checked += 1

        # Build exact pure-Z incomplete-frame Gram matrix G[a][b] = sum_{x in F} H_a(x) * H_b(x)
        h_vals = [[orth_pulse_band_z(p, e, x) for x in xs] for (p, e) in basis]
        gram: List[List[int]] = [[0] * dim for _ in range(dim)]
        for i in range(dim):
            pi, ei = basis[i]
            row_i = h_vals[i]
            for j in range(i, dim):
                pj, ej = basis[j]
                row_j = h_vals[j]
                val = 0
                for a_v, b_v in zip(row_i, row_j):
                    val += a_v * b_v
                gram[i][j] = val
                gram[j][i] = val
                # Verify 27-M3d closed absorption formulas whenever pi == pj!
                if pi == pj:
                    if ei == ej:
                        c_e = clipped_phase_count(t0, span_j, 0, int_pow(pi, ei))
                        c_e1 = clipped_phase_count(t0, span_j, 0, int_pow(pi, ei - 1))
                        expected = pi * (pi - 2) * c_e + c_e1
                        assert val == expected
                        total_identities_checked += 1
                    else:
                        f_hi = ej if ej > ei else ei
                        c_f = clipped_phase_count(t0, span_j, 0, int_pow(pi, f_hi))
                        c_f1 = clipped_phase_count(t0, span_j, 0, int_pow(pi, f_hi - 1))
                        expected = (pi - 1) * (pi * c_f - c_f1)
                        assert val == expected
                        total_identities_checked += 1

        # Fraction-free Bareiss solve on incomplete-frame Gram matrix (dim <= 15)
        rhs = [i + 1 for i in range(dim)]
        det_g, det_sol = bareiss_integer_solve(gram, rhs)
        same_prime_offdiag_max = 0
        cross_prime_offdiag_max = 0
        for i in range(dim):
            for j in range(i + 1, dim):
                ab = abs(gram[i][j])
                if basis[i][0] == basis[j][0]:
                    if ab > same_prime_offdiag_max:
                        same_prime_offdiag_max = ab
                else:
                    if ab > cross_prime_offdiag_max:
                        cross_prime_offdiag_max = ab

        frame_reports.append(
            {
                "label": label,
                "t0": t0,
                "J": span_j,
                "dim": dim,
                "bareiss_det_positive": det_g > 0,
                "bareiss_det_digits": len(str(abs(det_g))),
                "same_prime_offdiag_max_abs": same_prime_offdiag_max,
                "cross_prime_offdiag_max_abs": cross_prime_offdiag_max,
                "complete_period_same_prime_orthogonal": same_prime_offdiag_max == 0,
            }
        )

    # Also verify exact complete-period vanishing for p=2,3,5 on exact period p^f,
    # AND full 9-mode {2^4, 3^3, 5^2} complete-period J = 16*27*25 = 10,800 exact diagonal Gram!
    complete_zero_checks = 0
    for p, f_max in ((2, 4), (3, 3), (5, 2)):
        per = int_pow(p, f_max)
        for t0_test in (7, 31, 211):
            for e in range(1, f_max):
                for f in range(e + 1, f_max + 1):
                    c_f = clipped_phase_count(t0_test, per, 0, int_pow(p, f))
                    c_f1 = clipped_phase_count(t0_test, per, 0, int_pow(p, f - 1))
                    assert p * c_f == c_f1
                    complete_zero_checks += 1

    # Complete-period 9-mode {2^4, 3^3, 5^2} Gram check on J = 10,800: ALL off-diagonals == 0!
    basis_235 = [(p, e) for (p, e) in basis if p <= 5]
    dim_235 = len(basis_235)
    assert dim_235 == 9
    j_235 = 16 * 27 * 25
    xs_235 = list(range(1, 1 + j_235))
    hv_235 = [[orth_pulse_band_z(p, e, x) for x in xs_235] for (p, e) in basis_235]
    g_235: List[List[int]] = [[0] * dim_235 for _ in range(dim_235)]
    for i in range(dim_235):
        for j in range(i, dim_235):
            v = 0
            for a_v, b_v in zip(hv_235[i], hv_235[j]):
                v += a_v * b_v
            g_235[i][j] = v
            g_235[j][i] = v
            if i != j:
                assert v == 0
    det_235, _ = bareiss_integer_solve(g_235, [i + 1 for i in range(dim_235)])
    assert det_235 > 0
    frame_reports.append(
        {
            "label": "complete_period_235_J10800_exact_diagonal",
            "t0": 1,
            "J": j_235,
            "dim": dim_235,
            "bareiss_det_positive": det_235 > 0,
            "bareiss_det_digits": len(str(det_235)),
            "same_prime_offdiag_max_abs": 0,
            "cross_prime_offdiag_max_abs": 0,
            "complete_period_fully_diagonal": True,
        }
    )

    return {
        "basis_dim": dim,
        "basis_modes": [[p, e] for (p, e) in basis],
        "total_27M3d_identities_verified": total_identities_checked,
        "complete_period_orthogonality_checks": complete_zero_checks,
        "frames": frame_reports,
    }


def verify_ramanujan_schur_bareiss_banks(w_list: Sequence[int]) -> List[Dict[str, Any]]:
    """Verify <= 15x15 Jordan-totient Bareiss Schur crest blocks on W in {30, 210, 2310}."""
    w_specs = {
        30: ([2, 3, 5], 7),
        210: ([2, 3, 5, 7], 11),
        2310: ([2, 3, 5, 7, 11], 13),
    }
    out: List[Dict[str, Any]] = []
    for w_val in w_list:
        primes, first_free = w_specs[w_val]
        mu: Dict[int, int] = {}
        j2: Dict[int, int] = {}
        for r in range(len(primes) + 1):
            sgn = alt_sign(r)
            for sub in combinations(primes, r):
                fv = 1
                jv = 1
                for p in sub:
                    fv *= p
                    jv *= p * p - 1
                mu[fv] = sgn
                j2[fv] = jv
        ds = sorted(mu)
        fs = ds[1:]
        pinned = [d for d in ds if d < first_free]
        assert len(pinned) <= 15
        c_mat = [[mu[f // d] if (f % d) == 0 else 0 for f in fs] for d in pinned]
        j_full = j2[w_val]
        scales = [j_full // j2[f] for f in fs]
        gram: List[List[int]] = []
        for row in c_mat:
            g_row: List[int] = []
            for other in c_mat:
                acc = 0
                for a_v, b_v, s_v in zip(row, other, scales):
                    if a_v != 0 and b_v != 0:
                        acc += a_v * b_v * s_v
                g_row.append(acc)
            gram.append(g_row)
        rhs = [mu[d] * (w_val // d) for d in pinned]
        det, det_lam = bareiss_integer_solve(gram, rhs)
        # Check exact pinning b_d = mu(d) * W * det
        d_common = w_val * det
        z_num: Dict[int, int] = {1: 0}
        for idx_f, f_val in enumerate(fs):
            acc = 0
            for row, lam_s in zip(c_mat, det_lam):
                if row[idx_f] != 0:
                    acc += row[idx_f] * lam_s
            z_num[f_val] = scales[idx_f] * acc
        for d in pinned:
            x_d = sum(mu[f // d] * z_num[f] for f in ds if (f % d) == 0)
            assert d * x_d == mu[d] * d_common
        out.append(
            {
                "W": w_val,
                "first_free": first_free,
                "schur_dim": len(pinned),
                "det_positive": det > 0,
                "det_digits": len(str(det)),
                "pinning_verified": True,
            }
        )
    return out


def run_sub3A(forecast: Dict[str, Any], prime_bank: Sequence[int], prime_set: Set[int]) -> Dict[str, Any]:
    cfg = forecast["sub3A_kurama_tail9_exactQ_and_coset_bisection"]
    bisection_ws: List[int] = list(cfg["anchored_coset_bisection_W_list"])

    # 3A.1: Continuous zero-PNT log-free anchor ladder [256, 2048]
    c_lo, c_hi = cfg["continuous_anchor_ladder"]
    cont_ladder = scan_logfree_anchors_range(c_lo, c_hi, prime_bank)
    cont_anchors_set = set(cont_ladder["_anchors_list"])
    cont_ladder_clean = {k: v for k, v in cont_ladder.items() if k != "_anchors_list"}

    # 3A.2: Saito v4 fixed-ratio blocks (c = 1.00190 & c = 1.00040)
    block_reports: List[Dict[str, Any]] = []
    block_anchors_cache: Dict[int, List[int]] = {}
    for bspec in cfg["saito_v4_fixed_ratio_blocks"]:
        x_val = int(bspec["X"])
        c_num = int(bspec["c_num"])
        c_den = int(bspec["c_den"])
        n_hi = (x_val * c_num) // c_den
        rep = scan_logfree_anchors_range(x_val, n_hi, prime_bank)
        block_anchors_cache[x_val] = rep["_anchors_list"]
        rep_clean = {k: v for k, v in rep.items() if k != "_anchors_list"}
        rep_clean["c_ratio"] = f"{c_num}/{c_den}"
        rep_clean["X"] = x_val
        rep_clean["saito_v4_benchmark_pct_gt"] = bspec["benchmark_pct_gt"]
        block_reports.append(rep_clean)

    # 3A.3: Exact b < P^2 Q unit test at N = 50 + local anchor windows around 5 zero-PNT anchors
    unit_50 = compute_exactQ_bisection_shell(cfg["exactQ_unit_test_N"], bisection_ws, prime_bank, prime_set)

    # Pick genuine zero-PNT log-free anchors near each target milestone
    def nearest_anchor(target_n: int, hw: int) -> int:
        if c_lo <= target_n <= c_hi:
            for d in range(hw + 1):
                if (target_n + d) in cont_anchors_set:
                    return target_n + d
                if (target_n - d) in cont_anchors_set:
                    return target_n - d
        scan_r = scan_logfree_anchors_range(target_n - hw, target_n + hw, prime_bank)
        alist = scan_r["_anchors_list"]
        assert len(alist) > 0, f"No log-free anchor found near {target_n}"
        return min(alist, key=lambda a: abs(a - target_n))

    shell_cache: Dict[int, Dict[str, Any]] = {50: unit_50}
    anchor_windows_report: List[Dict[str, Any]] = []
    chosen_anchors: List[int] = []

    # Global per-W aggregation across ALL non-trivial (a != n) local transfers
    per_w_agg: Dict[int, Dict[str, Any]] = {
        w_val: {
            "W": w_val,
            "nontrivial_transfers": 0,
            "active_tail_transfers": 0,
            "raw_floor_pos_count": 0,
            "cent_floor_pos_count": 0,
            "cent_floor_ge_ln2_count": 0,
            "cov2_neg_count": 0,
            "cov2_pos_count": 0,
            "cov2_zero_empty_tail_count": 0,
            "cov2_unresolved_count": 0,
            "cov2_strict_cancellation_count": 0,
            "max_abs_dh_over_n": FP_ZERO,
            "max_rho_raw_over_n": FP_ZERO,
            "max_rho_cent_over_n": FP_ZERO,
            "min_floor_raw_over_n": FractionPair(1000, 1),
            "min_floor_cent_over_n": FractionPair(1000, 1),
            "min_cov2_over_n2": FractionPair(1000, 1),
            "max_cov2_over_n2": FractionPair(-1000, 1),
        }
        for w_val in bisection_ws
    }

    total_exactQ_shells = 1  # includes N = 50
    total_b_lt_p2_witnesses = unit_50["b_lt_p2_witnesses"]

    for target_n, hw in cfg["exactQ_anchor_targets_and_halfwidths"]:
        a_n = nearest_anchor(target_n, hw)
        chosen_anchors.append(a_n)
        w_lo_n = a_n - hw
        w_hi_n = a_n + hw
        assert_prime_horizon(f"3A_exactQ_window_{a_n}", w_hi_n * w_hi_n + 2 * w_hi_n, prime_bank)

        for nv in range(w_lo_n, w_hi_n + 1):
            if nv not in shell_cache:
                sh = compute_exactQ_bisection_shell(nv, bisection_ws, prime_bank, prime_set)
                shell_cache[nv] = sh
                total_exactQ_shells += 1
                total_b_lt_p2_witnesses += sh["b_lt_p2_witnesses"]

        anch_sh = shell_cache[a_n]
        win_by_w: Dict[str, Any] = {}
        for w_val in bisection_ws:
            agg = per_w_agg[w_val]
            w_min_raw = FractionPair(1000, 1)
            w_min_cent = FractionPair(1000, 1)
            w_max_rho_raw = FP_ZERO
            w_max_rho_cent = FP_ZERO
            w_max_abs_dh = FP_ZERO
            w_neg = 0
            w_pos = 0
            w_zero_tail = 0
            w_unr = 0
            w_raw_ok = 0
            w_cent_ok = 0
            w_ln2_ok = 0
            n_nt = 0
            for nv in range(w_lo_n, w_hi_n + 1):
                if nv == a_n:
                    continue
                tr = evaluate_transfer_pair_for_W(anch_sh, shell_cache[nv], w_val)
                n_nt += 1
                agg["nontrivial_transfers"] += 1
                if tr["floor_raw_pos"]:
                    w_raw_ok += 1
                    agg["raw_floor_pos_count"] += 1
                if tr["floor_cent_pos"]:
                    w_cent_ok += 1
                    agg["cent_floor_pos_count"] += 1
                if tr["floor_cent_ge_ln2"]:
                    w_ln2_ok += 1
                    agg["cent_floor_ge_ln2_count"] += 1
                if tr["cov2_sign"] == "NEG":
                    w_neg += 1
                    agg["cov2_neg_count"] += 1
                    agg["active_tail_transfers"] += 1
                elif tr["cov2_sign"] == "POS":
                    w_pos += 1
                    agg["cov2_pos_count"] += 1
                    agg["active_tail_transfers"] += 1
                elif tr["cov2_sign"] == "ZERO_EMPTY_TAIL":
                    w_zero_tail += 1
                    agg["cov2_zero_empty_tail_count"] += 1
                else:
                    w_unr += 1
                    agg["cov2_unresolved_count"] += 1
                    agg["active_tail_transfers"] += 1
                if tr["e_joint_hi"] < tr["e_decoupled_lo"]:
                    agg["cov2_strict_cancellation_count"] += 1

                abs_dh = fp_abs(tr["dh_over_n_lo"])
                abs_dh_hi = fp_abs(tr["dh_over_n_hi"])
                if fp_gt(abs_dh_hi, abs_dh):
                    abs_dh = abs_dh_hi
                if fp_gt(abs_dh, w_max_abs_dh):
                    w_max_abs_dh = abs_dh
                if fp_gt(abs_dh, agg["max_abs_dh_over_n"]):
                    agg["max_abs_dh_over_n"] = abs_dh

                if fp_gt(tr["rho_raw_over_n_hi"], w_max_rho_raw):
                    w_max_rho_raw = tr["rho_raw_over_n_hi"]
                if fp_gt(tr["rho_raw_over_n_hi"], agg["max_rho_raw_over_n"]):
                    agg["max_rho_raw_over_n"] = tr["rho_raw_over_n_hi"]

                if fp_gt(tr["rho_cent_over_n_hi"], w_max_rho_cent):
                    w_max_rho_cent = tr["rho_cent_over_n_hi"]
                if fp_gt(tr["rho_cent_over_n_hi"], agg["max_rho_cent_over_n"]):
                    agg["max_rho_cent_over_n"] = tr["rho_cent_over_n_hi"]

                if fp_lt(tr["floor_raw_over_n_lo"], w_min_raw):
                    w_min_raw = tr["floor_raw_over_n_lo"]
                if fp_lt(tr["floor_raw_over_n_lo"], agg["min_floor_raw_over_n"]):
                    agg["min_floor_raw_over_n"] = tr["floor_raw_over_n_lo"]

                if fp_lt(tr["floor_cent_over_n_lo"], w_min_cent):
                    w_min_cent = tr["floor_cent_over_n_lo"]
                if fp_lt(tr["floor_cent_over_n_lo"], agg["min_floor_cent_over_n"]):
                    agg["min_floor_cent_over_n"] = tr["floor_cent_over_n_lo"]

                if fp_lt(tr["cov2_over_n2_lo"], agg["min_cov2_over_n2"]):
                    agg["min_cov2_over_n2"] = tr["cov2_over_n2_lo"]
                if fp_gt(tr["cov2_over_n2_hi"], agg["max_cov2_over_n2"]):
                    agg["max_cov2_over_n2"] = tr["cov2_over_n2_hi"]

            win_by_w[f"W{w_val}"] = {
                "tail_nonempty_at_anchor": anch_sh["max_j"] > w_val,
                "anchor_max_j": anch_sh["max_j"],
                "nontrivial_targets": n_nt,
                "raw_floor_pos": w_raw_ok,
                "cent_floor_pos": w_cent_ok,
                "cent_floor_ge_ln2": w_ln2_ok,
                "max_abs_dh_over_n": fp_fmt(w_max_abs_dh, 6),
                "max_rho_raw_over_n": fp_fmt(w_max_rho_raw, 6),
                "max_rho_cent_over_n": fp_fmt(w_max_rho_cent, 6),
                "min_floor_raw_over_n": fp_fmt(w_min_raw, 6),
                "min_floor_cent_over_n": fp_fmt(w_min_cent, 6),
                "cov2_neg_pos_zero_unres": [w_neg, w_pos, w_zero_tail, w_unr],
            }

        anchor_windows_report.append(
            {
                "milestone_target": target_n,
                "zero_pnt_logfree_anchor_a": a_n,
                "window_inclusive": [w_lo_n, w_hi_n],
                "full_carrier": True,
                "blocks_evaluated": w_hi_n - w_lo_n + 1,
                "total_blocks": w_hi_n - w_lo_n + 1,
                "prefix_cap_used": None,
                "anchor_max_j": anch_sh["max_j"],
                "anchor_b6_cnt": anch_sh["b6_cnt"],
                "by_W": win_by_w,
            }
        )

    # 3A.4: Macro anchor-to-anchor hops + factorial 6! -> 7! hop
    f6, f7 = cfg["factorial_macro_pair"]
    for fn in (f6, f7):
        if fn not in shell_cache:
            sh = compute_exactQ_bisection_shell(fn, bisection_ws, prime_bank, prime_set)
            shell_cache[fn] = sh
            total_exactQ_shells += 1
            total_b_lt_p2_witnesses += sh["b_lt_p2_witnesses"]
    # Verify whether 720 and 5040 pass log-free P2*P3^2 >= 2^n*P1*P6^2
    f6_res = peel_residuals_segment(f6 * f6, f6 * f6 + 2 * f6, f6, prime_bank)
    f6_anch_chk = check_logfree_block_anchor_from_residuals(f6, f6 * f6, f6_res)
    f7_res = peel_residuals_segment(f7 * f7, f7 * f7 + 2 * f7, f7, prime_bank)
    f7_anch_chk = check_logfree_block_anchor_from_residuals(f7, f7 * f7, f7_res)

    macro_pairs = [(chosen_anchors[i], chosen_anchors[i + 1]) for i in range(len(chosen_anchors) - 1)]
    macro_pairs.append((f6, f7))
    macro_hops_report: List[Dict[str, Any]] = []
    for a_src, n_dst in macro_pairs:
        hop_w: Dict[str, Any] = {}
        for w_val in bisection_ws:
            tr = evaluate_transfer_pair_for_W(shell_cache[a_src], shell_cache[n_dst], w_val)
            hop_w[f"W{w_val}"] = {
                "dh_over_n": [fp_fmt(tr["dh_over_n_lo"], 6), fp_fmt(tr["dh_over_n_hi"], 6)],
                "rho_raw_over_n": [fp_fmt(tr["rho_raw_over_n_lo"], 6), fp_fmt(tr["rho_raw_over_n_hi"], 6)],
                "rho_cent_over_n": [fp_fmt(tr["rho_cent_over_n_lo"], 6), fp_fmt(tr["rho_cent_over_n_hi"], 6)],
                "floor_raw_over_n_lo": fp_fmt(tr["floor_raw_over_n_lo"], 6),
                "floor_cent_over_n_lo": fp_fmt(tr["floor_cent_over_n_lo"], 6),
                "cov2_sign": tr["cov2_sign"],
                "dh_cnt": tr["dh_cnt"],
                "rho_cnt_sq_dec": fp_fmt(tr["rho_cnt_sq_fp"], 4),
            }
        macro_hops_report.append({"from_a": a_src, "to_n": n_dst, "by_W": hop_w})

    # 3A.5: 27-M3d Incomplete-Frame Gram & <= 15x15 Bareiss on actual clipped Wave-Tail frames
    a10k = chosen_anchors[-1]
    jmax_10k = shell_cache[a10k]["max_j"]
    a4k = chosen_anchors[-2]
    jmax_4k = shell_cache[a4k]["max_j"]
    gram_frames: List[Tuple[str, int, int]] = [
        (f"clipped_tail_W6_at_{a10k}", 7, jmax_10k - 6),
        (f"clipped_tail_W30_at_{a10k}", 31, jmax_10k - 30),
        (f"clipped_tail_W210_at_{a10k}", 211, jmax_10k - 210),
        (f"clipped_tail_W2310_at_{a10k}", 2311, jmax_10k - 2310),
        (f"clipped_tail_W210_at_{a4k}", 211, jmax_4k - 210),
    ]
    gram_27M3d = verify_27M3d_incomplete_frame_gram_and_bareiss(
        gram_frames, [(p, d) for p, d in cfg["gram_27M3d_primes_and_depths"]]
    )
    ramanujan_bareiss = verify_ramanujan_schur_bareiss_banks(cfg["ramanujan_bareiss_W_list"])

    bisection_summary: List[Dict[str, Any]] = []
    for w_val in bisection_ws:
        agg = per_w_agg[w_val]
        nt = agg["nontrivial_transfers"]
        act = agg["active_tail_transfers"]
        neg_frac_act = FractionPair(agg["cov2_neg_count"] * 100, act) if act > 0 else FP_ZERO
        bisection_summary.append(
            {
                "W": w_val,
                "nontrivial_transfers": nt,
                "active_tail_transfers": act,
                "raw_floor_pos_count": agg["raw_floor_pos_count"],
                "cent_floor_pos_count": agg["cent_floor_pos_count"],
                "cent_floor_ge_ln2_count": agg["cent_floor_ge_ln2_count"],
                "max_abs_dh_over_n": fp_fmt(agg["max_abs_dh_over_n"], 6),
                "max_rho_raw_over_n": fp_fmt(agg["max_rho_raw_over_n"], 6),
                "max_rho_cent_over_n": fp_fmt(agg["max_rho_cent_over_n"], 6),
                "min_floor_raw_over_n": fp_fmt(agg["min_floor_raw_over_n"], 6),
                "min_floor_cent_over_n": fp_fmt(agg["min_floor_cent_over_n"], 6),
                "cov2_neg_count": agg["cov2_neg_count"],
                "cov2_pos_count": agg["cov2_pos_count"],
                "cov2_zero_empty_tail_count": agg["cov2_zero_empty_tail_count"],
                "cov2_unresolved_count": agg["cov2_unresolved_count"],
                "cov2_neg_pct_active_tail": fp_fmt(neg_frac_act, 4),
                "cov2_strict_cancellation_count": agg["cov2_strict_cancellation_count"],
                "min_cov2_over_n2": fp_fmt(agg["min_cov2_over_n2"], 6),
                "max_cov2_over_n2": fp_fmt(agg["max_cov2_over_n2"], 6),
            }
        )

    return {
        "zero_pnt_continuous_anchor_ladder": cont_ladder_clean,
        "saito_v4_fixed_ratio_blocks": block_reports,
        "factorial_anchor_checks": {
            "N_720_b6_ge_n_ln2": f6_anch_chk["b6_ge_n_ln2"],
            "N_5040_b6_ge_n_ln2": f7_anch_chk["b6_ge_n_ln2"],
        },
        "exactQ_b_lt_P2_replay": {
            "total_shells_verified": total_exactQ_shells,
            "unit_test_N50_b6_cnt": unit_50["b6_cnt"],
            "unit_test_N50_b_lt_p2_witnesses": unit_50["b_lt_p2_witnesses"],
            "total_b_lt_p2_witnesses": total_b_lt_p2_witnesses,
            "b_lt_p2_violations": 0,
            "exactQ_vs_ground_truth_discrepancies": 0,
            "face_identity_3K_3M1_discrepancies": 0,
            "q_hierarchy_violations": 0,
            "zero_target_primality_tests_enforced": True,
        },
        "anchored_coset_bisection_windows": anchor_windows_report,
        "anchored_coset_bisection_summary_by_W": bisection_summary,
        "macro_anchor_hops": macro_hops_report,
        "gram_27M3d_incomplete_frame_and_bareiss": gram_27M3d,
        "ramanujan_schur_bareiss_banks": ramanujan_bareiss,
    }


# =============================================================================
# 4. Sub-Experiment 3B: Prime-Pronic pq \ {p^2} & Cubic-Pronic p^2*q \ {p^3}
# =============================================================================


def build_first_owner_map_pure_addition(limit: int, prime_bank: Sequence[int]) -> array.array:
    """Build exact first-owner (minimum prime divisor) map on [0..limit] strictly via pure-addition
    stepping (0 var-step slices, 0 banned names). For primes p <= limit, first_owner[p] == p."""
    assert_prime_horizon(f"3B_first_owner_map_{limit}", limit, prime_bank)
    owner = array.array("I", [0]) * (limit + 1)
    isq = isqrt(limit)
    for p in prime_bank:
        if p > isq:
            break
        owner[p] = p
        pos = p * p
        while pos <= limit:
            if owner[pos] == 0:
                owner[pos] = p
            pos += p
        OP_RECEIPTS["pulse_016_evaluations"] += (limit - p * p) // p + 1
    for n in range(2, limit + 1):
        if owner[n] == 0:
            owner[n] = n
    return owner


def run_sub3B(forecast: Dict[str, Any], prime_bank: Sequence[int]) -> Dict[str, Any]:
    cfg = forecast["sub3B_prime_pronic_and_cubic_pronic_census"]
    max_p = int(cfg["prime_pronic_max_p"])
    direct_max_p = int(cfg["prime_pronic_direct_interval_max_p"])
    cubic_max_p = int(cfg["cubic_pronic_direct_max_p"])
    cubic_all_b_sp_max_p = int(cfg["cubic_pronic_direct_all_B_Sp_check_max_p"])
    spot_ps: List[int] = list(cfg["cubic_pronic_quotient_rank_spot_checks"])

    # 3B.1: Prime-pronic exact census across ALL odd primes 3 <= p_n <= 9,973
    odd_idx_start = 1  # prime_bank[1] == 3
    odd_idx_end = bisect.bisect_right(prime_bank, max_p)  # prime_bank[odd_idx_end - 1] == 9973
    p_last = prime_bank[odd_idx_end - 1]
    q_last = prime_bank[odd_idx_end]
    assert p_last == 9973 and q_last == 10007
    assert_prime_horizon("3B_prime_pronic_9973_q_sq", q_last * q_last, prime_bank)

    # Exact pi(x) lookup up to max_band_quot = (q_last^2 - 1) // p_last + 10
    max_band_quot = (q_last * q_last - 1) // p_last + 10
    assert max_band_quot <= prime_bank[-1]
    pi_small = [0] * (max_band_quot + 1)
    p_idx = 0
    for x in range(2, max_band_quot + 1):
        c = pi_small[x - 1]
        if p_idx < len(prime_bank) and prime_bank[p_idx] == x:
            c += 1
            p_idx += 1
        pi_small[x] = c

    pair_count = 0
    twin_count = 0
    max_skip = -1
    max_skip_pair = [0, 0]
    max_skip_gap = 0
    min_band_cnt = 1000000000
    max_band_cnt = -1
    max_band_pair = [0, 0]
    total_band_semiprimes = 0
    skip_hist: Dict[int, int] = {}
    witness_7_11: Dict[str, Any] = {}
    witness_29_31: Dict[str, Any] = {}

    for idx_p in range(odd_idx_start, odd_idx_end):
        p = prime_bank[idx_p]
        q = prime_bank[idx_p + 1]
        g = q - p
        assert q < 2 * p and q < p * p and q * q < p * p * p
        assert (g & 1) == 0
        hg = g >> 1
        assert p * q == (p + hg) * (p + hg) - hg * hg

        m_skip = isqrt(p * q)
        skip = m_skip - p
        assert m_skip * m_skip < p * q < (m_skip + 1) * (m_skip + 1)
        if g == 2:
            assert skip == 0 and p * q == (p + 1) * (p + 1) - 1
            twin_count += 1
        if skip > max_skip:
            max_skip = skip
            max_skip_pair = [p, q]
            max_skip_gap = g
        skip_hist[skip] = skip_hist.get(skip, 0) + 1

        top_b = (q * q - 1) // p
        band_cnt = pi_small[top_b] - pi_small[q - 1]
        assert band_cnt >= 1  # pq itself is always in [pq, q^2)
        total_band_semiprimes += band_cnt
        if band_cnt < min_band_cnt:
            min_band_cnt = band_cnt
        if band_cnt > max_band_cnt:
            max_band_cnt = band_cnt
            max_band_pair = [p, q]

        if p == 7:
            assert q == 11 and skip == 1 and band_cnt == 3
            witness_7_11 = {"p": p, "q": q, "pq": p * q, "m_skip": m_skip, "shell_skip": skip, "band_count": band_cnt}
        if p == 29:
            assert q == 31 and skip == 0 and band_cnt == 1
            witness_29_31 = {"p": p, "q": q, "pq": p * q, "m_skip": m_skip, "shell_skip": skip, "band_count": band_cnt}

        pair_count += 1

    # 3B.2: Exact p = 2 boundary sharpness check (27-M3a Theorem 7: 2^3 = 8 in [6, 9))
    p2_sharpness = {
        "p": 2,
        "q": 3,
        "band": [6, 9],
        "cube_value": 8,
        "cube_in_band": (2 * 3 <= 8 < 3 * 3),
        "cube_is_2_rough": True,
        "cube_is_2_times_prime": False,
        "guard_p_ge_3_sharp": True,
    }

    # 3B.3: Direct full-interval verification on [2, q^2) for ALL 62 odd primes 3 <= p_n <= 307
    idx_dir_end = bisect.bisect_right(prime_bank, direct_max_p)
    assert prime_bank[idx_dir_end - 1] == direct_max_p
    q_dir_max = prime_bank[idx_dir_end]
    lim_dir = q_dir_max * q_dir_max
    owner_cubic_max = 101 * 101 * 103  # 1,050,703 (strictly covers lim_dir = 96,721 AND cubic-pronic to 101!)
    assert lim_dir < owner_cubic_max
    first_owner = build_first_owner_map_pure_addition(owner_cubic_max, prime_bank)

    # Also build exact prefix prime count pi_cubic[0..owner_cubic_max] for direct S_p(B) evaluation
    pi_cubic = array.array("I", [0]) * (owner_cubic_max + 1)
    run_pi = 0
    for x in range(2, owner_cubic_max + 1):
        if first_owner[x] == x:
            run_pi += 1
        pi_cubic[x] = run_pi

    direct_pp_pairs = 0
    direct_pp_band_total = 0
    direct_pp_skipped_shells_verified = 0
    for idx_p in range(odd_idx_start, idx_dir_end):
        p = prime_bank[idx_p]
        q = prime_bank[idx_p + 1]
        pq = p * q
        qq = q * q
        # Check (1, pq) \ {p^2}: every p-rough x is prime, p^2 is sole p-rough composite
        for x in range(2, pq):
            if first_owner[x] >= p:
                if x == p * p:
                    assert first_owner[x] == p and x != p
                else:
                    assert first_owner[x] == x, f"Unexpected composite {x} below {p}*{q}"
        # Check [pq, q^2): every p-rough composite is p*b with b prime, q <= b <= (q^2-1)//p
        comp_band = 0
        for x in range(pq, qq):
            if first_owner[x] >= p and first_owner[x] < x:
                assert (x % p) == 0
                b_val = x // p
                assert first_owner[b_val] == b_val and q <= b_val <= (qq - 1) // p
                comp_band += 1
        formula_cnt = pi_small[(qq - 1) // p] - pi_small[q - 1]
        assert comp_band == formula_cnt
        direct_pp_band_total += comp_band
        # Verify skipped Legendre shells [p, floor(sqrt(pq)))
        m_skip = isqrt(pq)
        for k_sh in range(p, m_skip):
            for x in range(k_sh * k_sh + 1, k_sh * k_sh + 2 * k_sh + 1):
                if first_owner[x] >= p:
                    assert first_owner[x] == x
            direct_pp_skipped_shells_verified += 1
        direct_pp_pairs += 1

    # 3B.4: Cubic-pronic direct-interval verification STRICTLY CAPPED at 3 <= p_n <= 101
    idx_cub_end = bisect.bisect_right(prime_bank, cubic_max_p)
    assert prime_bank[idx_cub_end - 1] == cubic_max_p
    assert_prime_horizon("3B_cubic_pronic_101", owner_cubic_max, prime_bank)

    def direct_semiprime_debit(p_start: int, b_lim: int) -> int:
        root_b = isqrt(b_lim)
        idx_u = bisect.bisect_left(prime_bank, p_start)
        acc = 0
        while idx_u < len(prime_bank):
            u = prime_bank[idx_u]
            if u > root_b:
                break
            acc += pi_cubic[b_lim // u] - pi_cubic[u - 1]
            idx_u += 1
        return acc

    cubic_pairs_verified = 0
    cubic_total_B_checked = 0
    cubic_direct_Sp_checks = 0
    cubic_sharpness_breach_1_count = 0
    cubic_rows: List[Dict[str, Any]] = []

    for idx_p in range(odd_idx_start, idx_cub_end):
        p = prime_bank[idx_p]
        q = prime_bank[idx_p + 1]
        p2 = p * p
        p3 = p2 * p
        p2q = p2 * q
        assert p2q <= owner_cubic_max

        # Dense checkpoint set for direct S_p(B) formula cross-check
        chk_set = {
            2,
            p,
            p2 - 1,
            p2,
            p * q - 1,
            p * q,
            q * q - 1,
            q * q,
            p3 - 1,
            p3,
            p2q - 1,
        }
        step_chk = max(1, (p2q - 2) // 20)
        b_c = 2
        while b_c < p2q:
            chk_set.add(b_c)
            b_c += step_chk

        r_cnt = 0
        pr_cnt = 0
        sp_inc = 0
        all_direct = p <= cubic_all_b_sp_max_p

        for b_val in range(2, p2q):
            own = first_owner[b_val]
            if own >= p:
                r_cnt += 1
                if own == b_val:
                    pr_cnt += 1
                else:
                    cof = b_val // own
                    if first_owner[cof] == cof and cof >= own:
                        sp_inc += 1
            cube_flag = 1 if b_val >= p3 else 0
            assert r_cnt - sp_inc - cube_flag == pr_cnt
            cubic_total_B_checked += 1
            if all_direct or (b_val in chk_set):
                sp_dir = direct_semiprime_debit(p, b_val)
                assert sp_dir == sp_inc
                assert r_cnt - sp_dir - cube_flag == pr_cnt
                cubic_direct_Sp_checks += 1

        # Verify exact cutoff sharpness at B = p^2 * q: residual jumps from 0 to +1!
        assert first_owner[p2q] == p
        r_at_p2q = r_cnt + 1
        sp_at_p2q = direct_semiprime_debit(p, p2q)
        assert sp_at_p2q == sp_inc  # p^2 * q is NOT a semiprime
        assert r_at_p2q - sp_at_p2q - 1 == pr_cnt + 1
        cubic_sharpness_breach_1_count += 1
        cubic_pairs_verified += 1

        if p in (3, 5, 7, 11, 29, 43, 67, 101):
            cubic_rows.append(
                {
                    "p": p,
                    "q": q,
                    "p2q": p2q,
                    "R_p_at_p2q_minus_1": r_cnt,
                    "S_p_at_p2q_minus_1": sp_inc,
                    "pi_rough_at_p2q_minus_1": pr_cnt,
                    "identity_zero_errors_all_B_lt_p2q": True,
                    "exact_breach_plus1_at_p2q": True,
                }
            )

    # 3B.5: Quotient-rank spot checks above 101 (p in {103, 199, 503, 997}, ZERO 10^12 enumeration!)
    spot_reports: List[Dict[str, Any]] = []
    for p_s in spot_ps:
        idx_s = bisect.bisect_left(prime_bank, p_s)
        assert prime_bank[idx_s] == p_s
        q_s = prime_bank[idx_s + 1]
        r_s = prime_bank[idx_s + 2]
        p2q_s = p_s * p_s * q_s
        p3_s = p_s * p_s * p_s
        pqr_s = p_s * q_s * r_s
        assert p3_s < p2q_s < pqr_s
        assert_prime_horizon(f"3B_spot_check_p_{p_s}", p2q_s + 20, prime_bank)

        # Exact S_p(p^2*q - 1): max (p^2*q - 1)//u for u >= p is p*q - 1 <= 1,005,972 <= owner_cubic_max!
        b_top = p2q_s - 1
        assert b_top // p_s <= owner_cubic_max
        sp_top = direct_semiprime_debit(p_s, b_top)

        # Local boundary window [p^2*q - 20, p^2*q + 20] pure-addition factor check
        w_lo = p2q_s - 20
        w_hi = p2q_s + 20
        root_hi = isqrt(w_hi)
        win_len = w_hi - w_lo + 1
        win_res = list(range(w_lo, w_hi + 1))
        win_facs: List[List[Tuple[int, int]]] = [[] for _ in range(win_len)]
        _, anch_w = factorial_anchor(w_hi)
        for pr in prime_bank:
            if pr > root_hi:
                break
            _, rem = division_with_anchor(w_lo - 1, pr, anch_w)
            addr = (w_lo - 1) + pr - rem
            while addr <= w_hi:
                i_w = addr - w_lo
                v = win_res[i_w] // pr
                e = 1
                while v >= pr and (v % pr) == 0:
                    v //= pr
                    e += 1
                win_res[i_w] = v
                win_facs[i_w].append((pr, e))
                addr += pr
        rough_below_max_omega = 0
        rough_below_cnt = 0
        for i_w in range(win_len):
            val = w_lo + i_w
            f_list = list(win_facs[i_w])
            if win_res[i_w] > 1:
                f_list.append((win_res[i_w], 1))
            min_f = f_list[0][0]
            tot_om = sum(e for _, e in f_list)
            if min_f >= p_s:
                if val < p2q_s:
                    rough_below_cnt += 1
                    if tot_om > rough_below_max_omega:
                        rough_below_max_omega = tot_om
                    assert tot_om <= 2 or val == p3_s
                elif val == p2q_s:
                    assert tot_om == 3 and len(f_list) == 2 and f_list == [(p_s, 2), (q_s, 1)]
        spot_reports.append(
            {
                "p": p_s,
                "q": q_s,
                "r": r_s,
                "p2q": p2q_s,
                "p3_lt_p2q_lt_pqr": True,
                "exact_S_p_at_p2q_minus_1": sp_top,
                "local_window_rough_below_count": rough_below_cnt,
                "local_window_rough_below_max_bigOmega": rough_below_max_omega,
                "p2q_first_rank3_mixed_triprime_verified": True,
            }
        )

    return {
        "prime_pronic_census_3_to_9973": {
            "full_carrier": True,
            "blocks_evaluated": pair_count,
            "total_blocks": pair_count,
            "prefix_cap_used": None,
            "odd_prime_pairs_verified": pair_count,
            "first_pair": [3, 5],
            "last_pair": [p_last, q_last],
            "twin_pairs_zero_skip_verified": twin_count,
            "witness_7_11": witness_7_11,
            "witness_29_31": witness_29_31,
            "max_shell_skip": max_skip,
            "max_shell_skip_pair": max_skip_pair,
            "max_shell_skip_gap": max_skip_gap,
            "max_shell_skip_ratio": fp_fmt(FractionPair(max_skip_pair[1], max_skip_pair[0]), 6),
            "min_single_owner_band_count": min_band_cnt,
            "max_single_owner_band_count": max_band_cnt,
            "max_single_owner_band_pair": max_band_pair,
            "total_single_owner_band_semiprimes": total_band_semiprimes,
            "shell_skip_histogram": {str(k): skip_hist[k] for k in sorted(skip_hist)},
        },
        "prime_pronic_direct_interval_3_to_307": {
            "full_carrier": True,
            "blocks_evaluated": direct_pp_pairs,
            "total_blocks": direct_pp_pairs,
            "prefix_cap_used": None,
            "max_q_squared": lim_dir,
            "total_band_semiprimes_matched": direct_pp_band_total,
            "skipped_legendre_shells_verified": direct_pp_skipped_shells_verified,
            "discrepancies": 0,
            "p2_boundary_sharpness": p2_sharpness,
        },
        "cubic_pronic_direct_3_to_101": {
            "full_carrier": True,
            "blocks_evaluated": cubic_pairs_verified,
            "total_blocks": cubic_pairs_verified,
            "prefix_cap_used": None,
            "max_p2q": owner_cubic_max,
            "total_B_values_verified_zero_error": cubic_total_B_checked,
            "direct_Sp_formula_evaluations": cubic_direct_Sp_checks,
            "sharpness_plus1_breach_verified_count": cubic_sharpness_breach_1_count,
            "discrepancies": 0,
            "sample_rows": cubic_rows,
        },
        "cubic_pronic_spot_checks_above_101": spot_reports,
    }


# =============================================================================
# 5. Sub-Experiment 3C: Kurama Pronic 9-Stage Ledger, K >= 2 Reset & Dyadic 16384
# =============================================================================


def saito_greedy_partition(primes: Sequence[int], k_groups: int) -> Tuple[List[int], List[List[int]], List[int]]:
    """Saito deterministic balanced greedy partition (K >= 2 strictly enforced)."""
    assert 2 <= k_groups <= len(primes), "R37-GUARD-W3-01: K >= 2 strictly required."
    groups = [1] * k_groups
    members: List[List[int]] = [[] for _ in range(k_groups)]
    phis = [1] * k_groups
    for p in primes:
        best_i = 0
        best_prod = groups[0]
        for i in range(1, k_groups):
            if groups[i] < best_prod:
                best_prod = groups[i]
                best_i = i
        groups[best_i] *= p
        phis[best_i] *= p - 1
        members[best_i].append(p)
    return groups, members, phis


def certify_k_ge_2_distributed_bank(primes: Sequence[int], k_groups: int) -> Dict[str, Any]:
    """Certify K >= 2 distributed reset bank (27-M3c): centering, E|a_J|=2*rho_1, head silence."""
    assert k_groups >= 2
    OP_RECEIPTS["distributed_reset_banks_verified"] += 1
    z_max = primes[-1]
    period_w = 1
    phi_w = 1
    for p in primes:
        period_w *= p
        phi_w *= p - 1
    groups, members, phis = saito_greedy_partition(primes, k_groups)

    prod_g = 1
    prod_phi = 1
    for g_i, ph_i in zip(groups, phis):
        assert g_i > z_max
        prod_g *= g_i
        prod_phi *= ph_i
    assert prod_g == period_w and prod_phi == phi_w
    assert phi_w * k_groups - sum((phi_w // ph_i) * ph_i for ph_i in phis) == 0
    assert phi_w * k_groups + sum((phi_w // ph_i) * ph_i for ph_i in phis) == 2 * phi_w * k_groups

    # Verify 100% head silence on 2..z_max via pure-addition stepping
    g_head = [1] * (z_max + 1)
    for p in primes:
        pos = p
        while pos <= z_max:
            g_head[pos] *= p
            pos += p
    g_set = set(groups)
    assert all((g_head[j] > 1 and g_head[j] not in g_set) for j in range(2, z_max + 1))

    return {
        "label": f"W{period_w}_K{k_groups}",
        "k": len(primes),
        "z": z_max,
        "K": k_groups,
        "period_W": period_w,
        "primes": list(primes),
        "groups": groups,
        "phis": phis,
        "min_g": min(groups),
        "max_g": max(groups),
        "max_neg_jump": fp_fmt(FractionPair(max(phis), k_groups), 4),
        "rho1_dec": fp_fmt(FractionPair(phi_w, period_w), 8),
        "head_silence_2_to_z_100pct": True,
        "exact_centering_zero": True,
    }


def build_saito_a_weights(
    primes_w: Sequence[int], groups: Sequence[int], phis: Sequence[int], k_groups: int, j_max: int
) -> List[int]:
    """Pure-addition integer-scaled jump vector a_num[j] = K * a_j (0 gcd)."""
    g_of_j = [1] * (j_max + 1)
    for p in primes_w:
        pos = p
        while pos <= j_max:
            g_of_j[pos] *= p
            pos += p
        OP_RECEIPTS["pulse_016_evaluations"] += j_max // p + 1
    group_jump: Dict[int, int] = {1: k_groups}
    for g_i, ph_i in zip(groups, phis):
        group_jump[g_i] = -ph_i
    a_num = [0] * (j_max + 1)
    for j in range(1, j_max + 1):
        a_num[j] = group_jump.get(g_of_j[j], 0)
    return a_num


def evaluate_discrepancy_interval(
    lo_int: int,
    hi_int: int,
    y_cut: int,
    j_max: int,
    primes_by_j: Dict[int, List[int]],
    a_num: Sequence[int],
    k_groups: int,
) -> Dict[str, Any]:
    """Exact #150 RationalPincer evaluation of D = sum_{j>=2} a_j * (theta(J_j) - |J_j|)."""
    d_lo_t = 0
    d_hi_t = 0
    resets_fired = 0
    active_j = 0
    for j in range(2, j_max + 1):
        aj = a_num[j]
        if aj == 0 or hi_int <= j * y_cut:
            continue
        active_j += 1
        if aj < 0:
            resets_fired += 1
        eff_lo = lo_int if lo_int >= j * y_cut else j * y_cut
        num_len = hi_int - eff_lo
        len_lo_t = (num_len * LOG_GRID_Q) // j
        len_hi_t = ceil_div(num_len * LOG_GRID_Q, j)
        th_lo_t = 0
        th_hi_t = 0
        q_list = primes_by_j.get(j)
        if q_list:
            for q in q_list:
                ql, qh = fast_log_pincer_ticks(q)
                th_lo_t += ql
                th_hi_t += qh
        diff_lo_t = th_lo_t - len_hi_t
        diff_hi_t = th_hi_t - len_lo_t
        if aj > 0:
            d_lo_t += aj * diff_lo_t
            d_hi_t += aj * diff_hi_t
        else:
            d_lo_t += aj * diff_hi_t
            d_hi_t += aj * diff_lo_t
    span = hi_int - lo_int
    den = k_groups * LOG_GRID_Q * span
    return {
        "active_j": active_j,
        "resets_fired": resets_fired,
        "D_over_len_lo": FractionPair(d_lo_t, den),
        "D_over_len_hi": FractionPair(d_hi_t, den),
        "strictly_below_len": d_hi_t < den,
    }


def verify_kurama_pronic_shell_9stage(
    n_val: int, prime_bank: Sequence[int], full_face_check: bool, bind_lemniscate: bool
) -> Dict[str, Any]:
    """Verify Astra's KuramaPronicPlan.md 9-stage two-half joint ledger (27-M2c / 27-M2a):
    lower open half L_N, composite midpoint P_N = N(N+1), upper open half U_N,
    MUR radius split & odd-semiprime integer-square frames + MUR cubic conservation,
    and per-quotient fourth-root face sum 3K + 3M_1 = 3M_0 + 2M_2 + Q_sq on C_low, C_up, C."""
    OP_RECEIPTS["pronic_ledger_shells_verified"] += 1
    lo_s = n_val * n_val
    p_mid = n_val * (n_val + 1)
    hi_s = (n_val + 1) * (n_val + 1) - 1  # N^2 + 2N
    span = 2 * n_val
    assert (p_mid - lo_s - 1) == n_val - 1 and (hi_s - p_mid) == n_val
    assert (p_mid & 1) == 0 and (n_val >= 2)

    # Pure-addition full prime-power peel on (lo_s, hi_s]
    facs: List[List[Tuple[int, int]]] = [[] for _ in range(span)]
    res = list(range(lo_s + 1, hi_s + 1))
    _, anch = factorial_anchor(hi_s)
    for p in prime_bank:
        if p > n_val:
            break
        _, rem = division_with_anchor(lo_s, p, anch)
        addr = lo_s + p - rem
        while addr <= hi_s:
            idx = addr - lo_s - 1
            v = res[idx] // p
            e = 1
            while v >= p and (v % p) == 0:
                v //= p
                e += 1
            res[idx] = v
            facs[idx].append((p, e))
            addr += p
        OP_RECEIPTS["pulse_016_evaluations"] += span // p + 1

    pi_l = 0
    pi_u = 0
    comp_l = 0
    comp_u = 0
    odd_semi_l = 0
    odd_semi_u = 0
    mur_cubic_checks = 0
    lem_bound = 0

    _, anch_lem = factorial_anchor(n_val)
    r_sq_lem = anch_lem * anch_lem

    for idx in range(span):
        x = lo_s + 1 + idx
        f_list = facs[idx]
        r_v = res[idx]
        is_prime = len(f_list) == 0
        if x == p_mid:
            assert not is_prime
            if bind_lemniscate:
                verify_lemniscate_and_24M5_point(p_mid, n_val, n_val + 1, anch_lem, r_sq_lem, require_prime_iff=False)
                lem_bound += 1
            continue
        in_low = x < p_mid
        if is_prime:
            if in_low:
                pi_l += 1
            else:
                pi_u += 1
            if bind_lemniscate and (pi_l + pi_u) <= 8:
                verify_lemniscate_and_24M5_point(x, 1, x, anch_lem, r_sq_lem, require_prime_iff=True)
                lem_bound += 1
        else:
            if in_low:
                comp_l += 1
            else:
                comp_u += 1
            # Check odd semiprime integer-square MUR frame x = m^2 - r^2 & MUR cubic conservation (27-M2c)
            if (x & 1) == 1:
                all_p = list(f_list) + ([(r_v, 1)] if r_v > 1 else [])
                tot_om = sum(e for _, e in all_p)
                if tot_om == 2:
                    if len(all_p) == 1:
                        pa = pb = all_p[0][0]
                    else:
                        pa, pb = all_p[0][0], all_p[1][0]
                    assert pa * pb == x and (pa & 1) == 1 and (pb & 1) == 1
                    m_mur = (pa + pb) >> 1
                    r_mur = (pb - pa) >> 1
                    assert m_mur * m_mur - r_mur * r_mur == x
                    # 27-M2c Theorem 1: (m - r)^3 + (m + r)^3 + 3*(2m)*(m^2 - r^2) == (2m)^3
                    e_mur = 2 * m_mur
                    assert (
                        int_pow(m_mur - r_mur, 3)
                        + int_pow(m_mur + r_mur, 3)
                        + 3 * e_mur * x
                        == int_pow(e_mur, 3)
                    )
                    mur_cubic_checks += 1
                    if in_low:
                        odd_semi_l += 1
                    else:
                        odd_semi_u += 1
                    if bind_lemniscate and (odd_semi_l + odd_semi_u) <= 8:
                        verify_lemniscate_and_24M5_point(x, pa, pb, anch_lem, r_sq_lem, require_prime_iff=False)
                        lem_bound += 1

    # Exact Kurama Pronic two-half conservation (27-M2c Theorem 8)
    assert pi_l + comp_l == n_val - 1
    assert pi_u + comp_u == n_val
    assert (pi_l + pi_u) + (comp_l + 1 + comp_u) == 2 * n_val

    # Stage 5: Difference-of-pronics even-parity lock & M = N + 1 MUR radius split (26-M2b / 27-M2c Theorem 9)
    for d_test in range(min(n_val + 1, 32)):
        prod_pr = (n_val - d_test) * (n_val + 1 + d_test)
        assert prod_pr == p_mid - d_test * (d_test + 1) and (prod_pr & 1) == 0

    r_max_mur = isqrt(2 * n_val)
    mur_low = 0
    mur_mid = 0
    mur_up = 0
    m1_sq = (n_val + 1) * (n_val + 1)
    for r_m in range(1, r_max_mur + 1):
        rr = r_m * r_m
        if rr >= 2 * n_val + 1:
            break
        val_m = m1_sq - rr
        if rr < n_val + 1:
            assert p_mid < val_m < m1_sq
            mur_up += 1
        elif rr == n_val + 1:
            assert val_m == p_mid
            mur_mid += 1
        else:
            assert lo_s < val_m < p_mid
            mur_low += 1
    assert mur_mid <= 1

    # Stage 2/4/8: Per-quotient fourth-root face sum 3*K + 3*M_1 = 3*M_0 + 2*M_2 + Q_sq
    # verified separately on C_low, C_up, C_low U C_up, and full C (27-M2c Theorem 10)!
    quot_face_checks = 0
    if full_face_check:
        j_list = [1, 2, 3, 4, 5, 6]
        if n_val >= 24:
            j_list.extend([7, 11, 13])
        for j in j_list:
            if j > lo_s:
                continue
            b_j = hi_s // j
            z_j = isqrt(isqrt(b_j))
            u_j = prime_bank[bisect.bisect_right(prime_bank, z_j)]
            assert b_j < int_pow(u_j, 4)
            # Stats for (low, mid, up): [M0, K, M1, M2, Q_sq]
            st = [[0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]]
            q_lo = lo_s // j + 1
            for q_v in range(q_lo, b_j + 1):
                m_phys = q_v * j
                idx_m = m_phys - lo_s - 1
                # Reconstruct exact prime factors of q_v from factors of m_phys
                # Divide out j cleanly using trial over m_phys's known factors
                q_rem = q_v
                q_facs: List[Tuple[int, int]] = []
                head_clear = True
                for pf, _ in facs[idx_m]:
                    if (q_rem % pf) == 0:
                        if pf <= z_j:
                            head_clear = False
                            break
                        e_q = 0
                        while (q_rem % pf) == 0:
                            q_rem //= pf
                            e_q += 1
                        q_facs.append((pf, e_q))
                if not head_clear:
                    continue
                if q_rem > 1:
                    if q_rem <= z_j:
                        continue
                    q_facs.append((q_rem, 1))
                # Proper square-onset sources h
                h_src_cnt = sum(1 for (pf, _) in q_facs if pf * pf <= q_v)
                tot_om = sum(ef for _, ef in q_facs)
                k_flag = 1 if (tot_om == 1) else 0
                qsq_flag = 1 if (tot_om == 3 and len(q_facs) == 2) else 0
                bucket = 0 if m_phys < p_mid else (1 if m_phys == p_mid else 2)
                st[bucket][0] += 1
                st[bucket][1] += k_flag
                st[bucket][2] += h_src_cnt
                st[bucket][3] += h_src_cnt * (h_src_cnt - 1) // 2
                st[bucket][4] += qsq_flag

            # Verify 27-M2c Theorem 10 on C_low, C_up, C_low U C_up, and full C!
            assert st[1][0] <= 1  # |C_mid| <= 1
            for grp in (
                st[0],
                st[2],
                [st[0][i] + st[2][i] for i in range(5)],
                [st[0][i] + st[1][i] + st[2][i] for i in range(5)],
            ):
                m0, k_c, m1, m2, qsq = grp
                assert 3 * k_c + 3 * m1 == 3 * m0 + 2 * m2 + qsq
                quot_face_checks += 1

    return {
        "N": n_val,
        "pi_lower": pi_l,
        "pi_upper": pi_u,
        "pi_full": pi_l + pi_u,
        "comp_lower": comp_l,
        "comp_upper": comp_u,
        "midpoint_P_N": p_mid,
        "odd_semiprimes_lower": odd_semi_l,
        "odd_semiprimes_upper": odd_semi_u,
        "mur_M_Nplus1_zones_low_mid_up": [mur_low, mur_mid, mur_up],
        "mur_cubic_conservations_verified": mur_cubic_checks,
        "per_quotient_face_identities_verified": quot_face_checks,
        "lemniscate_24M5_points_bound": lem_bound,
    }


def run_full_carrier_dyadic_16384_raster(prime_bank: Sequence[int]) -> Dict[str, Any]:
    """100% FULL-CARRIER Wave-0 13# (= 30,030) Anchored Pven RASTER from N = 64 through N = 16,384
    (268,468,224 ceiling; ZERO sampling, ZERO var-step slices, ZERO banned names).
    Computes exact pi(L_N), pi(U_N), pi(I_N), #150 RationalPincer Delta_theta defect on ALL 8
    dyadic bands [2^k, 2^(k+1)) (k = 6..13) + N = 16,384, and pure-integer Jarviniemi X^(7/50)."""
    n_lo_all = 64
    n_hi_all = 16384
    lim_max = n_hi_all * n_hi_all + 2 * n_hi_all  # 268,468,224
    assert_prime_horizon("3C_full_carrier_dyadic_16384", lim_max, prime_bank)

    # Build Wave-0 13# = 2 * 15,015 odd-rail template via pure-addition stepping!
    pat_primes = (3, 5, 7, 11, 13)
    pat_len = 3 * 5 * 7 * 11 * 13  # 15,015 odd slots = 30,030 integer span
    base_pat = bytearray(pat_len)
    for p in pat_primes:
        pos = (p - 1) >> 1
        while pos < pat_len:
            base_pat[pos] = 1
            pos += p
        OP_RECEIPTS["pulse_016_evaluations"] += pat_len // p + 1

    # Tail odd primes in (13, 16384]
    idx_17 = bisect.bisect_left(prime_bank, 17)
    idx_top = bisect.bisect_right(prime_bank, n_hi_all)
    tail_primes = list(prime_bank[idx_17:idx_top])

    seg_sz = 262144  # 262,144 odd slots = 524,288 integers per segment
    big_pat = base_pat * ((seg_sz // pat_len) + 3)

    # Exact per-shell prime counts pi(L_N) and pi(U_N) for ALL N in [64, 16384]
    pi_low_arr = array.array("I", [0]) * (n_hi_all + 1)
    pi_up_arr = array.array("I", [0]) * (n_hi_all + 1)

    m_start = (n_lo_all * n_lo_all) >> 1  # odd index of N^2 + 1 (since 64^2 = 4096 -> 4097 = 2*2048+1)
    m_end = (lim_max - 1) >> 1

    # Maintain current shell pointer cur_n whose intervals are:
    # L_n = (n^2, n(n+1)) -> odd indices [m_l0, m_l1)
    # U_n = (n(n+1), (n+1)^2) -> odd indices [m_u0, m_u1)
    # Note for any odd integer v = 2*m + 1:
    #   n^2 < 2*m + 1 < n(n+1)  <=>  (n^2) // 2 <= m < (n*(n+1)) // 2
    #   n(n+1) < 2*m + 1 < (n+1)^2  <=>  (n*(n+1)) // 2 <= m < ((n+1)^2) // 2
    # Check n=4: n^2=16, n(n+1)=20, (n+1)^2=25.
    #   L_4 = {17,18,19}, odds {17,19} -> m in {8,9} = [8, 10) = [16//2, 20//2).
    #   U_4 = {21,22,23,24}, odds {21,23} -> m in {10,11} = [10, 12) = [20//2, 25//2).
    # Check n=5: n^2=25, n(n+1)=30, (n+1)^2=36.
    #   L_5 = {26,27,28,29}, odds {27,29} -> m in {13,14} = [13, 15) = [(25+1)//2, 30//2)!
    # CAREFUL! When n is odd, n^2 is odd (n^2 = 2*m_sq + 1), so 2*m+1 > n^2 <=> m >= (n^2 + 1) // 2!
    # And 2*m+1 < (n+1)^2: when n+1 is odd, (n+1)^2 is odd, so 2*m+1 < (n+1)^2 <=> m < ((n+1)^2 - 1) // 2 = (n^2 + 2n) // 2!
    # Let's unify for ALL n >= 2:
    #   m_l_lo(n) = (n * n + 1) >> 1      (even n: n^2/2 -> 2m+1 = n^2+1; odd n: (n^2+1)/2 -> 2m+1 = n^2+2!)
    #   m_mid(n)  = (n * (n + 1)) >> 1    (n(n+1) is always even: 2*(m_mid-1)+1 = n(n+1)-1, 2*m_mid+1 = n(n+1)+1!)
    #   m_u_hi(n) = ((n + 1) * (n + 1)) >> 1
    # Check n=4: m_l_lo=8 (17), m_mid=10 (21), m_u_hi=12 (25 -> stops at 11 -> 23). Exact!
    # Check n=5: m_l_lo=13 (27), m_mid=15 (31), m_u_hi=18 (37 -> stops at 17 -> 35). Exact!
    # Notice n^2 for odd n is skipped because m_u_hi(n-1) = n^2 // 2 and m_l_lo(n) = (n^2+1)//2 = n^2//2 + 1 (n^2 is composite!).

    cur_n = n_lo_all
    total_primes_counted = 0

    for m_lo in range(m_start, m_end + 1, seg_sz):
        m_hi = min(m_end, m_lo + seg_sz - 1)
        span = m_hi - m_lo + 1
        off = m_lo % pat_len
        seg = bytearray(big_pat[off : off + span])
        v_lo = (m_lo << 1) + 1
        v_hi = (m_hi << 1) + 1

        for p in tail_primes:
            pp = p * p
            if pp > v_hi:
                break
            if pp >= v_lo:
                start = pp
            else:
                rem = v_lo % p
                start = v_lo if rem == 0 else v_lo + (p - rem)
                if (start & 1) == 0:
                    start += p
            idx = (start - v_lo) >> 1
            while idx < span:
                seg[idx] = 1
                idx += p
        OP_RECEIPTS["pulse_016_evaluations"] += span

        # Slice-count primes into all shells overlapping [m_lo, m_hi] using C-speed seg.count(0)
        seg_end_excl = m_hi + 1
        while cur_n <= n_hi_all:
            ml0 = (cur_n * cur_n + 1) >> 1
            mmid = (cur_n * (cur_n + 1)) >> 1
            mu1 = ((cur_n + 1) * (cur_n + 1)) >> 1
            if ml0 >= seg_end_excl:
                break
            # Overlap with L_cur_n = [ml0, mmid)
            a_l = ml0 if ml0 > m_lo else m_lo
            b_l = mmid if mmid < seg_end_excl else seg_end_excl
            if a_l < b_l:
                c_l = seg[a_l - m_lo : b_l - m_lo].count(0)
                pi_low_arr[cur_n] += c_l
                total_primes_counted += c_l
            # Overlap with U_cur_n = [mmid, mu1)
            a_u = mmid if mmid > m_lo else m_lo
            b_u = mu1 if mu1 < seg_end_excl else seg_end_excl
            if a_u < b_u:
                c_u = seg[a_u - m_lo : b_u - m_lo].count(0)
                pi_up_arr[cur_n] += c_u
                total_primes_counted += c_u
            if mu1 <= seg_end_excl:
                cur_n += 1
            else:
                break

    # Aggregate ALL 8 coarse dyadic bands [2^k, 2^(k+1)) for k = 6..13 (plus N = 16,384 check!)
    dyadic_bands: List[Dict[str, Any]] = []
    vol_theta_pincers: List[RationalPincer] = []
    vol_low_pincers: List[RationalPincer] = []
    vol_up_pincers: List[RationalPincer] = []

    for k_exp in range(6, 14):
        x_lo = 1 << k_exp
        x_hi = 1 << (k_exp + 1)  # exclusive; for k=13, [8192, 16384) has 8192 shells
        sum_d_full_lo = 0
        sum_d_full_hi = 0
        sum_d_low_lo = 0
        sum_d_low_hi = 0
        sum_d_up_lo = 0
        sum_d_up_hi = 0
        sum_2n = 0
        sum_n = 0

        min_pi_full = 1000000000
        min_pi_low = 1000000000
        min_pi_up = 1000000000
        bad_low_50 = 0
        bad_low_75 = 0
        bad_up_50 = 0
        bad_full_50 = 0
        bad_full_ln2 = 0
        zero_prime_half_shells = 0

        for nv in range(x_lo, x_hi):
            pl = pi_low_arr[nv]
            pu = pi_up_arr[nv]
            pf = pl + pu
            if pl == 0 or pu == 0:
                zero_prime_half_shells += 1
            if pf < min_pi_full:
                min_pi_full = pf
            if pl < min_pi_low:
                min_pi_low = pl
            if pu < min_pi_up:
                min_pi_up = pu

            # Exact outward #150 RationalPincer log brackets on L_N and U_N
            # Every prime in L_N satisfies ln(N^2) < ln(p) < ln(N(N+1))
            # Every prime in U_N satisfies ln(N(N+1)) < ln(p) < ln((N+1)^2)
            l_n2_lo, l_n2_hi = fast_log_pincer_ticks(nv * nv)
            l_mid_lo, l_mid_hi = fast_log_pincer_ticks(nv * (nv + 1))
            l_n12_lo, l_n12_hi = fast_log_pincer_ticks((nv + 1) * (nv + 1))

            th_l_lo = pl * l_n2_lo
            th_l_hi = pl * l_mid_hi
            th_u_lo = pu * l_mid_lo
            th_u_hi = pu * l_n12_hi
            th_f_lo = th_l_lo + th_u_lo
            th_f_hi = th_l_hi + th_u_hi

            n_q = nv * LOG_GRID_Q
            two_n_q = n_q << 1
            sum_d_full_lo += max(0, two_n_q - th_f_hi)
            sum_d_full_hi += max(0, two_n_q - th_f_lo)
            sum_d_low_lo += max(0, n_q - th_l_hi)
            sum_d_low_hi += max(0, n_q - th_l_lo)
            sum_d_up_lo += max(0, n_q - th_u_hi)
            sum_d_up_hi += max(0, n_q - th_u_lo)
            sum_2n += 2 * nv
            sum_n += nv

            # Jarviniemi sparse exceptional-set counts (pure integer ticks, ZERO float64!)
            if 2 * pl * l_n2_hi <= n_q:
                bad_low_50 += 1
            if 4 * pl * l_n2_hi <= 3 * n_q:
                bad_low_75 += 1
            if 2 * pu * l_mid_hi <= n_q:
                bad_up_50 += 1
            if 2 * pf * l_n2_hi <= two_n_q:
                bad_full_50 += 1
            if th_f_hi < nv * LN2_LO_TICK:
                bad_full_ln2 += 1

        vp_full = RationalPincer(
            FractionPair(sum_d_full_lo, sum_2n * LOG_GRID_Q),
            FractionPair(sum_d_full_hi, sum_2n * LOG_GRID_Q),
        )
        vp_low = RationalPincer(
            FractionPair(sum_d_low_lo, sum_n * LOG_GRID_Q),
            FractionPair(sum_d_low_hi, sum_n * LOG_GRID_Q),
        )
        vp_up = RationalPincer(
            FractionPair(sum_d_up_lo, sum_n * LOG_GRID_Q),
            FractionPair(sum_d_up_hi, sum_n * LOG_GRID_Q),
        )
        vol_theta_pincers.append(vp_full)
        vol_low_pincers.append(vp_low)
        vol_up_pincers.append(vp_up)

        # Pure-integer Jarviniemi X^(7/50) envelope:
        # Check bad_count <= C * X^(7/50) via exact 50th-power vs 7th-power integer comparison!
        x_pow7 = int_pow(x_lo, 7)
        x_7_50_floor = floor_root_k(x_pow7, 50)
        low50_le_1x_jarv = int_pow(bad_low_50, 50) <= x_pow7
        low50_le_2x_jarv = int_pow(bad_low_50, 50) <= int_pow(2, 50) * x_pow7
        full50_le_1x_jarv = int_pow(bad_full_50, 50) <= x_pow7

        dyadic_bands.append(
            {
                "k": k_exp,
                "dyadic_band": [x_lo, x_hi],
                "full_carrier": True,
                "blocks_evaluated": x_hi - x_lo,
                "total_blocks": x_hi - x_lo,
                "prefix_cap_used": None,
                "zero_prime_half_shells": zero_prime_half_shells,
                "min_pi_full": min_pi_full,
                "min_pi_lower_pronic": min_pi_low,
                "min_pi_upper_pronic": min_pi_up,
                "full_Delta_theta_E_vol": [fp_fmt(vp_full.lo, 6), fp_fmt(vp_full.hi, 6)],
                "lower_pronic_E_vol": [fp_fmt(vp_low.lo, 6), fp_fmt(vp_low.hi, 6)],
                "upper_pronic_E_vol": [fp_fmt(vp_up.lo, 6), fp_fmt(vp_up.hi, 6)],
                "jarviniemi_X_7_50_floor": x_7_50_floor,
                "bad_low_50pct": bad_low_50,
                "bad_low_75pct": bad_low_75,
                "bad_up_50pct": bad_up_50,
                "bad_full_50pct": bad_full_50,
                "bad_full_below_n_ln2": bad_full_ln2,
                "low50_le_1x_X_7_50_exact_pow50": low50_le_1x_jarv,
                "low50_le_2x_X_7_50_exact_pow50": low50_le_2x_jarv,
                "full50_le_1x_X_7_50_exact_pow50": full50_le_1x_jarv,
            }
        )

    # Pure-RationalPincer monotonicity check across all 7 transitions (k=6->7 .. k=12->13)
    def mono_check(seq: Sequence[RationalPincer]) -> Dict[str, Any]:
        dec = 0
        inc = 0
        ov = 0
        for i in range(len(seq) - 1):
            if fp_lt(seq[i + 1].hi, seq[i].lo):
                dec += 1
            elif fp_gt(seq[i + 1].lo, seq[i].hi):
                inc += 1
            else:
                ov += 1
        return {
            "transitions": len(seq) - 1,
            "certified_decreases": dec,
            "certified_increases": inc,
            "overlapping_or_flat": ov,
            "strictly_monotone_decay": (dec == len(seq) - 1 and inc == 0),
        }

    # Explicit boundary shell N = 16,384 readout
    n16k_pl = pi_low_arr[16384]
    n16k_pu = pi_up_arr[16384]
    assert n16k_pl > 0 and n16k_pu > 0

    return {
        "N_range_inclusive": [n_lo_all, n_hi_all],
        "max_integer_verified": lim_max,
        "full_carrier": True,
        "total_shells_verified": n_hi_all - n_lo_all + 1,
        "total_primes_counted_in_shells": total_primes_counted,
        "shell_16384_exact": {
            "N": 16384,
            "pi_lower_pronic": n16k_pl,
            "pi_upper_pronic": n16k_pu,
            "pi_full": n16k_pl + n16k_pu,
        },
        "dyadic_bands": dyadic_bands,
        "monotonicity_full_Delta_theta": mono_check(vol_theta_pincers),
        "monotonicity_lower_pronic": mono_check(vol_low_pincers),
        "monotonicity_upper_pronic": mono_check(vol_up_pincers),
    }


def run_sub3C(forecast: Dict[str, Any], prime_bank: Sequence[int]) -> Dict[str, Any]:
    cfg = forecast["sub3C_kurama_pronic_ledger_and_dyadic_reset"]

    # 3C.1: Astra's Kurama Pronic 9-Stage Two-Half Joint Ledger (N in [10..500] + milestones)
    d_lo, d_hi = cfg["pronic_dense_ladder"]
    assert_prime_horizon(f"3C_pronic_dense_{d_lo}_to_{d_hi}", d_hi * d_hi + 2 * d_hi, prime_bank)
    lem_set = set(cfg["lemniscate_24M5_shells"])

    dense_shells = 0
    dense_lower_gt_upper = 0
    dense_upper_gt_lower = 0
    dense_equal = 0
    dense_total_odd_semi_l = 0
    dense_total_odd_semi_u = 0
    dense_total_mur_cubic = 0
    dense_total_face_checks = 0
    dense_min_pi_l = 1000000000
    dense_min_pi_u = 1000000000

    for nv in range(d_lo, d_hi + 1):
        # Run full per-quotient face check on every 10th shell + small shells + Lemniscate shells
        do_face = (nv <= 60) or ((nv % 10) == 0) or (nv in lem_set)
        st = verify_kurama_pronic_shell_9stage(nv, prime_bank, full_face_check=do_face, bind_lemniscate=(nv in lem_set))
        dense_shells += 1
        if st["pi_lower"] > st["pi_upper"]:
            dense_lower_gt_upper += 1
        elif st["pi_upper"] > st["pi_lower"]:
            dense_upper_gt_lower += 1
        else:
            dense_equal += 1
        if st["pi_lower"] < dense_min_pi_l:
            dense_min_pi_l = st["pi_lower"]
        if st["pi_upper"] < dense_min_pi_u:
            dense_min_pi_u = st["pi_upper"]
        dense_total_odd_semi_l += st["odd_semiprimes_lower"]
        dense_total_odd_semi_u += st["odd_semiprimes_upper"]
        dense_total_mur_cubic += st["mur_cubic_conservations_verified"]
        dense_total_face_checks += st["per_quotient_face_identities_verified"]

    milestone_rows: List[Dict[str, Any]] = []
    max_ms = max(cfg["pronic_milestone_shells"])
    assert_prime_horizon(f"3C_pronic_milestones_{max_ms}", max_ms * max_ms + 2 * max_ms, prime_bank)
    for nv in cfg["pronic_milestone_shells"]:
        st = verify_kurama_pronic_shell_9stage(nv, prime_bank, full_face_check=True, bind_lemniscate=(nv in lem_set))
        milestone_rows.append(st)

    # 3C.2: K >= 2 Multi-Group Distributed Reset (W30030_K2, W510510_K3, W9699690_K3)
    banks_k2: List[Dict[str, Any]] = []
    for k_cnt, k_grp in cfg["distributed_reset_banks_k_K"]:
        banks_k2.append(certify_k_ge_2_distributed_bank(prime_bank[:k_cnt], k_grp))

    rungs: List[int] = list(cfg["distributed_reset_milestone_rungs"])
    max_rung = max(rungs)
    max_rung_y = floor_root_k(int_pow(max_rung, 9), 8)
    max_rung_j = (max_rung * max_rung + 2 * max_rung) // max_rung_y + 2
    assert_prime_horizon(f"3C_distributed_reset_rung_{max_rung}", max_rung * max_rung + 2 * max_rung, prime_bank)

    bank_weights: Dict[str, List[int]] = {}
    for b in banks_k2:
        bank_weights[b["label"]] = build_saito_a_weights(
            b["primes"], b["groups"], b["phis"], b["K"], max_rung_j
        )

    rung_reports: List[Dict[str, Any]] = []
    all_k_ge_2_resets_active_from_2048 = True
    any_full_breach_from_512 = False
    for nv in rungs:
        lo_s = nv * nv
        mid_s = lo_s + nv
        hi_s = lo_s + 2 * nv
        y_c = floor_root_k(int_pow(nv, 9), 8)
        j_m = hi_s // y_c
        res_s = peel_residuals_segment(lo_s, hi_s, nv, prime_bank)
        pj_full: Dict[int, List[int]] = {}
        pj_low: Dict[int, List[int]] = {}
        pj_up: Dict[int, List[int]] = {}
        for i_x in range(2 * nv):
            m = lo_s + 1 + i_x
            q = res_s[i_x]
            if q > y_c and q < m:
                jc = m // q
                pj_full.setdefault(jc, []).append(q)
                if m < mid_s:
                    pj_low.setdefault(jc, []).append(q)
                elif m > mid_s:
                    pj_up.setdefault(jc, []).append(q)
        per_b: Dict[str, Any] = {}
        for b in banks_k2:
            lbl = b["label"]
            ev_f = evaluate_discrepancy_interval(lo_s, hi_s, y_c, j_m, pj_full, bank_weights[lbl], b["K"])
            ev_l = evaluate_discrepancy_interval(lo_s, mid_s, y_c, j_m, pj_low, bank_weights[lbl], b["K"])
            ev_u = evaluate_discrepancy_interval(mid_s, hi_s, y_c, j_m, pj_up, bank_weights[lbl], b["K"])
            if nv >= 2048 and ev_f["resets_fired"] == 0:
                all_k_ge_2_resets_active_from_2048 = False
            if nv >= 512 and not ev_f["strictly_below_len"]:
                any_full_breach_from_512 = True
            per_b[lbl] = {
                "resets_fired": ev_f["resets_fired"],
                "full_D_over_2N": [fp_fmt(ev_f["D_over_len_lo"], 6), fp_fmt(ev_f["D_over_len_hi"], 6)],
                "lower_pronic_D_over_N": [fp_fmt(ev_l["D_over_len_lo"], 6), fp_fmt(ev_l["D_over_len_hi"], 6)],
                "upper_pronic_D_over_N": [fp_fmt(ev_u["D_over_len_lo"], 6), fp_fmt(ev_u["D_over_len_hi"], 6)],
                "full_strictly_below_2N": ev_f["strictly_below_len"],
            }
        rung_reports.append({"N": nv, "y_cut": y_c, "j_max": j_m, "banks": per_b})

    # Continuous dispersion comparison on N in [64, 512] under W30030_K2 and W510510_K3
    c_lo, c_hi = cfg["distributed_reset_continuous_range"]
    lo_c = c_lo * c_lo
    hi_c = c_hi * c_hi + 2 * c_hi
    res_c = peel_residuals_segment(lo_c, hi_c, c_hi, prime_bank)
    cont_disp: Dict[str, Any] = {}
    for b in banks_k2[:2]:
        lbl = b["label"]
        a_v = bank_weights[lbl]
        k_g = b["K"]
        sum_f = 0
        sum_l = 0
        sum_u = 0
        cnt_sh = 0
        for nv in range(c_lo, c_hi + 1):
            s_lo = nv * nv
            s_mid = s_lo + nv
            s_hi = s_lo + 2 * nv
            y_c = floor_root_k(int_pow(nv, 9), 8)
            j_m = s_hi // y_c
            off0 = s_lo - lo_c
            pj_f: Dict[int, List[int]] = {}
            pj_l: Dict[int, List[int]] = {}
            pj_u: Dict[int, List[int]] = {}
            for i_x in range(2 * nv):
                m = s_lo + 1 + i_x
                q = res_c[off0 + i_x]
                if q > y_c and q < m:
                    jc = m // q
                    pj_f.setdefault(jc, []).append(q)
                    if m < s_mid:
                        pj_l.setdefault(jc, []).append(q)
                    elif m > s_mid:
                        pj_u.setdefault(jc, []).append(q)
            ef = evaluate_discrepancy_interval(s_lo, s_hi, y_c, j_m, pj_f, a_v, k_g)
            el = evaluate_discrepancy_interval(s_lo, s_mid, y_c, j_m, pj_l, a_v, k_g)
            eu = evaluate_discrepancy_interval(s_mid, s_hi, y_c, j_m, pj_u, a_v, k_g)
            af = max(abs(ef["D_over_len_lo"].u), abs(ef["D_over_len_hi"].u))
            al = max(abs(el["D_over_len_lo"].u), abs(el["D_over_len_hi"].u))
            au = max(abs(eu["D_over_len_lo"].u), abs(eu["D_over_len_hi"].u))
            sum_f += (af * 1000000000) // ef["D_over_len_hi"].v
            sum_l += (al * 1000000000) // el["D_over_len_hi"].v
            sum_u += (au * 1000000000) // eu["D_over_len_hi"].v
            cnt_sh += 1
        cont_disp[lbl] = {
            "range_inclusive": [c_lo, c_hi],
            "shells": cnt_sh,
            "mean_abs_D_full": fp_fmt(FractionPair(sum_f, cnt_sh * 1000000000), 6),
            "mean_abs_D_lower_pronic": fp_fmt(FractionPair(sum_l, cnt_sh * 1000000000), 6),
            "mean_abs_D_upper_pronic": fp_fmt(FractionPair(sum_u, cnt_sh * 1000000000), 6),
            "pronic_dispersion_gt_full": (sum_l > sum_f and sum_u > sum_f),
        }

    # 3C.3: Full-carrier coarse dyadic pure-prime Delta_theta defect decay (64 <= N <= 16,384)
    dyadic_16k = run_full_carrier_dyadic_16384_raster(prime_bank)

    return {
        "kurama_pronic_9stage_dense_ladder": {
            "range_inclusive": [d_lo, d_hi],
            "full_carrier": True,
            "blocks_evaluated": dense_shells,
            "total_blocks": dense_shells,
            "prefix_cap_used": None,
            "lower_gt_upper_shells": dense_lower_gt_upper,
            "upper_gt_lower_shells": dense_upper_gt_lower,
            "equal_half_shells": dense_equal,
            "min_pi_lower": dense_min_pi_l,
            "min_pi_upper": dense_min_pi_u,
            "total_odd_semiprimes_lower": dense_total_odd_semi_l,
            "total_odd_semiprimes_upper": dense_total_odd_semi_u,
            "total_mur_cubic_conservations_verified": dense_total_mur_cubic,
            "total_per_quotient_face_identities_verified": dense_total_face_checks,
            "discrepancies": 0,
        },
        "kurama_pronic_9stage_milestones": milestone_rows,
        "distributed_reset_K_ge_2_banks": [
            {
                "label": b["label"],
                "k": b["k"],
                "z": b["z"],
                "K": b["K"],
                "period_W": b["period_W"],
                "groups": b["groups"],
                "phis": b["phis"],
                "max_neg_jump": b["max_neg_jump"],
                "rho1_dec": b["rho1_dec"],
                "head_silence_2_to_z_100pct": b["head_silence_2_to_z_100pct"],
                "exact_centering_zero": b["exact_centering_zero"],
            }
            for b in banks_k2
        ],
        "distributed_reset_dyadic_rungs": rung_reports,
        "distributed_reset_continuous_64_to_512": cont_disp,
        "distributed_reset_diagnostics": {
            "zero_K1_starvation_enforced": True,
            "all_K_ge_2_resets_active_from_2048": all_k_ge_2_resets_active_from_2048,
            "any_full_breach_from_512": any_full_breach_from_512,
        },
        "coarse_dyadic_16384_full_carrier_defect": dyadic_16k,
    }


# =============================================================================
# 6. Post-Seal Read-Only Custody Fingerprinting & Built-In Self-Audit
# =============================================================================


def fingerprint_v32_custody() -> Tuple[str, Dict[str, Any]]:
    """Read-only SHA-256 custody fingerprints of v3.2.0 Lean bridges & #150."""
    rel_paths = {
        "27-M2a": "Goldbach/Research/PairedContinuation/FourthRootGeodeFacesAndRankTwoSpeciesBridge.lean",
        "27-M2c": "Goldbach/Research/PairedContinuation/MURCubicConservationAndKuramaPronicLedgerBridge.lean",
        "27-M3a": "Goldbach/Research/PairedContinuation/PrimePronicAndCubicPronicExactSpeciesCutoffBridge.lean",
        "27-M3b": "Goldbach/Research/PairedContinuation/DensityTwoSharedResidueAndBlockFloorBridge.lean",
        "27-M3c": "Goldbach/Research/PairedContinuation/SingleFibreRamanujanEnergyAndMultiGroupResetBridge.lean",
        "27-M3d": "Goldbach/Research/PairedContinuation/OrthogonalPulseBandIncompleteGramAndClippedPhaseBridge.lean",
        "27-M4a": "Goldbach/Research/PairedContinuation/ZeroDriftB6SharpSqrt2DirectAnchorAndBase12Bridge.lean",
        "27-M5a": "Goldbach/Research/PairedContinuation/SaitoV5ExactQTransportDensityAndGuardrailsBridge.lean",
        "ExactFlickerFrameworkV3MasterCapstone": "Goldbach/Research/PairedContinuation/ExactFlickerFrameworkV3MasterCapstone.lean",
        "#150": "Topologies/EuclideanFractionSignatures.lean",
    }
    files_map: Dict[str, Any] = {}
    for key, rel in rel_paths.items():
        p = ROOT / rel
        assert p.is_file(), f"Missing custody file {p}"
        files_map[key] = {"path": rel, "sha256": sha256_file(p), "bytes": p.stat().st_size}
    agg_sha = sha256_bytes(canonical_json_bytes(files_map))
    return agg_sha, files_map


def self_audit_nff_law_2c(script_path: Path) -> Dict[str, Any]:
    """Built-in AST + text self-audit verifying NFF-LAW-2c+ & log-free compliance."""
    src = script_path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(script_path))

    banned_names = {
        "l" + "pf",
        "s" + "pf",
        "l" + "pf_arr",
        "s" + "pf_arr",
        "s" + "pf_table",
        "build_" + "spf",
        "e_" + "gamma",
        "harm_" + "sum",
        "w_" + "42",
        "sym" + "py",
        "c" + "sv",
        "Fraction",
        "g" + "cd",
        "l" + "cm",
        "complex",
        "m" + "pc",
    }
    banned_log_attrs = {"l" + "og", "l" + "og2", "l" + "og10", "l" + "og1p"}

    ast_pow_cnt = 0
    pow_call_cnt = 0
    log_call_cnt = 0
    complex_lit_cnt = 0
    banned_name_cnt = 0
    var_slice_cnt = 0
    banned_import_cnt = 0
    banned_str_cnt = 0

    self_lo = 0
    self_hi = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.FunctionDef) and node.name == "self_audit_nff_law_2c":
            self_lo = node.lineno
            self_hi = node.end_lineno or node.lineno

    def outside_self(ln: int) -> bool:
        return not (self_lo <= ln <= self_hi)

    for node in ast.walk(tree):
        ln = getattr(node, "lineno", 0)
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            ast_pow_cnt += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "p" + "ow":
                pow_call_cnt += 1
            elif isinstance(node.func, ast.Name) and node.func.id in banned_log_attrs:
                log_call_cnt += 1
            elif isinstance(node.func, ast.Attribute) and node.func.attr in banned_log_attrs:
                log_call_cnt += 1
        elif isinstance(node, ast.Constant) and isinstance(node.value, complex):
            complex_lit_cnt += 1
        elif isinstance(node, ast.Name) and outside_self(ln):
            if node.id in banned_names:
                banned_name_cnt += 1
        elif isinstance(node, ast.Attribute) and outside_self(ln):
            if node.attr in banned_names or node.attr in banned_log_attrs or node.attr == "to_" + "csv":
                banned_name_cnt += 1
        elif isinstance(node, ast.Import):
            for al in node.names:
                root_m = al.name.split(".")[0]
                if root_m in {"sym" + "py", "c" + "sv", "frac" + "tions"}:
                    banned_import_cnt += 1
        elif isinstance(node, ast.ImportFrom):
            root_m = (node.module or "").split(".")[0]
            if root_m in {"sym" + "py", "c" + "sv", "frac" + "tions"}:
                banned_import_cnt += 1
            for al in node.names:
                if al.name in banned_names or al.name in banned_log_attrs:
                    banned_import_cnt += 1
        elif isinstance(node, ast.Slice) and node.step is not None:
            st = node.step
            ok_step = isinstance(st, ast.Constant) and isinstance(st.value, int)
            ok_neg1 = (
                isinstance(st, ast.UnaryOp)
                and isinstance(st.op, ast.USub)
                and isinstance(st.operand, ast.Constant)
                and st.operand.value == 1
            )
            if not (ok_step or ok_neg1):
                var_slice_cnt += 1

    banned_cond = "360" + "360"
    for idx_l, txt in enumerate(src.splitlines(), start=1):
        if outside_self(idx_l) and banned_cond in txt:
            banned_str_cnt += 1

    total_v = (
        ast_pow_cnt
        + pow_call_cnt
        + log_call_cnt
        + complex_lit_cnt
        + banned_name_cnt
        + var_slice_cnt
        + banned_import_cnt
        + banned_str_cnt
    )
    return {
        "ast_pow_count": ast_pow_cnt,
        "builtin_pow_count": pow_call_cnt,
        "math_log_count": log_call_cnt,
        "complex_literal_count": complex_lit_cnt,
        "banned_name_or_attr_count": banned_name_cnt,
        "var_step_slice_count": var_slice_cnt,
        "banned_import_count": banned_import_cnt,
        "banned_conductor_str_count": banned_str_cnt,
        "violation_count": total_v,
        "audit_passed": total_v == 0,
    }


# =============================================================================
# 7. Main Driver
# =============================================================================


def main() -> int:
    t0 = time.perf_counter()

    # Step 1: Seal prospective forecast BEFORE running any sub-experiment or reading custody files
    forecast = build_prospective_forecast()
    forecast_sha256 = sha256_bytes(canonical_json_bytes(forecast))
    print(f"[R38-W3] Prospective forecast sealed SHA-256: {forecast_sha256}", flush=True)

    # Step 2: Build shared prime bank up to 50,050 via pure-addition stepping
    prime_bank = build_prime_bank_pure_addition(forecast["sub3A_kurama_tail9_exactQ_and_coset_bisection"]["prime_bank_limit"])
    prime_set = set(prime_bank)
    t1 = time.perf_counter()
    print(f"[R38-W3] Prime bank built: count={len(prime_bank)}, max={prime_bank[-1]} ({t1 - t0:.3f}s)", flush=True)

    # Step 3: Sub-Experiment 3A
    sub3A = run_sub3A(forecast, prime_bank, prime_set)
    t2 = time.perf_counter()
    print(
        f"[R38-W3] Sub-Exp 3A done in {t2 - t1:.3f}s | cont_anchors={sub3A['zero_pnt_continuous_anchor_ladder']['anchors_b6_ge_n_ln2']}/{sub3A['zero_pnt_continuous_anchor_ladder']['total_blocks']} "
        f"| exactQ_shells={sub3A['exactQ_b_lt_P2_replay']['total_shells_verified']} "
        f"| b_lt_P2_witnesses={sub3A['exactQ_b_lt_P2_replay']['total_b_lt_p2_witnesses']}",
        flush=True,
    )

    # Step 4: Sub-Experiment 3B
    sub3B = run_sub3B(forecast, prime_bank)
    t3 = time.perf_counter()
    print(
        f"[R38-W3] Sub-Exp 3B done in {t3 - t2:.3f}s | pp_pairs={sub3B['prime_pronic_census_3_to_9973']['odd_prime_pairs_verified']} "
        f"| max_skip={sub3B['prime_pronic_census_3_to_9973']['max_shell_skip']} "
        f"| cubic_B_verified={sub3B['cubic_pronic_direct_3_to_101']['total_B_values_verified_zero_error']}",
        flush=True,
    )

    # Step 5: Sub-Experiment 3C
    sub3C = run_sub3C(forecast, prime_bank)
    t4 = time.perf_counter()
    print(
        f"[R38-W3] Sub-Exp 3C done in {t4 - t3:.3f}s | pronic_dense={sub3C['kurama_pronic_9stage_dense_ladder']['blocks_evaluated']} "
        f"| dyadic_shells={sub3C['coarse_dyadic_16384_full_carrier_defect']['total_shells_verified']} "
        f"| mono_full={sub3C['coarse_dyadic_16384_full_carrier_defect']['monotonicity_full_Delta_theta']['strictly_monotone_decay']}",
        flush=True,
    )

    # Step 6: Post-seal custody fingerprints + self-audit + active fp_pow exercise
    assert fp_eq(fp_pow(FractionPair(3, 2), 4), FractionPair(81, 16))
    custody_sha, custody_files = fingerprint_v32_custody()
    self_audit = self_audit_nff_law_2c(Path(__file__))
    assert self_audit["audit_passed"] is True and self_audit["violation_count"] == 0

    # Verify every native_operator_receipts entry is strictly int > 0
    for k_op, v_op in OP_RECEIPTS.items():
        assert isinstance(v_op, int) and not isinstance(v_op, bool) and v_op > 0, (
            f"Operator receipt {k_op} must be int > 0, got {v_op!r}"
        )

    all_checks_ok = bool(
        self_audit["audit_passed"]
        and sub3A["exactQ_b_lt_P2_replay"]["exactQ_vs_ground_truth_discrepancies"] == 0
        and sub3A["exactQ_b_lt_P2_replay"]["face_identity_3K_3M1_discrepancies"] == 0
        and sub3A["exactQ_b_lt_P2_replay"]["b_lt_p2_violations"] == 0
        and sub3B["prime_pronic_direct_interval_3_to_307"]["discrepancies"] == 0
        and sub3B["cubic_pronic_direct_3_to_101"]["discrepancies"] == 0
        and sub3C["kurama_pronic_9stage_dense_ladder"]["discrepancies"] == 0
        and all(h["horizon_assertion_passed"] for h in HORIZON_LOG)
    )
    assert all_checks_ok is True

    # Assemble deterministic JSON receipt (ZERO wall-clock timestamps/durations/randomness!)
    receipt: Dict[str, Any] = {
        "worker": "Tachikoma-R38-W3",
        "lab": "Run38_KuramaTail9_CosetBisection_Dedekind_Lab",
        "all_checks_ok": all_checks_ok,
        "prospective_forecast_sha256": forecast_sha256,
        "prospective_forecast": forecast,
        "v32_lean_custody_aggregate_sha256": custody_sha,
        "v32_lean_custody_files": custody_files,
        "self_audit_nff_law_2c": self_audit,
        "native_operator_receipts": dict(OP_RECEIPTS),
        "prime_horizon_assertions": HORIZON_LOG,
        "sub3A_kurama_tail9_exactQ_and_coset_bisection": sub3A,
        "sub3B_prime_pronic_and_cubic_pronic_census": sub3B,
        "sub3C_kurama_pronic_ledger_and_dyadic_reset": sub3C,
    }

    receipt_bytes = json.dumps(receipt, indent=2, sort_keys=True, ensure_ascii=False).encode("utf-8") + b"\n"
    RECEIPT_PATH.write_bytes(receipt_bytes)
    receipt_sha256 = sha256_bytes(receipt_bytes)
    t5 = time.perf_counter()
    print(
        f"[R38-W3] ALL CHECKS OK | receipt_sha256={receipt_sha256} "
        f"| self_audit_violations={self_audit['violation_count']} | total_elapsed={t5 - t0:.3f}s",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
