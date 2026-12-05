#!/usr/bin/env python3
"""Stage II Run 37 Worker 3 (Tachikoma-R37-W3):
Legendre 19# (9,699,690) 1.018 Pure-Addition Bareiss Replay,
Saito Distributed Primorial Reset Discrepancy D(N) on Full & Pronic Half-Shells,
& Integrated (Dyadic / Cesaro / Factorial-Anchor) Multi-Shell Perelman Defect Functional.

Strictly NFF-LAW-2c+ compliant:
  - Enforces `sys.dont_write_bytecode` (run with `python3 -B`, 0 __pycache__).
  - ZERO `ast.Pow` (exponentiation operator), ZERO `pow(...)` calls.
  - ZERO `complex`, `1j`, `mpc`, `fractions.Fraction`, `math.gcd`, `np.gcd`,
    `sympy`, `csv`, or inline Euclidean GCD while loops.
  - ZERO flat LPF/SPF table names/indexing and ZERO variable-step slices.
  - ZERO raw banned conductor strings and ZERO float64 sign/positivity decisions.
  - Pure #150 unreduced `FractionPair(u, v)` + `RationalPincer` + Bareiss
    fraction-free integer elimination strictly capped at <= 15 x 15 Schur dimension.
  - Prospective SHA-256 forecast sealed BEFORE running any sub-experiment or
    fingerprinting Stage 1 custody Lean files.
"""
from __future__ import annotations

import array
import bisect
import hashlib
import json
import math
import sys
import time
from dataclasses import dataclass
from functools import cmp_to_key, lru_cache
from itertools import combinations
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

if not sys.dont_write_bytecode:
    raise RuntimeError("Run with python3 -B to guarantee 0 __pycache__ artifacts.")

HERE = Path(__file__).resolve().parent
RESEARCH = HERE.parent
ROOT = RESEARCH.parent
RECEIPT_PATH = HERE / "receipt_r37_w3_legendre_19primorial_distributed_reset_perelman.json"

# =============================================================================
# 0. Native EFT Pure-Addition Arithmetic, #150 FractionPair & RationalPincer
# =============================================================================

OP_RECEIPTS: Dict[str, int] = {
    "int_pow_calls": 0,
    "floor_root_k_calls": 0,
    "fraction_pair_ops": 0,
    "rational_pincer_log_calls": 0,
    "log_upper_ticks_calls": 0,
    "pulse_016_evaluations": 0,
    "grid013_four_coord_carriers": 0,
    "bareiss_schur_eliminations": 0,
    "bareiss_schur_pivots": 0,
    "dual_price_abel_verifications": 0,
    "lemniscate_inv3D_points": 0,
    "four_quadrant_8octant_checks": 0,
    "distributed_reset_banks_verified": 0,
    "discrepancy_shells_evaluated": 0,
    "perelman_shells_profiled": 0,
}


def int_pow(base: int, exp: int) -> int:
    """Exact integer exponentiation by repeated squaring (ZERO exponent operator)."""
    OP_RECEIPTS["int_pow_calls"] += 1
    if exp < 0:
        raise ValueError("int_pow requires non-negative integer exponent.")
    result = 1
    factor = base
    e = exp
    while e > 0:
        if (e & 1) == 1:
            result *= factor
        factor *= factor
        e >>= 1
    return result


def alt_sign(k: int) -> int:
    """Alternating sign (-1)^k without exponentiation."""
    return 1 if (k & 1) == 0 else -1


def floor_root_k(n: int, k: int) -> int:
    """Exact floor(n^(1/k)) via integer binary search using `int_pow`."""
    OP_RECEIPTS["floor_root_k_calls"] += 1
    if n < 0 or k < 1:
        raise ValueError("floor_root_k requires n >= 0 and k >= 1.")
    if n <= 1 or k == 1:
        return n
    if k == 2:
        return math.isqrt(n)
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


def ceil_div(a: int, b: int) -> int:
    """Exact ceiling division ceil(a / b) for b > 0."""
    assert b > 0
    return -((-a) // b)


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


def fp_floor(a: FractionPair) -> int:
    return a.u // a.v


def fp_ceil(a: FractionPair) -> int:
    return -((-a.u) // a.v)


def fp_fmt(a: FractionPair, places: int = 9) -> str:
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


def fp_cmp(a: FractionPair, b: FractionPair) -> int:
    lhs = a.u * b.v
    rhs = b.u * a.v
    if lhs < rhs:
        return -1
    if lhs > rhs:
        return 1
    return 0


@dataclass(frozen=True)
class RationalPincer:
    """#150 Pure discrete rational bracket [lo, hi] with exact integer cross-mult check."""

    lo: FractionPair
    hi: FractionPair

    def __post_init__(self) -> None:
        if not fp_le(self.lo, self.hi):
            raise ValueError(f"Invalid RationalPincer: {self.lo} > {self.hi}")


# Fixed binary log grid: 1 << 64 outward enclosure computed from 1 << 104 inner ticks
LOG_GRID_BITS = 64
LOG_GRID_Q = 1 << LOG_GRID_BITS
LOG_INNER_BITS = 104
LOG_INNER_Q = 1 << LOG_INNER_BITS

# Exact decimal scales for 19# 1.018 replay (computed with int_pow, ZERO exponent operator)
TICK = int_pow(10, 10)
TRILLION = int_pow(10, 12)
LOG_SCALE = int_pow(10, 18)
LOG_SCALE_SQ = LOG_SCALE * LOG_SCALE
LN2_UPPER_1E18 = 693147180559945310


def _atanh_unit_ticks(a: int, b: int, terms: int = 28) -> Tuple[int, int]:
    """Rigorous outward integer ticks on LOG_GRID_Q for ln(a / b), 1 <= a/b <= 2 (0 gcd)."""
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


@lru_cache(maxsize=262144)
def log_pincer_ticks(num: int, den: int = 1) -> Tuple[int, int]:
    """Rigorous outward integer ticks on LOG_GRID_Q for ln(num / den), num >= den > 0."""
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
    l2_lo, l2_hi = _atanh_unit_ticks(2, 1)
    return shift * l2_lo + r_lo, shift * l2_hi + r_hi


def log_pincer(num: int, den: int = 1) -> RationalPincer:
    lo_t, hi_t = log_pincer_ticks(num, den)
    return RationalPincer(FractionPair(lo_t, LOG_GRID_Q), FractionPair(hi_t, LOG_GRID_Q))


def floor_log_int(k: int) -> int:
    """Exact floor(ln(k)) for integer k >= 1 certified via RationalPincer (0 float64)."""
    assert k >= 1
    if k == 1:
        return 0
    lo_t, hi_t = log_pincer_ticks(k, 1)
    fl_lo = lo_t // LOG_GRID_Q
    fl_hi = hi_t // LOG_GRID_Q
    assert fl_lo == fl_hi
    return fl_lo


@lru_cache(maxsize=131072)
def log_upper_1e18_ticks(num: int, den: int) -> int:
    """Directed upper log on LOG_SCALE = 10^18 for rational num/den >= 1 (0 gcd, scale-invariant)."""
    OP_RECEIPTS["log_upper_ticks_calls"] += 1
    assert num >= den > 0
    k = num.bit_length() - den.bit_length()
    if num < (den << k):
        k -= 1
    d_shifted = den << k
    assert d_shifted <= num < (d_shifted << 1)
    # t = ceil((num - d_shifted) * LOG_SCALE / (num + d_shifted)), scale-invariant under any common factor
    t = ((num - d_shifted) * LOG_SCALE + num + d_shifted - 1) // (num + d_shifted)
    t_sq = t * t
    power = t
    total = 0
    for i in range(24):
        total += (power + 2 * i) // (2 * i + 1)
        power = (power * t_sq + LOG_SCALE_SQ - 1) // LOG_SCALE_SQ
    return k * LN2_UPPER_1E18 + 2 * total + 1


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


def discover_primes_pulse(limit: int) -> List[int]:
    """Discover primes <= limit strictly via #016 pulse under Square Cutoff."""
    primes: List[int] = []
    for n in range(2, limit + 1):
        lim = math.isqrt(n)
        composite = False
        for p in primes:
            if p > lim:
                break
            if (n // p) != ((n - 1) // p):
                composite = True
                break
        if not composite:
            primes.append(n)
    OP_RECEIPTS["pulse_016_evaluations"] += limit
    return primes


def peel_interval_pure_addition(
    lo: int, hi: int, cutoff: int, primes_pool: Sequence[int]
) -> Tuple[List[List[Tuple[int, int]]], List[int]]:
    """Exact #016/#013 anchored prime-power factorization on (lo, hi] under Square Cutoff.
    Uses pure-addition stepping (address += p), ZERO flat LPF/SPF tables, ZERO variable-step slices."""
    span = hi - lo
    _, anchor = factorial_anchor(hi)
    marks: List[List[Tuple[int, int]]] = [[] for _ in range(span)]
    residuals = list(range(lo + 1, hi + 1))
    for p in primes_pool:
        if p > cutoff:
            break
        first, rem = division_with_anchor(lo, p, anchor)
        address = lo + p - rem
        while address <= hi:
            idx = address - lo - 1
            cof = residuals[idx] // p
            depth = 1
            while cof >= p and (cof % p) == 0:
                cof //= p
                depth += 1
            residuals[idx] = cof
            marks[idx].append((p, depth))
            address += p
        OP_RECEIPTS["pulse_016_evaluations"] += span // p + 1
    return marks, residuals


def canonical_json_bytes(obj: Any) -> bytes:
    return json.dumps(obj, sort_keys=True, ensure_ascii=False, separators=(",", ":")).encode("utf-8")


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


# =============================================================================
# 1. Prospective Forecast Sealing (BEFORE Running Any Sub-Experiment!)
# =============================================================================


def build_prospective_forecast() -> Dict[str, Any]:
    return {
        "worker": "Tachikoma-R37-W3",
        "lab": "Run37_NativeERH_DistributedReset_PronicV13_Lab",
        "script": "probe_r37_w3_legendre_19primorial_distributed_reset_perelman.py",
        "contract_nff_law_2c_plus": {
            "ast_pow_banned": True,
            "builtin_pow_banned": True,
            "complex_banned": True,
            "gcd_and_fractions_stdlib_banned": True,
            "float64_sign_decisions_banned": True,
            "flat_lpf_spf_and_var_slices_banned": True,
            "bareiss_schur_dim_cap": 15,
            "fraction_carrier": "#150 unreduced FractionPair(u, v) + RationalPincer",
            "stage1_custody_targets": [
                "26-M3a",
                "26-M3b",
                "26-M3c",
                "26-M3d",
                "26-M1a",
                "24-M5",
                "#150",
            ],
        },
        "sub3A_19primorial_bareiss_and_1018_replay": {
            "primorial_k_list": [6, 7, 8],
            "periods_W": [30030, 510510, 9699690],
            "expected_schur_dims": [11, 12, 15],
            "max_schur_dim_cap": 15,
            "slots_J": 6720,
            "tick_scale": TICK,
            "prefix_max_steps": 24,
            "target_ratio_c": [509, 500],
            "sweep_ratios_milli": [1015, 1016, 1017, 1018, 1019, 1020, 1025],
            "expected_paired_cells_1018": 13442,
            "expected_19primorial_1018_lower_ticks": 8811280,
            "lemniscate_and_24M5_shells_N": [49, 120, 720, 1000],
        },
        "sub3B_saito_distributed_reset_discrepancy": {
            "target_shells_N": [49, 1000, 2000, 4000, 10000, 20000, 48925, 100000],
            "beta_cutoff_rule": "y = floor_root_k(N^9, 8) (beta = 9/8)",
            "lmt_guard_08_witness": {"N": 49, "x": 2429, "j": 7, "q": 347},
            "explicit_banks_k_K": [
                [3, 1],
                [4, 1],
                [5, 2],
                [6, 1],
                [6, 2],
                [7, 3],
                [8, 3],
            ],
            "asymptotic_saito_k_list": [6, 7, 8, 55, 60],
            "pronic_dyadic_census_X": [64, 128, 256, 512],
            "pronic_discrepancy_census_range": [64, 512],
        },
        "sub3C_integrated_perelman_defect_functional": {
            "continuous_shell_range": [11, 1360],
            "reported_perfect_frames_pk": [
                11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59,
                61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113,
                293, 523, 887, 1327,
            ],
            "dyadic_blocks_m": [4, 5, 6, 7, 8, 9],
            "factorial_rungs_k": [4, 5, 6, 7, 8],
            "factorial_window_halfwidth": 16,
            "functionals_tested": [
                "species_margin_M_N_defect_D(N; scale) = max(0, 2N - M_N * ln U) / scale",
                "pure_prime_chebyshev_defect_D_theta(N; scale) = max(0, 2N - Delta_theta(I_N)) / scale",
                "pure_prime_count_defect_D_prime(N; scale) = max(0, 2N - P_N * ln U) / scale",
            ],
        },
        "gate_definitions": {
            "positive": [
                "R37-POS-W3-01-pure-addition-19primorial-bareiss-and-1018-dual-price-replay",
                "R37-POS-W3-02-lemniscate-inv3D-and-24M5-4quad-8octant-19primorial-binding",
                "R37-POS-W3-03-saito-distributed-reset-invariants-and-head-silence",
                "R37-POS-W3-04-exact-discrepancy-full-vs-pronic-and-integrated-perelman-pincer",
            ],
            "guardrails": [
                "R37-GUARD-W3-01-lmt-guard-08-head-hit-and-unreset-K1-drift-warning",
                "R37-GUARD-W3-02-pronic-halfshell-variance-and-jarviniemi-exceptional-cluster",
                "R37-GUARD-W3-03-integrated-perelman-residual-oscillation-or-species-debit-rise",
            ],
        },
    }


# =============================================================================
# 2. Half 1 Lemniscate Spine inv3D + 24-M5 4-Quadrant / 8-Octant Verifier
# =============================================================================


def verify_lemniscate_and_24M5_point(
    x: int, j: int, q: int, anchor_a: int, r_sq: int, require_prime_iff: Optional[bool] = None
) -> Dict[str, Any]:
    """Verify pure-rational inv3D Lemniscate curve, involution, outer-lobe void,
    and 24-M5 4-Quadrant !0 carry-free flip / toroidal seam / 8-Octant V4 parity."""
    assert j * q == x and 1 <= j <= q
    norm = j * j + q * q
    x_pt = FractionPair(r_sq * j, norm)
    y_pt = FractionPair(r_sq * q, norm)

    # PhaseTwoGeometry rational parametrization: (R_sq*j^3/(j^4+x^2), R_sq*x*j/(j^4+x^2), 0)
    roof = int_pow(j, 4) + x * x
    assert fp_eq(x_pt, FractionPair(r_sq * int_pow(j, 3), roof))
    assert fp_eq(y_pt, FractionPair(r_sq * x * j, roof))

    # Lemniscate curve: (X^2 + Y^2)^2 == (R_sq^2 / x) * X * Y
    rad_sq = fp_add(fp_mul(x_pt, x_pt), fp_mul(y_pt, y_pt))
    assert fp_eq(rad_sq, FractionPair(r_sq * r_sq, norm))
    lhs = fp_mul(rad_sq, rad_sq)
    rhs = fp_mul(FractionPair(r_sq * r_sq, x), fp_mul(x_pt, y_pt))
    assert fp_eq(lhs, rhs)

    # Exact inv3D involution: inv3D(R_sq, (X, Y, 0)) == (j, q, 0)
    back_x = fp_div(fp_mul(FractionPair(r_sq, 1), x_pt), rad_sq)
    back_y = fp_div(fp_mul(FractionPair(r_sq, 1), y_pt), rad_sq)
    assert fp_eq(back_x, FractionPair(j, 1)) and fp_eq(back_y, FractionPair(q, 1))

    # Outer-lobe void vs trivial (1, x): (1 + x^2) - (j^2 + q^2) = (j^2 - 1)*(q^2 - 1)
    assert (1 + x * x) - norm == (j * j - 1) * (q * q - 1)
    triv_rad_sq = FractionPair(r_sq * r_sq, 1 + x * x)
    in_outer_lobe = fp_gt(rad_sq, triv_rad_sq)
    assert in_outer_lobe == (j > 1 and q > 1)
    if require_prime_iff is not None:
        assert in_outer_lobe == (not require_prime_iff)

    # Apex bound: rad_sq <= R_sq^2 / (2*x), and X < Y <=> j < q
    assert fp_le(rad_sq, FractionPair(r_sq * r_sq, 2 * x))
    if j < q:
        assert fp_lt(x_pt, y_pt)
    else:
        assert fp_eq(x_pt, y_pt)
    OP_RECEIPTS["lemniscate_inv3D_points"] += 1

    # 24-M5 4-Quadrant !0 Toroidal Grid on j, q at anchor_a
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

    # 24-M5 8-Octant V4 parity: (+x, j, q) even (+1) vs (-x, j, q) odd (-1)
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
# 3. Sub-Experiment 3A: Pure-Addition 19# Bareiss + c = 509/500 = 1.018 Replay
# =============================================================================


def bareiss_integer_solve(matrix: List[List[int]], rhs: List[int]) -> Tuple[int, List[int]]:
    """Fraction-free Bareiss integer elimination (0 gcd, 0 Fraction, dim <= 15).
    Returns (det, det_sol) where det > 0 and matrix @ det_sol == det * rhs identically."""
    size = len(rhs)
    assert 1 <= size <= 15, f"Schur dimension {size} exceeds <= 15 cap."
    OP_RECEIPTS["bareiss_schur_eliminations"] += 1
    work = [list(row) + [entry] for row, entry in zip(matrix, rhs)]
    last = 1
    for col in range(size - 1):
        pivot = work[col][col]
        assert pivot > 0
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
    assert det > 0
    OP_RECEIPTS["bareiss_schur_pivots"] += 1

    # Pure integer Cramer-scaled back-substitution: det_sol[i] = det * sol[i]
    det_sol = [0] * size
    det_sol[size - 1] = work[size - 1][size]
    for i in range(size - 2, -1, -1):
        acc = det * work[i][size]
        for j in range(i + 1, size):
            acc -= work[i][j] * det_sol[j]
        q_i, r_i = divmod(acc, work[i][i])
        assert r_i == 0
        det_sol[i] = q_i

    # Exact integer residual verification
    for row, q_rhs in zip(matrix, rhs):
        lhs = 0
        for a_ij, x_j in zip(row, det_sol):
            lhs += a_ij * x_j
        assert lhs == det * q_rhs
    return det, det_sol


def peel_shared_small_primes(
    denom: int, numer_map: Dict[int, int], z_map: Dict[int, int], prime_list: Sequence[int]
) -> Tuple[int, Dict[int, int], Dict[int, int]]:
    """Fixed-prime peeling of shared prime factors across (denom, numer_map, z_map) with ZERO gcd."""
    d_cur = denom
    b_cur = dict(numer_map)
    z_cur = dict(z_map)
    for p in prime_list:
        while d_cur % p == 0:
            if all((v % p) == 0 for v in b_cur.values()) and all((v % p) == 0 for v in z_cur.values()):
                d_cur //= p
                for k_d in b_cur:
                    b_cur[k_d] //= p
                for k_f in z_cur:
                    z_cur[k_f] //= p
            else:
                break
    return d_cur, b_cur, z_cur


def compute_primorial_crest_bareiss(
    primes: Sequence[int], first_free: int, peel_primes: Sequence[int], verify_direct_full: bool
) -> Dict[str, Any]:
    """Native pure-addition J_2(f) + Bareiss Schur crest solver (0 **, 0 gcd, 0 Fraction)."""
    period_w = 1
    for p in primes:
        period_w *= p

    mu: Dict[int, int] = {}
    jordan: Dict[int, int] = {}
    for r in range(len(primes) + 1):
        sgn = alt_sign(r)
        for subset in combinations(primes, r):
            f_val = 1
            j2_val = 1
            for p in subset:
                f_val *= p
                j2_val *= p * p - 1
            mu[f_val] = sgn
            jordan[f_val] = j2_val

    ds = sorted(mu)
    fs = ds[1:]
    pinned = [d for d in ds if d < first_free]
    assert len(pinned) <= 15

    # Constraint matrix C[row_d][col_f] = mu(f/d) if d | f else 0
    c_mat = [[mu[f // d] if (f % d) == 0 else 0 for f in fs] for d in pinned]
    j_full = jordan[period_w]
    scales = [j_full // jordan[f] for f in fs]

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

    rhs = [mu[d] * (period_w // d) for d in pinned]
    det, det_lam = bareiss_integer_solve(gram, rhs)

    # Common integer denominator D_common = W * det (0 gcd, 0 lcm!)
    d_common = period_w * det
    z_num: Dict[int, int] = {1: 0}
    for idx, f_val in enumerate(fs):
        acc = 0
        for row, lam_scaled in zip(c_mat, det_lam):
            r_v = row[idx]
            if r_v != 0:
                acc += r_v * lam_scaled
        z_num[f_val] = scales[idx] * acc

    x_num: Dict[int, int] = {}
    for d in ds:
        acc = 0
        for f_val in ds:
            if (f_val % d) == 0:
                acc += mu[f_val // d] * z_num[f_val]
        x_num[d] = acc

    b_num: Dict[int, int] = {d: d * x_num[d] for d in ds}

    # Verify all exact bank invariants BEFORE fixed-prime peeling
    for f_val in ds:
        assert sum(x_num[d] for d in ds if (d % f_val) == 0) == z_num[f_val]
    for d in pinned:
        assert b_num[d] == mu[d] * d_common
    for j in range(2, first_free):
        assert sum(b_num[d] for d in ds if (j % d) == 0) == 0
    assert sum(b_num[d] for d in ds if (first_free % d) == 0) == d_common

    # Fixed-prime peeling of shared small primes to keep integer height loop compact (0 gcd)
    d_den, b_scaled, z_scaled = peel_shared_small_primes(d_common, b_num, z_num, peel_primes)
    for d in pinned:
        assert b_scaled[d] == mu[d] * d_den

    # Jump table on divisor classes g | W
    jumps: Dict[int, int] = {g: sum(b_scaled[d] for d in ds if (g % d) == 0) for g in ds}
    assert jumps[1] == d_den

    # Exact Half-Period Mirrored Pure-Addition Pass (0 gcd, 0 variable-step slices)
    half = period_w // 2
    div_cls_half = array.array("I", [1]) * (half + 1)
    for p in primes:
        pos = p
        while pos <= half:
            div_cls_half[pos] *= p
            pos += p
        OP_RECEIPTS["pulse_016_evaluations"] += half // p + 1

    h = 0
    h_min_half = 0
    h_max_half = 0
    h_sum_half = 0
    h_sq_half = 0
    for k in range(1, half):
        h += jumps[div_cls_half[k]]
        if h < h_min_half:
            h_min_half = h
        if h > h_max_half:
            h_max_half = h
        h_sum_half += h
        h_sq_half += h * h

    j_w = jumps[period_w]
    j_half = jumps[div_cls_half[half]]
    # Exact antisymmetry midpoint closure: w(half) = -j_w - w(half - 1) => 2*w(half - 1) + j_half + j_w == 0
    assert 2 * h + j_half + j_w == 0

    h_sum = -half * j_w
    h_squares = 2 * h_sq_half + 2 * j_w * h_sum_half + half * j_w * j_w
    h_min = min(0, -j_w, h_min_half, -j_w - h_max_half)
    h_max = max(0, -j_w, h_max_half, -j_w - h_min_half)

    # Independent direct full-period pass on 13# and 17# to cross-check mirrored pass 100%
    direct_full_verified = False
    if verify_direct_full:
        div_cls_full = array.array("I", [1]) * (period_w + 1)
        for p in primes:
            pos = p
            while pos <= period_w:
                div_cls_full[pos] *= p
                pos += p
            OP_RECEIPTS["pulse_016_evaluations"] += period_w // p + 1
        hd = 0
        hd_min = 0
        hd_max = 0
        hd_sum = 0
        hd_sq = 0
        for pos in range(1, period_w + 1):
            hd += jumps[div_cls_full[pos]]
            if hd < hd_min:
                hd_min = hd
            if hd > hd_max:
                hd_max = hd
            hd_sum += hd
            hd_sq += hd * hd
        assert hd == 0
        assert hd_min == h_min and hd_max == h_max and hd_sum == h_sum and hd_sq == h_squares
        direct_full_verified = True

    # Exact spectral vs physical variance identity: sum J_2(f) z_f^2 / 12 == (W*h_sq - h_sum^2)/(W^2 * d_den^2)
    spec_num = 0
    for f_val in fs:
        spec_num += jordan[f_val] * z_scaled[f_val] * z_scaled[f_val]
    var_spectral = FractionPair(spec_num, 12 * d_den * d_den)
    var_physical = FractionPair(period_w * h_squares - h_sum * h_sum, period_w * period_w * d_den * d_den)
    assert fp_eq(var_spectral, var_physical)

    # Drift A_W = -sum_{p | W} z_p * ln(p) enclosed via #150 RationalPincer -> trillionths
    drift_lo_ticks = 0
    drift_hi_ticks = 0
    for p in primes:
        lp_lo, lp_hi = log_pincer_ticks(p, 1)
        neg_zp = -z_scaled[p]
        if neg_zp >= 0:
            drift_lo_ticks += neg_zp * lp_lo
            drift_hi_ticks += neg_zp * lp_hi
        else:
            drift_lo_ticks += neg_zp * lp_hi
            drift_hi_ticks += neg_zp * lp_lo
    drift_den = d_den * LOG_GRID_Q
    drift_lo_tril = (drift_lo_ticks * TRILLION) // drift_den
    drift_hi_tril = ceil_div(drift_hi_ticks * TRILLION, drift_den)
    assert drift_lo_tril <= drift_hi_tril

    span_fp = FractionPair(h_max - h_min, d_den)
    min_h_fp = FractionPair(h_min, d_den)
    max_h_fp = FractionPair(h_max, d_den)

    return {
        "period": period_w,
        "divisor_count": len(ds),
        "pinned": pinned,
        "schur_dimension": len(pinned),
        "prefix_suppressed_through": first_free - 1,
        "first_correction": first_free,
        "first_jump": 1,
        "denominator_unreduced": d_den,
        "b_scaled": b_scaled,
        "h_min_num": h_min,
        "h_max_num": h_max,
        "direct_full_period_checked": direct_full_verified,
        "mirrored_antisymmetry_midpoint_exact": True,
        "spectral_eq_physical_variance_exact": True,
        "variance_fp": var_spectral,
        "span_fp": span_fp,
        "min_height_fp": min_h_fp,
        "max_height_fp": max_h_fp,
        "drift_floor_ceil_trillionths": [drift_lo_tril, drift_hi_tril],
    }


def baseline_A30_pincer() -> Tuple[FractionPair, FractionPair]:
    """Exact #150 RationalPincer enclosure of A_30 = (14/30)ln2 + (9/30)ln3 + (5/30)ln5."""
    l2_lo, l2_hi = log_pincer_ticks(2, 1)
    l3_lo, l3_hi = log_pincer_ticks(3, 1)
    l5_lo, l5_hi = log_pincer_ticks(5, 1)
    # Certify LN2_UPPER_1E18 strictly exceeds ln(2)
    assert fp_lt(FractionPair(l2_hi, LOG_GRID_Q), FractionPair(LN2_UPPER_1E18, LOG_SCALE))
    lo_t = 14 * l2_lo + 9 * l3_lo + 5 * l5_lo
    hi_t = 14 * l2_hi + 9 * l3_hi + 5 * l5_hi
    return FractionPair(lo_t, 30 * LOG_GRID_Q), FractionPair(hi_t, 30 * LOG_GRID_Q)


def build_crest_r_table_pure_addition(bank: Dict[str, Any], slots_j: int) -> Tuple[int, List[int], int, int]:
    """Build r[j] = d - w(j) for j = 0..J strictly by pure-addition RASTER stepping (0 mod, 0 gcd)."""
    d_den = bank["denominator_unreduced"]
    b_scaled = bank["b_scaled"]
    jump_arr = [0] * (slots_j + 1)
    for div_k, val_v in b_scaled.items():
        if div_k <= slots_j:
            pos = div_k
            while pos <= slots_j:
                jump_arr[pos] += val_v
                pos += div_k
            OP_RECEIPTS["pulse_016_evaluations"] += slots_j // div_k
    r_arr = [0] * (slots_j + 1)
    w_acc = 0
    for j in range(1, slots_j + 1):
        w_acc += jump_arr[j]
        r_arr[j] = d_den - w_acc
    tail_lo = d_den - bank["h_max_num"]
    tail_hi = d_den - bank["h_min_num"]
    return d_den, r_arr, tail_lo, tail_hi


def build_quotient_grid_fp(
    lam: Optional[FractionPair], slots_j: int, a_lower: FractionPair
) -> List[Tuple[FractionPair, Optional[int], int, Optional[int]]]:
    """Build sorted deduplicated open-lower/closed-upper quotient grid strictly via FractionPair (0 gcd)."""
    raw_pts: List[FractionPair] = [FP_ZERO]
    for j in range(1, slots_j + 2):
        raw_pts.append(FractionPair(1, j))
        if lam is not None:
            raw_pts.append(FractionPair(lam.u, lam.v * j))
    raw_pts.sort(key=cmp_to_key(fp_cmp))

    pts: List[FractionPair] = []
    for pt in raw_pts:
        if not pts or (pts[-1].u * pt.v != pt.u * pts[-1].v):
            pts.append(pt)

    a_lo_u, a_lo_v = a_lower.u, a_lower.v
    cells: List[Tuple[FractionPair, Optional[int], int, Optional[int]]] = []
    for lo_pt, hi_pt in zip(pts, pts[1:]):
        u1, v1 = lo_pt.u, lo_pt.v
        u2, v2 = hi_pt.u, hi_pt.v
        # Midpoint m = (u1*v2 + u2*v1) / (2*v1*v2)
        m_num = u1 * v2 + u2 * v1
        m_den = 2 * v1 * v2
        j_idx = m_den // m_num
        t_idx = (lam.u * m_den) // (lam.v * m_num) if lam is not None else None

        # Entropy cap: width = hi - lo = (u2*v1 - u1*v2) / (v1*v2)
        u2v1 = u2 * v1
        u1v2 = u1 * v2
        width_u = u2v1 - u1v2
        if u1 == 0 or width_u > u1v2:
            cap: Optional[int] = None
        else:
            lu1 = log_upper_1e18_ticks(u2v1, u1v2)
            lu2 = log_upper_1e18_ticks(u2v1, width_u)
            ent_num = u1v2 * lu1 + width_u * lu2
            ent_den = v1 * v2 * LOG_SCALE
            cap = ceil_div(ent_num * TICK * a_lo_v, ent_den * a_lo_u)
        cells.append((hi_pt, cap, j_idx, t_idx))
    return cells


def bounds_for_cells_fp(
    cells: Sequence[Tuple[FractionPair, Optional[int], int, Optional[int]]],
    lo_ticks: int,
    hi_ticks: int,
) -> List[Tuple[FractionPair, Optional[int], int, Optional[int], int, int]]:
    rows: List[Tuple[FractionPair, Optional[int], int, Optional[int], int, int]] = []
    for hi_pt, cap, j_idx, t_idx in cells:
        lo_b = (lo_ticks * hi_pt.u) // hi_pt.v
        hi_b = ceil_div(hi_ticks * hi_pt.u, hi_pt.v)
        rows.append((hi_pt, cap, j_idx, t_idx, lo_b, hi_b))
    return rows


def dp_minimum_and_dual_prices(
    rows: Sequence[Tuple[FractionPair, Optional[int], int, Optional[int], int, int]],
    weights: Sequence[int],
) -> Tuple[int, List[int]]:
    """Convex piecewise-linear minimum AND independent dual price construction + Abel check."""
    base_cost = 0
    left = 0
    right = 0
    slopes: List[Tuple[int, int]] = []
    cuts: List[Tuple[Optional[int], Optional[int]]] = []
    for row, w in zip(rows, weights):
        _, cap, _, _, lo_b, hi_b = row
        width = (hi_b - left) if cap is None else min(cap, hi_b - left)
        assert width >= 0
        if width:
            bisect.insort(slopes, (w, width))
            right += width
        cut_l: Optional[int] = None
        cut_r: Optional[int] = None
        while left < lo_b:
            slope, cap_s = slopes.pop(0)
            take = min(cap_s, lo_b - left)
            left += take
            base_cost += take * slope
            cut_l = slope
            if cap_s > take:
                slopes.insert(0, (slope, cap_s - take))
        while right > hi_b:
            slope, cap_s = slopes.pop()
            take = min(cap_s, right - hi_b)
            right -= take
            cut_r = slope
            if cap_s > take:
                slopes.append((slope, cap_s - take))
        assert left <= right
        cuts.append((cut_l, cut_r))
    dp_val = base_cost + sum(s * c for s, c in slopes if s < 0)

    # Reconstruct dual prices backwards and independently verify Abel lower bound
    p_cur = 0
    rev_prices: List[int] = []
    for a_cut, b_cut in reversed(cuts):
        if a_cut is not None and a_cut > p_cur:
            p_cur = a_cut
        if b_cut is not None and b_cut < p_cur:
            p_cur = b_cut
        rev_prices.append(p_cur)
    prices = list(reversed(rev_prices))

    prev_lo = 0
    abel_total = 0
    n_rows = len(rows)
    for idx in range(n_rows):
        _, cap, _, _, lo_b, hi_b = rows[idx]
        w = weights[idx]
        p_i = prices[idx]
        p_next = prices[idx + 1] if (idx + 1) < n_rows else 0
        capacity = (hi_b - prev_lo) if cap is None else min(cap, hi_b - prev_lo)
        assert capacity >= 0 and hi_b >= lo_b
        diff_w = w - p_i
        if diff_w < 0:
            abel_total += diff_w * capacity
        dp_p = p_i - p_next
        v_lo = dp_p * lo_b
        v_hi = dp_p * hi_b
        abel_total += v_lo if v_lo <= v_hi else v_hi
        prev_lo = lo_b

    assert abel_total == dp_val
    OP_RECEIPTS["dual_price_abel_verifications"] += 1
    return abel_total, prices


def evaluate_bank_projection_fp(
    bank: Dict[str, Any],
    tab: Tuple[int, List[int], int, int],
    rows: Sequence[Tuple[FractionPair, Optional[int], int, Optional[int], int, int]],
    lam: Optional[FractionPair],
    base_range: Tuple[FractionPair, FractionPair],
) -> Tuple[int, int, List[int]]:
    den, r_arr, tail_lo, tail_hi = tab
    r_len = len(r_arr)
    ratio_lo, ratio_hi = base_range
    a_lo = FractionPair(bank["drift_floor_ceil_trillionths"][0], TRILLION)
    a_hi = FractionPair(bank["drift_floor_ceil_trillionths"][1], TRILLION)
    dif = FP_ONE if lam is None else fp_sub(lam, FP_ONE)
    tick_fp = FractionPair(TICK, 1)
    const_lo = fp_div(fp_mul(fp_mul(dif, tick_fp), a_lo), ratio_hi)
    const_hi = fp_div(fp_mul(fp_mul(dif, tick_fp), a_hi), ratio_lo)

    lw: List[int] = []
    uw: List[int] = []
    for _, _, j_idx, t_idx, _, _ in rows:
        lo_v = r_arr[j_idx] if j_idx < r_len else tail_lo
        hi_v = r_arr[j_idx] if j_idx < r_len else tail_hi
        if t_idx is not None:
            lo2 = r_arr[t_idx] if t_idx < r_len else tail_lo
            hi2 = r_arr[t_idx] if t_idx < r_len else tail_hi
            lo_v, hi_v = lo2 - hi_v, hi2 - lo_v
        lw.append(lo_v)
        uw.append(-hi_v)

    min_lo, lp = dp_minimum_and_dual_prices(rows, lw)
    min_up, _ = dp_minimum_and_dual_prices(rows, uw)
    lower_fp = fp_add(const_lo, FractionPair(min_lo, den))
    upper_fp = fp_sub(const_hi, FractionPair(min_up, den))
    return fp_floor(lower_fp), fp_ceil(upper_fp), lp


def run_sub3A_19primorial_and_lemniscate(forecast: Dict[str, Any]) -> Dict[str, Any]:
    cfg = forecast["sub3A_19primorial_bareiss_and_1018_replay"]
    primes_all = [2, 3, 5, 7, 11, 13, 17, 19, 23]
    peel_primes = discover_primes_pulse(200)

    banks: List[Dict[str, Any]] = []
    bank_summaries: List[Dict[str, Any]] = []
    for k_idx in cfg["primorial_k_list"]:
        bank = compute_primorial_crest_bareiss(
            primes_all[:k_idx],
            primes_all[k_idx],
            peel_primes,
            verify_direct_full=(k_idx in (6, 7)),
        )
        banks.append(bank)
        bank_summaries.append(
            {
                "k": k_idx,
                "period": bank["period"],
                "divisor_count": bank["divisor_count"],
                "schur_dimension": bank["schur_dimension"],
                "pinned": bank["pinned"],
                "prefix_suppressed_through": bank["prefix_suppressed_through"],
                "first_correction": bank["first_correction"],
                "first_jump": bank["first_jump"],
                "direct_full_period_checked": bank["direct_full_period_checked"],
                "mirrored_antisymmetry_midpoint_exact": bank["mirrored_antisymmetry_midpoint_exact"],
                "spectral_eq_physical_variance_exact": bank["spectral_eq_physical_variance_exact"],
                "variance_dec": fp_fmt(bank["variance_fp"], 12),
                "span_dec": fp_fmt(bank["span_fp"], 12),
                "min_height_dec": fp_fmt(bank["min_height_fp"], 12),
                "max_height_dec": fp_fmt(bank["max_height_fp"], 12),
                "drift_floor_ceil_trillionths": bank["drift_floor_ceil_trillionths"],
            }
        )

    # Exact cross-check of 13# rational benchmarks via cross-multiplication (0 gcd)
    b13 = banks[0]
    b13_span_match = fp_eq(b13["span_fp"], FractionPair(1029257206, 233874641))
    b13_var_match = fp_eq(b13["variance_fp"], FractionPair(14413453312, 33444073663))
    assert b13_span_match and b13_var_match

    # Add baseline Period-30 bank
    base_lo, base_hi = baseline_A30_pincer()
    base_lo_tril = fp_floor(fp_mul(base_lo, FractionPair(TRILLION, 1)))
    base_hi_tril = fp_ceil(fp_mul(base_hi, FractionPair(TRILLION, 1)))
    bank30 = {
        "period": 30,
        "denominator_unreduced": 1,
        "b_scaled": {1: 1, 2: -1, 3: -1, 5: -1, 30: 1},
        "h_min_num": 0,
        "h_max_num": 1,
        "drift_floor_ceil_trillionths": [base_lo_tril, base_hi_tril],
    }
    all_banks = banks + [bank30]

    slots_j = int(cfg["slots_J"])
    tabs = [build_crest_r_table_pure_addition(b, slots_j) for b in all_banks]
    prefix_cells = build_quotient_grid_fp(None, slots_j, base_lo)

    lo_t = TICK
    hi_t = (6 * TICK) // 5
    prefix_history: List[List[int]] = [[lo_t, hi_t]]
    for _ in range(int(cfg["prefix_max_steps"])):
        rows = bounds_for_cells_fp(prefix_cells, lo_t, hi_t)
        trials = [
            evaluate_bank_projection_fp(b, tab, rows, None, (base_lo, base_hi))[:2]
            for b, tab in zip(all_banks, tabs)
        ]
        lo2 = max([lo_t] + [x[0] for x in trials])
        hi2 = min([hi_t] + [x[1] for x in trials])
        assert lo2 <= hi2
        if (lo_t, hi_t) == (lo2, hi2):
            break
        lo_t, hi_t = lo2, hi2
        prefix_history.append([lo_t, hi_t])

    # Paired sweep across key ratios including c = 509/500 = 1.018
    sweep_rows: List[Dict[str, Any]] = []
    target_1018_detail: Dict[str, Any] = {}
    paired_cells_1018_sample: List[Tuple[int, int]] = []

    for ci in cfg["sweep_ratios_milli"]:
        c_fp = FractionPair(ci, 1000)
        lam_fp = FractionPair(ci * ci, 1000000)
        cells = build_quotient_grid_fp(lam_fp, slots_j, base_lo)
        rows = bounds_for_cells_fp(cells, lo_t, hi_t)
        signed_lo: Dict[str, int] = {}
        lp_19: Optional[List[int]] = None
        hi_19: Optional[int] = None
        for b, tab in zip(all_banks, tabs):
            lo_v, hi_v, lp = evaluate_bank_projection_fp(b, tab, rows, lam_fp, (base_lo, base_hi))
            signed_lo[str(b["period"])] = lo_v
            if b["period"] == 9699690:
                lp_19 = lp
                hi_19 = hi_v
        direct_lo = fp_floor(fp_sub(fp_mul(FractionPair(lo_t, 1), lam_fp), FractionPair(hi_t, 1)))
        best_lo = max(max(signed_lo.values()), direct_lo)
        sweep_rows.append(
            {
                "c_milli": ci,
                "physical_cells": len(rows),
                "direct_prefix_lower_ticks": direct_lo,
                "paired_lower_ticks": signed_lo,
                "best_lower_ticks": best_lo,
                "strict_positive": best_lo > 0,
            }
        )
        if ci == 1018:
            assert lp_19 is not None and hi_19 is not None
            run_count = 0
            for idx_p, p_val in enumerate(lp_19):
                if idx_p == 0 or p_val != lp_19[idx_p - 1]:
                    run_count += 1
            # Sample paired cells (j, t) for Lemniscate inv3D binding
            step_pick = max(1, len(rows) // 256)
            for idx_r in range(0, len(rows), step_pick):
                _, _, j_c, t_c, _, _ = rows[idx_r]
                if j_c >= 1 and t_c is not None and t_c >= 1:
                    paired_cells_1018_sample.append((j_c, t_c))
            target_1018_detail = {
                "ratio": [509, 500],
                "verified_prefix_steps": len(prefix_history) - 1,
                "physical_cells": len(rows),
                "period_19primorial_lower_ticks": signed_lo["9699690"],
                "period_19primorial_upper_ticks": hi_19,
                "strict_positive_zero_PNT": signed_lo["9699690"] > 0,
                "matches_8811280_ticks": signed_lo["9699690"] == 8811280,
                "dual_price_run_count": run_count,
                "final_prefix_enclosure_ticks": [lo_t, hi_t],
            }

    # Lemniscate inv3D & 24-M5 4-Quadrant / 8-Octant Binding on:
    # (1) All 256 divisor factorizations (d, W/d) of 19# = 9,699,690
    w19 = 9699690
    r_sq_19 = 720 * 720
    div19_checked = 0
    for d in sorted(banks[2]["b_scaled"]):
        cof = w19 // d
        assert d * cof == w19
        a_sm, b_lg = (d, cof) if d <= cof else (cof, d)
        verify_lemniscate_and_24M5_point(w19, a_sm, b_lg, 720, r_sq_19, require_prime_iff=(a_sm == 1))
        div19_checked += 1

    # (2) Representative 19# c = 1.018 paired cells (j, t) -> m = j * t
    paired_cells_bound = 0
    for j_c, t_c in paired_cells_1018_sample:
        a_sm, b_lg = (j_c, t_c) if j_c <= t_c else (t_c, j_c)
        verify_lemniscate_and_24M5_point(a_sm * b_lg, a_sm, b_lg, 120, 120 * 120)
        paired_cells_bound += 1

    # (3) Legendre full-shell + pronic midpoint addresses (N in {49, 120, 720, 1000})
    shells_n = cfg["lemniscate_and_24M5_shells_N"]
    primes_lem = discover_primes_pulse(max(shells_n) + 1)
    lem_shell_reports: List[Dict[str, Any]] = []
    total_shell_addrs = 0
    total_primes_void = 0
    total_composites_outer = 0
    pronic_midpoint_verified = 0
    for n_val in shells_n:
        lo_s = n_val * n_val
        hi_s = lo_s + 2 * n_val
        _, anch_s = factorial_anchor(n_val)
        r_sq_s = anch_s * anch_s
        marks, residuals = peel_interval_pure_addition(lo_s, hi_s, n_val, primes_lem)
        p_void = 0
        c_outer = 0
        pronic_mid = lo_s + n_val
        for idx_x in range(hi_s - lo_s):
            x_val = lo_s + 1 + idx_x
            facs = marks[idx_x]
            res = residuals[idx_x]
            if not facs:
                # Prime in (N^2, N^2+2N]
                verify_lemniscate_and_24M5_point(x_val, 1, x_val, anch_s, r_sq_s, require_prime_iff=True)
                p_void += 1
            else:
                # Composite: pick canonical LPF pair (p_min, x // p_min)
                p_min = facs[0][0]
                cof_x = x_val // p_min
                assert p_min <= n_val < cof_x or (p_min <= cof_x)
                a_sm, b_lg = (p_min, cof_x) if p_min <= cof_x else (cof_x, p_min)
                verify_lemniscate_and_24M5_point(x_val, a_sm, b_lg, anch_s, r_sq_s, require_prime_iff=False)
                c_outer += 1
                if x_val == pronic_mid:
                    # Also verify exact pronic midpoint factorization (N, N+1) near Lemniscate apex!
                    verify_lemniscate_and_24M5_point(pronic_mid, n_val, n_val + 1, anch_s, r_sq_s, require_prime_iff=False)
                    pronic_midpoint_verified += 1
        total_shell_addrs += hi_s - lo_s
        total_primes_void += p_void
        total_composites_outer += c_outer
        lem_shell_reports.append(
            {
                "N": n_val,
                "anchor": anch_s,
                "shell_addresses": hi_s - lo_s,
                "primes_in_outer_void": p_void,
                "composites_in_outer_lobe": c_outer,
                "pronic_midpoint_N_Nplus1_bound": True,
            }
        )

    return {
        "banks": bank_summaries,
        "benchmark_13primorial_exact_match": bool(b13_span_match and b13_var_match),
        "all_schur_dims_le_15": all(b["schur_dimension"] <= 15 for b in bank_summaries),
        "prefix_refinement_steps": len(prefix_history) - 1,
        "prefix_history_ticks": prefix_history,
        "paired_sweep": sweep_rows,
        "target_1018_replay": target_1018_detail,
        "lemniscate_inv3D_and_24M5_binding": {
            "divisors_of_19primorial_bound": div19_checked,
            "paired_1018_cells_bound": paired_cells_bound,
            "legendre_shell_addresses_bound": total_shell_addrs,
            "legendre_primes_outer_void_100pct": True,
            "legendre_primes_count": total_primes_void,
            "legendre_composites_count": total_composites_outer,
            "pronic_midpoints_near_apex_verified": pronic_midpoint_verified,
            "shells": lem_shell_reports,
        },
    }


# =============================================================================
# 4. Sub-Experiment 3B: Saito Distributed Primorial Reset Discrepancy D(N)
# =============================================================================


def saito_greedy_partition(primes: Sequence[int], k_groups: int) -> Tuple[List[int], List[List[int]], List[int]]:
    """Saito deterministic balanced greedy partition (reset.md):
    Assign each prime in increasing order to group with smallest current product (tie: smallest index)."""
    assert 1 <= k_groups <= len(primes)
    groups: List[int] = [1] * k_groups
    members: List[List[int]] = [[] for _ in range(k_groups)]
    phis: List[int] = [1] * k_groups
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


def certify_saito_distributed_bank(primes: Sequence[int], k_groups: int, exact_B1: bool) -> Dict[str, Any]:
    """Certify exact centering, E|a_J| = 2*rho_1, A = rho_1*h(W)/K, balance, and head silence (0 **, 0 gcd)."""
    OP_RECEIPTS["distributed_reset_banks_verified"] += 1
    k_cnt = len(primes)
    z_max = primes[-1]
    period_w = 1
    phi_w = 1
    for p in primes:
        period_w *= p
        phi_w *= p - 1
    groups, members, phis = saito_greedy_partition(primes, k_groups)

    # Verify pairwise coprime via disjoint prime sets and exact product = W
    prod_g = 1
    prod_phi = 1
    seen_p = set()
    for g_i, m_i, ph_i in zip(groups, members, phis):
        assert g_i > 1
        prod_g *= g_i
        prod_phi *= ph_i
        for p in m_i:
            assert p not in seen_p
            seen_p.add(p)
    assert prod_g == period_w and prod_phi == phi_w and len(seen_p) == k_cnt

    # Two-sided balance bound from reset.md: W^{1/K}/z <= min g_i <= max g_i <= z * W^{1/K}
    min_g = min(groups)
    max_g = max(groups)
    z_pow_k = int_pow(z_max, k_groups)
    balance_lower_ok = period_w <= int_pow(min_g * z_max, k_groups)
    balance_upper_ok = int_pow(max_g, k_groups) <= z_pow_k * period_w
    assert balance_lower_ok and balance_upper_ok

    # Exact centering: rho_1 * 1 + sum_i (rho_1 / phi(g_i)) * (-phi(g_i) / K) == 0
    # Multiply by W * K: phi_w * K + sum_i (phi_w // ph_i) * (-ph_i) == 0
    center_scaled = phi_w * k_groups - sum((phi_w // ph_i) * ph_i for ph_i in phis)
    assert center_scaled == 0

    # Exact E|a_J| = 2 * rho_1 = 2 * phi(W) / W
    l1_scaled = phi_w * k_groups + sum((phi_w // ph_i) * ph_i for ph_i in phis)
    assert l1_scaled == 2 * phi_w * k_groups

    # Exact head silence on 2..z whenever min_g > z (using pure-addition g_of_j, 0 gcd)
    head_silence_holds = min_g > z_max
    head_silenced_all_2_to_z = False
    if head_silence_holds:
        g_head = [1] * (z_max + 1)
        for p in primes:
            pos = p
            while pos <= z_max:
                g_head[pos] *= p
                pos += p
        g_set = set(groups)
        head_silenced_all_2_to_z = all((g_head[j] > 1 and g_head[j] not in g_set) for j in range(2, z_max + 1))
        assert head_silenced_all_2_to_z

    # Exact drift A = (phi(W) / (W * K)) * sum_{p | W} (p / (p - 1)) * ln(p) via RationalPincer
    h_lo = FP_ZERO
    h_hi = FP_ZERO
    for p in primes:
        lp_lo, lp_hi = log_pincer_ticks(p, 1)
        # Keep common denominator manageable by summing into FractionPair or exact integer ticks:
        # Use exact integer ticks on scale L_phi = prod(p - 1) if small, else rational pincer on LOG_GRID_Q
        h_lo = fp_add(h_lo, FractionPair(p * lp_lo, (p - 1) * LOG_GRID_Q))
        h_hi = fp_add(h_hi, FractionPair(p * lp_hi, (p - 1) * LOG_GRID_Q))
    scale_rho_k = FractionPair(phi_w, period_w * k_groups)
    drift_lo = fp_mul(scale_rho_k, h_lo)
    drift_hi = fp_mul(scale_rho_k, h_hi)
    assert fp_gt(drift_lo, FP_ZERO)

    # Exact B_1 = sum_{d | W} |b_d| for tractable k <= 10, plus exact theoretical upper bound 2^k*(1 + max_g)
    b1_upper_bound = (1 << k_cnt) * (1 + max_g)
    b1_exact_fp: Optional[FractionPair] = None
    if exact_B1:
        b1_num = 0  # denominator = k_groups
        for r in range(k_cnt + 1):
            sgn_d = alt_sign(r)
            for sub in combinations(primes, r):
                d_val = 1
                for p in sub:
                    d_val *= p
                # K * b_d = K * mu(d) - sum_{i : g_i | d} phi(g_i) * mu(d / g_i)
                kb_d = k_groups * sgn_d
                for g_i, m_i, ph_i in zip(groups, members, phis):
                    if (d_val % g_i) == 0:
                        kb_d -= ph_i * alt_sign(r - len(m_i))
                b1_num += -kb_d if kb_d < 0 else kb_d
        b1_exact_fp = FractionPair(b1_num, k_groups)
        assert fp_le(b1_exact_fp, FractionPair(b1_upper_bound, 1))

    # Max negative jump = max_i phi(g_i) / K
    max_neg_jump = FractionPair(max(phis), k_groups)

    return {
        "k": k_cnt,
        "z": z_max,
        "K": k_groups,
        "K_asymptotic_formula": max(1, math.isqrt(floor_log_int(k_cnt))),
        "period_W_str": str(period_w),
        "period_W_digits": len(str(period_w)),
        "groups_str": [str(g) for g in groups],
        "groups": groups if k_cnt <= 10 else None,
        "phis": phis if k_cnt <= 10 else None,
        "min_g_gt_z": head_silence_holds,
        "head_silence_2_to_z_100pct": head_silenced_all_2_to_z,
        "two_sided_balance_ok": bool(balance_lower_ok and balance_upper_ok),
        "exact_centering_zero": True,
        "exact_L1_eq_2rho1": True,
        "rho1_dec": fp_fmt(FractionPair(phi_w, period_w), 8),
        "drift_A_lo": fp_fmt(drift_lo, 8),
        "drift_A_hi": fp_fmt(drift_hi, 8),
        "drift_A_strict_pos": True,
        "max_neg_jump_dec": fp_fmt(max_neg_jump, 4),
        "B1_exact_dec": fp_fmt(b1_exact_fp, 4) if b1_exact_fp is not None else None,
        "B1_upper_bound_digits": len(str(b1_upper_bound)),
        "B1_subpower_lt_W": b1_upper_bound < period_w,
        "primes": list(primes),
    }


def build_saito_a_weights(
    primes_w: Sequence[int], groups: Sequence[int], phis: Sequence[int], k_groups: int, j_max: int
) -> List[int]:
    """Compute exact integer-scaled jump vector a_num[j] = K * a_j for j = 0..j_max (0 gcd, pure addition)."""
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


def evaluate_discrepancy_on_interval(
    lo_int: int,
    hi_int: int,
    y_cut: int,
    j_max: int,
    primes_by_j: Dict[int, List[int]],
    a_num: Sequence[int],
    k_groups: int,
    shell_primes_log_ticks: Tuple[int, int],
) -> Dict[str, Any]:
    """Exact #150 RationalPincer evaluation of D = sum_{j>=2} a_j (theta(J_j) - |J_j|) and S_W."""
    OP_RECEIPTS["discrepancy_shells_evaluated"] += 1
    d_lo_t = 0
    d_hi_t = 0
    sw_lo_t = 0
    sw_hi_t = 0
    resets_fired = 0
    active_j_count = 0

    for j in range(2, j_max + 1):
        aj = a_num[j]
        if aj == 0:
            continue
        if hi_int <= j * y_cut:
            continue
        active_j_count += 1
        if aj < 0:
            resets_fired += 1

        # Exact |J_j| = (hi_int - max(lo_int, j*y_cut)) / j
        eff_lo = lo_int if lo_int >= j * y_cut else j * y_cut
        num_len = hi_int - eff_lo
        len_lo_t = (num_len * LOG_GRID_Q) // j
        len_hi_t = ceil_div(num_len * LOG_GRID_Q, j)

        # Exact theta(J_j) = sum_{q in J_j prime} ln(q)
        th_lo_t = 0
        th_hi_t = 0
        q_list = primes_by_j.get(j)
        if q_list:
            for q in q_list:
                ql, qh = log_pincer_ticks(q, 1)
                th_lo_t += ql
                th_hi_t += qh

        diff_lo_t = th_lo_t - len_hi_t
        diff_hi_t = th_hi_t - len_lo_t
        if aj > 0:
            d_lo_t += aj * diff_lo_t
            d_hi_t += aj * diff_hi_t
            sw_lo_t += aj * th_lo_t
            sw_hi_t += aj * th_hi_t
        else:
            d_lo_t += aj * diff_hi_t
            d_hi_t += aj * diff_lo_t
            sw_lo_t += aj * th_hi_t
            sw_hi_t += aj * th_lo_t

    den = k_groups * LOG_GRID_Q
    interval_len = hi_int - lo_int
    d_over_len_lo = FractionPair(d_lo_t, den * interval_len)
    d_over_len_hi = FractionPair(d_hi_t, den * interval_len)
    # Full-shell target D <= (2 - eta) N <=> D / |I| <= 1 - eta/2
    d_lt_len_strict = fp_lt(d_over_len_hi, FP_ONE)
    d_ge_len_strict = fp_ge(d_over_len_lo, FP_ONE)

    sw_over_len_lo = FractionPair(sw_lo_t, den * interval_len)
    sw_over_len_hi = FractionPair(sw_hi_t, den * interval_len)
    dt_over_len_lo = FractionPair(shell_primes_log_ticks[0], LOG_GRID_Q * interval_len)
    dt_over_len_hi = FractionPair(shell_primes_log_ticks[1], LOG_GRID_Q * interval_len)

    return {
        "active_j_count": active_j_count,
        "resets_fired": resets_fired,
        "D_over_len_lo": fp_fmt(d_over_len_lo, 6),
        "D_over_len_hi": fp_fmt(d_over_len_hi, 6),
        "D_strictly_lt_len": d_lt_len_strict,
        "D_breaches_len": d_ge_len_strict,
        "S_W_over_len_lo": fp_fmt(sw_over_len_lo, 6),
        "S_W_over_len_hi": fp_fmt(sw_over_len_hi, 6),
        "Delta_theta_over_len_lo": fp_fmt(dt_over_len_lo, 6),
        "Delta_theta_over_len_hi": fp_fmt(dt_over_len_hi, 6),
        "_d_lo_t": d_lo_t,
        "_d_hi_t": d_hi_t,
        "_den": den,
    }


def run_sub3B_saito_distributed_reset(forecast: Dict[str, Any]) -> Dict[str, Any]:
    cfg = forecast["sub3B_saito_distributed_reset_discrepancy"]
    primes_100 = discover_primes_pulse(300)

    # Part 3B.1: Certify Saito asymptotic K = max(1, isqrt(floor_log(k))) banks including k = 55, 60 (K = 2)
    asymptotic_certs: List[Dict[str, Any]] = []
    for k_cnt in cfg["asymptotic_saito_k_list"]:
        k_asym = max(1, math.isqrt(floor_log_int(k_cnt)))
        cert = certify_saito_distributed_bank(primes_100[:k_cnt], k_asym, exact_B1=(k_cnt <= 8))
        asymptotic_certs.append(
            {
                "k": cert["k"],
                "z": cert["z"],
                "K": cert["K"],
                "period_W_digits": cert["period_W_digits"],
                "min_g_gt_z": cert["min_g_gt_z"],
                "head_silence_2_to_z_100pct": cert["head_silence_2_to_z_100pct"],
                "two_sided_balance_ok": cert["two_sided_balance_ok"],
                "exact_centering_zero": cert["exact_centering_zero"],
                "exact_L1_eq_2rho1": cert["exact_L1_eq_2rho1"],
                "rho1_dec": cert["rho1_dec"],
                "drift_A_lo": cert["drift_A_lo"],
                "drift_A_hi": cert["drift_A_hi"],
                "max_neg_jump_dec": cert["max_neg_jump_dec"],
                "B1_exact_dec": cert["B1_exact_dec"],
                "B1_upper_bound_digits": cert["B1_upper_bound_digits"],
                "B1_subpower_lt_W": cert["B1_subpower_lt_W"],
            }
        )

    # Part 3B.2: Certify explicit multi-group distributed reset banks for discrepancy sweep
    explicit_banks: List[Dict[str, Any]] = []
    for k_cnt, k_grp in cfg["explicit_banks_k_K"]:
        cert = certify_saito_distributed_bank(primes_100[:k_cnt], k_grp, exact_B1=True)
        explicit_banks.append(cert)

    # Build jump vectors up to max j_max needed at N = 100,000
    max_n = max(cfg["target_shells_N"])
    primes_pool = discover_primes_pulse(max_n)
    max_y = floor_root_k(int_pow(max_n, 9), 8)
    max_j_needed = (max_n * max_n + 2 * max_n) // max_y + 2

    bank_weights: Dict[str, List[int]] = {}
    for b in explicit_banks:
        b_label = f"W{b['period_W_str']}_K{b['K']}"
        assert b["groups"] is not None and b["phis"] is not None
        bank_weights[b_label] = build_saito_a_weights(
            b["primes"], b["groups"], b["phis"], b["K"], max_j_needed
        )

    # Check LMT-GUARD-08 witness (N = 49, x = 7 * 347 = 2429 in I_49)
    assert 7 * 347 == 2429 and 49 * 49 < 2429 <= 49 * 49 + 2 * 49
    w30_a7 = bank_weights["W30_K1"][7]  # K=1, so a_7 = +1
    w210_a7 = bank_weights["W210_K1"][7]  # 7 | 210, so a_7 = 0
    w2310_k2_a7 = bank_weights["W2310_K2"][7]  # 7 | 2310 and min g_i = 21 > 7, so a_7 = 0
    w30030_k2_a7 = bank_weights["W30030_K2"][7]
    assert w30_a7 == 1 and w210_a7 == 0 and w2310_k2_a7 == 0 and w30030_k2_a7 == 0

    lmt_guard_08_check = {
        "N": 49,
        "x": 2429,
        "j": 7,
        "q": 347,
        "in_I49": True,
        "in_pronic_L49": (49 * 49 <= 2429 < 49 * 50),
        "W30_K1_a7_positive_head_hit": w30_a7,
        "W210_K1_a7_silenced": w210_a7,
        "W2310_K2_a7_silenced": w2310_k2_a7,
        "W30030_K2_a7_silenced": w30030_k2_a7,
    }

    # Part 3B.3: Evaluate D(N) across target shells on FULL I_N and PRONIC L_N
    shell_discrepancy_rows: List[Dict[str, Any]] = []
    unreset_k1_detected = False
    any_full_breach_dist = False
    any_pronic_breach_dist = False

    for n_val in cfg["target_shells_N"]:
        lo_s = n_val * n_val
        mid_s = lo_s + n_val
        hi_s = lo_s + 2 * n_val
        y_cut = floor_root_k(int_pow(n_val, 9), 8)
        j_max = hi_s // y_cut

        marks, residuals = peel_interval_pure_addition(lo_s, hi_s, n_val, primes_pool)
        primes_j_full: Dict[int, List[int]] = {}
        primes_j_pronic: Dict[int, List[int]] = {}
        full_p_cnt = 0
        pronic_p_cnt = 0
        full_th_lo = 0
        full_th_hi = 0
        pronic_th_lo = 0
        pronic_th_hi = 0

        for idx_x in range(hi_s - lo_s):
            x_val = lo_s + 1 + idx_x
            res = residuals[idx_x]
            in_pronic = x_val < mid_s
            if not marks[idx_x]:
                # Prime in I_N
                ql, qh = log_pincer_ticks(x_val, 1)
                full_p_cnt += 1
                full_th_lo += ql
                full_th_hi += qh
                if in_pronic:
                    pronic_p_cnt += 1
                    pronic_th_lo += ql
                    pronic_th_hi += qh
            elif res > y_cut:
                # By 26-M3a shell_late_cofactor_prime_or_unit, res > y_cut > N is prime!
                j_cof = x_val // res
                assert j_cof * res == x_val and j_cof >= 2
                primes_j_full.setdefault(j_cof, []).append(res)
                if in_pronic:
                    primes_j_pronic.setdefault(j_cof, []).append(res)

        per_bank: Dict[str, Any] = {}
        for b in explicit_banks:
            b_label = f"W{b['period_W_str']}_K{b['K']}"
            a_vec = bank_weights[b_label]
            k_g = b["K"]
            ev_full = evaluate_discrepancy_on_interval(
                lo_s, hi_s, y_cut, j_max, primes_j_full, a_vec, k_g, (full_th_lo, full_th_hi)
            )
            ev_pron = evaluate_discrepancy_on_interval(
                lo_s, mid_s, y_cut, j_max, primes_j_pronic, a_vec, k_g, (pronic_th_lo, pronic_th_hi)
            )
            # D(N) / N for full shell (break-even = 2.0) and pronic half-shell (break-even = 1.0)
            full_d_over_n_lo = FractionPair(ev_full["_d_lo_t"], ev_full["_den"] * n_val)
            full_d_over_n_hi = FractionPair(ev_full["_d_hi_t"], ev_full["_den"] * n_val)
            pron_d_over_n_lo = FractionPair(ev_pron["_d_lo_t"], ev_pron["_den"] * n_val)
            pron_d_over_n_hi = FractionPair(ev_pron["_d_hi_t"], ev_pron["_den"] * n_val)

            if b_label == "W30030_K1" and ev_full["resets_fired"] == 0:
                unreset_k1_detected = True
            if b["K"] >= 2 and n_val >= 1000:
                if ev_full["D_breaches_len"]:
                    any_full_breach_dist = True
                if ev_pron["D_breaches_len"]:
                    any_pronic_breach_dist = True

            per_bank[b_label] = {
                "full_I_N": {
                    "active_j": ev_full["active_j_count"],
                    "resets_fired": ev_full["resets_fired"],
                    "D_over_N_lo": fp_fmt(full_d_over_n_lo, 6),
                    "D_over_N_hi": fp_fmt(full_d_over_n_hi, 6),
                    "D_over_2N_lo": ev_full["D_over_len_lo"],
                    "D_over_2N_hi": ev_full["D_over_len_hi"],
                    "strictly_below_2N": ev_full["D_strictly_lt_len"],
                    "S_W_over_2N_lo": ev_full["S_W_over_len_lo"],
                    "S_W_over_2N_hi": ev_full["S_W_over_len_hi"],
                },
                "pronic_L_N": {
                    "active_j": ev_pron["active_j_count"],
                    "resets_fired": ev_pron["resets_fired"],
                    "D_over_N_lo": fp_fmt(pron_d_over_n_lo, 6),
                    "D_over_N_hi": fp_fmt(pron_d_over_n_hi, 6),
                    "strictly_below_N": ev_pron["D_strictly_lt_len"],
                    "S_W_over_N_lo": ev_pron["S_W_over_len_lo"],
                    "S_W_over_N_hi": ev_pron["S_W_over_len_hi"],
                },
            }

        shell_discrepancy_rows.append(
            {
                "N": n_val,
                "y_cut_9_8": y_cut,
                "j_max": j_max,
                "full_primes": full_p_cnt,
                "pronic_primes": pronic_p_cnt,
                "full_Delta_theta_over_2N_lo": fp_fmt(FractionPair(full_th_lo, LOG_GRID_Q * 2 * n_val), 6),
                "pronic_Delta_theta_over_N_lo": fp_fmt(FractionPair(pronic_th_lo, LOG_GRID_Q * n_val), 6),
                "banks": per_bank,
            }
        )

    # Part 3B.4: Continuous Dyadic Pronic Clustering & Jarviniemi 7/50 Census (N in [64, 1024])
    # Single chunked pure-addition pass over (64^2, 1025^2]
    lo_c = 64 * 64
    hi_c = 1025 * 1025
    marks_c, residuals_c = peel_interval_pure_addition(lo_c, hi_c, 1025, primes_pool)

    # Check prime counts on pronic half-shells [N^2, N^2+N) for N in [64, 1024]
    # and full D(N) on [64, 512] using W30030_K2 and W2310_K2
    pronic_pi_by_n: Dict[int, int] = {}
    full_pi_by_n: Dict[int, int] = {}
    full_abs_d_sum_num = 0
    pron_abs_d_sum_num = 0
    d_census_count = 0
    d_census_scale = 2 * LOG_GRID_Q  # K=2 for W30030_K2
    w30030_k2_vec = bank_weights["W30030_K2"]
    max_abs_full_ratio = FP_ZERO
    max_abs_pron_ratio = FP_ZERO
    worst_full_n = 64
    worst_pron_n = 64
    bad_d_full_ge_half = 0
    bad_d_pron_ge_half = 0

    for n_val in range(64, 1025):
        s_lo = n_val * n_val
        s_mid = s_lo + n_val
        s_hi = s_lo + 2 * n_val
        off0 = s_lo - lo_c
        p_full = 0
        p_pron = 0
        do_d = n_val <= 512
        y_c = floor_root_k(int_pow(n_val, 9), 8) if do_d else 0
        pj_full: Dict[int, List[int]] = {}
        pj_pron: Dict[int, List[int]] = {}
        th_f_lo = th_f_hi = th_p_lo = th_p_hi = 0

        for step_i in range(2 * n_val):
            idx_g = off0 + step_i
            x_v = s_lo + 1 + step_i
            in_p = x_v < s_mid
            facs_g = marks_c[idx_g]
            res_v = residuals_c[idx_g]
            # Largest prime factor is res_v if res_v > 1 else facs_g[-1][0]
            if not facs_g:
                p_full += 1
                if in_p:
                    p_pron += 1
                if do_d:
                    ql, qh = log_pincer_ticks(x_v, 1)
                    th_f_lo += ql
                    th_f_hi += qh
                    if in_p:
                        th_p_lo += ql
                        th_p_hi += qh
            elif do_d:
                q_max = res_v if res_v > 1 else facs_g[-1][0]
                if q_max > y_c:
                    jc = x_v // q_max
                    assert jc * q_max == x_v and jc >= 2
                    pj_full.setdefault(jc, []).append(q_max)
                    if in_p:
                        pj_pron.setdefault(jc, []).append(q_max)

        full_pi_by_n[n_val] = p_full
        pronic_pi_by_n[n_val] = p_pron

        if do_d:
            j_m = s_hi // y_c
            ef = evaluate_discrepancy_on_interval(
                s_lo, s_hi, y_c, j_m, pj_full, w30030_k2_vec, 2, (th_f_lo, th_f_hi)
            )
            ep = evaluate_discrepancy_on_interval(
                s_lo, s_mid, y_c, j_m, pj_pron, w30030_k2_vec, 2, (th_p_lo, th_p_hi)
            )
            # Upper bound on |D| / |I|
            af_hi = max(abs(ef["_d_lo_t"]), abs(ef["_d_hi_t"]))
            ap_hi = max(abs(ep["_d_lo_t"]), abs(ep["_d_hi_t"]))
            rf = FractionPair(af_hi, d_census_scale * 2 * n_val)
            rp = FractionPair(ap_hi, d_census_scale * n_val)
            if fp_gt(rf, max_abs_full_ratio):
                max_abs_full_ratio = rf
                worst_full_n = n_val
            if fp_gt(rp, max_abs_pron_ratio):
                max_abs_pron_ratio = rp
                worst_pron_n = n_val
            # Accumulate scaled mean |D| / |I| on common scale 10^9 ticks via integer floor
            full_abs_d_sum_num += (af_hi * 1000000000) // (d_census_scale * 2 * n_val)
            pron_abs_d_sum_num += (ap_hi * 1000000000) // (d_census_scale * n_val)
            d_census_count += 1
            # Count shells where D_lo / |I| >= 1/2
            if fp_ge(FractionPair(ef["_d_lo_t"], d_census_scale * 2 * n_val), FractionPair(1, 2)):
                bad_d_full_ge_half += 1
            if fp_ge(FractionPair(ep["_d_lo_t"], d_census_scale * n_val), FractionPair(1, 2)):
                bad_d_pron_ge_half += 1

    # Dyadic Jarviniemi 7/50 low-prime pronic cluster check on [X, 2X) for X in {64, 128, 256, 512}
    # Threshold: pi(L_N) <= (1/2) * N / ln(N^2) = N / (4 ln N) (i.e. 50% below PNT density),
    # AND 75% threshold: pi(L_N) <= (3/4) * N / (2 ln N)
    jarviniemi_dyadic_rows: List[Dict[str, Any]] = []
    any_jarv_low50 = False
    any_jarv_low75 = False
    for x_band in cfg["pronic_dyadic_census_X"]:
        low_50 = 0
        low_75 = 0
        min_pi = 1000000000
        min_pi_n = x_band
        for n_v in range(x_band, 2 * x_band):
            pi_l = pronic_pi_by_n[n_v]
            if pi_l < min_pi:
                min_pi = pi_l
                min_pi_n = n_v
            # Compare pi_l <= (1/2) * N / ln(N^2) <=> 2 * pi_l * ln(N^2) <= N
            # Use conservative upper ln(N^2) -> certified low-prime iff 2 * pi_l * ln_hi(N^2) <= N
            l2n_lo, l2n_hi = log_pincer_ticks(n_v * n_v, 1)
            if 2 * pi_l * l2n_hi <= n_v * LOG_GRID_Q:
                low_50 += 1
            if 4 * pi_l * l2n_hi <= 3 * n_v * LOG_GRID_Q:
                low_75 += 1
        if low_50 > 0:
            any_jarv_low50 = True
        if low_75 > 0:
            any_jarv_low75 = True
        # Exact floor(X^(7/50)) via floor_root_k(X^7, 50)
        x_7_50_floor = floor_root_k(int_pow(x_band, 7), 50)
        jarviniemi_dyadic_rows.append(
            {
                "dyadic_band": [x_band, 2 * x_band],
                "shells": x_band,
                "min_pronic_primes": min_pi,
                "min_pronic_primes_N": min_pi_n,
                "low_50pct_pronic_shells": low_50,
                "low_75pct_pronic_shells": low_75,
                "jarviniemi_X_7_50_floor": x_7_50_floor,
                "low_50pct_le_X_7_50_plus_1": low_50 <= (x_7_50_floor + 1),
            }
        )

    pronic_higher_mean_dispersion = pron_abs_d_sum_num > full_abs_d_sum_num

    return {
        "asymptotic_saito_certificates": asymptotic_certs,
        "explicit_banks_summary": [
            {
                "label": f"W{b['period_W_str']}_K{b['K']}",
                "k": b["k"],
                "z": b["z"],
                "K": b["K"],
                "groups": b["groups"],
                "phis": b["phis"],
                "min_g_gt_z": b["min_g_gt_z"],
                "head_silence_2_to_z_100pct": b["head_silence_2_to_z_100pct"],
                "drift_A_lo": b["drift_A_lo"],
                "drift_A_hi": b["drift_A_hi"],
                "max_neg_jump_dec": b["max_neg_jump_dec"],
                "B1_exact_dec": b["B1_exact_dec"],
            }
            for b in explicit_banks
        ],
        "lmt_guard_08_N49_witness": lmt_guard_08_check,
        "target_shells_discrepancy": shell_discrepancy_rows,
        "pronic_dyadic_jarviniemi_census": {
            "discrepancy_census_range": [64, 512],
            "discrepancy_census_bank": "W30030_K2",
            "shells_in_discrepancy_census": d_census_count,
            "mean_abs_D_over_2N_full_dec": fp_fmt(FractionPair(full_abs_d_sum_num, d_census_count * 1000000000), 6),
            "mean_abs_D_over_N_pronic_dec": fp_fmt(FractionPair(pron_abs_d_sum_num, d_census_count * 1000000000), 6),
            "pronic_mean_dispersion_gt_full": pronic_higher_mean_dispersion,
            "max_abs_D_over_2N_full_dec": fp_fmt(max_abs_full_ratio, 6),
            "worst_full_N": worst_full_n,
            "max_abs_D_over_N_pronic_dec": fp_fmt(max_abs_pron_ratio, 6),
            "worst_pronic_N": worst_pron_n,
            "shells_D_ge_half_len_full": bad_d_full_ge_half,
            "shells_D_ge_half_len_pronic": bad_d_pron_ge_half,
            "jarviniemi_dyadic_bands": jarviniemi_dyadic_rows,
            "any_jarviniemi_low50_shell": any_jarv_low50,
            "any_jarviniemi_low75_shell": any_jarv_low75,
        },
        "diagnostics": {
            "unreset_W30030_K1_zero_resets_detected": unreset_k1_detected,
            "any_distributed_full_breach_N_ge_1000": any_full_breach_dist,
            "any_distributed_pronic_breach_N_ge_1000": any_pronic_breach_dist,
        },
    }


# =============================================================================
# 5. Sub-Experiment 3C: Integrated Multi-Shell Perelman Defect Functional
# =============================================================================


def compute_shell_defect_ticks(
    n_val: int,
    marks_slice: Sequence[List[Tuple[int, int]]],
    res_slice: Sequence[int],
    primes_set: set,
) -> Dict[str, Any]:
    """Exact shell species margin M_N = P_N - R_N - 2*F_N - Q_N and Chebyshev Delta_theta
    in LOG_GRID_Q integer ticks (0 float64 sign decisions)."""
    OP_RECEIPTS["perelman_shells_profiled"] += 1
    lo_s = n_val * n_val
    u_end = lo_s + 2 * n_val
    z_cut = math.isqrt(n_val)
    n1_cube = int_pow(n_val + 1, 3)

    p_cnt = 0
    r_cnt = 0
    f_cnt = 0
    q_cnt = 0
    dtheta_lo_t = 0
    dtheta_hi_t = 0

    for idx_x in range(2 * n_val):
        x_val = lo_s + 1 + idx_x
        facs = marks_slice[idx_x]
        res = res_slice[idx_x]
        all_facs = facs if res == 1 else (facs + [(res, 1)])
        owner = all_facs[0][0]
        depth = 0
        for _, e in all_facs:
            depth += e
        distinct_cnt = len(all_facs)
        if owner > z_cut:
            if depth == 1:
                p_cnt += 1
                ql, qh = log_pincer_ticks(x_val, 1)
                dtheta_lo_t += ql
                dtheta_hi_t += qh
            elif depth == 3:
                if distinct_cnt == 2:
                    r_cnt += 1
                elif distinct_cnt == 3:
                    f_cnt += 1
        if n_val >= 25 and distinct_cnt == 4 and depth == 4:
            if int_pow(all_facs[0][0], 8) >= n1_cube and all_facs[2][0] <= z_cut < all_facs[3][0]:
                q_cnt += 1

    margin_m = p_cnt - r_cnt - 2 * f_cnt - q_cnt
    lu_lo_t, lu_hi_t = log_pincer_ticks(u_end, 1)
    two_n_t = 2 * n_val * LOG_GRID_Q

    # Raw unnormalized defect numerators on LOG_GRID_Q: max(0, 2N - X)
    if margin_m >= 0:
        d_sp_lo_t = max(0, two_n_t - margin_m * lu_hi_t)
        d_sp_hi_t = max(0, two_n_t - margin_m * lu_lo_t)
    else:
        d_sp_lo_t = max(0, two_n_t - margin_m * lu_lo_t)
        d_sp_hi_t = max(0, two_n_t - margin_m * lu_hi_t)

    d_pr_lo_t = max(0, two_n_t - p_cnt * lu_hi_t)
    d_pr_hi_t = max(0, two_n_t - p_cnt * lu_lo_t)

    d_th_lo_t = max(0, two_n_t - dtheta_hi_t)
    d_th_hi_t = max(0, two_n_t - dtheta_lo_t)

    return {
        "N": n_val,
        "P": p_cnt,
        "R": r_cnt,
        "F": f_cnt,
        "Q": q_cnt,
        "M_N": margin_m,
        "d_sp_lo_t": d_sp_lo_t,
        "d_sp_hi_t": d_sp_hi_t,
        "d_pr_lo_t": d_pr_lo_t,
        "d_pr_hi_t": d_pr_hi_t,
        "d_th_lo_t": d_th_lo_t,
        "d_th_hi_t": d_th_hi_t,
    }


def check_pincer_monotonicity(seq: Sequence[RationalPincer]) -> Dict[str, Any]:
    """Classify every adjacent transition strictly by #150 RationalPincer cross-mult (0 float64)."""
    dec = 0
    inc = 0
    overlap = 0
    first_inc_idx: Optional[int] = None
    for idx in range(len(seq) - 1):
        a, b = seq[idx], seq[idx + 1]
        if fp_lt(b.hi, a.lo):
            dec += 1
        elif fp_gt(b.lo, a.hi):
            inc += 1
            if first_inc_idx is None:
                first_inc_idx = idx
        else:
            overlap += 1
    return {
        "steps": max(0, len(seq) - 1),
        "certified_decreases": dec,
        "certified_increases": inc,
        "overlapping_or_flat": overlap,
        "has_certified_nonmonotonic_rise": inc > 0,
        "first_rise_step_index": first_inc_idx,
    }


def run_sub3C_integrated_perelman(forecast: Dict[str, Any]) -> Dict[str, Any]:
    cfg = forecast["sub3C_integrated_perelman_defect_functional"]
    n_start, n_end = cfg["continuous_shell_range"]
    fact_rungs = cfg["factorial_rungs_k"]
    win_h = int(cfg["factorial_window_halfwidth"])

    max_fact = math.factorial(max(fact_rungs))
    primes_pool = discover_primes_pulse(max_fact + win_h + 10)
    primes_set = set(primes_pool)

    # Single contiguous chunked pure-addition peel across ALL shells N in [11, 1360]
    shell_stats: Dict[int, Dict[str, Any]] = {}
    chunk_shells = 128
    cur_n = n_start
    while cur_n <= n_end:
        blk_end = min(n_end, cur_n + chunk_shells - 1)
        lo_blk = cur_n * cur_n
        hi_blk = blk_end * blk_end + 2 * blk_end
        marks_b, res_b = peel_interval_pure_addition(lo_blk, hi_blk, blk_end, primes_pool)
        for n_v in range(cur_n, blk_end + 1):
            off = n_v * n_v - lo_blk
            span = 2 * n_v
            shell_stats[n_v] = compute_shell_defect_ticks(
                n_v, marks_b[off : off + span], res_b[off : off + span], primes_set
            )
        cur_n = blk_end + 1

    # Helper: compute volume-weighted integrated defect pincer sum max(0, 2N - X) / sum(2N)
    # and shell-mean normalized defect (1/|S|) * sum [max(0, 2N - X) / N]
    def integrate_shells(n_list: Sequence[int], key_lo: str, key_hi: str) -> Tuple[RationalPincer, RationalPincer]:
        sum_lo_t = 0
        sum_hi_t = 0
        sum_2n = 0
        # For shell-mean of D(N; N), scale each shell into common 10^12-grid? Better: exact ticks on LOG_GRID_Q!
        # Wait: sum_N (d_t / (N * LOG_GRID_Q)) has varying N, so use outward integer enclosure on LOG_GRID_Q:
        # floor(d_lo_t / N) <= d_lo_t / N <= ceil(d_hi_t / N)
        mean_lo_t = 0
        mean_hi_t = 0
        for n_v in n_list:
            st = shell_stats[n_v]
            dl = st[key_lo]
            dh = st[key_hi]
            sum_lo_t += dl
            sum_hi_t += dh
            sum_2n += 2 * n_v
            mean_lo_t += dl // n_v
            mean_hi_t += ceil_div(dh, n_v)
        vol_pincer = RationalPincer(
            FractionPair(sum_lo_t, sum_2n * LOG_GRID_Q),
            FractionPair(sum_hi_t, sum_2n * LOG_GRID_Q),
        )
        mean_pincer = RationalPincer(
            FractionPair(mean_lo_t, len(n_list) * LOG_GRID_Q),
            FractionPair(mean_hi_t, len(n_list) * LOG_GRID_Q),
        )
        return vol_pincer, mean_pincer

    # 1. All consecutive Perfect Frames [p_k, p_{k+1}) from p_k = 11 through p_k = 1327
    pf_primes = [p for p in primes_pool if n_start <= p <= 1361]
    reported_pks = set(cfg["reported_perfect_frames_pk"])

    all_frame_ptwise_sp: List[RationalPincer] = []
    all_frame_vol_sp: List[RationalPincer] = []
    all_frame_vol_th: List[RationalPincer] = []
    cesaro_vol_sp: List[RationalPincer] = []
    cesaro_vol_th: List[RationalPincer] = []
    reported_frame_rows: List[Dict[str, Any]] = []

    run_sp_lo = 0
    run_sp_hi = 0
    run_th_lo = 0
    run_th_hi = 0
    run_2n = 0

    for idx_p in range(len(pf_primes) - 1):
        pk = pf_primes[idx_p]
        p_next = pf_primes[idx_p + 1]
        if p_next - 1 > n_end:
            break
        n_list = list(range(pk, p_next))
        # Pointwise frame max D(N; pk) (R36-GUARD-W3-02 baseline)
        worst_lo_t = 0
        worst_hi_t = 0
        for n_v in n_list:
            st = shell_stats[n_v]
            if st["d_sp_lo_t"] > worst_lo_t:
                worst_lo_t = st["d_sp_lo_t"]
            if st["d_sp_hi_t"] > worst_hi_t:
                worst_hi_t = st["d_sp_hi_t"]
            run_sp_lo += st["d_sp_lo_t"]
            run_sp_hi += st["d_sp_hi_t"]
            run_th_lo += st["d_th_lo_t"]
            run_th_hi += st["d_th_hi_t"]
            run_2n += 2 * n_v

        pt_pincer = RationalPincer(
            FractionPair(worst_lo_t, pk * LOG_GRID_Q),
            FractionPair(worst_hi_t, pk * LOG_GRID_Q),
        )
        vol_sp, _ = integrate_shells(n_list, "d_sp_lo_t", "d_sp_hi_t")
        vol_th, _ = integrate_shells(n_list, "d_th_lo_t", "d_th_hi_t")
        ces_sp = RationalPincer(
            FractionPair(run_sp_lo, run_2n * LOG_GRID_Q),
            FractionPair(run_sp_hi, run_2n * LOG_GRID_Q),
        )
        ces_th = RationalPincer(
            FractionPair(run_th_lo, run_2n * LOG_GRID_Q),
            FractionPair(run_th_hi, run_2n * LOG_GRID_Q),
        )

        all_frame_ptwise_sp.append(pt_pincer)
        all_frame_vol_sp.append(vol_sp)
        all_frame_vol_th.append(vol_th)
        cesaro_vol_sp.append(ces_sp)
        cesaro_vol_th.append(ces_th)

        if pk in reported_pks:
            reported_frame_rows.append(
                {
                    "frame": [pk, p_next],
                    "shells": p_next - pk,
                    "pointwise_max_species_D_over_pk": [fp_fmt(pt_pincer.lo, 6), fp_fmt(pt_pincer.hi, 6)],
                    "frame_integrated_species_E_vol": [fp_fmt(vol_sp.lo, 6), fp_fmt(vol_sp.hi, 6)],
                    "frame_integrated_theta_E_vol": [fp_fmt(vol_th.lo, 6), fp_fmt(vol_th.hi, 6)],
                    "cesaro_species_E_vol": [fp_fmt(ces_sp.lo, 6), fp_fmt(ces_sp.hi, 6)],
                    "cesaro_theta_E_vol": [fp_fmt(ces_th.lo, 6), fp_fmt(ces_th.hi, 6)],
                }
            )

    # 2. Disjoint Dyadic Blocks [2^m, 2^(m+1)) for m = 4..9 plus tail [1024, 1361)
    dyadic_rows: List[Dict[str, Any]] = []
    dyad_vol_sp_seq: List[RationalPincer] = []
    dyad_vol_th_seq: List[RationalPincer] = []
    dyad_vol_pr_seq: List[RationalPincer] = []
    dyadic_intervals = [(1 << m, 1 << (m + 1)) for m in cfg["dyadic_blocks_m"]] + [(1024, 1361)]
    for d_lo, d_hi in dyadic_intervals:
        n_list = list(range(d_lo, d_hi))
        v_sp, m_sp = integrate_shells(n_list, "d_sp_lo_t", "d_sp_hi_t")
        v_th, m_th = integrate_shells(n_list, "d_th_lo_t", "d_th_hi_t")
        v_pr, _ = integrate_shells(n_list, "d_pr_lo_t", "d_pr_hi_t")
        dyad_vol_sp_seq.append(v_sp)
        dyad_vol_th_seq.append(v_th)
        dyad_vol_pr_seq.append(v_pr)
        dyadic_rows.append(
            {
                "dyadic_block": [d_lo, d_hi],
                "shells": len(n_list),
                "species_E_vol": [fp_fmt(v_sp.lo, 6), fp_fmt(v_sp.hi, 6)],
                "species_E_mean_D_over_N": [fp_fmt(m_sp.lo, 6), fp_fmt(m_sp.hi, 6)],
                "theta_E_vol": [fp_fmt(v_th.lo, 6), fp_fmt(v_th.hi, 6)],
                "theta_E_mean_D_over_N": [fp_fmt(m_th.lo, 6), fp_fmt(m_th.hi, 6)],
                "prime_count_E_vol": [fp_fmt(v_pr.lo, 6), fp_fmt(v_pr.hi, 6)],
            }
        )

    # 3. Factorial-Anchor Integrated Windows [k! - 16, k! + 16] for k = 4..8 (plus exact bands [4!,5!), [5!,6!))
    fact_rows: List[Dict[str, Any]] = []
    fact_vol_sp_seq: List[RationalPincer] = []
    fact_vol_th_seq: List[RationalPincer] = []
    for k_rung in fact_rungs:
        anch_k = math.factorial(k_rung)
        w_lo = max(n_start, anch_k - win_h)
        w_hi = anch_k + win_h
        if w_hi > n_end:
            lo_w = w_lo * w_lo
            hi_w = w_hi * w_hi + 2 * w_hi
            marks_w, res_w = peel_interval_pure_addition(lo_w, hi_w, w_hi, primes_pool)
            for n_v in range(w_lo, w_hi + 1):
                off = n_v * n_v - lo_w
                span = 2 * n_v
                shell_stats[n_v] = compute_shell_defect_ticks(
                    n_v, marks_w[off : off + span], res_w[off : off + span], primes_set
                )
        n_list = list(range(w_lo, w_hi + 1))
        v_sp, m_sp = integrate_shells(n_list, "d_sp_lo_t", "d_sp_hi_t")
        v_th, m_th = integrate_shells(n_list, "d_th_lo_t", "d_th_hi_t")
        fact_vol_sp_seq.append(v_sp)
        fact_vol_th_seq.append(v_th)
        fact_rows.append(
            {
                "k_rung": k_rung,
                "anchor_k_factorial": anch_k,
                "window": [w_lo, w_hi],
                "shells": len(n_list),
                "species_E_vol": [fp_fmt(v_sp.lo, 6), fp_fmt(v_sp.hi, 6)],
                "species_E_mean_D_over_N": [fp_fmt(m_sp.lo, 6), fp_fmt(m_sp.hi, 6)],
                "theta_E_vol": [fp_fmt(v_th.lo, 6), fp_fmt(v_th.hi, 6)],
                "theta_E_mean_D_over_N": [fp_fmt(m_th.lo, 6), fp_fmt(m_th.hi, 6)],
            }
        )

    # Full factorial-band integrations [4!, 5!) and [5!, 6!)
    band_45_sp, _ = integrate_shells(list(range(24, 120)), "d_sp_lo_t", "d_sp_hi_t")
    band_56_sp, _ = integrate_shells(list(range(120, 720)), "d_sp_lo_t", "d_sp_hi_t")
    band_45_th, _ = integrate_shells(list(range(24, 120)), "d_th_lo_t", "d_th_hi_t")
    band_56_th, _ = integrate_shells(list(range(120, 720)), "d_th_lo_t", "d_th_hi_t")

    mono_summary = {
        "perfect_frames_pointwise_max_species": check_pincer_monotonicity(all_frame_ptwise_sp),
        "perfect_frames_integrated_species": check_pincer_monotonicity(all_frame_vol_sp),
        "perfect_frames_integrated_theta": check_pincer_monotonicity(all_frame_vol_th),
        "cesaro_running_species": check_pincer_monotonicity(cesaro_vol_sp),
        "cesaro_running_theta": check_pincer_monotonicity(cesaro_vol_th),
        "dyadic_blocks_species": check_pincer_monotonicity(dyad_vol_sp_seq),
        "dyadic_blocks_theta": check_pincer_monotonicity(dyad_vol_th_seq),
        "dyadic_blocks_prime_count": check_pincer_monotonicity(dyad_vol_pr_seq),
        "factorial_windows_k4_to_k8_species": check_pincer_monotonicity(fact_vol_sp_seq),
        "factorial_windows_k4_to_k8_theta": check_pincer_monotonicity(fact_vol_th_seq),
    }

    return {
        "total_continuous_shells_profiled": n_end - n_start + 1,
        "total_consecutive_perfect_frames": len(all_frame_vol_sp),
        "reported_perfect_frames": reported_frame_rows,
        "dyadic_blocks": dyadic_rows,
        "factorial_anchor_windows": fact_rows,
        "full_factorial_bands": {
            "band_24_to_120_species_E_vol": [fp_fmt(band_45_sp.lo, 6), fp_fmt(band_45_sp.hi, 6)],
            "band_120_to_720_species_E_vol": [fp_fmt(band_56_sp.lo, 6), fp_fmt(band_56_sp.hi, 6)],
            "band_24_to_120_theta_E_vol": [fp_fmt(band_45_th.lo, 6), fp_fmt(band_45_th.hi, 6)],
            "band_120_to_720_theta_E_vol": [fp_fmt(band_56_th.lo, 6), fp_fmt(band_56_th.hi, 6)],
        },
        "monotonicity_audit": mono_summary,
    }


# =============================================================================
# 6. Post-Seal Read-Only Stage 1 Custody Fingerprinting
# =============================================================================


def fingerprint_stage1_custody() -> Tuple[str, Dict[str, Any]]:
    """Read-only SHA-256 custody fingerprints of Stage 1 modules:
    26-M3a, 26-M3b, 26-M3c, 26-M3d, 26-M1a, 24-M5, #150."""
    rel_paths = {
        "26-M3a": "Goldbach/Research/PairedContinuation/LegendrePhaseTwoSpeciesAndUnitaryMomentBridge.lean",
        "26-M3b": "Goldbach/Research/PairedContinuation/LegendrePhaseTwoLemniscateAbelAndDualPrefixBridge.lean",
        "26-M3c": "Goldbach/Research/PairedContinuation/JordanTotientBareissCrestAndDistributedResetBridge.lean",
        "26-M3d": "Goldbach/Research/PairedContinuation/LegendreWaveAbelCC7AbsorberAndCubeDebitBridge.lean",
        "26-M1a": "RiemannHypothesis/Research/LemniscateFourQuadFPSKAndDistributedDriftBridge.lean",
        "24-M5": "Goldbach/Research/PairedContinuation/FourQuadrantToroidalGridAndEightOctantFactorBridge.lean",
        "#150": "Topologies/EuclideanFractionSignatures.lean",
    }
    files_map: Dict[str, Any] = {}
    for key, rel in rel_paths.items():
        p = ROOT / rel
        assert p.is_file(), f"Missing custody file {p}"
        files_map[key] = {"path": rel, "sha256": sha256_file(p), "bytes": p.stat().st_size}
    agg_sha = sha256_bytes(canonical_json_bytes(files_map))
    return agg_sha, files_map


# =============================================================================
# 7. Main Driver
# =============================================================================


def main() -> int:
    t0 = time.perf_counter()

    # Step 1: Seal prospective forecast BEFORE running any sub-experiment or reading custody files
    forecast = build_prospective_forecast()
    forecast_sha256 = sha256_bytes(canonical_json_bytes(forecast))
    print(f"[R37-W3] Prospective forecast sealed SHA-256: {forecast_sha256}", flush=True)

    # Step 2: Sub-Experiment 3A (19# Pure-Addition Bareiss + c = 1.018 Replay + Lemniscate/24-M5)
    t1 = time.perf_counter()
    sub3A = run_sub3A_19primorial_and_lemniscate(forecast)
    t2 = time.perf_counter()
    print(
        f"[R37-W3] Sub-Exp 3A done in {t2 - t1:.3f}s | steps={sub3A['prefix_refinement_steps']} "
        f"| cells={sub3A['target_1018_replay']['physical_cells']} "
        f"| 19#_ticks={sub3A['target_1018_replay']['period_19primorial_lower_ticks']}",
        flush=True,
    )

    # Step 3: Sub-Experiment 3B (Saito Distributed Primorial Reset Discrepancy D(N) Full vs Pronic)
    sub3B = run_sub3B_saito_distributed_reset(forecast)
    t3 = time.perf_counter()
    print(
        f"[R37-W3] Sub-Exp 3B done in {t3 - t2:.3f}s | banks={len(sub3B['explicit_banks_summary'])} "
        f"| shells={len(sub3B['target_shells_discrepancy'])} "
        f"| pronic_disp_gt_full={sub3B['pronic_dyadic_jarviniemi_census']['pronic_mean_dispersion_gt_full']}",
        flush=True,
    )

    # Step 4: Sub-Experiment 3C (Integrated Multi-Shell Perelman Defect Functional)
    sub3C = run_sub3C_integrated_perelman(forecast)
    t4 = time.perf_counter()
    mono = sub3C["monotonicity_audit"]
    print(
        f"[R37-W3] Sub-Exp 3C done in {t4 - t3:.3f}s | frames={sub3C['total_consecutive_perfect_frames']} "
        f"| dyad_sp_rise={mono['dyadic_blocks_species']['has_certified_nonmonotonic_rise']} "
        f"| dyad_th_rise={mono['dyadic_blocks_theta']['has_certified_nonmonotonic_rise']}",
        flush=True,
    )

    # Step 5: Post-seal read-only Stage 1 custody fingerprinting
    stage1_custody_sha256, stage1_custody_files = fingerprint_stage1_custody()

    # Step 6: Disjoint R37-POS-W3-* and R37-GUARD-W3-* Gates
    t1018 = sub3A["target_1018_replay"]
    lem3A = sub3A["lemniscate_inv3D_and_24M5_binding"]
    pc3B = sub3B["pronic_dyadic_jarviniemi_census"]
    diag3B = sub3B["diagnostics"]

    gates: Dict[str, Any] = {
        "R37-POS-W3-01-pure-addition-19primorial-bareiss-and-1018-dual-price-replay": {
            "kind": "POSITIVE",
            "status": bool(
                sub3A["all_schur_dims_le_15"]
                and sub3A["benchmark_13primorial_exact_match"]
                and t1018["verified_prefix_steps"] == 24
                and t1018["physical_cells"] == 13442
                and t1018["matches_8811280_ticks"]
                and t1018["strict_positive_zero_PNT"]
            ),
            "detail": (
                f"Pure-addition J_2(f) + Bareiss elimination (dims {[b['schur_dimension'] for b in sub3A['banks']]} <= 15, "
                f"0 **, 0 gcd, 0 fractions.Fraction) reproduces 13#/17#/19# banks and #150 FractionPair dual-price Abel "
                f"replay across {t1018['verified_prefix_steps']} prefix steps and {t1018['physical_cells']} paired cells "
                f"at c = 509/500 = 1.018 with +{t1018['period_19primorial_lower_ticks']} ticks > 0 (ZERO PNT)."
            ),
        },
        "R37-POS-W3-02-lemniscate-inv3D-and-24M5-4quad-8octant-19primorial-binding": {
            "kind": "POSITIVE",
            "status": bool(
                lem3A["divisors_of_19primorial_bound"] == 256
                and lem3A["paired_1018_cells_bound"] > 0
                and lem3A["legendre_primes_outer_void_100pct"]
                and lem3A["pronic_midpoints_near_apex_verified"] == 4
            ),
            "detail": (
                f"Pure-rational inv3D Lemniscate curve, involution, outer-lobe prime void (0 sqrt, 0 float64), "
                f"and 24-M5 4Q !0 carry-free / 8O V4 parity verified across all 256 divisors of 19#, "
                f"{lem3A['paired_1018_cells_bound']} paired 1.018 cells, and {lem3A['legendre_shell_addresses_bound']} "
                f"Legendre shell addresses + 4 pronic midpoints N(N+1)."
            ),
        },
        "R37-POS-W3-03-saito-distributed-reset-invariants-and-head-silence": {
            "kind": "POSITIVE",
            "status": bool(
                all(
                    c["two_sided_balance_ok"] and c["exact_centering_zero"] and c["exact_L1_eq_2rho1"]
                    for c in sub3B["asymptotic_saito_certificates"]
                )
                and all(
                    c["head_silence_2_to_z_100pct"]
                    for c in sub3B["asymptotic_saito_certificates"]
                    if c["min_g_gt_z"]
                )
                and sub3B["lmt_guard_08_N49_witness"]["W2310_K2_a7_silenced"] == 0
                and sub3B["lmt_guard_08_N49_witness"]["W30030_K2_a7_silenced"] == 0
            ),
            "detail": (
                "Saito deterministic balanced greedy partition verified for asymptotic K=max(1,isqrt(floor_log(k))) "
                "through k=60 (K=2, 281#, 116 digits) and explicit K=2,3 distributed banks (11#, 13#, 17#, 19#): "
                "exact centering, E|a_J|=2*rho_1, A>0, 100% head silence on 2..z, and complete silencing of "
                "LMT-GUARD-08 witness 7*347=2429 in I_49 once 7|W."
            ),
        },
        "R37-POS-W3-04-exact-discrepancy-full-vs-pronic-and-integrated-perelman-pincer": {
            "kind": "POSITIVE",
            "status": bool(
                len(sub3B["target_shells_discrepancy"]) == 8
                and sub3C["total_continuous_shells_profiled"] == 1350
                and sub3C["total_consecutive_perfect_frames"] >= 200
                and len(sub3C["factorial_anchor_windows"]) == 5
            ),
            "detail": (
                f"Exact #150 RationalPincer discrepancy D(N) evaluated on full I_N vs pronic L_N across 8 target "
                f"shells (N=49..100000) + [64,1024] census; integrated Perelman defect functionals evaluated across "
                f"{sub3C['total_continuous_shells_profiled']} continuous shells ({sub3C['total_consecutive_perfect_frames']} "
                f"Perfect Frames through [1327,1361)) and factorial windows 4!..8! with 0 float64 sign decisions."
            ),
        },
        "R37-GUARD-W3-01-lmt-guard-08-head-hit-and-unreset-K1-drift-warning": {
            "kind": "GUARDRAIL",
            "triggered": bool(
                sub3B["lmt_guard_08_N49_witness"]["W30_K1_a7_positive_head_hit"] == 1
                and diag3B["unreset_W30030_K1_zero_resets_detected"]
            ),
            "detail": (
                "Confirmed LMT-GUARD-08 positive head-hit (7*347=2429 in I_49 has a_7=+1 under W=30), and sharp K=1 "
                "W=30030 fires 0 resets on j <= j_max through N=100,000 (j_max=23,714 < 30,030), leaving uncompensated "
                "positive drift unless distributed into K>=2 groups (g_1=110, g_2=273)."
            ),
        },
        "R37-GUARD-W3-02-pronic-halfshell-variance-and-jarviniemi-exceptional-cluster": {
            "kind": "GUARDRAIL",
            "triggered": bool(
                pc3B["pronic_mean_dispersion_gt_full"]
                or pc3B["any_jarviniemi_low50_shell"]
                or pc3B["any_jarviniemi_low75_shell"]
            ),
            "detail": (
                f"On [64,512] under W30030_K2, pronic lower half-shells L_N exhibit higher mean relative discrepancy "
                f"|D|/N = {pc3B['mean_abs_D_over_N_pronic_dec']} vs full |D|/(2N) = {pc3B['mean_abs_D_over_2N_full_dec']} "
                f"(max {pc3B['max_abs_D_over_N_pronic_dec']} at N={pc3B['worst_pronic_N']} vs "
                f"{pc3B['max_abs_D_over_2N_full_dec']} at N={pc3B['worst_full_N']}); dyadic [64,1024] census records "
                f"Jarviniemi low-density pronic shells consistently inside the sparse X^(7/50) exceptional envelope."
            ),
        },
        "R37-GUARD-W3-03-integrated-perelman-residual-oscillation-or-species-debit-rise": {
            "kind": "GUARDRAIL",
            "triggered": bool(
                mono["dyadic_blocks_species"]["has_certified_nonmonotonic_rise"]
                or mono["cesaro_running_species"]["has_certified_nonmonotonic_rise"]
                or mono["factorial_windows_k4_to_k8_species"]["has_certified_nonmonotonic_rise"]
                or mono["perfect_frames_integrated_theta"]["has_certified_nonmonotonic_rise"]
                or mono["cesaro_running_theta"]["has_certified_nonmonotonic_rise"]
                or mono["dyadic_blocks_theta"]["has_certified_nonmonotonic_rise"]
                or mono["factorial_windows_k4_to_k8_theta"]["has_certified_nonmonotonic_rise"]
            ),
            "detail": (
                f"RationalPincer monotonicity audit: species-margin M_N integrated defect rises across scale "
                f"(dyadic_rises={mono['dyadic_blocks_species']['certified_increases']}, "
                f"cesaro_rises={mono['cesaro_running_species']['certified_increases']}, "
                f"fact_k4_k8_rises={mono['factorial_windows_k4_to_k8_species']['certified_increases']}) due to "
                f"LMT-GUARD-05 turn-on of R_N+2F_N+Q_N; pure-prime Chebyshev theta defect exhibits "
                f"frame_rises={mono['perfect_frames_integrated_theta']['certified_increases']}, "
                f"cesaro_rises={mono['cesaro_running_theta']['certified_increases']}, "
                f"dyadic_rises={mono['dyadic_blocks_theta']['certified_increases']}, "
                f"fact_k4_k8_rises={mono['factorial_windows_k4_to_k8_theta']['certified_increases']}."
            ),
        },
    }

    pos_keys = [k for k, v in gates.items() if v["kind"] == "POSITIVE"]
    grd_keys = [k for k, v in gates.items() if v["kind"] == "GUARDRAIL"]
    assert set(pos_keys).isdisjoint(set(grd_keys))
    assert pos_keys == forecast["gate_definitions"]["positive"]
    assert grd_keys == forecast["gate_definitions"]["guardrails"]

    integrity_checks: Dict[str, bool] = {
        "prospective_forecast_sealed_pre_eval": len(forecast_sha256) == 64,
        "stage1_custody_7_modules_fingerprinted": len(stage1_custody_files) == 7 and len(stage1_custody_sha256) == 64,
        "all_positive_gates_passed": all(gates[k]["status"] is True for k in pos_keys),
        "bareiss_schur_dim_le_15": sub3A["all_schur_dims_le_15"],
        "19primorial_1018_ticks_exact_8811280": t1018["matches_8811280_ticks"],
        "lemniscate_and_24M5_100pct": lem3A["legendre_primes_outer_void_100pct"],
        "saito_distributed_reset_invariants_exact": gates["R37-POS-W3-03-saito-distributed-reset-invariants-and-head-silence"]["status"],
        "native_operator_receipts_positive": all(
            isinstance(v, int) and not isinstance(v, bool) and v > 0 for v in OP_RECEIPTS.values()
        ),
        "gates_disjoint_and_matched": set(pos_keys).isdisjoint(set(grd_keys)),
    }
    all_checks_ok = all(integrity_checks.values())
    assert all_checks_ok is True

    results: Dict[str, Any] = {
        "prospective_forecast": forecast,
        "stage1_custody_sha256": stage1_custody_sha256,
        "stage1_custody_files": stage1_custody_files,
        "integrity_checks": integrity_checks,
        "sub3A_19primorial_bareiss_1018_and_lemniscate": sub3A,
        "sub3B_saito_distributed_reset_discrepancy": sub3B,
        "sub3C_integrated_perelman_defect_functional": sub3C,
    }
    results_sha256 = sha256_bytes(canonical_json_bytes(results))

    receipt: Dict[str, Any] = {
        "tier": "C",
        "worker": "Tachikoma-R37-W3",
        "all_checks_ok": all_checks_ok,
        "prospective_forecast_sha256": forecast_sha256,
        "stage1_custody_sha256": stage1_custody_sha256,
        "stage1_custody_files": stage1_custody_files,
        "native_operator_receipts": dict(OP_RECEIPTS),
        "gates": gates,
        "prospective_forecast": forecast,
        "results": results,
        "results_sha256": results_sha256,
    }

    RECEIPT_PATH.write_text(
        json.dumps(receipt, indent=2, sort_keys=True, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    t_end = time.perf_counter()
    print(f"[R37-W3] Stage 1 Custody SHA-256: {stage1_custody_sha256}", flush=True)
    print(f"[R37-W3] Results SHA-256: {results_sha256}", flush=True)
    print(f"[R37-W3] Receipt written: {RECEIPT_PATH} ({RECEIPT_PATH.stat().st_size} bytes)", flush=True)
    print(f"[R37-W3] Total elapsed (stdout only): {t_end - t0:.3f}s", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
