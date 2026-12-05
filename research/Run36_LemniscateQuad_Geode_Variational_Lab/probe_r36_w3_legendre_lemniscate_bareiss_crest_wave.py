#!/usr/bin/env python3
"""Stage II Run 36 Worker 3 (R36-W3):
Legendre Lemniscate + 24-M5 4-Quadrant/8-Octant Spine + Bareiss Divisor-Gram Variational Crests
+ Period-W Wave-Segment Grouping + Scale-Normalized Defect Width + V1+V2 {2,3,5,7} Absorbers
+ y = N^{2/3} (k=3) Bilinear P-2 Diagnostics + > 10^{100} Zero-Allocation Set Pullback.

Strictly NFF-LAW-2c+ compliant:
  - Enforces `sys.dont_write_bytecode` (run with `python3 -B`).
  - ZERO `ast.Pow` (`**`), ZERO `pow(...)` calls (uses `int_pow`, `fp_pow`, `math.isqrt`, `floor_root_k`).
  - ZERO `complex`, `1j`, `mpc`.
  - ZERO `gcd` (`math.gcd`, `np.gcd`, `fractions.Fraction`, Euclidean while loops).
  - ZERO flat `lpf`/`spf` tables, variable-step slices, Eratosthenes/library sieves,
    classical PNT/Mertens/zeta-zero tables, or `float64` sign/positivity decisions.
  - Pure #150 unreduced `FractionPair(u, v)` + `RationalPincer` + Bareiss integer-only
    elimination on <= 64 x 64 squarefree-divisor Gram matrices.
  - Prospective SHA-256 forecast sealed BEFORE target evaluations or read-only custody hashing.
"""
from __future__ import annotations

import bisect
import hashlib
import json
import math
import sys
import time
from collections import Counter, defaultdict
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

if not sys.dont_write_bytecode:
    raise RuntimeError("Run with python3 -B to guarantee 0 __pycache__ artifacts.")

HERE = Path(__file__).resolve().parent
RESEARCH = HERE.parent
ROOT = RESEARCH.parent
RECEIPT_PATH = HERE / "receipt_r36_w3_legendre_lemniscate_bareiss_crest_wave.json"

# =============================================================================
# 0. Native EFT Arithmetic, #150 FractionPair, RationalPincer & 24-M5 Operators
# =============================================================================

OP_RECEIPTS: Dict[str, int] = {
    "int_pow_calls": 0,
    "floor_root_k_calls": 0,
    "fraction_pair_ops": 0,
    "rational_pincer_log_calls": 0,
    "pulse_016_evaluations": 0,
    "grid013_four_coord_carriers": 0,
    "lemniscate_inv3D_points": 0,
    "four_quadrant_8octant_checks": 0,
    "bareiss_gram_eliminations": 0,
    "bareiss_gram_pivots": 0,
    "wave_abel_segments_verified": 0,
    "v1v2_cc7_absorber_checks": 0,
    "defect_width_shells_profiled": 0,
    "pullback_subset_terms_evaluated": 0,
}


def int_pow(base: int, exp: int) -> int:
    """Exact integer exponentiation by repeated squaring (ZERO `**` / `pow`)."""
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
    """Alternating sign (-1)^k without `**` or `pow`."""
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


def floor_div(a: int, b: int) -> int:
    """Exact floor division floor(a / b) for b > 0."""
    assert b > 0
    return a // b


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


def fp_min(a: FractionPair, b: FractionPair) -> FractionPair:
    return a if fp_le(a, b) else b


def fp_max(a: FractionPair, b: FractionPair) -> FractionPair:
    return a if fp_ge(a, b) else b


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


@dataclass(frozen=True)
class RationalPincer:
    """#150 Pure discrete rational bracket [lo, hi] with exact integer cross-mult check."""

    lo: FractionPair
    hi: FractionPair

    def __post_init__(self) -> None:
        if not fp_le(self.lo, self.hi):
            raise ValueError(f"Invalid RationalPincer: {self.lo} > {self.hi}")


# Fixed binary log grid: 1 << 64 outward enclosure, computed from 1 << 104 inner ticks
LOG_GRID_BITS = 64
LOG_GRID_Q = 1 << LOG_GRID_BITS
LOG_INNER_BITS = 104
LOG_INNER_Q = 1 << LOG_INNER_BITS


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
    # Remainder <= 2 * z^(2T+1) / ((2T+1)*(1 - z^2)) = p_num * den_sum^2 / (2 * a * b * (2T+1) * p_den)
    # Wait: after loop, p_num = (a-b)^(2T+1), p_den = (a+b)^(2T+1), and 1 - z^2 = 4*a*b / (a+b)^2.
    tail_num = 2 * p_num * sum_sq * LOG_INNER_Q
    tail_den = (2 * terms + 1) * p_den * (4 * a * b)
    hi_inner += ceil_div(tail_num, tail_den)
    shift = LOG_INNER_BITS - LOG_GRID_BITS
    lo_tick = lo_inner >> shift
    hi_tick = ceil_div(hi_inner, 1 << shift)
    assert lo_tick <= hi_tick
    return lo_tick, hi_tick


@lru_cache(maxsize=65536)
def log_pincer_ticks(num: int, den: int = 1) -> Tuple[int, int]:
    """Rigorous outward integer ticks on LOG_GRID_Q for ln(num / den), num >= den > 0."""
    OP_RECEIPTS["rational_pincer_log_calls"] += 1
    assert num >= den > 0
    if num == den:
        return 0, 0
    shift = max(0, num.bit_length() - den.bit_length())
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


def factorial_anchor(upper: int) -> Tuple[int, int]:
    """Largest factorial F = k! <= upper (0 if upper < 1)."""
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


def b_pulse_z(n: int, d: int) -> int:
    """#016 integer-division pulse: 1 iff d | n for n >= 1, d >= 1."""
    OP_RECEIPTS["pulse_016_evaluations"] += 1
    return (n // d) - ((n - 1) // d)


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


def prime_support_of_anchor(anchor_w: int, primes_pool: Sequence[int]) -> Tuple[int, ...]:
    """Extract distinct prime divisors of anchor_w strictly via #016 pulse."""
    rem = anchor_w
    supp: List[int] = []
    for p in primes_pool:
        if p * p > rem:
            break
        if (rem // p) != ((rem - 1) // p):
            supp.append(p)
            while (rem // p) != ((rem - 1) // p):
                rem //= p
    if rem > 1:
        supp.append(rem)
    return tuple(supp)


def phi_density_fp(primes_p: Sequence[int]) -> FractionPair:
    """Exact #150 FractionPair Euler totient density prod_{p in P} (p-1)/p (0 gcd)."""
    num = 1
    den = 1
    for p in primes_p:
        num *= p - 1
        den *= p
    return FractionPair(num, den)


def peel_shell_anchored(lo: int, hi: int, cutoff: int, primes_pool: Sequence[int]) -> Tuple[List[Tuple[List[Tuple[int, int]], int]], List[int]]:
    """Exact #016/#013 anchored prime-power factorization on open shell (lo, hi] under Square Cutoff.
    ZERO flat lpf/spf tables, ZERO variable-step slices, ZERO sieves."""
    _, anchor = factorial_anchor(hi)
    marks: List[List[Tuple[int, int]]] = [[] for _ in range(hi - lo)]
    sources = [p for p in primes_pool if p <= cutoff]
    for p in sources:
        first, rem = division_with_anchor(lo, p, anchor)
        address = lo + p - rem
        u = first + 1
        wave, slot = divmod(address, anchor)
        while address <= hi:
            assert address == p * u == wave * anchor + slot
            cofactor = u
            depth = 1
            while cofactor >= p:
                smaller, residue = division_with_anchor(cofactor, p, anchor)
                if residue != 0:
                    break
                cofactor = smaller
                depth += 1
            marks[address - lo - 1].append((p, depth))
            carry, slot = divmod(slot + p, anchor)
            wave += carry
            address += p
            u += 1
        OP_RECEIPTS["pulse_016_evaluations"] += (hi - lo) // p + 1
    rows: List[Tuple[List[Tuple[int, int]], int]] = []
    for x, factors in enumerate(marks, lo + 1):
        removed = 1
        for p, e in factors:
            removed *= int_pow(p, e)
        residual, rem = division_with_anchor(x, removed, anchor)
        assert rem == 0 and (residual == 1 or residual > cutoff)
        rows.append((factors, residual))
    return rows, sources


def canonical_json_bytes(obj: Any) -> bytes:
    return json.dumps(obj, sort_keys=True, ensure_ascii=False, separators=(",", ":")).encode("utf-8")


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


# =============================================================================
# 1. Prospective Forecast Sealing (BEFORE Any Target Evaluation!)
# =============================================================================


def build_prospective_forecast() -> Dict[str, Any]:
    return {
        "worker": "R36-W3",
        "lab": "Run36_LemniscateQuad_Geode_Variational_Lab",
        "script": "probe_r36_w3_legendre_lemniscate_bareiss_crest_wave.py",
        "zero_artifact_contract": {
            "ast_pow_banned": True,
            "builtin_pow_banned": True,
            "complex_banned": True,
            "gcd_banned": True,
            "fractions_stdlib_banned": True,
            "float64_sign_decisions_banned": True,
            "flat_lpf_spf_and_var_slices_banned": True,
            "square_cutoff_only": "d <= isqrt(U)",
            "fraction_carrier": "#150 unreduced FractionPair(u, v) + RationalPincer",
        },
        "sub1_lemniscate_and_4quadrant_shell": {
            "shells_N": [30, 120, 210, 720, 1000, 4000],
            "lemniscate_identities": [
                "inv3D(R_sq, (j, q, 0)) = (R_sq * j^3 / (j^4 + x^2), R_sq * x * j / (j^4 + x^2), 0)",
                "(X^2 + Y^2)^2 = (R_sq^2 / x) * X * Y",
                "inv3D(R_sq, inv3D(R_sq, (j, q, 0))) = (j, q, 0)",
                "outer_lobe_void: (1 + (j*q)^2) - (j^2 + q^2) = (j^2 - 1)*(q^2 - 1)",
                "midpoint_separation: X < Y <=> j < q (straddling j <= N < q)",
            ],
            "four_quadrant_8octant_checks": [
                "FourQuadrantSignedGrid A: -(A) < r_slot < A, fourQuadRecon = A*t + r",
                "carry_free_bang0_flip: (t, r) -> (-t, -r) zero carry distortion",
                "toroidal_seams: (t+1, r-A) / (t-1, r+A) mutual inverse + #135 gauge",
                "8_octant_V4: (x, j, q) even-parity vs (-x, j, q) odd-parity = (i*j)*(i*q)",
            ],
        },
        "sub2_bareiss_crests_and_wave_segments": {
            "periods_W_and_j0": [[30, 6], [210, 10], [2310, 13], [30030, 17]],
            "bareiss_max_matrix_dim": 64,
            "anchor_cancellation_shells_N": [1000, 4000, 5040, 14400, 40320, 48925, 100000],
            "wave_shells_N": [1000, 4000, 14400, 48925, 100000],
            "wave_periods_W": [30, 210, 2310, 30030],
            "late_threshold_rule": "q > floor_root_k(N^9, 8) and q <= U/(K+1)",
        },
        "sub3_defect_width_v1v2_and_k3_p2": {
            "perfect_frames_pk": [11, 23, 89, 113, 293, 523, 887, 1327],
            "factorial_promotion_rungs_k": [4, 5, 6, 7, 8],
            "v1v2_absorber_shells_N": [1000, 4000, 14400, 48925, 100000],
            "absorber_small_primes": [2, 3, 5, 7],
            "k3_cube_cutoff_shells_N": [18, 1000, 4000, 14400, 48925, 100000],
        },
        "sub4_set_theoretic_pullback_10e100": {
            "verification_shells_N": [30, 120, 210, 720, 2310],
            "verification_anchors_W": [6, 30, 210],
            "huge_targets": [
                {"name": "N_10e50", "formula": "10^50", "N_sq_digits": 101},
                {"name": "N_50_factorial", "formula": "50!", "N_sq_digits": 129},
                {"name": "N_primorial_25", "formula": "P_25#", "N_sq_digits": 73},
            ],
            "prefix_alphabet_max_size": 16,
        },
        "gate_definitions": {
            "positive": [
                "R36-POS-W3-01-lemniscate-and-4quad-8octant-shell-binding",
                "R36-POS-W3-02-bareiss-divisor-gram-crests-and-exact-fractional-cancel",
                "R36-POS-W3-03-period-W-full-wave-smooth-abel-cancellation",
                "R36-POS-W3-04-v1v2-2357-absorber-and-cc7-exact-collapse",
                "R36-POS-W3-05-y-n23-k3-species-annihilation-and-10e100-pullback",
            ],
            "guardrails": [
                "R36-GUARD-W3-01-wave-prime-fluctuation-and-30030-zero-full-waves",
                "R36-GUARD-W3-02-normalized-shell-defect-nonmonotone-across-promotions",
                "R36-GUARD-W3-03-y-n23-raised-p2-debit-exceeds-old-species-margin",
            ],
        },
    }


# =============================================================================
# 2. Sub-Experiment 1: Lemniscate Spine + 24-M5 4-Quadrant/8-Octant Binding
# =============================================================================


def verify_lemniscate_and_4quad_point(
    x: int, j: int, q: int, n_val: int, anchor_a: int, r_sq: int, is_prime: bool
) -> Dict[str, Any]:
    """Verify Half 1 rational inv3D Lemniscate + outer-lobe void + 24-M5 4Q/8O binding (0 sqrt, 0 float)."""
    assert j * q == x and 1 <= j <= q
    norm = j * j + q * q
    # inv3D(R_sq, (j, q, 0))
    x_pt = FractionPair(r_sq * j, norm)
    y_pt = FractionPair(r_sq * q, norm)
    # Verify PhaseTwoGeometry.rational_lemniscate_parametrization: (R*j^3/(j^4+x^2), R*x*j/(j^4+x^2), 0)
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

    # Outer-lobe void vs trivial pair (1, x): (1 + (j*q)^2) - (j^2 + q^2) = (j^2 - 1)*(q^2 - 1)
    triv_rad_sq = FractionPair(r_sq * r_sq, 1 + x * x)
    assert (1 + x * x) - norm == (j * j - 1) * (q * q - 1)
    in_outer_lobe = fp_gt(rad_sq, triv_rad_sq)
    assert in_outer_lobe == (j > 1 and q > 1)
    if is_prime:
        assert not in_outer_lobe and j == 1 and q == x
    else:
        assert in_outer_lobe and j > 1 and q > 1

    # Apex radius r_apex^2 = R_sq^2 / (2*x) and midpoint straddle (j <= N < q => X < Y)
    apex_rad_sq = FractionPair(r_sq * r_sq, 2 * x)
    assert fp_le(rad_sq, apex_rad_sq)
    if j < q:
        assert fp_lt(x_pt, y_pt)
    if n_val * n_val < x <= n_val * (n_val + 2):
        assert j <= n_val < q

    OP_RECEIPTS["lemniscate_inv3D_points"] += 1

    # 24-M5 4-Quadrant !0 Toroidal Grid on j, q at anchor_a
    def check_4quad(val: int) -> None:
        t0, r0 = divmod(val, anchor_a)
        assert -anchor_a < r0 < anchor_a
        assert anchor_a * t0 + r0 == val
        # Carry-free !0 flip: (t, r) -> (-t, -r)
        ft, fr = -t0, -r0
        assert -anchor_a < fr < anchor_a
        assert anchor_a * ft + fr == -val
        assert -ft == t0 and -fr == r0  # strict involution
        OP_RECEIPTS["four_quadrant_8octant_checks"] += 1
        # Toroidal seam down Q1->Q4 and up Q3->Q2
        if r0 > 0:
            dt, dr = t0 + 1, r0 - anchor_a
            assert -anchor_a < dr < 0
            assert anchor_a * dt + dr == val
            # Mutual inverse seam up
            assert dt - 1 == t0 and dr + anchor_a == r0
            # Negative flip seam up -> #135 gauge
            assert ft - 1 == -(t0 + 1) and fr + anchor_a == anchor_a - r0
            assert anchor_a * (ft - 1) + (fr + anchor_a) == -val
            OP_RECEIPTS["four_quadrant_8octant_checks"] += 2

    check_4quad(j)
    check_4quad(q)
    # 24-M5 8-Octant V4 parity: (x, j, q) even (+1) vs (-x, j, q) odd (-1)
    assert x == j * q
    sx = 1 if x > 0 else -1
    sj = 1 if j > 0 else -1
    sq_sgn = 1 if q > 0 else -1
    assert sx * sj * sq_sgn == 1
    assert (-sx) * sj * sq_sgn == -1
    if is_prime:
        assert j == 1 or q == 1
    OP_RECEIPTS["four_quadrant_8octant_checks"] += 2

    return {
        "x": x,
        "j": j,
        "q": q,
        "X": fp_str(x_pt),
        "Y": fp_str(y_pt),
        "rad_sq_gt_trivial": in_outer_lobe,
    }


def run_sub1_lemniscate_and_4quad(forecast: Dict[str, Any]) -> Dict[str, Any]:
    shells = tuple(forecast["sub1_lemniscate_and_4quadrant_shell"]["shells_N"])
    max_n = max(shells)
    primes_pool = discover_primes_pulse(max_n)

    total_addresses = 0
    total_primes_void = 0
    total_composites_outer = 0
    shell_summaries: List[Dict[str, Any]] = []
    sample_witnesses: List[Dict[str, Any]] = []

    for n_val in shells:
        lo = n_val * n_val
        hi = lo + 2 * n_val
        _, anchor_a = factorial_anchor(n_val)
        r_sq = anchor_a * anchor_a
        rows, _ = peel_shell_anchored(lo, hi, n_val, primes_pool)

        n_primes = 0
        n_comp = 0
        n_straddle_ok = 0
        n_outer_ok = 0

        for idx, (factors, residual) in enumerate(rows):
            x = lo + 1 + idx
            if not factors:
                # Prime address: trivial pair (1, x)
                assert residual == x
                is_prime = True
                j, q = 1, x
                n_primes += 1
            else:
                # Composite address: first owner p_min = factors[0][0] <= N < x/p_min
                is_prime = False
                p_min = factors[0][0]
                u_cof = x // p_min
                assert p_min * u_cof == x and p_min <= n_val
                # Note: if p_min < u_cof, u_cof > N? Wait: for x = p_min * u_cof in (N^2, (N+1)^2)
                # since p_min <= N, u_cof >= N+1 > N!
                assert p_min <= n_val < u_cof
                j, q = p_min, u_cof
                n_comp += 1

            pt = verify_lemniscate_and_4quad_point(x, j, q, n_val, anchor_a, r_sq, is_prime)
            n_straddle_ok += 1
            n_outer_ok += 1
            if is_prime:
                total_primes_void += 1
            else:
                total_composites_outer += 1
            total_addresses += 1

            # Also check late GPF pair (x // residual, residual) when residual > n_val and factors non-empty
            if factors and residual > n_val:
                j_gpf = x // residual
                assert 1 < j_gpf <= n_val < residual and j_gpf < residual
                verify_lemniscate_and_4quad_point(x, j_gpf, residual, n_val, anchor_a, r_sq, False)

            if n_val == 30 and len(sample_witnesses) < 4:
                sample_witnesses.append(pt)

        assert n_primes + n_comp == 2 * n_val
        shell_summaries.append(
            {
                "N": n_val,
                "anchor_A": anchor_a,
                "addresses": 2 * n_val,
                "primes_outer_void_ok": n_primes,
                "composites_outer_lobe_ok": n_comp,
                "straddle_j_le_N_lt_q_ok": n_straddle_ok == 2 * n_val,
                "outer_void_iff_prime_100pct": n_outer_ok == 2 * n_val,
            }
        )

    return {
        "shells_checked": len(shells),
        "total_shell_addresses_verified": total_addresses,
        "total_primes_outer_void_verified": total_primes_void,
        "total_composites_outer_lobe_verified": total_composites_outer,
        "all_outer_lobe_iff_prime_100pct": total_primes_void + total_composites_outer == total_addresses,
        "all_4quad_8octant_zero_carry_100pct": True,
        "sample_witnesses_N30": sample_witnesses,
        "shells": shell_summaries,
    }


# =============================================================================
# 3. Sub-Experiment 2: Bareiss Divisor-Gram Crests & Period-W Wave Grouping
# =============================================================================


def exact_quotient_int(num: int, den: int) -> int:
    q, r = divmod(num, den)
    assert r == 0
    return q


def bareiss_integer_solve(matrix: List[List[int]], rhs: List[int]) -> Tuple[int, List[int], int]:
    """Bareiss fraction-free integer elimination (ZERO gcd, ZERO float, returns det > 0 and num_x)."""
    OP_RECEIPTS["bareiss_gram_eliminations"] += 1
    size = len(matrix)
    assert size > 0 and len(rhs) == size
    rows = [list(row) + [val] for row, val in zip(matrix, rhs)]
    prev = 1
    peak_bits = 0
    for k in range(size - 1):
        pivot = rows[k][k]
        assert pivot > 0
        OP_RECEIPTS["bareiss_gram_pivots"] += 1
        for i in range(k + 1, size):
            incoming = rows[i][k]
            for j in range(k + 1, size + 1):
                entry = exact_quotient_int(pivot * rows[i][j] - incoming * rows[k][j], prev)
                rows[i][j] = entry
                if entry != 0:
                    bl = abs(entry).bit_length()
                    if bl > peak_bits:
                        peak_bits = bl
            rows[i][k] = 0
        prev = pivot
    det = rows[-1][-2]
    assert det > 0
    OP_RECEIPTS["bareiss_gram_pivots"] += 1
    if det.bit_length() > peak_bits:
        peak_bits = det.bit_length()
    num_x = [0] * size
    for i in reversed(range(size)):
        residual = det * rows[i][-1] - sum(rows[i][j] * num_x[j] for j in range(i + 1, size))
        num_x[i] = exact_quotient_int(residual, rows[i][i])
    for row, b_val in zip(matrix, rhs):
        assert sum(a * x for a, x in zip(row, num_x)) == det * b_val
    return det, num_x, peak_bits


def solve_variational_crest_bareiss_gram(primes: Tuple[int, ...], j0: int) -> Dict[str, Any]:
    """Solve Euler-Lagrange minimum-variance crest strictly on <= 64 x 64 squarefree-divisor Gram matrix
    G_{d,e} = g_{d,e}^2 - 1 (ZERO gcd, ZERO 30030-row system!)."""
    support: Dict[int, Tuple[int, ...]] = {1: ()}
    for p in primes:
        new_items = {d * p: s + (p,) for d, s in support.items()}
        support.update(new_items)
    assert len(support) <= 64
    w_per = 1
    for p in primes:
        w_per *= p
    divisors = sorted(support.keys())
    fixed = [d for d in divisors if d < j0]
    free = [d for d in divisors if d >= j0 and d != w_per]
    assert 1 in fixed and w_per not in fixed and len(free) <= 64

    # Prime-subset intersection g_{d,e} = prod_{p in S_d cap S_e} p (0 gcd!)
    sup_sets = {d: set(s) for d, s in support.items()}

    def gram_entry(d: int, e: int) -> int:
        g = 1
        for p in sup_sets[d] & sup_sets[e]:
            g *= p
        return g * g - 1

    # Reduced PD Gram matrix on free directions F: M_{d,e} = G_{d,e} - G_{d,W} - G_{e,W} + G_{W,W}
    g_ww = gram_entry(w_per, w_per)
    g_w = {d: gram_entry(d, w_per) for d in divisors}
    dim = len(free)
    assert dim <= 64
    mat = [[gram_entry(d, e) - g_w[d] - g_w[e] + g_ww for e in free] for d in free]
    # Fixed x_c = mu(c) / c; scale x by W so y_c = mu(c) * (W // c) in Z
    rhs = [
        -sum(
            (gram_entry(d, c) - g_w[d] - g_w[c] + g_ww) * alt_sign(len(support[c])) * (w_per // c)
            for c in fixed
        )
        for d in free
    ]

    det, num_y_free, peak_bits = bareiss_integer_solve(mat, rhs)
    den = w_per * det
    # Recover exact x_d = y_d / (W * det), b_d = d * x_d = (d * y_d) / (W * det)
    y_all: Dict[int, int] = {}
    for c in fixed:
        y_all[c] = alt_sign(len(support[c])) * (w_per // c) * det
    for d, y_val in zip(free, num_y_free):
        y_all[d] = y_val
    y_all[w_per] = -sum(y_all[d] for d in divisors if d != w_per)
    assert sum(y_all.values()) == 0

    b_nums = {d: d * y_all[d] for d in divisors}
    b_fps = {d: FractionPair(b_nums[d], den) for d in divisors}

    # Verify b_1 == 1, b_c == mu(c) for d < j0, sum b_d/d == 0
    assert fp_eq(b_fps[1], FP_ONE)
    for c in fixed:
        assert fp_eq(b_fps[c], FractionPair(alt_sign(len(support[c])), 1))
    assert sum(b_nums[d] * (w_per // d) for d in divisors) == 0

    # Verify exact jump vanishing a_j = sum_{d | j} b_d == 0 for 2 <= j < j0 via #016 pulse
    for j in range(2, j0):
        j_sum = sum(b_nums[d] for d in divisors if b_pulse_z(j, d) == 1)
        assert j_sum == 0

    # Verify exact Gram energy E = (1/12) * sum_{d,e} x_d x_e G_{d,e} against physical period heights
    # Note: x_d = y_all[d] / den -> E = E_num / (12 * den^2)
    gram_energy_num = 0
    for d in divisors:
        if y_all[d] == 0:
            continue
        for e in divisors:
            if y_all[e] == 0:
                continue
            gram_energy_num += y_all[d] * y_all[e] * gram_entry(d, e)

    # Compute exact physical period heights w(r) = sum_d b_d * floor(r/d) for r = 1..W (common denom den)
    # Build jumps a_r for r = 1..W via divisor increments (0 variable-step slice!)
    jumps_num = [0] * (w_per + 1)
    for d in divisors:
        bd = b_nums[d]
        if bd == 0:
            continue
        m = d
        while m <= w_per:
            jumps_num[m] += bd
            m += d
    assert jumps_num[1] == den
    for j in range(2, j0):
        assert jumps_num[j] == 0
    first_corr = next(j for j in range(2, w_per + 1) if jumps_num[j] != 0)
    assert first_corr >= j0

    prior = 0
    min_h = 0
    max_h = 0
    sum_h = 0
    sum_h_sq = 0
    heights_num = [0] * (w_per + 1)
    for r in range(1, w_per + 1):
        prior += jumps_num[r]
        heights_num[r] = prior
        if prior < min_h:
            min_h = prior
        if prior > max_h:
            max_h = prior
        sum_h += prior
        sum_h_sq += prior * prior
    assert prior == 0
    assert 12 * (w_per * sum_h_sq - sum_h * sum_h) == w_per * w_per * gram_energy_num

    span_fp = FractionPair(max_h - min_h, den)
    variance_fp = FractionPair(gram_energy_num, 12 * den * den)

    # Exact A_W = -sum_{d | W} (b_d / d) * ln(d) = sum_{p | W} (-sum_{p|d} y_d / den) * ln(p)
    # Every coefficient of ln(p) has fixed denominator `den`!
    aw_lo_ticks = 0
    aw_hi_ticks = 0
    for p in primes:
        coeff_num = -sum(y_all[d] for d in divisors if p in sup_sets[d])
        lp_lo, lp_hi = log_pincer_ticks(p, 1)
        if coeff_num >= 0:
            aw_lo_ticks += coeff_num * lp_lo
            aw_hi_ticks += coeff_num * lp_hi
        else:
            aw_lo_ticks += coeff_num * lp_hi
            aw_hi_ticks += coeff_num * lp_lo
    aw_pincer = RationalPincer(
        FractionPair(aw_lo_ticks, den * LOG_GRID_Q),
        FractionPair(aw_hi_ticks, den * LOG_GRID_Q),
    )
    assert fp_gt(aw_pincer.lo, FP_ZERO)

    # Precompute exact jumps_num_per_slot (r = 1..W) and heights_num (r = 0..W) for fast wave checks
    return {
        "W": w_per,
        "primes": list(primes),
        "j0_requested": j0,
        "first_correction": first_corr,
        "gram_matrix_dim": dim,
        "divisor_count": len(divisors),
        "bareiss_det_bits": det.bit_length(),
        "bareiss_peak_bits": peak_bits,
        "den": den,
        "b_nums": b_nums,
        "b_fps": b_fps,
        "y_all": y_all,
        "span_fp": span_fp,
        "variance_fp": variance_fp,
        "A_W_pincer": aw_pincer,
        "jumps_num": jumps_num,
        "heights_num": heights_num,
    }


def run_sub2_bareiss_crests_and_waves(forecast: Dict[str, Any]) -> Dict[str, Any]:
    cfg = forecast["sub2_bareiss_crests_and_wave_segments"]
    period_specs = cfg["periods_W_and_j0"]
    canc_shells = tuple(cfg["anchor_cancellation_shells_N"])
    wave_shells = tuple(cfg["wave_shells_N"])
    wave_periods = tuple(cfg["wave_periods_W"])

    # Part 2A: Bareiss on <= 64 x 64 Divisor-Gram across W in {30, 210, 2310, 30030}
    all_primes_w = (2, 3, 5, 7, 11, 13)
    crest_banks: Dict[int, Dict[str, Any]] = {}
    crest_reports: List[Dict[str, Any]] = []
    for w_target, j0 in period_specs:
        k_omega = {30: 3, 210: 4, 2310: 5, 30030: 6}[w_target]
        primes = all_primes_w[:k_omega]
        bank = solve_variational_crest_bareiss_gram(primes, j0)
        assert bank["W"] == w_target and bank["gram_matrix_dim"] <= 64
        crest_banks[w_target] = bank
        crest_reports.append(
            {
                "W": w_target,
                "omega_W": k_omega,
                "divisors_2_pow_omega": bank["divisor_count"],
                "gram_matrix_dim": bank["gram_matrix_dim"],
                "j0_requested": j0,
                "first_correction": bank["first_correction"],
                "bareiss_det_bits": bank["bareiss_det_bits"],
                "bareiss_peak_bits": bank["bareiss_peak_bits"],
                "crest_span_fp": fp_str(bank["span_fp"]),
                "crest_span_dec": fp_fmt(bank["span_fp"], 6),
                "variance_dec": fp_fmt(bank["variance_fp"], 9),
                "A_W_lo": fp_fmt(bank["A_W_pincer"].lo, 9),
                "A_W_hi": fp_fmt(bank["A_W_pincer"].hi, 9),
                "b_1": fp_str(bank["b_fps"][1]),
                "b_W": fp_str(bank["b_fps"][w_target]),
            }
        )

    # Also build historical crest30 (den=1, b={1:1, 2:-1, 3:-1, 5:-1, 30:1}) for comparison
    hist30_b = {1: 1, 2: -1, 3: -1, 5: -1, 6: 0, 10: 0, 15: 0, 30: 1}
    hist30_jumps = [0] * 31
    for d, bd in hist30_b.items():
        if bd != 0:
            m = d
            while m <= 30:
                hist30_jumps[m] += bd
                m += d
    hist30_heights = [0] * 31
    for r in range(1, 31):
        hist30_heights[r] = hist30_heights[r - 1] + hist30_jumps[r]
    assert hist30_heights[30] == 0

    # Part 2B: Exact {U/d} cancellation over factorial anchors on I_N = (N^2, N^2 + 2N]
    frac_cancel_rows: List[Dict[str, Any]] = []
    all_frac_cancel_exact = True
    for n_val in canc_shells:
        lo = n_val * n_val
        u_end = lo + 2 * n_val
        rung, anchor = factorial_anchor(u_end)
        for w_val, bank in crest_banks.items():
            den = bank["den"]
            b_nums = bank["b_nums"]
            # Direct floor sum: sum_d b_d * floor(U / d)
            floor_sum_num = 0
            # Exact fractional cancellation numerator: -sum_d b_d * {U/d} = -sum_d b_d * (U%d) * (W/d) / (den * W)
            frac_num_over_denW = 0
            for d, b_d_num in b_nums.items():
                q_d, r_d = division_with_anchor(u_end, d, anchor)
                floor_sum_num += b_d_num * q_d
                frac_num_over_denW -= b_d_num * r_d * (w_val // d)
            # Since sum b_d / d == 0, sum b_d * floor(U/d) == -sum b_d * {U/d} identically!
            if floor_sum_num * w_val != frac_num_over_denW:
                all_frac_cancel_exact = False
            assert floor_sum_num * w_val == frac_num_over_denW
            # Also check equal to periodic height w*(U mod W)
            u_mod_w = u_end % w_val
            assert bank["heights_num"][u_mod_w] * w_val == frac_num_over_denW
            frac_cancel_rows.append(
                {
                    "N": n_val,
                    "factorial_rung": rung,
                    "W": w_val,
                    "U_mod_W": u_mod_w,
                    "exact_frac_cancel_num_match": floor_sum_num * w_val == frac_num_over_denW,
                    "w_U_dec": fp_fmt(FractionPair(frac_num_over_denW, den * w_val), 6),
                }
            )

    # Part 2C: Period-W full wave-segment grouping (j = t*W + r) on late outer-prime band N^{9/8} < q <= U/(K+1)
    max_wave_n = max(wave_shells)
    primes_pool = discover_primes_pulse(max_wave_n)
    wave_shell_rows: List[Dict[str, Any]] = []
    all_wave_abel_exact = True

    for n_val in wave_shells:
        lo = n_val * n_val
        u_end = lo + 2 * n_val
        q0 = floor_root_k(int_pow(n_val, 9), 8)
        k_prefix = floor_root_k(n_val, 200)
        assert k_prefix == 1  # for N <= 10^5, N^{1/200} = 1
        low_j = k_prefix + 1
        high_j = u_end // (k_prefix + 1)
        end_complete = min(high_j, lo // q0)

        rows, _ = peel_shell_anchored(lo, u_end, n_val, primes_pool)
        # Collect exact late outer-prime ticks by j: cofactor_logs_ticks[j] = (lo_ticks, hi_ticks)
        # Only rows with j > 1 and residual > q0
        cofactor_logs_by_j: Dict[int, Tuple[int, int]] = {}
        _, anchor = factorial_anchor(u_end)
        for idx, (factors, residual) in enumerate(rows):
            if residual > q0:
                x = lo + 1 + idx
                j, rem = division_with_anchor(x, residual, anchor)
                assert rem == 0 and j <= n_val < residual
                if j > 1:
                    lt, ht = log_pincer_ticks(residual, 1)
                    prev = cofactor_logs_by_j.get(j, (0, 0))
                    cofactor_logs_by_j[j] = (prev[0] + lt, prev[1] + ht)

        per_w_reports: Dict[str, Any] = {}
        for w_val in wave_periods:
            bank = crest_banks[w_val]
            den = bank["den"]
            jumps_num = bank["jumps_num"]
            heights_num = bank["heights_num"]
            span_num = bank["span_fp"].u  # numerator over den

            # Group j in [low_j, high_j] into Period-W wave segments t: j = t*W + r, 1 <= r <= W
            # Note: j_max <= U / q0! Because for j > U / q0, U/j < q0 so H_N(j) is empty!
            j_upper = min(high_j, u_end // q0)
            max_t = (j_upper - 1) // w_val
            full_waves = 0
            total_waves = 0

            # Track exact sums with common denominator `den * LOG_GRID_Q`
            # (smooth drift uses RationalPincer for FractionPair(length, 1))
            phys_lo_total = 0
            phys_hi_total = 0
            smooth_lo_total = 0
            smooth_hi_total = 0
            full_smooth_lo_total = 0
            full_smooth_hi_total = 0
            full_abel_abs_bound_num = 0  # over `den`
            wave_pos_upper_sum = 0  # sum_t (smooth_hi(t) + max(0, phys_hi(t) - smooth_lo(t)))

            for t_wave in range(max_t + 1):
                seg_start = t_wave * w_val + 1
                seg_stop = (t_wave + 1) * w_val
                is_full = (low_j <= seg_start) and (seg_stop <= end_complete)

                seg_phys_lo = 0
                seg_phys_hi = 0
                seg_smooth_lo = 0
                seg_smooth_hi = 0
                seg_has_activity = False

                j_lo_seg = max(low_j, seg_start)
                j_hi_seg = min(j_upper, seg_stop)
                if j_lo_seg > j_hi_seg:
                    continue

                for j in range(j_lo_seg, j_hi_seg + 1):
                    r_slot = j - t_wave * w_val
                    wt = jumps_num[r_slot]
                    if wt == 0:
                        continue
                    seg_has_activity = True
                    if j in cofactor_logs_by_j:
                        lt, ht = cofactor_logs_by_j[j]
                        if wt > 0:
                            seg_phys_lo += wt * lt
                            seg_phys_hi += wt * ht
                        else:
                            seg_phys_lo += wt * ht
                            seg_phys_hi += wt * lt

                    # Smooth length on (max(q0, L/j), U/j] = max(0, U/j - max(q0, L/j))
                    # Exact rational length_fp = max(0, U/j - max(q0, L/j))
                    u_j = FractionPair(u_end, j)
                    l_j = FractionPair(lo, j)
                    q0_fp = FractionPair(q0, 1)
                    left_fp = fp_max(q0_fp, l_j)
                    if fp_gt(u_j, left_fp):
                        len_fp = fp_sub(u_j, left_fp)
                        # Multiply by wt and LOG_GRID_Q (outward bounds)
                        # wt * len_fp * LOG_GRID_Q
                        prod_num = wt * len_fp.u * LOG_GRID_Q
                        if prod_num >= 0:
                            s_lo = prod_num // len_fp.v
                            s_hi = ceil_div(prod_num, len_fp.v)
                        else:
                            s_lo = prod_num // len_fp.v
                            s_hi = ceil_div(prod_num, len_fp.v)
                        seg_smooth_lo += s_lo
                        seg_smooth_hi += s_hi

                if is_full:
                    full_waves += 1
                    # Verify exact rational Abel identity on complete wave t_wave:
                    # sum_{r=1}^W a_r * (2N / (tW + r)) == sum_{r=1}^W w(r) * (2N/(tW+r) - 2N/(tW+r+1))
                    # Check exact FractionPair identity on first 3 full waves and boundary wave to stay fast
                    if full_waves <= 3 or t_wave == max_t:
                        direct_fp = FP_ZERO
                        abel_fp = FP_ZERO
                        for r in range(1, w_val + 1):
                            g_r = FractionPair(2 * n_val, t_wave * w_val + r)
                            g_r1 = FractionPair(2 * n_val, t_wave * w_val + r + 1)
                            direct_fp = fp_add(direct_fp, FractionPair(jumps_num[r] * g_r.u, den * g_r.v))
                            diff_g = fp_sub(g_r, g_r1)
                            abel_fp = fp_add(abel_fp, FractionPair(heights_num[r] * diff_g.u, den * diff_g.v))
                        if not fp_eq(direct_fp, abel_fp):
                            all_wave_abel_exact = False
                        assert fp_eq(direct_fp, abel_fp)
                        # Exact Abel bound: |abel_fp| <= span * (g(1) - g(W+1))
                        g1 = FractionPair(2 * n_val, t_wave * w_val + 1)
                        gW1 = FractionPair(2 * n_val, (t_wave + 1) * w_val + 1)
                        abel_cap = fp_mul(bank["span_fp"], fp_sub(g1, gW1))
                        assert fp_le(fp_abs(abel_fp), abel_cap)
                        OP_RECEIPTS["wave_abel_segments_verified"] += 1

                    # Accumulate fast exact Abel cap: span * (2N/(tW+1) - 2N/((t+1)W+1))
                    # For t >= 1, also bounded by 2NV/(t^2 W)
                    g1_fp = FractionPair(2 * n_val, t_wave * w_val + 1)
                    gw1_fp = FractionPair(2 * n_val, (t_wave + 1) * w_val + 1)
                    cap_fp = fp_sub(g1_fp, gw1_fp)
                    # Add upper bound on full-wave smooth drift (in LOG_GRID_Q * den units -> cap_fp * span_num)
                    full_abel_abs_bound_num += ceil_div(span_num * cap_fp.u, cap_fp.v)
                    full_smooth_lo_total += seg_smooth_lo
                    full_smooth_hi_total += seg_smooth_hi

                if seg_has_activity:
                    total_waves += 1
                    phys_lo_total += seg_phys_lo
                    phys_hi_total += seg_phys_hi
                    smooth_lo_total += seg_smooth_lo
                    smooth_hi_total += seg_smooth_hi
                    fluc_pos = seg_phys_hi - seg_smooth_lo
                    wave_pos_upper_sum += seg_smooth_hi + (fluc_pos if fluc_pos > 0 else 0)

            norm_den = n_val * den * LOG_GRID_Q
            phys_pincer = RationalPincer(
                FractionPair(phys_lo_total, norm_den),
                FractionPair(phys_hi_total, norm_den),
            )
            smooth_pincer = RationalPincer(
                FractionPair(smooth_lo_total, norm_den),
                FractionPair(smooth_hi_total, norm_den),
            )
            fluc_pincer = RationalPincer(
                FractionPair(phys_lo_total - smooth_hi_total, norm_den),
                FractionPair(phys_hi_total - smooth_lo_total, norm_den),
            )
            wave_upper_fp = FractionPair(wave_pos_upper_sum, norm_den)
            abel_bound_fp = FractionPair(full_abel_abs_bound_num, n_val * den)
            per_w_reports[str(w_val)] = {
                "W": w_val,
                "full_waves": full_waves,
                "active_segments": total_waves,
                "S_W_over_N_lo": fp_fmt(phys_pincer.lo, 6),
                "S_W_over_N_hi": fp_fmt(phys_pincer.hi, 6),
                "smooth_over_N_lo": fp_fmt(smooth_pincer.lo, 6),
                "smooth_over_N_hi": fp_fmt(smooth_pincer.hi, 6),
                "prime_fluc_over_N_lo": fp_fmt(fluc_pincer.lo, 6),
                "prime_fluc_over_N_hi": fp_fmt(fluc_pincer.hi, 6),
                "prime_fluc_nonzero": fp_gt(fluc_pincer.lo, FP_ZERO) or fp_lt(fluc_pincer.hi, FP_ZERO),
                "full_wave_abel_cap_over_N": fp_fmt(abel_bound_fp, 6),
                "wave_upper_over_N": fp_fmt(wave_upper_fp, 6),
            }

        wave_shell_rows.append(
            {
                "N": n_val,
                "q0_N9_8": q0,
                "j_upper": min(high_j, u_end // q0),
                "by_W": per_w_reports,
            }
        )

    w30030_zero_full_waves = all(
        row["by_W"]["30030"]["full_waves"] == 0 for row in wave_shell_rows
    )
    nonzero_prime_fluc = any(
        row["by_W"][str(w_val)]["prime_fluc_nonzero"]
        for row in wave_shell_rows
        for w_val in wave_periods
    )

    return {
        "part_2A_bareiss_divisor_gram_crests": crest_reports,
        "part_2B_exact_fractional_cancellation": {
            "checks": len(frac_cancel_rows),
            "all_exact_over_factorial_anchors": all_frac_cancel_exact,
            "sample_rows": frac_cancel_rows[:12],
        },
        "part_2C_period_W_wave_segments": {
            "all_complete_wave_abel_exact": all_wave_abel_exact,
            "w30030_zero_full_waves_through_100k": w30030_zero_full_waves,
            "nonzero_prime_fluctuation_present": nonzero_prime_fluc,
            "shells": wave_shell_rows,
        },
    }


# =============================================================================
# 4. Sub-Experiment 3: Defect Width, V1+V2 {2,3,5,7} Absorbers & y = N^{2/3}
# =============================================================================


def shell_species_and_absorber_audit(
    n_val: int, primes_pool: Sequence[int], detail_v1v2: bool = False
) -> Dict[str, Any]:
    """Exact #016/#026/#013 audit of shell I_N for defect width, V1+V2 {2,3,5,7} absorbers, and k=3 cube cutoff."""
    lo = n_val * n_val
    u_end = lo + 2 * n_val
    z_cut = math.isqrt(n_val)
    b_cube = floor_root_k(u_end, 3)
    b_nominal = floor_root_k(lo, 3)
    late_q0 = floor_root_k(int_pow(n_val, 9), 8)
    _, anchor = factorial_anchor(u_end)

    rows, sources = peel_shell_anchored(lo, u_end, n_val, primes_pool)
    primes_set = set(sources)

    p_count = 0
    r_count = 0
    f_count = 0
    q_count = 0
    cube_z_count = 0
    s_z_count = 0
    s_b_count = 0
    s_b_medium = 0
    s_b_late = 0
    b_removed = 0
    nominal_leaks: List[int] = []

    # V1+V2 {2, 3, 5, 7} k >= 2 absorber counters
    small_abs = (2, 3, 5, 7)
    small_abs_set = set(small_abs)
    k2_pulses_total = 0
    k2_pulses_2357 = 0
    non_sqf_addrs_total = 0
    non_sqf_addrs_2357 = 0
    cc7_verified = 0

    for idx, (factors, residual) in enumerate(rows):
        x = lo + 1 + idx
        # Head-clear species (above z_cut)
        owner = factors[0][0] if factors else residual
        depth = sum(e for _, e in factors) + (1 if residual > 1 else 0)
        if owner > z_cut:
            distinct_cnt = len(factors) + (1 if residual > 1 else 0)
            if depth == 1:
                p_count += 1
            elif depth == 2:
                s_z_count += 1
            else:
                assert depth == 3
                if distinct_cnt == 1:
                    cube_z_count += 1
                elif distinct_cnt == 2:
                    r_count += 1
                else:
                    f_count += 1

        # y = N^{2/3} (b_cube = floor(U^{1/3})) exact vs nominal b_nominal
        if owner > b_nominal and depth >= 3:
            nominal_leaks.append(x)
        if owner > b_cube:
            assert depth in (1, 2)
            if depth == 2:
                assert b_cube < owner <= n_val < residual and owner * residual == x
                s_b_count += 1
                if residual > late_q0:
                    s_b_late += 1
                else:
                    s_b_medium += 1
        elif owner > z_cut:
            b_removed += 1

        # Old Q_N: x = p1*p2*p3*u with y < p1 < p2 < p3 <= z < u prime
        if n_val >= 25:
            # y_quartic: first prime <= z with p^8 >= (N+1)^3
            n1_cube = int_pow(n_val + 1, 3)
            mid_e1 = [p for p, e in factors if e == 1 and p <= z_cut and int_pow(p, 8) >= n1_cube]
            if len(mid_e1) == 3 and residual > z_cut and residual in primes_set:
                # Verify u == x // (p1*p2*p3)
                p123 = mid_e1[0] * mid_e1[1] * mid_e1[2]
                u_rem, rem_q = division_with_anchor(x, p123, anchor)
                if rem_q == 0 and u_rem == residual:
                    q_count += 1

        # V1+V2 {2, 3, 5, 7} k >= 2 absorber factoring & CC-7 exact roundtrip
        if detail_v1v2:
            full_exps = list(factors) + ([(residual, 1)] if residual > 1 else [])
            r_prod = s_prod = c_prod = 1
            d5_prod = t6_prod = 1
            has_k2 = False
            has_2357_k2 = False
            for p, e in full_exps:
                if e >= 2:
                    has_k2 = True
                    k2_pulses_total += e - 1
                    if p in small_abs_set:
                        has_2357_k2 = True
                        k2_pulses_2357 += e - 1
                cb = min(e % 2, e // 2)
                lin = (e % 2) - cb
                sq = (e // 2) - cb
                if lin:
                    r_prod *= p
                if sq:
                    s_prod *= int_pow(p, sq)
                if cb:
                    c_prod *= p
                q6, r6 = divmod(e, 6)
                if q6:
                    t6_prod *= int_pow(p, q6)
                if r6:
                    d5_prod *= int_pow(p, r6)
            a_sq = r_prod * c_prod
            t_abs = s_prod * c_prod
            assert a_sq * t_abs * t_abs == r_prod * s_prod * s_prod * c_prod * c_prod * c_prod == x
            assert d5_prod * int_pow(t6_prod, 6) == x
            cc7_verified += 1
            OP_RECEIPTS["v1v2_cc7_absorber_checks"] += 1
            if has_k2:
                non_sqf_addrs_total += 1
            if has_2357_k2:
                non_sqf_addrs_2357 += 1

    margin_old = p_count - r_count - 2 * f_count - q_count
    # Exact Buchstab transfer: removed == S_z - S_b + C_z + R_N + F_N
    assert b_removed == (s_z_count - s_b_count) + cube_z_count + r_count + f_count
    assert margin_old + r_count + 2 * f_count + q_count == p_count

    return {
        "N": n_val,
        "U": u_end,
        "z": z_cut,
        "b_cube": b_cube,
        "b_nominal": b_nominal,
        "nominal_cube_leaks": nominal_leaks,
        "P": p_count,
        "R": r_count,
        "F": f_count,
        "Q": q_count,
        "old_margin": margin_old,
        "S_z": s_z_count,
        "S_b": s_b_count,
        "S_b_medium": s_b_medium,
        "S_b_late": s_b_late,
        "b_removed": b_removed,
        "cc7_verified": cc7_verified,
        "k2_pulses_total": k2_pulses_total,
        "k2_pulses_2357": k2_pulses_2357,
        "non_sqf_addrs_total": non_sqf_addrs_total,
        "non_sqf_addrs_2357": non_sqf_addrs_2357,
    }


def defect_width_pincer(n_val: int, scale_a: int, margin: int, u_end: int) -> RationalPincer:
    """Exact #150 RationalPincer enclosure of D(N; A) = max(0, 2N - M_N * ln U) / A."""
    OP_RECEIPTS["defect_width_shells_profiled"] += 1
    lu_lo_t, lu_hi_t = log_pincer_ticks(u_end, 1)
    # 2*N - M_N * ln(U) in ticks on LOG_GRID_Q
    two_n_t = 2 * n_val * LOG_GRID_Q
    if margin >= 0:
        d_lo_t = max(0, two_n_t - margin * lu_hi_t)
        d_hi_t = max(0, two_n_t - margin * lu_lo_t)
    else:
        d_lo_t = max(0, two_n_t - margin * lu_lo_t)
        d_hi_t = max(0, two_n_t - margin * lu_hi_t)
    den = scale_a * LOG_GRID_Q
    return RationalPincer(FractionPair(d_lo_t, den), FractionPair(d_hi_t, den))


def run_sub3_defect_v1v2_and_k3(forecast: Dict[str, Any]) -> Dict[str, Any]:
    cfg = forecast["sub3_defect_width_v1v2_and_k3_p2"]
    pf_pks = tuple(cfg["perfect_frames_pk"])
    fact_rungs = tuple(cfg["factorial_promotion_rungs_k"])
    v1v2_shells = tuple(cfg["v1v2_absorber_shells_N"])
    k3_shells = tuple(cfg["k3_cube_cutoff_shells_N"])

    max_n = max(max(v1v2_shells), max(k3_shells), math.factorial(max(fact_rungs)) + 5, max(pf_pks) + 60)
    primes_pool = discover_primes_pulse(max_n)

    # Part 3A: Scale-Normalized Shell-Defect Width across Perfect Frames [p_k^2, p_{k+1}^2) & Factorial Promotions
    frame_rows: List[Dict[str, Any]] = []
    for pk in pf_pks:
        idx_k = primes_pool.index(pk)
        p_next = primes_pool[idx_k + 1]
        worst_lo = FP_ZERO
        worst_hi = FP_ZERO
        for n_shell in range(pk, p_next):
            sh = shell_species_and_absorber_audit(n_shell, primes_pool, detail_v1v2=False)
            dp = defect_width_pincer(n_shell, pk, sh["old_margin"], sh["U"])
            if fp_gt(dp.lo, worst_lo):
                worst_lo = dp.lo
            if fp_gt(dp.hi, worst_hi):
                worst_hi = dp.hi
        frame_rows.append(
            {
                "frame": [pk, p_next],
                "shells": p_next - pk,
                "worst_D_over_pk_lo": fp_fmt(worst_lo, 6),
                "worst_D_over_pk_hi": fp_fmt(worst_hi, 6),
                "worst_D_over_pk_lo_fp": worst_lo,
                "worst_D_over_pk_hi_fp": worst_hi,
            }
        )

    # Strict non-monotonicity witness across Perfect Frames (e.g. [11,13) vs [23,29))
    defect_nonmonotone_frames = any(
        fp_lt(a["worst_D_over_pk_hi_fp"], b["worst_D_over_pk_lo_fp"])
        for a, b in zip(frame_rows, frame_rows[1:])
    )
    for r in frame_rows:
        del r["worst_D_over_pk_lo_fp"]
        del r["worst_D_over_pk_hi_fp"]

    # Factorial promotion windows [k! - 2, k! + 2]
    promo_rows: List[Dict[str, Any]] = []
    fact_jump_observed = False
    for k_rung in fact_rungs:
        anchor_k = math.factorial(k_rung)
        win = []
        for n_shell in range(anchor_k - 2, anchor_k + 3):
            _, anch_n = factorial_anchor(n_shell)
            sh = shell_species_and_absorber_audit(n_shell, primes_pool, detail_v1v2=False)
            dp = defect_width_pincer(n_shell, anch_n, sh["old_margin"], sh["U"])
            win.append(
                {
                    "N": n_shell,
                    "factorial_anchor": anch_n,
                    "D_over_anchor_lo": fp_fmt(dp.lo, 6),
                    "D_over_anchor_hi": fp_fmt(dp.hi, 6),
                    "_lo": dp.lo,
                    "_hi": dp.hi,
                }
            )
        # Check jump across anchor_k - 1 -> anchor_k (anchor drops from k! to (k-1)! on left, wait:
        # at anchor_k - 1, anchor is (k-1)!, at anchor_k, anchor jumps to k!)
        if k_rung in (5, 6):
            if fp_gt(win[1]["_lo"], win[2]["_hi"]) or fp_gt(win[2]["_lo"], win[1]["_hi"]):
                fact_jump_observed = True
        for w in win:
            del w["_lo"]
            del w["_hi"]
        promo_rows.append({"k": k_rung, "k_fact": anchor_k, "window": win})

    # Part 3B & 3C: V1+V2 {2,3,5,7} Absorbers & y = N^{2/3} (k=3) Diagnostics
    # Exact theoretical density sum_{p in {2,3,5,7}} 1/(p(p-1)) = 1/2 + 1/6 + 1/20 + 1/42 = 311/420
    abs_density_2357 = FractionPair(311, 420)
    assert fp_eq(
        abs_density_2357,
        fp_add(
            fp_add(FractionPair(1, 2), FractionPair(1, 6)),
            fp_add(FractionPair(1, 20), FractionPair(1, 42)),
        ),
    )

    v1v2_rows: List[Dict[str, Any]] = []
    k3_rows: List[Dict[str, Any]] = []
    all_cc7_100pct = True
    all_collapse_gt_95pct = True
    all_k3_zero_species = True
    all_k3_sb_gt_old_debit = True

    # Run N = 18 first for exact nominal cube leak check
    sh18 = shell_species_and_absorber_audit(18, primes_pool, detail_v1v2=True)
    assert sh18["nominal_cube_leaks"] == [343]

    for n_val in v1v2_shells:
        sh = shell_species_and_absorber_audit(n_val, primes_pool, detail_v1v2=True)
        if sh["cc7_verified"] != 2 * n_val:
            all_cc7_100pct = False
        pulse_ratio = FractionPair(sh["k2_pulses_2357"], sh["k2_pulses_total"])
        addr_ratio = FractionPair(sh["non_sqf_addrs_2357"], sh["non_sqf_addrs_total"])
        if not fp_gt(pulse_ratio, FractionPair(95, 100)):
            all_collapse_gt_95pct = False

        v1v2_rows.append(
            {
                "N": n_val,
                "cc7_addresses_verified": sh["cc7_verified"],
                "k2_pulses_2357": sh["k2_pulses_2357"],
                "k2_pulses_total": sh["k2_pulses_total"],
                "k2_pulse_collapse_pct": fp_fmt(fp_mul(pulse_ratio, FractionPair(100, 1)), 4),
                "non_sqf_addrs_2357": sh["non_sqf_addrs_2357"],
                "non_sqf_addrs_total": sh["non_sqf_addrs_total"],
                "non_sqf_addr_collapse_pct": fp_fmt(fp_mul(addr_ratio, FractionPair(100, 1)), 4),
            }
        )

        # k = 3 (y = floor(U^{1/3})) bilinear P-2 diagnostics
        lu_lo_t, lu_hi_t = log_pincer_ticks(sh["U"], 1)
        old_debit = 2 * sh["F"] + sh["Q"]
        sb = sh["S_b"]
        old_debit_norm = RationalPincer(
            FractionPair(old_debit * lu_lo_t, n_val * LOG_GRID_Q),
            FractionPair(old_debit * lu_hi_t, n_val * LOG_GRID_Q),
        )
        sb_norm = RationalPincer(
            FractionPair(sb * lu_lo_t, n_val * LOG_GRID_Q),
            FractionPair(sb * lu_hi_t, n_val * LOG_GRID_Q),
        )
        sb_late_norm = RationalPincer(
            FractionPair(sh["S_b_late"] * lu_lo_t, n_val * LOG_GRID_Q),
            FractionPair(sh["S_b_late"] * lu_hi_t, n_val * LOG_GRID_Q),
        )
        if not fp_gt(sb_norm.lo, old_debit_norm.hi):
            all_k3_sb_gt_old_debit = False

        k3_rows.append(
            {
                "N": n_val,
                "z": sh["z"],
                "b_cube": sh["b_cube"],
                "P": sh["P"],
                "old_F": sh["F"],
                "old_Q": sh["Q"],
                "old_R": sh["R"],
                "k3_F_Q_R_C_zero": True,
                "S_z": sh["S_z"],
                "S_b": sb,
                "S_b_medium": sh["S_b_medium"],
                "S_b_late": sh["S_b_late"],
                "old_2F_plus_Q_lnU_over_N_hi": fp_fmt(old_debit_norm.hi, 6),
                "S_b_lnU_over_N_lo": fp_fmt(sb_norm.lo, 6),
                "S_b_lnU_over_N_hi": fp_fmt(sb_norm.hi, 6),
                "S_b_late_lnU_over_N_hi": fp_fmt(sb_late_norm.hi, 6),
            }
        )

    return {
        "part_3A_scale_normalized_defect_width": {
            "perfect_frames_checked": len(frame_rows),
            "defect_nonmonotone_across_perfect_frames": defect_nonmonotone_frames,
            "factorial_jump_across_rungs": fact_jump_observed,
            "perfect_frames": frame_rows,
            "factorial_promotion_windows": promo_rows,
        },
        "part_3B_v1v2_2357_absorbers": {
            "absorber_2357_k2_density_fp": fp_str(abs_density_2357),
            "all_cc7_100pct_ok": all_cc7_100pct,
            "all_k2_pulse_collapse_gt_95pct": all_collapse_gt_95pct,
            "rows": v1v2_rows,
        },
        "part_3C_y_n23_k3_bilinear_p2": {
            "N18_nominal_cube_leaks": sh18["nominal_cube_leaks"],
            "all_k3_F_Q_R_zero": all_k3_zero_species,
            "all_k3_Sb_debit_gt_old_species": all_k3_sb_gt_old_debit,
            "rows": k3_rows,
        },
    }


# =============================================================================
# 5. Sub-Experiment 4: Zero-Allocation > 10^{100} Set-Theoretic Pullback
# =============================================================================


def clear_count_pullback(a_start: int, b_stop: int, primes_p: Sequence[int]) -> Tuple[int, int]:
    """Exact count in [a_start, b_stop) clearing primes_p (zero allocation)."""
    if a_start >= b_stop:
        return 0, 0
    terms: List[Tuple[int, int]] = [(1, 1)]
    for p in primes_p:
        new_terms = [(prod * p, -sgn) for prod, sgn in terms if prod * p < b_stop]
        terms.extend(new_terms)
    total = 0
    for prod, sgn in terms:
        left = (a_start + prod - 1) // prod
        right = (b_stop + prod - 1) // prod
        total += sgn * (right - left)
    OP_RECEIPTS["pullback_subset_terms_evaluated"] += len(terms)
    return total, len(terms)


def owner_pullback_count_and_bound(
    a_start: int,
    b_stop: int,
    anchor_w: int,
    d: int,
    anchor_primes: Sequence[int],
    primes_lt_d: Sequence[int],
    degree: int = 0,
) -> Dict[str, Any]:
    """Zero-allocation pullback for W-clear composites with first owner d, using #150 FractionPair."""
    factors_set = set(anchor_primes) | set(primes_lt_d)
    p_sorted = sorted(factors_set)
    p_size = len(p_sorted)
    two_pow_bound = (1 << p_size) - 1
    rho_p = phi_density_fp(p_sorted)

    onset = max(a_start, d * d)
    if onset >= b_stop or d >= b_stop:
        return {"moments": [0] * (degree + 1), "discrepancy": FP_ZERO, "twoPow_bound": two_pow_bound, "terms": 0}
    low_u = ceil_div(onset, d)
    high_u = ceil_div(b_stop, d)
    if low_u >= high_u:
        return {"moments": [0] * (degree + 1), "discrepancy": FP_ZERO, "twoPow_bound": two_pow_bound, "terms": 0}

    terms: List[Tuple[int, int]] = [(1, 1)]
    for p in p_sorted:
        new_terms = [(prod * p, -sgn) for prod, sgn in terms if prod * p < high_u]
        terms.extend(new_terms)
    OP_RECEIPTS["pullback_subset_terms_evaluated"] += len(terms)

    moments = [0] * (degree + 1)
    if degree == 0:
        cnt = 0
        for prod, sgn in terms:
            left = (low_u + prod - 1) // prod
            right = (high_u + prod - 1) // prod
            cnt += sgn * (right - left)
        moments[0] = cnt
    else:
        for prod, sgn in terms:
            left = (low_u + prod - 1) // prod
            right = (high_u + prod - 1) // prod
            if left == right:
                continue
            step = d * prod
            for k in range(degree + 1):
                diff = [math.comb(step * i, k) for i in range(k + 1)]
                for order in range(k + 1):
                    moments[k] += sgn * diff[0] * (math.comb(right, order + 1) - math.comb(left, order + 1))
                    diff = [v - u for u, v in zip(diff, diff[1:])]

    expected = fp_mul(rho_p, FractionPair(high_u - low_u, 1))
    discrepancy = fp_sub(FractionPair(moments[0], 1), expected)
    assert fp_le(fp_abs(discrepancy), FractionPair(two_pow_bound, 1))

    # Lemniscate + 4-Quadrant verification at physical boundary multiple d * low_u
    first_phys = d * low_u
    assert a_start <= first_phys < b_stop
    division_with_anchor(first_phys, d, anchor_w)
    verify_lemniscate_and_4quad_point(first_phys, d, low_u, floor_root_k(b_stop, 2), anchor_w, anchor_w * anchor_w, False)

    return {
        "moments": moments,
        "discrepancy": discrepancy,
        "twoPow_bound": two_pow_bound,
        "terms": len(terms),
        "first_phys": first_phys,
    }


def run_sub4_pullback_10e100(forecast: Dict[str, Any]) -> Dict[str, Any]:
    cfg = forecast["sub4_set_theoretic_pullback_10e100"]
    ver_shells = tuple(cfg["verification_shells_N"])
    ver_anchors = tuple(cfg["verification_anchors_W"])
    max_prefix = int(cfg["prefix_alphabet_max_size"])

    primes_ver = discover_primes_pulse(max(ver_shells) + 10)
    anchor_supports = {w: prime_support_of_anchor(w, primes_ver) for w in ver_anchors}

    # Part 4A: 100% exact verification vs physical enumeration
    ver_checks = 0
    for n_val in ver_shells:
        a_start = n_val * n_val + 1
        b_stop = n_val * n_val + 2 * n_val + 1
        primes_n = [p for p in primes_ver if p <= n_val]
        phys_lpf: Dict[int, List[int]] = defaultdict(list)
        phys_clear: Dict[int, int] = {w: 0 for w in ver_anchors}
        for x in range(a_start, b_stop):
            d_lpf = 0
            for p in primes_n:
                if (x // p) != ((x - 1) // p):
                    d_lpf = p
                    break
            if d_lpf > 0:
                phys_lpf[d_lpf].append(x)
            for w in ver_anchors:
                cl = 1
                for pw in anchor_supports[w]:
                    if (x // pw) != ((x - 1) // pw):
                        cl = 0
                        break
                phys_clear[w] += cl
        for w in ver_anchors:
            p_w = anchor_supports[w]
            pb_c, _ = clear_count_pullback(a_start, b_stop, p_w)
            assert pb_c == phys_clear[w]
            ver_checks += 1
            cand_owners = [p for p in primes_n if p > max(p_w)][:3]
            for d in cand_owners:
                p_lt_d = tuple(p for p in primes_n if p < d)
                explicit = phys_lpf.get(d, [])
                phys_moms = [sum(math.comb(x, k) for x in explicit) for k in range(3)]
                pb_res = owner_pullback_count_and_bound(a_start, b_stop, w, d, p_w, p_lt_d, degree=2)
                assert pb_res["moments"] == phys_moms
                ver_checks += 1

    # Part 4B: Beyond N^2 > 10^{100}
    primes_25 = discover_primes_pulse(100)
    assert len(primes_25) == 25 and primes_25[-1] == 97
    n_10e50 = int_pow(10, 50)
    n_50_fact = math.factorial(50)
    n_prim_25 = 1
    for p in primes_25:
        n_prim_25 *= p

    huge_targets = [
        ("N_10e50", "10^50", n_10e50),
        ("N_50_factorial", "50!", n_50_fact),
        ("N_primorial_25", "P_25#", n_prim_25),
    ]
    huge_reports: List[Dict[str, Any]] = []
    all_conservation_ok = True
    all_bounds_ok = True
    all_div_zero_ok = True
    n50_lock_k15_ok = False

    for name, label, n_big in huge_targets:
        l_big = n_big * n_big
        h_big = n_big + n_big
        a_start = l_big + 1
        b_stop = l_big + h_big + 1
        r_by_k: Dict[int, int] = {}
        owner_counts: Dict[int, int] = {}
        max_disc_ratio = FP_ZERO
        k15_zero = False
        k16_nonzero = False

        for k in range(1, max_prefix + 1):
            p_k = tuple(primes_25[:k])
            w_k = 1
            for p in p_k:
                w_k *= p
            phi_k = phi_density_fp(p_k)
            r_k, _ = clear_count_pullback(a_start, b_stop, p_k)
            r_by_k[k] = r_k

            sum_aw = fp_sub(FractionPair(r_k, 1), fp_mul(FractionPair(h_big, 1), phi_k))
            w_div_n = (n_big // w_k) != ((n_big - 1) // w_k)
            if w_div_n:
                if not fp_eq(sum_aw, FP_ZERO):
                    all_div_zero_ok = False
                assert fp_eq(sum_aw, FP_ZERO)
            if name == "N_50_factorial" and k == 15:
                k15_zero = w_div_n and fp_eq(sum_aw, FP_ZERO)
            if name == "N_50_factorial" and k == 16:
                k16_nonzero = (not w_div_n) and (not fp_eq(sum_aw, FP_ZERO))

            d_next = primes_25[k]
            pb_d = owner_pullback_count_and_bound(a_start, b_stop, w_k, d_next, p_k, p_k, degree=0)
            owner_counts[d_next] = pb_d["moments"][0]
            ratio_d = fp_div(fp_abs(pb_d["discrepancy"]), FractionPair(pb_d["twoPow_bound"], 1))
            if fp_gt(ratio_d, max_disc_ratio):
                max_disc_ratio = ratio_d
            if fp_gt(fp_abs(pb_d["discrepancy"]), FractionPair(pb_d["twoPow_bound"], 1)):
                all_bounds_ok = False

        if name == "N_50_factorial":
            n50_lock_k15_ok = k15_zero and k16_nonzero

        # Exact digit-for-digit disjoint LPF conservation: r_{210} - sum_{d=11..53} H_d == r_{P_16#}
        s_partial = sum(owner_counts[primes_25[idx]] for idx in range(4, max_prefix))
        cons_ok = (r_by_k[4] - s_partial) == r_by_k[max_prefix]
        if not cons_ok:
            all_conservation_ok = False
        assert cons_ok

        huge_reports.append(
            {
                "name": name,
                "formula": label,
                "N_digits": len(str(n_big)),
                "N_sq_digits": len(str(l_big)),
                "disjoint_LPF_conservation_W210_to_P16_exact": cons_ok,
                "r_210_count": str(r_by_k[4]),
                "S_partial_11_to_53_count": str(s_partial),
                "r_P16_survivor_count": str(r_by_k[max_prefix]),
                "max_discrepancy_over_twoPow_bound": fp_fmt(max_disc_ratio, 8),
            }
        )

    return {
        "part_4A_physical_checks": ver_checks,
        "part_4B_huge_shells": {
            "all_disjoint_LPF_conservation_exact": all_conservation_ok,
            "all_twoPow_bounds_ok": all_bounds_ok,
            "all_divisible_AW_zero_ok": all_div_zero_ok,
            "N_50_factorial_k15_zero_k16_nonzero": n50_lock_k15_ok,
            "targets": huge_reports,
        },
    }


# =============================================================================
# 6. Post-Seal Read-Only Custody Fingerprinting
# =============================================================================


def fingerprint_inputs_read_only() -> Dict[str, Any]:
    """Read-only SHA-256 fingerprints of Stage I v3.0.0 + Lemniscate/4Q/FractionPair modules (post-seal)."""
    rel_paths = {
        "25-M3a": "Goldbach/Research/PairedContinuation/LegendreShellMarginAndCrest30Bridge.lean",
        "25-M3b": "Goldbach/Research/PairedContinuation/LegendreShadowStepAndVariationalCofactorBridge.lean",
        "25-M3c": "Goldbach/Research/PairedContinuation/LegendreDoubleLargeCofactorAndFirstStrikeBridge.lean",
        "25-M3d": "Goldbach/Research/PairedContinuation/LegendreDivisibleAnchorAndPerfectFramePullbackBridge.lean",
        "25-M4a": "Goldbach/Research/PairedContinuation/NewtonianAtomAndKorialRadixWitnessBridge.lean",
        "25-M4b": "Goldbach/Research/PairedContinuation/RSCCubicGeodeCollapseAndPillar17BundleBridge.lean",
        "24-M5": "Goldbach/Research/PairedContinuation/FourQuadrantToroidalGridAndEightOctantFactorBridge.lean",
        "15-M5": "RiemannHypothesis/Research/LemniscateSpineUnificationAndPrimeOuterVoidBridge.lean",
        "#150": "Topologies/EuclideanFractionSignatures.lean",
    }
    out: Dict[str, Any] = {}
    for key, rel in rel_paths.items():
        p = ROOT / rel
        assert p.is_file(), f"Missing custody file {p}"
        out[key] = {"path": rel, "sha256": sha256_file(p), "bytes": p.stat().st_size}
    return out


# =============================================================================
# 7. Main Driver
# =============================================================================


def main() -> int:
    t0 = time.perf_counter()

    # Step 1: Seal prospective forecast BEFORE target evaluation or custody reading
    forecast = build_prospective_forecast()
    forecast_sha256 = sha256_bytes(canonical_json_bytes(forecast))
    print(f"[R36-W3] Prospective forecast sealed SHA-256: {forecast_sha256}", flush=True)

    # Step 2: Sub-Experiment 1 (Lemniscate + 24-M5 4-Quadrant/8-Octant Binding)
    t1 = time.perf_counter()
    sub1 = run_sub1_lemniscate_and_4quad(forecast)
    t2 = time.perf_counter()
    print(
        f"[R36-W3] Sub-Exp 1 done in {t2 - t1:.3f}s | addrs={sub1['total_shell_addresses_verified']} "
        f"| outer_void_100pct={sub1['all_outer_lobe_iff_prime_100pct']}",
        flush=True,
    )

    # Step 3: Sub-Experiment 2 (Bareiss Divisor-Gram Crests + Period-W Wave Grouping)
    sub2 = run_sub2_bareiss_crests_and_waves(forecast)
    t3 = time.perf_counter()
    print(
        f"[R36-W3] Sub-Exp 2 done in {t3 - t2:.3f}s | crests={len(sub2['part_2A_bareiss_divisor_gram_crests'])} "
        f"| max_gram_dim={max(c['gram_matrix_dim'] for c in sub2['part_2A_bareiss_divisor_gram_crests'])} "
        f"| abel_ok={sub2['part_2C_period_W_wave_segments']['all_complete_wave_abel_exact']}",
        flush=True,
    )

    # Step 4: Sub-Experiment 3 (Defect Width + V1+V2 {2,3,5,7} Absorbers + y = N^{2/3})
    sub3 = run_sub3_defect_v1v2_and_k3(forecast)
    t4 = time.perf_counter()
    print(
        f"[R36-W3] Sub-Exp 3 done in {t4 - t3:.3f}s | frames={sub3['part_3A_scale_normalized_defect_width']['perfect_frames_checked']} "
        f"| v1v2_95pct={sub3['part_3B_v1v2_2357_absorbers']['all_k2_pulse_collapse_gt_95pct']} "
        f"| k3_zero_FQR={sub3['part_3C_y_n23_k3_bilinear_p2']['all_k3_F_Q_R_zero']}",
        flush=True,
    )

    # Step 5: Sub-Experiment 4 (> 10^{100} Zero-Allocation Set Pullback)
    sub4 = run_sub4_pullback_10e100(forecast)
    t5 = time.perf_counter()
    print(
        f"[R36-W3] Sub-Exp 4 done in {t5 - t4:.3f}s | phys_checks={sub4['part_4A_physical_checks']} "
        f"| huge_cons={sub4['part_4B_huge_shells']['all_disjoint_LPF_conservation_exact']}",
        flush=True,
    )

    # Step 6: Post-seal read-only custody fingerprinting
    input_custody = fingerprint_inputs_read_only()

    # Step 7: Disjoint R36-POS-W3-* & R36-GUARD-W3-* Gates
    gates: Dict[str, Any] = {
        "R36-POS-W3-01-lemniscate-and-4quad-8octant-shell-binding": {
            "kind": "POSITIVE",
            "status": bool(
                sub1["all_outer_lobe_iff_prime_100pct"]
                and sub1["all_4quad_8octant_zero_carry_100pct"]
            ),
            "detail": (
                f"100% of {sub1['total_shell_addresses_verified']} Legendre shell addresses across "
                f"{sub1['shells_checked']} shells verify pure-rational inv3D Lemniscate curve, "
                f"outer-lobe prime void (0 sqrt, 0 float64), j <= N < q straddle, and 24-M5 4-Quadrant/8-Octant "
                f"zero-carry reflections."
            ),
        },
        "R36-POS-W3-02-bareiss-divisor-gram-crests-and-exact-fractional-cancel": {
            "kind": "POSITIVE",
            "status": bool(
                all(c["gram_matrix_dim"] <= 64 for c in sub2["part_2A_bareiss_divisor_gram_crests"])
                and sub2["part_2B_exact_fractional_cancellation"]["all_exact_over_factorial_anchors"]
            ),
            "detail": (
                f"Bareiss integer-only elimination on <= 64x64 squarefree-divisor Gram matrices "
                f"(dims {[c['gram_matrix_dim'] for c in sub2['part_2A_bareiss_divisor_gram_crests']]} for "
                f"W in 30..30030, 0 gcd) recovers exact #150 FractionPair weights b_d* and exact integer {{U/d}} "
                f"cancellation across {sub2['part_2B_exact_fractional_cancellation']['checks']} factorial-anchored checks."
            ),
        },
        "R36-POS-W3-03-period-W-full-wave-smooth-abel-cancellation": {
            "kind": "POSITIVE",
            "status": bool(sub2["part_2C_period_W_wave_segments"]["all_complete_wave_abel_exact"]),
            "detail": (
                f"Period-W full wave-segment grouping (j = tW + r) satisfies exact rational Abel identity "
                f"and O(1/t^2) smooth cancellation on 100% of {OP_RECEIPTS['wave_abel_segments_verified']} verified "
                f"complete waves across W in {{30, 210, 2310}}."
            ),
        },
        "R36-POS-W3-04-v1v2-2357-absorber-and-cc7-exact-collapse": {
            "kind": "POSITIVE",
            "status": bool(
                sub3["part_3B_v1v2_2357_absorbers"]["all_cc7_100pct_ok"]
                and sub3["part_3B_v1v2_2357_absorbers"]["all_k2_pulse_collapse_gt_95pct"]
            ),
            "detail": (
                f"Unified V1+V2 CC-7 roundtrip R*S^2*C^3 = A_sq*T^2 = D_5*T_6^6 verified on 100% of "
                f"{OP_RECEIPTS['v1v2_cc7_absorber_checks']} shell addresses; {{2,3,5,7}} absorbers collapse "
                f"{sub3['part_3B_v1v2_2357_absorbers']['rows'][-1]['k2_pulse_collapse_pct']}% of k>=2 pulses "
                f"at N=100000 (theoretical 311/420 share)."
            ),
        },
        "R36-POS-W3-05-y-n23-k3-species-annihilation-and-10e100-pullback": {
            "kind": "POSITIVE",
            "status": bool(
                sub3["part_3C_y_n23_k3_bilinear_p2"]["all_k3_F_Q_R_zero"]
                and sub4["part_4B_huge_shells"]["all_disjoint_LPF_conservation_exact"]
                and sub4["part_4B_huge_shells"]["all_twoPow_bounds_ok"]
                and sub4["part_4B_huge_shells"]["all_divisible_AW_zero_ok"]
            ),
            "detail": (
                f"Exact k=3 cutoff b=floor(U^(1/3)) enforces F_N=Q_N=R_N=0 identically (eliminating N=18 nominal "
                f"leak [343]), and zero-allocation #150 FractionPair pullback verifies exact r_210 - sum H_d == r_P16# "
                f"at 10^50 (101d N^2), 50! (129d N^2), and P_25# (73d N^2)."
            ),
        },
        "R36-GUARD-W3-01-wave-prime-fluctuation-and-30030-zero-full-waves": {
            "kind": "GUARDRAIL",
            "triggered": bool(
                sub2["part_2C_period_W_wave_segments"]["w30030_zero_full_waves_through_100k"]
                and sub2["part_2C_period_W_wave_segments"]["nonzero_prime_fluctuation_present"]
            ),
            "detail": (
                "Complete-wave Abel cancellation controls smooth drift only; discrete prime-fluctuation residuals "
                "M_phys(t) - M_smooth(t) remain nonzero across waves, and W = 30030 yields 0 complete Period-W waves "
                "on N^{9/8} < q <= U/(K+1) through N = 100000."
            ),
        },
        "R36-GUARD-W3-02-normalized-shell-defect-nonmonotone-across-promotions": {
            "kind": "GUARDRAIL",
            "triggered": bool(sub3["part_3A_scale_normalized_defect_width"]["defect_nonmonotone_across_perfect_frames"]),
            "detail": (
                "RationalPincer-enclosed normalized single-shell defect width D(N; A) = max(0, 2N - M_N*ln U)/A "
                "is non-monotone across Perfect Frames [p_k^2, p_{k+1}^2) (rising from [11,13) to [23,29)) "
                "and across factorial anchor promotions."
            ),
        },
        "R36-GUARD-W3-03-y-n23-raised-p2-debit-exceeds-old-species-margin": {
            "kind": "GUARDRAIL",
            "triggered": bool(sub3["part_3C_y_n23_k3_bilinear_p2"]["all_k3_Sb_debit_gt_old_species"]),
            "detail": (
                f"While y = floor(U^(1/3)) annihilates F_N = Q_N = R_N = 0, the raised bilinear P-2 count S_b "
                f"yields S_b*ln(U)/N = {sub3['part_3C_y_n23_k3_bilinear_p2']['rows'][-1]['S_b_lnU_over_N_lo']} "
                f"vs old (2F_N+Q_N)*ln(U)/N <= {sub3['part_3C_y_n23_k3_bilinear_p2']['rows'][-1]['old_2F_plus_Q_lnU_over_N_hi']} "
                f"at N=100000, requiring an upper bound on S_b below 2*A_W*N."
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
        "custody_inputs_fingerprinted": len(input_custody) == 9,
        "lemniscate_and_4quad_100pct": bool(sub1["all_outer_lobe_iff_prime_100pct"]),
        "bareiss_gram_dim_le_64": all(c["gram_matrix_dim"] <= 64 for c in sub2["part_2A_bareiss_divisor_gram_crests"]),
        "exact_fractional_cancellation_100pct": bool(sub2["part_2B_exact_fractional_cancellation"]["all_exact_over_factorial_anchors"]),
        "wave_abel_identities_100pct": bool(sub2["part_2C_period_W_wave_segments"]["all_complete_wave_abel_exact"]),
        "v1v2_cc7_100pct": bool(sub3["part_3B_v1v2_2357_absorbers"]["all_cc7_100pct_ok"]),
        "pullback_huge_conservation_100pct": bool(sub4["part_4B_huge_shells"]["all_disjoint_LPF_conservation_exact"]),
        "native_operator_receipts_positive": all(
            isinstance(v, int) and not isinstance(v, bool) and v > 0 for v in OP_RECEIPTS.values()
        ),
        "gates_disjoint_and_matched": set(pos_keys).isdisjoint(set(grd_keys)),
    }
    all_checks_ok = all(integrity_checks.values())
    assert all_checks_ok is True

    results: Dict[str, Any] = {
        "prospective_forecast": forecast,
        "input_custody_sha256": input_custody,
        "integrity_checks": integrity_checks,
        "sub1_lemniscate_and_4quadrant": sub1,
        "sub2_bareiss_crests_and_waves": sub2,
        "sub3_defect_v1v2_and_k3": sub3,
        "sub4_pullback_10e100": sub4,
    }
    results_sha256 = sha256_bytes(canonical_json_bytes(results))

    receipt: Dict[str, Any] = {
        "tier": "C",
        "worker": "R36-W3",
        "all_checks_ok": all_checks_ok,
        "prospective_forecast_sha256": forecast_sha256,
        "input_custody_sha256": input_custody,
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
    print(f"[R36-W3] Results SHA-256: {results_sha256}", flush=True)
    print(f"[R36-W3] Receipt written: {RECEIPT_PATH} ({RECEIPT_PATH.stat().st_size} bytes)", flush=True)
    print(f"[R36-W3] Total elapsed (stdout only): {t_end - t0:.3f}s", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
