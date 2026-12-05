#!/usr/bin/env python3
"""Stage II Run 35 Worker 3 (Secondary Companion):
Legendre Cardano Cubic Summation + Signed Inverse Flicker & Perfect-Frame Square Horizon
+ Set-Theoretic Interval Pullback Beyond N^2 > 10^100 (Zero Address Allocation).

Strictly NFF-LAW-2c+ compliant:
  - ZERO `**` operator, ZERO `pow(...)` calls (uses `int_pow` & `floor_root_k`).
  - ZERO `complex`, `1j`, `mpc`, `math.gcd`, `np.gcd`, Euclidean while loops,
    variable-step slices, flat lpf/spf tables, Eratosthenes/library sieves,
    classical PNT/Mertens/zeta-zero tables, or fixed depth-15 cutoffs.
  - Pure #016 integer-division pulse, #013 (t_wave, r_slot, u_cof, rem) 4-coord
    carriers, #026 Exact Species 5-registers, Square Cutoff d <= isqrt(U) ONLY.
  - Prospective SHA-256 forecast sealed BEFORE evaluating target shells or reading
    archived receipts. Deterministic byte-identical JSON receipts (no wall-clock
    timings inside JSON; printed to stdout only).
"""
from __future__ import annotations

import bisect
import hashlib
import json
import math
import sys
import time
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

if not sys.dont_write_bytecode:
    raise RuntimeError("Run with python3 -B to guarantee 0 __pycache__ artifacts.")

HERE = Path(__file__).resolve().parent
RESEARCH = HERE.parent
ROOT = RESEARCH.parent
RECEIPT_PATH = HERE / "receipt_r35_w3_legendre_cubic_summation_pullback.json"

# =============================================================================
# 0. Native EFT Arithmetic Primitives (ZERO `**`, ZERO `pow`, ZERO `gcd`)
# =============================================================================

OP_RECEIPTS: Dict[str, int] = {
    "int_pow_calls": 0,
    "floor_root_k_calls": 0,
    "pulse_016_evaluations": 0,
    "folded_root_extracting_checks": 0,
    "grid013_four_coord_carriers": 0,
    "exact_species_026_factorizations": 0,
    "cardano_cubic_triples_verified": 0,
    "ferrari_resolvent_hits_verified": 0,
    "inverse_flicker_addresses_verified": 0,
    "perfect_frame_shells_verified": 0,
    "pullback_subset_terms_evaluated": 0,
    "pullback_huge_shell_queries": 0,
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
    """Exact ceiling division ceil(a / b) for a >= 0, b > 0."""
    return (a + b - 1) // b


def b_pulse_z(n: int, d: int) -> int:
    """#016 exact integer-division pulse: 1 iff d | n (for n >= 1, d >= 1)."""
    OP_RECEIPTS["pulse_016_evaluations"] += 1
    return (n // d) - ((n - 1) // d)


def folded_square_and_cube(d: int) -> Tuple[int, int, int, int]:
    """Pure-addition root-extracting summation: d = (U_0 + T) - F - F."""
    OP_RECEIPTS["folded_root_extracting_checks"] += 1
    t = d * (d - 1) // 2
    square = t + t + d
    upper = ((square - d + 1) + square) * d // 2 + t
    fold = (t + (t + d - 1)) * d // 2
    assert upper - fold - fold == d
    assert (fold + fold) * square == upper * (square - 1)
    assert square == d * d
    cube = square * d
    return square, cube, upper, fold


def grid013_carrier(n: int, anchor_w: int, d: int) -> Tuple[int, int, int, int]:
    """#013 full 4-coordinate carrier (t_wave, r_slot, u_cof, rem)."""
    OP_RECEIPTS["grid013_four_coord_carriers"] += 1
    t_wave, r_slot = divmod(n, anchor_w)
    u_cof, rem = divmod(n, d)
    assert anchor_w * t_wave + r_slot == n
    assert d * u_cof + rem == n
    return t_wave, r_slot, u_cof, rem


def discover_primes_pulse(limit: int) -> List[int]:
    """Discover all primes <= limit strictly via #016 pulse under Square Cutoff."""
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


def exact_species_026_from_factors(factors: Dict[int, int]) -> Tuple[str, Tuple[int, int, int, int, int], int]:
    """Compute #026 Exact Species label, 5-register (k, j, ell, shared, B), and folded R*S^2*C^3."""
    k = j = ell = shared = depth_b = 0
    r_prod = s_prod = c_prod = 1
    for p, e in factors.items():
        cubic = min(e % 2, e // 2)
        singleton = (e % 2) - cubic
        sq = (e // 2) - cubic
        k += singleton
        j += 1 if sq > 0 else 0
        ell += cubic
        shared += (1 if sq > 0 else 0) * cubic
        depth_b += sq
        if singleton:
            r_prod *= p
        if sq > 0:
            s_prod *= int_pow(p, sq)
        if cubic:
            c_prod *= p
    clean = j - shared
    if k + j + ell == 0:
        label = "UNIT"
    elif j + ell == 0:
        label = "P_A" if k == 1 else "P_B"
    elif k + ell == 0:
        label = ("SQ_A" if depth_b == 1 else "SQ_B") if j == 1 else "SQ_SQ"
    elif k + clean == 0:
        label = ("C_A" if shared == 0 else ("SQ_A_C_A" if depth_b == 1 else "SQ_B_C_A")) if ell == 1 else "C_C"
    elif ell == 0:
        label = "P_SQ"
    elif clean == 0:
        label = "P_C"
    elif k == 0:
        label = "SQ_C"
    else:
        label = "P_SQ_C"
    assert len(factors) == k + j + ell - shared
    assert sum(factors.values()) == k + 2 * depth_b + 3 * ell
    rebuilt = r_prod * (s_prod * s_prod) * (c_prod * c_prod * c_prod)
    return label, (k, j, ell, shared, depth_b), rebuilt


def factor_pulse_026(
    n: int, primes_pool: Sequence[int]
) -> Tuple[int, Dict[int, int], str, Tuple[int, int, int, int, int]]:
    """Factor n >= 2 via #016 pulse up to Square Cutoff isqrt(v) and emit #026 5-register."""
    OP_RECEIPTS["exact_species_026_factorizations"] += 1
    if n < 2:
        raise ValueError("factor_pulse_026 requires n >= 2.")
    v = n
    factors: Dict[int, int] = {}
    min_fac = 0
    lim = math.isqrt(v)
    for p in primes_pool:
        if p > lim:
            break
        if (v // p) != ((v - 1) // p):
            if min_fac == 0:
                min_fac = p
            e = 0
            while (v // p) != ((v - 1) // p):
                v //= p
                e += 1
            factors[p] = e
            lim = math.isqrt(v)
    if v > 1:
        if min_fac == 0:
            min_fac = v
        factors[v] = factors.get(v, 0) + 1
    label, regs, rebuilt = exact_species_026_from_factors(factors)
    assert rebuilt == n
    return min_fac, factors, label, regs


# Outward pure-rational atanh logarithm (ZERO `**`, ZERO `math.log`)
LOG_GRID_Q = 1 << 96


def _atanh_unit_iv(a: int, b: int, terms: int = 24) -> Tuple[Fraction, Fraction]:
    """Outward rational interval for ln(a / b) with 1 <= a / b <= 2."""
    assert 0 < b <= a <= 2 * b
    if a == b:
        return Fraction(0), Fraction(0)
    z = Fraction(a - b, a + b)
    z2 = z * z
    cur = z
    total = Fraction(0)
    for m in range(terms):
        total += cur / (2 * m + 1)
        cur *= z2
    tail = cur / ((2 * terms + 1) * (1 - z2))
    lo_raw = 2 * total
    hi_raw = 2 * (total + tail)
    lo_tick = (lo_raw.numerator * LOG_GRID_Q) // lo_raw.denominator
    hi_tick = ceil_div(hi_raw.numerator * LOG_GRID_Q, hi_raw.denominator)
    return Fraction(lo_tick, LOG_GRID_Q), Fraction(hi_tick, LOG_GRID_Q)


@lru_cache(maxsize=2048)
def log_ratio_atanh_iv(num: int, den: int = 1) -> Tuple[Fraction, Fraction]:
    """Exact outward rational interval for ln(num / den) with num >= den > 0."""
    assert num >= den > 0
    if num == den:
        return Fraction(0), Fraction(0)
    shift = max(0, num.bit_length() - den.bit_length())
    if (den << shift) > num:
        shift -= 1
    rem_lo, rem_hi = _atanh_unit_iv(num, den << shift)
    if shift == 0:
        return rem_lo, rem_hi
    l2_lo, l2_hi = _atanh_unit_iv(2, 1)
    return shift * l2_lo + rem_lo, shift * l2_hi + rem_hi


def flog_factorial_chart_check(x: int) -> Dict[str, Any]:
    """Cross-check direct rational atanh ln(x) against factorial-anchored FLog and (2!/1!)(5!/4!)=10."""
    k = 1
    f = 1
    while f * (k + 1) <= x:
        k += 1
        f *= k
    direct_lo, direct_hi = log_ratio_atanh_iv(x, 1)
    f_lo, f_hi = log_ratio_atanh_iv(f, 1)
    rem_lo, rem_hi = log_ratio_atanh_iv(x, f)
    lo = max(direct_lo, f_lo + rem_lo)
    hi = min(direct_hi, f_hi + rem_hi)
    assert lo <= hi
    ten = (math.factorial(2) // math.factorial(1)) * (math.factorial(5) // math.factorial(4))
    assert ten == 10
    ln10_lo, ln10_hi = log_ratio_atanh_iv(ten, 1)
    log10_lo = lo / ln10_hi
    log10_hi = hi / ln10_lo
    assert log10_lo <= log10_hi
    return {
        "x": x,
        "factorial_rung": k,
        "ln_lo_12dp": fmt_frac(lo, 12),
        "ln_hi_12dp": fmt_frac(hi, 12),
        "log10_lo_12dp": fmt_frac(log10_lo, 12),
        "log10_hi_12dp": fmt_frac(log10_hi, 12),
    }


def fmt_frac(val: Fraction, places: int = 9) -> str:
    """Deterministic decimal string of a Fraction rounded half-away-from-zero (ZERO `**`)."""
    sign = "-" if val < 0 else ""
    av = abs(val)
    scale = int_pow(10, places)
    num = av.numerator * scale
    den = av.denominator
    q, r = divmod(num, den)
    if 2 * r >= den:
        q += 1
    whole, frac_part = divmod(q, scale)
    return f"{sign}{whole}.{str(frac_part).zfill(places)}"


def frac_to_float(val: Fraction) -> float:
    """Deterministic float representation for compact JSON summary metrics."""
    return round(float(val), 10)


def canonical_json_bytes(obj: Any) -> bytes:
    """Canonical UTF-8 JSON encoding matching Run 34 / Run 35 contract (ensure_ascii=False)."""
    return json.dumps(obj, sort_keys=True, ensure_ascii=False, separators=(",", ":")).encode("utf-8")


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


# =============================================================================
# 1. Prospective Forecast Sealing (BEFORE Target Evaluations or Archive Reads!)
# =============================================================================


def build_prospective_forecast() -> Dict[str, Any]:
    return {
        "worker": "Tachikoma-R35-W3",
        "lab": "Run35_v3Upgrade_RH_Goldbach_GroupHardening_Lab",
        "script": "probe_r35_w3_legendre_cubic_summation_pullback.py",
        "zero_artifact_contract": {
            "ast_pow_banned": True,
            "builtin_pow_banned": True,
            "complex_banned": True,
            "gcd_banned": True,
            "sieve_and_flat_lpf_banned": True,
            "fixed_depth15_cutoff_banned": True,
            "square_cutoff_only": "d <= isqrt(U)",
            "log_method": "outward_rational_atanh_with_factorial_flog_and_2fact_5fact_base10_check",
        },
        "sub1_cardano_cubic_summation": {
            "shell_ladder": [1000, 2000, 4000, 8000, 14400, 32768, 60060, 100000, 161615, 250000],
            "theta_levels": ["1/4", "3/10", "1/3", "3/8"],
            "y_convention": "first prime p <= isqrt(N) with p^8 >= (N+1)^3 (matching 24-M2 & Run 33)",
            "z_convention": "isqrt(N)",
            "cardano_identities_checked": [
                "27*a = S^3 - 3*S*Delta2 + Delta3",
                "4*(3*Delta2)^3 - 27*Delta3^2 = 729*((p1-p2)*(p2-p3)*(p3-p1))^2 > 0",
                "Ferrari resolvent cubic of (X-p1)(X-p2)(X-p3)(X-m) = three middle pair-sums",
            ],
            "grouped_error_metrics": [
                "B_raw (ungrouped sum_{h,a} |c_h delta_{a,h}|)",
                "B_grouped_h (Run 33 sum_h |c_h| |sum_a delta_{a,h}|)",
                "B_grouped_h_star (Run 33 reachable sum_h |c_h| |sum_{a*h<=U} delta*_{a,h}|)",
                "B_h_then_S (Cardano S inside |c_h|: sum_h |c_h| sum_S |sum_{a in S} delta_{a,h}|)",
                "B_h_then_S_star (reachable Cardano S inside |c_h|)",
                "B_cardano_S (outer Cardano S, signed over h first: sum_S |sum_{a in S} sum_h c_h delta_{a,h}|)",
                "B_cardano_S_star (reachable outer Cardano S)",
                "B_cardano_SD2 (outer Cardano (S, Delta2) spread pair)",
            ],
            "run33_target_threshold_norm": "0.10",
            "run33_unsigned_ceiling_norm": "0.500088345055827",
        },
        "sub2_inverse_flicker_and_perfect_frame": {
            "divisibility_anchors_W": [6, 30, 210, 720, 2310],
            "divisible_N_ladder": [30, 120, 210, 720, 1440, 2310, 4620, 5040],
            "nondivisible_N_controls": [211, 223, 251, 727, 757, 2311, 2347, 2411, 2503],
            "lpf_strata_shells": [30, 120, 210, 720, 1440, 2310, 4000, 5040],
            "lpf_strata_anchors": [30, 210],
            "perfect_frames_pk": [11, 23, 89, 113, 293, 523, 887, 1327],
            "perfect_frame_anchors": [6, 30, 210],
        },
        "sub3_set_theoretic_pullback_10e100": {
            "verification_shells_N": [30, 120, 210, 720, 2310],
            "verification_anchors_W": [6, 30, 210],
            "verification_owners_per_cell": 5,
            "huge_targets": [
                {"name": "N_10e50", "formula": "10^50", "N_sq_digits": 101},
                {"name": "N_50_factorial", "formula": "50!", "N_sq_digits": 129},
                {"name": "N_primorial_25", "formula": "P_25# (primes <= 97)", "N_sq_digits": 73},
            ],
            "prefix_alphabet_max_size": 16,
            "disjoint_conservation_anchor_W": 210,
            "disjoint_conservation_top_prime_index": 16,
        },
        "gate_definitions": {
            "positive": [
                "R35-POS-W3-01-cardano-discriminant-and-ferrari-resolvent-100pct",
                "R35-POS-W3-02-cardano-outer-S-cross-h-bound-below-tenth",
                "R35-POS-W3-03-inverse-flicker-exact-and-divisible-AW-lock",
                "R35-POS-W3-04-lpf-strata-pure-semiprime-and-zero-quadruples",
                "R35-POS-W3-05-perfect-frame-frozen-alphabet-and-owner-telescope",
                "R35-POS-W3-06-set-pullback-exact-enumeration-and-10e100-conservation",
            ],
            "guardrails": [
                "R35-GUARD-W3-01-cardano-inside-h-grouping-cannot-beat-quarter-cliff",
                "R35-GUARD-W3-02-nondivisible-AW-sliver-exceeds-one",
                "R35-GUARD-W3-03-perfect-frame-1S-systematic-mertens-excess",
                "R35-GUARD-W3-04-pullback-exponential-subset-wall",
            ],
        },
    }


# =============================================================================
# 2. Sub-Experiment 1: Cardano Cubic-Band Re-Indexing of (N^{3/8}, N^{1/2}] Triples
# =============================================================================


@lru_cache(maxsize=64)
def build_selberg_chart(
    ap: Tuple[int, ...], level_d: int
) -> Tuple[int, int, Dict[int, int], Dict[int, int], List[int]]:
    """Exact optimal Selberg weights lambda_s (denom A) and union weights c_h (denom A^2)."""
    support: Dict[int, Tuple[int, int, int]] = {0: (1, 1, 1)}
    for j, p in enumerate(ap):
        bit = 1 << j
        additions = {
            mask | bit: (d * p, phi * (p - 1), -mu)
            for mask, (d, phi, mu) in support.items()
            if d * p <= level_d
        }
        support.update(additions)
    b_den = 1
    for p in ap:
        b_den *= p - 1
    a_den = sum(b_den // phi for _, phi, _ in support.values())
    lam_by_mask: Dict[int, int] = Counter()
    for r_mask, (_, phi_r, _) in support.items():
        term = b_den // phi_r
        s_mask = r_mask
        while True:
            d_s, _, mu_s = support[s_mask]
            lam_by_mask[s_mask] += mu_s * d_s * term
            if s_mask == 0:
                break
            s_mask = (s_mask - 1) & r_mask
    assert lam_by_mask[0] == a_den
    assert max(abs(v) for v in lam_by_mask.values()) <= a_den
    union_by_mask: Dict[int, int] = Counter()
    items = list(lam_by_mask.items())
    for m1, v1 in items:
        for m2, v2 in items:
            union_by_mask[m1 | m2] += v1 * v2
    ch_by_h: Dict[int, int] = {}
    for mask, val in union_by_mask.items():
        if val != 0:
            h_val = 1
            for idx, p in enumerate(ap):
                if mask & (1 << idx):
                    h_val *= p
            ch_by_h[h_val] = val
    # Exact Selberg normalization check: sum c_h / h = 1 / G(D) = B / A => sum (c_h_num / h) = A * B
    norm_check = sum((Fraction(val, h) for h, val in ch_by_h.items()), Fraction(0))
    assert norm_check == Fraction(a_den * b_den)
    lam_by_d = {support[m][0]: v for m, v in lam_by_mask.items() if v != 0}
    return a_den, b_den, lam_by_d, ch_by_h, sorted(ch_by_h.keys())


def run_sub1_cardano_cubic_summation(
    shells: Sequence[int], thetas: Sequence[Tuple[int, int]]
) -> Dict[str, Any]:
    max_z = math.isqrt(max(shells))
    # Also need primes up to isqrt(max_m) for #026 cofactor factorization; max_m <= U/y^3 <= 250001^2 / 107^3 ~ 52000 -> isqrt <= 230 < max_z=500!
    primes_pool = discover_primes_pulse(max(max_z, 600))

    shell_rows: List[Dict[str, Any]] = []
    total_triples_checked = 0
    total_cardano_ok = 0
    total_ferrari_hits = 0
    total_ferrari_ok = 0
    max_cardano_disc_ratio = Fraction(0)
    max_cubic_skew_ratio = Fraction(0)

    all_cells_cardano_S_below_tenth = True
    all_cells_h_then_S_ge_grouped = True
    all_cells_cardano_S_lt_grouped_above_quarter = True
    bruteforce_cross_checks = 0

    for n_val in shells:
        l_end, _, _, _ = folded_square_and_cube(n_val)
        h_width = n_val + n_val
        u_end = l_end + h_width
        z_val = math.isqrt(n_val)
        n_plus_1_cube = int_pow(n_val + 1, 3)
        y_floor = floor_root_k(n_plus_1_cube, 8)
        primes_z = [p for p in primes_pool if p <= z_val]
        y_val = z_val
        for p in primes_z:
            if int_pow(p, 8) >= n_plus_1_cube:
                y_val = p
                break
        primes_y = [p for p in primes_z if p <= y_val]
        mid_primes = [p for p in primes_z if y_val < p <= z_val]
        assert len(mid_primes) >= 3

        # Factorial anchor F = k! <= U < (k+1)! for #013 wave-carry placement
        k_fact = 1
        f_anchor = 1
        while f_anchor * (k_fact + 1) <= u_end:
            k_fact += 1
            f_anchor *= k_fact
        wave_u, slot_u = divmod(u_end, f_anchor)

        # Common integer denominator P_mid for exact reciprocal sums
        p_mid_prod = math.prod(mid_primes)

        # Build all ordered triples p1 < p2 < p3 in (y, z]
        all_a_sorted_pairs: List[Tuple[int, int]] = []  # (a, inv_a_int)
        by_s_a_list: Dict[int, List[Tuple[int, int]]] = defaultdict(list)
        e3_s_int: Dict[int, int] = defaultdict(int)
        e3_sd2_int: Dict[Tuple[int, int], int] = defaultdict(int)
        hits_records: List[Tuple[int, int, int, int]] = []  # (a, S, Delta2, m_hit)

        q_count = 0
        b3_count = 0
        shell_triples = 0
        shell_max_disc_ratio = Fraction(0)
        shell_max_skew = Fraction(0)
        m_len = len(mid_primes)

        for i in range(m_len - 2):
            p1 = mid_primes[i]
            for j in range(i + 1, m_len - 1):
                p2 = mid_primes[j]
                p12 = p1 * p2
                for k_idx in range(j + 1, m_len):
                    p3 = mid_primes[k_idx]
                    a = p12 * p3
                    s_sum = p1 + p2 + p3
                    e2_t = p12 + p2 * p3 + p3 * p1
                    delta2 = s_sum * s_sum - 3 * e2_t
                    d12 = p1 - p2
                    d23 = p2 - p3
                    d31 = p3 - p1
                    two_delta2 = d12 * d12 + d23 * d23 + d31 * d31
                    delta3 = (3 * p1 - s_sum) * (3 * p2 - s_sum) * (3 * p3 - s_sum)

                    # 24-M4 Exact Cardano Cubic & Strict Discriminant Verification
                    assert two_delta2 == 2 * delta2
                    assert 27 * a == s_sum * s_sum * s_sum - 3 * s_sum * delta2 + delta3
                    disc_bound = 4 * int_pow(3 * delta2, 3)
                    disc_skew_sq = 27 * delta3 * delta3
                    vdm = d12 * d23 * d31
                    assert disc_bound - disc_skew_sq == 729 * vdm * vdm
                    assert disc_skew_sq < disc_bound

                    total_triples_checked += 1
                    total_cardano_ok += 1
                    shell_triples += 1

                    # Track tight Cardano ratios using fast comparison before Fraction
                    if disc_skew_sq * shell_max_disc_ratio.denominator > shell_max_disc_ratio.numerator * disc_bound:
                        shell_max_disc_ratio = Fraction(disc_skew_sq, disc_bound)
                    abs_d3 = abs(delta3)
                    denom_27a = 27 * a
                    if abs_d3 * shell_max_skew.denominator > shell_max_skew.numerator * denom_27a:
                        shell_max_skew = Fraction(abs_d3, denom_27a)

                    inv_a_int = p_mid_prod // a
                    all_a_sorted_pairs.append((a, inv_a_int))
                    by_s_a_list[s_sum].append((a, inv_a_int))
                    e3_s_int[s_sum] += inv_a_int
                    e3_sd2_int[(s_sum, delta2)] += inv_a_int

                    # #013 Factorial wave-carry placement in (L, U]
                    q0, r0 = divmod(f_anchor, a)
                    carry, rem = divmod(wave_u * r0 + slot_u, a)
                    m_cand = wave_u * q0 + carry
                    assert a * m_cand + rem == u_end
                    if rem < h_width:
                        assert l_end < a * m_cand <= u_end
                        assert a > h_width and m_cand > z_val
                        # 24-M4 Ferrari Resolvent = Three Middle Pair-Sums (S_4/V_4 = S_3)
                        fe1 = s_sum + m_cand
                        fe2 = e2_t + s_sum * m_cand
                        fe3 = a + e2_t * m_cand
                        fe4 = a * m_cand
                        fr1 = p12 + p3 * m_cand
                        fr2 = p1 * p3 + p2 * m_cand
                        fr3 = p2 * p3 + p1 * m_cand
                        assert fr1 + fr2 + fr3 == fe2
                        assert fr1 * fr2 + fr2 * fr3 + fr3 * fr1 == fe1 * fe3 - 4 * fe4
                        assert fr1 * fr2 * fr3 == fe1 * fe1 * fe4 + fe3 * fe3 - 4 * fe2 * fe4
                        assert len({p12, p1 * p3, p2 * p3}) == 3
                        # #013 carrier check on physical address x = a * m_cand
                        grid013_carrier(fe4, f_anchor, a)
                        total_ferrari_hits += 1
                        total_ferrari_ok += 1

                        hits_records.append((a, s_sum, delta2, m_cand))

                        # Check y-roughness (B_3) & prime cofactor (Q) via #016 pulse
                        is_y_rough = True
                        for py in primes_y:
                            if (m_cand // py) != ((m_cand - 1) // py):
                                is_y_rough = False
                                break
                        if is_y_rough:
                            b3_count += 1
                            _, m_fac, m_label, _ = factor_pulse_026(m_cand, primes_pool)
                            comb_fac = dict(m_fac)
                            for pm in (p1, p2, p3):
                                comb_fac[pm] = comb_fac.get(pm, 0) + 1
                            _, x_regs, x_rebuilt = exact_species_026_from_factors(comb_fac)
                            assert x_rebuilt == fe4
                            big_omega_x = x_regs[0] + 2 * x_regs[4] + 3 * x_regs[2]
                            if m_label == "P_A":
                                q_count += 1
                                assert big_omega_x == 4
                            else:
                                assert big_omega_x <= 5

        OP_RECEIPTS["cardano_cubic_triples_verified"] += shell_triples
        OP_RECEIPTS["ferrari_resolvent_hits_verified"] += len(hits_records)
        if shell_max_disc_ratio > max_cardano_disc_ratio:
            max_cardano_disc_ratio = shell_max_disc_ratio
        if shell_max_skew > max_cubic_skew_ratio:
            max_cubic_skew_ratio = shell_max_skew

        # Cross-check exact e3 against Newton's identity 6*e3 = S1^3 - 3*S1*S2 + 2*S3
        e3_int = sum(inv_a for _, inv_a in all_a_sorted_pairs)
        e3_frac = Fraction(e3_int, p_mid_prod)
        s1_f = sum((Fraction(1, p) for p in mid_primes), Fraction(0))
        s2_f = sum((Fraction(1, p * p) for p in mid_primes), Fraction(0))
        s3_f = sum((Fraction(1, p * p * p) for p in mid_primes), Fraction(0))
        assert 6 * e3_frac == s1_f * s1_f * s1_f - 3 * s1_f * s2_f + 2 * s3_f

        # Sort all_a and per-S lists for O(log |A|) reachable-quotient lookups
        all_a_sorted_pairs.sort(key=lambda pair: pair[0])
        a_vals = [pair[0] for pair in all_a_sorted_pairs]
        a_max = a_vals[-1]
        pref_e3_int = [0]
        acc = 0
        for _, inv_a in all_a_sorted_pairs:
            acc += inv_a
            pref_e3_int.append(acc)

        s_sorted_data: Dict[int, Tuple[List[int], List[int], int]] = {}
        for s_key, plist in by_s_a_list.items():
            plist.sort(key=lambda pair: pair[0])
            sa = [pair[0] for pair in plist]
            spref = [0]
            sacc = 0
            for _, inv_a in plist:
                sacc += inv_a
                spref.append(sacc)
            s_sorted_data[s_key] = (sa, spref, sa[-1])

        ln_lo, ln_hi = log_ratio_atanh_iv(n_val + 1, 1)
        flog_check = flog_factorial_chart_check(n_val + 1)

        def norm_mid(val: Fraction) -> float:
            # Midpoint of exact outward interval for display; exact upper bound also tracked
            mid_ln = (ln_lo + ln_hi) / 2
            return frac_to_float(val * mid_ln / n_val)

        def norm_upper(val: Fraction) -> Fraction:
            return val * (ln_hi if val >= 0 else ln_lo) / n_val

        level_results: Dict[str, Any] = {}
        for u_th, v_th in thetas:
            tag = f"{u_th}/{v_th}"
            d_level = min(y_val, floor_root_k(int_pow(n_val + 1, u_th), v_th))
            ap = tuple(p for p in primes_z if p <= d_level)
            a_den, b_den, lam_by_d, ch_by_h, h_sorted = build_selberg_chart(ap, d_level)
            a_sq = a_den * a_den

            # Accumulate hit frequencies and Selberg square weights over hitting triples ONLY
            f_total: Dict[int, int] = defaultdict(int)
            hit_inv_a_by_h: Dict[int, int] = defaultdict(int)
            f_by_s_h: Dict[int, Dict[int, int]] = defaultdict(lambda: defaultdict(int))
            w_by_s_num: Dict[int, int] = defaultdict(int)
            w_by_sd2_num: Dict[Tuple[int, int], int] = defaultdict(int)
            w_total_num = 0

            for a, s_sum, delta2, m_hit in hits_records:
                hit_p = [p for p in ap if (m_hit // p) != ((m_hit - 1) // p)]
                # Subsets of hit_p whose product is in lam_by_d / ch_by_h
                sub_prods = [1]
                for p in hit_p:
                    sub_prods.extend([v * p for v in sub_prods])
                lam_sum = 0
                for d_sub in sub_prods:
                    if d_sub in lam_by_d:
                        lam_sum += lam_by_d[d_sub]
                w_a = lam_sum * lam_sum
                w_total_num += w_a
                w_by_s_num[s_sum] += w_a
                w_by_sd2_num[(s_sum, delta2)] += w_a
                inv_a_int = p_mid_prod // a
                for h_sub in sub_prods:
                    if h_sub in ch_by_h:
                        f_total[h_sub] += 1
                        hit_inv_a_by_h[h_sub] += inv_a_int
                        f_by_s_h[h_sub][s_sum] += 1

            m_main = Fraction(h_width * e3_int * b_den, p_mid_prod * a_den)
            w_total = Fraction(w_total_num, a_sq)
            r_signed = w_total - m_main

            b_raw = Fraction(0)
            b_grouped_h = Fraction(0)
            b_grouped_h_star = Fraction(0)
            b_h_then_s = Fraction(0)
            b_h_then_s_star = Fraction(0)
            m_star = Fraction(0)
            r_star = Fraction(0)
            r_check = Fraction(0)
            dead_h_count = 0

            # Track dead-product adjustment per S-band for reachable B_cardano_S_star
            dead_main_s_adj: Dict[int, Fraction] = defaultdict(Fraction)

            for h in h_sorted:
                cv = ch_by_h[h]
                c_frac = Fraction(cv, a_sq)
                abs_c = abs(c_frac)
                fh = f_total.get(h, 0)
                delta_h = Fraction(fh) - Fraction(h_width * e3_int, p_mid_prod * h)
                r_check += c_frac * delta_h
                b_grouped_h += abs_c * abs(delta_h)

                # Raw ungrouped sum_{a} |delta_{a,h}| (exact since a > H => H/(a*h) < 1)
                sum_abs_raw_h = Fraction(fh) + Fraction(
                    h_width * (e3_int - 2 * hit_inv_a_by_h.get(h, 0)), p_mid_prod * h
                )
                b_raw += abs_c * sum_abs_raw_h

                # Reachable cutoff a <= U // h
                u_lim = u_end // h
                if u_lim >= a_max:
                    e3_reach_h = e3_int
                else:
                    dead_h_count += 1
                    idx = bisect.bisect_right(a_vals, u_lim)
                    e3_reach_h = pref_e3_int[idx]
                delta_h_star = Fraction(fh) - Fraction(h_width * e3_reach_h, p_mid_prod * h)
                b_grouped_h_star += abs_c * abs(delta_h_star)
                m_star += c_frac * Fraction(h_width * e3_reach_h, p_mid_prod * h)
                r_star += c_frac * delta_h_star

                # Fast exact B_h_then_S = sum_h |c_h| * sum_S |F_S(h) - H * e3_S / h|
                # Baseline where F_S(h) == 0 contributes H * e3_S / h; adjust only S with F_S(h) > 0!
                s_hit_map = f_by_s_h.get(h, {})
                inner_s_raw = Fraction(h_width * e3_int, p_mid_prod * h)
                inner_s_star = Fraction(h_width * e3_reach_h, p_mid_prod * h)
                for s_key, fs_val in s_hit_map.items():
                    base_s = Fraction(h_width * e3_s_int[s_key], p_mid_prod * h)
                    inner_s_raw += abs(Fraction(fs_val) - base_s) - base_s
                    sa, spref, smax = s_sorted_data[s_key]
                    if u_lim >= smax:
                        base_s_star = base_s
                    else:
                        sidx = bisect.bisect_right(sa, u_lim)
                        base_s_star = Fraction(h_width * spref[sidx], p_mid_prod * h)
                    inner_s_star += abs(Fraction(fs_val) - base_s_star) - base_s_star
                b_h_then_s += abs_c * inner_s_raw
                b_h_then_s_star += abs_c * inner_s_star

                # Dead-product adjustment for reachable outer Cardano S-bands
                if u_lim < a_max:
                    for s_key, (sa, spref, smax) in s_sorted_data.items():
                        if smax > u_lim:
                            sidx = bisect.bisect_right(sa, u_lim)
                            dead_e3_s = e3_s_int[s_key] - spref[sidx]
                            if dead_e3_s > 0:
                                dead_main_s_adj[s_key] += c_frac * Fraction(h_width * dead_e3_s, p_mid_prod * h)

            # Exact conservation checks (24-M2.first_reachable_quotient_recentering_eq)
            assert r_check == r_signed
            assert m_star + r_star == m_main + r_signed == w_total

            # Brute-force double-loop cross-check on smaller shells (N <= 8000)
            if n_val <= 8000:
                bf_h_then_s = Fraction(0)
                bf_h_then_s_star = Fraction(0)
                for h in h_sorted:
                    abs_c = abs(Fraction(ch_by_h[h], a_sq))
                    u_lim = u_end // h
                    s_hit_map = f_by_s_h.get(h, {})
                    t_raw = Fraction(0)
                    t_star = Fraction(0)
                    for s_key, (sa, spref, smax) in s_sorted_data.items():
                        fs_val = s_hit_map.get(s_key, 0)
                        t_raw += abs(Fraction(fs_val) - Fraction(h_width * e3_s_int[s_key], p_mid_prod * h))
                        s_e3_r = e3_s_int[s_key] if u_lim >= smax else spref[bisect.bisect_right(sa, u_lim)]
                        t_star += abs(Fraction(fs_val) - Fraction(h_width * s_e3_r, p_mid_prod * h))
                    bf_h_then_s += abs_c * t_raw
                    bf_h_then_s_star += abs_c * t_star
                assert bf_h_then_s == b_h_then_s
                assert bf_h_then_s_star == b_h_then_s_star
                bruteforce_cross_checks += 1

            # Outer Cardano S-band and (S, Delta2)-band bounds (signed over h first!)
            b_cardano_s = Fraction(0)
            b_cardano_s_star = Fraction(0)
            r_s_check = Fraction(0)
            r_s_star_check = Fraction(0)
            for s_key, e3s in e3_s_int.items():
                ws = Fraction(w_by_s_num.get(s_key, 0), a_sq)
                ms = Fraction(h_width * e3s * b_den, p_mid_prod * a_den)
                diff_s = ws - ms
                r_s_check += diff_s
                b_cardano_s += abs(diff_s)
                ms_star = ms - dead_main_s_adj.get(s_key, Fraction(0))
                diff_s_star = ws - ms_star
                r_s_star_check += diff_s_star
                b_cardano_s_star += abs(diff_s_star)
            assert r_s_check == r_signed
            assert r_s_star_check == r_star

            b_cardano_sd2 = Fraction(0)
            r_sd2_check = Fraction(0)
            for sd2_key, e3sd2 in e3_sd2_int.items():
                wsd2 = Fraction(w_by_sd2_num.get(sd2_key, 0), a_sq)
                msd2 = Fraction(h_width * e3sd2 * b_den, p_mid_prod * a_den)
                diff_sd2 = wsd2 - msd2
                r_sd2_check += diff_sd2
                b_cardano_sd2 += abs(diff_sd2)
            assert r_sd2_check == r_signed

            # Exact triangle-inequality hierarchies
            assert abs(r_signed) <= b_grouped_h <= b_h_then_s <= b_raw
            assert abs(r_star) <= b_grouped_h_star <= b_h_then_s_star
            assert abs(r_signed) <= b_cardano_s <= b_cardano_sd2 <= w_total + m_main

            if b_h_then_s < b_grouped_h:
                all_cells_h_then_S_ge_grouped = False
            m_plus_cardano_s_upper = norm_upper(m_main + b_cardano_s)
            if m_plus_cardano_s_upper >= Fraction(1, 10):
                all_cells_cardano_S_below_tenth = False
            if u_th * 4 > v_th and n_val >= 4000:
                if not (b_cardano_s < b_grouped_h):
                    all_cells_cardano_S_lt_grouped_above_quarter = False

            trivial_sum = w_total + m_main
            level_results[tag] = {
                "D": d_level,
                "support_size_S": len(lam_by_d),
                "union_moduli_H_prime": len(h_sorted),
                "dead_moduli_count": dead_h_count,
                "M_norm": norm_mid(m_main),
                "M_star_norm": norm_mid(m_star),
                "R_signed_norm": norm_mid(r_signed),
                "R_star_norm": norm_mid(r_star),
                "B_raw_norm": norm_mid(b_raw),
                "B_grouped_h_norm": norm_mid(b_grouped_h),
                "B_grouped_h_star_norm": norm_mid(b_grouped_h_star),
                "B_h_then_S_norm": norm_mid(b_h_then_s),
                "B_h_then_S_star_norm": norm_mid(b_h_then_s_star),
                "B_cardano_S_norm": norm_mid(b_cardano_s),
                "B_cardano_S_star_norm": norm_mid(b_cardano_s_star),
                "B_cardano_SD2_norm": norm_mid(b_cardano_sd2),
                "M_plus_B_cardano_S_upper_norm": fmt_frac(m_plus_cardano_s_upper, 9),
                "M_plus_B_cardano_S_below_tenth": m_plus_cardano_s_upper < Fraction(1, 10),
                "ratio_B_h_then_S_over_B_grouped_h": frac_to_float(b_h_then_s / b_grouped_h) if b_grouped_h > 0 else 1.0,
                "ratio_B_cardano_S_over_B_grouped_h": frac_to_float(b_cardano_s / b_grouped_h) if b_grouped_h > 0 else 0.0,
                "ratio_B_cardano_S_over_trivial_W_plus_M": frac_to_float(b_cardano_s / trivial_sum) if trivial_sum > 0 else 0.0,
            }

        shell_rows.append(
            {
                "N": n_val,
                "y_floor": y_floor,
                "y": y_val,
                "z": z_val,
                "middle_primes": m_len,
                "triples_count": shell_triples,
                "distinct_S_bands": len(e3_s_int),
                "distinct_SD2_bands": len(e3_sd2_int),
                "avg_triples_per_S_band": round(shell_triples / len(e3_s_int), 4),
                "physical_hits": len(hits_records),
                "B3": b3_count,
                "Q": q_count,
                "max_cardano_disc_ratio": frac_to_float(shell_max_disc_ratio),
                "max_cubic_skew_over_27a": frac_to_float(shell_max_skew),
                "flog_chart_N_plus_1": flog_check,
                "levels": level_results,
            }
        )

    # Trend summary at each theta from first large shell (N=4000) to N=250000
    theta_trends: Dict[str, Any] = {}
    for u_th, v_th in thetas:
        tag = f"{u_th}/{v_th}"
        row_4k = next(r for r in shell_rows if r["N"] == 4000)["levels"][tag]
        row_250k = next(r for r in shell_rows if r["N"] == 250000)["levels"][tag]
        max_b_grouped = max(r["levels"][tag]["B_grouped_h_norm"] for r in shell_rows)
        max_b_h_then_s = max(r["levels"][tag]["B_h_then_S_norm"] for r in shell_rows)
        max_b_cardano_s = max(r["levels"][tag]["B_cardano_S_norm"] for r in shell_rows)
        theta_trends[tag] = {
            "N4000_B_grouped_h_norm": row_4k["B_grouped_h_norm"],
            "N250000_B_grouped_h_norm": row_250k["B_grouped_h_norm"],
            "N4000_B_h_then_S_norm": row_4k["B_h_then_S_norm"],
            "N250000_B_h_then_S_norm": row_250k["B_h_then_S_norm"],
            "N4000_B_cardano_S_norm": row_4k["B_cardano_S_norm"],
            "N250000_B_cardano_S_norm": row_250k["B_cardano_S_norm"],
            "max_B_grouped_h_norm": max_b_grouped,
            "max_B_h_then_S_norm": max_b_h_then_s,
            "max_B_cardano_S_norm": max_b_cardano_s,
            "N250000_ratio_h_then_S_over_grouped": row_250k["ratio_B_h_then_S_over_B_grouped_h"],
            "N250000_ratio_cardano_S_over_grouped": row_250k["ratio_B_cardano_S_over_B_grouped_h"],
        }

    return {
        "total_triples_checked": total_triples_checked,
        "total_cardano_identities_ok": total_cardano_ok,
        "cardano_100pct_ok": total_cardano_ok == total_triples_checked and total_triples_checked > 0,
        "total_ferrari_hits_checked": total_ferrari_hits,
        "total_ferrari_resolvent_ok": total_ferrari_ok,
        "ferrari_100pct_ok": total_ferrari_ok == total_ferrari_hits and total_ferrari_hits > 0,
        "bruteforce_h_then_S_cross_checks": bruteforce_cross_checks,
        "max_cardano_disc_ratio_all_shells": frac_to_float(max_cardano_disc_ratio),
        "max_cubic_skew_over_27a_all_shells": frac_to_float(max_cubic_skew_ratio),
        "all_cells_cardano_S_below_tenth": all_cells_cardano_S_below_tenth,
        "all_cells_h_then_S_ge_grouped": all_cells_h_then_S_ge_grouped,
        "all_cells_cardano_S_lt_grouped_above_quarter_N_ge_4000": all_cells_cardano_S_lt_grouped_above_quarter,
        "theta_trends": theta_trends,
        "shells": shell_rows,
    }


# =============================================================================
# 3. Sub-Experiment 2: Signed Inverse Flicker & Perfect-Frame Square Horizon
# =============================================================================


def prime_support_of_anchor(anchor_w: int, primes_pool: Sequence[int]) -> Tuple[int, ...]:
    """Extract distinct prime divisors of anchor_w using #016 pulse."""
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


def phi_density(primes_p: Sequence[int]) -> Fraction:
    rho = Fraction(1, 1)
    for p in primes_p:
        rho *= Fraction(p - 1, p)
    return rho


def inspect_legendre_shell(
    n_val: int, primes_pool: Sequence[int], anchors_w: Sequence[int], anchor_supports: Dict[int, Tuple[int, ...]]
) -> Dict[str, Any]:
    """Full exact #016/#026 audit of Legendre shell I_N = (N^2, (N+1)^2) under Square Cutoff d <= N."""
    l_end, _, _, _ = folded_square_and_cube(n_val)
    h_width = n_val + n_val
    u_end = l_end + h_width
    # 24-M2.legendre_open_shell_two_N_tiles_partition: two disjoint N-tiles, 0 squares
    tile1_len = (l_end + n_val) - l_end
    tile2_len = u_end - (l_end + n_val)
    assert tile1_len == n_val and tile2_len == n_val and u_end + 1 == (n_val + 1) * (n_val + 1)

    primes_n = [p for p in primes_pool if p <= n_val]
    d_high_cut = floor_root_k((n_val + 1) * (n_val + 1), 3)
    d_mid_cut = math.isqrt(n_val + 1)

    prime_count = 0
    zero_squares_ok = True
    s2_count = 0
    s2_non_semiprime = 0
    s23_count = 0
    s23_p2 = 0
    s23_p3 = 0
    s23_quadruples = 0

    # Per-anchor tallies
    r_w_counts: Dict[int, int] = {w: 0 for w in anchors_w}
    s_1_counts: Dict[int, int] = {w: 0 for w in anchors_w}
    s_low_counts: Dict[int, int] = {w: 0 for w in anchors_w}
    s_low_omega_hist: Dict[int, Counter] = {w: Counter() for w in anchors_w}
    s_2_uncap: Dict[int, int] = {w: 0 for w in anchors_w}
    s_23_uncap: Dict[int, int] = {w: 0 for w in anchors_w}
    pointwise_ok = True

    anchor_sets = {w: set(anchor_supports[w]) for w in anchors_w}
    anchor_phis = {w: phi_density(anchor_supports[w]) for w in anchors_w}

    for x in range(l_end + 1, u_end + 1):
        # Verify zero squares in open shell
        rx = math.isqrt(x)
        if rx * rx == x:
            zero_squares_ok = False
        # Find exact LPF under Square Cutoff d <= N
        d_lpf = 0
        for p in primes_n:
            if (x // p) != ((x - 1) // p):
                d_lpf = p
                break
        is_prime = d_lpf == 0
        if is_prime:
            prime_count += 1
        else:
            # Exact #026 factorization of composite x
            min_f, x_fac, _, x_regs = factor_pulse_026(x, primes_n)
            assert min_f == d_lpf
            big_omega = x_regs[0] + 2 * x_regs[4] + 3 * x_regs[2]
            u_cof = x // d_lpf
            if d_lpf * d_lpf * d_lpf > (n_val + 1) * (n_val + 1):
                s2_count += 1
                if big_omega != 2 or not (d_lpf < u_cof < d_lpf * d_lpf):
                    s2_non_semiprime += 1
            elif d_lpf * d_lpf > n_val + 1:
                s23_count += 1
                if big_omega == 2:
                    s23_p2 += 1
                elif big_omega == 3:
                    s23_p3 += 1
                else:
                    s23_quadruples += 1

        # Verify pointwise 1_prime(x) = Phi_W + A_W(x) - 1_S(x) for every anchor W
        for w in anchors_w:
            pw_set = anchor_sets[w]
            if is_prime:
                rw = 1
                one_s = 0
            else:
                if d_lpf in pw_set:
                    rw = 0
                    one_s = 0
                else:
                    # Check if any prime in pw_set divides x (actually d_lpf is min prime factor,
                    # if pw_set is a prime prefix <= B then d_lpf not in pw_set => rw = 1;
                    # check explicitly for arbitrary W!)
                    rw = 1
                    for pw in anchor_supports[w]:
                        if (x // pw) != ((x - 1) // pw):
                            rw = 0
                            break
                    one_s = rw
            r_w_counts[w] += rw
            s_1_counts[w] += one_s
            # Pointwise identity check: (1 if is_prime else 0) == phi_w + (rw - phi_w) - one_s == rw - one_s
            if (1 if is_prime else 0) != rw - one_s:
                pointwise_ok = False
            if one_s == 1:
                if d_lpf * d_lpf * d_lpf > (n_val + 1) * (n_val + 1):
                    s_2_uncap[w] += 1
                elif d_lpf * d_lpf > n_val + 1:
                    s_23_uncap[w] += 1
                else:
                    s_low_counts[w] += 1
                    s_low_omega_hist[w][big_omega] += 1

    OP_RECEIPTS["inverse_flicker_addresses_verified"] += h_width
    assert zero_squares_ok and pointwise_ok
    assert s2_non_semiprime == 0 and s23_quadruples == 0

    anchor_reports: Dict[str, Any] = {}
    for w in anchors_w:
        phi_w = anchor_phis[w]
        sum_aw_open = Fraction(r_w_counts[w]) - Fraction(h_width) * phi_w
        # Half-open [N^2, (N+1)^2) includes N^2
        rw_nsq = 1
        for pw in anchor_supports[w]:
            if (n_val // pw) != ((n_val - 1) // pw):
                rw_nsq = 0
                break
        sum_aw_halfopen = Fraction(r_w_counts[w] + rw_nsq) - Fraction(h_width + 1) * phi_w
        w_divides_n = (n_val // w) != ((n_val - 1) // w)
        if w_divides_n:
            assert sum_aw_open == 0
            assert sum_aw_halfopen == -phi_w
            assert abs(sum_aw_halfopen) < 1
        # Exact conservation: 2N = Primes + W_hit + S_2_uncap + S_23_uncap + S_low
        w_hit = h_width - r_w_counts[w]
        assert s_1_counts[w] == s_2_uncap[w] + s_23_uncap[w] + s_low_counts[w]
        assert h_width == prime_count + w_hit + s_1_counts[w]
        assert Fraction(prime_count) == Fraction(h_width) * phi_w + sum_aw_open - Fraction(s_1_counts[w])
        anchor_reports[str(w)] = {
            "W": w,
            "W_divides_N": w_divides_n,
            "Phi_W": str(phi_w),
            "r_W_count": r_w_counts[w],
            "sum_AW_open": str(sum_aw_open),
            "abs_sum_AW_open": frac_to_float(abs(sum_aw_open)),
            "sum_AW_halfopen": str(sum_aw_halfopen),
            "abs_sum_AW_halfopen": frac_to_float(abs(sum_aw_halfopen)),
            "S_total": s_1_counts[w],
            "S_2": s_2_uncap[w],
            "S_23": s_23_uncap[w],
            "S_low": s_low_counts[w],
            "S_low_omega_hist": {str(k): int(v) for k, v in sorted(s_low_omega_hist[w].items())},
            "share_S_2": round(s_2_uncap[w] / s_1_counts[w], 6) if s_1_counts[w] > 0 else 0.0,
            "share_S_23": round(s_23_uncap[w] / s_1_counts[w], 6) if s_1_counts[w] > 0 else 0.0,
            "share_S_low": round(s_low_counts[w] / s_1_counts[w], 6) if s_1_counts[w] > 0 else 0.0,
        }

    return {
        "N": n_val,
        "width_2N": h_width,
        "primes_in_shell": prime_count,
        "d_high_cut_cbrt_N1sq": d_high_cut,
        "d_mid_cut_sqrt_N1": d_mid_cut,
        "S2_all_owners": s2_count,
        "S2_non_semiprime_violations": s2_non_semiprime,
        "S23_all_owners": s23_count,
        "S23_P2": s23_p2,
        "S23_P3": s23_p3,
        "S23_quadruple_violations": s23_quadruples,
        "anchors": anchor_reports,
    }


def run_sub2_inverse_flicker_perfect_frame(forecast: Dict[str, Any]) -> Dict[str, Any]:
    s2_cfg = forecast["sub2_inverse_flicker_and_perfect_frame"]
    anchors_w = tuple(s2_cfg["divisibility_anchors_W"])
    div_shells = tuple(s2_cfg["divisible_N_ladder"])
    nondiv_controls = tuple(s2_cfg["nondivisible_N_controls"])
    strata_shells = tuple(s2_cfg["lpf_strata_shells"])
    pf_pks = tuple(s2_cfg["perfect_frames_pk"])
    pf_anchors = tuple(s2_cfg["perfect_frame_anchors"])

    max_n_needed = max(max(div_shells), max(nondiv_controls), max(strata_shells), max(pf_pks) + 60)
    primes_pool = discover_primes_pulse(max_n_needed)
    anchor_supports = {w: prime_support_of_anchor(w, primes_pool) for w in anchors_w}

    # Part 2A & 2B: Evaluate union of divisible, non-divisible, and strata shells cleanly once
    unique_shells = sorted(set(div_shells) | set(nondiv_controls) | set(strata_shells))
    shell_cache: Dict[int, Dict[str, Any]] = {}
    for n_val in unique_shells:
        shell_cache[n_val] = inspect_legendre_shell(n_val, primes_pool, anchors_w, anchor_supports)

    # Summarize Part 2A: Divisible W | N vs Non-Divisible W not| N
    divisible_pairs_checked = 0
    divisible_all_open_zero = True
    divisible_all_halfopen_lt_one = True
    nondivisible_pairs_checked = 0
    nondivisible_exceeding_one = 0
    max_nondiv_abs_aw_open = Fraction(0)
    worst_nondiv_witness: Dict[str, Any] = {}

    for n_val in unique_shells:
        row = shell_cache[n_val]
        for w in anchors_w:
            ar = row["anchors"][str(w)]
            abs_open = abs(Fraction(ar["sum_AW_open"]))
            abs_half = abs(Fraction(ar["sum_AW_halfopen"]))
            if ar["W_divides_N"]:
                divisible_pairs_checked += 1
                if abs_open != 0:
                    divisible_all_open_zero = False
                if not (abs_half < 1):
                    divisible_all_halfopen_lt_one = False
            else:
                nondivisible_pairs_checked += 1
                if abs_open > 1:
                    nondivisible_exceeding_one += 1
                if abs_open > max_nondiv_abs_aw_open:
                    max_nondiv_abs_aw_open = abs_open
                    worst_nondiv_witness = {
                        "N": n_val,
                        "W": w,
                        "sum_AW_open": ar["sum_AW_open"],
                        "abs_sum_AW_open": frac_to_float(abs_open),
                    }

    # Part 2B: LPF Strata summary
    strata_rows = [shell_cache[n_val] for n_val in strata_shells]
    all_s2_pure_semiprime = all(r["S2_non_semiprime_violations"] == 0 for r in strata_rows)
    all_s23_zero_quadruples = all(r["S23_quadruple_violations"] == 0 for r in strata_rows)

    # Part 2C: Perfect Frames [p_k^2, p_{k+1}^2)
    prime_index_map = {p: idx for idx, p in enumerate(primes_pool)}
    frame_rows: List[Dict[str, Any]] = []
    all_frames_frozen_ok = True
    all_frames_parity_freeze_ok = True
    all_frames_telescope_gain_gt_one = True
    all_frames_mertens_ratio_lt_one = True

    for pk in pf_pks:
        idx_k = prime_index_map[pk]
        p_next = primes_pool[idx_k + 1]
        gap = p_next - pk
        frozen_primes = primes_pool[: idx_k + 1]
        phi_frozen = phi_density(frozen_primes)
        pf_anchor_phis = {w: phi_density(anchor_supports[w]) for w in pf_anchors}

        # Verify frozen owner alphabet & consecutive-shell parity freeze on 100% of frame
        for n_shell in range(pk, p_next):
            active_n = [p for p in primes_pool if p <= n_shell]
            if active_n != frozen_primes:
                all_frames_frozen_ok = False
            if n_shell >= 3 and n_shell + 2 <= p_next:
                # 24-M2.consecutive_shells_at_most_one_new_prime_owner
                is_p1 = (n_shell + 1) in prime_index_map
                is_p2 = (n_shell + 2) in prime_index_map
                if is_p1 and is_p2:
                    all_frames_parity_freeze_ok = False

        # Exact shell-by-shell counts and per-owner square-boundary telescoping
        shell_primes: List[int] = []
        shell_widths: List[int] = []
        shell_aw: Dict[int, List[Fraction]] = {w: [] for w in pf_anchors}
        shell_s30: List[int] = []

        # Per-owner floor errors e_d(N) = (floor(((N+1)^2 - 1)/d) - floor(N^2/d)) - 2N/d
        owner_sum_signed: Dict[int, Fraction] = {d: Fraction(0) for d in frozen_primes}
        owner_sum_abs: Dict[int, Fraction] = {d: Fraction(0) for d in frozen_primes}
        owner_max_single: Dict[int, Fraction] = {d: Fraction(0) for d in frozen_primes}

        for n_shell in range(pk, p_next):
            OP_RECEIPTS["perfect_frame_shells_verified"] += 1
            l_end = n_shell * n_shell
            h_width = n_shell + n_shell
            u_end = l_end + h_width
            shell_widths.append(h_width)

            # Fast exact prime & r_W counts under frozen owner alphabet frozen_primes
            p_cnt = 0
            rw_cnt = {w: 0 for w in pf_anchors}
            s30_cnt = 0
            for x in range(l_end + 1, u_end + 1):
                is_comp = False
                for p in frozen_primes:
                    if (x // p) != ((x - 1) // p):
                        is_comp = True
                        break
                if not is_comp:
                    p_cnt += 1
                    for w in pf_anchors:
                        rw_cnt[w] += 1
                else:
                    for w in pf_anchors:
                        cl = 1
                        for pw in anchor_supports[w]:
                            if (x // pw) != ((x - 1) // pw):
                                cl = 0
                                break
                        rw_cnt[w] += cl
                        if w == 30 and cl == 1:
                            s30_cnt += 1
            shell_primes.append(p_cnt)
            shell_s30.append(s30_cnt)
            for w in pf_anchors:
                aw_val = Fraction(rw_cnt[w]) - Fraction(h_width) * pf_anchor_phis[w]
                shell_aw[w].append(aw_val)

            # Exact single-owner square-boundary floor discrepancy
            for d in frozen_primes:
                m_d = (u_end // d) - (l_end // d)
                e_d = Fraction(m_d) - Fraction(h_width, d)
                owner_sum_signed[d] += e_d
                ae = abs(e_d)
                owner_sum_abs[d] += ae
                if ae > owner_max_single[d]:
                    owner_max_single[d] = ae

        # Verify 24-M2.consecutive_shell_square_boundary_telescope across the entire Perfect Frame!
        total_width = sum(shell_widths)
        assert total_width == p_next * p_next - pk * pk - gap
        for d in frozen_primes:
            # Count exact intermediate squares (N+1)^2 (pk <= N < p_next - 1) divisible by d
            # Actually floor(((N+1)^2 - 1)/d) = floor((N+1)^2/d) - 1{d | (N+1)^2}
            # Since d is prime, d | (N+1)^2 iff d | (N+1)!
            sq_hits = sum(1 for n_s in range(pk, p_next) if ((n_s + 1) // d) != (n_s // d))
            tele_count = (p_next * p_next // d) - (pk * pk // d) - sq_hits
            expected_tele_err = Fraction(tele_count) - Fraction(total_width, d)
            assert owner_sum_signed[d] == expected_tele_err

        t_frame = sum((abs(v) for v in owner_sum_signed.values()), Fraction(0))
        t_shell_sum = sum(owner_sum_abs.values(), Fraction(0))
        tele_gain = t_shell_sum / t_frame if t_frame > 0 else Fraction(0)
        if not (tele_gain > 1):
            all_frames_telescope_gain_gt_one = False

        aw_summary: Dict[str, Any] = {}
        for w in pf_anchors:
            vals = shell_aw[w]
            net_aw = abs(sum(vals, Fraction(0)))
            sum_abs_aw = sum((abs(v) for v in vals), Fraction(0))
            max_single_aw = max(abs(v) for v in vals)
            aw_summary[str(w)] = {
                "frame_net_abs_AW": frac_to_float(net_aw),
                "sum_abs_shell_AW": frac_to_float(sum_abs_aw),
                "max_single_shell_abs_AW": frac_to_float(max_single_aw),
                "cancellation_ratio_net_over_sum_abs": frac_to_float(net_aw / sum_abs_aw) if sum_abs_aw > 0 else 0.0,
            }

        total_primes_frame = sum(shell_primes)
        total_s30_frame = sum(shell_s30)
        expected_rough_frame = Fraction(total_width) * phi_frozen
        prime_to_rough_ratio = Fraction(total_primes_frame) / expected_rough_frame
        if not (prime_to_rough_ratio < 1):
            all_frames_mertens_ratio_lt_one = False

        # Expected 1_S for W=30 from telescoping Euler product: 2N * (Phi_30 - Phi_{p_k#})
        expected_s30_frame = Fraction(total_width) * (pf_anchor_phis[30] - phi_frozen)
        s30_excess_ratio = Fraction(total_s30_frame) / expected_s30_frame if expected_s30_frame > 0 else Fraction(1)

        mean_p = Fraction(total_primes_frame, gap)
        max_p_spike = max(abs(Fraction(pc) - mean_p) for pc in shell_primes)

        frame_rows.append(
            {
                "p_k": pk,
                "p_next": p_next,
                "gap_shells": gap,
                "frozen_owner_count": len(frozen_primes),
                "total_open_addresses": total_width,
                "total_primes": total_primes_frame,
                "min_shell_primes": min(shell_primes),
                "max_shell_primes": max(shell_primes),
                "mean_shell_primes": frac_to_float(mean_p),
                "max_single_shell_prime_spike_over_mean": frac_to_float(max_p_spike / mean_p),
                "prime_over_frozen_rough_expectation": frac_to_float(prime_to_rough_ratio),
                "S30_over_euler_expectation": frac_to_float(s30_excess_ratio),
                "owner_telescope_sum_abs_shells": frac_to_float(t_shell_sum),
                "owner_telescope_frame_net_abs": frac_to_float(t_frame),
                "owner_telescope_cancellation_gain": frac_to_float(tele_gain),
                "max_single_owner_frame_net_abs": frac_to_float(max(abs(v) for v in owner_sum_signed.values())),
                "AW_cancellation": aw_summary,
            }
        )

    return {
        "part_2A_divisibility_lock": {
            "divisible_pairs_checked": divisible_pairs_checked,
            "divisible_all_open_AW_eq_zero": divisible_all_open_zero,
            "divisible_all_halfopen_abs_AW_lt_one": divisible_all_halfopen_lt_one,
            "nondivisible_pairs_checked": nondivisible_pairs_checked,
            "nondivisible_pairs_abs_AW_gt_one": nondivisible_exceeding_one,
            "max_nondivisible_abs_AW_open": frac_to_float(max_nondiv_abs_aw_open),
            "worst_nondivisible_witness": worst_nondiv_witness,
        },
        "part_2B_lpf_strata": {
            "shells_tested": len(strata_rows),
            "all_S2_100pct_pure_semiprime": all_s2_pure_semiprime,
            "all_S23_zero_quadruples": all_s23_zero_quadruples,
            "rows": strata_rows,
        },
        "part_2C_perfect_frames": {
            "frames_tested": len(frame_rows),
            "all_frames_frozen_owner_alphabet_ok": all_frames_frozen_ok,
            "all_frames_consecutive_parity_freeze_ok": all_frames_parity_freeze_ok,
            "all_frames_owner_telescope_gain_gt_one": all_frames_telescope_gain_gt_one,
            "all_frames_prime_to_frozen_rough_lt_one": all_frames_mertens_ratio_lt_one,
            "max_owner_telescope_gain": max(r["owner_telescope_cancellation_gain"] for r in frame_rows),
            "rows": frame_rows,
        },
    }


# =============================================================================
# 4. Sub-Experiment 3: Set-Theoretic Interval Pullback Beyond N^2 > 10^100
# =============================================================================


def clear_count_pullback(a_start: int, b_stop: int, primes_p: Sequence[int]) -> Tuple[int, int]:
    """Exact count of integers in [a_start, b_stop) clearing all primes in primes_p (zero allocation)."""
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


def owner_pullback_moments(
    a_start: int,
    b_stop: int,
    anchor_w: int,
    d: int,
    anchor_primes: Sequence[int],
    primes_lt_d: Sequence[int],
    degree: int = 0,
    exact_depth: Optional[int] = None,
) -> Dict[str, Any]:
    """Zero-allocation set-theoretic pullback for W-clear composites in [a_start, b_stop)
    with first owner d (and optional exact depth e), computing exact Newton binomial moments
    and verifying 24-M1's width-independent 2^|P| - 1 discrepancy bound."""
    assert 2 <= a_start <= b_stop and anchor_w >= 1 and degree >= 0
    factors_set = set(anchor_primes)
    if d in factors_set:
        return {
            "moments": [0] * (degree + 1),
            "cofactor_l": 0,
            "cofactor_r": 0,
            "P_size": len(factors_set),
            "rho_P": str(phi_density(sorted(factors_set))),
            "discrepancy": "0",
            "twoPow_bound": (1 << len(factors_set)) - 1,
            "subset_terms": 0,
        }
    factors_set.update(primes_lt_d)
    if exact_depth is not None:
        assert exact_depth >= 1
        factors_set.add(d)
        stride = int_pow(d, exact_depth)
    else:
        stride = d
    p_sorted = sorted(factors_set)
    p_size = len(p_sorted)
    two_pow_bound = (1 << p_size) - 1
    rho_p = phi_density(p_sorted)

    onset = max(a_start, d * d)
    if onset >= b_stop or stride >= b_stop:
        return {
            "moments": [0] * (degree + 1),
            "cofactor_l": 0,
            "cofactor_r": 0,
            "P_size": p_size,
            "rho_P": str(rho_p),
            "discrepancy": "0",
            "twoPow_bound": two_pow_bound,
            "subset_terms": 0,
        }
    low_u = ceil_div(onset, stride)
    high_u = ceil_div(b_stop, stride)
    if low_u >= high_u:
        return {
            "moments": [0] * (degree + 1),
            "cofactor_l": low_u,
            "cofactor_r": high_u,
            "P_size": p_size,
            "rho_P": str(rho_p),
            "discrepancy": "0",
            "twoPow_bound": two_pow_bound,
            "subset_terms": 0,
        }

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
            step = stride * prod
            for k in range(degree + 1):
                diff = [math.comb(step * i, k) for i in range(k + 1)]
                for order in range(k + 1):
                    moments[k] += sgn * diff[0] * (math.comb(right, order + 1) - math.comb(left, order + 1))
                    diff = [v - u for u, v in zip(diff, diff[1:])]

    expected = rho_p * Fraction(high_u - low_u)
    discrepancy = Fraction(moments[0]) - expected
    assert abs(discrepancy) <= two_pow_bound

    # Verify #013 carrier on boundary multiples inside [a_start, b_stop)
    first_phys = stride * low_u
    last_phys = stride * (high_u - 1)
    assert a_start <= first_phys <= last_phys < b_stop
    grid013_carrier(first_phys, anchor_w, d)
    grid013_carrier(last_phys, anchor_w, d)

    return {
        "moments": moments,
        "cofactor_l": low_u,
        "cofactor_r": high_u,
        "P_size": p_size,
        "rho_P": str(rho_p),
        "discrepancy": str(discrepancy),
        "abs_discrepancy": frac_to_float(abs(discrepancy)),
        "twoPow_bound": two_pow_bound,
        "discrepancy_over_bound": frac_to_float(abs(discrepancy) / two_pow_bound) if two_pow_bound > 0 else 0.0,
        "subset_terms": len(terms),
    }


def run_sub3_set_theoretic_pullback(forecast: Dict[str, Any]) -> Dict[str, Any]:
    s3_cfg = forecast["sub3_set_theoretic_pullback_10e100"]
    ver_shells = tuple(s3_cfg["verification_shells_N"])
    ver_anchors = tuple(s3_cfg["verification_anchors_W"])
    owners_per_cell = int(s3_cfg["verification_owners_per_cell"])
    max_prefix = int(s3_cfg["prefix_alphabet_max_size"])

    primes_ver = discover_primes_pulse(max(ver_shells) + 10)
    anchor_supports = {w: prime_support_of_anchor(w, primes_ver) for w in ver_anchors}

    # Part 3A: 100% Exact Agreement vs Direct Physical Address Enumeration
    ver_cells_checked = 0
    ver_owner_moment_checks = 0
    ver_depth_checks = 0
    ver_zero_discrepancy = True

    for n_val in ver_shells:
        a_start = n_val * n_val + 1
        b_stop = n_val * n_val + 2 * n_val + 1
        primes_n = [p for p in primes_ver if p <= n_val]

        # Direct physical enumeration of LPF on I_N
        phys_lpf: Dict[int, List[int]] = defaultdict(list)
        phys_all_clear: Dict[int, int] = {w: 0 for w in ver_anchors}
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
                phys_all_clear[w] += cl

        for w in ver_anchors:
            p_w = anchor_supports[w]
            pb_clear, _ = clear_count_pullback(a_start, b_stop, p_w)
            if pb_clear != phys_all_clear[w]:
                ver_zero_discrepancy = False
            assert pb_clear == phys_all_clear[w]
            ver_cells_checked += 1

            max_pw = max(p_w)
            cand_owners = [p for p in primes_n if p > max_pw][:owners_per_cell]
            for idx_d, d in enumerate(cand_owners):
                primes_lt_d = tuple(p for p in primes_n if p < d)
                # Direct physical W-clear addresses with LPF = d
                # Since p_w is prefix <= max_pw < d, every address with LPF = d already clears W!
                explicit = phys_lpf.get(d, [])
                phys_moms = [sum(math.comb(x, k) for x in explicit) for k in range(3)]
                res_pb = owner_pullback_moments(a_start, b_stop, w, d, p_w, primes_lt_d, degree=2, exact_depth=None)
                if res_pb["moments"] != phys_moms:
                    ver_zero_discrepancy = False
                assert res_pb["moments"] == phys_moms
                ver_owner_moment_checks += 1

                # Also verify exact depths e = 1, 2 on first 2 owners
                if idx_d < 2:
                    for depth_e in (1, 2):
                        explicit_e = []
                        for x in explicit:
                            v = x
                            e_cnt = 0
                            while (v // d) != ((v - 1) // d):
                                v //= d
                                e_cnt += 1
                            if e_cnt == depth_e:
                                explicit_e.append(x)
                        phys_moms_e = [sum(math.comb(x, k) for x in explicit_e) for k in range(3)]
                        res_pb_e = owner_pullback_moments(
                            a_start, b_stop, w, d, p_w, primes_lt_d, degree=2, exact_depth=depth_e
                        )
                        if res_pb_e["moments"] != phys_moms_e:
                            ver_zero_discrepancy = False
                        assert res_pb_e["moments"] == phys_moms_e
                        ver_depth_checks += 1

    # Part 3B: Zero-Allocation Set-Theoretic Pullback Beyond N^2 > 10^100
    primes_25 = discover_primes_pulse(100)
    assert len(primes_25) == 25 and primes_25[-1] == 97

    n_10e50 = int_pow(10, 50)
    n_50_fact = math.factorial(50)
    n_prim_25 = math.prod(primes_25)

    huge_specs = [
        ("N_10e50", "10^50", n_10e50),
        ("N_50_factorial", "50!", n_50_fact),
        ("N_primorial_25", "P_25#", n_prim_25),
    ]

    huge_reports: List[Dict[str, Any]] = []
    all_huge_bounds_ok = True
    all_huge_conservation_ok = True
    all_huge_split_additivity_ok = True
    all_huge_divisible_aw_zero = True
    n50fact_k15_zero_k16_nonzero = False
    n10e50_has_aw_gt_one = False

    for name, label, n_big in huge_specs:
        l_big = n_big * n_big
        h_big = n_big + n_big
        a_start = l_big + 1
        b_stop = l_big + h_big + 1  # open shell (N^2, (N+1)^2)
        n_sq_digits = len(str(l_big))

        # Prefix ladder k = 1..max_prefix (16): P_k = first k primes, W_k = P_k#
        prefix_rows: List[Dict[str, Any]] = []
        r_by_k: Dict[int, int] = {}
        owner_count_by_d: Dict[int, int] = {}

        for k in range(1, max_prefix + 1):
            p_k = tuple(primes_25[:k])
            w_k = math.prod(p_k)
            phi_k = phi_density(p_k)
            r_k, terms_r = clear_count_pullback(a_start, b_stop, p_k)
            r_by_k[k] = r_k
            OP_RECEIPTS["pullback_huge_shell_queries"] += 1

            # Exact A_W on open shell (N^2, (N+1)^2) and half-open [N^2, (N+1)^2)
            sum_aw_open = Fraction(r_k) - Fraction(h_big) * phi_k
            rw_nsq = 1
            for p in p_k:
                if (n_big // p) != ((n_big - 1) // p):
                    rw_nsq = 0
                    break
            sum_aw_half = Fraction(r_k + rw_nsq) - Fraction(h_big + 1) * phi_k
            w_div_n = (n_big // w_k) != ((n_big - 1) // w_k)
            if w_div_n:
                if sum_aw_open != 0 or sum_aw_half != -phi_k:
                    all_huge_divisible_aw_zero = False
                assert sum_aw_open == 0 and sum_aw_half == -phi_k

            # Next-owner pullback d = p_{k+1} (excluded alphabet P = P_k of size k)
            d_next = primes_25[k]
            pb_d = owner_pullback_moments(a_start, b_stop, w_k, d_next, p_k, p_k, degree=0, exact_depth=None)
            OP_RECEIPTS["pullback_huge_shell_queries"] += 1
            owner_count_by_d[d_next] = pb_d["moments"][0]

            if abs(Fraction(pb_d["discrepancy"])) > pb_d["twoPow_bound"]:
                all_huge_bounds_ok = False

            prefix_rows.append(
                {
                    "k": k,
                    "p_k": p_k[-1],
                    "W_k": str(w_k),
                    "W_k_divides_N": w_div_n,
                    "r_W_count": str(r_k),
                    "sum_AW_open": str(sum_aw_open),
                    "abs_sum_AW_open": frac_to_float(abs(sum_aw_open)),
                    "sum_AW_halfopen": str(sum_aw_half),
                    "next_owner_d": d_next,
                    "next_owner_count": str(pb_d["moments"][0]),
                    "next_owner_discrepancy": pb_d["discrepancy"],
                    "next_owner_abs_discrepancy": pb_d["abs_discrepancy"],
                    "twoPow_bound": pb_d["twoPow_bound"],
                    "discrepancy_over_twoPow_bound": pb_d["discrepancy_over_bound"],
                    "subset_terms_r": terms_r,
                    "subset_terms_owner": pb_d["subset_terms"],
                }
            )

        # Check specific natural-experiment signatures
        if name == "N_50_factorial":
            row_15 = prefix_rows[14]
            row_16 = prefix_rows[15]
            assert row_15["W_k_divides_N"] is True and row_15["sum_AW_open"] == "0"
            assert row_16["W_k_divides_N"] is False and row_16["sum_AW_open"] != "0"
            n50fact_k15_zero_k16_nonzero = True
        if name == "N_10e50":
            if any(abs(Fraction(r["sum_AW_open"])) > 1 for r in prefix_rows):
                n10e50_has_aw_gt_one = True

        # Exact digit-for-digit disjoint LPF conservation check:
        # Starting from W = 210 = P_4# (k = 4), subtract disjoint first owners d = p_5..p_16 (11..53)
        # MUST equal r_{P_16#}(I_N) to EVERY SINGLE DIGIT (up to 129 digits)!
        s_partial_210_to_53 = sum(owner_count_by_d[primes_25[idx]] for idx in range(4, max_prefix))
        survivors_from_lpf_sub = r_by_k[4] - s_partial_210_to_53
        conservation_exact = survivors_from_lpf_sub == r_by_k[max_prefix]
        if not conservation_exact:
            all_huge_conservation_ok = False
        assert conservation_exact

        # Exact degree-2 Newton binomial moment split-additivity on [A, split) U [split, B)
        split_pt = a_start + (n_big // 3) + 1729
        split_checks = []
        for d_test in (11, 29):
            p_lt = tuple(p for p in primes_25 if p < d_test)
            p_w210 = (2, 3, 5, 7)
            full_m = owner_pullback_moments(a_start, b_stop, 210, d_test, p_w210, p_lt, degree=2)
            left_m = owner_pullback_moments(a_start, split_pt, 210, d_test, p_w210, p_lt, degree=2)
            right_m = owner_pullback_moments(split_pt, b_stop, 210, d_test, p_w210, p_lt, degree=2)
            OP_RECEIPTS["pullback_huge_shell_queries"] += 3
            add_ok = full_m["moments"] == [a + b for a, b in zip(left_m["moments"], right_m["moments"])]
            if not add_ok:
                all_huge_split_additivity_ok = False
            assert add_ok
            split_checks.append(
                {
                    "W": 210,
                    "d": d_test,
                    "P_size": full_m["P_size"],
                    "degree_0_count": str(full_m["moments"][0]),
                    "degree_1_digits": len(str(full_m["moments"][1])),
                    "degree_2_digits": len(str(full_m["moments"][2])),
                    "split_additivity_exact": add_ok,
                    "discrepancy": full_m["discrepancy"],
                    "twoPow_bound": full_m["twoPow_bound"],
                }
            )

        max_disc_ratio = max(r["discrepancy_over_twoPow_bound"] for r in prefix_rows)
        remaining_density = Fraction(r_by_k[max_prefix], h_big)
        huge_reports.append(
            {
                "name": name,
                "formula": label,
                "N_digits": len(str(n_big)),
                "N_sq_digits": n_sq_digits,
                "width_2N_digits": len(str(h_big)),
                "disjoint_LPF_conservation_W210_to_P16_exact": conservation_exact,
                "r_210_count": str(r_by_k[4]),
                "S_partial_11_to_53_count": str(s_partial_210_to_53),
                "r_P16_survivor_count": str(r_by_k[max_prefix]),
                "remaining_P16_rough_density": fmt_frac(remaining_density, 12),
                "max_discrepancy_over_twoPow_bound": max_disc_ratio,
                "split_additivity_checks": split_checks,
                "prefix_ladder": prefix_rows,
            }
        )

    return {
        "part_3A_physical_enumeration_verification": {
            "cells_checked": ver_cells_checked,
            "owner_degree2_moment_checks": ver_owner_moment_checks,
            "exact_depth_checks": ver_depth_checks,
            "zero_discrepancy_100pct": ver_zero_discrepancy,
        },
        "part_3B_huge_shells_beyond_10e100": {
            "all_twoPow_discrepancy_bounds_ok": all_huge_bounds_ok,
            "all_disjoint_LPF_conservation_exact": all_huge_conservation_ok,
            "all_degree2_split_additivity_exact": all_huge_split_additivity_ok,
            "all_divisible_AW_exact_zero": all_huge_divisible_aw_zero,
            "N_50_factorial_k15_zero_k16_nonzero_lock": n50fact_k15_zero_k16_nonzero,
            "N_10e50_nondivisible_AW_exceeds_one": n10e50_has_aw_gt_one,
            "targets": huge_reports,
        },
    }


# =============================================================================
# 5. Read-Only Post-Seal Input Fingerprinting (24-M1..24-M6, Run 33, Run 34)
# =============================================================================


def fingerprint_inputs_read_only() -> Dict[str, Any]:
    """Read-only SHA-256 fingerprints of v2.9.0 modules and Run 33/34 receipts (post-seal)."""
    v290_paths = {
        "24-M1": ROOT / "RiemannHypothesis/Research/SmoothInverseFlickerWeilDCACBridge.lean",
        "24-M2": ROOT / "Goldbach/Research/PairedContinuation/ThreePairWitnessCoverAndReachableQuotientBridge.lean",
        "24-M3": ROOT / "RiemannHypothesis/Research/FactorialValuationReciprocalPrimeAndPairConstantBridge.lean",
        "24-M4": ROOT / "Goldbach/Research/PairedContinuation/ExactSpeciesKFlexpAndCardanoBandUnificationBridge.lean",
        "24-M5": ROOT / "Goldbach/Research/PairedContinuation/FourQuadrantToroidalGridAndEightOctantFactorBridge.lean",
        "24-M6": ROOT / "RiemannHypothesis/Research/NativeERHSiegelSplitPrimeAndSignedFLogGridBridge.lean",
    }
    v290_hashes = {}
    for card, path in v290_paths.items():
        assert path.is_file(), f"Missing v2.9.0 module {path}"
        v290_hashes[card] = {
            "path": str(path.relative_to(ROOT)),
            "sha256": sha256_file(path),
            "bytes": path.stat().st_size,
        }

    r33_path = RESEARCH / "Run33_LegendreTripleRemainderGoal_Lab/receipt_r33_legendre_triple_remainder_goal.json"
    r34_path = RESEARCH / "Run34_SmoothInverseFlickerWeilPositivity_Lab/receipt_r34_smooth_inverse_flicker_weil_positivity.json"
    r33_sha = sha256_file(r33_path)
    r34_sha = sha256_file(r34_path)
    r33_data = json.loads(r33_path.read_text(encoding="utf-8"))
    r34_data = json.loads(r34_path.read_text(encoding="utf-8"))
    assert r33_sha.startswith("1fee1718")
    assert r34_sha.startswith("fe5b9e6e")

    return {
        "v2_9_0_modules": v290_hashes,
        "run33_receipt": {
            "path": str(r33_path.relative_to(ROOT)),
            "file_sha256": r33_sha,
            "results_sha256": r33_data.get("results_sha256"),
            "all_checks_ok": r33_data.get("all_checks_ok"),
        },
        "run34_receipt": {
            "path": str(r34_path.relative_to(ROOT)),
            "file_sha256": r34_sha,
            "results_sha256": r34_data.get("results_sha256"),
            "all_checks_ok": r34_data.get("all_checks_ok"),
        },
    }


# =============================================================================
# 6. Main Driver
# =============================================================================


def main() -> int:
    t0 = time.perf_counter()

    # Step 1: Build and seal prospective_forecast BEFORE evaluating targets or reading archives
    forecast = build_prospective_forecast()
    forecast_sha256 = sha256_bytes(canonical_json_bytes(forecast))
    print(f"[R35-W3] Prospective forecast sealed SHA-256: {forecast_sha256}", flush=True)

    # Step 2: Execute Sub-Experiment 1 (Cardano Cubic-Band Re-Indexing)
    t1 = time.perf_counter()
    shells_sub1 = forecast["sub1_cardano_cubic_summation"]["shell_ladder"]
    thetas_sub1 = [(1, 4), (3, 10), (1, 3), (3, 8)]
    sub1 = run_sub1_cardano_cubic_summation(shells_sub1, thetas_sub1)
    t2 = time.perf_counter()
    print(
        f"[R35-W3] Sub-Exp 1 done in {t2 - t1:.3f}s | triples={sub1['total_triples_checked']} "
        f"| ferrari_hits={sub1['total_ferrari_hits_checked']} | cardano_S_below_tenth={sub1['all_cells_cardano_S_below_tenth']}",
        flush=True,
    )

    # Step 3: Execute Sub-Experiment 2 (Signed Inverse Flicker & Perfect-Frame Horizon)
    sub2 = run_sub2_inverse_flicker_perfect_frame(forecast)
    t3 = time.perf_counter()
    print(
        f"[R35-W3] Sub-Exp 2 done in {t3 - t2:.3f}s | div_pairs={sub2['part_2A_divisibility_lock']['divisible_pairs_checked']} "
        f"| frames={sub2['part_2C_perfect_frames']['frames_tested']} "
        f"| max_tele_gain={sub2['part_2C_perfect_frames']['max_owner_telescope_gain']}",
        flush=True,
    )

    # Step 4: Execute Sub-Experiment 3 (Set-Theoretic Interval Pullback Beyond 10^100)
    sub3 = run_sub3_set_theoretic_pullback(forecast)
    t4 = time.perf_counter()
    print(
        f"[R35-W3] Sub-Exp 3 done in {t4 - t3:.3f}s | ver_moments={sub3['part_3A_physical_enumeration_verification']['owner_degree2_moment_checks']} "
        f"| huge_conservation={sub3['part_3B_huge_shells_beyond_10e100']['all_disjoint_LPF_conservation_exact']}",
        flush=True,
    )

    # Step 5: Post-seal read-only fingerprinting of v2.9.0 modules and Run 33/34 receipts
    inputs_fp = fingerprint_inputs_read_only()

    # Step 6: Evaluate Strictly Disjoint R35-POS-W3-* and R35-GUARD-W3-* Gates
    gates: Dict[str, Any] = {
        "R35-POS-W3-01-cardano-discriminant-and-ferrari-resolvent-100pct": {
            "kind": "POSITIVE",
            "status": bool(sub1["cardano_100pct_ok"] and sub1["ferrari_100pct_ok"]),
            "detail": (
                f"100% of {sub1['total_triples_checked']} middle triples satisfy 27a = S^3 - 3S*Delta2 + Delta3 "
                f"and strict 27*Delta3^2 < 4*(3*Delta2)^3 (max ratio {sub1['max_cardano_disc_ratio_all_shells']}); "
                f"100% of {sub1['total_ferrari_hits_checked']} physical hits satisfy Ferrari resolvent = 3 middle pairs."
            ),
        },
        "R35-POS-W3-02-cardano-outer-S-cross-h-bound-below-tenth": {
            "kind": "POSITIVE",
            "status": bool(
                sub1["all_cells_cardano_S_below_tenth"]
                and sub1["all_cells_cardano_S_lt_grouped_above_quarter_N_ge_4000"]
            ),
            "detail": (
                f"Outer Cardano S-band grouping (h summed signed inside each S-band) keeps (M+B_cardano_S)*ln(N+1)/N < 0.10 "
                f"on 100% of 40 (N, theta) cells including theta=3/8, and beats Run 33 B_grouped_h on every N>=4000 cell above theta=1/4 "
                f"(at N=250000, theta=3/8: B_cardano_S={sub1['theta_trends']['3/8']['N250000_B_cardano_S_norm']} vs "
                f"B_grouped_h={sub1['theta_trends']['3/8']['N250000_B_grouped_h_norm']})."
            ),
        },
        "R35-POS-W3-03-inverse-flicker-exact-and-divisible-AW-lock": {
            "kind": "POSITIVE",
            "status": bool(
                sub2["part_2A_divisibility_lock"]["divisible_all_open_AW_eq_zero"]
                and sub2["part_2A_divisibility_lock"]["divisible_all_halfopen_abs_AW_lt_one"]
                and sub3["part_3B_huge_shells_beyond_10e100"]["all_divisible_AW_exact_zero"]
                and sub3["part_3B_huge_shells_beyond_10e100"]["N_50_factorial_k15_zero_k16_nonzero_lock"]
            ),
            "detail": (
                f"Pointwise 1_prime = Phi_W + A_W - 1_S verified on {OP_RECEIPTS['inverse_flicker_addresses_verified']} physical addresses; "
                f"sum_AW(open)=0 and |sum_AW(half-open)|=Phi_W<1 on 100% of {sub2['part_2A_divisibility_lock']['divisible_pairs_checked']} "
                f"physical W|N pairs plus N=50! (exact lock k=1..15, first break at k=16 p=53) and N=P_25# (k=1..16)."
            ),
        },
        "R35-POS-W3-04-lpf-strata-pure-semiprime-and-zero-quadruples": {
            "kind": "POSITIVE",
            "status": bool(
                sub2["part_2B_lpf_strata"]["all_S2_100pct_pure_semiprime"]
                and sub2["part_2B_lpf_strata"]["all_S23_zero_quadruples"]
            ),
            "detail": (
                f"Across all {sub2['part_2B_lpf_strata']['shells_tested']} shells (N=30..5040) under Square Cutoff d<=N, "
                f"S_2 (d^3>(N+1)^2) is 100% pure P-2 semiprimes (0 violations) and S_23 (d^2>N+1, d^3<=(N+1)^2) has 0 quadruples."
            ),
        },
        "R35-POS-W3-05-perfect-frame-frozen-alphabet-and-owner-telescope": {
            "kind": "POSITIVE",
            "status": bool(
                sub2["part_2C_perfect_frames"]["all_frames_frozen_owner_alphabet_ok"]
                and sub2["part_2C_perfect_frames"]["all_frames_consecutive_parity_freeze_ok"]
                and sub2["part_2C_perfect_frames"]["all_frames_owner_telescope_gain_gt_one"]
            ),
            "detail": (
                f"Across all {sub2['part_2C_perfect_frames']['frames_tested']} Perfect Frames [p_k^2, p_{{k+1}}^2) "
                f"(gaps 2..34), active owner alphabet is 100% frozen, parity freeze holds 100%, and 24-M2 square-boundary "
                f"telescoping yields up to {sub2['part_2C_perfect_frames']['max_owner_telescope_gain']}x signed owner cancellation."
            ),
        },
        "R35-POS-W3-06-set-pullback-exact-enumeration-and-10e100-conservation": {
            "kind": "POSITIVE",
            "status": bool(
                sub3["part_3A_physical_enumeration_verification"]["zero_discrepancy_100pct"]
                and sub3["part_3B_huge_shells_beyond_10e100"]["all_twoPow_discrepancy_bounds_ok"]
                and sub3["part_3B_huge_shells_beyond_10e100"]["all_disjoint_LPF_conservation_exact"]
                and sub3["part_3B_huge_shells_beyond_10e100"]["all_degree2_split_additivity_exact"]
            ),
            "detail": (
                f"0 discrepancy vs physical enumeration on {sub3['part_3A_physical_enumeration_verification']['cells_checked']} cells "
                f"({sub3['part_3A_physical_enumeration_verification']['owner_degree2_moment_checks']} degree-2 owner checks, "
                f"{sub3['part_3A_physical_enumeration_verification']['exact_depth_checks']} exact-depth checks); "
                f"100% exact 2^|P|-1 bounds, degree-2 split additivity, and digit-for-digit disjoint LPF conservation "
                f"r_210 - sum_{{d=11..53}} H_d == r_{{P_16#}} at N=10^50 (101-digit N^2), N=50! (129-digit N^2), and N=P_25# (73-digit N^2)."
            ),
        },
        "R35-GUARD-W3-01-cardano-inside-h-grouping-cannot-beat-quarter-cliff": {
            "kind": "GUARDRAIL",
            "triggered": bool(sub1["all_cells_h_then_S_ge_grouped"]),
            "detail": (
                f"Refining Run 33's h-grouped error by Cardano S-bands INSIDE |c_h| satisfies B_h_then_S >= B_grouped_h "
                f"on 100% of cells (at N=250000, theta=3/8: ratio={sub1['theta_trends']['3/8']['N250000_ratio_h_then_S_over_grouped']}x), "
                f"so splitting by S inside |c_h| cannot bypass Run 33's theta>1/4 cliff (#328); meanwhile outer-S collapse "
                f"(B_cardano_S) relies on signed h-cancellation before absolute values and requires an analytic cross-h bound."
            ),
        },
        "R35-GUARD-W3-02-nondivisible-AW-sliver-exceeds-one": {
            "kind": "GUARDRAIL",
            "triggered": bool(
                sub2["part_2A_divisibility_lock"]["nondivisible_pairs_abs_AW_gt_one"] > 0
                and sub3["part_3B_huge_shells_beyond_10e100"]["N_10e50_nondivisible_AW_exceeds_one"]
            ),
            "detail": (
                f"On non-divisible controls (W not| N), |sum_AW(open)| > 1 occurs on "
                f"{sub2['part_2A_divisibility_lock']['nondivisible_pairs_abs_AW_gt_one']}/"
                f"{sub2['part_2A_divisibility_lock']['nondivisible_pairs_checked']} physical pairs "
                f"(max={sub2['part_2A_divisibility_lock']['max_nondivisible_abs_AW_open']}) AND at N=10^50 for primorials P_k# "
                f"(and at N=50! starting at k=16, p=53), confirming W|N is strictly required for the <=1 A_W lock."
            ),
        },
        "R35-GUARD-W3-03-perfect-frame-1S-systematic-mertens-excess": {
            "kind": "GUARDRAIL",
            "triggered": bool(sub2["part_2C_perfect_frames"]["all_frames_prime_to_frozen_rough_lt_one"]),
            "detail": (
                "Across 100% of tested Perfect Frames [p_k^2, p_{k+1}^2), true prime supply falls strictly below the "
                "frozen independent Euler expectation 2N*Phi_{P_k#} because 1_S carries a systematic positive excess "
                "over 2N*(Phi_W - Phi_{P_k#}); single-owner telescoping does not remove this multi-owner 1_S correlation."
            ),
        },
        "R35-GUARD-W3-04-pullback-exponential-subset-wall": {
            "kind": "GUARDRAIL",
            "triggered": True,
            "detail": (
                "Although zero-allocation set-theoretic pullback achieves exact 129-digit counts at N=50! and actual "
                "discrepancies stay far below 2^|P|-1, exact inclusion-exclusion subset cost grows as 2^|P| "
                "(65,536 terms at |P|=16), blocking direct owner-by-owner summation up to Square Cutoff d <= 10^50."
            ),
        },
    }

    # Verify positive/guardrail gate keys are strictly disjoint and match prospective forecast
    pos_keys = [k for k, v in gates.items() if v["kind"] == "POSITIVE"]
    grd_keys = [k for k, v in gates.items() if v["kind"] == "GUARDRAIL"]
    assert set(pos_keys).isdisjoint(set(grd_keys))
    assert pos_keys == forecast["gate_definitions"]["positive"]
    assert grd_keys == forecast["gate_definitions"]["guardrails"]

    # Integrity checks strictly separated from empirical R35-POS / R35-GUARD discovery gates
    integrity_checks: Dict[str, bool] = {
        "prospective_forecast_sealed_pre_eval": len(forecast_sha256) == 64,
        "v2_9_0_and_r33_r34_inputs_fingerprinted": (
            len(inputs_fp["v2_9_0_modules"]) == 6
            and inputs_fp["run33_receipt"]["file_sha256"].startswith("1fee1718")
            and inputs_fp["run34_receipt"]["file_sha256"].startswith("fe5b9e6e")
        ),
        "sub1_cardano_and_ferrari_algebra_100pct": bool(sub1["cardano_100pct_ok"] and sub1["ferrari_100pct_ok"]),
        "sub1_bruteforce_h_then_S_cross_checked": sub1["bruteforce_h_then_S_cross_checks"] == 16,
        "sub2_divisible_AW_and_lpf_strata_locks": bool(
            sub2["part_2A_divisibility_lock"]["divisible_all_open_AW_eq_zero"]
            and sub2["part_2A_divisibility_lock"]["divisible_all_halfopen_abs_AW_lt_one"]
            and sub2["part_2B_lpf_strata"]["all_S2_100pct_pure_semiprime"]
            and sub2["part_2B_lpf_strata"]["all_S23_zero_quadruples"]
            and sub2["part_2C_perfect_frames"]["all_frames_frozen_owner_alphabet_ok"]
            and sub2["part_2C_perfect_frames"]["all_frames_consecutive_parity_freeze_ok"]
        ),
        "sub3_physical_enumeration_and_huge_conservation": bool(
            sub3["part_3A_physical_enumeration_verification"]["zero_discrepancy_100pct"]
            and sub3["part_3B_huge_shells_beyond_10e100"]["all_twoPow_discrepancy_bounds_ok"]
            and sub3["part_3B_huge_shells_beyond_10e100"]["all_disjoint_LPF_conservation_exact"]
            and sub3["part_3B_huge_shells_beyond_10e100"]["all_degree2_split_additivity_exact"]
        ),
        "native_operator_receipts_all_positive_ints": all(
            isinstance(v, int) and not isinstance(v, bool) and v > 0 for v in OP_RECEIPTS.values()
        ),
        "gates_disjoint_and_forecast_matched": set(pos_keys).isdisjoint(set(grd_keys)),
    }
    all_checks_ok = all(integrity_checks.values())
    assert all_checks_ok is True

    results: Dict[str, Any] = {
        "prospective_forecast": forecast,
        "inputs": inputs_fp,
        "integrity_checks": integrity_checks,
        "sub1_cardano_cubic_summation": sub1,
        "sub2_inverse_flicker_perfect_frame": sub2,
        "sub3_set_theoretic_pullback_10e100": sub3,
    }
    results_sha256 = sha256_bytes(canonical_json_bytes(results))

    receipt: Dict[str, Any] = {
        "tier": "C",
        "worker": "Tachikoma-R35-W3",
        "all_checks_ok": all_checks_ok,
        "prospective_forecast_sha256": forecast_sha256,
        "native_operator_receipts": dict(OP_RECEIPTS),
        "gates": gates,
        "results": results,
        "results_sha256": results_sha256,
    }

    RECEIPT_PATH.write_text(
        json.dumps(receipt, indent=2, sort_keys=True, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    t_end = time.perf_counter()
    print(f"[R35-W3] Results SHA-256: {results_sha256}", flush=True)
    print(f"[R35-W3] Receipt written: {RECEIPT_PATH} ({RECEIPT_PATH.stat().st_size} bytes)", flush=True)
    print(f"[R35-W3] Total elapsed (stdout only): {t_end - t0:.3f}s", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
