#!/usr/bin/env python3
"""Run 39C Worker W2 (NFF-LAW-2c+ Unified Geode-HELPc v3.1 Rust/AVX2 Benchmark):
L2-Strip Interior-Void + 64-Trial SWAR CSA + Outward Prime Walk + Feasible
Merit-20+ Ray Benchmark + Bezout-Verified Recursive Pocklington Primality Trees.

Strict NFF-LAW-2c+ & Run 39C Hard Contract:
  - Enforces `python3 -B` (`sys.dont_write_bytecode`; ZERO `__pycache__`, ZERO `.csv`, ZERO `.so` in lab).
  - ZERO `ast.Pow` (`**`), ZERO `pow(...)` (pure `*` `int_pow`, `fp_pow`, `mod_pow_pure_mul`).
  - ZERO `math.log`, `np.log`, `mpmath.e1` (pure integers + `#150` `FractionPair(u, v)` +
    certified Padé/arctanh `FLog` `RationalPincer` + pure-integer binary-scaling `exp` pincer).
  - ZERO `float()`, ZERO float literals, ZERO arithmetic `/` TrueDiv (paths use `.joinpath`).
  - ZERO `complex`/`1j`, `gcd`/`math.gcd`/`np.gcd`/`lcm`, `fractions.Fraction`, `sympy`, `csv`,
    inline Euclidean `while` loops, banned flat factor tables, stepped slices, heuristic reciprocal-minus-one denominators,
    Selberg/Buchstab/CubeShell proxies, or `ES_Zeros`/`FiberSpace`/`FiveUP` imports.
  - ZERO live wall-clock timings or timestamps inside the JSON receipt (all live `[BENCH_TIMING]`
    speedups and throughput figures print cleanly to `stdout`, guaranteeing `100%` byte-identical
    SHA-256 JSON across sequential runs!).
  - Deterministic recursive `n - 1` Pocklington primality certificates (`F^2 > p`) on BOTH endpoints
    of top `>= 3` realized clean prime gaps, proving `gcd(a^((p-1)//q) - 1, p) == 1` in Python with
    ZERO `gcd` via Rust Bezout witnesses `(u * x) % p == 1` (`u * x - v * p == 1`), plus 100%
    deterministic interior compositeness verification across every interior odd integer.
"""
from __future__ import annotations

import ast
import ctypes
import hashlib
import json
import math
import os
import sys
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

if not sys.dont_write_bytecode:
    raise RuntimeError("NFF-LAW-2c+ violation: run strictly with `python3 -B` (zero __pycache__).")


# =============================================================================
# 0. Paths, Custody Registry & Prospective Forecast (Sealed Pre-Execution)
# =============================================================================

LAB_DIR = Path(__file__).resolve().parent
EFT_ROOT = LAB_DIR.parent.parent
SCRIPT_PATH = Path(__file__).resolve()
RECEIPT_PATH = LAB_DIR.joinpath("receipt_r39c_w2_geode_merit20_l2void_benchmark.json")
SUITE_DIR = EFT_ROOT.joinpath("Python").joinpath("prime_gaps_merit20").joinpath("gap_evolution_00_to_11_suite")
RUST_SO_PATH = SUITE_DIR.joinpath("libfiveiber_geode_helpc_avx2.so")
PROTOTYPE_BENCH_JSON = SUITE_DIR.joinpath("geode_helpc_prototype_benchmark.json")
ARCHIVED_PLAN_JSON = (
    SUITE_DIR.joinpath("prime_gaps_merit20").joinpath("logs").joinpath("phase_plan_p53_D2500_drop0_unl3.json")
)
ARCHIVED_META_JSON = (
    SUITE_DIR.joinpath("prime_gaps_merit20").joinpath("precompute").joinpath("carrier_p53_D2500_drop0_unl3.json")
)

BANK_PRIME_LIMIT = 10007  # Full-prefix prime bank covering Square Cutoff up to 100,140,049
SIEVE_P_MAX_L2 = 30000
OUTWARD_WALK_MAX = 4000
RUST_WORKERS = 8

PROSPECTIVE_FORECAST: Dict[str, Any] = {
    "worker": "worker_r2",
    "run": "Run39C",
    "track": "Unified Geode-HELPc v3.1 Rust/AVX2 Engine + L2-Strip Interior-Void + Outward Prime Walk + Feasible Merit-20+ Ray Benchmark",
    "lab": "Run39C_GeodeHELPc_QuotientRay_GapEvolution_Lab",
    "script": "probe_r39c_w2_geode_merit20_l2void_benchmark.py",
    "nff_law_2c_plus_contract": {
        "python_dont_write_bytecode_required": True,
        "zero_ast_pow_and_builtin_pow": True,
        "zero_math_log_and_floats_and_truediv": True,
        "zero_gcd_lcm_fraction_euclidean_while": True,
        "zero_wall_clock_timings_in_json": True,
        "byte_identical_2x_runs_required": True,
        "bank_prime_limit": BANK_PRIME_LIMIT,
        "sieve_p_max_l2": SIEVE_P_MAX_L2,
        "outward_walk_max": OUTWARD_WALK_MAX,
    },
    "preregistered_gates": {
        "guards": [
            "FLK/V21-GUARD-01 rejects [2,3,5] and [2,3,5,11] at 49, accepts [2,3,5,7] classifying 49 as SQ_A",
            "FLK/V21-GUARD-02 rejects (210,120) at n=133=7*19 (r=13)",
            "W2W-GUARD-01 certifies Wave 0 = Prefix (0 Wave 2->Wave 3 k=2 hits vs 50% 1-based leak; Wave 1..A-1 Wave 0-only)",
            "G2 Bonferroni negative control rejects triangular G_5 at (3,3) (+9 > 0 violation) while G_{5,bonf}(6)=-1 yields exact 0",
            "Half 1 pure-rational inv3D Lemniscate + 24-M5 4-Quad/8-Octant checks + uncollapsed #010/#013 + rsc_5tuple + (A_sq, T) + cardinal_locations",
        ],
        "MERIT20_FEASIBLE_GATE": "Exact rational max_admissible_k >= 10^7 on odd coprime-wall corridors Delta in {2502, 3002, 3600}, rejecting 13|793 collision and legacy 248d max_k=-1.",
        "BENCH1_PARITY_AND_ABI": "100% parity on p53_D2500 (5k hits=[624,2471], 50k 13/13 hits), 1T==8T determinism, HELPc 2880B nibble exactness, 10/10 v21.5 c_k(a) parity, 0 Geode violations.",
        "BENCH2_L2VOID_SWEEPS": ">=1,000,000-trial L2-strip sweep on D=2502 (L=3) and 500,000-trial sweeps on D=3002/3600 (L=4) achieving >99% L2-void elimination before PRP with 0 Geode violations.",
        "POCKLINGTON_BEZOUT_CERTS": "Deterministic recursive n-1 Pocklington certificates (F^2 > p) with Rust Bezout witnesses (u*x)%p==1 on BOTH endpoints of top >=3 clean consecutive prime gaps + 100% deterministic interior compositeness proofs.",
    },
}


# =============================================================================
# 1. Native Operator Receipt Counters & Pure-Integer / #150 Arithmetic Core
# =============================================================================

OP_RECEIPTS: Dict[str, int] = {
    "int_pow_calls": 0,
    "fp_pow_calls": 0,
    "mod_pow_pure_mul_calls": 0,
    "fraction_pair_ops": 0,
    "flog_pade_pincer_evals": 0,
    "exp_floor_pincer_evals": 0,
    "pulse_016_evaluations": 0,
    "full_prefix_bank_checks": 0,
    "radical_exactness_checks": 0,
    "raster_pure_addition_steps": 0,
    "wave_shear_013_witnesses": 0,
    "exact_species_14_classifications": 0,
    "w2w_causal_cone_checks": 0,
    "lemniscate_inv3D_points": 0,
    "four_quadrant_8octant_checks": 0,
    "geode_g1_g2_evals": 0,
    "crt_fermat_inverses_verified": 0,
    "rust_l2void_scan_calls": 0,
    "rust_abi_parity_calls": 0,
    "pocklington_bezout_verifications": 0,
    "interior_composite_proofs": 0,
    "self_audit_checks": 0,
}


def canonical_json_bytes(obj: Any) -> bytes:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> Tuple[int, str]:
    raw = path.read_bytes()
    return len(raw), sha256_bytes(raw)


def int_pow(base: int, exp: int) -> int:
    """Exact integer exponentiation strictly by pure `*` repeated squaring (0 `**`, 0 `pow`)."""
    OP_RECEIPTS["int_pow_calls"] += 1
    assert exp >= 0
    res = 1
    fac = base
    rem = exp
    while rem > 0:
        if (rem & 1) == 1:
            res *= fac
        fac *= fac
        rem >>= 1
    return res


def mod_pow_pure_mul(base: int, exp: int, mod: int) -> int:
    """Exact modular exponentiation strictly by pure `*` repeated squaring (0 `**`, 0 `pow`)."""
    OP_RECEIPTS["mod_pow_pure_mul_calls"] += 1
    assert exp >= 0 and mod > 0
    if mod == 1:
        return 0
    res = 1
    fac = base % mod
    rem = exp
    while rem > 0:
        if (rem & 1) == 1:
            res = (res * fac) % mod
        fac = (fac * fac) % mod
        rem >>= 1
    return res


def ceil_div(a: int, b: int) -> int:
    assert b > 0
    return -((-a) // b)


def nat_min(a: int, b: int) -> int:
    diff = a - b
    if diff < 0:
        diff = 0
    return a - diff


def binom_int(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    kk = k if k <= n - k else n - k
    num = 1
    for i in range(kk):
        num = (num * (n - i)) // (i + 1)
    return num


def product_tree(vals: Sequence[int]) -> int:
    n_v = len(vals)
    if n_v == 0:
        return 1
    if n_v == 1:
        return vals[0]
    layer = list(vals)
    while len(layer) > 1:
        nxt: List[int] = []
        idx = 0
        lim = len(layer)
        while idx + 1 < lim:
            nxt.append(layer[idx] * layer[idx + 1])
            idx += 2
        if idx < lim:
            nxt.append(layer[idx])
        layer = nxt
    return layer[0]


def b_pulse_z(n: int, divisor: int) -> int:
    """#016 exact integer-division divisibility pulse: 1 iff divisor | n, else 0."""
    OP_RECEIPTS["pulse_016_evaluations"] += 1
    return n // divisor - (n - 1) // divisor


def is_coprime_by_prime_factors(n: int, prime_factors: Sequence[int]) -> bool:
    """Exact coprimality check strictly via prime factors and #016 pulses (ZERO gcd)."""
    an = -n if n < 0 else n
    for p in prime_factors:
        if b_pulse_z(an, p) != 0:
            return False
    return True


@dataclass(frozen=True)
class FractionPair:
    """#150 exact unreduced rational carrier (u : int, v : int > 0) with ZERO gcd."""

    u: int
    v: int

    def __post_init__(self) -> None:
        if not (isinstance(self.u, int) and not isinstance(self.u, bool)):
            raise TypeError("FractionPair.u must be int.")
        if not (isinstance(self.v, int) and not isinstance(self.v, bool) and self.v > 0):
            raise ValueError("FractionPair.v must be positive int.")


FP_ZERO = FractionPair(0, 1)
FP_ONE = FractionPair(1, 1)


def fp_add(a: FractionPair, b: FractionPair) -> FractionPair:
    OP_RECEIPTS["fraction_pair_ops"] += 1
    if a.u == 0:
        return b
    if b.u == 0:
        return a
    if a.v == b.v:
        return FractionPair(a.u + b.u, a.v)
    return FractionPair(a.u * b.v + b.u * a.v, a.v * b.v)


def fp_sub(a: FractionPair, b: FractionPair) -> FractionPair:
    OP_RECEIPTS["fraction_pair_ops"] += 1
    if b.u == 0:
        return a
    if a.u == 0:
        return FractionPair(-b.u, b.v)
    if a.v == b.v:
        return FractionPair(a.u - b.u, a.v)
    return FractionPair(a.u * b.v - b.u * a.v, a.v * b.v)


def fp_mul(a: FractionPair, b: FractionPair) -> FractionPair:
    OP_RECEIPTS["fraction_pair_ops"] += 1
    if a.u == 0 or b.u == 0:
        return FP_ZERO
    return FractionPair(a.u * b.u, a.v * b.v)


def fp_div(a: FractionPair, b: FractionPair) -> FractionPair:
    OP_RECEIPTS["fraction_pair_ops"] += 1
    if b.u == 0:
        raise ZeroDivisionError("Division by zero FractionPair.")
    if a.u == 0:
        return FP_ZERO
    if b.u > 0:
        return FractionPair(a.u * b.v, a.v * b.u)
    return FractionPair(-a.u * b.v, a.v * (-b.u))


def fp_pow(fp: FractionPair, exp: int) -> FractionPair:
    OP_RECEIPTS["fp_pow_calls"] += 1
    assert exp >= 0
    res = FP_ONE
    fac = fp
    rem = exp
    while rem > 0:
        if (rem & 1) == 1:
            res = fp_mul(res, fac)
        fac = fp_mul(fac, fac)
        rem >>= 1
    return res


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


def fp_fmt(a: FractionPair, digits: int = 6) -> str:
    """Pure-integer decimal expansion rounded half-away-from-zero (ZERO float64)."""
    neg = a.u < 0
    num = -a.u if neg else a.u
    scale = int_pow(10, digits)
    q, r = divmod(num * scale, a.v)
    if 2 * r >= a.v:
        q += 1
    whole, frac = divmod(q, scale)
    prefix = "-" if (neg and q > 0) else ""
    return f"{prefix}{whole}.{str(frac).zfill(digits)}"


def fp_pct_fmt(a: FractionPair, digits: int = 4) -> str:
    return fp_fmt(FractionPair(a.u * 100, a.v), digits)


def fmt_ns_sec(ns: int) -> str:
    """Format integer nanoseconds as seconds with 4 decimal places (ZERO float)."""
    us100 = (ns + 50000) // 100000
    sec, rem = divmod(us100, 10000)
    return f"{sec}.{str(rem).zfill(4)}"


def fmt_rate_per_sec(count: int, ns: int) -> str:
    """Format integer throughput count/sec strictly via integer arithmetic (ZERO float)."""
    if ns <= 0:
        return "0"
    rate = (count * 1000000000) // ns
    return f"{rate:,}"


@dataclass(frozen=True)
class RationalPincer:
    """#150 exact closed rational interval [lo, hi] certified by cross-multiplication."""

    lo: FractionPair
    hi: FractionPair

    def __post_init__(self) -> None:
        if not fp_le(self.lo, self.hi):
            raise ValueError("Invalid RationalPincer: lo > hi.")


def _arctanh_series_pincer(p_num: int, q_den: int) -> RationalPincer:
    """Certified pure-integer Padé/arctanh enclosure of 2 * atanh(p_num / q_den) for 0 <= p_num < q_den."""
    assert 0 <= p_num < q_den
    if p_num == 0:
        return RationalPincer(FP_ZERO, FP_ZERO)
    m8 = 45045
    odd_divs = (1, 3, 5, 7, 9, 11, 13, 15)
    p2 = p_num * p_num
    q2 = q_den * q_den
    p_pows: List[int] = [p_num]
    for _ in range(7):
        p_pows.append(p_pows[-1] * p2)
    q_even_pows: List[int] = [1]
    for _ in range(7):
        q_even_pows.append(q_even_pows[-1] * q2)
    num_lo = 0
    for idx in range(8):
        coeff = m8 // odd_divs[idx]
        num_lo += 2 * coeff * p_pows[idx] * q_even_pows[7 - idx]
    q15 = q_even_pows[7] * q_den
    lo_fp = FractionPair(num_lo, m8 * q15)
    p17 = p_pows[7] * p2
    tail_fp = FractionPair(2 * p17, 17 * q15 * (q2 - p2))
    hi_fp = fp_add(lo_fp, tail_fp)
    return RationalPincer(lo_fp, hi_fp)


_LN2_PINCER_CACHE: Optional[RationalPincer] = None


def flog_ln2_pincer() -> RationalPincer:
    """Pure-integer certified RationalPincer for ln(2) via 2 * atanh(1/3) with K = 14 terms."""
    global _LN2_PINCER_CACHE
    if _LN2_PINCER_CACHE is not None:
        return _LN2_PINCER_CACHE
    # Exact common denominator of odd numbers 1..27
    odd_divs = (1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27)
    lcm_odd = 27 * 25 * 7 * 11 * 13 * 17 * 19 * 23
    q_den = 3
    q2 = 9
    q_even_pows: List[int] = [1]
    for _ in range(13):
        q_even_pows.append(q_even_pows[-1] * q2)
    num_lo = 0
    for idx in range(14):
        coeff = lcm_odd // odd_divs[idx]
        num_lo += 2 * coeff * q_even_pows[13 - idx]
    q27 = q_even_pows[13] * q_den
    lo_fp = FractionPair(num_lo, lcm_odd * q27)
    # Tail: 2 * (1/3)^29 / (29 * (1 - 1/9)) = 2 / (29 * 8 * 3^27) = 1 / (116 * 3^27)
    tail_fp = FractionPair(1, 116 * q27)
    hi_fp = fp_add(lo_fp, tail_fp)
    _LN2_PINCER_CACHE = RationalPincer(lo_fp, hi_fp)
    return _LN2_PINCER_CACHE


def flog_pade_pincer(n: int) -> RationalPincer:
    """Certified pure-integer Padé/arctanh FLog RationalPincer for ln(n) (ZERO math.log)."""
    OP_RECEIPTS["flog_pade_pincer_evals"] += 1
    assert n >= 1
    if n == 1:
        return RationalPincer(FP_ZERO, FP_ZERO)
    m = n.bit_length() - 1
    pow2_m = 1 << m
    rem_pincer = _arctanh_series_pincer(n - pow2_m, n + pow2_m)
    ln2_p = flog_ln2_pincer()
    base_lo = FractionPair(m * ln2_p.lo.u, ln2_p.lo.v)
    base_hi = FractionPair(m * ln2_p.hi.u, ln2_p.hi.v)
    return RationalPincer(fp_add(base_lo, rem_pincer.lo), fp_add(base_hi, rem_pincer.hi))


def exact_exp_floor_pincer(num: int, den: int) -> int:
    """Exact certified floor(exp(num / den)) for positive rationals using pure-integer
    binary-scaling fixed-point RationalPincer (ZERO float, ZERO Fraction, ZERO math.log),
    cross-verified against flog_pade_pincer!
    """
    OP_RECEIPTS["exp_floor_pincer_evals"] += 1
    assert num > 0 and den > 0
    # Choose scaling shift s so y = num / (den * 2^s) < 1/16
    s_shift = 12
    q_y = den << s_shift
    while num * 16 >= q_y:
        s_shift += 1
        q_y = den << s_shift
    # Fixed-point precision: >= 320 + bitlen(exp) bits so integer floor locks cleanly
    est_bits = (num * 2) // den + 40
    frac_bits = max(384, est_bits + 256)
    scale = 1 << frac_bits

    # Outward-rounded Taylor sum for scale * exp(num / q_y)
    lo_sum = scale
    hi_sum = scale
    t_lo = scale
    t_hi = scale
    n_terms = 96
    for k in range(1, n_terms + 1):
        t_lo = (t_lo * num) // (q_y * k)
        t_hi = ceil_div(t_hi * num, q_y * k)
        lo_sum += t_lo
        hi_sum += t_hi
    # Strict geometric tail bound: t_{K+1} / (1 - y / (K+2)) <= t_hi * num / (q_y * (K+1) - num)
    rem_hi = ceil_div(t_hi * num, q_y * (n_terms + 1) - num)
    hi_sum += rem_hi

    # Square s_shift times with outward rounding
    for _ in range(s_shift):
        lo_sum = (lo_sum * lo_sum) >> frac_bits
        hi_sum = ceil_div(hi_sum * hi_sum, scale)

    floor_lo = lo_sum >> frac_bits
    floor_hi = hi_sum >> frac_bits
    assert floor_lo == floor_hi, f"Exp pincer bracket not tight: {floor_lo} vs {floor_hi}"
    cutoff = floor_lo

    # Independent cross-check via flog_pade_pincer: ln_lo(cutoff) <= num/den <= ln_hi(cutoff + 1)
    x_fp = FractionPair(num, den)
    p_cut = flog_pade_pincer(cutoff)
    p_nxt = flog_pade_pincer(cutoff + 1)
    assert fp_le(p_cut.lo, x_fp) and fp_le(x_fp, p_nxt.hi), "Exp/FLog pincer cross-check failed!"
    return cutoff


def merit_rational_pincer(delta: int, p_start: int) -> Dict[str, Any]:
    """Exact #150 RationalPincer bounds on Merit = delta / ln(p_start) (ZERO floats)."""
    ln_p = flog_pade_pincer(p_start)
    m_lo = fp_div(FractionPair(delta, 1), ln_p.hi)
    m_hi = fp_div(FractionPair(delta, 1), ln_p.lo)
    assert fp_le(m_lo, m_hi)
    lo_1e4 = (m_lo.u * 10000) // m_lo.v
    hi_1e4 = ceil_div(m_hi.u * 10000, m_hi.v)
    return {
        "merit_lo_dec": fp_fmt(m_lo, 6),
        "merit_hi_dec": fp_fmt(m_hi, 6),
        "merit_bounds_1e4": [lo_1e4, hi_1e4],
    }


def exact_max_merit_k_pincer(delta: int, target_merit: int, L: int, r0: int, M: int) -> Dict[str, Any]:
    """Exact certified maximum admissible k >= 0 for Merit >= target_merit inside width delta."""
    cutoff = exact_exp_floor_pincer(delta, target_merit)
    max_k = (cutoff + L - r0) // M
    p0 = r0 - L if r0 - L >= 2 else 2
    peak = merit_rational_pincer(delta, p0)
    return {
        "delta": delta,
        "target_merit": target_merit,
        "merit_max_left_start_digits": len(str(cutoff)),
        "r0_minus_L_digits": len(str(p0)),
        "M_digits": len(str(M)),
        "max_admissible_k": max_k,
        "feasible": max_k >= 0,
        "feasible_ge_1e7": max_k >= 10000000,
        "peak_merit_k0_lo_dec": peak["merit_lo_dec"],
        "peak_merit_k0_hi_dec": peak["merit_hi_dec"],
        "peak_merit_k0_bounds_1e4": peak["merit_bounds_1e4"],
    }


# =============================================================================
# 2. Pure-Addition Prime Bank, Upgraded Guards, #010/#013, 14-Species, inv3D/24-M5
# =============================================================================


def build_prime_bank_pure_addition(limit: int) -> List[int]:
    """Pure-addition RASTER prime bank up to `limit` (0 slices, 0 flat factor tables)."""
    comp_flags = bytearray(limit + 1)
    if limit >= 0:
        comp_flags[0] = 1
    if limit >= 1:
        comp_flags[1] = 1
    sq = math.isqrt(limit)
    steps = 0
    p = 2
    while p <= sq:
        if comp_flags[p] == 0:
            j = p * p
            while j <= limit:
                comp_flags[j] = 1
                j += p
                steps += 1
        p += 1
    OP_RECEIPTS["raster_pure_addition_steps"] += steps
    return [n for n in range(2, limit + 1) if comp_flags[n] == 0]


def verify_full_prefix_prime_bank(
    prime_bank: Sequence[int], max_target: int, label: str
) -> Dict[str, Any]:
    """FLK/V21-GUARD-01: full-prefix completeness & Square Cutoff horizon check."""
    OP_RECEIPTS["full_prefix_bank_checks"] += 1
    sq_target = math.isqrt(max_target)
    if len(prime_bank) == 0:
        return {"label": label, "accepted": False, "reason": "empty_prime_bank"}
    p_max = prime_bank[-1]
    horizon_ok = sq_target <= p_max
    expected_prefix = build_prime_bank_pure_addition(p_max)
    strictly_inc = all(prime_bank[i] < prime_bank[i + 1] for i in range(len(prime_bank) - 1))
    bank_list = list(prime_bank)
    prefix_complete_ok = strictly_inc and (bank_list == expected_prefix)
    accepted = horizon_ok and prefix_complete_ok
    missing_first: Optional[int] = None
    if not prefix_complete_ok:
        bset = set(bank_list)
        for pe in expected_prefix:
            if pe not in bset:
                missing_first = pe
                break
    return {
        "label": label,
        "accepted": accepted,
        "max_target": max_target,
        "max_target_isqrt": sq_target,
        "prime_bank_max": p_max,
        "prime_bank_count": len(bank_list),
        "horizon_ok": horizon_ok,
        "prefix_complete_ok": prefix_complete_ok,
        "missing_first_prime": missing_first,
    }


def factorize_exact_via_bank(n: int, prime_bank: Sequence[int]) -> List[Tuple[int, int]]:
    assert n >= 1
    if n == 1:
        return []
    assert math.isqrt(n) <= prime_bank[-1], f"FLK-GUARD-01 violation at n={n}"
    factors: List[Tuple[int, int]] = []
    tmp = n
    for p in prime_bank:
        if p * p > tmp:
            break
        if tmp % p == 0:
            exp = 0
            while tmp % p == 0:
                tmp //= p
                exp += 1
            factors.append((p, exp))
    if tmp > 1:
        factors.append((tmp, 1))
    return factors


def make_wave_shear_witness(anchor_a: int, divisor_d: int, n: int) -> Dict[str, int]:
    """#010/#013 coordinate-complete WaveShearQuotientWitness (ZERO naked CRT)."""
    assert anchor_a >= 1 and divisor_d >= 1
    t_wave, r_slot = divmod(n, anchor_a)
    u_cof, rem = divmod(n, divisor_d)
    assert anchor_a * t_wave + r_slot == n
    assert divisor_d * u_cof + rem == n
    OP_RECEIPTS["wave_shear_013_witnesses"] += 1
    return {
        "A": anchor_a,
        "t_wave": t_wave,
        "r_slot": r_slot,
        "d": divisor_d,
        "u_cof": u_cof,
        "rem": rem,
    }


def classify_exact_species_14(
    n: int, prime_bank: Sequence[int], anchor_a: int = 30
) -> Dict[str, Any]:
    """Uncollapsed #024-#029 Exact 14-Species + rsc_5tuple (j0 == j - s) + (A_sq, T) + #010/#013."""
    factors = factorize_exact_via_bank(n, prime_bank)
    k = 0
    j = 0
    ell = 0
    s = 0
    b_blocks = 0
    r_val = 1
    s_val = 1
    c_val = 1
    big_omega = 0
    for p, e in factors:
        cb_e = nat_min(e % 2, e // 2)
        lin_e = (e % 2) - cb_e
        sq_e = (e // 2) - cb_e
        sq_ind_e = nat_min(1, sq_e)
        shared_e = sq_ind_e * cb_e
        assert lin_e + 2 * sq_e + 3 * cb_e == e
        k += lin_e
        j += sq_ind_e
        ell += cb_e
        s += shared_e
        b_blocks += sq_e
        big_omega += e
        if lin_e > 0:
            r_val *= int_pow(p, lin_e)
        if sq_e > 0:
            s_val *= int_pow(p, sq_e)
        if cb_e > 0:
            c_val *= int_pow(p, cb_e)
    j0 = j - s
    c0 = ell - s
    assert k + j0 + ell == len(factors)
    assert k + 2 * b_blocks + 3 * ell == big_omega
    assert r_val * s_val * s_val * c_val * c_val * c_val == n

    if k == 0 and j == 0 and ell == 0:
        sp14 = "UNIT"
    elif j == 0 and ell == 0:
        sp14 = "P_A" if k == 1 else "P_B"
    elif k == 0 and ell == 0:
        if j == 1:
            sp14 = "SQ_A" if b_blocks == 1 else "SQ_B"
        else:
            sp14 = "SQ_SQ"
    elif k == 0 and j0 == 0:
        if ell == 1:
            if s == 0:
                sp14 = "C_A"
            else:
                sp14 = "SQ_A_C_A" if b_blocks == 1 else "SQ_B_C_A"
        else:
            sp14 = "C_C"
    elif ell == 0:
        sp14 = "P_SQ"
    elif j0 == 0:
        sp14 = "P_C"
    elif k == 0:
        sp14 = "SQ_C"
    else:
        sp14 = "P_SQ_C"

    a_sq = r_val * c_val
    t_sq = s_val * c_val
    assert a_sq * t_sq * t_sq == n
    first_owner = factors[0][0] if factors else 1
    OP_RECEIPTS["exact_species_14_classifications"] += 1
    return {
        "n": n,
        "chiral_lane": "W_plus" if (n % 4 == 1) else ("W_minus" if (n % 4 == 3) else "EVEN"),
        "factors": [[p, e] for p, e in factors],
        "first_owner_LPF": first_owner,
        "exact_species_14": sp14,
        "rsc_5tuple": {"k": k, "j": j, "j0": j0, "ell": ell, "c0": c0, "s": s, "B": b_blocks},
        "canonical_RSC": {"R": r_val, "S": s_val, "C": c_val},
        "A_sq_T_bijection": {"A_sq": a_sq, "T": t_sq, "product_exact": (a_sq * t_sq * t_sq == n)},
        "wave_shear_013": make_wave_shear_witness(anchor_a, first_owner, n),
    }


def verify_radical_exactness_no_gcd(
    wheel_w: int, anchor_a: int, prime_bank: Sequence[int]
) -> Dict[str, Any]:
    """FLK/V21-GUARD-02: zero-gcd radical divisibility rad(W) | A with explicit counterexample."""
    OP_RECEIPTS["radical_exactness_checks"] += 1
    w_primes = [p for p, _ in factorize_exact_via_bank(wheel_w, prime_bank)]
    a_primes = [p for p, _ in factorize_exact_via_bank(anchor_a, prime_bank)]
    rad_w = product_tree(w_primes)
    missing = [p for p in w_primes if anchor_a % p != 0]
    rad_divides = (anchor_a % rad_w == 0) and (len(missing) == 0)
    cex: Optional[Dict[str, Any]] = None
    if not rad_divides:
        p_miss = missing[0]
        found_t = -1
        found_r = -1
        for tc in range(1, p_miss + 1):
            for rc in range(1, wheel_w):
                if is_coprime_by_prime_factors(rc, w_primes) and ((tc * anchor_a + rc) % p_miss == 0):
                    found_t = tc
                    found_r = rc
                    break
            if found_t >= 1:
                break
        n_wit = found_t * anchor_a + found_r
        cex = {
            "missing_prime": p_miss,
            "t_wave": found_t,
            "r_slot": found_r,
            "n_witness": n_wit,
            "factors": [[p, e] for p, e in factorize_exact_via_bank(n_wit, prime_bank)],
            "wave_shear_013": make_wave_shear_witness(anchor_a, p_miss, n_wit),
        }
    return {
        "W": wheel_w,
        "A": anchor_a,
        "w_primes": w_primes,
        "a_primes": a_primes,
        "rad_W_divides_A": rad_divides,
        "accepted": rad_divides,
        "counterexample_if_rejected": cex,
    }


def verify_lemniscate_and_24M5_point(
    x: int, j_fac: int, q_fac: int, anchor_a: int, r_sq: int, require_prime_iff: Optional[bool] = None
) -> Dict[str, Any]:
    """Half 1 pure-rational inv3D Lemniscate + 24-M5 4-Quadrant/8-Octant verifier."""
    assert j_fac * q_fac == x and 1 <= j_fac <= q_fac
    norm = j_fac * j_fac + q_fac * q_fac
    x_pt = FractionPair(r_sq * j_fac, norm)
    y_pt = FractionPair(r_sq * q_fac, norm)
    roof = int_pow(j_fac, 4) + x * x
    assert fp_eq(x_pt, FractionPair(r_sq * int_pow(j_fac, 3), roof))
    assert fp_eq(y_pt, FractionPair(r_sq * x * j_fac, roof))
    rad_sq = fp_add(fp_pow(x_pt, 2), fp_pow(y_pt, 2))
    assert fp_eq(rad_sq, FractionPair(r_sq * r_sq, norm))
    assert fp_eq(fp_pow(rad_sq, 2), fp_mul(FractionPair(r_sq * r_sq, x), fp_mul(x_pt, y_pt)))
    back_x = fp_div(fp_mul(FractionPair(r_sq, 1), x_pt), rad_sq)
    back_y = fp_div(fp_mul(FractionPair(r_sq, 1), y_pt), rad_sq)
    assert fp_eq(back_x, FractionPair(j_fac, 1)) and fp_eq(back_y, FractionPair(q_fac, 1))
    assert (1 + x * x) - norm == (j_fac * j_fac - 1) * (q_fac * q_fac - 1)
    triv_rad_sq = FractionPair(r_sq * r_sq, 1 + x * x)
    in_outer_lobe = fp_gt(rad_sq, triv_rad_sq)
    assert in_outer_lobe == (j_fac > 1 and q_fac > 1)
    if require_prime_iff is not None:
        assert in_outer_lobe == (not require_prime_iff)
    OP_RECEIPTS["lemniscate_inv3D_points"] += 1

    def check_4quad(val: int) -> None:
        t0, r0 = divmod(val, anchor_a)
        assert -anchor_a < r0 < anchor_a and anchor_a * t0 + r0 == val
        ft, fr = -t0, -r0
        assert -anchor_a < fr < anchor_a and anchor_a * ft + fr == -val
        OP_RECEIPTS["four_quadrant_8octant_checks"] += 1
        if r0 > 0:
            dt, dr = t0 + 1, r0 - anchor_a
            assert -anchor_a < dr < 0 and anchor_a * dt + dr == val
            assert anchor_a * (ft - 1) + (fr + anchor_a) == -val
            OP_RECEIPTS["four_quadrant_8octant_checks"] += 2

    check_4quad(j_fac)
    check_4quad(q_fac)
    assert x == j_fac * q_fac and (1 * 1 * 1 == 1) and ((-1) * 1 * 1 == -1)
    OP_RECEIPTS["four_quadrant_8octant_checks"] += 2
    return {
        "x": x,
        "j": j_fac,
        "q": q_fac,
        "anchor_a": anchor_a,
        "in_outer_lobe": in_outer_lobe,
        "X_over_Y": fp_fmt(FractionPair(j_fac, q_fac), 6),
    }


def eval_triangular_geode_py(d: int, r: int) -> int:
    OP_RECEIPTS["geode_g1_g2_evals"] += 1
    td = d * (d + 1) // 2
    td_m1 = (d - 1) * d // 2
    acc = 0
    for k in range(d - 1):
        term = binom_int(r, k)
        acc += td * term if (k % 2 == 0) else -td * term
    t_dm1 = (td - 1) * binom_int(r, d - 1)
    acc += t_dm1 if ((d - 1) % 2 == 0) else -t_dm1
    t_d = td_m1 * binom_int(r, d)
    acc += t_d if (d % 2 == 0) else -t_d
    return acc


def eval_g5_bonf_py(big_r: int) -> int:
    OP_RECEIPTS["geode_g1_g2_evals"] += 1
    if big_r == 0:
        return 1
    return -binom_int(big_r - 1, 5)


def eval_p5_2d_diag_m2_py(a: int, b: int) -> int:
    big_r = a + b
    return 9 * eval_g5_bonf_py(big_r) + binom_int(a, 2) * binom_int(b, 2) * (big_r - 5)


def run_section1_guards_and_native_carriers(prime_bank: Sequence[int]) -> Dict[str, Any]:
    """Section 1: FLK/V21-GUARD-01/02, W2W-GUARD-01, G2 G_{5,bonf} neg control,
    Half 1 inv3D + 24-M5, and uncollapsed #010/#013 + rsc_5tuple + (A_sq,T) + cardinal_locations.
    """
    # 1a. FLK/V21-GUARD-01
    neg_short = verify_full_prefix_prime_bank([2, 3, 5], 49, "neg_short_2_3_5_at_49")
    neg_gap = verify_full_prefix_prime_bank([2, 3, 5, 11], 49, "neg_omission_2_3_5_11_at_49")
    pos_ok = verify_full_prefix_prime_bank([2, 3, 5, 7], 49, "pos_complete_2_3_5_7_at_49")
    n49_rec = classify_exact_species_14(49, [2, 3, 5, 7], anchor_a=30)
    assert (not neg_short["accepted"]) and (not neg_gap["accepted"]) and pos_ok["accepted"]
    assert n49_rec["exact_species_14"] == "SQ_A"

    # 1b. FLK/V21-GUARD-02
    neg_rad = verify_radical_exactness_no_gcd(210, 120, prime_bank)
    assert (not neg_rad["accepted"]) and neg_rad["counterexample_if_rejected"] is not None
    assert neg_rad["counterexample_if_rejected"]["n_witness"] == 133
    assert neg_rad["counterexample_if_rejected"]["r_slot"] == 13
    accepted_pairs = []
    for w_v, a_v in ((6, 30), (30, 120), (30, 210), (210, 840), (210, 5040)):
        r_chk = verify_radical_exactness_no_gcd(w_v, a_v, prime_bank)
        assert r_chk["accepted"]
        accepted_pairs.append({"W": w_v, "A": a_v, "accepted": r_chk["accepted"]})

    # 1c. W2W-GUARD-01 (Wave 0 = Prefix)
    k2_zero_viol = 0
    leak_50pct_ok = True
    w2w_rows: List[Dict[str, Any]] = []
    for anch in (6, 12, 30, 60, 120, 210, 720):
        hits_0 = 0
        for x in range(2 * anch, 3 * anch):
            if 3 * anch <= 2 * x < 4 * anch:
                hits_0 += 1
        if hits_0 != 0:
            k2_zero_viol += 1
        leak_1based = 0
        for x in range(anch + 1, 2 * anch + 1):
            if 2 * anch + 1 <= 2 * x <= 3 * anch:
                leak_1based += 1
        if leak_1based != anch // 2:
            leak_50pct_ok = False
        OP_RECEIPTS["w2w_causal_cone_checks"] += 2 * anch
        w2w_rows.append({
            "A": anch,
            "wave0_prefix_Wave2_to_Wave3_k2_hits": hits_0,
            "1based_prefix_leak_count": leak_1based,
            "1based_leak_pct": fp_pct_fmt(FractionPair(leak_1based, anch), 2),
        })
    wave0_only_viol = 0
    wave0_only_checked = 0
    for anch in (6, 30, 210):
        for nx in range(anch, anch * anch):
            lpf_x = nx
            for p in prime_bank:
                if p * p > nx:
                    break
                if nx % p == 0:
                    lpf_x = p
                    break
            if lpf_x < nx:
                wave0_only_checked += 1
                if lpf_x >= anch:
                    wave0_only_viol += 1
    OP_RECEIPTS["w2w_causal_cone_checks"] += wave0_only_checked
    assert k2_zero_viol == 0 and leak_50pct_ok and wave0_only_viol == 0

    # 1d. G2 G_{5,bonf} Negative Control vs Triangular G_5
    g5_tri_at_6 = eval_triangular_geode_py(5, 6)
    g5_bonf_at_6 = eval_g5_bonf_py(6)
    diag_term_3_3 = binom_int(3, 2) * binom_int(3, 2) * (6 - 5)
    broken_p5_3_3 = 9 * g5_tri_at_6 + diag_term_3_3
    exact_p5_3_3 = eval_p5_2d_diag_m2_py(3, 3)
    assert g5_tri_at_6 == 0 and broken_p5_3_3 == 9 and broken_p5_3_3 > 0
    assert g5_bonf_at_6 == -1 and exact_p5_3_3 == 0
    p5_2d_grid_violations = 0
    for a in range(21):
        for b in range(21):
            val = eval_p5_2d_diag_m2_py(a, b)
            if a == 0 and b == 0:
                if val != 9:
                    p5_2d_grid_violations += 1
            elif val > 0:
                p5_2d_grid_violations += 1
    assert p5_2d_grid_violations == 0

    # 1e. Uncollapsed #010/#013 + rsc_5tuple + (A_sq, T) + Half 1 inv3D/24-M5 + cardinal_locations
    witness_nums = (49, 133, 793, 1201, 1215, 1301, 4725)
    uncollapsed_witnesses: List[Dict[str, Any]] = []
    lemniscate_checks: List[Dict[str, Any]] = []
    for wn in witness_nums:
        rec = classify_exact_species_14(wn, prime_bank, anchor_a=30)
        uncollapsed_witnesses.append(rec)
        is_p = rec["exact_species_14"] == "P_A"
        jf = 1 if is_p else rec["first_owner_LPF"]
        qf = wn if is_p else (wn // jf)
        lemniscate_checks.append(
            verify_lemniscate_and_24M5_point(wn, jf, qf, 30, 30, require_prime_iff=is_p)
        )

    # Landmark Legendre shell I_32 = (1024, 1089) cardinal_locations census
    sh_n = 32
    mid_pronic = sh_n * (sh_n + 1)  # 1056
    cardinal_locations: Dict[str, List[int]] = {
        "P_A_L_N_W_plus": [],
        "P_A_L_N_W_minus": [],
        "P_A_U_N_W_plus": [],
        "P_A_U_N_W_minus": [],
        "SQ_A_all": [],
        "P_SQ_all": [],
        "P_C_all": [],
    }
    for cand in range(sh_n * sh_n + 1, (sh_n + 1) * (sh_n + 1), 2):
        rec = classify_exact_species_14(cand, prime_bank, anchor_a=30)
        sp = rec["exact_species_14"]
        lane = rec["chiral_lane"]
        half = "L_N" if cand < mid_pronic else "U_N"
        if sp == "P_A":
            cardinal_locations[f"P_A_{half}_{lane}"].append(cand)
        elif sp == "SQ_A":
            cardinal_locations["SQ_A_all"].append(cand)
        elif sp == "P_SQ":
            cardinal_locations["P_SQ_all"].append(cand)
        elif sp == "P_C":
            cardinal_locations["P_C_all"].append(cand)

    return {
        "FLK_V21_GUARD_01": {
            "neg_short_2_3_5_at_49": neg_short,
            "neg_omission_2_3_5_11_at_49": neg_gap,
            "pos_complete_2_3_5_7_at_49": pos_ok,
            "n_49_species_witness": n49_rec,
        },
        "FLK_V21_GUARD_02": {
            "neg_control_W210_A120_rejected": neg_rad,
            "accepted_nested_pairs": accepted_pairs,
        },
        "W2W_GUARD_01": {
            "k2_Wave2_to_Wave3_zero_hits_violations": k2_zero_viol,
            "1based_prefix_exact_50pct_leak_all_anchors": leak_50pct_ok,
            "wave1_to_waveA_minus_1_wave0_only_checked": wave0_only_checked,
            "wave1_to_waveA_minus_1_wave0_only_violations": wave0_only_viol,
            "anchors_table": w2w_rows,
        },
        "G2_G5_bonf_negative_control": {
            "G5_triangular_at_6": g5_tri_at_6,
            "G5_bonf_at_6": g5_bonf_at_6,
            "diag_term_at_3_3": diag_term_3_3,
            "broken_triangular_P5_at_3_3": broken_p5_3_3,
            "broken_triangular_rejected": broken_p5_3_3 > 0,
            "exact_bonf_P5_2D_diag_m2_at_3_3": exact_p5_3_3,
            "grid_0_to_20_sq_violations": p5_2d_grid_violations,
        },
        "half1_inv3D_lemniscate_and_24M5_checks": lemniscate_checks,
        "uncollapsed_010_013_rsc_5tuple_witnesses": uncollapsed_witnesses,
        "shell_I32_cardinal_locations": {
            "N": sh_n,
            "L": sh_n * sh_n,
            "mid_pronic": mid_pronic,
            "U": (sh_n + 1) * (sh_n + 1),
            "cardinal_locations": cardinal_locations,
        },
    }


# =============================================================================
# 3. Zero-GCD CRT Merit-20+ Feasible Corridor Builder & Preflight Gate
# =============================================================================


def crt_combine_primes_no_gcd(congruences: Sequence[Tuple[int, int]]) -> Tuple[int, int]:
    """Exact CRT combination over distinct prime moduli using pure `*` Fermat inverses
    (inv_m = (m_cur % q)^(q - 2) mod q) with explicit verification (inv_m * m_cur) % q == 1.
    ZERO gcd, ZERO pow(), ZERO inline Euclidean while loop!
    """
    r_cur = 0
    m_cur = 1
    seen_q: Set[int] = set()
    for r_i, q in congruences:
        assert q >= 2 and q not in seen_q
        seen_q.add(q)
        r_mod = r_i % q
        m_mod = m_cur % q
        assert m_mod != 0
        inv_m = mod_pow_pure_mul(m_mod, q - 2, q)
        assert (inv_m * m_mod) % q == 1
        OP_RECEIPTS["crt_fermat_inverses_verified"] += 1
        step = ((r_mod - r_cur) * inv_m) % q
        r_cur = r_cur + m_cur * step
        m_cur = m_cur * q
    r_fin = r_cur % m_cur
    # Independent verification of every congruence
    for r_i, q in congruences:
        assert r_fin % q == r_i % q
    return r_fin, m_cur


def ensure_coprime_odd_walls_no_gcd(L: int, R: int, locked_primes: Sequence[int]) -> Tuple[int, int]:
    """Strict odd-offset coprime wall chooser using #016 divisibility pulses (ZERO gcd)."""
    if (L & 1) == 0:
        L += 1
    if (R & 1) == 0:
        R += 1
    odd_locked = [p for p in locked_primes if p > 2]
    while not is_coprime_by_prime_factors(L, odd_locked):
        L += 2
    while not is_coprime_by_prime_factors(R, odd_locked):
        R += 2
    return L, R


def best_endpoint_safe_phase(q: int, surviving: Sequence[int], L: int, R: int) -> Tuple[int, List[int]]:
    forbidden_l = L % q
    forbidden_r = (-R) % q
    buckets: Dict[int, List[int]] = {}
    for t in surviving:
        a = (-t) % q
        if a == forbidden_l or a == forbidden_r:
            continue
        if a in buckets:
            buckets[a].append(t)
        else:
            buckets[a] = [t]
    if not buckets:
        return -1, []
    best_a = -1
    best_hits: List[int] = []
    for a, hs in buckets.items():
        if len(hs) > len(best_hits) or (len(hs) == len(best_hits) and (best_a < 0 or a < best_a)):
            best_a = a
            best_hits = hs
    return best_a, best_hits


def build_merit_feasible_corridor_nff(
    anchor_max: int,
    drop_primes: Sequence[int],
    unlock_primes: Sequence[int],
    shear_max: int,
    L_init: int,
    R_init: int,
    target_merit: int,
    min_feasible_k: int,
    prime_bank: Sequence[int],
) -> Dict[str, Any]:
    """Build a provably Merit-20+ feasible odd-coprime-wall corridor strictly with
    zero-gcd #016 coprimality, pure-integer exp/FLog RationalPincer budget, and Fermat CRT!
    """
    all_p = [p for p in prime_bank if p <= max(anchor_max, shear_max)]
    drop_set = set(drop_primes)
    unlock_set = set(unlock_primes)
    locked_zero = [p for p in all_p if p <= anchor_max and p not in drop_set and p not in unlock_set]
    if 2 not in locked_zero:
        locked_zero.insert(0, 2)

    L, R = ensure_coprime_odd_walls_no_gcd(L_init, R_init, locked_zero)
    delta = L + R
    merit_cutoff = exact_exp_floor_pincer(delta, target_merit)
    max_m_allowed = merit_cutoff // max(1, min_feasible_k)

    w_locked = product_tree(locked_zero)
    assert w_locked <= max_m_allowed, f"Base anchor exceeds Merit-{target_merit} budget!"

    rough_offsets = [
        t for t in range(-L + 2, R, 2) if is_coprime_by_prime_factors(t, locked_zero)
    ]
    surviving: Set[int] = set(rough_offsets)
    chosen_locks: List[Tuple[int, int, str]] = []
    cur_m = w_locked

    # Step 1: Unlocked small primes first (highest hits per bit!)
    for q in sorted(unlock_set):
        if cur_m * q > max_m_allowed or not surviving:
            break
        a_best, hits = best_endpoint_safe_phase(q, sorted(surviving), L, R)
        if a_best >= 0 and len(hits) > 0:
            chosen_locks.append((q, a_best, "phase_unlocked"))
            cur_m *= q
            for t in hits:
                surviving.remove(t)

    # Step 2: Greedy hits-per-bit shear primes strictly within Merit-budget ceiling (FractionPair!)
    pool = [p for p in all_p if anchor_max < p <= shear_max]
    used: Set[int] = set(unlock_set)
    while surviving:
        best_eff: Optional[FractionPair] = None
        best_choice: Optional[Tuple[int, int, List[int]]] = None
        surv_sorted = sorted(surviving)
        for q in pool:
            if q in used or cur_m * q > max_m_allowed:
                continue
            a_best, hits = best_endpoint_safe_phase(q, surv_sorted, L, R)
            if a_best < 0 or len(hits) < 2:
                continue
            b = q.bit_length() - 1
            cost = b * 1000000 + ((q - (1 << b)) * 1000000) // (1 << b)
            eff = FractionPair(len(hits), cost)
            if best_eff is None or fp_gt(eff, best_eff):
                best_eff = eff
                best_choice = (q, a_best, hits)
        if best_choice is None:
            break
        q_pick, a_pick, hits_pick = best_choice
        used.add(q_pick)
        chosen_locks.append((q_pick, a_pick, "shear_budgeted"))
        cur_m *= q_pick
        for t in hits_pick:
            surviving.remove(t)

    congruences = [(0, p) for p in locked_zero] + [(a, q) for q, a, _ in chosen_locks]
    r0, M_crt = crt_combine_primes_no_gcd(congruences)
    all_locked_primes = sorted(locked_zero + [q for q, _, _ in chosen_locks])

    # Strict odd coprime-wall proof (ZERO gcd): r0 - L and r0 + R coprime to ALL primes dividing M_crt!
    left_wall_coprime = is_coprime_by_prime_factors(r0 - L, all_locked_primes)
    right_wall_coprime = is_coprime_by_prime_factors(r0 + R, all_locked_primes)
    odd_walls = ((L & 1) == 1) and ((R & 1) == 1)
    odd_coprime_walls_ok = odd_walls and left_wall_coprime and right_wall_coprime
    assert odd_coprime_walls_ok

    preflight = exact_max_merit_k_pincer(delta, target_merit, L, r0, M_crt)
    return {
        "L": L,
        "R": R,
        "left_off": -L,
        "right_off": R,
        "delta": delta,
        "locked_zero_primes": locked_zero,
        "all_locked_primes": all_locked_primes,
        "chosen_locks": chosen_locks,
        "r0": r0,
        "M_crt": M_crt,
        "M_crt_bits": M_crt.bit_length(),
        "M_crt_digits": len(str(M_crt)),
        "M_limbs_at_k1M": max(2, (M_crt.bit_length() + 28 + 63) // 64),
        "rough_count": len(rough_offsets),
        "unsealed_offsets": sorted(surviving),
        "unsealed_count": len(surviving),
        "odd_coprime_walls_ok": odd_coprime_walls_ok,
        "preflight": preflight,
    }


def run_section2_merit20_feasible_preflight(
    prime_bank: Sequence[int], archived_r0: int, archived_M: int, archived_L: int, archived_R: int
) -> Tuple[Dict[str, Any], Dict[str, Dict[str, Any]]]:
    """Section 2: 13|793 collision negative control + legacy 248d infeasible control +
    feasible odd-coprime-wall corridors on Delta in {2502, 3002, 3600} with max_k >= 10^7.
    """
    # Negative control: 03c/10/11 symmetric half-width 793 = 13 * 61 at g = 1,586
    p13_primes = [2, 3, 5, 7, 11, 13]
    p53_primes = [p for p in prime_bank if p <= 53]
    hit_13_on_793 = b_pulse_z(793, 13)
    coprime_793_13 = is_coprime_by_prime_factors(793, p13_primes)
    assert hit_13_on_793 == 1 and (not coprime_793_13)
    wit_793 = make_wave_shear_witness(30, 13, 793)
    assert wit_793["u_cof"] == 61 and wit_793["rem"] == 0
    # Repaired asymmetric odd coprime walls summing to 1,586
    assert 787 + 799 == 1586 and is_coprime_by_prime_factors(787, p13_primes) and is_coprime_by_prime_factors(799, p13_primes)
    assert 757 + 829 == 1586 and is_coprime_by_prime_factors(757, p53_primes) and is_coprime_by_prime_factors(829, p53_primes)
    neg_13_793 = {
        "nominal_g": 1586,
        "symmetric_half_width": 793,
        "pulse_016_13_divides_793": hit_13_on_793,
        "coprime_to_13_primorial": coprime_793_13,
        "rejected": not coprime_793_13,
        "wave_shear_013_witness": wit_793,
        "repaired_13_primorial_walls": [787, 799],
        "repaired_53_primorial_walls": [757, 829],
    }

    # Infeasible legacy 08 248-digit ray control
    legacy_preflight = exact_max_merit_k_pincer(
        archived_L + archived_R, 20, archived_L, archived_r0, archived_M
    )
    assert legacy_preflight["max_admissible_k"] == -1 and (not legacy_preflight["feasible"])

    # Three feasible Merit-20+ corridors: Delta in {2502, 3002, 3600}
    c2502 = build_merit_feasible_corridor_nff(
        anchor_max=53,
        drop_primes=[],
        unlock_primes=[17, 19, 23],
        shear_max=400,
        L_init=1201,
        R_init=1299,
        target_merit=20,
        min_feasible_k=10000000,
        prime_bank=prime_bank,
    )
    c3002 = build_merit_feasible_corridor_nff(
        anchor_max=59,
        drop_primes=[],
        unlock_primes=[17, 19, 23, 29],
        shear_max=500,
        L_init=1501,
        R_init=1501,
        target_merit=20,
        min_feasible_k=10000000,
        prime_bank=prime_bank,
    )
    c3600 = build_merit_feasible_corridor_nff(
        anchor_max=71,
        drop_primes=[],
        unlock_primes=[17, 19, 23, 29, 31],
        shear_max=600,
        L_init=1789,
        R_init=1811,
        target_merit=20,
        min_feasible_k=10000000,
        prime_bank=prime_bank,
    )

    assert c2502["delta"] == 2502 and c2502["preflight"]["feasible_ge_1e7"]
    assert c3002["delta"] == 3002 and c3002["preflight"]["feasible_ge_1e7"]
    assert c3600["delta"] == 3600 and c3600["preflight"]["feasible_ge_1e7"]

    corridors = {"D2502": c2502, "D3002": c3002, "D3600": c3600}
    summary_map: Dict[str, Any] = {}
    for name, c in corridors.items():
        summary_map[name] = {
            "L": c["L"],
            "R": c["R"],
            "left_off": c["left_off"],
            "right_off": c["right_off"],
            "delta": c["delta"],
            "odd_coprime_walls_ok": c["odd_coprime_walls_ok"],
            "M_crt_digits": c["M_crt_digits"],
            "M_crt_bits": c["M_crt_bits"],
            "montgomery_limbs": c["M_limbs_at_k1M"],
            "locked_zero_count": len(c["locked_zero_primes"]),
            "shear_locks_count": len(c["chosen_locks"]),
            "rough_count": c["rough_count"],
            "unsealed_count": c["unsealed_count"],
            "preflight": c["preflight"],
        }

    section2 = {
        "neg_control_13_divides_793": neg_13_793,
        "legacy_08_248d_infeasible_control": legacy_preflight,
        "feasible_corridors": summary_map,
        "all_three_deltas_exact_2502_3002_3600": (
            c2502["delta"] == 2502 and c3002["delta"] == 3002 and c3600["delta"] == 3600
        ),
        "all_three_max_k_ge_1e7": all(c["preflight"]["feasible_ge_1e7"] for c in corridors.values()),
        "all_three_odd_coprime_walls_ok": all(c["odd_coprime_walls_ok"] for c in corridors.values()),
    }
    return section2, corridors


# =============================================================================
# 4. Ctypes Bindings for libfiveiber_geode_helpc_avx2.so (v3.1)
# =============================================================================


class GeodeRayHitC(ctypes.Structure):
    _fields_ = [
        ("trial_k", ctypes.c_uint64),
        ("realized_delta", ctypes.c_int64),
        ("left_off", ctypes.c_int64),
        ("right_off", ctypes.c_int64),
        ("interior_primes", ctypes.c_uint32),
        ("clean_corridor", ctypes.c_uint32),
    ]


class GeodeTileCertStatsC(ctypes.Structure):
    _fields_ = [
        ("trials_scanned", ctypes.c_uint64),
        ("left_survivors_exact", ctypes.c_uint64),
        ("right_survivors_exact", ctypes.c_uint64),
        ("dual_survivors_exact", ctypes.c_uint64),
        ("prp_calls_left", ctypes.c_uint64),
        ("prp_calls_right", ctypes.c_uint64),
        ("prp_calls_interior", ctypes.c_uint64),
        ("dual_prp_hits", ctypes.c_uint64),
        ("sample_trials", ctypes.c_uint64),
        ("sample_left_exact", ctypes.c_uint64),
        ("sample_dual_exact", ctypes.c_uint64),
        ("sample_left_g3_lb", ctypes.c_int64),
        ("sample_left_g5_lb", ctypes.c_int64),
        ("sample_left_g6_ub", ctypes.c_int64),
        ("sample_left_g7_lb", ctypes.c_int64),
        ("sample_dual_p5_2d_lb", ctypes.c_int64),
        ("geode_violations", ctypes.c_uint64),
    ]


class HelpcTileCertOutC(ctypes.Structure):
    _fields_ = [
        ("total_rough", ctypes.c_uint64),
        ("exact_primes_in_range", ctypes.c_uint64),
        ("g3_lb", ctypes.c_int64),
        ("g5_lb", ctypes.c_int64),
        ("g6_ub", ctypes.c_int64),
        ("g7_lb", ctypes.c_int64),
        ("g_m1_d6_lb", ctypes.c_int64),
        ("exact_1strike_slots", ctypes.c_uint64),
        ("g_m2_d7_lb", ctypes.c_int64),
        ("exact_2strike_slots", ctypes.c_uint64),
        ("tail_events", ctypes.c_uint64),
        ("full_tiles", ctypes.c_uint64),
        ("certificate_intervals", ctypes.c_uint64),
        ("max_certified_width", ctypes.c_uint64),
        ("nibble_bytes_per_wave", ctypes.c_uint64),
        ("violations", ctypes.c_uint64),
    ]


class L2VoidHitC(ctypes.Structure):
    _fields_ = [
        ("trial_k", ctypes.c_uint64),
        ("actual_left_off", ctypes.c_int64),
        ("actual_right_off", ctypes.c_int64),
        ("realized_delta", ctypes.c_int64),
        ("interior_primes_found", ctypes.c_uint32),
        ("clean_corridor", ctypes.c_uint32),
        ("outward_spilled", ctypes.c_uint32),
        ("l2_interior_survivors", ctypes.c_uint32),
    ]


class L2VoidScanStatsC(ctypes.Structure):
    _fields_ = [
        ("trials_swept", ctypes.c_uint64),
        ("l1_endpoint_eliminated", ctypes.c_uint64),
        ("l2_void_eliminated", ctypes.c_uint64),
        ("prp_calls_invoked", ctypes.c_uint64),
        ("clean_corridor_hits", ctypes.c_uint64),
        ("outward_walk_hits", ctypes.c_uint64),
        ("total_left_exact", ctypes.c_uint64),
        ("total_dual_exact", ctypes.c_uint64),
        ("g1_g3_lb", ctypes.c_int64),
        ("g1_g5_lb", ctypes.c_int64),
        ("g1_g6_ub", ctypes.c_int64),
        ("g1_g7_lb", ctypes.c_int64),
        ("g2_p5_2d_lb", ctypes.c_int64),
        ("geode_violations", ctypes.c_uint64),
        ("min_l2_interior_survivors", ctypes.c_uint32),
        ("max_l2_interior_survivors", ctypes.c_uint32),
    ]


def load_rust_v31_lib() -> ctypes.CDLL:
    assert RUST_SO_PATH.is_file(), f"Missing Rust v3.1 cdylib: {RUST_SO_PATH}"
    lib = ctypes.CDLL(str(RUST_SO_PATH))

    lib.rust_geode_merit_ray_scan.argtypes = [
        ctypes.POINTER(ctypes.c_uint64),
        ctypes.POINTER(ctypes.c_uint64),
        ctypes.c_size_t,
        ctypes.c_uint64,
        ctypes.c_uint64,
        ctypes.c_int64,
        ctypes.c_int64,
        ctypes.POINTER(ctypes.c_int32),
        ctypes.c_size_t,
        ctypes.POINTER(ctypes.c_uint32),
        ctypes.c_size_t,
        ctypes.c_size_t,
        ctypes.c_uint32,
        ctypes.POINTER(GeodeRayHitC),
        ctypes.c_size_t,
        ctypes.POINTER(GeodeTileCertStatsC),
    ]
    lib.rust_geode_merit_ray_scan.restype = ctypes.c_size_t

    lib.rust_helpc_nibble_geode_tile_bound.argtypes = [
        ctypes.c_uint64,
        ctypes.c_uint64,
        ctypes.c_uint64,
        ctypes.c_uint64,
        ctypes.c_uint64,
        ctypes.POINTER(ctypes.c_uint64),
        ctypes.POINTER(HelpcTileCertOutC),
    ]
    lib.rust_helpc_nibble_geode_tile_bound.restype = ctypes.c_uint32

    lib.rust_quotient_ray_ck_floor.argtypes = [
        ctypes.c_uint64,
        ctypes.c_uint64,
        ctypes.c_uint32,
        ctypes.c_uint64,
        ctypes.POINTER(ctypes.c_uint64),
    ]
    lib.rust_quotient_ray_ck_floor.restype = ctypes.c_uint32

    lib.rust_geode_merit_l2void_scan.argtypes = [
        ctypes.POINTER(ctypes.c_uint64),
        ctypes.POINTER(ctypes.c_uint64),
        ctypes.c_size_t,
        ctypes.c_uint64,
        ctypes.c_uint64,
        ctypes.c_int64,
        ctypes.c_int64,
        ctypes.POINTER(ctypes.c_int64),
        ctypes.c_size_t,
        ctypes.c_uint32,
        ctypes.c_uint32,
        ctypes.c_uint32,
        ctypes.c_uint32,
        ctypes.c_uint32,
        ctypes.POINTER(L2VoidHitC),
        ctypes.c_size_t,
        ctypes.POINTER(L2VoidScanStatsC),
    ]
    lib.rust_geode_merit_l2void_scan.restype = ctypes.c_size_t

    lib.rust_mod_inv_multi.argtypes = [
        ctypes.POINTER(ctypes.c_uint64),
        ctypes.POINTER(ctypes.c_uint64),
        ctypes.c_size_t,
        ctypes.POINTER(ctypes.c_uint64),
    ]
    lib.rust_mod_inv_multi.restype = ctypes.c_uint32

    lib.rust_factor_split_u256.argtypes = [
        ctypes.POINTER(ctypes.c_uint64),
        ctypes.c_size_t,
        ctypes.c_uint64,
        ctypes.POINTER(ctypes.c_uint64),
    ]
    lib.rust_factor_split_u256.restype = ctypes.c_uint32
    return lib


def int_to_limbs(n: int, n_limbs: int) -> ctypes.Array:
    arr = (ctypes.c_uint64 * n_limbs)()
    v = n
    for i in range(n_limbs):
        arr[i] = v & 0xFFFFFFFFFFFFFFFF
        v >>= 64
    if v != 0:
        raise OverflowError(f"Integer exceeds {n_limbs * 64} bits")
    return arr


def limbs_to_int(arr: ctypes.Array, n_limbs: int) -> int:
    v = 0
    for i in range(n_limbs - 1, -1, -1):
        v = (v << 64) | int(arr[i])
    return v


def call_rust_l2void(
    lib: ctypes.CDLL,
    r0: int,
    M_crt: int,
    left_off: int,
    right_off: int,
    unsealed_offs: Sequence[int],
    k_start: int,
    k_count: int,
    max_surv: int,
    walk_max: int,
    sieve_p_max: int,
    num_threads: int,
    scan_mode: int,
    max_hits: int = 8192,
) -> Tuple[List[Dict[str, int]], Dict[str, int], int]:
    """Invoke v3.1 rust_geode_merit_l2void_scan; returns (hits_asc_k, stats_dict, elapsed_ns)."""
    max_bits = max(r0.bit_length(), M_crt.bit_length() + k_start.bit_length() + k_count.bit_length() + 4)
    n_limbs = max(2, min(28, (max_bits + 63) // 64))
    bx = int_to_limbs(r0, n_limbs)
    sm = int_to_limbs(M_crt, n_limbs)
    uns_arr = (ctypes.c_int64 * max(1, len(unsealed_offs)))(*(unsealed_offs if unsealed_offs else [0]))
    hbuf = (L2VoidHitC * max_hits)()
    st = L2VoidScanStatsC()
    t0 = time.perf_counter_ns()
    n_found = lib.rust_geode_merit_l2void_scan(
        bx,
        sm,
        n_limbs,
        k_start,
        k_count,
        left_off,
        right_off,
        uns_arr,
        len(unsealed_offs),
        max_surv,
        walk_max,
        sieve_p_max,
        num_threads,
        scan_mode,
        hbuf,
        max_hits,
        ctypes.byref(st),
    )
    dt_ns = time.perf_counter_ns() - t0
    OP_RECEIPTS["rust_l2void_scan_calls"] += 1

    hits: List[Dict[str, int]] = []
    prev_k = -1
    for i in range(n_found):
        h = hbuf[i]
        tk = int(h.trial_k)
        assert tk > prev_k, "L2Void output MUST be strictly ascending in k!"
        prev_k = tk
        hits.append({
            "trial_k": tk,
            "actual_left_off": int(h.actual_left_off),
            "actual_right_off": int(h.actual_right_off),
            "realized_delta": int(h.realized_delta),
            "interior_primes_found": int(h.interior_primes_found),
            "clean_corridor": int(h.clean_corridor),
            "outward_spilled": int(h.outward_spilled),
            "l2_interior_survivors": int(h.l2_interior_survivors),
        })
    stats = {f[0]: int(getattr(st, f[0])) for f in L2VoidScanStatsC._fields_}
    assert stats["geode_violations"] == 0
    assert stats["g1_g3_lb"] <= stats["total_left_exact"]
    assert stats["g1_g5_lb"] <= stats["total_left_exact"]
    assert stats["g1_g7_lb"] <= stats["total_left_exact"]
    assert stats["g1_g6_ub"] >= stats["total_left_exact"]
    assert stats["g2_p5_2d_lb"] <= stats["total_dual_exact"]
    return hits, stats, dt_ns


# =============================================================================
# 5. Pure-* Strong PRP + Bezout-Verified Recursive Pocklington Primality Trees
# =============================================================================

PRP_BASES_PURE: Tuple[int, ...] = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)


def is_strong_prp_pure_mul(n: int) -> bool:
    """Multi-base Miller-Rabin strong PRP using strictly pure `*` mod_pow_pure_mul."""
    if n < 2:
        return False
    for p in PRP_BASES_PURE:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in PRP_BASES_PURE:
        if a >= n:
            continue
        x = mod_pow_pure_mul(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def rust_bezout_mod_inv(lib: ctypes.CDLL, a: int, m: int) -> Optional[int]:
    """Compute u = a^{-1} mod m in Rust and INDEPENDENTLY verify `(u * a) % m == 1` in Python!"""
    assert 0 < a < m and (m & 1) == 1
    n_limbs = max(1, (m.bit_length() + 63) // 64)
    if n_limbs > 28:
        return None
    out = (ctypes.c_uint64 * n_limbs)()
    ok = lib.rust_mod_inv_multi(int_to_limbs(a, n_limbs), int_to_limbs(m, n_limbs), n_limbs, out)
    if ok != 1:
        return None
    u = limbs_to_int(out, n_limbs)
    if not (1 <= u < m and (u * a) % m == 1):
        return None
    v = (u * a - 1) // m
    assert u * a - v * m == 1
    OP_RECEIPTS["pocklington_bezout_verifications"] += 1
    return u


def rust_factor_partial_for_pocklington(
    lib: ctypes.CDLL, n: int, target_p: int, prime_bank: Sequence[int], max_iters: int = 1800000
) -> Tuple[Dict[int, int], int, int]:
    """Factor n = p - 1 down to F * F > target_p using bank trial division + Rust u256 Rho/p-1."""
    bank_sq = prime_bank[-1] * prime_bank[-1]
    facs: Dict[int, int] = {}
    rem = n
    for p in prime_bank:
        if p * p > rem:
            break
        if rem % p == 0:
            e = 0
            while rem % p == 0:
                rem //= p
                e += 1
            facs[p] = facs.get(p, 0) + e
    f_val = 1
    for p, e in facs.items():
        f_val *= int_pow(p, e)

    queue: List[int] = [rem] if rem > 1 else []
    while queue and f_val * f_val <= target_p:
        cur = queue.pop()
        if cur <= 1:
            continue
        if cur <= bank_sq:
            # Already coprime to all primes <= prime_bank[-1], so strictly prime!
            facs[cur] = facs.get(cur, 0) + 1
            f_val *= cur
            continue
        if is_strong_prp_pure_mul(cur):
            facs[cur] = facs.get(cur, 0) + 1
            f_val *= cur
            continue
        n_limbs = max(1, (cur.bit_length() + 63) // 64)
        if n_limbs > 4:
            continue
        out_f = (ctypes.c_uint64 * n_limbs)()
        ok = lib.rust_factor_split_u256(int_to_limbs(cur, n_limbs), n_limbs, max_iters, out_f)
        if ok == 1:
            d = limbs_to_int(out_f, n_limbs)
            if 1 < d < cur and cur % d == 0:
                queue.append(cur // d)
                queue.append(d)
    assert n % f_val == 0
    return facs, f_val, n // f_val


def build_pocklington_bezout_cert(
    lib: ctypes.CDLL,
    p: int,
    prime_bank: Sequence[int],
    depth: int = 0,
    memo: Optional[Dict[int, Optional[Dict[str, Any]]]] = None,
) -> Optional[Dict[str, Any]]:
    """Build AND independently verify a complete recursive `n - 1` Pocklington primality
    certificate tree (`F^2 > p`) with Rust Bezout inverse witnesses `(u * x) % p == 1`!
    """
    if memo is None:
        memo = {}
    if p in memo:
        return memo[p]
    if p < 2:
        memo[p] = None
        return None
    bank_sq = prime_bank[-1] * prime_bank[-1]
    if p <= bank_sq:
        for q in prime_bank:
            if q * q > p:
                break
            if p % q == 0:
                memo[p] = None
                return None
        cert_base: Dict[str, Any] = {
            "p_str": str(p),
            "p_digits": len(str(p)),
            "depth": depth,
            "cert_kind": "BASE_SQUARE_CUTOFF_FULL_PREFIX_BANK",
            "bank_max_prime": prime_bank[-1],
            "verified": True,
        }
        memo[p] = cert_base
        return cert_base

    if not is_strong_prp_pure_mul(p):
        memo[p] = None
        return None

    facs, f_val, r_val = rust_factor_partial_for_pocklington(lib, p - 1, p, prime_bank)
    if f_val * f_val <= p:
        memo[p] = None
        return None

    # Recompute product of prime powers independently to prevent any mismatch
    f_recheck = 1
    for q, e in facs.items():
        f_recheck *= int_pow(q, e)
    assert f_recheck == f_val and f_val * r_val == p - 1 and f_val * f_val > p

    prime_witnesses: List[Dict[str, Any]] = []
    for q in sorted(facs.keys()):
        q_cert = build_pocklington_bezout_cert(lib, q, prime_bank, depth + 1, memo)
        if q_cert is None:
            memo[p] = None
            return None
        exp_q = (p - 1) // q
        chosen_wit: Optional[Dict[str, Any]] = None
        for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53):
            if a >= p:
                continue
            if mod_pow_pure_mul(a, p - 1, p) != 1:
                memo[p] = None
                return None
            x_val = (mod_pow_pure_mul(a, exp_q, p) - 1) % p
            if x_val == 0:
                continue
            u_val = rust_bezout_mod_inv(lib, x_val, p)
            if u_val is not None:
                v_val = (u_val * x_val - 1) // p
                assert u_val * x_val - v_val * p == 1
                chosen_wit = {
                    "q_str": str(q),
                    "exp": facs[q],
                    "witness_a": a,
                    "a_pow_pm1_mod_p": 1,
                    "x_mod_p_str": str(x_val),
                    "bezout_u_str": str(u_val),
                    "bezout_identity_u_times_x_mod_p": (u_val * x_val) % p,
                    "q_cert": q_cert,
                }
                break
        if chosen_wit is None:
            memo[p] = None
            return None
        prime_witnesses.append(chosen_wit)

    cert_rec: Dict[str, Any] = {
        "p_str": str(p),
        "p_digits": len(str(p)),
        "p_bits": p.bit_length(),
        "depth": depth,
        "cert_kind": "POCKLINGTON_N_MINUS_1_BEZOUT",
        "F_str": str(f_val),
        "R_str": str(r_val),
        "F_times_R_equals_p_minus_1": (f_val * r_val == p - 1),
        "F_sq_gt_p": (f_val * f_val > p),
        "prime_factor_witnesses": prime_witnesses,
        "verified": True,
    }
    memo[p] = cert_rec
    return cert_rec


def verify_pocklington_bezout_tree_standalone(
    cert: Dict[str, Any], prime_bank: Sequence[int]
) -> bool:
    """Independent zero-gcd, zero-pow standalone verifier for a serialized Pocklington JSON tree."""
    p = int(cert["p_str"])
    bank_sq = prime_bank[-1] * prime_bank[-1]
    if cert["cert_kind"] == "BASE_SQUARE_CUTOFF_FULL_PREFIX_BANK":
        if p < 2 or p > bank_sq:
            return False
        for q in prime_bank:
            if q * q > p:
                break
            if p % q == 0:
                return False
        return True
    f_val = int(cert["F_str"])
    r_val = int(cert["R_str"])
    if f_val * r_val != p - 1 or f_val * f_val <= p:
        return False
    f_prod = 1
    for w in cert["prime_factor_witnesses"]:
        q = int(w["q_str"])
        e = int(w["exp"])
        a = int(w["witness_a"])
        x_val = int(w["x_mod_p_str"])
        u_val = int(w["bezout_u_str"])
        if not verify_pocklington_bezout_tree_standalone(w["q_cert"], prime_bank):
            return False
        if mod_pow_pure_mul(a, p - 1, p) != 1:
            return False
        if (mod_pow_pure_mul(a, (p - 1) // q, p) - 1) % p != x_val:
            return False
        if not (1 <= u_val < p and (u_val * x_val) % p == 1):
            return False
        f_prod *= int_pow(q, e)
    return f_prod == f_val


def certify_all_interior_odd_composites(
    p_left: int,
    p_right: int,
    locked_primes: Sequence[int],
    small_primes: Sequence[int],
) -> Dict[str, Any]:
    """100% deterministically prove EVERY odd integer strictly between p_left and p_right
    is composite via either explicit divisor d | m (1 < d < m) or Fermat Little Theorem
    contrapositive witness a^(m-1) mod m != 1! ZERO unverified interior integers allowed.
    """
    assert p_right > p_left and ((p_right - p_left) & 1) == 0
    total_odd = (p_right - p_left) // 2 - 1
    by_mcrt_divisor = 0
    by_small_divisor = 0
    by_fermat_witness = 0
    uncertified = 0
    sample_witnesses: List[Dict[str, Any]] = []

    locked_set = set(locked_primes)
    extra_small = [q for q in small_primes if q not in locked_set and q <= 10000]

    for off in range(2, p_right - p_left, 2):
        m = p_left + off
        found_div = 0
        for q in locked_primes:
            if m % q == 0 and 1 < q < m:
                found_div = q
                by_mcrt_divisor += 1
                break
        if found_div == 0:
            for q in extra_small:
                if m % q == 0 and 1 < q < m:
                    found_div = q
                    by_small_divisor += 1
                    break
        if found_div > 0:
            OP_RECEIPTS["interior_composite_proofs"] += 1
            if len(sample_witnesses) < 6:
                sample_witnesses.append({"offset_from_p_left": off, "kind": "EXPLICIT_DIVISOR", "divisor": found_div})
            continue
        # Deterministic Fermat Little Theorem contrapositive proof of compositeness!
        fermat_base = 0
        for a in (2, 3, 5, 7, 11, 13):
            if mod_pow_pure_mul(a, m - 1, m) != 1:
                fermat_base = a
                break
        if fermat_base > 0:
            by_fermat_witness += 1
            OP_RECEIPTS["interior_composite_proofs"] += 1
            if len(sample_witnesses) < 6:
                sample_witnesses.append({"offset_from_p_left": off, "kind": "FERMAT_CONTRAPOSITIVE", "base_a": fermat_base})
        else:
            uncertified += 1

    assert uncertified == 0 and (by_mcrt_divisor + by_small_divisor + by_fermat_witness == total_odd)
    return {
        "total_interior_odd_integers": total_odd,
        "proved_composite_by_Mcrt_divisor": by_mcrt_divisor,
        "proved_composite_by_small_prime_divisor": by_small_divisor,
        "proved_composite_by_fermat_contrapositive": by_fermat_witness,
        "uncertified_interior_count": uncertified,
        "all_interior_deterministically_composite": (uncertified == 0),
        "sample_interior_witnesses": sample_witnesses,
    }


# =============================================================================
# 6. Bench 1 (248d Parity & Backward ABI) + Bench 2 (L2-Void Sweeps) + Bench 5 (Certs)
# =============================================================================


def run_section3_bench1_parity_and_abi(
    lib: ctypes.CDLL,
    prime_bank: Sequence[int],
    r0_arch: int,
    M_arch: int,
    L_arch: int,
    R_arch: int,
    uns_arch: Sequence[int],
    locked_arch: Set[int],
    proto_bench: Dict[str, Any],
) -> Dict[str, Any]:
    """Section 3: 100% parity on archived 248d p53_D2500 (5k & 50k), backward ABI verification
    on rust_geode_merit_ray_scan / rust_helpc_nibble_geode_tile_bound / rust_quotient_ray_ck_floor,
    and v3.1 L2-void ablation on p53_D2500. Live timings print ONLY to stdout!
    """
    aux_wide = [p for p in build_prime_bank_pure_addition(40000) if p not in locked_arch]
    n_limbs = max(2, min(28, (M_arch.bit_length() + 24 + 63) // 64))
    bx = int_to_limbs(r0_arch, n_limbs)
    sm = int_to_limbs(M_arch, n_limbs)
    uns32 = (ctypes.c_int32 * max(1, len(uns_arch)))(*(uns_arch if uns_arch else [0]))
    aux32 = (ctypes.c_uint32 * max(1, len(aux_wide)))(*(aux_wide if aux_wide else [0]))

    # 3a. Backward-ABI rust_geode_merit_ray_scan: 5k (1T) and 50k (8T)
    hbuf_5k = (GeodeRayHitC * 64)()
    st_5k = GeodeTileCertStatsC()
    t0 = time.perf_counter_ns()
    nf_5k = lib.rust_geode_merit_ray_scan(
        bx, sm, n_limbs, 1, 5000, L_arch, R_arch, uns32, len(uns_arch), aux32, len(aux_wide),
        1, 0, hbuf_5k, 64, ctypes.byref(st_5k),
    )
    dt_5k_1t_ns = time.perf_counter_ns() - t0
    OP_RECEIPTS["rust_abi_parity_calls"] += 1
    ks_5k_abi = sorted(int(hbuf_5k[i].trial_k) for i in range(nf_5k))

    hbuf_50k = (GeodeRayHitC * 64)()
    st_50k = GeodeTileCertStatsC()
    t0 = time.perf_counter_ns()
    nf_50k = lib.rust_geode_merit_ray_scan(
        bx, sm, n_limbs, 1, 50000, L_arch, R_arch, uns32, len(uns_arch), aux32, len(aux_wide),
        RUST_WORKERS, 0, hbuf_50k, 64, ctypes.byref(st_50k),
    )
    dt_50k_8t_ns = time.perf_counter_ns() - t0
    OP_RECEIPTS["rust_abi_parity_calls"] += 1
    ks_50k_abi = sorted(int(hbuf_50k[i].trial_k) for i in range(nf_50k))

    # 3b. New v3.1 rust_geode_merit_l2void_scan on p53_D2500: 5k (1T vs 8T), 50k (8T), and L2 ablation
    hits_l2_5k_1t, st_l2_5k_1t, dt_l2_5k_1t_ns = call_rust_l2void(
        lib, r0_arch, M_arch, -L_arch, R_arch, uns_arch, 1, 5000, 999, 0, 40000, 1, 0, 64
    )
    hits_l2_5k_8t, st_l2_5k_8t, dt_l2_5k_8t_ns = call_rust_l2void(
        lib, r0_arch, M_arch, -L_arch, R_arch, uns_arch, 1, 5000, 999, 0, 40000, RUST_WORKERS, 0, 64
    )
    hits_l2_50k_8t, st_l2_50k_8t, dt_l2_50k_8t_ns = call_rust_l2void(
        lib, r0_arch, M_arch, -L_arch, R_arch, uns_arch, 1, 50000, 999, 0, 40000, RUST_WORKERS, 0, 64
    )
    hits_l2_50k_strict, st_l2_50k_strict, dt_l2_50k_strict_ns = call_rust_l2void(
        lib, r0_arch, M_arch, -L_arch, R_arch, uns_arch, 1, 50000, 10, 0, 40000, RUST_WORKERS, 0, 64
    )

    ks_l2_5k_1t = [h["trial_k"] for h in hits_l2_5k_1t]
    ks_l2_5k_8t = [h["trial_k"] for h in hits_l2_5k_8t]
    ks_l2_50k_8t = [h["trial_k"] for h in hits_l2_50k_8t]

    assert ks_5k_abi == [624, 2471] == ks_l2_5k_1t == ks_l2_5k_8t
    assert st_l2_5k_1t == st_l2_5k_8t and hits_l2_5k_1t == hits_l2_5k_8t
    assert len(ks_50k_abi) == 13 and ks_50k_abi == ks_l2_50k_8t
    assert int(st_5k.geode_violations) == 0 and int(st_50k.geode_violations) == 0

    # 3c. Backward-ABI HELPc 4-bit nibble 2880 B + v21.5 10/10 c_k(a) parity
    floors_dt = (ctypes.c_uint64 * 601)()
    cert_dt = HelpcTileCertOutC()
    t0 = time.perf_counter_ns()
    ok_helpc = lib.rust_helpc_nibble_geode_tile_bound(1000000, 19, 64, 32, 600, floors_dt, ctypes.byref(cert_dt))
    dt_helpc_ns = time.perf_counter_ns() - t0
    OP_RECEIPTS["rust_abi_parity_calls"] += 1
    assert ok_helpc == 1 and int(cert_dt.violations) == 0
    assert int(cert_dt.nibble_bytes_per_wave) == 2880
    assert int(cert_dt.exact_primes_in_range) == 78492
    assert int(cert_dt.g7_lb) == 78492 and int(cert_dt.g6_ub) == 78492
    assert int(cert_dt.g_m1_d6_lb) == 93285 and int(cert_dt.g_m2_d7_lb) == 4260

    expected_ck10 = (
        (13, 256, 1, 540, 115963),
        (13, 256, 2, 540, 208259),
        (13, 256, 4, 540, 614687),
        (13, 256, 8, 540, 2641241),
        (13, 256, 16, 540, 7687681),
        (17, 64, 1, 540, 1255817),
        (17, 64, 2, 540, 2576647),
        (17, 64, 4, 540, 6234103),
        (17, 64, 8, 540, 25722049),
        (17, 64, 16, 540, 32672641),
    )
    floors_ck = (ctypes.c_uint64 * 1855)()
    ck_rows: List[Dict[str, Any]] = []
    t0 = time.perf_counter_ns()
    for pm, wm, kb, g_t, exp_v in expected_ck10:
        ok_ck = lib.rust_quotient_ray_ck_floor(pm, wm, kb, 1854, floors_ck)
        OP_RECEIPTS["rust_abi_parity_calls"] += 1
        got_v = int(floors_ck[g_t])
        assert ok_ck == 1 and got_v == exp_v
        ck_rows.append({"primorial_p": pm, "waves_M": wm, "k_max": kb, "g": g_t, "expected": exp_v, "got": got_v, "match": True})
    dt_ck10_ns = time.perf_counter_ns() - t0

    # Print live wall-clock timings strictly to stdout (ZERO timings in JSON!)
    # Legacy 08 archived baseline: 14.92917 s (14,929,170,000 ns) for 5k (1T) -> 149.2917 s extrap for 50k
    legacy_5k_ns = 14929170000
    legacy_50k_ns = 149291700000
    spd_abi_1t = fp_fmt(FractionPair(legacy_5k_ns, max(1, dt_5k_1t_ns)), 2)
    spd_l2_1t = fp_fmt(FractionPair(legacy_5k_ns, max(1, dt_l2_5k_1t_ns)), 2)
    spd_abi_50k = fp_fmt(FractionPair(legacy_50k_ns, max(1, dt_50k_8t_ns)), 2)
    spd_l2_50k = fp_fmt(FractionPair(legacy_50k_ns, max(1, dt_l2_50k_8t_ns)), 2)
    spd_l2_strict = fp_fmt(FractionPair(legacy_50k_ns, max(1, dt_l2_50k_strict_ns)), 2)
    print(
        f"[BENCH_TIMING] Bench1_p53_5k_ABI_1T: {fmt_ns_sec(dt_5k_1t_ns)}s (speedup vs legacy_08 14.929s: {spd_abi_1t}x) | hits={ks_5k_abi}",
        flush=True,
    )
    print(
        f"[BENCH_TIMING] Bench1_p53_5k_L2Void_1T: {fmt_ns_sec(dt_l2_5k_1t_ns)}s (speedup vs legacy_08: {spd_l2_1t}x) | 8T={fmt_ns_sec(dt_l2_5k_8t_ns)}s",
        flush=True,
    )
    print(
        f"[BENCH_TIMING] Bench1_p53_50k_ABI_8T: {fmt_ns_sec(dt_50k_8t_ns)}s ({spd_abi_50k}x vs legacy 1T) | L2Void_8T={fmt_ns_sec(dt_l2_50k_8t_ns)}s ({spd_l2_50k}x) | L2Strict_8T={fmt_ns_sec(dt_l2_50k_strict_ns)}s ({spd_l2_strict}x)",
        flush=True,
    )
    print(
        f"[BENCH_TIMING] Bench3_HELPc_2880B: {fmt_ns_sec(dt_helpc_ns)}s | Bench4_CK10_v31_parallel: {fmt_ns_sec(dt_ck10_ns)}s",
        flush=True,
    )

    prp_saved_50k = st_l2_50k_8t["prp_calls_invoked"] - st_l2_50k_strict["prp_calls_invoked"]
    return {
        "archived_legacy_static_baseline": {
            "source_file": "geode_helpc_prototype_benchmark.json",
            "legacy_08_5k_1t_sec_str": "14.92917",
            "prototype_v30_5k_rust_1t_sec_str": "0.69641",
            "prototype_v30_50k_rust_8t_sec_str": "2.34384",
            "archived_5k_hits_ks": proto_bench["bench1_archived_248d_parity"]["hits_5k_ks"],
            "archived_50k_hits_count": proto_bench["bench1_archived_248d_parity"]["hits_50k_count"],
        },
        "p53_5k_parity": {
            "abi_hits_ks": ks_5k_abi,
            "l2void_1t_hits_ks": ks_l2_5k_1t,
            "l2void_8t_hits_ks": ks_l2_5k_8t,
            "parity_exact": (ks_5k_abi == [624, 2471] == ks_l2_5k_1t == ks_l2_5k_8t),
            "thread_determinism_1t_eq_8t": (st_l2_5k_1t == st_l2_5k_8t and hits_l2_5k_1t == hits_l2_5k_8t),
            "l2void_stats": st_l2_5k_1t,
        },
        "p53_50k_parity_and_l2_ablation": {
            "abi_50k_hits_ks": ks_50k_abi,
            "l2void_50k_hits_ks": ks_l2_50k_8t,
            "all_13_hits_exact": (len(ks_50k_abi) == 13 and ks_50k_abi == ks_l2_50k_8t),
            "unfiltered_prp_calls": st_l2_50k_8t["prp_calls_invoked"],
            "strict_max_surv_10_prp_calls": st_l2_50k_strict["prp_calls_invoked"],
            "strict_prp_calls_saved": prp_saved_50k,
            "strict_prp_reduction_pct": fp_pct_fmt(
                FractionPair(prp_saved_50k, max(1, st_l2_50k_8t["prp_calls_invoked"])), 4
            ),
            "strict_l2_void_eliminated_of_stage1_surv": st_l2_50k_strict["l2_void_eliminated"],
            "strict_l2_void_elim_pct_of_stage1_surv": fp_pct_fmt(
                FractionPair(st_l2_50k_strict["l2_void_eliminated"], max(1, st_l2_50k_strict["total_dual_exact"])), 4
            ),
        },
        "backward_abi_helpc_2880B": {
            "nibble_bytes_per_wave": int(cert_dt.nibble_bytes_per_wave),
            "total_rough": int(cert_dt.total_rough),
            "exact_primes_gt13": int(cert_dt.exact_primes_in_range),
            "g3_lb": int(cert_dt.g3_lb),
            "g5_lb": int(cert_dt.g5_lb),
            "g6_ub": int(cert_dt.g6_ub),
            "g7_lb": int(cert_dt.g7_lb),
            "g_m1_d6_lb": int(cert_dt.g_m1_d6_lb),
            "exact_1strike_slots": int(cert_dt.exact_1strike_slots),
            "g_m2_d7_lb": int(cert_dt.g_m2_d7_lb),
            "exact_2strike_slots": int(cert_dt.exact_2strike_slots),
            "floor_g114_dt": int(floors_dt[114]),
            "violations": int(cert_dt.violations),
        },
        "backward_abi_ck10_v21_5": {
            "all_10_exact": all(r["match"] for r in ck_rows),
            "landmarks": ck_rows,
        },
    }


def _summarize_sweep(
    name: str,
    corridor: Dict[str, Any],
    left_off: int,
    right_off: int,
    unsealed_used: Sequence[int],
    k_count: int,
    max_surv: int,
    hits: List[Dict[str, int]],
    stats: Dict[str, int],
    dt_ns: int,
) -> Dict[str, Any]:
    l2_elim_fp = FractionPair(stats["l2_void_eliminated"], max(1, stats["trials_swept"]))
    l1_elim_fp = FractionPair(stats["l1_endpoint_eliminated"], max(1, stats["trials_swept"]))
    top_hits_raw = sorted(hits, key=lambda h: (-h["realized_delta"], h["trial_k"]))[:5]
    top_hits_fmt: List[Dict[str, Any]] = []
    for h in top_hits_raw:
        p_l = corridor["r0"] + h["trial_k"] * corridor["M_crt"] + h["actual_left_off"]
        mp = merit_rational_pincer(h["realized_delta"], p_l)
        top_hits_fmt.append({
            "trial_k": h["trial_k"],
            "actual_left_off": h["actual_left_off"],
            "actual_right_off": h["actual_right_off"],
            "realized_delta": h["realized_delta"],
            "interior_primes_in_nominal": h["interior_primes_found"],
            "clean_nominal_corridor": bool(h["clean_corridor"]),
            "outward_spilled": bool(h["outward_spilled"]),
            "l2_interior_survivors": h["l2_interior_survivors"],
            "p_left_digits": len(str(p_l)),
            "merit_pincer": mp,
        })

    print(
        f"[BENCH_TIMING] Bench2_{name}: {k_count:,} trials in {fmt_ns_sec(dt_ns)}s "
        f"({fmt_rate_per_sec(k_count, dt_ns)} trials/sec) | L2_elim={fp_pct_fmt(l2_elim_fp, 2)}% | "
        f"prp={stats['prp_calls_invoked']:,} | clean_nominal={stats['clean_corridor_hits']} | "
        f"outward={stats['outward_walk_hits']} | top_delta={top_hits_fmt[0]['realized_delta'] if top_hits_fmt else 0}",
        flush=True,
    )
    return {
        "sweep_name": name,
        "corridor_delta": corridor["delta"],
        "montgomery_limbs": corridor["M_limbs_at_k1M"],
        "M_crt_digits": corridor["M_crt_digits"],
        "nominal_window": [left_off, right_off],
        "unsealed_offsets_sieved": len(unsealed_used),
        "max_interior_survivors_for_spill": max_surv,
        "sieve_p_max": SIEVE_P_MAX_L2,
        "outward_walk_max": OUTWARD_WALK_MAX,
        "trials_swept": stats["trials_swept"],
        "l1_endpoint_eliminated": stats["l1_endpoint_eliminated"],
        "l1_endpoint_elim_pct": fp_pct_fmt(l1_elim_fp, 4),
        "l2_void_eliminated": stats["l2_void_eliminated"],
        "l2_void_elim_pct": fp_pct_fmt(l2_elim_fp, 4),
        "l2_void_elim_gt_99pct": fp_gt(l2_elim_fp, FractionPair(99, 100)),
        "prp_calls_invoked": stats["prp_calls_invoked"],
        "hits_returned": len(hits),
        "clean_corridor_hits": stats["clean_corridor_hits"],
        "outward_walk_hits": stats["outward_walk_hits"],
        "min_l2_interior_survivors": stats["min_l2_interior_survivors"],
        "max_l2_interior_survivors": stats["max_l2_interior_survivors"],
        "geode_certificate_all_trials": {
            "total_left_exact": stats["total_left_exact"],
            "total_dual_exact": stats["total_dual_exact"],
            "g1_g3_lb": stats["g1_g3_lb"],
            "g1_g5_lb": stats["g1_g5_lb"],
            "g1_g6_ub": stats["g1_g6_ub"],
            "g1_g7_lb": stats["g1_g7_lb"],
            "g2_p5_2d_lb_using_G5_bonf": stats["g2_p5_2d_lb"],
            "geode_violations": stats["geode_violations"],
        },
        "top_5_clean_consecutive_gaps": top_hits_fmt,
    }


def run_section4_bench2_l2void_sweeps(
    lib: ctypes.CDLL,
    corridors: Dict[str, Dict[str, Any]],
    proto_bench: Dict[str, Any],
) -> Tuple[Dict[str, Any], List[Tuple[str, Dict[str, Any], Dict[str, int]]]]:
    """Section 4: >=1,000,000-trial L2-strip sweeps on D=2502 (L=3) and 500,000-trial
    sweeps on D=3002 & D=3600 (L=4), plus 1T==8T determinism check & v3.0 comparison.
    """
    c2502 = corridors["D2502"]
    c3002 = corridors["D3002"]
    c3600 = corridors["D3600"]

    # 4a. Determinism gate: 1T vs 8T on D=2502 (k=1..50000)
    h_det_1t, s_det_1t, _ = call_rust_l2void(
        lib, c2502["r0"], c2502["M_crt"], c2502["left_off"], c2502["right_off"],
        c2502["unsealed_offsets"], 1, 50000, 96, OUTWARD_WALK_MAX, SIEVE_P_MAX_L2, 1, 1, 2048,
    )
    h_det_8t, s_det_8t, _ = call_rust_l2void(
        lib, c2502["r0"], c2502["M_crt"], c2502["left_off"], c2502["right_off"],
        c2502["unsealed_offsets"], 1, 50000, 96, OUTWARD_WALK_MAX, SIEVE_P_MAX_L2, RUST_WORKERS, 1, 2048,
    )
    det_1t_eq_8t = (h_det_1t == h_det_8t) and (s_det_1t == s_det_8t)
    assert det_1t_eq_8t

    # 4b. Sweep 1: D=2502 Full Corridor (1,000,000 trials, L=3, all 245 unsealed offsets)
    h_2502_full, s_2502_full, dt_2502_full = call_rust_l2void(
        lib, c2502["r0"], c2502["M_crt"], c2502["left_off"], c2502["right_off"],
        c2502["unsealed_offsets"], 1, 1000000, 95, OUTWARD_WALK_MAX, SIEVE_P_MAX_L2, RUST_WORKERS, 1, 8192,
    )
    sum_2502_full = _summarize_sweep(
        "D2502_full_1M", c2502, c2502["left_off"], c2502["right_off"],
        c2502["unsealed_offsets"], 1000000, 95, h_2502_full, s_2502_full, dt_2502_full,
    )

    # 4c. Sweep 2: D=2502 Inner Core [-293, +293] + Outward Prime Walk (2,000,000 trials, L=3)
    core_uns_2502 = [u for u in c2502["unsealed_offsets"] if -293 < u < 293]
    h_2502_core, s_2502_core, dt_2502_core = call_rust_l2void(
        lib, c2502["r0"], c2502["M_crt"], -293, 293,
        core_uns_2502, 1, 2000000, 17, OUTWARD_WALK_MAX, SIEVE_P_MAX_L2, RUST_WORKERS, 1, 8192,
    )
    sum_2502_core = _summarize_sweep(
        "D2502_core_2M_outward", c2502, -293, 293,
        core_uns_2502, 2000000, 17, h_2502_core, s_2502_core, dt_2502_core,
    )

    # 4d. Sweep 3: D=3002 Full Corridor (500,000 trials, L=4, all 277 unsealed offsets)
    h_3002_full, s_3002_full, dt_3002_full = call_rust_l2void(
        lib, c3002["r0"], c3002["M_crt"], c3002["left_off"], c3002["right_off"],
        c3002["unsealed_offsets"], 1, 500000, 110, OUTWARD_WALK_MAX, SIEVE_P_MAX_L2, RUST_WORKERS, 1, 4096,
    )
    sum_3002_full = _summarize_sweep(
        "D3002_full_500k", c3002, c3002["left_off"], c3002["right_off"],
        c3002["unsealed_offsets"], 500000, 110, h_3002_full, s_3002_full, dt_3002_full,
    )

    # 4e. Sweep 4: D=3600 Full Corridor (500,000 trials, L=4, all 311 unsealed offsets)
    h_3600_full, s_3600_full, dt_3600_full = call_rust_l2void(
        lib, c3600["r0"], c3600["M_crt"], c3600["left_off"], c3600["right_off"],
        c3600["unsealed_offsets"], 1, 500000, 128, OUTWARD_WALK_MAX, SIEVE_P_MAX_L2, RUST_WORKERS, 1, 4096,
    )
    sum_3600_full = _summarize_sweep(
        "D3600_full_500k", c3600, c3600["left_off"], c3600["right_off"],
        c3600["unsealed_offsets"], 500000, 128, h_3600_full, s_3600_full, dt_3600_full,
    )

    # Exact deterministic comparison vs prototype v3.0 (from geode_helpc_prototype_benchmark.json)
    # Also run v3.0 rust_geode_merit_ray_scan on 1M trials of D=2502 to get exact v3.0 PRP count deterministically!
    locked_2502 = set(c2502["all_locked_primes"])
    aux_2502 = [p for p in build_prime_bank_pure_addition(50000) if p not in locked_2502]
    n_limbs_2502 = max(2, (c2502["M_crt"].bit_length() + 28 + 63) // 64)
    bx_2502 = int_to_limbs(c2502["r0"], n_limbs_2502)
    sm_2502 = int_to_limbs(c2502["M_crt"], n_limbs_2502)
    uns32_2502 = (ctypes.c_int32 * len(c2502["unsealed_offsets"]))(*c2502["unsealed_offsets"])
    aux32_2502 = (ctypes.c_uint32 * len(aux_2502))(*aux_2502)
    hbuf_v30 = (GeodeRayHitC * 64)()
    st_v30 = GeodeTileCertStatsC()
    t0 = time.perf_counter_ns()
    lib.rust_geode_merit_ray_scan(
        bx_2502, sm_2502, n_limbs_2502, 1, 1000000, c2502["L"], c2502["R"],
        uns32_2502, len(c2502["unsealed_offsets"]), aux32_2502, len(aux_2502),
        RUST_WORKERS, 0, hbuf_v30, 64, ctypes.byref(st_v30),
    )
    dt_v30_1m_ns = time.perf_counter_ns() - t0
    OP_RECEIPTS["rust_abi_parity_calls"] += 1
    v30_prp_total = int(st_v30.prp_calls_left) + int(st_v30.prp_calls_right) + int(st_v30.prp_calls_interior)
    v30_dual_hits = int(st_v30.dual_prp_hits)
    assert v30_dual_hits == proto_bench["bench2_feasible_merit20_1m_sweep"]["corridor_2502"]["dual_prp_hits"]

    # Deterministic PRP work reduction on D=2502 (per 1M trials: v3.1 full vs v3.0, and v3.1 core-per-1M vs v3.0)
    prp_saved_full = v30_prp_total - s_2502_full["prp_calls_invoked"]
    v31_core_prp_per_1m = s_2502_core["prp_calls_invoked"] // 2
    prp_saved_core_per_1m = v30_prp_total - v31_core_prp_per_1m

    spd_full_vs_v30 = fp_fmt(FractionPair(dt_v30_1m_ns, max(1, dt_2502_full)), 2)
    spd_core_vs_v30 = fp_fmt(FractionPair(dt_v30_1m_ns * 2, max(1, dt_2502_core)), 2)
    print(
        f"[BENCH_TIMING] Bench2_v30_vs_v31_D2502: v3.0_1M={fmt_ns_sec(dt_v30_1m_ns)}s ({fmt_rate_per_sec(1000000, dt_v30_1m_ns)}/s) "
        f"| v3.1_full_1M={fmt_ns_sec(dt_2502_full)}s ({spd_full_vs_v30}x) | v3.1_core_2M={fmt_ns_sec(dt_2502_core)}s ({spd_core_vs_v30}x per trial!)",
        flush=True,
    )

    # Candidate pool for deterministic recursive Pocklington + Bezout certification (D2502 L=3 52-53d)
    cert_candidates: List[Tuple[str, Dict[str, Any], Dict[str, int]]] = []
    seen_pairs: Set[Tuple[int, int, int]] = set()
    combined_2502: List[Tuple[str, Dict[str, int]]] = (
        [("D2502_core_2M_outward", h) for h in h_2502_core]
        + [("D2502_full_1M", h) for h in h_2502_full]
    )
    combined_2502.sort(key=lambda pair: (-pair[1]["realized_delta"], pair[1]["trial_k"], pair[0]))
    for src_name, h in combined_2502:
        key = (h["trial_k"], h["actual_left_off"], h["actual_right_off"])
        if key not in seen_pairs:
            seen_pairs.add(key)
            cert_candidates.append((src_name, c2502, h))
        if len(cert_candidates) >= 40:
            break

    section4 = {
        "determinism_1t_eq_8t_D2502_50k": det_1t_eq_8t,
        "v30_baseline_D2502_1M_exact": {
            "trials_swept": 1000000,
            "dual_survivors_after_l1": int(st_v30.dual_survivors_exact),
            "dual_prp_hits_contaminated": v30_dual_hits,
            "v30_total_prp_calls": v30_prp_total,
            "v30_top_realized_delta": proto_bench["bench2_feasible_merit20_1m_sweep"]["corridor_2502"]["top_hits"][0]["realized_delta"],
            "v30_clean_corridor_top5_count": 0,
            "archived_v30_elapsed_sec_str": "1.02146",
        },
        "v31_vs_v30_deterministic_work_reduction": {
            "v31_full_1M_prp_calls": s_2502_full["prp_calls_invoked"],
            "v31_full_1M_prp_saved_vs_v30": prp_saved_full,
            "v31_full_1M_prp_reduction_pct": fp_pct_fmt(FractionPair(prp_saved_full, v30_prp_total), 4),
            "v31_core_per_1M_prp_calls": v31_core_prp_per_1m,
            "v31_core_per_1M_prp_saved_vs_v30": prp_saved_core_per_1m,
            "v31_core_per_1M_prp_reduction_pct": fp_pct_fmt(FractionPair(prp_saved_core_per_1m, v30_prp_total), 4),
            "v31_top_realized_delta_D2502": max(
                sum_2502_full["top_5_clean_consecutive_gaps"][0]["realized_delta"],
                sum_2502_core["top_5_clean_consecutive_gaps"][0]["realized_delta"],
            ),
        },
        "sweeps": {
            "D2502_full_1M": sum_2502_full,
            "D2502_core_2M_outward": sum_2502_core,
            "D3002_full_500k": sum_3002_full,
            "D3600_full_500k": sum_3600_full,
        },
        "total_trials_swept_all_corridors": (
            s_2502_full["trials_swept"]
            + s_2502_core["trials_swept"]
            + s_3002_full["trials_swept"]
            + s_3600_full["trials_swept"]
        ),
        "total_geode_violations_all_sweeps": (
            s_2502_full["geode_violations"]
            + s_2502_core["geode_violations"]
            + s_3002_full["geode_violations"]
            + s_3600_full["geode_violations"]
        ),
    }
    return section4, cert_candidates


def run_section5_pocklington_bezout_certificates(
    lib: ctypes.CDLL,
    prime_bank: Sequence[int],
    cert_candidates: Sequence[Tuple[str, Dict[str, Any], Dict[str, int]]],
    target_count: int = 4,
) -> Dict[str, Any]:
    """Section 5: Deterministically certify BOTH prime endpoints (via recursive n - 1 Pocklington
    with Rust Bezout witnesses (u*x)%p == 1, ZERO gcd, ZERO pow) AND EVERY SINGLE interior odd
    integer of the top `>= 3` realized clean consecutive prime gaps!
    """
    t0 = time.perf_counter_ns()
    certified_gaps: List[Dict[str, Any]] = []
    memo: Dict[int, Optional[Dict[str, Any]]] = {}
    candidates_checked = 0

    for src_name, corridor, hit in cert_candidates:
        if len(certified_gaps) >= target_count:
            break
        candidates_checked += 1
        x_val = corridor["r0"] + hit["trial_k"] * corridor["M_crt"]
        p_left = x_val + hit["actual_left_off"]
        p_right = x_val + hit["actual_right_off"]
        delta = p_right - p_left
        assert delta == hit["realized_delta"]

        cert_l = build_pocklington_bezout_cert(lib, p_left, prime_bank, 0, memo)
        if cert_l is None:
            continue
        cert_r = build_pocklington_bezout_cert(lib, p_right, prime_bank, 0, memo)
        if cert_r is None:
            continue

        # Independent standalone verification of BOTH serialized recursive witness trees
        ok_l = verify_pocklington_bezout_tree_standalone(cert_l, prime_bank)
        ok_r = verify_pocklington_bezout_tree_standalone(cert_r, prime_bank)
        assert ok_l and ok_r

        # 100% deterministic verification that EVERY odd integer in (p_left, p_right) is composite
        interior_proof = certify_all_interior_odd_composites(
            p_left, p_right, corridor["all_locked_primes"], prime_bank
        )
        assert interior_proof["all_interior_deterministically_composite"]

        merit_p = merit_rational_pincer(delta, p_left)
        certified_gaps.append({
            "rank": len(certified_gaps) + 1,
            "source_sweep": src_name,
            "trial_k": hit["trial_k"],
            "actual_left_off": hit["actual_left_off"],
            "actual_right_off": hit["actual_right_off"],
            "realized_delta": delta,
            "p_left_str": str(p_left),
            "p_right_str": str(p_right),
            "p_left_digits": len(str(p_left)),
            "p_left_bits": p_left.bit_length(),
            "merit_rational_pincer": merit_p,
            "outward_spilled": bool(hit["outward_spilled"]),
            "clean_nominal_corridor": bool(hit["clean_corridor"]),
            "p_left_standalone_verified": ok_l,
            "p_right_standalone_verified": ok_r,
            "interior_compositeness_proof": interior_proof,
            "p_left_pocklington_bezout_tree": cert_l,
            "p_right_pocklington_bezout_tree": cert_r,
        })

    dt_ns = time.perf_counter_ns() - t0
    assert len(certified_gaps) >= 3, f"Expected >= 3 fully certified clean gaps, got {len(certified_gaps)}"
    print(
        f"[BENCH_TIMING] Bench5_Pocklington_Bezout_Certs: {len(certified_gaps)}/{candidates_checked} top clean gaps "
        f"100% deterministically certified (both 53d endpoints + all interior odds) in {fmt_ns_sec(dt_ns)}s | "
        f"deltas={[g['realized_delta'] for g in certified_gaps]}",
        flush=True,
    )
    return {
        "candidates_inspected": candidates_checked,
        "certified_clean_gaps_count": len(certified_gaps),
        "certified_deltas": [g["realized_delta"] for g in certified_gaps],
        "max_certified_delta": max(g["realized_delta"] for g in certified_gaps),
        "all_endpoints_standalone_verified": all(
            g["p_left_standalone_verified"] and g["p_right_standalone_verified"] for g in certified_gaps
        ),
        "all_interiors_100pct_deterministically_composite": all(
            g["interior_compositeness_proof"]["all_interior_deterministically_composite"] for g in certified_gaps
        ),
        "certified_gaps": certified_gaps,
    }


# =============================================================================
# 7. Built-In Strict NFF-LAW-2c+ AST Self-Audit
# =============================================================================


def self_audit_nff_law_2c(script_path: Path) -> Dict[str, Any]:
    """Built-in AST self-audit verifying 0 ast.Pow, 0 pow(), 0 math.log, 0 float/float literals,
    0 `/` TrueDiv, 0 complex/1j, 0 gcd/lcm/Fraction, 0 stepped slices, 0 banned names/tables.
    """
    src = script_path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(script_path))

    banned_imports = {"sym" + "py", "c" + "sv", "frac" + "tions", "ES_" + "Zeros", "Fiber" + "Space", "Five" + "UP"}
    banned_attrs = {"g" + "cd", "l" + "cm", "l" + "og", "log" + "2", "log" + "10", "to_" + "csv", "e" + "1"}
    banned_names = {
        "build_" + "spf",
        "pure_" + "gcd",
        "my_" + "gcd",
        "gcd_" + "exec",
        "lpf_" + "arr",
        "spf_" + "arr",
        "spf_" + "table",
        "l" + "pf",
        "s" + "pf",
        "mobius_" + "table_1d",
        "selberg_" + "F",
        "buchstab_" + "f",
        "sieve_" + "upper",
        "sieve_" + "lower",
        "e_" + "gamma",
        "harm_" + "sum",
        "rosser_" + "iwaniec",
        "Akat" + "suka",
        "F_" + "upper",
        "f_" + "lower",
        "w_" + "42",
        "y_damp_" + "42",
        "Frac" + "tion",
    }

    ast_pow_count = 0
    pow_call_count = 0
    log_call_count = 0
    float_literal_count = 0
    float_call_count = 0
    truediv_count = 0
    complex_const_count = 0
    complex_call_count = 0
    slice_step_count = 0
    banned_hits: List[str] = []

    for node in ast.walk(tree):
        if isinstance(node, ast.Pow):
            ast_pow_count += 1
        elif isinstance(node, ast.Div):
            truediv_count += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name):
                if node.func.id == "p" + "ow":
                    pow_call_count += 1
                elif node.func.id == "fl" + "oat":
                    float_call_count += 1
                elif node.func.id == "com" + "plex":
                    complex_call_count += 1
        elif isinstance(node, ast.Constant):
            if isinstance(node.value, float):
                float_literal_count += 1
            elif isinstance(node.value, complex):
                complex_const_count += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root_m = alias.name.split(".")[0]
                if root_m in banned_imports:
                    banned_hits.append(f"import:{alias.name}@L{node.lineno}")
        elif isinstance(node, ast.ImportFrom):
            root_m = (node.module or "").split(".")[0]
            if root_m in banned_imports:
                banned_hits.append(f"from:{node.module}@L{node.lineno}")
        elif isinstance(node, ast.Attribute):
            if node.attr in banned_attrs:
                if node.attr in ("l" + "og", "log" + "2", "log" + "10"):
                    log_call_count += 1
                else:
                    banned_hits.append(f"attr:.{node.attr}@L{node.lineno}")
        elif isinstance(node, ast.Name):
            if node.id in banned_names:
                banned_hits.append(f"name:{node.id}@L{node.lineno}")
        elif isinstance(node, ast.Slice):
            if node.step is not None:
                slice_step_count += 1

    OP_RECEIPTS["self_audit_checks"] += 1
    passed = (
        ast_pow_count == 0
        and pow_call_count == 0
        and log_call_count == 0
        and float_literal_count == 0
        and float_call_count == 0
        and truediv_count == 0
        and complex_const_count == 0
        and complex_call_count == 0
        and slice_step_count == 0
        and len(banned_hits) == 0
    )
    assert passed, (
        f"Self-audit failed: pow={ast_pow_count}/{pow_call_count}, log={log_call_count}, "
        f"float={float_literal_count}/{float_call_count}, div={truediv_count}, hits={banned_hits}"
    )
    return {
        "audit_passed": passed,
        "ast_pow_count": ast_pow_count,
        "pow_call_count": pow_call_count,
        "math_log_count": log_call_count,
        "float_literal_count": float_literal_count,
        "float_call_count": float_call_count,
        "truediv_count": truediv_count,
        "complex_const_count": complex_const_count,
        "complex_call_count": complex_call_count,
        "slice_step_count": slice_step_count,
        "banned_hits": banned_hits,
    }


# =============================================================================
# 8. Deterministic Main
# =============================================================================


def main() -> int:
    t0_ns = time.perf_counter_ns()

    # 1. Seal prospective forecast SHA-256 BEFORE reading external files or running benchmarks
    prospective_sha = sha256_bytes(canonical_json_bytes(PROSPECTIVE_FORECAST))
    print(f"[R39C-W2] Prospective forecast SHA-256: {prospective_sha}", flush=True)

    # 2. Built-in strict NFF-LAW-2c+ AST self-audit
    self_audit = self_audit_nff_law_2c(SCRIPT_PATH)
    print(
        "[R39C-W2] Self-audit NFF-LAW-2c+: PASS "
        "(0 ast.Pow, 0 pow, 0 math.log, 0 float, 0 TrueDiv, 0 gcd/lcm/Fraction)",
        flush=True,
    )

    # 3. Build & verify full-prefix pure-addition prime bank (FLK/V21-GUARD-01)
    prime_bank = build_prime_bank_pure_addition(BANK_PRIME_LIMIT)
    main_bank_check = verify_full_prefix_prime_bank(
        prime_bank, BANK_PRIME_LIMIT * BANK_PRIME_LIMIT, "main_bank_10007_sq_cutoff"
    )
    assert main_bank_check["accepted"]

    # 4. Load read-only archived static metadata & v3.1 Rust cdylib
    proto_bench = json.loads(PROTOTYPE_BENCH_JSON.read_text(encoding="utf-8"))
    arch_plan = json.loads(ARCHIVED_PLAN_JSON.read_text(encoding="utf-8"))
    arch_meta = json.loads(ARCHIVED_META_JSON.read_text(encoding="utf-8"))
    r0_arch = int(arch_plan["r0_str"])
    M_arch = int(arch_plan["M_crt_str"])
    L_arch = int(arch_meta["L"])
    R_arch = int(arch_meta["R"])
    uns_arch = [int(x) for x in arch_plan["unsealed_interior_offsets"]]
    locked_arch: Set[int] = set(int(x) for x in arch_meta["locked_zero_primes"]) | {
        int(r["prime"]) for r in arch_plan["lock_records"]
    }
    lib = load_rust_v31_lib()

    # 5. Execute Sections 1 through 5
    sec1 = run_section1_guards_and_native_carriers(prime_bank)
    sec2, corridors = run_section2_merit20_feasible_preflight(
        prime_bank, r0_arch, M_arch, L_arch, R_arch
    )
    sec3 = run_section3_bench1_parity_and_abi(
        lib, prime_bank, r0_arch, M_arch, L_arch, R_arch, uns_arch, locked_arch, proto_bench
    )
    sec4, cert_candidates = run_section4_bench2_l2void_sweeps(lib, corridors, proto_bench)
    sec5 = run_section5_pocklington_bezout_certificates(lib, prime_bank, cert_candidates, target_count=4)

    # 6. Build top-level CROSSCHECK_R39C_V22_5 contract inside results
    total_geode_viol = (
        sec1["G2_G5_bonf_negative_control"]["grid_0_to_20_sq_violations"]
        + sec3["p53_5k_parity"]["l2void_stats"]["geode_violations"]
        + sec3["backward_abi_helpc_2880B"]["violations"]
        + sec4["total_geode_violations_all_sweeps"]
    )
    all_sweeps_l2_gt99 = all(
        sw["l2_void_elim_gt_99pct"] for sw in sec4["sweeps"].values()
    )
    crosscheck: Dict[str, Any] = {
        "GEODE_ZERO_VIOL": {
            "total_geode_violations": total_geode_viol,
            "zero_violations_ok": (total_geode_viol == 0),
            "g2_bonf_negative_control_G5_at_3_3_rejected": sec1["G2_G5_bonf_negative_control"]["broken_triangular_rejected"],
            "g2_bonf_exact_at_3_3_zero": (sec1["G2_G5_bonf_negative_control"]["exact_bonf_P5_2D_diag_m2_at_3_3"] == 0),
            "g4_helpc_nibble_bytes_per_wave": sec3["backward_abi_helpc_2880B"]["nibble_bytes_per_wave"],
            "g1_g3_helpc_exact_L7_eq_U6_eq_78492": (
                sec3["backward_abi_helpc_2880B"]["g7_lb"] == 78492
                and sec3["backward_abi_helpc_2880B"]["g6_ub"] == 78492
                and sec3["backward_abi_helpc_2880B"]["g_m1_d6_lb"] == 93285
                and sec3["backward_abi_helpc_2880B"]["g_m2_d7_lb"] == 4260
            ),
        },
        "MERIT20_FEASIBLE_GATE": {
            "corridors_certified_deltas": [2502, 3002, 3600],
            "all_three_max_admissible_k_ge_1e7": sec2["all_three_max_k_ge_1e7"],
            "max_admissible_k_by_delta": {
                "2502": sec2["feasible_corridors"]["D2502"]["preflight"]["max_admissible_k"],
                "3002": sec2["feasible_corridors"]["D3002"]["preflight"]["max_admissible_k"],
                "3600": sec2["feasible_corridors"]["D3600"]["preflight"]["max_admissible_k"],
            },
            "all_three_odd_coprime_walls_ok": sec2["all_three_odd_coprime_walls_ok"],
            "neg_control_13_divides_793_rejected": sec2["neg_control_13_divides_793"]["rejected"],
            "legacy_248d_infeasible_max_k_neg1": (
                sec2["legacy_08_248d_infeasible_control"]["max_admissible_k"] == -1
            ),
            "l2_void_elimination_gt_99pct_all_corridors": all_sweeps_l2_gt99,
            "certified_clean_gaps_count": sec5["certified_clean_gaps_count"],
            "max_certified_clean_delta": sec5["max_certified_delta"],
            "all_pocklington_bezout_certs_verified": sec5["all_endpoints_standalone_verified"],
            "all_interior_odds_deterministically_composite": sec5["all_interiors_100pct_deterministically_composite"],
        },
        "CK_PARITY_10_AND_BENCH1_ABI": {
            "all_10_v21_5_landmarks_exact": sec3["backward_abi_ck10_v21_5"]["all_10_exact"],
            "p53_5k_parity_exact": sec3["p53_5k_parity"]["parity_exact"],
            "p53_50k_all_13_hits_exact": sec3["p53_50k_parity_and_l2_ablation"]["all_13_hits_exact"],
            "thread_determinism_1t_eq_8t": (
                sec3["p53_5k_parity"]["thread_determinism_1t_eq_8t"]
                and sec4["determinism_1t_eq_8t_D2502_50k"]
            ),
        },
    }

    # 7. Verify EVERY native_operator_receipts entry is strictly int > 0
    for k_op, v_op in OP_RECEIPTS.items():
        assert isinstance(v_op, int) and (not isinstance(v_op, bool)) and v_op > 0, (k_op, v_op)

    forecast_unmodified = sha256_bytes(canonical_json_bytes(PROSPECTIVE_FORECAST)) == prospective_sha

    # 8. Dynamic checks dictionary (NO hardcoded booleans!)
    checks: Dict[str, bool] = {
        "self_audit_nff_law_2c_passed": bool(self_audit["audit_passed"]),
        "flk_v21_guard_01_main_bank_ok": bool(main_bank_check["accepted"]),
        "flk_v21_guard_01_neg_controls_and_49_SQ_A": (
            (not sec1["FLK_V21_GUARD_01"]["neg_short_2_3_5_at_49"]["accepted"])
            and (not sec1["FLK_V21_GUARD_01"]["neg_omission_2_3_5_11_at_49"]["accepted"])
            and bool(sec1["FLK_V21_GUARD_01"]["pos_complete_2_3_5_7_at_49"]["accepted"])
            and (sec1["FLK_V21_GUARD_01"]["n_49_species_witness"]["exact_species_14"] == "SQ_A")
        ),
        "flk_v21_guard_02_W210_A120_rejected_at_133": (
            (not sec1["FLK_V21_GUARD_02"]["neg_control_W210_A120_rejected"]["accepted"])
            and (sec1["FLK_V21_GUARD_02"]["neg_control_W210_A120_rejected"]["counterexample_if_rejected"]["n_witness"] == 133)
        ),
        "w2w_guard_01_wave0_prefix_and_50pct_leak": (
            (sec1["W2W_GUARD_01"]["k2_Wave2_to_Wave3_zero_hits_violations"] == 0)
            and bool(sec1["W2W_GUARD_01"]["1based_prefix_exact_50pct_leak_all_anchors"])
            and (sec1["W2W_GUARD_01"]["wave1_to_waveA_minus_1_wave0_only_violations"] == 0)
        ),
        "g2_g5_bonf_neg_control_and_grid_zero_viol": (
            bool(sec1["G2_G5_bonf_negative_control"]["broken_triangular_rejected"])
            and (sec1["G2_G5_bonf_negative_control"]["exact_bonf_P5_2D_diag_m2_at_3_3"] == 0)
            and (sec1["G2_G5_bonf_negative_control"]["grid_0_to_20_sq_violations"] == 0)
        ),
        "half1_inv3D_and_24M5_active_ok": (
            OP_RECEIPTS["lemniscate_inv3D_points"] > 0 and OP_RECEIPTS["four_quadrant_8octant_checks"] > 0
        ),
        "merit20_feasible_gate_3_corridors_and_13_793_neg": (
            bool(sec2["all_three_deltas_exact_2502_3002_3600"])
            and bool(sec2["all_three_max_k_ge_1e7"])
            and bool(sec2["all_three_odd_coprime_walls_ok"])
            and bool(sec2["neg_control_13_divides_793"]["rejected"])
            and (sec2["legacy_08_248d_infeasible_control"]["max_admissible_k"] == -1)
        ),
        "bench1_p53_5k_50k_and_backward_abi_exact": (
            bool(sec3["p53_5k_parity"]["parity_exact"])
            and bool(sec3["p53_5k_parity"]["thread_determinism_1t_eq_8t"])
            and bool(sec3["p53_50k_parity_and_l2_ablation"]["all_13_hits_exact"])
            and bool(sec3["backward_abi_ck10_v21_5"]["all_10_exact"])
            and (sec3["backward_abi_helpc_2880B"]["violations"] == 0)
        ),
        "bench2_l2void_sweeps_gt99pct_elim_and_zero_geode_viol": (
            bool(sec4["determinism_1t_eq_8t_D2502_50k"])
            and (sec4["total_trials_swept_all_corridors"] >= 4000000)
            and (sec4["total_geode_violations_all_sweeps"] == 0)
            and all_sweeps_l2_gt99
            and (sec4["sweeps"]["D2502_core_2M_outward"]["clean_corridor_hits"] > 0)
            and (sec4["sweeps"]["D2502_core_2M_outward"]["outward_walk_hits"] > 0)
        ),
        "bench5_pocklington_bezout_certs_and_interior_composites_ok": (
            (sec5["certified_clean_gaps_count"] >= 3)
            and bool(sec5["all_endpoints_standalone_verified"])
            and bool(sec5["all_interiors_100pct_deterministically_composite"])
        ),
        "crosscheck_r39c_v22_5_zero_geode_viol_ok": (total_geode_viol == 0),
        "prospective_forecast_unmodified": forecast_unmodified,
    }

    results: Dict[str, Any] = {
        "CROSSCHECK_R39C_V22_5": crosscheck,
        "section1_guards_and_native_carriers": sec1,
        "section2_merit20_feasible_preflight": sec2,
        "section3_bench1_parity_and_backward_abi": sec3,
        "section4_bench2_l2void_outward_sweeps": sec4,
        "section5_pocklington_bezout_prime_certificates": sec5,
        "checks": checks,
    }
    all_checks_ok = all(bool(v) for v in results["checks"].values())
    assert all_checks_ok, f"Check failed: {[k for k, v in results['checks'].items() if not v]}"

    results_sha = sha256_bytes(canonical_json_bytes(results))
    receipt: Dict[str, Any] = {
        "worker": "worker_r2",
        "run": "Run39C",
        "engine_version": "fiveiber_geode_helpc_avx2_v3.1",
        "all_checks_ok": all_checks_ok,
        "self_audit_nff_law_2c": self_audit,
        "native_operator_receipts": dict(OP_RECEIPTS),
        "prospective_forecast": PROSPECTIVE_FORECAST,
        "prospective_forecast_sha256": prospective_sha,
        "results": results,
        "results_sha256": results_sha,
    }

    RECEIPT_PATH.write_text(
        json.dumps(receipt, indent=2, sort_keys=True, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )

    total_ns = time.perf_counter_ns() - t0_ns
    rec_bytes, rec_sha = sha256_file(RECEIPT_PATH)
    print(f"[R39C-W2] All checks OK: {len(checks)}/{len(checks)} | results_sha256={results_sha}", flush=True)
    print(f"[R39C-W2] Receipt written: {RECEIPT_PATH.name} ({rec_bytes} bytes, sha256={rec_sha})", flush=True)
    print(f"[BENCH_TIMING] Total_wall_elapsed: {fmt_ns_sec(total_ns)}s", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
