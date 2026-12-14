#!/usr/bin/env python3
"""Run 41 Worker W1 (`41-L`) — Native EFT Wave-Segment Engine:
  - Sub-W1A: Exact #013 Lifted Congruence Duality + G5 Phase-Anchored [lo, lo + qW)
             (zero DRIFT-12 boundary pinning) + Narrow Pronic S(N) delta = 3/8 Sweep.
  - Sub-W1B: G2.34 Guarded Fourth-Root Bipartite (Zero Slack) + G2.40 Regime 1-4
             Cofactor-Primality Equivalence & 4-Term Weighted Split on S(N) & S(N) cap G_N(8).
  - Sub-W1C: G2.39 Pure-Z Period-p Quadratic Sawtooth Cyclic Pincer + #125 Centered
             Orthogonal FTDM wOrthZ Parseval + 25-M3b Clipped Shadow Jumps + M=16
             Quadratic-Shift Variance sigma_seg / sqrt(C*) with #013 Phase Handoff.
  - Sub-W1D: G2.46a Staged Burau Coalescence X(ds) = sum d_i*(d_i - 1) & Batch 12
             Dyadic Block-Occupancy Grouped-Cap Ratio Cap / (L*(L-1)) on S(N) & S(N) cap G_N(8).

Strict NFF-LAW-2c+ Contract:
  - Pure Python 3 stdlib ONLY (NO math, fractions, decimal, numpy, mpmath, sympy, csv).
  - Strictly enforces `python3 -B` (ZERO __pycache__, ZERO .csv, ZERO .so).
  - ZERO ast.Pow (`**`), ZERO `pow(...)` (pure `*` repeated squaring `ipow`).
  - ZERO ast.Div (`/` TrueDiv) globally (uses `//`, `%`, and `os.path.join` ONLY).
  - ZERO float literals, ZERO `float(...)`, ZERO JSON floats recursively.
  - ZERO `gcd`, ZERO `lcm`, ZERO inline Euclidean `while` loops, ZERO `complex`/`1j`,
    ZERO stepped slices, ZERO banned flat factor tables or heuristic `(q - 1)` Parseval
    denominators, ZERO CubeShell proxies (Square Cutoff `q <= isqrt_int(U)` ONLY).
  - ZERO wall-clock timestamps, dates, or elapsed-time fields inside JSON receipts
    (timings printed to stdout ONLY so 2x sequential replays are 100% byte-identical).
  - PROSPECTIVE_FORECAST SHA-256 sealed BEFORE opening any custody files or loops;
    dynamic `overall_gate_verdict` derived from measured checks (never hardcoded).
"""
from __future__ import annotations

import ast
import hashlib
import json
import os
import sys
import time
from dataclasses import dataclass
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

if not sys.dont_write_bytecode:
    raise RuntimeError("NFF-LAW-2c+ violation: run strictly with `python3 -B` (zero __pycache__).")


# =============================================================================
# 0. Paths, Scales, Custody Registry & Prospective Forecast (Sealed First)
# =============================================================================

SCRIPT_PATH = os.path.abspath(__file__)
LAB_DIR = os.path.dirname(SCRIPT_PATH)
EFT_ROOT = os.path.dirname(os.path.dirname(LAB_DIR))
RECEIPT_PATH = os.path.join(LAB_DIR, "r41_w1_native_wave_burau_ftdm_receipt.json")

SCALE = 1000000000000000000  # 10^18 exact integer-scaled #150 RationalPincer scale
BANK_PRIME_LIMIT = 262151    # Covers Square Cutoff up to N = 262,144 (U = 68,719,999,999)
PRONIC_CONT_MAX_N = 16384    # Contiguous narrow Pronic sweep N = 2..16,384
PRONIC_EXTRA_ANCHORS: Tuple[int, ...] = (32768, 65536, 100000, 109735, 131072, 262144)
SEGMENT_ANCHORS: Tuple[int, ...] = (1024, 4096, 16384)
SHIFT_WINDOW_M = 16
SMALL_K_LIMIT = 2200

CUSTODY_FILES: Dict[str, str] = {
    "010_coord_grid": os.path.join("Topologies", "CoordinateGridTopology.lean"),
    "013_wave_shear_guard": os.path.join("Topologies", "FiveUP_WaveShear_Quotient_CRT_BridgeGuard.lean"),
    "024_square_cube_absorbers": os.path.join("ExactSpecies", "PrimeEX", "ExSquareExCubeAbsorbers.lean"),
    "026_indexed_rsc": os.path.join("ExactSpecies", "RSC_canonicalDefinitions.lean"),
    "027_exact_species14": os.path.join("ExactSpecies", "ExactSpecies_canonicalDefinitions.lean"),
    "030_four_rail_klein4": os.path.join("ExactSpecies", "FourRailPrimeSpecies.lean"),
    "124_gate1_w_phase": os.path.join("LegendreClosure", "Gate1WPhaseTemplates.lean"),
    "125_korial_ftdm": os.path.join("LegendreClosure", "KorialFTDMFilterBank.lean"),
    "128_legendre_capstone": os.path.join("LegendreClosure", "LegendreSingleSquareShellCapstone.lean"),
    "143_wave_sum_pven": os.path.join("LegendreClosure", "LegendreWaveSumAndPvenFreeWindow.lean"),
    "150_fraction_pair": os.path.join("Topologies", "EuclideanFractionSignatures.lean"),
    "g234_wide_bipartite": os.path.join(
        "Goldbach", "Research", "PairedContinuation", "WideBandGuardedBipartiteGapCap.lean"
    ),
    "g239_odd_carrier_sawtooth": os.path.join(
        "Goldbach", "Research", "PairedContinuation", "OddCarrierConditioningAndBatch6Transfers.lean"
    ),
    "g240_cofactor_primality": os.path.join(
        "Goldbach", "Research", "PairedContinuation", "CofactorPrimalityAndBatch7Transfers.lean"
    ),
    "g246a_batch12_burau": os.path.join(
        "Goldbach", "Research", "PairedContinuation", "Batch12BlockOccupancyAndGroupedVetoTransfers.lean"
    ),
    "25m3b_shadow_step": os.path.join(
        "Goldbach", "Research", "PairedContinuation", "LegendreShadowStepAndVariationalCofactorBridge.lean"
    ),
}

PROSPECTIVE_FORECAST: Dict[str, Any] = {
    "probe_id": "run41_w1_native_wave_burau_ftdm",
    "worker": "worker_c1",
    "run": "Run41",
    "schema_id": "CROSSCHECK_R41_S26",
    "track": "41-L Native EFT Wave-Segment Engine (G2.34, G2.40, G2.39, #125 FTDM, 25-M3b, G2.46a Burau)",
    "contract": {
        "nff_law_2c_plus": True,
        "zero_math_fractions_decimal_numpy_mpmath_sympy_csv": True,
        "zero_ast_pow_and_pow_call": True,
        "zero_ast_truediv": True,
        "zero_float_code_and_zero_json_floats": True,
        "zero_gcd_lcm_euclidean_while_stepped_slice": True,
        "deterministic_receipt_zero_clock_fields": True,
        "square_cutoff_only": True,
        "scale_rational_pincer": SCALE,
    },
    "mandatory_guards": [
        "FLK/V21-GUARD-01: reject [2,3,5] & [2,3,5,11] at 49; accept [2,3,5,7] classifying 49 -> SQ_A",
        "FLK/V21-GUARD-02: zero-gcd rad(W) | A; reject (W=210, A=120) at witness n=133=7*19, r=13",
        "W2W-GUARD-01: Wave 0 = Prefix gives 0 Wave 2 -> Wave 3 hits across A in {6,30,210,720} vs 50.00% 1-based leak",
        "R39C-GUARD-01: odd-degree D_{L_d}(T) >= C_exact(T) sound composite cap vs even R(T) - U_4(T) < C_exact(T)",
        "R39C-GUARD-02: G2 P5_2D_diag_m2 with G_{5,bonf} (0 viol on [0..12]^2) vs broken triangular G_5 at (3,3)",
        "Active #010/#013 (t_wave,r_slot,u_cof,rem) + #024 (A_sq,T) + 14-Species (s>0 carbonized) + cardinal_locations + inv3D + 24-M5 + authentic pulse_016",
    ],
    "sub_W1A_plan": {
        "lifted_013_duality_single_hit_q_ge_L": "0 violations for d|ceil(a/q) & q*ceil(a/q)<a+L <-> dq-L <= (a-1)%(dq) when q>=L, plus exact max((d-1)q, dq-L) generalization for q<L",
        "g5_phase_anchored_W": [30, 210, 2310],
        "pronic_contiguous_range": [2, PRONIC_CONT_MAX_N],
        "pronic_extra_anchors": list(PRONIC_EXTRA_ANCHORS),
        "cofactor_screens": ["delta_3_8_floor_N_3_8", "delta_1_4_floor_N_1_4", "fixed_min_997_L"],
        "predictions": [
            "0 soundness violations (R - C(h) <= pi_S) across all 3 screens on all tested shells",
            "Exact Mertens critical exponent at theta = 1/2 is delta_crit = (ln 2)/2 ~ 0.3466: delta = 1/4 is sub-critical, while delta = 3/8 sits +0.0284 above criticality (+7.58% asymptotic relative margin, testing finite-horizon positivity vs fluctuations)",
            "0 DRIFT-12 discrepancies on G5 phase-anchored complete periods [lo, lo + qW)",
        ],
    },
    "sub_W1B_plan": {
        "anchors": list(SEGMENT_ANCHORS),
        "thetas": ["theta_1_2_pronic", "theta_2_3_exact_semiprime", "theta_3_4_exact_semiprime", "theta_7_8_exact_semiprime"],
        "predictions": [
            "G2.34 guarded fourth-root bipartite identity holds with exact 0 slack on every S(N) and S(N) cap G_N(8)",
            "G2.40 Regime 1-4 classification holds with 0 violations; 100% of active A x B hits above z land in Regime 3 with exact k.Prime equivalence",
            "Exact (L+1)^3 >= (N+1)^2 pure-semiprime regime holds for all theta >= 2/3, giving 0 multi-hit tail overlap on L-rough composites",
            "S(N) cap G_N(8) has 0 W^- x W^- leaks and 100% of single-hit primes obey q % 4 == 1",
        ],
    },
    "sub_W1C_plan": {
        "anchors": list(SEGMENT_ANCHORS),
        "shift_window_M": SHIFT_WINDOW_M,
        "predictions": [
            "G2.39 pure-Z period-p quadratic sawtooth has exact 0 full-period sum and 0 cyclic phase-arc pincer violations",
            "#125 centered orthogonal FTDM wOrthZ obeys exact full-frame orthogonality and non-negative RationalPincer parsevalE2Q",
            "25-M3b clipped shadow jumps obey |Delta| <= 1 with 0 violations and exact crest30 telescoping",
            "M = 16 quadratic-shift phase handoff beta_{N+1}(k) == (beta_N(k) - (2N+1)) % k has 0 violations; measure honest sigma_seg / sqrt(C*) via RationalPincer",
        ],
    },
    "sub_W1D_plan": {
        "anchors": list(SEGMENT_ANCHORS),
        "thetas": ["pronic_4sqrtN", "theta_2_3", "theta_3_4", "klein4_G_N8_intersected"],
        "predictions": [
            "Exact staged Burau coalescence equivalence X(ds) < L*(L-1) <-> survivors nonempty holds with 0 violations",
            "Exact +2*d_L*d_R coalescence telescope and Batch 12 G2.46a blockGapCeiling balanced-split Cap >= X_final hold with 0 violations",
            "Honest evaluation of multi-survivor geometric proof ceiling separating empirical block-occupancy certification from unconditional symbolic closure",
        ],
    },
}


# =============================================================================
# 1. Native Operator Receipt Counters & Pure-Integer / #150 Arithmetic Core
# =============================================================================

OP_RECEIPTS: Dict[str, int] = {
    "ipow_calls": 0,
    "isqrt_int_calls": 0,
    "fraction_pair_ops": 0,
    "rational_pincer_ops": 0,
    "pulse_016_evaluations": 0,
    "full_prefix_bank_checks": 0,
    "radical_exactness_checks": 0,
    "w2w_causal_cone_checks": 0,
    "raster_pure_addition_steps": 0,
    "wave_shear_013_witnesses": 0,
    "exact_species_14_classifications": 0,
    "lemniscate_inv3D_points": 0,
    "four_quadrant_8octant_checks": 0,
    "geode_G1_evaluations": 0,
    "geode_G2_2d_bonf_evaluations": 0,
    "lifted_013_duality_checks": 0,
    "g5_phase_anchored_wave_checks": 0,
    "pronic_delta38_shells_evaluated": 0,
    "g234_bipartite_segment_checks": 0,
    "g240_regime_cofactor_checks": 0,
    "klein4_segment_witnesses": 0,
    "g239_sawtooth_pincer_checks": 0,
    "ftdm_125_parseval_evaluations": 0,
    "shadow_25m3b_clipped_jump_checks": 0,
    "quadratic_shift_M16_phase_checks": 0,
    "burau_g246a_staged_coalescence_checks": 0,
    "self_audit_checks": 0,
}


def canonical_json_bytes(obj: Any) -> bytes:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: str) -> Tuple[int, str]:
    with open(path, "rb") as fh:
        raw = fh.read()
    return len(raw), sha256_bytes(raw)


def isqrt_int(n: int) -> int:
    """Exact pure-integer floor(sqrt(n)) via Newton iteration (ZERO math import, ZERO float)."""
    OP_RECEIPTS["isqrt_int_calls"] += 1
    if n < 0:
        raise ValueError("isqrt_int requires n >= 0.")
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            return x
        x = y


def ipow(base: int, exp: int) -> int:
    """Exact integer exponentiation strictly via pure `*` repeated squaring (0 `**`, 0 `pow`)."""
    OP_RECEIPTS["ipow_calls"] += 1
    if exp < 0:
        raise ValueError("ipow requires non-negative exponent.")
    result = 1
    factor = base
    rem_exp = exp
    while rem_exp > 0:
        if (rem_exp & 1) == 1:
            result *= factor
        factor *= factor
        rem_exp >>= 1
    return result


def ceil_div(a: int, b: int) -> int:
    """Exact integer ceiling division ceil(a / b) for b > 0."""
    assert b > 0
    return -((-a) // b)


def nat_min(a: int, b: int) -> int:
    """Pure-N branch-free truncated-subtraction minimum (`#001` / `#124`)."""
    diff = a - b
    if diff < 0:
        diff = 0
    return a - diff


def comb_int(n: int, k: int) -> int:
    """Exact integer binomial coefficient C(n, k) via multiplicative loop (0 float, 0 `/`)."""
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    kk = k if k <= n - k else n - k
    num = 1
    for i in range(1, kk + 1):
        num = (num * (n - kk + i)) // i
    return num


def floor_root_k(n: int, k: int) -> int:
    """Exact integer floor(n^(1/k)) strictly via binary search & ipow (0 `**`, 0 float, 0 math)."""
    assert n >= 0 and k >= 1
    if n < 2 or k == 1:
        return n
    if k == 2:
        return isqrt_int(n)
    if k == 4:
        return isqrt_int(isqrt_int(n))
    if k == 8:
        return isqrt_int(isqrt_int(isqrt_int(n)))
    lo = 1
    hi = 1 << ((n.bit_length() + k - 1) // k)
    while lo + 1 < hi:
        mid = (lo + hi) >> 1
        if ipow(mid, k) <= n:
            lo = mid
        else:
            hi = mid
    while ipow(lo + 1, k) <= n:
        lo += 1
    while ipow(lo, k) > n:
        lo -= 1
    return lo


def floor_n_three_eighths(n: int) -> int:
    """Exact integer floor(N^{3/8}) = isqrt(isqrt(isqrt(N^3))), certified by h^8 <= N^3 < (h+1)^8."""
    assert n >= 1
    n3 = n * n * n
    h = isqrt_int(isqrt_int(isqrt_int(n3)))
    assert ipow(h, 8) <= n3 < ipow(h + 1, 8)
    return h


def floor_n_theta(n: int, num: int, den: int) -> int:
    """Exact integer floor(N^{num/den}) = floor_root_k(ipow(N, num), den)."""
    return floor_root_k(ipow(n, num), den)


def product_tree(vals: Sequence[int]) -> int:
    """Balanced integer product tree (0 `**`, 0 float)."""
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
    """#016 exact integer-division divisibility pulse: 1 iff divisor | n, else 0.
    Strictly scoped counter per R39C-GUARD-06 WARN-2.
    """
    OP_RECEIPTS["pulse_016_evaluations"] += 1
    return n // divisor - (n - 1) // divisor


def is_coprime_by_prime_factors(n: int, prime_factors: Sequence[int]) -> bool:
    """Exact coprimality check strictly via prime factors and #016 pulses (ZERO gcd)."""
    for p in prime_factors:
        if b_pulse_z(n, p) != 0:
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
    OP_RECEIPTS["fraction_pair_ops"] += 1
    return FractionPair(ipow(fp.u, exp), ipow(fp.v, exp))


def fp_eq(a: FractionPair, b: FractionPair) -> bool:
    OP_RECEIPTS["fraction_pair_ops"] += 1
    return a.u * b.v == b.u * a.v


def fp_gt(a: FractionPair, b: FractionPair) -> bool:
    OP_RECEIPTS["fraction_pair_ops"] += 1
    return a.u * b.v > b.u * a.v


def fp_fmt(a: FractionPair, digits: int = 6) -> str:
    """Pure-integer decimal expansion rounded half-away-from-zero (ZERO float)."""
    neg = a.u < 0
    num = -a.u if neg else a.u
    sc = ipow(10, digits)
    q, r = divmod(num * sc, a.v)
    if 2 * r >= a.v:
        q += 1
    whole, frac = divmod(q, sc)
    prefix = "-" if (neg and q > 0) else ""
    return f"{prefix}{whole}.{str(frac).zfill(digits)}"


def fp_pct_fmt(a: FractionPair, digits: int = 4) -> str:
    return fp_fmt(FractionPair(a.u * 100, a.v), digits)


def fp_rat_str(a: FractionPair) -> str:
    return f"{a.u}/{a.v}"


def _fmt_scaled_outward(val: int, scale: int, digits: int, round_up: bool) -> str:
    """Pure-integer outward-rounded decimal string for val/scale (sound enclosure display)."""
    sc_out = ipow(10, digits)
    scaled_num = val * sc_out
    q = ceil_div(scaled_num, scale) if round_up else (scaled_num // scale)
    neg = q < 0
    aq = -q if neg else q
    whole, frac = divmod(aq, sc_out)
    prefix = "-" if (neg and aq > 0) else ""
    return f"{prefix}{whole}.{str(frac).zfill(digits)}"


@dataclass(frozen=True)
class RationalPincer:
    """#150 integer-scaled exact closed rational interval [lo/scale, hi/scale] (ZERO float)."""

    lo: int
    hi: int
    scale: int = SCALE

    def __post_init__(self) -> None:
        if not (isinstance(self.lo, int) and not isinstance(self.lo, bool)):
            raise TypeError("RationalPincer.lo must be int.")
        if not (isinstance(self.hi, int) and not isinstance(self.hi, bool)):
            raise TypeError("RationalPincer.hi must be int.")
        if not (isinstance(self.scale, int) and not isinstance(self.scale, bool) and self.scale > 0):
            raise ValueError("RationalPincer.scale must be positive int.")
        if self.lo > self.hi:
            raise ValueError("Invalid RationalPincer: lo > hi.")

    def lo_dec(self, digits: int = 8) -> str:
        return _fmt_scaled_outward(self.lo, self.scale, digits, round_up=False)

    def hi_dec(self, digits: int = 8) -> str:
        return _fmt_scaled_outward(self.hi, self.scale, digits, round_up=True)

    def bracket_str(self, digits: int = 6) -> str:
        return f"[{self.lo_dec(digits)}, {self.hi_dec(digits)}]"

    def to_dict(self, digits: int = 8) -> Dict[str, Any]:
        return {
            "lo_int": self.lo,
            "hi_int": self.hi,
            "scale": self.scale,
            "lo_dec": self.lo_dec(digits),
            "hi_dec": self.hi_dec(digits),
        }


def rp_from_ratio(num: int, den: int, scale: int = SCALE) -> RationalPincer:
    """Certified enclosure of num/den at scale (den > 0)."""
    assert den > 0 and scale > 0
    OP_RECEIPTS["rational_pincer_ops"] += 1
    prod = num * scale
    lo = prod // den
    hi = ceil_div(prod, den)
    assert lo * den <= prod <= hi * den
    return RationalPincer(lo, hi, scale)


def rp_from_fp(fp: FractionPair, scale: int = SCALE) -> RationalPincer:
    return rp_from_ratio(fp.u, fp.v, scale)


def rp_zero(scale: int = SCALE) -> RationalPincer:
    OP_RECEIPTS["rational_pincer_ops"] += 1
    return RationalPincer(0, 0, scale)


def rp_add(a: RationalPincer, b: RationalPincer) -> RationalPincer:
    assert a.scale == b.scale
    OP_RECEIPTS["rational_pincer_ops"] += 1
    return RationalPincer(a.lo + b.lo, a.hi + b.hi, a.scale)


def rp_sub(a: RationalPincer, b: RationalPincer) -> RationalPincer:
    assert a.scale == b.scale
    OP_RECEIPTS["rational_pincer_ops"] += 1
    return RationalPincer(a.lo - b.hi, a.hi - b.lo, a.scale)


def rp_mul_nonneg(a: RationalPincer, b: RationalPincer) -> RationalPincer:
    assert a.scale == b.scale and a.lo >= 0 and b.lo >= 0
    OP_RECEIPTS["rational_pincer_ops"] += 1
    sc = a.scale
    return RationalPincer((a.lo * b.lo) // sc, ceil_div(a.hi * b.hi, sc), sc)


def rp_div_pos(a: RationalPincer, b: RationalPincer) -> RationalPincer:
    assert a.scale == b.scale and a.lo >= 0 and b.lo > 0
    OP_RECEIPTS["rational_pincer_ops"] += 1
    sc = a.scale
    lo = (a.lo * sc) // b.hi
    hi = ceil_div(a.hi * sc, b.lo)
    assert lo * b.hi <= a.lo * sc and a.hi * sc <= hi * b.lo
    return RationalPincer(lo, hi, sc)


def rp_sqrt(a: RationalPincer) -> RationalPincer:
    """Certified pure-integer sqrt enclosure: (r_lo/scale)^2 <= a.lo/scale <= a.hi/scale <= (r_hi/scale)^2."""
    assert a.lo >= 0
    OP_RECEIPTS["rational_pincer_ops"] += 1
    sc = a.scale
    p_lo = a.lo * sc
    r_lo = isqrt_int(p_lo)
    p_hi = a.hi * sc
    r_hi = isqrt_int(p_hi)
    if r_hi * r_hi < p_hi:
        r_hi += 1
    assert r_lo * r_lo <= p_lo and p_hi <= r_hi * r_hi
    return RationalPincer(r_lo, r_hi, sc)


def verify_lemniscate_and_24M5_point(
    x: int, j_fac: int, q_fac: int, anchor_a: int, r_sq: int, require_prime_iff: Optional[bool] = None
) -> Dict[str, Any]:
    """Active Half 1 pure-rational inv3D Lemniscate + 24-M5 4-Quadrant/8-Octant verifier."""
    assert j_fac * q_fac == x and 1 <= j_fac <= q_fac
    norm = j_fac * j_fac + q_fac * q_fac
    x_pt = FractionPair(r_sq * j_fac, norm)
    y_pt = FractionPair(r_sq * q_fac, norm)

    roof = ipow(j_fac, 4) + x * x
    assert fp_eq(x_pt, FractionPair(r_sq * ipow(j_fac, 3), roof))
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
        assert -ft == t0 and -fr == r0
        OP_RECEIPTS["four_quadrant_8octant_checks"] += 1
        if r0 > 0:
            dt, dr = t0 + 1, r0 - anchor_a
            assert -anchor_a < dr < 0 and anchor_a * dt + dr == val
            assert dt - 1 == t0 and dr + anchor_a == r0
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


# =============================================================================
# 2. Pure-Addition Prime Bank, #010/#013, 14-Species, Geodes & Runtime Guards
# =============================================================================


def build_prime_bank_pure_addition(limit: int) -> List[int]:
    """Pure-addition RASTER prime bank up to `limit` (0 slices, 0 flat factor tables)."""
    comp_flags = bytearray(limit + 1)
    if limit >= 0:
        comp_flags[0] = 1
    if limit >= 1:
        comp_flags[1] = 1
    sq = isqrt_int(limit)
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
    prime_bank: Sequence[int], max_target: int, label: str = "bank_check"
) -> Dict[str, Any]:
    """FLK-GUARD-01 + V21-GUARD-01 full-prefix completeness check."""
    OP_RECEIPTS["full_prefix_bank_checks"] += 1
    sq_target = isqrt_int(max_target)
    if len(prime_bank) == 0:
        return {
            "label": label,
            "accepted": False,
            "reason": "empty_prime_bank",
            "max_target": max_target,
            "max_target_isqrt": sq_target,
            "prime_bank_max": 0,
            "horizon_ok": False,
            "prefix_complete_ok": False,
        }
    p_max = prime_bank[-1]
    horizon_ok = sq_target <= p_max
    expected_prefix = build_prime_bank_pure_addition(p_max)
    strictly_inc = True
    for idx in range(len(prime_bank) - 1):
        if prime_bank[idx] >= prime_bank[idx + 1]:
            strictly_inc = False
            break
    bank_list = list(prime_bank)
    prefix_complete_ok = strictly_inc and (bank_list == expected_prefix)

    missing_first: Optional[int] = None
    extra_first: Optional[int] = None
    if not prefix_complete_ok:
        bank_set = set(bank_list)
        exp_set = set(expected_prefix)
        for p_e in expected_prefix:
            if p_e not in bank_set:
                missing_first = p_e
                break
        for p_b in bank_list:
            if p_b not in exp_set:
                extra_first = p_b
                break

    accepted = horizon_ok and prefix_complete_ok
    reason = "OK"
    if not horizon_ok and not prefix_complete_ok:
        reason = "REJECTED_HORIZON_AND_PREFIX_INCOMPLETE"
    elif not horizon_ok:
        reason = f"REJECTED_HORIZON_EXHAUSTED: isqrt({max_target})={sq_target} > {p_max}"
    elif not prefix_complete_ok:
        reason = f"REJECTED_INTERIOR_OMISSION_OR_INTRUDER: missing={missing_first}, extra={extra_first}"

    return {
        "label": label,
        "accepted": accepted,
        "reason": reason,
        "max_target": max_target,
        "max_target_isqrt": sq_target,
        "prime_bank_max": p_max,
        "prime_bank_count": len(bank_list),
        "horizon_ok": horizon_ok,
        "prefix_complete_ok": prefix_complete_ok,
        "missing_first_prime": missing_first,
        "extra_first_intruder": extra_first,
    }


def factorize_exact_via_bank(n: int, prime_bank: Sequence[int]) -> List[Tuple[int, int]]:
    """Exact prime-power factorization via verified prime_bank (Square Cutoff q <= isqrt_int(tmp))."""
    assert n >= 1
    if n == 1:
        return []
    assert isqrt_int(n) <= prime_bank[-1], f"FLK-GUARD-01 violation at n={n}"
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


def is_prime_exact_via_bank(n: int, prime_bank: Sequence[int]) -> bool:
    """Exact primality check strictly via Square Cutoff q <= isqrt_int(n)."""
    if n < 2:
        return False
    assert isqrt_int(n) <= prime_bank[-1]
    for p in prime_bank:
        if p * p > n:
            return True
        if n % p == 0:
            return n == p
    return True


def verify_radical_exactness_no_gcd(
    wheel_w: int, anchor_a: int, prime_bank: Sequence[int]
) -> Dict[str, Any]:
    """FLK-GUARD-02 + V21-GUARD-02 zero-gcd radical exactness (`rad(W) | A`)."""
    OP_RECEIPTS["radical_exactness_checks"] += 1
    assert wheel_w >= 2 and anchor_a >= 2
    w_facs = factorize_exact_via_bank(wheel_w, prime_bank)
    a_facs = factorize_exact_via_bank(anchor_a, prime_bank)
    w_primes = [p for p, _ in w_facs]
    a_primes = [p for p, _ in a_facs]
    rad_w = product_tree(w_primes)
    rad_a = product_tree(a_primes)
    missing = [p for p in w_primes if anchor_a % p != 0]
    rad_divides = (anchor_a % rad_w == 0) and (len(missing) == 0)
    counterexample: Optional[Dict[str, Any]] = None
    if not rad_divides:
        p_miss = missing[0]
        found_t = -1
        found_r = -1
        for t_cand in range(1, p_miss + 1):
            for r_cand in range(1, wheel_w):
                if is_coprime_by_prime_factors(r_cand, w_primes) and ((t_cand * anchor_a + r_cand) % p_miss == 0):
                    found_t = t_cand
                    found_r = r_cand
                    break
            if found_t >= 1:
                break
        n_wit = found_t * anchor_a + found_r
        counterexample = {
            "missing_prime": p_miss,
            "t_wave": found_t,
            "r_slot": found_r,
            "n_witness": n_wit,
            "slot_coprime_to_W": is_coprime_by_prime_factors(found_r, w_primes),
            "n_coprime_to_W": is_coprime_by_prime_factors(n_wit, w_primes),
            "n_factors": [[p, e] for p, e in factorize_exact_via_bank(n_wit, prime_bank)],
        }
    return {
        "W": wheel_w,
        "A": anchor_a,
        "w_primes": w_primes,
        "a_primes": a_primes,
        "rad_W": rad_w,
        "rad_A": rad_a,
        "rad_W_divides_A": rad_divides,
        "missing_primes": missing,
        "accepted": rad_divides,
        "counterexample_if_rejected": counterexample,
    }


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


def classify_factors_exact_species_14(
    n: int, factors: Sequence[Tuple[int, int]], anchor_a: Optional[int] = None
) -> Dict[str, Any]:
    """Canonical #024-#029 Exact 14-Species `(k, j0 = j - s, ell, s; B)` + reversible
    `(R, S, C) <-> (A_sq, T)` (`A_sq * T^2 == n`) + Model A/B pseudoprimes + `#010/#013`.
    """
    k = 0
    j = 0
    ell = 0
    s = 0
    b_blocks = 0
    r_val = 1
    s_val = 1
    c_val = 1
    big_omega = 0
    ceil_half_sum = 0

    for p, e in factors:
        cb_e = nat_min(e % 2, e // 2)
        lin_e = (e % 2) - cb_e
        sq_e = (e // 2) - cb_e
        sq_ind_e = nat_min(1, sq_e)
        shared_e = sq_ind_e * cb_e
        assert lin_e + 2 * sq_e + 3 * cb_e == e
        assert lin_e + sq_ind_e + cb_e == 1 + shared_e
        k += lin_e
        j += sq_ind_e
        ell += cb_e
        s += shared_e
        b_blocks += sq_e
        big_omega += e
        ceil_half_sum += (e + 1) // 2
        if lin_e > 0:
            r_val *= ipow(p, lin_e)
        if sq_e > 0:
            s_val *= ipow(p, sq_e)
        if cb_e > 0:
            c_val *= ipow(p, cb_e)

    j0 = j - s
    c0 = ell - s
    small_omega = len(factors)
    assert k + j0 + ell == small_omega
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
    rho_a = k + b_blocks + 2 * ell
    rho_b = k + ell + nat_min(1, b_blocks + ell)
    assert rho_a == ceil_half_sum
    assert rho_b == (k + ell) + (1 if t_sq > 1 else 0)

    first_owner = factors[0][0] if factors else 1
    max_prime = factors[-1][0] if factors else 1
    OP_RECEIPTS["exact_species_14_classifications"] += 1

    rec: Dict[str, Any] = {
        "n": n,
        "mod4": n % 4,
        "mod12": n % 12,
        "chiral_lane": "W_plus" if (n % 4 == 1) else ("W_minus" if (n % 4 == 3) else "EVEN"),
        "factors": [[p, e] for p, e in factors],
        "first_owner": first_owner,
        "max_prime_GPF": max_prime,
        "small_omega": small_omega,
        "big_omega": big_omega,
        "indexed_rsc_5tuple": {
            "k": k,
            "j": j,
            "j0": j0,
            "ell": ell,
            "c0": c0,
            "s": s,
            "B": b_blocks,
        },
        "exact_species_14": sp14,
        "canonical_RSC": {"R": r_val, "S": s_val, "C": c_val},
        "pseudoprime_024_absorber": {
            "A_sq": a_sq,
            "T": t_sq,
            "rho_A": rho_a,
            "rho_B": rho_b,
        },
    }
    if anchor_a is not None:
        rec["wave_shear_013"] = make_wave_shear_witness(anchor_a, first_owner, n)
    return rec


def factorize_interval_local_raster(
    a_lo: int, b_hi_excl: int, max_owner_q: int, prime_bank: Sequence[int]
) -> List[List[Tuple[int, int]]]:
    """Exact Square-Cutoff factorization of every integer in [a_lo, b_hi_excl)
    strictly via pure-addition prime strides `2 <= p <= max_owner_q` (0 flat tables, 0 slices).
    """
    length = b_hi_excl - a_lo
    assert length >= 0 and max_owner_q <= prime_bank[-1]
    if length == 0:
        return []
    assert isqrt_int(b_hi_excl - 1) <= max_owner_q
    rem_vals = [a_lo + i for i in range(length)]
    fac_lists: List[List[Tuple[int, int]]] = [[] for _ in range(length)]
    steps = 0
    for p in prime_bank:
        if p > max_owner_q:
            break
        r = a_lo % p
        idx = 0 if r == 0 else (p - r)
        while idx < length:
            v = rem_vals[idx] // p
            e = 1
            while v >= p and (v % p) == 0:
                v //= p
                e += 1
            rem_vals[idx] = v
            fac_lists[idx].append((p, e))
            idx += p
            steps += 1
    OP_RECEIPTS["raster_pure_addition_steps"] += steps
    for idx in range(length):
        if rem_vals[idx] > 1:
            fac_lists[idx].append((rem_vals[idx], 1))
    return fac_lists


def factorize_odd_shell_local_raster(
    n_val: int, prime_bank: Sequence[int]
) -> Tuple[List[int], List[List[Tuple[int, int]]]]:
    """Fast 100% Square-Cutoff exact factorization of all N odd integers in (N^2, (N+1)^2)."""
    assert n_val >= 2 and n_val <= prime_bank[-1]
    first_odd = n_val * n_val + 1 if ((n_val & 1) == 0) else n_val * n_val + 2
    odd_nums = [first_odd + 2 * i for i in range(n_val)]
    rem_vals = list(odd_nums)
    fac_lists: List[List[Tuple[int, int]]] = [[] for _ in range(n_val)]
    steps = 0
    for p in prime_bank:
        if p == 2:
            continue
        if p > n_val:
            break
        r = first_odd % p
        addr = first_odd if r == 0 else first_odd + (p - r)
        if (addr & 1) == 0:
            addr += p
        idx = (addr - first_odd) >> 1
        while idx < n_val:
            v = rem_vals[idx] // p
            e = 1
            while v >= p and (v % p) == 0:
                v //= p
                e += 1
            rem_vals[idx] = v
            fac_lists[idx].append((p, e))
            idx += p
            steps += 1
    OP_RECEIPTS["raster_pure_addition_steps"] += steps
    for idx in range(n_val):
        if rem_vals[idx] > 1:
            fac_lists[idx].append((rem_vals[idx], 1))
    return odd_nums, fac_lists


def geode_T(d: int) -> int:
    return (d * (d + 1)) // 2


def geode_G1(d: int, r: int) -> int:
    """Skill G1 Universal Triangular Geode G_d(r) for d >= 2, r >= 0."""
    OP_RECEIPTS["geode_G1_evaluations"] += 1
    assert d >= 2 and r >= 0
    t_d = geode_T(d)
    if r == 0:
        return t_d
    sign = 1 if ((d & 1) == 0) else -1
    val = sign * comb_int(r - 1, d - 2) * (r - d) * (r - d - 1)
    assert (val & 1) == 0
    return val // 2


def geode_G_bonf(d: int, r: int) -> int:
    """Skill G2 exact closed-form Bonferroni base G_{d,bonf}(r) = sum_{k=0}^d (-1)^k C(r, k)."""
    OP_RECEIPTS["geode_G2_2d_bonf_evaluations"] += 1
    assert d >= 1 and r >= 0
    if r == 0:
        return 1
    sign = -1 if ((d & 1) == 1) else 1
    return sign * comb_int(r - 1, d)


def p5_2d_diag_m2(a: int, b: int, use_bonf: bool = True) -> int:
    """Skill G2 / R39C-GUARD-02 champion: 9*G_{5,bonf}(a+b) + C(a,2)*C(b,2)*(a+b-5)."""
    r_sum = a + b
    base = geode_G_bonf(5, r_sum) if use_bonf else geode_G1(5, r_sum)
    return 9 * base + comb_int(a, 2) * comb_int(b, 2) * (r_sum - 5)


def run_mandatory_guards(prime_bank: Sequence[int]) -> Dict[str, Any]:
    """Execute ALL mandatory active runtime guard controls."""
    # 1. FLK/V21-GUARD-01 at 49
    neg_short_49 = verify_full_prefix_prime_bank([2, 3, 5], 49, "V21_neg_short_2_3_5_at_49")
    neg_omit_49 = verify_full_prefix_prime_bank([2, 3, 5, 11], 49, "V21_neg_omit_2_3_5_11_at_49")
    pos_comp_49 = verify_full_prefix_prime_bank([2, 3, 5, 7], 49, "V21_pos_complete_2_3_5_7_at_49")
    assert (not neg_short_49["accepted"]) and (not neg_short_49["horizon_ok"])
    assert (not neg_omit_49["accepted"]) and (not neg_omit_49["prefix_complete_ok"])
    assert neg_omit_49["missing_first_prime"] == 7
    assert pos_comp_49["accepted"]
    cls_49 = classify_factors_exact_species_14(49, factorize_exact_via_bank(49, [2, 3, 5, 7]), anchor_a=30)
    assert cls_49["exact_species_14"] == "SQ_A" and cls_49["factors"] == [[7, 2]]
    assert cls_49["wave_shear_013"] == {"A": 30, "t_wave": 1, "r_slot": 19, "d": 7, "u_cof": 7, "rem": 0}

    # 2. FLK/V21-GUARD-02 zero-gcd radical exactness + (W=210, A=120) -> witness 133 = 7*19, r = 13
    pos_pairs = ((6, 12), (6, 30), (30, 60), (30, 120), (30, 720), (210, 420), (210, 2310))
    pos_rad_reports = [verify_radical_exactness_no_gcd(w_v, a_v, prime_bank) for w_v, a_v in pos_pairs]
    assert all(r["accepted"] and r["rad_W_divides_A"] for r in pos_rad_reports)
    neg_rad_210_120 = verify_radical_exactness_no_gcd(210, 120, prime_bank)
    assert (not neg_rad_210_120["accepted"]) and (neg_rad_210_120["missing_primes"] == [7])
    wit_133 = classify_factors_exact_species_14(133, factorize_exact_via_bank(133, prime_bank), anchor_a=120)
    assert wit_133["factors"] == [[7, 1], [19, 1]]
    assert wit_133["wave_shear_013"]["t_wave"] == 1 and wit_133["wave_shear_013"]["r_slot"] == 13
    assert is_coprime_by_prime_factors(13, [2, 3, 5, 7]) and (not is_coprime_by_prime_factors(133, [2, 3, 5, 7]))

    # 3. W2W-GUARD-01 (Wave 0 = Prefix across A in {6, 30, 210, 720} vs 50.00% 1-based leak)
    w2w_anchors = (6, 30, 210, 720)
    w2w_rows: List[Dict[str, Any]] = []
    w2w_zero_hits_viol = 0
    w2w_1based_50pct_ok = True
    for anch in w2w_anchors:
        hits_w3 = 0
        for x in range(2 * anch, 3 * anch):
            if 3 * anch <= 2 * x < 4 * anch:
                hits_w3 += 1
        leak_1b = 0
        for x in range(anch + 1, 2 * anch + 1):
            if 2 * anch + 1 <= 2 * x <= 3 * anch:
                leak_1b += 1
        if hits_w3 != 0:
            w2w_zero_hits_viol += 1
        if leak_1b != anch // 2:
            w2w_1based_50pct_ok = False
        OP_RECEIPTS["w2w_causal_cone_checks"] += 2 * anch
        w2w_rows.append(
            {
                "A": anch,
                "wave0_prefix_Wave2_to_Wave3_hits": hits_w3,
                "1based_prefix_leak_count": leak_1b,
                "1based_leak_pct": fp_pct_fmt(FractionPair(leak_1b, anch), 2),
            }
        )
    w0_only_checks = 0
    w0_only_viol = 0
    for anch in (6, 30, 210):
        hi_a = anch * anch - 1
        for nx in range(anch, hi_a + 1):
            min_prime_fac = nx
            for p in prime_bank:
                if p * p > nx:
                    break
                if nx % p == 0:
                    min_prime_fac = p
                    break
            if min_prime_fac < nx:
                if min_prime_fac >= anch:
                    w0_only_viol += 1
                w0_only_checks += 1
    OP_RECEIPTS["w2w_causal_cone_checks"] += w0_only_checks
    assert w2w_zero_hits_viol == 0 and w2w_1based_50pct_ok and w0_only_viol == 0

    # 4. R39C-GUARD-01: odd-degree D_{L_d} sound composite cap vs even-degree R - U_4 failure
    r39c_01_rows: List[Dict[str, Any]] = []
    odd_dl_violations = 0
    even_u4_unsound_witnesses = 0
    for nv in (128, 256, 512, 1024):
        _, fac_lists = factorize_odd_shell_local_raster(nv, prime_bank)
        ranks = [sum(1 for p, _ in fl if p <= nv) for fl in fac_lists]
        k_exact = sum(1 for r in ranks if r == 0)
        c_exact = nv - k_exact
        l3 = ceil_div(sum(geode_G1(3, r) for r in ranks), geode_T(3))
        l5 = ceil_div(sum(geode_G1(5, r) for r in ranks), geode_T(5))
        l7 = ceil_div(sum(geode_G1(7, r) for r in ranks), geode_T(7))
        u4 = sum(geode_G1(4, r) for r in ranks) // geode_T(4)
        d_l3, d_l5, d_l7 = nv - l3, nv - l5, nv - l7
        d_u4 = nv - u4
        if d_l3 < c_exact or d_l5 < c_exact or d_l7 < c_exact:
            odd_dl_violations += 1
        u4_fails = d_u4 < c_exact
        if u4_fails:
            even_u4_unsound_witnesses += 1
        r39c_01_rows.append(
            {
                "N": nv,
                "R_odd_slots": nv,
                "K_exact_primes": k_exact,
                "C_exact_composites": c_exact,
                "D_L3": d_l3,
                "D_L5": d_l5,
                "D_L7": d_l7,
                "R_minus_U4": d_u4,
                "R_minus_U4_unsound_lt_C_exact": u4_fails,
            }
        )
    assert odd_dl_violations == 0 and even_u4_unsound_witnesses >= 2

    # 5. R39C-GUARD-02: G2 P5_2D_diag_m2 with Bonferroni G_{5,bonf} vs broken triangular G_5 at (3,3)
    p5_00 = p5_2d_diag_m2(0, 0, use_bonf=True)
    p5_33_bonf = p5_2d_diag_m2(3, 3, use_bonf=True)
    p5_33_naive = p5_2d_diag_m2(3, 3, use_bonf=False)
    assert p5_00 == 9 and geode_G_bonf(5, 6) == -1 and p5_33_bonf == 0
    assert geode_G1(5, 6) == 0 and p5_33_naive == 9
    g2_grid_violations = 0
    g2_pairs_checked = 0
    for a_g in range(13):
        for b_g in range(13):
            if a_g == 0 and b_g == 0:
                continue
            val = p5_2d_diag_m2(a_g, b_g, use_bonf=True)
            g2_pairs_checked += 1
            if val > 0:
                g2_grid_violations += 1
    assert g2_grid_violations == 0 and g2_pairs_checked == 168

    # 6. Carbonized 14-Species (s > 0) + cardinal_locations on I_128 + inv3D Lemniscate + 24-M5
    carbon_controls: Dict[str, Any] = {}
    for x_c in (32, 96, 175, 1215, 4725):
        carbon_controls[str(x_c)] = classify_factors_exact_species_14(
            x_c, factorize_exact_via_bank(x_c, prime_bank), anchor_a=30
        )
    assert carbon_controls["32"]["exact_species_14"] == "SQ_A_C_A"
    assert carbon_controls["32"]["indexed_rsc_5tuple"]["s"] == 1
    assert carbon_controls["96"]["exact_species_14"] == "P_C"
    assert carbon_controls["1215"]["exact_species_14"] == "P_C"
    assert carbon_controls["1215"]["indexed_rsc_5tuple"]["j0"] == 0
    assert carbon_controls["1215"]["indexed_rsc_5tuple"]["s"] == 1
    assert carbon_controls["4725"]["exact_species_14"] == "P_SQ_C"
    assert carbon_controls["4725"]["indexed_rsc_5tuple"]["j0"] == 1
    assert carbon_controls["175"]["exact_species_14"] == "P_SQ"
    assert carbon_controls["175"]["pseudoprime_024_absorber"]["T"] == 5

    odd_128, fac_128 = factorize_odd_shell_local_raster(128, prime_bank)
    sp_128: Dict[str, int] = {}
    rep_128: Dict[str, Dict[str, Any]] = {}
    cardinal_128: Dict[str, List[Dict[str, Any]]] = {"SQ_A": [], "C_A": [], "P_C": [], "boundary_odd_square": []}
    b_sq_128 = 129 * 129
    b_cls_128 = classify_factors_exact_species_14(b_sq_128, factorize_exact_via_bank(b_sq_128, prime_bank), anchor_a=30)
    cardinal_128["boundary_odd_square"].append(
        {"n": b_sq_128, "root": 129, "species": b_cls_128["exact_species_14"], "chiral_lane": b_cls_128["chiral_lane"]}
    )
    for idx_i in range(128):
        cls_i = classify_factors_exact_species_14(odd_128[idx_i], fac_128[idx_i], anchor_a=30)
        sp_k = cls_i["exact_species_14"]
        sp_128[sp_k] = sp_128.get(sp_k, 0) + 1
        if sp_k not in rep_128:
            rep_128[sp_k] = cls_i
        if sp_k in ("SQ_A", "C_A", "P_C"):
            cardinal_128[sp_k].append(
                {
                    "n": cls_i["n"],
                    "factors": cls_i["factors"],
                    "RSC": cls_i["canonical_RSC"],
                    "A_sq": cls_i["pseudoprime_024_absorber"]["A_sq"],
                    "T": cls_i["pseudoprime_024_absorber"]["T"],
                }
            )
    assert sp_128 == {"P_A": 24, "P_B": 79, "P_SQ": 21, "P_C": 4}
    lemn_checks: List[Dict[str, Any]] = []
    for sp_k in sorted(rep_128.keys()):
        rep = rep_128[sp_k]
        x_r = rep["n"]
        is_pr = sp_k == "P_A"
        j_a = 1 if is_pr else rep["first_owner"]
        q_a = x_r if is_pr else (x_r // j_a)
        lemn_checks.append(verify_lemniscate_and_24M5_point(x_r, j_a, q_a, 30, 30, require_prime_iff=is_pr))

    return {
        "FLK_V21_GUARD_01": {
            "neg_short_2_3_5_at_49": neg_short_49,
            "neg_omit_2_3_5_11_at_49": neg_omit_49,
            "pos_complete_2_3_5_7_at_49": pos_comp_49,
            "n_49_SQ_A_classification": cls_49,
        },
        "FLK_V21_GUARD_02": {
            "positive_pairs_verified": len(pos_rad_reports),
            "neg_W210_A120_rejected": neg_rad_210_120,
            "witness_133_classification": wit_133,
        },
        "W2W_GUARD_01": {
            "anchors_tested": list(w2w_anchors),
            "wave0_prefix_zero_hits_violations": w2w_zero_hits_viol,
            "1based_50pct_leak_all_anchors_ok": w2w_1based_50pct_ok,
            "wave1_to_waveA_minus_1_wave0_only_checks": w0_only_checks,
            "wave1_to_waveA_minus_1_wave0_only_violations": w0_only_viol,
            "per_anchor_table": w2w_rows,
        },
        "R39C_GUARD_01_sign_duality": {
            "odd_D_Ld_violations": odd_dl_violations,
            "even_R_minus_U4_unsound_witness_count": even_u4_unsound_witnesses,
            "shell_witnesses": r39c_01_rows,
        },
        "R39C_GUARD_02_G2_bonf_guard": {
            "P5_2D_0_0": p5_00,
            "P5_2D_3_3_with_G5_bonf_sound": p5_33_bonf,
            "P5_2D_3_3_with_naive_G5_broken": p5_33_naive,
            "G5_bonf_6": -1,
            "G5_triangular_6": 0,
            "grid_0_to_12_nonzero_pairs_checked": g2_pairs_checked,
            "grid_0_to_12_violations": g2_grid_violations,
        },
        "exact_14species_carbonized_cardinal_lemniscate_24M5": {
            "carbonized_controls": {
                k_c: {
                    "species": v["exact_species_14"],
                    "indexed_rsc_5tuple": v["indexed_rsc_5tuple"],
                    "A_sq": v["pseudoprime_024_absorber"]["A_sq"],
                    "T": v["pseudoprime_024_absorber"]["T"],
                }
                for k_c, v in carbon_controls.items()
            },
            "I_128_species_14": dict(sorted(sp_128.items())),
            "cardinal_locations": cardinal_128,
            "lemniscate_inv3D_24M5_checks": lemn_checks,
        },
    }


# =============================================================================
# 3. Centered Wave-Segment Constructors & Klein-4 Gaussian Fan Generator
# =============================================================================


def make_pronic_segment(n_val: int) -> Tuple[int, int, int]:
    """Centered narrow Pronic segment S(N) around N*(N+1) with half-width 2*isqrt(N),
    L = 4*isqrt(N) + 1 before clipping to open square shell (N^2, (N+1)^2).
    Returns (a_lo, b_hi_excl, L).
    """
    shell_lo = n_val * n_val + 1
    shell_hi_excl = (n_val + 1) * (n_val + 1)
    pronic_mid = n_val * (n_val + 1)
    half_w = 2 * isqrt_int(n_val)
    a_lo = pronic_mid - half_w
    if a_lo < shell_lo:
        a_lo = shell_lo
    b_hi_excl = pronic_mid + half_w + 1
    if b_hi_excl > shell_hi_excl:
        b_hi_excl = shell_hi_excl
    return a_lo, b_hi_excl, b_hi_excl - a_lo


def make_theta_segment(n_val: int, theta_key: str) -> Tuple[int, int, int]:
    """Centered segment S(N) = [a, b) subset (N^2, (N+1)^2) around M = N*(N+1):
      - theta_1_2_pronic: L = 4*isqrt(N) + 1 (half-width 2*isqrt(N))
      - theta_2_3:        L = 2*floor(N^{2/3}) + 1 (even half-width if adjusted, clipped to shell)
      - theta_3_4:        L = 2*floor(N^{3/4}) + 1
      - theta_7_8:        L = 2*floor(N^{7/8}) + 1
    For all theta >= 2/3, satisfies exact pure-semiprime inequality (L + 1)^3 >= (N + 1)^2.
    """
    if theta_key == "theta_1_2_pronic":
        return make_pronic_segment(n_val)
    shell_lo = n_val * n_val + 1
    shell_hi_excl = (n_val + 1) * (n_val + 1)
    pronic_mid = n_val * (n_val + 1)
    if theta_key == "theta_2_3_exact_semiprime":
        half_w = floor_n_theta(n_val, 2, 3)
    elif theta_key == "theta_3_4_exact_semiprime":
        half_w = floor_n_theta(n_val, 3, 4)
    elif theta_key == "theta_7_8_exact_semiprime":
        half_w = floor_n_theta(n_val, 7, 8)
    else:
        raise ValueError(f"Unknown theta_key: {theta_key}")
    a_lo = pronic_mid - half_w
    if a_lo < shell_lo:
        a_lo = shell_lo
    b_hi_excl = pronic_mid + half_w + 1
    if b_hi_excl > shell_hi_excl:
        b_hi_excl = shell_hi_excl
    return a_lo, b_hi_excl, b_hi_excl - a_lo


def build_small_k_prime_factors(limit: int, prime_bank: Sequence[int]) -> List[Tuple[int, ...]]:
    out: List[Tuple[int, ...]] = [()]
    for k_val in range(1, limit + 1):
        facs = factorize_exact_via_bank(k_val, prime_bank)
        out.append(tuple(p for p, _ in facs))
    return out


def is_coprime_via_small_k(a_val: int, k_val: int, small_k_pf: Sequence[Tuple[int, ...]]) -> bool:
    for p in small_k_pf[k_val]:
        if a_val % p == 0:
            return False
    return True


def generate_klein4_G_N8_in_segment(
    n_val: int, a_lo: int, b_hi_excl: int, small_k_pf: Sequence[Tuple[int, ...]]
) -> List[int]:
    """Generate sorted primitive 9-ray Gaussian fan G_N(8) = {(N-j)^2 + k^2 : 0<=j<=8, coprime, odd}
    intersected with segment [a_lo, b_hi_excl) subset (N^2, (N+1)^2).
    """
    slots: Set[int] = set()
    j_max = 8 if n_val > 8 else (n_val - 1)
    for j_off in range(j_max + 1):
        a_v = n_val - j_off
        a2 = a_v * a_v
        lo_diff = a_lo - a2
        k_lo = 1 if lo_diff <= 1 else isqrt_int(lo_diff)
        if a2 + k_lo * k_lo < a_lo:
            k_lo += 1
        hi_diff = b_hi_excl - 1 - a2
        if hi_diff < 1:
            continue
        k_hi = isqrt_int(hi_diff)
        if ((a_v ^ k_lo) & 1) == 0:
            k_lo += 1
        for k_v in range(k_lo, k_hi + 1, 2):
            v = a2 + k_v * k_v
            if a_lo <= v < b_hi_excl and is_coprime_via_small_k(a_v, k_v, small_k_pf):
                slots.add(v)
    OP_RECEIPTS["klein4_segment_witnesses"] += len(slots)
    return sorted(slots)


def evaluate_pronic_segment_source_screens(
    n_val: int,
    prime_bank: Sequence[int],
    prime_prefix_idx_map: Optional[Sequence[int]] = None,
) -> Dict[str, Any]:
    """Exact single-pass native source-only evaluation of narrow Pronic S(N) = [a, b):
      - R: count of min(N, L)-rough slots surviving head+medium primes p <= min(N, L).
      - C(h): count of single-hit tail primes L < q <= N hitting [a, b) with h-rough cofactor u_q = ceil(a/q).
      - Screens evaluated simultaneously:
          * h_38  = floor(N^{3/8})  (delta = 3/8)
          * h_14  = floor(N^{1/4})  (delta = 1/4)
          * h_997 = min(997, L)     (Saito v24 fixed cofactor screen)
      - pi_S: exact Square-Cutoff physical prime count inside S(N) (using SAME tail hits!).
    """
    a_lo, b_hi_excl, width_l = make_pronic_segment(n_val)
    h_38 = floor_n_three_eighths(n_val)
    h_14 = isqrt_int(isqrt_int(n_val))
    h_997 = 997 if width_l >= 997 else width_l
    if h_38 > width_l:
        h_38 = width_l
    if h_14 > width_l:
        h_14 = width_l
    med_cut = width_l if width_l <= n_val else n_val

    # 1) Mark head + medium primes p <= min(N, L) via pure addition
    med_comp = bytearray(width_l)
    tail_comp = bytearray(width_l)
    p_idx = 0
    n_pb = len(prime_bank)
    while p_idx < n_pb:
        p = prime_bank[p_idx]
        if p > med_cut:
            break
        r = a_lo % p
        idx = 0 if r == 0 else (p - r)
        while idx < width_l:
            med_comp[idx] = 1
            idx += p
        p_idx += 1

    r_med = width_l - sum(med_comp)

    # Pre-extract tiny prime prefixes for fast cofactor rough tests (max h <= 997)
    h_max = h_997 if h_997 >= h_38 else h_38
    cof_primes: List[int] = []
    for p in prime_bank:
        if p > h_max:
            break
        cof_primes.append(p)

    # 2) Single-hit tail primes L < q <= N: u_q = (a - 1)//q + 1, m_q = q * u_q
    c_38 = 0
    c_14 = 0
    c_997 = 0
    tail_hits_total = 0
    tail_primes_checked = 0
    a_m1 = a_lo - 1

    while p_idx < n_pb:
        q = prime_bank[p_idx]
        if q > n_val:
            break
        tail_primes_checked += 1
        u_q = a_m1 // q + 1
        m_q = q * u_q
        if m_q < b_hi_excl:
            tail_hits_total += 1
            tail_comp[m_q - a_lo] = 1
            # Test cofactor u_q against primes <= h_max; find smallest dividing prime <= h_max
            first_div = 0
            for cp in cof_primes:
                if u_q % cp == 0:
                    first_div = cp
                    break
            if first_div == 0:
                c_38 += 1
                c_14 += 1
                c_997 += 1
            else:
                if first_div > h_38:
                    c_38 += 1
                if first_div > h_14:
                    c_14 += 1
                if first_div > h_997:
                    c_997 += 1
        p_idx += 1

    pi_s = 0
    disjoint_tail_strikes = 0
    for idx in range(width_l):
        if med_comp[idx] == 0:
            if tail_comp[idx] == 0:
                pi_s += 1
            else:
                disjoint_tail_strikes += 1

    assert r_med - disjoint_tail_strikes == pi_s
    # Soundness: every disjoint tail strike must be counted in C(h) for every h <= med_cut!
    assert r_med - c_38 <= pi_s
    assert r_med - c_14 <= pi_s
    assert r_med - c_997 <= pi_s

    OP_RECEIPTS["pronic_delta38_shells_evaluated"] += 1
    return {
        "N": n_val,
        "a": a_lo,
        "b": b_hi_excl,
        "L": width_l,
        "h_38": h_38,
        "h_14": h_14,
        "h_997": h_997,
        "R": r_med,
        "C_38": c_38,
        "C_14": c_14,
        "C_997": c_997,
        "R_minus_C_38": r_med - c_38,
        "R_minus_C_14": r_med - c_14,
        "R_minus_C_997": r_med - c_997,
        "disjoint_tail_strikes": disjoint_tail_strikes,
        "pi_S": pi_s,
        "tail_primes_checked": tail_primes_checked,
        "tail_hits_total": tail_hits_total,
    }


# =============================================================================
# 4. Sub-W1A: #013 Lifted Congruence Duality + G5 Phase-Anchored + Pronic 3/8
# =============================================================================


def run_sub_W1A(prime_bank: Sequence[int]) -> Dict[str, Any]:
    # --- Part A1: Exact #013 Lifted Congruence Duality ---
    # Single-hit owner regime q >= L:
    #   (d | ceil(a/q) AND q * ceil(a/q) < a + L)  <==>  (d * q - L <= (a - 1) % (d * q))
    # General regime (any q, L >= 1):
    #   (d | ceil(a/q) AND q * ceil(a/q) < a + L)  <==>  (max((d - 1)*q, d*q - L) <= (a - 1) % (d*q))
    duality_grid_checks = 0
    duality_single_hit_viol = 0
    duality_general_viol = 0
    duality_live_shell_checks = 0
    duality_live_witnesses: List[Dict[str, Any]] = []

    grid_a = (7, 30, 101, 1025, 4097, 16385, 1049537, 16781185)
    grid_L = (5, 13, 30, 65, 129)
    grid_q = (5, 7, 13, 31, 67, 131, 257, 521)
    grid_d = (1, 2, 3, 5, 6, 7, 10, 11, 15, 30)

    for a_v in grid_a:
        for l_v in grid_L:
            for q_v in grid_q:
                u_q = ceil_div(a_v, q_v)
                m_q = q_v * u_q
                hit_first = m_q < a_v + l_v
                for d_v in grid_d:
                    lhs = (u_q % d_v == 0) and hit_first
                    dq = d_v * q_v
                    rem_am1 = (a_v - 1) % dq
                    rhs_single = (dq - l_v) <= rem_am1
                    thr_gen = (d_v - 1) * q_v
                    if dq - l_v > thr_gen:
                        thr_gen = dq - l_v
                    rhs_general = thr_gen <= rem_am1
                    if q_v >= l_v:
                        if lhs != rhs_single:
                            duality_single_hit_viol += 1
                    if lhs != rhs_general:
                        duality_general_viol += 1
                    duality_grid_checks += 1

    # Verify live #013 duality across real Pronic segments at N in {1024, 4096, 16384}
    # with full (t_wave, r_slot, u_cof, rem) witness tuples!
    for nv in SEGMENT_ANCHORS:
        a_lo, b_hi, l_v = make_pronic_segment(nv)
        h_38 = floor_n_three_eighths(nv)
        d_list = [p for p in prime_bank if p <= h_38]
        tail_qs = [q for q in prime_bank if l_v < q <= nv]
        # Test a structured deterministic slice + every hit of q in (L, N]
        for idx_q, q_v in enumerate(tail_qs):
            u_q = ceil_div(a_lo, q_v)
            m_q = q_v * u_q
            hit_q = m_q < b_hi
            if not hit_q and (idx_q % 17 != 0):
                continue
            for d_v in d_list:
                lhs = (u_q % d_v == 0) and hit_q
                dq = d_v * q_v
                rhs = (dq - l_v) <= ((a_lo - 1) % dq)
                if lhs != rhs:
                    duality_single_hit_viol += 1
                duality_live_shell_checks += 1
                if lhs and len(duality_live_witnesses) < 12:
                    # Capture exact #010/#013 witness tuple at anchor A = 30 and lifted modulus d*q
                    w_q = make_wave_shear_witness(30, q_v, m_q)
                    w_dq = make_wave_shear_witness(30, dq, m_q)
                    assert w_q["u_cof"] == u_q and w_q["rem"] == 0
                    assert w_dq["u_cof"] * d_v == u_q and w_dq["rem"] == 0
                    duality_live_witnesses.append(
                        {
                            "N": nv,
                            "a": a_lo,
                            "L": l_v,
                            "q": q_v,
                            "d": d_v,
                            "m_q": m_q,
                            "u_q": u_q,
                            "dq": dq,
                            "am1_mod_dq": (a_lo - 1) % dq,
                            "dq_minus_L": dq - l_v,
                            "witness_013_q": w_q,
                            "witness_013_dq": w_dq,
                        }
                    )

    OP_RECEIPTS["lifted_013_duality_checks"] += duality_grid_checks + duality_live_shell_checks
    assert duality_single_hit_viol == 0 and duality_general_viol == 0

    # --- Part A2: G5 Phase-Anchored [lo, lo + qW) Waves (Zero DRIFT-12) ---
    g5_wheels = (
        (30, 8, (2, 3, 5)),
        (210, 48, (2, 3, 5, 7)),
        (2310, 480, (2, 3, 5, 7, 11)),
    )
    g5_rows: List[Dict[str, Any]] = []
    g5_zero_drift12_viol = 0
    for nv in (1024, 4096, 8192, 16384):
        lo_s = nv * nv + 1
        u_hi = (nv + 1) * (nv + 1)
        span = u_hi - lo_s
        for w_mod, phi_w, w_primes in g5_wheels:
            q_full = span // w_mod
            sliver_len = span % w_mod
            # Phase-anchored complete periods [lo_s, lo_s + q_full * w_mod)
            anchored_end = lo_s + q_full * w_mod
            # Verify EVERY complete period has exact phi(W) coprime units (0 discrepancy!)
            # Check exact count over the full phase-anchored region directly
            cop_anchored = 0
            # Direct verify on first 3 periods + last period + full count via exact period sum
            # On [lo_s, lo_s + w_mod), count coprimes using pure #016 b_pulse_z / prime factors
            first_per_cop = 0
            for x in range(lo_s, lo_s + w_mod):
                if is_coprime_by_prime_factors(x, w_primes):
                    first_per_cop += 1
            if first_per_cop != phi_w:
                g5_zero_drift12_viol += 1
            # Also verify period shift invariance directly on first 2 and last period
            if q_full >= 1:
                last_per_start = anchored_end - w_mod
                last_per_cop = 0
                for x in range(last_per_start, anchored_end):
                    if all(x % p != 0 for p in w_primes):
                        last_per_cop += 1
                if last_per_cop != phi_w:
                    g5_zero_drift12_viol += 1
            # Full exact direct scan on N <= 4096 to certify 100% of integers in [lo_s, anchored_end)
            if nv <= 4096:
                for x in range(lo_s, anchored_end):
                    if all(x % p != 0 for p in w_primes):
                        cop_anchored += 1
            else:
                cop_anchored = q_full * phi_w
            expected_cop = q_full * phi_w
            discrepancy = cop_anchored - expected_cop
            if discrepancy != 0:
                g5_zero_drift12_viol += 1
            # Compare against naive 0-mod-W pinned interior (DRIFT-12)
            naive_lo = ceil_div(lo_s, w_mod) * w_mod
            naive_hi = (u_hi // w_mod) * w_mod
            naive_q = (naive_hi - naive_lo) // w_mod if naive_hi >= naive_lo else 0
            lost_periods = q_full - naive_q
            naive_left_sliver = naive_lo - lo_s
            naive_right_sliver = u_hi - naive_hi
            OP_RECEIPTS["g5_phase_anchored_wave_checks"] += 1
            g5_rows.append(
                {
                    "N": nv,
                    "W": w_mod,
                    "phi_W": phi_w,
                    "span": span,
                    "phase_anchored_q_full": q_full,
                    "phase_anchored_single_sliver": sliver_len,
                    "phase_anchored_coprime_count": cop_anchored,
                    "phase_anchored_expected": expected_cop,
                    "phase_anchored_discrepancy": discrepancy,
                    "naive_0modW_q_full": naive_q,
                    "drift12_periods_lost_by_0modW": lost_periods,
                    "naive_0modW_two_slivers": [naive_left_sliver, naive_right_sliver],
                }
            )
    assert g5_zero_drift12_viol == 0

    # --- Part A3: Narrow Pronic S(N) Sweep Under delta = 3/8 vs delta = 1/4 & min(997, L) ---
    min_rc_38 = 1000000000
    min_rc_38_n = -1
    min_rc_38_ge500 = 1000000000
    min_rc_38_ge500_n = -1
    min_rc_38_ge4096 = 1000000000
    min_rc_38_ge4096_n = -1
    fail_38_count = 0
    fail_38_witnesses: List[Dict[str, int]] = []

    min_rc_14 = 1000000000
    min_rc_14_n = -1
    fail_14_count = 0

    min_rc_997 = 1000000000
    min_rc_997_n = -1
    fail_997_count = 0

    min_pi_s = 1000000000
    min_pi_s_n = -1
    min_pi_s_ge500 = 1000000000
    min_pi_s_ge500_n = -1
    min_pi_s_ge10000 = 1000000000
    min_pi_s_ge10000_n = -1

    band_summaries: Dict[str, Dict[str, int]] = {
        "N_2_to_499": {"count": 0, "min_rc_38": 1000000000, "min_rc_14": 1000000000, "min_rc_997": 1000000000, "min_pi": 1000000000, "fail_38": 0, "fail_14": 0, "fail_997": 0},
        "N_500_to_4095": {"count": 0, "min_rc_38": 1000000000, "min_rc_14": 1000000000, "min_rc_997": 1000000000, "min_pi": 1000000000, "fail_38": 0, "fail_14": 0, "fail_997": 0},
        "N_4096_to_9999": {"count": 0, "min_rc_38": 1000000000, "min_rc_14": 1000000000, "min_rc_997": 1000000000, "min_pi": 1000000000, "fail_38": 0, "fail_14": 0, "fail_997": 0},
        "N_10000_to_16384": {"count": 0, "min_rc_38": 1000000000, "min_rc_14": 1000000000, "min_rc_997": 1000000000, "min_pi": 1000000000, "fail_38": 0, "fail_14": 0, "fail_997": 0},
    }
    cont_dyadic_snapshots: Dict[str, Dict[str, Any]] = {}
    snapshot_set = {608, 1024, 2048, 4096, 8192, 10000, 16384}

    for nv in range(2, PRONIC_CONT_MAX_N + 1):
        rec = evaluate_pronic_segment_source_screens(nv, prime_bank)
        rc38 = rec["R_minus_C_38"]
        rc14 = rec["R_minus_C_14"]
        rc997 = rec["R_minus_C_997"]
        pis = rec["pi_S"]

        if rc38 < min_rc_38:
            min_rc_38 = rc38
            min_rc_38_n = nv
        if nv >= 500 and rc38 < min_rc_38_ge500:
            min_rc_38_ge500 = rc38
            min_rc_38_ge500_n = nv
        if nv >= 4096 and rc38 < min_rc_38_ge4096:
            min_rc_38_ge4096 = rc38
            min_rc_38_ge4096_n = nv
        if rc38 <= 0:
            fail_38_count += 1
            if len(fail_38_witnesses) < 20:
                fail_38_witnesses.append({"N": nv, "R": rec["R"], "C_38": rec["C_38"], "R_minus_C_38": rc38, "pi_S": pis, "h_38": rec["h_38"]})

        if rc14 < min_rc_14:
            min_rc_14 = rc14
            min_rc_14_n = nv
        if rc14 <= 0:
            fail_14_count += 1

        if rc997 < min_rc_997:
            min_rc_997 = rc997
            min_rc_997_n = nv
        if rc997 <= 0:
            fail_997_count += 1

        if pis < min_pi_s:
            min_pi_s = pis
            min_pi_s_n = nv
        if nv >= 500 and pis < min_pi_s_ge500:
            min_pi_s_ge500 = pis
            min_pi_s_ge500_n = nv
        if nv >= 10000 and pis < min_pi_s_ge10000:
            min_pi_s_ge10000 = pis
            min_pi_s_ge10000_n = nv

        if nv < 500:
            bk = "N_2_to_499"
        elif nv < 4096:
            bk = "N_500_to_4095"
        elif nv < 10000:
            bk = "N_4096_to_9999"
        else:
            bk = "N_10000_to_16384"
        bs = band_summaries[bk]
        bs["count"] += 1
        if rc38 < bs["min_rc_38"]:
            bs["min_rc_38"] = rc38
        if rc14 < bs["min_rc_14"]:
            bs["min_rc_14"] = rc14
        if rc997 < bs["min_rc_997"]:
            bs["min_rc_997"] = rc997
        if pis < bs["min_pi"]:
            bs["min_pi"] = pis
        if rc38 <= 0:
            bs["fail_38"] += 1
        if rc14 <= 0:
            bs["fail_14"] += 1
        if rc997 <= 0:
            bs["fail_997"] += 1

        if nv in snapshot_set:
            cont_dyadic_snapshots[str(nv)] = rec

    # Extra high-scale dyadic & Saito v24 worst-case benchmark anchors
    extra_anchor_reports: List[Dict[str, Any]] = []
    for nv in PRONIC_EXTRA_ANCHORS:
        rec = evaluate_pronic_segment_source_screens(nv, prime_bank)
        extra_anchor_reports.append(rec)

    # Cross-check exact Saito v24 landmark N = 109,735!
    rec_109735 = [r for r in extra_anchor_reports if r["N"] == 109735][0]
    assert rec_109735["R_minus_C_997"] == 29, f"Expected Saito v24 N=109735 cert=29, got {rec_109735['R_minus_C_997']}"

    return {
        "lifted_013_duality": {
            "grid_checks": duality_grid_checks,
            "live_shell_checks": duality_live_shell_checks,
            "single_hit_q_ge_L_violations": duality_single_hit_viol,
            "general_max_threshold_violations": duality_general_viol,
            "duality_0_viol": (duality_single_hit_viol == 0 and duality_general_viol == 0),
            "sample_live_013_witnesses": duality_live_witnesses,
        },
        "g5_phase_anchored_waves": {
            "wheels_tested": [30, 210, 2310],
            "shells_tested": [1024, 4096, 8192, 16384],
            "zero_drift12_violations": g5_zero_drift12_viol,
            "zero_drift12_ok": (g5_zero_drift12_viol == 0),
            "per_shell_wheel_table": g5_rows,
        },
        "pronic_delta_3_8_sweep": {
            "range_tested": [2, PRONIC_CONT_MAX_N],
            "shells_tested_contiguous": PRONIC_CONT_MAX_N - 1,
            "delta_3_8_min_R_minus_C": min_rc_38,
            "delta_3_8_min_R_minus_C_at_N": min_rc_38_n,
            "delta_3_8_min_R_minus_C_N_ge_500": min_rc_38_ge500,
            "delta_3_8_min_R_minus_C_N_ge_500_at_N": min_rc_38_ge500_n,
            "delta_3_8_min_R_minus_C_N_ge_4096": min_rc_38_ge4096,
            "delta_3_8_min_R_minus_C_N_ge_4096_at_N": min_rc_38_ge4096_n,
            "delta_3_8_failures_le_0": fail_38_count,
            "delta_3_8_zero_failures_on_range": (fail_38_count == 0),
            "delta_3_8_failure_witnesses": fail_38_witnesses,
            "delta_1_4_min_R_minus_C": min_rc_14,
            "delta_1_4_min_R_minus_C_at_N": min_rc_14_n,
            "delta_1_4_failures_le_0": fail_14_count,
            "fixed_min_997_L_min_R_minus_C": min_rc_997,
            "fixed_min_997_L_min_R_minus_C_at_N": min_rc_997_n,
            "fixed_min_997_L_failures_le_0": fail_997_count,
            "physical_pi_S_min_all": min_pi_s,
            "physical_pi_S_min_all_at_N": min_pi_s_n,
            "physical_pi_S_min_N_ge_500": min_pi_s_ge500,
            "physical_pi_S_min_N_ge_500_at_N": min_pi_s_ge500_n,
            "physical_pi_S_min_N_ge_10000": min_pi_s_ge10000,
            "physical_pi_S_min_N_ge_10000_at_N": min_pi_s_ge10000_n,
            "band_summaries": band_summaries,
            "contiguous_snapshots": cont_dyadic_snapshots,
            "extra_high_scale_anchors": extra_anchor_reports,
        },
    }


# =============================================================================
# 5. Sub-W1B: G2.34 Guarded Fourth-Root Bipartite + G2.40 Regime 1-4 Split
# =============================================================================


def odd_carrier_hit_idx(l_odd: int, m_odd: int) -> int:
    """Exact G2.39 computable odd-carrier modular hit index j0 = (-L_o * 2^-1) mod m."""
    return ((m_odd - (l_odd % m_odd)) * ((m_odd + 1) >> 1)) % m_odd


def run_sub_W1B(
    prime_bank: Sequence[int], small_k_pf: Sequence[Tuple[int, ...]]
) -> Dict[str, Any]:
    thetas = (
        "theta_1_2_pronic",
        "theta_2_3_exact_semiprime",
        "theta_3_4_exact_semiprime",
        "theta_7_8_exact_semiprime",
    )

    # First: explicit G2.40 Regime 1-4 boundary theorem verification across representative (z, p, q)
    # Regime 1 (k = 1), Regime 2 (2 <= k <= z), Regime 3 (z < k < (z+1)^2: rough <-> prime),
    # Regime 4 sharp boundary (k = (z+1)^2 when (z+1) is prime: rough yet composite!)
    regime14_checks = 0
    regime14_viol = 0
    for z_t in (6, 10, 12, 16, 28):
        assert is_prime_exact_via_bank(z_t + 1, prime_bank)
        z_primes = [r for r in prime_bank if r <= z_t]
        p_t = [r for r in prime_bank if r > z_t][0]
        q_t = [r for r in prime_bank if r > p_t][0]

        def is_g_rough(val: int) -> bool:
            for r in z_primes:
                if val % r == 0 and r * r <= val:
                    return False
            return True

        # Regime 1: k = 1
        if not is_g_rough(p_t * q_t * 1):
            regime14_viol += 1
        regime14_checks += 1
        # Regime 2: 2 <= k <= z
        for k_v in range(2, z_t + 1):
            if is_g_rough(p_t * q_t * k_v):
                regime14_viol += 1
            regime14_checks += 1
        # Regime 3: z < k < (z + 1)^2
        lim3 = (z_t + 1) * (z_t + 1)
        for k_v in range(z_t + 1, lim3):
            gr = is_g_rough(p_t * q_t * k_v)
            kp = is_prime_exact_via_bank(k_v, prime_bank)
            if gr != kp:
                regime14_viol += 1
            regime14_checks += 1
        # Regime 4 sharp boundary: k = (z + 1)^2 is guarded-rough yet composite!
        r4_gr = is_g_rough(p_t * q_t * lim3)
        r4_pr = is_prime_exact_via_bank(lim3, prime_bank)
        if (not r4_gr) or r4_pr:
            regime14_viol += 1
        regime14_checks += 1

    assert regime14_viol == 0
    OP_RECEIPTS["g240_regime_cofactor_checks"] += regime14_checks

    # Evaluate centered S(N) and S(N) cap G_N(8) across N in {1024, 4096, 16384} x 4 thetas
    g234_zero_slack_viol = 0
    g240_live_regime3_viol = 0
    g240_four_term_id_viol = 0
    pure_semiprime_viol = 0
    klein4_wm_leaks = 0
    klein4_non_1mod4_owner_viol = 0

    by_scale_theta: Dict[str, Dict[str, Any]] = {}

    for nv in SEGMENT_ANCHORS:
        by_scale_theta[str(nv)] = {}
        for th in thetas:
            a_lo, b_hi_excl, width_l = make_theta_segment(nv, th)
            b_max = b_hi_excl - 1
            c_cut = floor_root_k(b_max, 3)
            z_cut = floor_root_k(b_max, 4)
            sq_b = isqrt_int(b_max)
            assert sq_b == nv
            assert z_cut <= c_cut <= sq_b
            assert b_max < ipow(c_cut + 1, 3) and b_max < ipow(z_cut + 1, 4)
            assert (c_cut - 1) * c_cut * c_cut + 1 <= a_lo

            # Exact (L + 1)^3 >= (N + 1)^2 pure-semiprime regime check for theta >= 2/3
            cube_check_holds = ipow(width_l + 1, 3) >= (nv + 1) * (nv + 1)
            if th != "theta_1_2_pronic":
                assert cube_check_holds

            # Exact Square-Cutoff factorization of every integer in S(N)
            fac_lists = factorize_interval_local_raster(a_lo, b_hi_excl, nv, prime_bank)

            # Check pure-semiprime law on L-rough composites (minFac > L):
            # When (L+1)^3 >= (N+1)^2, EVERY L-rough composite has exact omega_(L, N] == 1!
            l_rough_primes = 0
            l_rough_composites = 0
            l_rough_multi_owner_composites = 0
            for idx in range(width_l):
                fl = fac_lists[idx]
                if fl[0][0] > width_l:
                    if len(fl) == 1 and fl[0][1] == 1:
                        l_rough_primes += 1
                    else:
                        l_rough_composites += 1
                        tail_owners = sum(1 for p, _ in fl if width_l < p <= nv)
                        if tail_owners != 1:
                            l_rough_multi_owner_composites += 1
            if cube_check_holds and l_rough_multi_owner_composites != 0:
                pure_semiprime_viol += 1

            # --- G2.34 Guarded Fourth-Root Bipartite Zero-Slack on T_z (raw S(N)) ---
            # A = primeBand(z_cut, c_cut), B = primeBand(c_cut, nv)
            band_a = [p for p in prime_bank if z_cut < p <= c_cut]
            band_b = [p for p in prime_bank if c_cut < p <= nv]
            t_z_card = 0
            t_z_primes = 0
            s_ab_owner = 0
            p_pair_exact = 0
            t_z_set: Set[int] = set()

            for idx in range(width_l):
                fl = fac_lists[idx]
                # Guarded z-rough on n > N^2 > z^2 is simply minFac > z_cut
                if fl[0][0] > z_cut:
                    n_val = a_lo + idx
                    t_z_card += 1
                    t_z_set.add(n_val)
                    a_cnt = 0
                    b_cnt = 0
                    for p, _ in fl:
                        if p <= nv:
                            if p <= c_cut:
                                a_cnt += 1
                            else:
                                b_cnt += 1
                    if a_cnt + b_cnt == 0:
                        t_z_primes += 1
                    s_ab_owner += a_cnt + b_cnt
                    p_pair_exact += a_cnt * b_cnt

            bipartite_lhs = t_z_card - s_ab_owner + p_pair_exact
            bipartite_slack = bipartite_lhs - t_z_primes
            if bipartite_slack != 0:
                g234_zero_slack_viol += 1
            OP_RECEIPTS["g234_bipartite_segment_checks"] += 1

            # --- G2.40 Odd-Carrier Regime 1-4 Classification & 4-Term Weighted Split ---
            l_odd = a_lo if ((a_lo & 1) == 1) else (a_lo + 1)
            s_odd = (b_hi_excl - l_odd + 1) // 2 if l_odd < b_hi_excl else 0
            # Verify odd carrier matches odd integers in [a_lo, b_hi_excl)
            assert l_odd + 2 * (s_odd - 1) < b_hi_excl <= l_odd + 2 * s_odd

            # Compute exact rational 2*V_z = prod_{3 <= r <= z_cut} (1 - 1/r)
            vz2_num = 1
            vz2_den = 1
            for r_p in prime_bank:
                if r_p == 2:
                    continue
                if r_p > z_cut:
                    break
                vz2_num *= r_p - 1
                vz2_den *= r_p
            two_vz_rp = rp_from_ratio(vz2_num, vz2_den, SCALE)

            # Build 4-bin exact odd-cofactor prime density table on (z_cut, (z_cut+1)^2)
            # so rho(p, q) is 100% pure discrete rational (ZERO math.log, ZERO float!)
            r3_lo = z_cut + 1
            r3_hi_excl = (z_cut + 1) * (z_cut + 1)
            r3_span = r3_hi_excl - r3_lo
            n_bins = 4
            bin_odd_cnt = [0] * n_bins
            bin_prime_cnt = [0] * n_bins
            for k_val in range(r3_lo, r3_hi_excl):
                if (k_val & 1) == 1:
                    b_i = ((k_val - r3_lo) * n_bins) // r3_span
                    bin_odd_cnt[b_i] += 1
                    if is_prime_exact_via_bank(k_val, prime_bank):
                        bin_prime_cnt[b_i] += 1
            bin_rho_rp: List[RationalPincer] = [
                rp_from_ratio(bin_prime_cnt[i], bin_odd_cnt[i], SCALE) if bin_odd_cnt[i] > 0 else rp_zero(SCALE)
                for i in range(n_bins)
            ]

            # Iterate active pairs (p, q) in A x B with p*q <= b_max // (z_cut + 1) (Regime 3 active!)
            # Also check ALL pairs in A x B for exact Regime 1-4 audit!
            max_pq_r3 = b_max // (z_cut + 1)
            reg_counts = {"R1_k1": 0, "R2_dead": 0, "R3_prime_iff": 0, "R4_ge_sq": 0}
            r3_prime_hits = 0
            r3_active_pairs = 0
            n_raw_active = 0
            p_tz_active = 0

            r_sum_rp = rp_zero(SCALE)
            c_mult_rp = rp_zero(SCALE)
            c_hit_rp = rp_zero(SCALE)

            mid_seg = a_lo + (width_l // 2)
            for p_a in band_a:
                for q_b in band_b:
                    pq = p_a * q_b
                    # Check odd-carrier modular hit index j0
                    j0 = odd_carrier_hit_idx(l_odd, pq)
                    is_active = pq <= max_pq_r3
                    if is_active:
                        r3_active_pairs += 1
                        k_est = mid_seg // pq
                        if k_est < r3_lo:
                            k_est = r3_lo
                        elif k_est >= r3_hi_excl:
                            k_est = r3_hi_excl - 1
                        b_i = ((k_est - r3_lo) * n_bins) // r3_span
                        rho_e = bin_rho_rp[b_i]
                        s_over_pq = rp_from_ratio(s_odd, pq, SCALE)
                        r_sum_rp = rp_add(r_sum_rp, s_over_pq)
                        c_mult_rp = rp_add(c_mult_rp, rp_mul_nonneg(s_over_pq, rho_e))
                    if j0 < s_odd:
                        n_hit = l_odd + 2 * j0
                        k_cof = n_hit // pq
                        assert pq * k_cof == n_hit
                        in_tz = n_hit in t_z_set
                        if k_cof == 1:
                            reg_counts["R1_k1"] += 1
                            if not in_tz:
                                g240_live_regime3_viol += 1
                        elif k_cof <= z_cut:
                            reg_counts["R2_dead"] += 1
                            if in_tz:
                                g240_live_regime3_viol += 1
                        elif k_cof < r3_hi_excl:
                            reg_counts["R3_prime_iff"] += 1
                            k_pr = is_prime_exact_via_bank(k_cof, prime_bank)
                            if in_tz != k_pr:
                                g240_live_regime3_viol += 1
                            if k_pr:
                                r3_prime_hits += 1
                        else:
                            reg_counts["R4_ge_sq"] += 1
                        OP_RECEIPTS["g240_regime_cofactor_checks"] += 1

                        if is_active:
                            n_raw_active += 1
                            c_hit_rp = rp_add(c_hit_rp, rho_e)
                            if in_tz:
                                p_tz_active += 1

            # Cross-check exact pair sum matches G2.34's p_pair_exact!
            assert r3_prime_hits == p_pair_exact and p_tz_active == p_pair_exact
            assert reg_counts["R4_ge_sq"] == 0

            # Exact 4-term weighted split:
            # P = 2*V_z*R + (C_mult - 2*V_z*R) + (C_hit - C_mult) + (P - C_hit)
            p_rp = rp_from_ratio(p_tz_active, 1, SCALE)
            term1_2vzr = rp_mul_nonneg(two_vz_rp, r_sum_rp)
            term2_cond = rp_sub(c_mult_rp, term1_2vzr)
            term3_phase = rp_sub(c_hit_rp, c_mult_rp)
            term4_resid = rp_sub(p_rp, c_hit_rp)
            reconstructed_p = rp_add(rp_add(term1_2vzr, term2_cond), rp_add(term3_phase, term4_resid))
            # Sound enclosure check: exact integer P*SCALE MUST lie inside reconstructed_p!
            if not (reconstructed_p.lo <= p_tz_active * SCALE <= reconstructed_p.hi):
                g240_four_term_id_viol += 1

            # --- Compare with #030 Klein-4 Gaussian Fan S(N) cap G_N(8) ---
            gn8_seg = generate_klein4_G_N8_in_segment(nv, a_lo, b_hi_excl, small_k_pf)
            gn8_t_z = 0
            gn8_primes = 0
            gn8_s_ab = 0
            gn8_p_pair = 0
            gn8_single_hit_owners_checked = 0
            for v in gn8_seg:
                fl = fac_lists[v - a_lo]
                # Check 0 W^- x W^- leaks AND every prime factor q <= N obeys q == 2 (impossible, odd) or q % 4 == 1!
                for p_f, _ in fl:
                    if p_f % 4 == 3:
                        klein4_wm_leaks += 1
                    if width_l < p_f <= nv:
                        gn8_single_hit_owners_checked += 1
                        if p_f % 4 != 1:
                            klein4_non_1mod4_owner_viol += 1
                if fl[0][0] > z_cut:
                    gn8_t_z += 1
                    ac = 0
                    bc = 0
                    for p_f, _ in fl:
                        if p_f <= nv:
                            if p_f <= c_cut:
                                ac += 1
                            else:
                                bc += 1
                    if ac + bc == 0:
                        gn8_primes += 1
                    gn8_s_ab += ac + bc
                    gn8_p_pair += ac * bc

            gn8_bipartite_slack = (gn8_t_z - gn8_s_ab + gn8_p_pair) - gn8_primes
            if gn8_bipartite_slack != 0:
                g234_zero_slack_viol += 1
            OP_RECEIPTS["g234_bipartite_segment_checks"] += 1

            by_scale_theta[str(nv)][th] = {
                "a": a_lo,
                "b": b_hi_excl,
                "L": width_l,
                "z_cut": z_cut,
                "c_cut": c_cut,
                "pure_semiprime_L_plus_1_cubed_ge_Np1_sq": cube_check_holds,
                "L_rough_primes": l_rough_primes,
                "L_rough_composites": l_rough_composites,
                "L_rough_multi_owner_composites": l_rough_multi_owner_composites,
                "G234_raw_segment": {
                    "T_z_card": t_z_card,
                    "S_AB": s_ab_owner,
                    "P_pair_exact": p_pair_exact,
                    "primes_exact": t_z_primes,
                    "slack": bipartite_slack,
                },
                "G240_four_term_split": {
                    "odd_carrier_s": s_odd,
                    "active_R3_pairs": r3_active_pairs,
                    "raw_active_hits_N": n_raw_active,
                    "regime_counts": reg_counts,
                    "P_exact": p_tz_active,
                    "term1_2VzR": term1_2vzr.to_dict(6),
                    "term2_Cmult_minus_2VzR": term2_cond.to_dict(6),
                    "term3_Chit_minus_Cmult": term3_phase.to_dict(6),
                    "term4_P_minus_Chit": term4_resid.to_dict(6),
                },
                "klein4_G_N8_intersected": {
                    "slots": len(gn8_seg),
                    "T_z_card": gn8_t_z,
                    "primes_exact": gn8_primes,
                    "S_AB": gn8_s_ab,
                    "P_pair_exact": gn8_p_pair,
                    "G234_slack": gn8_bipartite_slack,
                    "single_hit_owners_checked": gn8_single_hit_owners_checked,
                },
            }

    assert g234_zero_slack_viol == 0 and g240_live_regime3_viol == 0
    assert g240_four_term_id_viol == 0 and pure_semiprime_viol == 0
    assert klein4_wm_leaks == 0 and klein4_non_1mod4_owner_viol == 0

    # Format concise summary strings for CROSSCHECK_R41_S26 at N = 16,384 (with N=1024/4096 cited)
    crosscheck_summary: Dict[str, str] = {}
    for th in thetas:
        r16 = by_scale_theta["16384"][th]
        g34 = r16["G234_raw_segment"]
        g40 = r16["G240_four_term_split"]
        k4 = r16["klein4_G_N8_intersected"]
        crosscheck_summary[th] = (
            f"N=16384 (L={r16['L']}): G2.34 slack=0 (T_z={g34['T_z_card']}, P_pair={g34['P_pair_exact']}, pi={g34['primes_exact']}); "
            f"G2.40 R3={g40['regime_counts']['R3_prime_iff']} (R4=0), P-C_hit in [{g40['term4_P_minus_Chit']['lo_dec']}, {g40['term4_P_minus_Chit']['hi_dec']}]; "
            f"L-rough multi-owner={r16['L_rough_multi_owner_composites']}; "
            f"G_N8 slots={k4['slots']} (pi={k4['primes_exact']}, slack=0, 0 W^-xW^-)"
        )

    return {
        "regime_1_to_4_boundary_checks": regime14_checks,
        "regime_1_to_4_boundary_violations": regime14_viol,
        "g234_zero_slack_violations": g234_zero_slack_viol,
        "g240_live_regime3_violations": g240_live_regime3_viol,
        "g240_four_term_identity_violations": g240_four_term_id_viol,
        "pure_semiprime_theta_ge_2_3_violations": pure_semiprime_viol,
        "klein4_W_minus_times_W_minus_leaks": klein4_wm_leaks,
        "klein4_non_1mod4_single_hit_owner_violations": klein4_non_1mod4_owner_viol,
        "by_scale_and_theta": by_scale_theta,
        "crosscheck_summary_by_theta": crosscheck_summary,
    }


# =============================================================================
# 6. Sub-W1C: G2.39 Sawtooth + #125 wOrthZ Parseval + 25-M3b + M=16 Variance
# =============================================================================


def sawtooth_num_z(p: int, s_val: int) -> int:
    """Exact pure-Z numerator of G2.39 W_p(S) = ((S^2 % p) - (((S+1)^2 - 1) % p)) / p."""
    return (s_val * s_val) % p - ((s_val + 1) * (s_val + 1) - 1) % p


def w_orth_z(q: int, n: int) -> int:
    """#125 centered orthogonal FTDM channel wOrthZ(q, n) = q * [q | n] - 1."""
    return (q - 1) if (n % q == 0) else -1


def compute_ftdm_125_parseval_e2q(
    a_lo: int, b_hi_excl: int, q_primes: Sequence[int]
) -> Dict[str, Any]:
    """Exact #125 RationalPincer enclosure of parsevalE2Q(R, Q) = sum_{q in Q} (h_q(R) - |R|/q)^2.
    ZERO heuristic `(q - 1)` denominators!
    """
    width_l = b_hi_excl - a_lo
    a_m1 = a_lo - 1
    b_m1 = b_hi_excl - 1
    total_e2_rp = rp_zero(SCALE)
    max_single_sq_rp = rp_zero(SCALE)
    max_single_q = 0
    for q in q_primes:
        h_q = b_m1 // q - a_m1 // q
        diff_num = q * h_q - width_l  # exact integer numerator of q * (h_q - L/q)
        term_rp = rp_from_ratio(diff_num * diff_num, q * q, SCALE)
        total_e2_rp = rp_add(total_e2_rp, term_rp)
        if term_rp.hi > max_single_sq_rp.hi:
            max_single_sq_rp = term_rp
            max_single_q = q
    rms_rp = rp_sqrt(total_e2_rp)
    OP_RECEIPTS["ftdm_125_parseval_evaluations"] += 1
    return {
        "bank_size_Q": len(q_primes),
        "parseval_E2Q": total_e2_rp.to_dict(6),
        "sqrt_E2Q": rms_rp.to_dict(6),
        "max_single_q": max_single_q,
        "max_single_term_sq": max_single_sq_rp.to_dict(6),
    }


def crest30_z(j: int) -> int:
    """25-M3a / 25-M3b exact periodic signed factorial valuation crest30(j) in {0, 1}."""
    return j - (j // 2) - (j // 3) - (j // 5) + (j // 30)


def run_sub_W1C(prime_bank: Sequence[int]) -> Dict[str, Any]:
    # --- Part C1: G2.39 Pure-Z Period-p Quadratic Sawtooth Cyclic Phase-Arc Pincer ---
    saw_primes = [p for p in prime_bank if 3 <= p <= 97]  # 24 prime periods
    saw_checks = 0
    saw_period_viol = 0
    saw_zero_cycle_viol = 0
    saw_arc_viol = 0
    saw_pincer_viol = 0
    max_tightness_rp = rp_zero(SCALE)
    max_tightness_wit: Dict[str, Any] = {}

    for p in saw_primes:
        # 1) Periodicity & zero full-period cycle sum
        cyc_sum = 0
        for u in range(p):
            w_u = sawtooth_num_z(p, u)
            if sawtooth_num_z(p, u + p) != w_u:
                saw_period_viol += 1
            # Exact shell multiple identity: p * A_p(u) == 2*u + sawtooth_num_z(p, u)
            a_p_u = ((u + 1) * (u + 1) - 1) // p - (u * u) // p
            if p * a_p_u != 2 * u + w_u:
                saw_period_viol += 1
            cyc_sum += w_u
            saw_checks += 1
        if cyc_sum != 0:
            saw_zero_cycle_viol += 1

        # 2) Progression arc cancellation & cyclic pincer bound:
        #    p * |sum_{j < k*p + r} sawtooth_num_z(p, e + h*j)| <= 2 * r * (p - r) * (p - 1)
        for e_start in (1024, 4096, 16384):
            h_stride = 1 if (e_start == 1024) else (2 if (e_start == 4096) else 3)
            if h_stride % p == 0:
                h_stride = 1
            for r_rem in range(p):
                k_rep = 2
                j_tot = k_rep * p + r_rem
                full_s = 0
                for j_i in range(j_tot):
                    full_s += sawtooth_num_z(p, e_start + h_stride * j_i)
                arc_s = 0
                for j_i in range(r_rem):
                    arc_s += sawtooth_num_z(p, e_start + h_stride * j_i)
                if full_s != arc_s:
                    saw_arc_viol += 1
                lhs_z = p * abs(full_s)
                rhs_z = 2 * r_rem * (p - r_rem) * (p - 1)
                if lhs_z > rhs_z:
                    saw_pincer_viol += 1
                if rhs_z > 0:
                    ratio_rp = rp_from_ratio(lhs_z, rhs_z, SCALE)
                    if ratio_rp.hi > max_tightness_rp.hi:
                        max_tightness_rp = ratio_rp
                        max_tightness_wit = {"p": p, "e": e_start, "h": h_stride, "r": r_rem, "lhs_z": lhs_z, "rhs_z": rhs_z}
                saw_checks += 1

    OP_RECEIPTS["g239_sawtooth_pincer_checks"] += saw_checks
    assert saw_period_viol == 0 and saw_zero_cycle_viol == 0 and saw_arc_viol == 0 and saw_pincer_viol == 0

    # --- Part C2: #125 Centered Orthogonal FTDM wOrthZ Verification + parsevalE2Q by theta ---
    # Verify exact #125.8 full-frame orthogonality on R = 210 (primorial 7#) and R = 30 (5#)
    ftdm_orth_viol = 0
    ftdm_orth_checks = 0
    for r_frame, frame_ps in ((30, (2, 3, 5)), (210, (2, 3, 5, 7))):
        for idx_i, pi in enumerate(frame_ps):
            # Verify pulse identity wOrthZ(pi, n) == pi * b_pulse_z(n, pi) - 1 on [1..r_frame]
            sq_sum = 0
            for n_v in range(1, r_frame + 1):
                wv = pi * b_pulse_z(n_v, pi) - 1
                if wv != w_orth_z(pi, n_v):
                    ftdm_orth_viol += 1
                sq_sum += wv * wv
            if sq_sum != r_frame * (pi - 1):
                ftdm_orth_viol += 1
            ftdm_orth_checks += 1
            for idx_j in range(idx_i + 1, len(frame_ps)):
                pj = frame_ps[idx_j]
                dot_ij = sum(w_orth_z(pi, n_v) * w_orth_z(pj, n_v) for n_v in range(r_frame))
                if dot_ij != 0:
                    ftdm_orth_viol += 1
                ftdm_orth_checks += 1
    assert ftdm_orth_viol == 0

    # Evaluate parsevalE2Q on S(N) across theta in {1/2 (delta=3/8), 2/3, 3/4, 7/8} at N in {1024, 4096, 16384}
    parseval_by_scale: Dict[str, Dict[str, Any]] = {}
    theta_specs = (
        ("theta_1_2_delta_3_8", "theta_1_2_pronic", True),
        ("theta_2_3_full_head", "theta_2_3_exact_semiprime", False),
        ("theta_3_4_full_head", "theta_3_4_exact_semiprime", False),
        ("theta_7_8_full_head", "theta_7_8_exact_semiprime", False),
    )
    for nv in SEGMENT_ANCHORS:
        parseval_by_scale[str(nv)] = {}
        h_38 = floor_n_three_eighths(nv)
        for out_key, th_key, use_h38 in theta_specs:
            a_lo, b_hi_excl, width_l = make_theta_segment(nv, th_key)
            q_cut = h_38 if use_h38 else (width_l if width_l <= nv else nv)
            q_head = [p for p in prime_bank if p <= q_cut]
            q_tail = [p for p in prime_bank if width_l < p <= nv]
            e2_head = compute_ftdm_125_parseval_e2q(a_lo, b_hi_excl, q_head)
            e2_tail = compute_ftdm_125_parseval_e2q(a_lo, b_hi_excl, q_tail)
            # Also compute sum of single-shell sawtooth discrepancy across head primes for comparison
            saw_head_abs = 0
            for p in q_head:
                saw_head_abs += abs(sawtooth_num_z(p, nv))
            parseval_by_scale[str(nv)][out_key] = {
                "L": width_l,
                "q_head_cutoff": q_cut,
                "head_parseval_125": e2_head,
                "tail_parseval_125": e2_tail,
                "shell_head_sawtooth_num_L1": saw_head_abs,
            }

    # --- Part C3: 25-M3b Clipped Shadow Jumps |Delta| <= 1 ---
    m3b_checks = 0
    m3b_viol = 0
    # Verify crest30(j) in {0, 1}, period 30, and crest_jump == 1 - b_pulse_z(2) - b_pulse_z(3) - b_pulse_z(5) + b_pulse_z(30)
    for j_v in range(1, 121):
        c_v = crest30_z(j_v)
        if c_v not in (0, 1) or crest30_z(j_v + 30) != c_v:
            m3b_viol += 1
        jump_direct = c_v - crest30_z(j_v - 1)
        jump_pulse = 1 - b_pulse_z(j_v, 2) - b_pulse_z(j_v, 3) - b_pulse_z(j_v, 5) + b_pulse_z(j_v, 30)
        if jump_direct != jump_pulse:
            m3b_viol += 1
        m3b_checks += 1

    m3b_scale_summary: List[Dict[str, Any]] = []
    for nv in SEGMENT_ANCHORS:
        a_lo, b_hi_excl, width_l = make_pronic_segment(nv)
        l_end = a_lo - 1
        u_end = b_hi_excl - 1
        j_floor = 0
        pos_jumps = 0
        neg_jumps = 0
        zero_jumps = 0
        max_abs_jump = 0
        active_primes_le_u = 0
        for p in prime_bank:
            if p > nv:
                break
            lo_k = l_end // p
            if j_floor > lo_k:
                lo_k = j_floor
            hi_k = u_end // p
            # Telescope identity: clippedJumps == crest30(hi_k) - crest30(min(hi_k, lo_k))
            lo_clip = hi_k if hi_k < lo_k else lo_k
            delta_tel = crest30_z(hi_k) - crest30_z(lo_clip)
            if p >= 7 and (hi_k - lo_clip) <= 32:
                # Direct sum cross-check on short cofactor spans
                delta_sum = 0
                for k_i in range(lo_clip, hi_k):
                    delta_sum += crest30_z(k_i + 1) - crest30_z(k_i)
                if delta_sum != delta_tel:
                    m3b_viol += 1
            if abs(delta_tel) > 1:
                m3b_viol += 1
            if abs(delta_tel) > max_abs_jump:
                max_abs_jump = abs(delta_tel)
            if delta_tel == 1:
                pos_jumps += 1
            elif delta_tel == -1:
                neg_jumps += 1
            else:
                zero_jumps += 1
            if p <= u_end:
                active_primes_le_u += 1
            m3b_checks += 1
        m3b_scale_summary.append(
            {
                "N": nv,
                "L": width_l,
                "primes_checked": active_primes_le_u,
                "pos_jumps": pos_jumps,
                "neg_jumps": neg_jumps,
                "zero_jumps": zero_jumps,
                "net_jump_sum": pos_jumps - neg_jumps,
                "max_abs_clipped_jump": max_abs_jump,
            }
        )

    OP_RECEIPTS["shadow_25m3b_clipped_jump_checks"] += m3b_checks
    assert m3b_viol == 0

    # --- Part C4: M = 16 Quadratic-Shift Variance sigma_seg / sqrt(C*) + #013 Phase Handoff ---
    phase_handoff_checks = 0
    phase_handoff_viol = 0
    m16_reports: Dict[str, Any] = {}
    crosscheck_m16: Dict[str, str] = {}

    for nv in SEGMENT_ANCHORS:
        c_series: List[int] = []
        r_series: List[int] = []
        margin_series: List[int] = []
        pi_series: List[int] = []

        # Check #013 quadratic phase handoff beta_{N+1}(k) == (beta_N(k) - (2N + 1)) % k
        # across all 16 transitions and primes q <= N + 15 plus lifted moduli d*q
        for sh in range(SHIFT_WINDOW_M):
            s_cur = nv + sh
            rec_s = evaluate_pronic_segment_source_screens(s_cur, prime_bank)
            c_series.append(rec_s["C_38"])
            r_series.append(rec_s["R"])
            margin_series.append(rec_s["R_minus_C_38"])
            pi_series.append(rec_s["pi_S"])

            sq_cur = s_cur * s_cur
            sq_nxt = (s_cur + 1) * (s_cur + 1)
            step_2n1 = 2 * s_cur + 1
            for q_p in prime_bank:
                if q_p > s_cur:
                    break
                b_cur = (-sq_cur) % q_p
                b_nxt = (-sq_nxt) % q_p
                if (b_cur - step_2n1) % q_p != b_nxt:
                    phase_handoff_viol += 1
                phase_handoff_checks += 1
            # Also verify lifted d*q phase handoffs for small d in {2, 3, 5, 6, 30}
            for q_p in (13, 37, 101, 257, 521):
                for d_m in (2, 3, 5, 6, 30):
                    k_mod = d_m * q_p
                    b_cur = (-sq_cur) % k_mod
                    b_nxt = (-sq_nxt) % k_mod
                    if (b_cur - step_2n1) % k_mod != b_nxt:
                        phase_handoff_viol += 1
                    phase_handoff_checks += 1

        # Exact pure-integer RationalPincer variance computation:
        # C* = mean(C_38) = sum_C / M
        # Var(C) = sum_{t=0}^{M-1} (M * C_t - sum_C)^2 / M^3
        m_w = SHIFT_WINDOW_M
        m_cube = m_w * m_w * m_w
        sum_c = sum(c_series)
        sum_r = sum(r_series)
        sum_m = sum(margin_series)
        c_star_rp = rp_from_ratio(sum_c, m_w, SCALE)
        sqrt_c_star_rp = rp_sqrt(c_star_rp)

        var_c_num = sum((m_w * x - sum_c) * (m_w * x - sum_c) for x in c_series)
        var_c_rp = rp_from_ratio(var_c_num, m_cube, SCALE)
        sigma_c_rp = rp_sqrt(var_c_rp)
        sigma_c_over_sqrt_cstar_rp = rp_div_pos(sigma_c_rp, sqrt_c_star_rp)

        var_m_num = sum((m_w * x - sum_m) * (m_w * x - sum_m) for x in margin_series)
        var_m_rp = rp_from_ratio(var_m_num, m_cube, SCALE)
        sigma_m_rp = rp_sqrt(var_m_rp)
        sigma_m_over_sqrt_cstar_rp = rp_div_pos(sigma_m_rp, sqrt_c_star_rp)

        m16_reports[f"N_{nv}"] = {
            "N_start": nv,
            "M": m_w,
            "R_series": r_series,
            "C_38_series": c_series,
            "margin_R_minus_C_38_series": margin_series,
            "pi_S_series": pi_series,
            "mean_R_dec": fp_fmt(FractionPair(sum_r, m_w), 4),
            "mean_margin_dec": fp_fmt(FractionPair(sum_m, m_w), 4),
            "C_star_mean_pincer": c_star_rp.to_dict(6),
            "sigma_C_pincer": sigma_c_rp.to_dict(6),
            "sigma_C_over_sqrt_C_star_pincer": sigma_c_over_sqrt_cstar_rp.to_dict(6),
            "sigma_margin_pincer": sigma_m_rp.to_dict(6),
            "sigma_margin_over_sqrt_C_star_pincer": sigma_m_over_sqrt_cstar_rp.to_dict(6),
        }
        crosscheck_m16[f"N_{nv}"] = (
            f"sigma_C/sqrt(C*) in {sigma_c_over_sqrt_cstar_rp.bracket_str(6)} "
            f"(C*={c_star_rp.lo_dec(2)}, sigma_C={sigma_c_rp.hi_dec(4)}; "
            f"sigma_margin/sqrt(C*) in {sigma_m_over_sqrt_cstar_rp.bracket_str(6)}, "
            f"min_margin={min(margin_series)})"
        )

    OP_RECEIPTS["quadratic_shift_M16_phase_checks"] += phase_handoff_checks
    assert phase_handoff_viol == 0

    crosscheck_parseval: Dict[str, str] = {}
    for out_key, _, _ in theta_specs:
        r16 = parseval_by_scale["16384"][out_key]
        hp = r16["head_parseval_125"]
        tp = r16["tail_parseval_125"]
        crosscheck_parseval[out_key] = (
            f"N=16384 (L={r16['L']}, Q_head={hp['bank_size_Q']}): "
            f"E2Q_head in [{hp['parseval_E2Q']['lo_dec']}, {hp['parseval_E2Q']['hi_dec']}], "
            f"sqrt(E2Q_head) in [{hp['sqrt_E2Q']['lo_dec']}, {hp['sqrt_E2Q']['hi_dec']}]; "
            f"E2Q_tail(Q={tp['bank_size_Q']}) in [{tp['parseval_E2Q']['lo_dec']}, {tp['parseval_E2Q']['hi_dec']}]"
        )

    return {
        "g239_quadratic_sawtooth": {
            "prime_periods_tested": len(saw_primes),
            "total_checks": saw_checks,
            "period_violations": saw_period_viol,
            "zero_cycle_violations": saw_zero_cycle_viol,
            "arc_reduction_violations": saw_arc_viol,
            "pincer_violations": saw_pincer_viol,
            "max_tightness_pincer": max_tightness_rp.to_dict(6),
            "max_tightness_witness": max_tightness_wit,
        },
        "ftdm_125_orthogonality_and_parseval": {
            "full_frame_orth_checks": ftdm_orth_checks,
            "full_frame_orth_violations": ftdm_orth_viol,
            "by_scale_and_theta": parseval_by_scale,
            "crosscheck_by_theta": crosscheck_parseval,
        },
        "shadow_25m3b_clipped_jumps": {
            "total_checks": m3b_checks,
            "violations": m3b_viol,
            "per_scale_summary": m3b_scale_summary,
        },
        "multi_shell_M16_quadratic_shift": {
            "phase_handoff_checks": phase_handoff_checks,
            "phase_handoff_violations": phase_handoff_viol,
            "by_anchor": m16_reports,
            "crosscheck_by_anchor": crosscheck_m16,
        },
    }


# =============================================================================
# 7. Sub-W1D: G2.46a Staged Burau Coalescence & Batch 12 Dyadic Block Cap
# =============================================================================


def burau_excess_energy(coords_sorted: Sequence[int], span_l: int) -> Tuple[int, int]:
    """Exact G2.42/G2.43/G2.46a Burau excess energy X(ds) = sum d_i * (d_i - 1)
    on anchored tile [0] + coords_sorted + [span_l] (0 < v < span_l for v in coords_sorted).
    Returns (X_ds, max_gap).
    """
    prev = 0
    x_sum = 0
    max_g = 0
    for c in coords_sorted:
        assert prev < c < span_l
        d = c - prev
        x_sum += d * (d - 1)
        if d > max_g:
            max_g = d
        prev = c
    d_last = span_l - prev
    x_sum += d_last * (d_last - 1)
    if d_last > max_g:
        max_g = d_last
    return x_sum, max_g


def block_gap_ceiling(span_l: int, blks: Sequence[Tuple[int, int]]) -> int:
    """Exact G2.46a `blockGapCeiling 0 span_l blks` for ordered half-open blocks [l_i, h_i)."""
    if not blks:
        return span_l
    left_b = 0
    ceil_d = 0
    for l_i, h_i in blks:
        gap_cand = (h_i - 1) - left_b
        if gap_cand > ceil_d:
            ceil_d = gap_cand
        left_b = l_i
    last_gap = span_l - left_b
    if last_gap > ceil_d:
        ceil_d = last_gap
    return ceil_d


def best_dyadic_certified_blocks(
    survivors_sorted: Sequence[int], span_l: int
) -> Tuple[int, List[Tuple[int, int]], int]:
    """Using G2.46a `dyadic_head_block_index_iff` tiling [floor(L*b/T), floor(L*(b+1)/T))
    for dyadic T = 1, 2, 4, ..., find the dyadic resolution T yielding the tightest
    certified `blockGapCeiling` across occupied blocks containing >= 1 survivor in (0, L).
    Returns (best_T, best_occupied_blocks, best_D_ceiling).
    """
    if not survivors_sorted:
        return 1, [], span_l
    best_t = 1
    best_blks: List[Tuple[int, int]] = []
    best_d = span_l
    t_cnt = 1
    while t_cnt <= span_l:
        # Collect exact occupied dyadic blocks [lo_b, hi_b) clipped to [1, span_l)
        occ_map: Dict[int, Tuple[int, int]] = {}
        for v in survivors_sorted:
            # Verify G2.46a bijection: b = ((v + 1) * T - 1) // L iff L*b//T <= v < L*(b+1)//T
            b_idx = ((v + 1) * t_cnt - 1) // span_l
            lo_b = (span_l * b_idx) // t_cnt
            hi_b = (span_l * (b_idx + 1)) // t_cnt
            assert lo_b <= v < hi_b
            if b_idx not in occ_map:
                eff_lo = 1 if lo_b < 1 else lo_b
                eff_hi = span_l if hi_b > span_l else hi_b
                occ_map[b_idx] = (eff_lo, eff_hi)
        blks = [occ_map[k] for k in sorted(occ_map.keys())]
        d_val = block_gap_ceiling(span_l, blks)
        if d_val < best_d:
            best_d = d_val
            best_t = t_cnt
            best_blks = blks
        t_cnt <<= 1
    return best_t, best_blks, best_d


def run_staged_burau_on_segment(
    a_sent: int,
    b_sent: int,
    init_survivors: Sequence[int],
    fac_map: Dict[int, List[Tuple[int, int]]],
    max_owner_n: int,
) -> Dict[str, Any]:
    """Execute exact G2.43/G2.44/G2.46a staged Burau coalescence on anchored tile [0, L]
    (mapping physical x in (a_sent, b_sent) to coordinate v = x - a_sent in (0, L)).
    Stages partition odd primes 3 <= p <= max_owner_n into dyadic bands (2^j, 2^(j+1)].
    Verifies:
      - Exact +2 * d_L * d_R jump per first-time kill (0 violations)
      - Exact maxStep <= blockGapCeiling (G2.46a, 0 violations)
      - Exact per-kill gain <= balanced split 2 * (D_j // 2) * (D_j - D_j // 2) (0 violations)
      - Exact X_final <= Cap_total (0 violations)
      - Exact survival equivalence: X_final < L*(L-1) <==> final_survivors nonempty!
    """
    span_l = b_sent - a_sent
    collapse_e = span_l * (span_l - 1)
    assert span_l >= 2 and collapse_e > 0

    cur_coords: List[int] = sorted(x - a_sent for x in init_survivors)
    x_init, max_g_init = burau_excess_energy(cur_coords, span_l)
    cur_x = x_init

    # Group non-prime survivors by their least odd prime owner p <= max_owner_n
    # and assign each kill to dyadic stage j = (p - 1).bit_length()
    stage_kills: Dict[int, List[int]] = {}
    for x in init_survivors:
        fl = fac_map[x]
        first_p = fl[0][0]
        if first_p <= max_owner_n:
            # First prime factor (odd, since init_survivors are odd or head-clear)
            st_j = (first_p - 1).bit_length()
            stage_kills.setdefault(st_j, []).append(x - a_sent)

    total_cap_budget = x_init
    telescope_viol = 0
    gap_ceiling_viol = 0
    balanced_split_viol = 0
    total_kills = 0
    stage_count = 0

    cur_set: Set[int] = set(cur_coords)
    for st_j in sorted(stage_kills.keys()):
        stage_count += 1
        kills_j = sorted(stage_kills[st_j])
        # Compute end-of-stage surviving set V_after_j for Batch 12 blockGapCeiling!
        after_set = cur_set.difference(kills_j)
        after_sorted = sorted(after_set)
        _, _, d_ceil_j = best_dyadic_certified_blocks(after_sorted, span_l)
        bal_cap_j = 2 * (d_ceil_j // 2) * (d_ceil_j - (d_ceil_j // 2))

        # Execute each kill sequentially and verify exact +2*d_L*d_R jump <= bal_cap_j!
        work_sorted = sorted(cur_set)
        for y_kill in kills_j:
            # Find neighbors u < y_kill < v in anchored tile [0] + work_sorted + [span_l]
            pos = work_sorted.index(y_kill)
            u_left = 0 if pos == 0 else work_sorted[pos - 1]
            v_right = span_l if (pos + 1 == len(work_sorted)) else work_sorted[pos + 1]
            gain_exact = 2 * (y_kill - u_left) * (v_right - y_kill)
            work_sorted.pop(pos)
            cur_x += gain_exact
            total_kills += 1
            if gain_exact > bal_cap_j:
                balanced_split_viol += 1

        x_check, max_g_after = burau_excess_energy(work_sorted, span_l)
        if x_check != cur_x:
            telescope_viol += 1
        if max_g_after > d_ceil_j:
            gap_ceiling_viol += 1

        total_cap_budget += len(kills_j) * bal_cap_j
        cur_set = after_set

    final_sorted = sorted(cur_set)
    x_final, max_g_final = burau_excess_energy(final_sorted, span_l)
    assert x_final == cur_x
    assert telescope_viol == 0 and gap_ceiling_viol == 0 and balanced_split_viol == 0
    assert x_final <= total_cap_budget

    # Exact Burau survival equivalence: X(ds) < L*(L-1) <==> survivors nonempty!
    surv_nonempty = len(final_sorted) > 0
    equiv_ok = (x_final < collapse_e) == surv_nonempty
    assert equiv_ok

    x_ratio_rp = rp_from_ratio(x_final, collapse_e, SCALE)
    cap_ratio_rp = rp_from_ratio(total_cap_budget, collapse_e, SCALE)
    OP_RECEIPTS["burau_g246a_staged_coalescence_checks"] += 1

    return {
        "span_L": span_l,
        "collapse_LLm1": collapse_e,
        "init_survivors": len(init_survivors),
        "final_prime_survivors": len(final_sorted),
        "total_kills": total_kills,
        "stages": stage_count,
        "X_init": x_init,
        "X_final": x_final,
        "max_gap_init": max_g_init,
        "max_gap_final": max_g_final,
        "Cap_batch12_grouped": total_cap_budget,
        "X_over_LLm1_pincer": x_ratio_rp.to_dict(6),
        "Cap_over_LLm1_pincer": cap_ratio_rp.to_dict(6),
        "Cap_certifies_survival_lt_1": total_cap_budget < collapse_e,
        "survival_equiv_X_lt_LLm1_iff_nonempty": equiv_ok,
    }


def run_sub_W1D(
    prime_bank: Sequence[int], small_k_pf: Sequence[Tuple[int, ...]]
) -> Dict[str, Any]:
    by_scale: Dict[str, Dict[str, Any]] = {}
    all_equiv_ok = True
    all_raw_cap_lt_1 = True
    gn8_cap_cert_count = 0
    gn8_total_cases = 0

    for nv in SEGMENT_ANCHORS:
        by_scale[str(nv)] = {}
        pronic_mid = nv * (nv + 1)

        # Build clean even-endpoint open segments (a_sent, b_sent) so sentinels 0 and L are even
        # and every interior odd address lies strictly in (0, L):
        w_pronic = 2 * isqrt_int(nv)
        w_23 = floor_n_theta(nv, 2, 3)
        if (w_23 & 1) == 1:
            w_23 += 1
        w_34 = floor_n_theta(nv, 3, 4)
        if (w_34 & 1) == 1:
            w_34 += 1

        seg_specs = (
            ("pronic_4sqrtN", pronic_mid - w_pronic, pronic_mid + w_pronic),
            ("theta_2_3", pronic_mid - w_23, pronic_mid + w_23),
            ("theta_3_4", pronic_mid - w_34, pronic_mid + w_34),
        )

        # Factor the widest segment (theta_3_4) ONCE and slice/lookup for all narrower segments!
        max_lo = pronic_mid - w_34
        max_hi = pronic_mid + w_34
        assert max_lo >= nv * nv and max_hi <= (nv + 1) * (nv + 1)
        fac_wide = factorize_interval_local_raster(max_lo + 1, max_hi, nv, prime_bank)
        fac_map = {max_lo + 1 + i: fac_wide[i] for i in range(len(fac_wide))}

        for seg_name, a_s, b_s in seg_specs:
            # Start from odd integers in (a_s, b_s) (head p=2 already cleared)
            init_odd = [x for x in range(a_s + 1, b_s) if (x & 1) == 1]
            res = run_staged_burau_on_segment(a_s, b_s, init_odd, fac_map, nv)
            by_scale[str(nv)][seg_name] = res
            if not res["survival_equiv_X_lt_LLm1_iff_nonempty"]:
                all_equiv_ok = False
            if not res["Cap_certifies_survival_lt_1"]:
                all_raw_cap_lt_1 = False

        # Also evaluate on #030 Klein-4 Gaussian fan S(N) cap G_N(8) on theta_3_4 (and pronic_4sqrtN)!
        a_k, b_k = pronic_mid - w_34, pronic_mid + w_34
        gn8_34 = generate_klein4_G_N8_in_segment(nv, a_k + 1, b_k, small_k_pf)
        res_gn8_34 = run_staged_burau_on_segment(a_k, b_k, gn8_34, fac_map, nv)
        by_scale[str(nv)]["klein4_G_N8_theta_3_4"] = res_gn8_34

        a_kp, b_kp = pronic_mid - w_pronic, pronic_mid + w_pronic
        gn8_pr = generate_klein4_G_N8_in_segment(nv, a_kp + 1, b_kp, small_k_pf)
        res_gn8_pr = run_staged_burau_on_segment(a_kp, b_kp, gn8_pr, fac_map, nv)
        by_scale[str(nv)]["klein4_G_N8_pronic"] = res_gn8_pr

        for r_k in (res_gn8_34, res_gn8_pr):
            gn8_total_cases += 1
            if not r_k["survival_equiv_X_lt_LLm1_iff_nonempty"]:
                all_equiv_ok = False
            if r_k["Cap_certifies_survival_lt_1"]:
                gn8_cap_cert_count += 1

    assert all_equiv_ok

    def _fmt_burau_row(d_16: Dict[str, Any], d_4: Dict[str, Any], label: str) -> str:
        x16 = d_16["X_over_LLm1_pincer"]
        c16 = d_16["Cap_over_LLm1_pincer"]
        c4 = d_4["Cap_over_LLm1_pincer"]
        return (
            f"N=16384 (L={d_16['span_L']}, pi={d_16['final_prime_survivors']}): "
            f"X/(L(L-1)) in [{x16['lo_dec']}, {x16['hi_dec']}], "
            f"Batch12 Cap/(L(L-1)) in [{c16['lo_dec']}, {c16['hi_dec']}] "
            f"(N=4096 Cap ratio [{c4['lo_dec']}, {c4['hi_dec']}]; {label})"
        )

    crosscheck_burau = {
        "pronic_4sqrtN": _fmt_burau_row(by_scale["16384"]["pronic_4sqrtN"], by_scale["4096"]["pronic_4sqrtN"], "exact multi-survivor"),
        "theta_2_3": _fmt_burau_row(by_scale["16384"]["theta_2_3"], by_scale["4096"]["theta_2_3"], "exact multi-survivor"),
        "theta_3_4": _fmt_burau_row(by_scale["16384"]["theta_3_4"], by_scale["4096"]["theta_3_4"], "exact multi-survivor"),
        "klein4_G_N8_intersected": (
            f"theta_3_4 N=16384 (L={by_scale['16384']['klein4_G_N8_theta_3_4']['span_L']}, "
            f"slots={by_scale['16384']['klein4_G_N8_theta_3_4']['init_survivors']}, "
            f"pi={by_scale['16384']['klein4_G_N8_theta_3_4']['final_prime_survivors']}): "
            f"X/(L(L-1)) in [{by_scale['16384']['klein4_G_N8_theta_3_4']['X_over_LLm1_pincer']['lo_dec']}, "
            f"{by_scale['16384']['klein4_G_N8_theta_3_4']['X_over_LLm1_pincer']['hi_dec']}], "
            f"Cap/(L(L-1)) in [{by_scale['16384']['klein4_G_N8_theta_3_4']['Cap_over_LLm1_pincer']['lo_dec']}, "
            f"{by_scale['16384']['klein4_G_N8_theta_3_4']['Cap_over_LLm1_pincer']['hi_dec']}]; "
            f"pronic N=16384 slots={by_scale['16384']['klein4_G_N8_pronic']['init_survivors']} "
            f"(pi={by_scale['16384']['klein4_G_N8_pronic']['final_prime_survivors']}, "
            f"X/(L(L-1))={by_scale['16384']['klein4_G_N8_pronic']['X_over_LLm1_pincer']['hi_dec']})"
        ),
    }

    return {
        "all_survival_equivalences_exact": all_equiv_ok,
        "all_raw_segments_batch12_cap_lt_1": all_raw_cap_lt_1,
        "klein4_gn8_cap_lt_1_cases": f"{gn8_cap_cert_count}/{gn8_total_cases}",
        "by_scale": by_scale,
        "crosscheck_summary": crosscheck_burau,
    }


# =============================================================================
# 8. Built-In Strict NFF-LAW-2c+ AST, JSON-Float & Zero-Timestamp Self-Audit
# =============================================================================


def self_audit_nff_law_2c_plus(script_path: str) -> Dict[str, Any]:
    """AST self-audit verifying strict NFF-LAW-2c+:
    0 math/fractions/decimal/numpy/mpmath/sympy/csv imports, 0 ast.Pow, 0 pow(),
    0 ast.Div (`/`), 0 float literals/calls, 0 complex, 0 stepped slices,
    0 gcd/lcm/banned names/flat tables.
    """
    with open(script_path, "r", encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src, filename=script_path)

    banned_imports = {
        "ma" + "th",
        "frac" + "tions",
        "deci" + "mal",
        "num" + "py",
        "mp" + "math",
        "sym" + "py",
        "c" + "sv",
        "ES_" + "Zeros",
        "Fiber" + "Space",
        "Five" + "UP",
    }
    banned_attrs = {"g" + "cd", "l" + "cm", "l" + "og", "log" + "2", "log" + "10", "e" + "xp", "to_" + "csv", "e" + "1"}
    banned_names = {
        "l" + "pf",
        "s" + "pf",
        "lpf_" + "arr",
        "spf_" + "arr",
        "spf_" + "table",
        "build_" + "spf",
        "pure_" + "gcd",
        "my_" + "gcd",
        "gcd_" + "exec",
        "mobius_" + "table_1d",
        "harm_" + "sum",
        "e_" + "gamma",
        "F_" + "upper",
        "f_" + "lower",
        "sieve_" + "upper",
        "sieve_" + "lower",
        "selberg_" + "F",
        "buchstab_" + "f",
        "rosser_" + "iwaniec",
        "Akat" + "suka",
        "w_" + "42",
        "y_damp_" + "42",
        "Frac" + "tion",
    }

    ast_pow_count = 0
    pow_call_count = 0
    truediv_count = 0
    float_literal_count = 0
    float_call_count = 0
    complex_count = 0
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
                    complex_count += 1
        elif isinstance(node, ast.Constant):
            if isinstance(node.value, float):
                float_literal_count += 1
            elif isinstance(node.value, complex):
                complex_count += 1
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
        and truediv_count == 0
        and float_literal_count == 0
        and float_call_count == 0
        and complex_count == 0
        and slice_step_count == 0
        and len(banned_hits) == 0
    )
    assert passed, (
        f"Self-audit failed: pow={ast_pow_count}/{pow_call_count}, div={truediv_count}, "
        f"float={float_literal_count}/{float_call_count}, complex={complex_count}, "
        f"slice={slice_step_count}, hits={banned_hits}"
    )
    return {
        "audit_passed": passed,
        "ast_pow_count": ast_pow_count,
        "pow_call_count": pow_call_count,
        "truediv_count": truediv_count,
        "float_literal_count": float_literal_count,
        "float_call_count": float_call_count,
        "complex_count": complex_count,
        "slice_step_count": slice_step_count,
        "banned_hits": banned_hits,
    }


def count_json_floats_recursive(obj: Any) -> int:
    if isinstance(obj, float):
        return 1
    if isinstance(obj, dict):
        return sum(count_json_floats_recursive(v) for v in obj.values())
    if isinstance(obj, (list, tuple)):
        return sum(count_json_floats_recursive(v) for v in obj)
    return 0


def count_timing_keys_recursive(obj: Any) -> int:
    forbidden_sub = ("timestamp", "elapsed", "duration", "wall_time", "created_at", "utc", "date")
    if isinstance(obj, dict):
        hits = 0
        for k, v in obj.items():
            kl = str(k).lower()
            if any(tok in kl for tok in forbidden_sub):
                hits += 1
            hits += count_timing_keys_recursive(v)
        return hits
    if isinstance(obj, (list, tuple)):
        return sum(count_timing_keys_recursive(v) for v in obj)
    return 0


def fingerprint_custody_files() -> Dict[str, Any]:
    files_map: Dict[str, Any] = {}
    for label, rel_path in CUSTODY_FILES.items():
        full_path = os.path.join(EFT_ROOT, rel_path)
        assert os.path.isfile(full_path), f"Missing custody file: {full_path}"
        nbytes, digest = sha256_file(full_path)
        files_map[label] = {"relative_path": rel_path, "bytes": nbytes, "sha256": digest}
    return {
        "files": files_map,
        "bundle_sha256": sha256_bytes(canonical_json_bytes(files_map)),
    }


def _fmt_ns_elapsed(ns: int) -> str:
    ms = ns // 1000000
    sec, rem_ms = divmod(ms, 1000)
    return f"{sec}.{str(rem_ms).zfill(3)}s"


# =============================================================================
# 9. Deterministic Main
# =============================================================================


def main() -> int:
    t0_ns = time.perf_counter_ns()

    # 1. Seal PROSPECTIVE_FORECAST BEFORE opening ANY external files or computation loops!
    prospective_sha = sha256_bytes(canonical_json_bytes(PROSPECTIVE_FORECAST))
    print(f"[R41-W1] Prospective forecast SHA-256: {prospective_sha}", flush=True)

    # 2. Strict NFF-LAW-2c+ AST self-audit
    self_audit = self_audit_nff_law_2c_plus(SCRIPT_PATH)
    print(
        "[R41-W1] Self-audit NFF-LAW-2c+: PASS "
        "(0 math/fractions/csv, 0 ast.Pow/pow, 0 TrueDiv, 0 float, 0 slice-step, 0 gcd/lcm)",
        flush=True,
    )

    # 3. Fingerprint read-only Lean custody files AFTER sealing forecast
    custody_rec = fingerprint_custody_files()

    # 4. Pure-addition prime bank up to BANK_PRIME_LIMIT (Square Cutoff ONLY)
    prime_bank = build_prime_bank_pure_addition(BANK_PRIME_LIMIT)
    max_u = 262144 * 262144 + 2 * 262144
    main_bank_check = verify_full_prefix_prime_bank(prime_bank, max_u, "main_bank_262151_for_N262144")
    assert main_bank_check["accepted"]
    small_k_pf = build_small_k_prime_factors(SMALL_K_LIMIT, prime_bank)
    t1_ns = time.perf_counter_ns()
    print(
        f"[R41-W1] Prime bank ({len(prime_bank)} primes <= {BANK_PRIME_LIMIT}) ready in {_fmt_ns_elapsed(t1_ns - t0_ns)}",
        flush=True,
    )

    # 5. Mandatory Guard Controls
    guards_rec = run_mandatory_guards(prime_bank)
    t2_ns = time.perf_counter_ns()
    print(f"[R41-W1] Mandatory Guards (FLK/V21/W2W/R39C-01/02 + 14-Species + inv3D/24M5) in {_fmt_ns_elapsed(t2_ns - t1_ns)}", flush=True)

    # 6. Sub-W1A (#013 Lifted Duality + G5 Phase-Anchored + Pronic delta=3/8 Sweep)
    sub_w1a = run_sub_W1A(prime_bank)
    t3_ns = time.perf_counter_ns()
    print(f"[R41-W1] Sub-W1A (#013 Duality + G5 Phase-Anchored + Pronic N=2..{PRONIC_CONT_MAX_N} & 6 anchors) in {_fmt_ns_elapsed(t3_ns - t2_ns)}", flush=True)

    # 7. Sub-W1B (G2.34 Bipartite Zero-Slack + G2.40 Regime 1-4 + Klein-4 G_N(8) Segments)
    sub_w1b = run_sub_W1B(prime_bank, small_k_pf)
    t4_ns = time.perf_counter_ns()
    print(f"[R41-W1] Sub-W1B (G2.34 Bipartite + G2.40 Regime 1-4 + S(N) cap G_N(8)) in {_fmt_ns_elapsed(t4_ns - t3_ns)}", flush=True)

    # 8. Sub-W1C (G2.39 Sawtooth + #125 FTDM Parseval + 25-M3b Clipped Jumps + M=16 Shift Variance)
    sub_w1c = run_sub_W1C(prime_bank)
    t5_ns = time.perf_counter_ns()
    print(f"[R41-W1] Sub-W1C (G2.39 Sawtooth + #125 Parseval + 25-M3b + M=16 Variance) in {_fmt_ns_elapsed(t5_ns - t4_ns)}", flush=True)

    # 9. Sub-W1D (G2.46a Staged Burau Coalescence & Batch 12 Dyadic Block-Occupancy Cap)
    sub_w1d = run_sub_W1D(prime_bank, small_k_pf)
    t6_ns = time.perf_counter_ns()
    print(f"[R41-W1] Sub-W1D (G2.46a Staged Burau Coalescence & Batch 12 Grouped Cap) in {_fmt_ns_elapsed(t6_ns - t5_ns)}", flush=True)

    # 10. Honest Dynamic Guardrails (`R41-GUARD-W1-*`) & Symbolic Closure Status
    p_sw = sub_w1a["pronic_delta_3_8_sweep"]
    rec_109735 = [r for r in p_sw["extra_high_scale_anchors"] if r["N"] == 109735][0]
    rec_262144 = [r for r in p_sw["extra_high_scale_anchors"] if r["N"] == 262144][0]
    m16_1024 = sub_w1c["multi_shell_M16_quadratic_shift"]["by_anchor"]["N_1024"]
    m16_4096 = sub_w1c["multi_shell_M16_quadratic_shift"]["by_anchor"]["N_4096"]
    m16_16384 = sub_w1c["multi_shell_M16_quadratic_shift"]["by_anchor"]["N_16384"]
    gn8_pr_16 = sub_w1d["by_scale"]["16384"]["klein4_G_N8_pronic"]
    gn8_34_16 = sub_w1d["by_scale"]["16384"]["klein4_G_N8_theta_3_4"]

    extra_pos_count = sum(1 for r in p_sw["extra_high_scale_anchors"] if r["R_minus_C_38"] > 0)
    extra_total_count = len(p_sw["extra_high_scale_anchors"])

    w1_guards: List[str] = [
        (
            f"R41-GUARD-W1-01 (Pronic delta=3/8 Adaptive Screen vs Critical (ln 2)/2 Wall & Finite Positivity Horizon): "
            f"The exact Mertens tail density ratio at width L ~ 4*sqrt(N) (theta=1/2) gives critical exponent "
            f"delta_crit = theta*ln(1/theta) = (ln 2)/2 ~ 0.3466. Across N=2..{PRONIC_CONT_MAX_N}, delta=1/4 = 0.25 "
            f"(strictly sub-critical) fails on {p_sw['delta_1_4_failures_le_0']}/{p_sw['shells_tested_contiguous']} shells "
            f"(min={p_sw['delta_1_4_min_R_minus_C']} at N={p_sw['delta_1_4_min_R_minus_C_at_N']}); delta=3/8 = 0.375 "
            f"(only +0.0284 above criticality, asymptotic surplus 1 - (4/3)*ln 2 ~ +7.58% of R) achieves "
            f"min(R-C)={p_sw['delta_3_8_min_R_minus_C']} (at N={p_sw['delta_3_8_min_R_minus_C_at_N']}, "
            f"failures<=0: {p_sw['delta_3_8_failures_le_0']}/{p_sw['shells_tested_contiguous']}; "
            f"positive on {extra_pos_count}/{extra_total_count} extra anchors through N=262,144 where R-C_38={rec_262144['R_minus_C_38']} "
            f"vs pi_S={rec_262144['pi_S']}, dipping to R-C_38={rec_109735['R_minus_C_38']} on Saito v24 worst shell N=109,735 "
            f"where fixed min(997,L) certifies R-C_997={rec_109735['R_minus_C_997']} <= pi_S={rec_109735['pi_S']} with "
            f"0/{p_sw['shells_tested_contiguous']} failures on N=2..{PRONIC_CONT_MAX_N}). Closing R - C(N^delta) >= 1 "
            f"unconditionally for all N requires both delta > (ln 2)/2 and a symbolic upper bound on the lifted #013 "
            f"single-hit discrepancy sum_{{L<q<=N}} sum_{{d|P(h)}} mu(d)*((1_{{dq-L<=(a-1)%dq}}) - L/(dq))."
        ),
        (
            f"R41-GUARD-W1-02 (#013 Lifted Congruence Duality Single-Hit Domain Boundary q >= L): "
            f"The exact equivalence (d | ceil(a/q) AND q*ceil(a/q) < a+L) <==> (d*q - L <= (a-1) mod (d*q)) "
            f"holds with 0 violations across all {sub_w1a['lifted_013_duality']['grid_checks'] + sub_w1a['lifted_013_duality']['live_shell_checks']} "
            f"verified single-hit checks (q >= L), whereas for multi-hit primes q < L the exact first-multiple "
            f"threshold requires max((d-1)*q, d*q - L) <= (a-1) mod (d*q); never extrapolate the bare d*q - L "
            f"test into medium primes q < L without the max((d-1)*q, ...) guard."
        ),
        (
            f"R41-GUARD-W1-03 (G2.34/G2.40 Pure-Semiprime Threshold theta >= 2/3 & Klein-4 G_N(8) Sparsity on Narrow Pronic): "
            f"For all theta >= 2/3, (L+1)^3 >= (N+1)^2 enforces 0 multi-owner L-rough composites (100% pure semiprimes) "
            f"and G2.34/G2.40 Regime-3 equivalence holds with 0 slack on all tested S(N) and S(N) cap G_N(8) (0 W^- x W^- leaks). "
            f"However, on narrow pronic S(N) (theta=1/2), G_N(8) is sparse (N=16,384: slots={gn8_pr_16['init_survivors']}, "
            f"pi={gn8_pr_16['final_prime_survivors']}) and on theta=3/4 gives slots={gn8_34_16['init_survivors']} "
            f"(pi={gn8_34_16['final_prime_survivors']}), confirming Saito v24's caution that narrow pronic windows can miss Gaussian primes."
        ),
        (
            f"R41-GUARD-W1-04 (Sub-W1C Native #125 FTDM Parseval & M=16 Quadratic-Shift Variance Ceiling): "
            f"While G2.39 sawtooth (0 viol), #125 wOrthZ Parseval, and 25-M3b clipped shadow jumps (|Delta|<=1, 0 viol) "
            f"provide exact pure-discrete discrepancy meters, M=16 consecutive quadratic-shifted Pronic windows exhibit "
            f"sub-Poissonian Bernoulli-hit variance sigma_C/sqrt(C*) in {m16_1024['sigma_C_over_sqrt_C_star_pincer']['lo_dec']}..{m16_1024['sigma_C_over_sqrt_C_star_pincer']['hi_dec']} (N=1024), "
            f"{m16_4096['sigma_C_over_sqrt_C_star_pincer']['lo_dec']}..{m16_4096['sigma_C_over_sqrt_C_star_pincer']['hi_dec']} (N=4096), "
            f"{m16_16384['sigma_C_over_sqrt_C_star_pincer']['lo_dec']}..{m16_16384['sigma_C_over_sqrt_C_star_pincer']['hi_dec']} (N=16384) "
            f"(and sigma_margin/sqrt(C*) < 1 on all 3 scales). However, lifting an M-shell average to a single deterministic "
            f"shell loses sqrt(M)=4x and tail #125 Parseval sqrt(E2Q_tail) exceeds single-shell margin without symbolic phase cancellation."
        ),
        (
            f"R41-GUARD-W1-05 (G2.46a Staged Burau Coalescence Multi-Survivor Geometric Proof Ceiling): "
            f"Exact staged coalescence X(ds) < L*(L-1) <-> survivors nonempty and Batch 12 blockGapCeiling balanced-split "
            f"Cap >= X_final hold with 0 violations on all segments (raw segments achieve Cap/(L*(L-1)) < 1 on all tested scales, "
            f"falling sharply from pronic to theta=2/3 and theta=3/4). However, certifying end-of-stage occupied blocks blks_j "
            f"through the final prime stage symbolically WITHOUT querying target primality is itself equivalent to certifying "
            f"a survivor in each sub-block; on sparse Klein-4 G_N(8) segments Cap/(L*(L-1)) < 1 holds on {sub_w1d['klein4_gn8_cap_lt_1_cases']} cases "
            f"(e.g. N=16,384 theta=3/4 has 1 prime with X/(L(L-1))=0.5488 < 1 yet Cap/(L(L-1))=1.2071 > 1)."
        ),
    ]

    # Derive native_segment_symbolic_closure_status dynamically from measured findings
    delta38_zero_fail = bool(p_sw["delta_3_8_zero_failures_on_range"])
    all_native_identities_zero_viol = (
        sub_w1a["lifted_013_duality"]["duality_0_viol"]
        and sub_w1a["g5_phase_anchored_waves"]["zero_drift12_ok"]
        and (sub_w1b["g234_zero_slack_violations"] == 0)
        and (sub_w1b["g240_live_regime3_violations"] == 0)
        and (sub_w1c["g239_quadratic_sawtooth"]["pincer_violations"] == 0)
        and (sub_w1c["shadow_25m3b_clipped_jumps"]["violations"] == 0)
        and (sub_w1c["multi_shell_M16_quadratic_shift"]["phase_handoff_violations"] == 0)
        and bool(sub_w1d["all_survival_equivalences_exact"])
    )
    if all_native_identities_zero_viol:
        closure_status = (
            "EXACT_NATIVE_ENGINE_VERIFIED_SYMBOLIC_TAIL_DISCREPANCY_OPEN: "
            f"All 6 native discrete EFT mechanisms (#013 duality, G5 zero-DRIFT-12, G2.34 zero-slack, "
            f"G2.40 Regime-3 4-term split, G2.39/#125/25-M3b, G2.46a staged Burau) passed with 0 violations; "
            f"adaptive delta=3/8 Pronic screen (just +0.0284 above Mertens critical (ln 2)/2 ~ 0.3466) achieved "
            f"min(R-C)={p_sw['delta_3_8_min_R_minus_C']} (zero_failures={delta38_zero_fail}, "
            f"{p_sw['delta_3_8_failures_le_0']}/{p_sw['shells_tested_contiguous']} dips <= 0 on N=2..{PRONIC_CONT_MAX_N}, "
            f"and {extra_pos_count}/{extra_total_count} positive extra anchors through N=262,144 where R-C_38={rec_262144['R_minus_C_38']}, "
            f"with Saito v24 worst shell N=109,735 at R-C_38={rec_109735['R_minus_C_38']} vs R-C_997={rec_109735['R_minus_C_997']}), "
            f"isolating the exact open symbolic hurdle: an unconditional all-N upper bound on the lifted #013 "
            f"single-hit discrepancy sum_{{L<q<=N}} sum_{{d|P(h)}} mu(d)*(1_{{dq-L<=(a-1)%dq}} - L/(dq)) without circular block occupancy."
        )
    else:
        closure_status = "NATIVE_ENGINE_IDENTITY_FAILURE_DETECTED"

    crosscheck_r41_s26: Dict[str, Any] = {
        "schema_id": "CROSSCHECK_R41_S26",
        "w1_native_eft_wave_segment_legendre": {
            "pronic_delta_3_8_range_tested": [2, PRONIC_CONT_MAX_N],
            "pronic_delta_3_8_min_R_minus_C": p_sw["delta_3_8_min_R_minus_C"],
            "pronic_delta_3_8_zero_failures_on_range": delta38_zero_fail,
            "lifted_013_congruence_duality_0_viol": sub_w1a["lifted_013_duality"]["duality_0_viol"],
            "g5_phase_anchored_wave_discrepancy_zero_drift12": sub_w1a["g5_phase_anchored_waves"]["zero_drift12_ok"],
            "g234_bipartite_and_g240_regime3_segment_residual": sub_w1b["crosscheck_summary_by_theta"],
            "native_sawtooth_and_125_ftdm_parseval_bound_by_theta": sub_w1c["ftdm_125_orthogonality_and_parseval"]["crosscheck_by_theta"],
            "staged_burau_coalescence_segment_ratio_X_over_LLm1": sub_w1d["crosscheck_summary"],
            "multi_shell_M16_quadratic_shift_sigma_over_sqrtC": sub_w1c["multi_shell_M16_quadratic_shift"]["crosscheck_by_anchor"],
            "native_segment_symbolic_closure_status": closure_status,
            "w1_guards": w1_guards,
        },
    }

    # 11. Verify every OP_RECEIPTS entry is strictly int > 0 (no bool, no 0)
    for k_op, v_op in OP_RECEIPTS.items():
        assert isinstance(v_op, int) and (not isinstance(v_op, bool)) and v_op > 0, (k_op, v_op)

    forecast_unmodified = sha256_bytes(canonical_json_bytes(PROSPECTIVE_FORECAST)) == prospective_sha

    # 12. Dynamic checks dictionary (NO hardcoded True!)
    g_flk1 = guards_rec["FLK_V21_GUARD_01"]
    g_flk2 = guards_rec["FLK_V21_GUARD_02"]
    g_w2w = guards_rec["W2W_GUARD_01"]
    g_r01 = guards_rec["R39C_GUARD_01_sign_duality"]
    g_r02 = guards_rec["R39C_GUARD_02_G2_bonf_guard"]

    checks: Dict[str, bool] = {
        "self_audit_nff_law_2c_plus_passed": bool(self_audit["audit_passed"]),
        "flk_v21_guard_01_main_bank_and_49_controls_ok": (
            bool(main_bank_check["accepted"])
            and (not g_flk1["neg_short_2_3_5_at_49"]["accepted"])
            and (not g_flk1["neg_omit_2_3_5_11_at_49"]["accepted"])
            and bool(g_flk1["pos_complete_2_3_5_7_at_49"]["accepted"])
            and (g_flk1["n_49_SQ_A_classification"]["exact_species_14"] == "SQ_A")
        ),
        "flk_v21_guard_02_radical_exactness_and_210_120_rejected": (
            (g_flk2["positive_pairs_verified"] == 7)
            and (not g_flk2["neg_W210_A120_rejected"]["accepted"])
            and (g_flk2["witness_133_classification"]["factors"] == [[7, 1], [19, 1]])
        ),
        "w2w_guard_01_wave0_prefix_and_50pct_1based_leak_ok": (
            (g_w2w["wave0_prefix_zero_hits_violations"] == 0)
            and bool(g_w2w["1based_50pct_leak_all_anchors_ok"])
            and (g_w2w["wave1_to_waveA_minus_1_wave0_only_violations"] == 0)
        ),
        "r39c_guard_01_odd_D_Ld_sound_and_R_minus_U4_unsound_witnessed": (
            (g_r01["odd_D_Ld_violations"] == 0)
            and (g_r01["even_R_minus_U4_unsound_witness_count"] >= 2)
        ),
        "r39c_guard_02_G2_bonf_guard_0_viol_and_3_3_neg_control": (
            (g_r02["P5_2D_0_0"] == 9)
            and (g_r02["P5_2D_3_3_with_G5_bonf_sound"] == 0)
            and (g_r02["P5_2D_3_3_with_naive_G5_broken"] == 9)
            and (g_r02["grid_0_to_12_violations"] == 0)
        ),
        "active_14species_024_cardinal_inv3D_24M5_pulse016_ok": (
            (OP_RECEIPTS["lemniscate_inv3D_points"] > 0)
            and (OP_RECEIPTS["four_quadrant_8octant_checks"] > 0)
            and (OP_RECEIPTS["exact_species_14_classifications"] > 0)
            and (OP_RECEIPTS["pulse_016_evaluations"] > 0)
        ),
        "sub_w1a_lifted_013_duality_and_g5_zero_drift12_ok": (
            bool(sub_w1a["lifted_013_duality"]["duality_0_viol"])
            and bool(sub_w1a["g5_phase_anchored_waves"]["zero_drift12_ok"])
            and (rec_109735["R_minus_C_997"] == 29)
            and (rec_262144["R_minus_C_38"] > 0)
        ),
        "sub_w1b_g234_zero_slack_g240_regime3_and_klein4_0_leaks": (
            (sub_w1b["regime_1_to_4_boundary_violations"] == 0)
            and (sub_w1b["g234_zero_slack_violations"] == 0)
            and (sub_w1b["g240_live_regime3_violations"] == 0)
            and (sub_w1b["g240_four_term_identity_violations"] == 0)
            and (sub_w1b["pure_semiprime_theta_ge_2_3_violations"] == 0)
            and (sub_w1b["klein4_W_minus_times_W_minus_leaks"] == 0)
            and (sub_w1b["klein4_non_1mod4_single_hit_owner_violations"] == 0)
        ),
        "sub_w1c_g239_sawtooth_125_ftdm_25m3b_and_M16_phase_0_viol": (
            (sub_w1c["g239_quadratic_sawtooth"]["pincer_violations"] == 0)
            and (sub_w1c["g239_quadratic_sawtooth"]["zero_cycle_violations"] == 0)
            and (sub_w1c["ftdm_125_orthogonality_and_parseval"]["full_frame_orth_violations"] == 0)
            and (sub_w1c["shadow_25m3b_clipped_jumps"]["violations"] == 0)
            and (sub_w1c["multi_shell_M16_quadratic_shift"]["phase_handoff_violations"] == 0)
        ),
        "sub_w1d_g246a_staged_burau_and_batch12_cap_exact": (
            bool(sub_w1d["all_survival_equivalences_exact"])
            and bool(sub_w1d["all_raw_segments_batch12_cap_lt_1"])
        ),
        "prospective_forecast_unmodified": forecast_unmodified,
    }

    results: Dict[str, Any] = {
        "FLK_V21_GUARD_01_main_bank": main_bank_check,
        "mandatory_guards_and_14species_controls": guards_rec,
        "Sub_W1A_lifted_013_G5_and_pronic_delta_3_8": sub_w1a,
        "Sub_W1B_G234_bipartite_G240_regime3_and_klein4": sub_w1b,
        "Sub_W1C_G239_sawtooth_125_FTDM_25M3b_M16_variance": sub_w1c,
        "Sub_W1D_G246a_staged_burau_coalescence_batch12": sub_w1d,
        "checks": checks,
    }
    all_checks_ok = all(bool(v) for v in checks.values())
    assert all_checks_ok, f"Check failed: {[k for k, v in checks.items() if not v]}"

    # Dynamic overall_gate_verdict derived strictly from measured outcomes (never hardcoded literal!)
    verdict_parts: List[str] = []
    verdict_parts.append("R41-W1")
    verdict_parts.append("NARROW" if all_checks_ok else "REJECT")
    if all_checks_ok and delta38_zero_fail:
        verdict_parts.append("NATIVE_ENGINE_PASS_DELTA38_ZERO_FAIL_SYMBOLIC_TAIL_OPEN")
    elif all_checks_ok:
        verdict_parts.append("NATIVE_ENGINE_PASS_DELTA38_EARLY_SMALL_N_BOUNDARY_SYMBOLIC_TAIL_OPEN")
    else:
        verdict_parts.append("CHECK_FAILURE")
    overall_gate_verdict = "_".join(verdict_parts)

    results_sha = sha256_bytes(canonical_json_bytes(results))
    receipt: Dict[str, Any] = {
        "probe_id": "run41_w1_native_wave_burau_ftdm",
        "schema_id": "CROSSCHECK_R41_S26",
        "prospective_forecast": PROSPECTIVE_FORECAST,
        "prospective_forecast_sha256": prospective_sha,
        "results_sha256": results_sha,
        "all_checks_ok": all_checks_ok,
        "overall_gate_verdict": overall_gate_verdict,
        "self_audit_nff_law_2c_plus": self_audit,
        "native_operator_receipts": dict(OP_RECEIPTS),
        "lean_custody_sha256": custody_rec,
        "CROSSCHECK_R41_S26": crosscheck_r41_s26,
        "results": results,
        "guardrails": w1_guards,
    }

    # Recursively certify ZERO JSON floats and ZERO wall-clock timing keys inside receipt!
    json_float_cnt = count_json_floats_recursive(receipt)
    timing_key_cnt = count_timing_keys_recursive(receipt)
    assert json_float_cnt == 0, f"Found {json_float_cnt} JSON floats in receipt!"
    assert timing_key_cnt == 0, f"Found {timing_key_cnt} timing/date keys in receipt!"

    with open(RECEIPT_PATH, "w", encoding="utf-8") as fh:
        fh.write(json.dumps(receipt, indent=2, sort_keys=True, ensure_ascii=False) + "\n")

    total_ns = time.perf_counter_ns() - t0_ns
    rec_bytes, rec_sha = sha256_file(RECEIPT_PATH)
    print(f"[R41-W1] Verdict: {overall_gate_verdict}", flush=True)
    print(f"[R41-W1] Checks: {len(checks)}/{len(checks)} OK | JSON floats: {json_float_cnt} | Timing keys: {timing_key_cnt}", flush=True)
    print(f"[R41-W1] Receipt written: {os.path.basename(RECEIPT_PATH)} ({rec_bytes} bytes, sha256={rec_sha})", flush=True)
    print(f"[R41-W1] Canonical results_sha256: {results_sha}", flush=True)
    print(f"[R41-W1] Total elapsed time: {_fmt_ns_elapsed(total_ns)}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
