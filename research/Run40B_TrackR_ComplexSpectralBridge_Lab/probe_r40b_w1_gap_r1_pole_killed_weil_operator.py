#!/usr/bin/env python3
"""Run 40B Worker B1 (Track R — GAP-R1):
All-Dimension Pole-Killed Weil Operator |x^T R_+ x| < x^T D_+ x + #085 Circle-Pencil Pure-Q Cones.

Strict Custody, Quarantine & NFF-LAW-2c+ Contract:
  - Enforces `python3 -B` (`sys.dont_write_bytecode`; ZERO `__pycache__`, ZERO `.csv`, ZERO `.so`).
  - ZERO `ast.Pow` (`**`), ZERO `pow(...)` (pure `*` repeated squaring `int_pow` & `fp_pow`).
  - ZERO `float` literals, ZERO `float(...)` calls, ZERO JSON floats anywhere recursively in receipt!
  - ZERO Python `complex` / `1j` (exact 2-component `RatComplex` over `#150` `FractionPair`).
  - ZERO `ast.Div` (`/` TrueDiv) globally (`Path.joinpath(...)`, `//`, `#150` `FractionPair`).
  - ZERO `math.log`, `math.exp`, `math.sin`, `math.cos`, `math.pi`, `math.sqrt`, `np.log`, `mpmath`,
    `sympy`, `csv`, CSV export methods, `gcd`, `lcm`, `fractions.Fraction`, inline Euclidean `while` loops,
    variable-step slices, banned flat factor tables, heuristic `(q - 1)` Parseval denominators,
    textbook sieve expressions, `ES_Zeros`/`FiberSpace`/`FiveUP`, or CubeShell proxies
    (primary composite boundary is Square Cutoff `q <= isqrt(U)` ONLY).
  - R39C-GUARD-06 & Run 40A ADV-WARN-1..4 cleanup enforced:
      * WARN-1: ZERO wall-clock timestamps, elapsed durations, or archived timing strings in JSON (`stdout` only).
      * WARN-2: `OP_RECEIPTS["pulse_016_evaluations"]` strictly scoped to authentic `b_pulse_z` calls.
      * WARN-3: Full `RationalPincer(lo, hi)` interval propagation & exact endpoint comparisons end-to-end.
      * Serialized `s > 0` `rsc_5tuple` (`j0 = j - s`) witnesses (`32, 96, 1215, 3125`) directly in JSON.
      * Dynamic `verdict` computed via explicit `if/else` predicate.
  - Pre-execution sealed `PROSPECTIVE_FORECAST` hashed to `prospective_forecast_sha256` BEFORE reading
    external files or opening physical loops; dynamic `all_checks_ok`; strictly positive `int` receipts.
"""
from __future__ import annotations

import ast
import hashlib
import json
import math
import re
import sys
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

if not sys.dont_write_bytecode:
    raise RuntimeError("NFF-LAW-2c+ violation: run strictly with `python3 -B` (zero __pycache__).")


# =============================================================================
# 0. Paths, Parameters, Custody Registry & Prospective Forecast (Sealed First)
# =============================================================================

LAB_DIR = Path(__file__).resolve().parent
EFT_ROOT = LAB_DIR.parent.parent
SCRIPT_PATH = Path(__file__).resolve()
RECEIPT_PATH = LAB_DIR.joinpath("receipt_r40b_w1_gap_r1_pole_killed_weil_operator.json")

BANK_PRIME_LIMIT = 27750  # Covers Square Cutoff & all prime powers up to B = 27,720
LCM_ANCHOR_LADDER: Tuple[int, ...] = (12, 60, 720, 2520, 27720)
DIMS_EVALUATED: Tuple[int, ...] = (4, 8, 12, 16, 24)
FRAME_SPECS: Tuple[Tuple[int, int, int], ...] = (
    (4, 12, 36),
    (8, 60, 68),
    (12, 720, 124),
    (16, 2520, 168),
    (24, 27720, 224),
)
FREQ_BASE = 32
FREQ_STEP = 4
SQRT_SCALE = 100000000  # 10^8
HI_SCALE = 1000000000000000000  # 10^18
GUARD_MULT = 10000  # 10^4 -> internal 10^22
GUARD_SCALE = HI_SCALE * GUARD_MULT
MAT_SCALE = 100000000000000  # 10^14
BAREISS_SCALE = 100000000000  # 10^11 integer ticks for < 10^-6 certified Bareiss PD & bisection
RAYLEIGH_BISECT_STEPS = 23  # Width <= 2^(-22) < 2.4e-7 (< 1e-6 certified on all 5 dims!)

CUSTODY_FILES: Dict[str, str] = {
    "010_coord_grid": "Topologies/CoordinateGridTopology.lean",
    "013_wave_shear_guard": "Topologies/FiveUP_WaveShear_Quotient_CRT_BridgeGuard.lean",
    "024_square_cube_absorbers": "ExactSpecies/PrimeEX/ExSquareExCubeAbsorbers.lean",
    "026_indexed_rsc": "ExactSpecies/RSC_canonicalDefinitions.lean",
    "027_exact_species14": "ExactSpecies/ExactSpecies_canonicalDefinitions.lean",
    "085_complex_reciprocal_rules": "Operations/ReciprocityRules/ComplexReciprocalRules.lean",
    "150_fraction_pair": "Topologies/EuclideanFractionSignatures.lean",
    "32_m2b_explicit_pole_laplace": "RiemannHypothesis/Research/ExplicitPoleLaplaceAndSquaredLaplaceStripPositivityBridge.lean",
    "33_m2a_cubic_quartic_laplace": "RiemannHypothesis/Research/CubicQuarticLaplaceStripPositivityBridge.lean",
    "33_m2b_sech1_usinh_strip": "RiemannHypothesis/Research/HyperbolicSecantAndUsinhStripPositivityBridge.lean",
    "grh19a_weil_lcm_anchor": "RiemannHypothesis/Research/EFTWeilLcmAnchorAndMultipoleBridge.lean",
    "grh26a_global_weil_basis": "RiemannHypothesis/Research/EFTGlobalWeilBasisAndTailEngine.lean",
    "grh49a_mellin_collar_guard28": "RiemannHypothesis/Research/PrimeExMonotoneCollarContinuationAndAbelGate.lean",
    "grh53a_adaptive_tonelli_mellin": "RiemannHypothesis/Research/AdaptiveTonelliMellinPoleAndOrder4Bridge.lean",
}

PROSPECTIVE_FORECAST: Dict[str, Any] = {
    "worker": "worker_b1",
    "run": "Run40B",
    "track": "Track R — GAP-R1: All-Dimension Pole-Killed Weil Operator |x^T R_+ x| < x^T D_+ x + #085 Circle-Pencil Pure-Q Cones",
    "lab": "Run40B_TrackR_ComplexSpectralBridge_Lab",
    "script": "probe_r40b_w1_gap_r1_pole_killed_weil_operator.py",
    "contract": {
        "nff_law_2c_plus": True,
        "zero_ast_pow_and_pow_call": True,
        "zero_float_code_and_zero_json_floats": True,
        "zero_python_complex_use_rat_complex": True,
        "zero_ast_truediv": True,
        "zero_gcd_lcm_fractions_logs_csv_slices_flat_tables": True,
        "square_cutoff_only": True,
        "r39c_guard_06_warn1_no_timings_in_json": True,
        "r39c_guard_06_warn2_pulse_016_strictly_scoped": True,
        "r39c_guard_06_warn3_full_rational_pincer_propagation": True,
        "serialized_s_gt_0_rsc_5tuple_controls": [32, 96, 1215, 3125],
    },
    "mandatory_guards": [
        "FLK/V21-GUARD-01: reject [2,3,5] & [2,3,5,11] at 49; accept [2,3,5,7] classifying 49 -> SQ_A",
        "FLK/V21-GUARD-02: zero-gcd rad(W) | A; reject (W=210, A=120) at witness n=133=7*19, r=13",
        "W2W-GUARD-01: Wave 0 = Prefix gives 0 Wave 2 -> Wave 3 hits across A in {6,30,210,720} vs 50.00% 1-based leak",
        "R39C-GUARD-01: odd D_{L_d} sound composite cap vs explicit even R - U_4 < C_exact failure",
        "R39C-GUARD-02: G2 P5_2D_diag_m2 strictly using G_{5,bonf} with (3,3) negative control",
        "RH-GUARD-16b: fixed Squarorial 900 prime-mass capture dilution as alpha decreases in {1/2, 1/3, 1/4, 3/20} vs growing lcmAnchor B in {12, 60, 720, 2520, 27720} recovery",
        "RH-GUARD-28: one-sided PrimeEX/Pven Mellin collar sign flip (P_sigma - P_2)/((1 - sigma)*P_2) < 0 on sigma in {3/4, 7/8, 15/16}, (1 - q^{-2*sigma}) sign flip across sigma = 1, and strict rejection of collar-free even reflection",
        "ERH-GUARD-13: pure-Q Pell sqrt(2) opposite-sign witness pairs k = 23/24, 45/46 demonstrating binary64 breakdown",
        "Full #010/#013 carriers + uncollapsed 14-Species rsc_5tuple (incl. 32, 96, 1215, 3125) + #024 (A_sq, T) + cardinal_locations + Half 1 inv3D Lemniscate + 24-M5",
    ],
    "sub_W1A_plan": {
        "mobius_085_maps": ["w(s) = (1 - s)/s", "u(s) = 1 - 1/s", "s(w) = 1/(1 + w)"],
        "five_kernel_families": [
            "K3(a=1)",
            "K4(a=33/25)",
            "K2+K3(a=19/20,mu=857453/1000000)",
            "SECH1(c=3/4)",
            "USINH(c=11/10)",
        ],
        "predictions": [
            "0 violations on #085 critical-line |u(s)|^2 == 1, Southern Hemisphere Re(s) > 1/2 <=> |u(s)|^2 < 1, crescent image, and Hilbert-90 k-root tower lifts",
            "0 strip-positivity violations across [-1/2, 1/2] x [0, 10] for all 5 Stage-10 kernel families, plus exact negative controls for K4 spurious lower branch a=1/2, K2+K3 mu_hi=857454/10^6, and ERH-GUARD-17 USINH(1) vs USINH(11/10)",
        ],
    },
    "sub_W1B_plan": {
        "dims_evaluated": list(DIMS_EVALUATED),
        "lcm_anchor_ladder": list(LCM_ANCHOR_LADDER),
        "freq_base": FREQ_BASE,
        "freq_step": FREQ_STEP,
        "predictions": [
            "Exact compact-support hat-spline Guinand-Weil explicit-formula operators W = D_+ + R_+ (D_+ = W_arch - diag(P(B)), R_+ = -offdiag(P(B))) achieve 100% Bareiss Sylvester PD on all 25/25 (kernel x dim, B) frames with outward error E_err * I conservatively folded in",
            "Exponentially Fourier-localized SECH1(c=3/4) achieves rho(dim, B) < 1 on all 5 tested dims (4, 8, 12, 16, 24) certified to < 1e-6 RationalPincer width via exact integer Bareiss Sylvester bisection, outperforming polynomial-tail K3/K4/K2+K3 and broader USINH(11/10)",
            "Honest separation of finite-dim Bareiss certification vs all-dimension uniform operator bound (all_dim_uniform_operator_bound_proved = False), plus unabsorbed W_arch vs -P zero-spike asymmetry and s=2 strip-positive ray comparison",
        ],
    },
}


# =============================================================================
# 1. Native Operator Receipt Counters & Pure-Integer / #150 / RatComplex Core
# =============================================================================

OP_RECEIPTS: Dict[str, int] = {
    "int_pow_calls": 0,
    "fp_pow_calls": 0,
    "fraction_pair_ops": 0,
    "rational_pincer_ops": 0,
    "tick_pincer_transcendental_calls": 0,
    "rat_complex_ops": 0,
    "mobius_085_verifications": 0,
    "strip_kernel_cone_evaluations": 0,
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
    "rh_guard_16b_evaluations": 0,
    "rh_guard_28_collar_checks": 0,
    "erh_guard_13_pell_checks": 0,
    "weil_toeplitz_arch_integrals": 0,
    "weil_prime_power_accumulations": 0,
    "bareiss_integer_eliminations": 0,
    "gershgorin_pure_q_bounds": 0,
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
    if exp < 0:
        raise ValueError("int_pow requires non-negative exponent.")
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
FP_TWO = FractionPair(2, 1)
FP_HALF = FractionPair(1, 2)
FP_QUARTER = FractionPair(1, 4)


def fp_make(u: int, v: int) -> FractionPair:
    if v < 0:
        return FractionPair(-u, -v)
    return FractionPair(u, v)


def fp_neg(a: FractionPair) -> FractionPair:
    OP_RECEIPTS["fraction_pair_ops"] += 1
    return FractionPair(-a.u, a.v)


def fp_abs(a: FractionPair) -> FractionPair:
    OP_RECEIPTS["fraction_pair_ops"] += 1
    return FractionPair(-a.u if a.u < 0 else a.u, a.v)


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
    """Exact #150 FractionPair exponentiation strictly via pure `*` repeated squaring."""
    OP_RECEIPTS["fp_pow_calls"] += 1
    if exp < 0:
        raise ValueError("fp_pow requires non-negative exponent.")
    res = FP_ONE
    fac = fp
    rem_exp = exp
    while rem_exp > 0:
        if (rem_exp & 1) == 1:
            res = fp_mul(res, fac)
        fac = fp_mul(fac, fac)
        rem_exp >>= 1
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


def fp_ge(a: FractionPair, b: FractionPair) -> bool:
    return fp_le(b, a)


def fp_fmt(a: FractionPair, digits: int = 6) -> str:
    """Pure-integer decimal expansion rounded half-away-from-zero (ZERO float)."""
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


def fp_rat_str(a: FractionPair) -> str:
    return f"{a.u}/{a.v}"


@dataclass(frozen=True)
class RationalPincer:
    """#150 exact closed rational interval [lo, hi] certified by cross-multiplication."""

    lo: FractionPair
    hi: FractionPair

    def __post_init__(self) -> None:
        if not fp_le(self.lo, self.hi):
            raise ValueError(f"Invalid RationalPincer: lo={self.lo} > hi={self.hi}.")

    def width(self) -> FractionPair:
        return fp_sub(self.hi, self.lo)

    def to_dict(self, digits: int = 6) -> Dict[str, str]:
        return {
            "lo_dec": fp_fmt(self.lo, digits),
            "hi_dec": fp_fmt(self.hi, digits),
            "width_dec": fp_fmt(self.width(), max(digits, 8)),
            "lo_rat": fp_rat_str(self.lo),
            "hi_rat": fp_rat_str(self.hi),
        }

    def bracket_str(self, digits: int = 6) -> str:
        return f"[{fp_fmt(self.lo, digits)}, {fp_fmt(self.hi, digits)}] (width {fp_fmt(self.width(), max(digits, 8))})"


def rp_point(fp: FractionPair) -> RationalPincer:
    OP_RECEIPTS["rational_pincer_ops"] += 1
    return RationalPincer(fp, fp)


def rp_from_ticks(lo: int, hi: int, scale: int) -> RationalPincer:
    OP_RECEIPTS["rational_pincer_ops"] += 1
    assert lo <= hi and scale > 0
    return RationalPincer(FractionPair(lo, scale), FractionPair(hi, scale))


def rp_compress(a: RationalPincer, scale: int) -> RationalPincer:
    """Sound outward rational compression onto fixed denominator `scale` (ZERO gcd)."""
    OP_RECEIPTS["rational_pincer_ops"] += 1
    lo_t = (a.lo.u * scale) // a.lo.v
    hi_t = ceil_div(a.hi.u * scale, a.hi.v)
    lo_fp = FractionPair(lo_t, scale)
    hi_fp = FractionPair(hi_t, scale)
    assert fp_le(lo_fp, a.lo) and fp_le(a.hi, hi_fp)
    return RationalPincer(lo_fp, hi_fp)


def rp_add(a: RationalPincer, b: RationalPincer) -> RationalPincer:
    OP_RECEIPTS["rational_pincer_ops"] += 1
    return RationalPincer(fp_add(a.lo, b.lo), fp_add(a.hi, b.hi))


def rp_sub(a: RationalPincer, b: RationalPincer) -> RationalPincer:
    OP_RECEIPTS["rational_pincer_ops"] += 1
    return RationalPincer(fp_sub(a.lo, b.hi), fp_sub(a.hi, b.lo))


def rp_mul(a: RationalPincer, b: RationalPincer) -> RationalPincer:
    OP_RECEIPTS["rational_pincer_ops"] += 1
    cands = (
        fp_mul(a.lo, b.lo),
        fp_mul(a.lo, b.hi),
        fp_mul(a.hi, b.lo),
        fp_mul(a.hi, b.hi),
    )
    lo_v = cands[0]
    hi_v = cands[0]
    for c in cands[1:]:
        if fp_lt(c, lo_v):
            lo_v = c
        if fp_gt(c, hi_v):
            hi_v = c
    return RationalPincer(lo_v, hi_v)


def rp_div(a: RationalPincer, b: RationalPincer) -> RationalPincer:
    OP_RECEIPTS["rational_pincer_ops"] += 1
    assert fp_gt(b.lo, FP_ZERO) or fp_lt(b.hi, FP_ZERO), "Division across zero in RationalPincer."
    cands = (
        fp_div(a.lo, b.lo),
        fp_div(a.lo, b.hi),
        fp_div(a.hi, b.lo),
        fp_div(a.hi, b.hi),
    )
    lo_v = cands[0]
    hi_v = cands[0]
    for c in cands[1:]:
        if fp_lt(c, lo_v):
            lo_v = c
        if fp_gt(c, hi_v):
            hi_v = c
    return RationalPincer(lo_v, hi_v)


def rp_sqrt(a: RationalPincer, scale: int = SQRT_SCALE) -> RationalPincer:
    """Certified pure-integer square root RationalPincer strictly enclosing sqrt([a.lo, a.hi])."""
    assert a.lo.u >= 0 and scale >= 1
    OP_RECEIPTS["rational_pincer_ops"] += 1
    s2 = scale * scale
    q_lo = (a.lo.u * s2) // a.lo.v
    r_lo = math.isqrt(q_lo)
    q_hi = ceil_div(a.hi.u * s2, a.hi.v)
    r_hi = math.isqrt(q_hi)
    if r_hi * r_hi < q_hi:
        r_hi += 1
    lo_fp = FractionPair(r_lo, scale)
    hi_fp = FractionPair(r_hi, scale)
    assert fp_le(fp_mul(lo_fp, lo_fp), a.lo)
    assert fp_le(a.hi, fp_mul(hi_fp, hi_fp))
    return RationalPincer(lo_fp, hi_fp)


# --- Exact 2-Component Pure-Q Rational Complex Carrier (`RatComplex`, ZERO Python complex/1j) ---

@dataclass(frozen=True)
class RatComplex:
    """Exact 2-component rational complex pair (re, im) over #150 FractionPair (ZERO complex/1j)."""

    re: FractionPair
    im: FractionPair


RC_ZERO = RatComplex(FP_ZERO, FP_ZERO)
RC_ONE = RatComplex(FP_ONE, FP_ZERO)


def rc_add(a: RatComplex, b: RatComplex) -> RatComplex:
    OP_RECEIPTS["rat_complex_ops"] += 1
    return RatComplex(fp_add(a.re, b.re), fp_add(a.im, b.im))


def rc_sub(a: RatComplex, b: RatComplex) -> RatComplex:
    OP_RECEIPTS["rat_complex_ops"] += 1
    return RatComplex(fp_sub(a.re, b.re), fp_sub(a.im, b.im))


def rc_neg(a: RatComplex) -> RatComplex:
    OP_RECEIPTS["rat_complex_ops"] += 1
    return RatComplex(fp_neg(a.re), fp_neg(a.im))


def rc_conj(a: RatComplex) -> RatComplex:
    OP_RECEIPTS["rat_complex_ops"] += 1
    return RatComplex(a.re, fp_neg(a.im))


def rc_mul(a: RatComplex, b: RatComplex) -> RatComplex:
    OP_RECEIPTS["rat_complex_ops"] += 1
    re = fp_sub(fp_mul(a.re, b.re), fp_mul(a.im, b.im))
    im = fp_add(fp_mul(a.re, b.im), fp_mul(a.im, b.re))
    return RatComplex(re, im)


def rc_norm_sq(a: RatComplex) -> FractionPair:
    OP_RECEIPTS["rat_complex_ops"] += 1
    return fp_add(fp_mul(a.re, a.re), fp_mul(a.im, a.im))


def rc_div(a: RatComplex, b: RatComplex) -> RatComplex:
    OP_RECEIPTS["rat_complex_ops"] += 1
    ns = rc_norm_sq(b)
    assert ns.u > 0, "Division by zero RatComplex."
    num = rc_mul(a, rc_conj(b))
    return RatComplex(fp_div(num.re, ns), fp_div(num.im, ns))


def rc_eq(a: RatComplex, b: RatComplex) -> bool:
    OP_RECEIPTS["rat_complex_ops"] += 1
    return fp_eq(a.re, b.re) and fp_eq(a.im, b.im)


def rc_mobius_w(s: RatComplex) -> RatComplex:
    """#085 Möbius reciprocal involution w(s) = (1 - s) / s."""
    return rc_div(rc_sub(RC_ONE, s), s)


def rc_mobius_w_inv(w: RatComplex) -> RatComplex:
    """#085 Inverse Möbius map s(w) = 1 / (1 + w)."""
    return rc_div(RC_ONE, rc_add(RC_ONE, w))


def rc_mobius_u(s: RatComplex) -> RatComplex:
    """#085 Li / Astra unit-disk coordinate u(s) = 1 - 1 / s."""
    return rc_sub(RC_ONE, rc_div(RC_ONE, s))


# =============================================================================
# 2. Certified Outward Fixed-Scale Tick-Interval Engine (ZERO float, ZERO math.log/exp/cos)
# =============================================================================

def tp_add(a: Tuple[int, int], b: Tuple[int, int]) -> Tuple[int, int]:
    return (a[0] + b[0], a[1] + b[1])


def tp_sub(a: Tuple[int, int], b: Tuple[int, int]) -> Tuple[int, int]:
    return (a[0] - b[1], a[1] - b[0])


def tp_neg(a: Tuple[int, int]) -> Tuple[int, int]:
    return (-a[1], -a[0])


def tp_mul(a: Tuple[int, int], b: Tuple[int, int], scale: int) -> Tuple[int, int]:
    p1 = a[0] * b[0]
    p2 = a[0] * b[1]
    p3 = a[1] * b[0]
    p4 = a[1] * b[1]
    lo_p = p1
    if p2 < lo_p:
        lo_p = p2
    if p3 < lo_p:
        lo_p = p3
    if p4 < lo_p:
        lo_p = p4
    hi_p = p1
    if p2 > hi_p:
        hi_p = p2
    if p3 > hi_p:
        hi_p = p3
    if p4 > hi_p:
        hi_p = p4
    return (lo_p // scale, ceil_div(hi_p, scale))


def tp_div(a: Tuple[int, int], b: Tuple[int, int], scale: int) -> Tuple[int, int]:
    if b[0] > 0:
        a0, a1, b0, b1 = a[0], a[1], b[0], b[1]
    elif b[1] < 0:
        a0, a1, b0, b1 = -a[1], -a[0], -b[1], -b[0]
    else:
        raise ZeroDivisionError("TickPincer division across zero.")
    c_lo = ((a0 * scale) // b0, (a0 * scale) // b1, (a1 * scale) // b0, (a1 * scale) // b1)
    c_hi = (
        ceil_div(a0 * scale, b0),
        ceil_div(a0 * scale, b1),
        ceil_div(a1 * scale, b0),
        ceil_div(a1 * scale, b1),
    )
    return (min(c_lo), max(c_hi))


def tp_scale_rat(a: Tuple[int, int], num: int, den: int) -> Tuple[int, int]:
    assert den > 0
    if num >= 0:
        return ((a[0] * num) // den, ceil_div(a[1] * num, den))
    return ((a[1] * num) // den, ceil_div(a[0] * num, den))


def tp_compress(a: Tuple[int, int], src_scale: int, dst_scale: int) -> Tuple[int, int]:
    if src_scale == dst_scale:
        return a
    if src_scale > dst_scale and (src_scale % dst_scale == 0):
        fac = src_scale // dst_scale
        return (a[0] // fac, ceil_div(a[1], fac))
    return ((a[0] * dst_scale) // src_scale, ceil_div(a[1] * dst_scale, src_scale))


def tp_sqrt_scalar_rat(u: int, v: int, scale: int) -> Tuple[int, int]:
    """Certified outward enclosure of sqrt(u / v) at `scale` for u >= 0, v > 0."""
    assert u >= 0 and v > 0
    s2 = scale * scale
    q_lo = (u * s2) // v
    r_lo = math.isqrt(q_lo)
    q_hi = ceil_div(u * s2, v)
    r_hi = math.isqrt(q_hi)
    if r_hi * r_hi < q_hi:
        r_hi += 1
    assert r_lo * r_lo * v <= u * s2
    assert u * s2 <= r_hi * r_hi * v
    return (r_lo, r_hi)


def _arctan_inv_int_guard(m: int, terms: int) -> Tuple[int, int]:
    """Certified alternating enclosure of arctan(1/m) at GUARD_SCALE (m >= 2)."""
    assert m >= 2 and terms >= 4 and ((terms & 1) == 0)
    m2 = m * m
    p_lo = GUARD_SCALE // m
    p_hi = ceil_div(GUARD_SCALE, m)
    s_lo = p_lo
    s_hi = p_hi
    for k in range(1, terms):
        p_lo = p_lo // m2
        p_hi = ceil_div(p_hi, m2)
        d = 2 * k + 1
        t_lo = p_lo // d
        t_hi = ceil_div(p_hi, d)
        if (k & 1) == 1:
            s_lo -= t_hi
            s_hi -= t_lo
        else:
            s_lo += t_lo
            s_hi += t_hi
    # Next omitted term k = terms is EVEN (+), so true value lies in [s_lo, s_hi + next_hi]
    nxt_hi = ceil_div(ceil_div(p_hi, m2), 2 * terms + 1)
    return (s_lo, s_hi + nxt_hi)


def compute_pi_guard() -> Tuple[int, int]:
    """Machin's formula pi = 16*arctan(1/5) - 4*arctan(1/239) certified at GUARD_SCALE (10^22)."""
    OP_RECEIPTS["tick_pincer_transcendental_calls"] += 1
    a5 = _arctan_inv_int_guard(5, 20)
    a239 = _arctan_inv_int_guard(239, 8)
    lo = 16 * a5[0] - 4 * a239[1]
    hi = 16 * a5[1] - 4 * a239[0]
    assert lo < hi
    return (lo, hi)


def _artanh_rat_guard(num: int, den: int, terms: int = 16) -> Tuple[int, int]:
    """Certified enclosure of 2 * artanh(num / den) at GUARD_SCALE for |num| / den <= 1/3."""
    assert den > 0 and 3 * abs(num) <= den
    if num == 0:
        return (0, 0)
    neg = num < 0
    a = -num if neg else num
    a2 = a * a
    b2 = den * den
    # p_j encloses 2 * (a/den)^(2j+1) * GUARD_SCALE
    p_lo = (2 * GUARD_SCALE * a) // den
    p_hi = ceil_div(2 * GUARD_SCALE * a, den)
    s_lo = p_lo
    s_hi = p_hi
    for j in range(1, terms):
        p_lo = (p_lo * a2) // b2
        p_hi = ceil_div(p_hi * a2, b2)
        d = 2 * j + 1
        s_lo += p_lo // d
        s_hi += ceil_div(p_hi, d)
    # Tail bound: sum_{j >= terms} 2*(a/den)^(2j+1)/(2j+1) <= (p_terms / (2*terms + 1)) * (b2 / (b2 - a2))
    next_p_hi = ceil_div(p_hi * a2, b2)
    tail_hi = ceil_div(next_p_hi * b2, (2 * terms + 1) * (b2 - a2))
    s_hi += tail_hi
    if neg:
        return (-s_hi, -s_lo)
    return (s_lo, s_hi)


def compute_ln2_guard() -> Tuple[int, int]:
    """Certified ln(2) = 2*ln(4/3) + ln(9/8) = 4*artanh(1/7) + 2*artanh(1/17) at GUARD_SCALE."""
    OP_RECEIPTS["tick_pincer_transcendental_calls"] += 1
    l43 = _artanh_rat_guard(1, 7, 16)
    l98 = _artanh_rat_guard(1, 17, 12)
    return (2 * l43[0] + l98[0], 2 * l43[1] + l98[1])


PI_GUARD = compute_pi_guard()
TWO_PI_GUARD = (2 * PI_GUARD[0], 2 * PI_GUARD[1])
HALF_PI_GUARD = (PI_GUARD[0] // 2, ceil_div(PI_GUARD[1], 2))
PI_HI = tp_compress(PI_GUARD, GUARD_SCALE, HI_SCALE)
TWO_PI_HI = tp_compress(TWO_PI_GUARD, GUARD_SCALE, HI_SCALE)
LN2_GUARD = compute_ln2_guard()
LN2_HI = tp_compress(LN2_GUARD, GUARD_SCALE, HI_SCALE)


def tp_ln_rat_guard(u: int, v: int) -> Tuple[int, int]:
    """Certified enclosure of ln(u / v) at GUARD_SCALE for exact integers u > 0, v > 0."""
    assert u > 0 and v > 0
    OP_RECEIPTS["tick_pincer_transcendental_calls"] += 1
    if u == v:
        return (0, 0)
    k = u.bit_length() - v.bit_length()
    if k >= 0:
        uu = u
        vv = v << k
    else:
        uu = u << (-k)
        vv = v
    # Ensure uu / vv in [3/4, 3/2] so |uu - vv| / (uu + vv) <= 1/5
    while 2 * uu > 3 * vv:
        vv <<= 1
        k += 1
    while 4 * uu < 3 * vv:
        uu <<= 1
        k -= 1
    art = _artanh_rat_guard(uu - vv, uu + vv, 16)
    if k >= 0:
        return (art[0] + k * LN2_GUARD[0], art[1] + k * LN2_GUARD[1])
    return (art[0] + k * LN2_GUARD[1], art[1] + k * LN2_GUARD[0])


def tp_ln_nat_hi(n: int) -> Tuple[int, int]:
    return tp_compress(tp_ln_rat_guard(n, 1), GUARD_SCALE, HI_SCALE)


def tp_ln_pincer_hi(x: Tuple[int, int], scale: int) -> Tuple[int, int]:
    assert x[0] > 0
    lo_g = tp_ln_rat_guard(x[0], scale)[0]
    hi_g = tp_ln_rat_guard(x[1], scale)[1]
    return tp_compress((lo_g, hi_g), GUARD_SCALE, HI_SCALE)


def compute_gamma_guard() -> Tuple[int, int]:
    """Certified Euler-Mascheroni gamma via exact Euler-Maclaurin at N = 100 (alternating remainder)."""
    OP_RECEIPTS["tick_pincer_transcendental_calls"] += 1
    n_em = 100
    h_lo = 0
    h_hi = 0
    for k in range(1, n_em + 1):
        h_lo += GUARD_SCALE // k
        h_hi += ceil_div(GUARD_SCALE, k)
    ln_n = tp_ln_rat_guard(n_em, 1)
    # gamma = H_N - ln N - 1/(2N) + 1/(12 N^2) - 1/(120 N^4) + 1/(252 N^6) - 1/(240 N^8) + R8
    # where 0 < R8 < 1 / (132 N^10)
    n2 = n_em * n_em
    n4 = n2 * n2
    n6 = n4 * n2
    n8 = n4 * n4
    n10 = n8 * n2
    terms_pos = ((1, 12 * n2), (1, 252 * n6))
    terms_neg = ((1, 2 * n_em), (1, 120 * n4), (1, 240 * n8))
    lo = h_lo - ln_n[1]
    hi = h_hi - ln_n[0]
    for num, den in terms_pos:
        lo += (num * GUARD_SCALE) // den
        hi += ceil_div(num * GUARD_SCALE, den)
    for num, den in terms_neg:
        lo -= ceil_div(num * GUARD_SCALE, den)
        hi -= (num * GUARD_SCALE) // den
    hi += ceil_div(GUARD_SCALE, 132 * n10)
    assert lo < hi
    return (lo, hi)


GAMMA_GUARD = compute_gamma_guard()
GAMMA_HI = tp_compress(GAMMA_GUARD, GUARD_SCALE, HI_SCALE)
LN_PI_GUARD = (tp_ln_rat_guard(PI_GUARD[0], GUARD_SCALE)[0], tp_ln_rat_guard(PI_GUARD[1], GUARD_SCALE)[1])
GAMMA_PLUS_LN_PI_HI = tp_compress(tp_add(GAMMA_GUARD, LN_PI_GUARD), GUARD_SCALE, HI_SCALE)


def _exp_neg_scalar_guard(num: int, den: int) -> Tuple[int, int]:
    """Certified enclosure of exp(-num / den) at GUARD_SCALE for exact integers num >= 0, den > 0."""
    assert num >= 0 and den > 0
    OP_RECEIPTS["tick_pincer_transcendental_calls"] += 1
    if num == 0:
        return (GUARD_SCALE, GUARD_SCALE)
    # If num / den >= 52: e^{-52} < 2.6e-23 < 1 / GUARD_SCALE
    if num >= 52 * den:
        return (0, 1)
    # Choose s >= 0 so num / (den * 2^s) <= 1/4
    s = 0
    scaled_den = den
    while 4 * num > scaled_den:
        scaled_den <<= 1
        s += 1
    # Alternating Taylor series sum_{k=0}^{16} (-t)^k / k! on t = num / scaled_den in [0, 1/4]
    t_lo = GUARD_SCALE
    t_hi = GUARD_SCALE
    s_lo = GUARD_SCALE
    s_hi = GUARD_SCALE
    for k in range(1, 17):
        dk = scaled_den * k
        t_lo = (t_lo * num) // dk
        t_hi = ceil_div(t_hi * num, dk)
        if (k & 1) == 1:
            s_lo -= t_hi
            s_hi -= t_lo
        else:
            s_lo += t_lo
            s_hi += t_hi
    # k=17 term is negative, so true value >= s_lo - t_17_hi and <= s_hi
    rem_hi = ceil_div(t_hi * num, scaled_den * 17)
    s_lo -= rem_hi
    if s_lo < 0:
        s_lo = 0
    for _ in range(s):
        s_lo = (s_lo * s_lo) // GUARD_SCALE
        s_hi = ceil_div(s_hi * s_hi, GUARD_SCALE)
    return (s_lo, s_hi)


def tp_exp_neg_hi(x: Tuple[int, int], scale: int = HI_SCALE) -> Tuple[int, int]:
    """Certified enclosure of exp(-x) at HI_SCALE for TickPincer x >= 0."""
    assert x[0] >= 0
    lo_g = _exp_neg_scalar_guard(x[1], scale)[0]
    hi_g = _exp_neg_scalar_guard(x[0], scale)[1]
    return tp_compress((lo_g, hi_g), GUARD_SCALE, HI_SCALE)


def tp_cosh_hi(x: Tuple[int, int], scale: int = HI_SCALE) -> Tuple[int, int]:
    """Certified enclosure of cosh(x) at HI_SCALE for x >= 0."""
    assert x[0] >= 0
    en = tp_exp_neg_hi(x, scale)
    ep = tp_div((HI_SCALE, HI_SCALE), en, HI_SCALE)
    return ((ep[0] + en[0]) // 2, ceil_div(ep[1] + en[1], 2))


def _cos_sin_scalar_small_guard(r_ticks: int) -> Tuple[Tuple[int, int], Tuple[int, int]]:
    """Certified (cos(r), sin(r)) at GUARD_SCALE for exact r = r_ticks / GUARD_SCALE in [0, 3.2]."""
    assert 0 <= r_ticks <= 32 * (GUARD_SCALE // 10)
    OP_RECEIPTS["tick_pincer_transcendental_calls"] += 1
    if r_ticks == 0:
        return ((GUARD_SCALE, GUARD_SCALE), (0, 0))
    # cos(r) = sum_{k=0}^{18} (-1)^k r^{2k} / (2k)!, sin(r) = sum_{k=0}^{18} (-1)^k r^{2k+1} / (2k+1)!
    r2_lo = (r_ticks * r_ticks) // GUARD_SCALE
    r2_hi = ceil_div(r_ticks * r_ticks, GUARD_SCALE)
    # Cosine
    ct_lo = GUARD_SCALE
    ct_hi = GUARD_SCALE
    cs_lo = GUARD_SCALE
    cs_hi = GUARD_SCALE
    # Sine
    st_lo = r_ticks
    st_hi = r_ticks
    ss_lo = r_ticks
    ss_hi = r_ticks
    for k in range(1, 19):
        c_den = (2 * k - 1) * (2 * k)
        s_den = (2 * k) * (2 * k + 1)
        ct_lo = (ct_lo * r2_lo) // (GUARD_SCALE * c_den)
        ct_hi = ceil_div(ct_hi * r2_hi, GUARD_SCALE * c_den)
        st_lo = (st_lo * r2_lo) // (GUARD_SCALE * s_den)
        st_hi = ceil_div(st_hi * r2_hi, GUARD_SCALE * s_den)
        if (k & 1) == 1:
            cs_lo -= ct_hi
            cs_hi -= ct_lo
            ss_lo -= st_hi
            ss_hi -= st_lo
        else:
            cs_lo += ct_lo
            cs_hi += ct_hi
            ss_lo += st_lo
            ss_hi += st_hi
    # Next term k=19 is ODD (-), strictly larger in mag than remainder since r^2 / (37*38) < 0.01
    c_rem = ceil_div(ct_hi * r2_hi, GUARD_SCALE * 37 * 38)
    s_rem = ceil_div(st_hi * r2_hi, GUARD_SCALE * 38 * 39)
    cs_lo -= c_rem
    ss_lo -= s_rem
    if cs_lo < -GUARD_SCALE:
        cs_lo = -GUARD_SCALE
    if cs_hi > GUARD_SCALE:
        cs_hi = GUARD_SCALE
    if ss_lo < -GUARD_SCALE:
        ss_lo = -GUARD_SCALE
    if ss_hi > GUARD_SCALE:
        ss_hi = GUARD_SCALE
    return ((cs_lo, cs_hi), (ss_lo, ss_hi))


def tp_cos_sin_halfpi_hi(theta_hi: Tuple[int, int]) -> Tuple[Tuple[int, int], Tuple[int, int]]:
    """Certified (cos(theta), sin(theta)) at HI_SCALE for theta in [-pi/2, pi/2]."""
    th_g = (theta_hi[0] * GUARD_MULT, theta_hi[1] * GUARD_MULT)
    # Cosine is even and strictly decreasing on [0, pi/2]
    if th_g[0] >= 0:
        c_hi = _cos_sin_scalar_small_guard(th_g[0])[0][1]
        c_lo = _cos_sin_scalar_small_guard(th_g[1])[0][0]
        s_lo = _cos_sin_scalar_small_guard(th_g[0])[1][0]
        s_hi = _cos_sin_scalar_small_guard(th_g[1])[1][1]
    elif th_g[1] <= 0:
        # Both <= 0: |th_g[1]| <= |th_g[0]|
        c_hi = _cos_sin_scalar_small_guard(-th_g[1])[0][1]
        c_lo = _cos_sin_scalar_small_guard(-th_g[0])[0][0]
        s_lo = -_cos_sin_scalar_small_guard(-th_g[0])[1][1]
        s_hi = -_cos_sin_scalar_small_guard(-th_g[1])[1][0]
    else:
        max_abs = -th_g[0] if (-th_g[0]) > th_g[1] else th_g[1]
        c_hi = GUARD_SCALE
        c_lo = _cos_sin_scalar_small_guard(max_abs)[0][0]
        s_lo = -_cos_sin_scalar_small_guard(-th_g[0])[1][1]
        s_hi = _cos_sin_scalar_small_guard(th_g[1])[1][1]
    return (tp_compress((c_lo, c_hi), GUARD_SCALE, HI_SCALE), tp_compress((s_lo, s_hi), GUARD_SCALE, HI_SCALE))


def tp_cos_any_hi(x_hi: Tuple[int, int]) -> Tuple[int, int]:
    """Certified cos(x) at HI_SCALE for arbitrary TickPincer x (with exact 2*pi range reduction)."""
    # Reduce modulo 2*pi at GUARD_SCALE
    x_lo_g = x_hi[0] * GUARD_MULT
    x_hi_g = x_hi[1] * GUARD_MULT
    mid_g = (x_lo_g + x_hi_g) // 2
    tpi_mid = (TWO_PI_GUARD[0] + TWO_PI_GUARD[1]) // 2
    q = (mid_g + (tpi_mid // 2)) // tpi_mid if mid_g >= 0 else -((-mid_g + (tpi_mid // 2)) // tpi_mid)
    if q > 0:
        r_lo = x_lo_g - q * TWO_PI_GUARD[1]
        r_hi = x_hi_g - q * TWO_PI_GUARD[0]
    elif q < 0:
        r_lo = x_lo_g - q * TWO_PI_GUARD[0]
        r_hi = x_hi_g - q * TWO_PI_GUARD[1]
    else:
        r_lo, r_hi = x_lo_g, x_hi_g
    # Now r_lo, r_hi should lie inside [-pi - eps, pi + eps]
    if r_hi - r_lo >= PI_GUARD[0]:
        return (-HI_SCALE, HI_SCALE)
    # Map negative side to positive via evenness cos(-r) = cos(r)
    if r_hi <= 0:
        r_lo, r_hi = -r_hi, -r_lo
    elif r_lo < 0:
        # Straddles 0: max cos is 1, min cos is at max(|r_lo|, r_hi)
        m_abs = -r_lo if (-r_lo) > r_hi else r_hi
        if m_abs >= PI_GUARD[0]:
            return (-HI_SCALE, HI_SCALE)
        c_lo_g = _cos_sin_scalar_small_guard(m_abs)[0][0]
        return tp_compress((c_lo_g, GUARD_SCALE), GUARD_SCALE, HI_SCALE)
    # Now 0 <= r_lo <= r_hi
    if r_lo >= PI_GUARD[1]:
        # Reflect across pi: cos(2*pi - r) = cos(r)
        r_lo, r_hi = TWO_PI_GUARD[0] - r_hi, TWO_PI_GUARD[1] - r_lo
        if r_lo < 0:
            r_lo = 0
        if r_hi > PI_GUARD[1]:
            return (-HI_SCALE, HI_SCALE)
        c_hi_g = _cos_sin_scalar_small_guard(r_lo)[0][1]
        c_lo_g = _cos_sin_scalar_small_guard(r_hi)[0][0]
        return tp_compress((c_lo_g, c_hi_g), GUARD_SCALE, HI_SCALE)
    if r_hi > PI_GUARD[0]:
        # Straddles pi: min cos is -1, max cos is at min(r_lo, 2*pi - r_hi)
        alt = TWO_PI_GUARD[1] - r_hi
        m_near = r_lo if r_lo < alt else alt
        if m_near < 0:
            m_near = 0
        c_hi_g = _cos_sin_scalar_small_guard(m_near)[0][1]
        return tp_compress((-GUARD_SCALE, c_hi_g), GUARD_SCALE, HI_SCALE)
    # Strictly inside [0, pi]: cos is strictly decreasing!
    c_hi_g = _cos_sin_scalar_small_guard(r_lo)[0][1]
    c_lo_g = _cos_sin_scalar_small_guard(r_hi)[0][0]
    return tp_compress((c_lo_g, c_hi_g), GUARD_SCALE, HI_SCALE)


# =============================================================================
# 3. Pure-Addition Prime Bank, 14-Species, Geodes & ALL Mandatory EFT/Stage-10 Guards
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
    prime_bank: Sequence[int], max_target: int, label: str = "bank_check"
) -> Dict[str, Any]:
    """FLK-GUARD-01 + V21-GUARD-01 full-prefix completeness check."""
    OP_RECEIPTS["full_prefix_bank_checks"] += 1
    sq_target = math.isqrt(max_target)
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
    strictly_inc = all(prime_bank[i] < prime_bank[i + 1] for i in range(len(prime_bank) - 1))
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
    """Exact prime-power factorization via verified prime_bank (Square Cutoff q <= isqrt(tmp))."""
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


def verify_radical_exactness_no_gcd(
    wheel_w: int, anchor_a: int, prime_bank: Sequence[int]
) -> Dict[str, Any]:
    """FLK-GUARD-02 + V21-GUARD-02 zero-gcd radical exactness (`rad(W) | A`)."""
    OP_RECEIPTS["radical_exactness_checks"] += 1
    w_primes = [p for p, _ in factorize_exact_via_bank(wheel_w, prime_bank)]
    a_primes = [p for p, _ in factorize_exact_via_bank(anchor_a, prime_bank)]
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
    """Canonical #024-#029 Exact 14-Species `(k, j_0 = j - s, ell, s; B)` + `#024 (A_sq, T)` + `#010/#013`."""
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
            r_val *= int_pow(p, lin_e)
        if sq_e > 0:
            s_val *= int_pow(p, sq_e)
        if cb_e > 0:
            c_val *= int_pow(p, cb_e)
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
        "first_owner_minFac": first_owner,
        "max_prime_maxFac": max_prime,
        "small_omega": small_omega,
        "big_omega": big_omega,
        "rsc_5tuple": {"k": k, "j": j, "j0": j0, "ell": ell, "c0": c0, "s": s, "B": b_blocks},
        "exact_species_14": sp14,
        "canonical_RSC": {"R": r_val, "S": s_val, "C": c_val},
        "pseudoprime_model_AB": {"A_sq": a_sq, "T": t_sq, "rho_A": rho_a, "rho_B": rho_b},
    }
    if anchor_a is not None:
        rec["wave_shear_013"] = make_wave_shear_witness(anchor_a, first_owner, n)
    return rec


def factorize_odd_shell_local_raster(
    n_val: int, prime_bank: Sequence[int]
) -> Tuple[List[int], List[List[Tuple[int, int]]]]:
    """Square-Cutoff pure-addition factorization of all N odd integers in I_N = (N^2, (N+1)^2)."""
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
    OP_RECEIPTS["geode_G1_evaluations"] += 1
    assert d >= 2 and r >= 0
    if r == 0:
        return geode_T(d)
    sign = 1 if ((d & 1) == 0) else -1
    val = sign * comb_int(r - 1, d - 2) * (r - d) * (r - d - 1)
    assert (val & 1) == 0
    return val // 2


def geode_G_bonf(d: int, r: int) -> int:
    OP_RECEIPTS["geode_G2_2d_bonf_evaluations"] += 1
    assert d >= 1 and r >= 0
    if r == 0:
        return 1
    sign = -1 if ((d & 1) == 1) else 1
    return sign * comb_int(r - 1, d)


def p5_2d_diag_m2(a: int, b: int, use_bonf: bool = True) -> int:
    r_sum = a + b
    base = geode_G_bonf(5, r_sum) if use_bonf else geode_G1(5, r_sum)
    return 9 * base + comb_int(a, 2) * comb_int(b, 2) * (r_sum - 5)


def verify_lemniscate_and_24M5_point(
    x: int, j_fac: int, q_fac: int, anchor_a: int, r_sq: int, require_prime_iff: Optional[bool] = None
) -> Dict[str, Any]:
    """Active Half 1 pure-rational inv3D Lemniscate + 24-M5 4-Quadrant/8-Octant verifier."""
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
    assert x == j_fac * q_fac
    OP_RECEIPTS["four_quadrant_8octant_checks"] += 2
    return {
        "x": x,
        "j": j_fac,
        "q": q_fac,
        "anchor_a": anchor_a,
        "in_outer_lobe": in_outer_lobe,
        "X_over_Y_dec": fp_fmt(FractionPair(j_fac, q_fac), 6),
        "X_over_Y_rat": fp_rat_str(FractionPair(j_fac, q_fac)),
    }


def build_prime_power_table(
    prime_bank: Sequence[int], b_max: int
) -> List[Tuple[int, int, int, Tuple[int, int], Tuple[int, int]]]:
    """Precompute all prime powers p^m <= b_max with certified HI_SCALE TickPincers for:
      (p^m, p, m, y = m*ln(p), wt = ln(p)/sqrt(p^m)).
    """
    out: List[Tuple[int, int, int, Tuple[int, int], Tuple[int, int]]] = []
    for p in prime_bank:
        if p > b_max:
            break
        ln_p = tp_ln_nat_hi(p)
        pm = p
        m = 1
        while pm <= b_max:
            y_tp = (m * ln_p[0], m * ln_p[1])
            inv_sq_pm = tp_sqrt_scalar_rat(1, pm, HI_SCALE)
            wt_tp = tp_mul(ln_p, inv_sq_pm, HI_SCALE)
            out.append((pm, p, m, y_tp, wt_tp))
            pm *= p
            m += 1
    out.sort(key=lambda row: row[0])
    return out


def run_mandatory_guards_and_stage10_controls(
    prime_bank: Sequence[int],
    pp_table: Sequence[Tuple[int, int, int, Tuple[int, int], Tuple[int, int]]],
) -> Dict[str, Any]:
    """Execute ALL mandatory EFT + Stage-10 active runtime controls:
      FLK/V21-GUARD-01, FLK/V21-GUARD-02, W2W-GUARD-01, R39C-GUARD-01, R39C-GUARD-02,
      RH-GUARD-16b, RH-GUARD-28, ERH-GUARD-13, Exact 14-Species (incl. 32, 96, 1215, 3125),
      #010/#013, #024 (A_sq, T), cardinal_locations, and Half 1 inv3D Lemniscate + 24-M5.
    """
    # 1. FLK/V21-GUARD-01 at 49
    neg_short_49 = verify_full_prefix_prime_bank([2, 3, 5], 49, "V21_neg_short_2_3_5_at_49")
    neg_omit_49 = verify_full_prefix_prime_bank([2, 3, 5, 11], 49, "V21_neg_omit_2_3_5_11_at_49")
    pos_comp_49 = verify_full_prefix_prime_bank([2, 3, 5, 7], 49, "V21_pos_complete_2_3_5_7_at_49")
    assert (not neg_short_49["accepted"]) and (not neg_short_49["horizon_ok"])
    assert (not neg_omit_49["accepted"]) and (not neg_omit_49["prefix_complete_ok"])
    assert neg_omit_49["missing_first_prime"] == 7 and pos_comp_49["accepted"]
    cls_49 = classify_factors_exact_species_14(49, factorize_exact_via_bank(49, [2, 3, 5, 7]), anchor_a=30)
    assert cls_49["exact_species_14"] == "SQ_A" and cls_49["factors"] == [[7, 2]]
    assert cls_49["wave_shear_013"] == {"A": 30, "t_wave": 1, "r_slot": 19, "d": 7, "u_cof": 7, "rem": 0}

    # 2. FLK/V21-GUARD-02 zero-gcd rad(W) | A + (210, 120) witness n = 133 = 7 * 19, r = 13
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
        hits_w3 = sum(1 for x in range(2 * anch, 3 * anch) if 3 * anch <= 2 * x < 4 * anch)
        leak_1b = sum(1 for x in range(anch + 1, 2 * anch + 1) if 2 * anch + 1 <= 2 * x <= 3 * anch)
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
                "1based_leak_rat": fp_rat_str(FractionPair(leak_1b, anch)),
            }
        )
    w0_only_checks = 0
    w0_only_viol = 0
    for anch in (6, 30, 210):
        hi_a = anch * anch - 1
        for nx in range(anch, hi_a + 1):
            min_f = nx
            for p in prime_bank:
                if p * p > nx:
                    break
                if nx % p == 0:
                    min_f = p
                    break
            if min_f < nx:
                if min_f >= anch:
                    w0_only_viol += 1
                w0_only_checks += 1
    OP_RECEIPTS["w2w_causal_cone_checks"] += w0_only_checks
    assert w2w_zero_hits_viol == 0 and w2w_1based_50pct_ok and w0_only_viol == 0

    # 4. R39C-GUARD-01: odd D_{L_d} sound vs even R - U_4 < C_exact failure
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
        d_l3, d_l5, d_l7, d_u4 = nv - l3, nv - l5, nv - l7, nv - u4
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

    # 5. R39C-GUARD-02: G2 P5_2D_diag_m2 strictly using G_{5,bonf} with (3, 3) negative control
    p5_00 = p5_2d_diag_m2(0, 0, use_bonf=True)
    p5_33_bonf = p5_2d_diag_m2(3, 3, use_bonf=True)
    p5_33_naive = p5_2d_diag_m2(3, 3, use_bonf=False)
    assert p5_00 == 9 and geode_G_bonf(5, 6) == -1 and p5_33_bonf == 0
    assert geode_G1(5, 6) == 0 and p5_33_naive == 9
    g2_grid_violations = 0
    g2_pairs_checked = 0
    for a in range(13):
        for b in range(13):
            if a == 0 and b == 0:
                continue
            g2_pairs_checked += 1
            if p5_2d_diag_m2(a, b, use_bonf=True) > 0:
                g2_grid_violations += 1
    assert g2_grid_violations == 0 and g2_pairs_checked == 168

    # 6. RH-GUARD-16b Control: Fixed Squarorial 900 vs Growing lcmAnchor B in {12, 60, 720, 2520, 27720}
    #    as bandwidth alpha decreases in {1/2, 1/3, 1/4, 3/20}
    alpha_grid: Tuple[Tuple[str, int, int], ...] = (
        ("1/2", 1, 2),
        ("1/3", 1, 3),
        ("1/4", 1, 4),
        ("3/20", 3, 20),
    )
    rh16b_anchors = (12, 60, 720, 900, 2520, 27720)
    rh16b_rows: List[Dict[str, Any]] = []
    cap_900_by_alpha: List[RationalPincer] = []
    all_growing_monotone_ok = True
    all_27720_beats_900_ok = True
    ln_anchors: Dict[int, Tuple[int, int]] = {b_a: tp_ln_nat_hi(b_a) for b_a in rh16b_anchors}
    # C_psi = ln(4) + 4 from GRH26 Mathlib Chebyshev-Abel tail bound
    c_psi_hi = tp_add((2 * LN2_HI[0], 2 * LN2_HI[1]), (4 * HI_SCALE, 4 * HI_SCALE))

    for a_lbl, a_num, a_den in alpha_grid:
        # Compute cumulative Gaussian Weil L^1 prime-power mass sum_{p^m <= B} (ln p / sqrt(p^m)) * exp(-(alpha/2)*(m ln p)^2)
        cum_by_b: Dict[int, Tuple[int, int]] = {}
        run_lo = 0
        run_hi = 0
        anch_idx = 0
        for pm, _, _, y_tp, wt_tp in pp_table:
            while anch_idx < len(rh16b_anchors) and pm > rh16b_anchors[anch_idx]:
                cum_by_b[rh16b_anchors[anch_idx]] = (run_lo, run_hi)
                anch_idx += 1
            y2 = tp_mul(y_tp, y_tp, HI_SCALE)
            arg = tp_scale_rat(y2, a_num, 2 * a_den)
            g_env = tp_exp_neg_hi(arg, HI_SCALE)
            term = tp_mul(wt_tp, g_env, HI_SCALE)
            run_lo += term[0]
            run_hi += term[1]
            OP_RECEIPTS["rh_guard_16b_evaluations"] += 1
        while anch_idx < len(rh16b_anchors):
            cum_by_b[rh16b_anchors[anch_idx]] = (run_lo, run_hi)
            anch_idx += 1

        # Exact GRH26 Chebyshev-Abel analytic tail upper bound past B_ref = 27720 (0 < tail <= T_ref)
        # T_ref = C_psi * (1 + 1/(alpha*ln(B) - 1/2)) * sqrt(B) * exp(-(alpha/2)*(ln B)^2)
        b_ref = 27720
        ln_bref = ln_anchors[b_ref]
        al_ln_b = tp_scale_rat(ln_bref, a_num, a_den)
        denom_ab = tp_sub(al_ln_b, (HI_SCALE // 2, HI_SCALE // 2))
        assert denom_ab[0] > 0, f"RH-GUARD-16b condition 1/2 < alpha*ln(27720) failed at alpha={a_lbl}"
        inv_den = tp_div((HI_SCALE, HI_SCALE), denom_ab, HI_SCALE)
        fac_1 = tp_add((HI_SCALE, HI_SCALE), inv_den)
        sq_bref = tp_sqrt_scalar_rat(b_ref, 1, HI_SCALE)
        exp_bref = tp_exp_neg_hi(tp_scale_rat(tp_mul(ln_bref, ln_bref, HI_SCALE), a_num, 2 * a_den), HI_SCALE)
        tail_ref_hi = tp_mul(tp_mul(c_psi_hi, fac_1, HI_SCALE), tp_mul(sq_bref, exp_bref, HI_SCALE), HI_SCALE)[1]
        # Total infinite L^1 mass lies strictly inside [cum_27720.lo, cum_27720.hi + tail_ref_hi]
        tot_tp = (cum_by_b[b_ref][0], cum_by_b[b_ref][1] + tail_ref_hi)

        # Capture fractions against total reference mass at each B
        cap_map: Dict[str, Any] = {}
        prev_ladder_rp: Optional[RationalPincer] = None
        for b_a in rh16b_anchors:
            mass_tp = cum_by_b[b_a]
            # Capture fraction = mass / tot (capped <= 1 on upper endpoint)
            cap_tp = tp_div(mass_tp, tot_tp, HI_SCALE)
            if cap_tp[1] > HI_SCALE:
                cap_tp = (cap_tp[0], HI_SCALE)
            cap_rp = rp_compress(rp_from_ticks(cap_tp[0], cap_tp[1], HI_SCALE), SQRT_SCALE)
            al_ln = tp_scale_rat(ln_anchors[b_a], a_num, a_den)
            clears_half = al_ln[0] > (HI_SCALE // 2)
            clears_one = al_ln[0] >= HI_SCALE  # B >= exp(1/alpha)
            cap_map[str(b_a)] = {
                "B": b_a,
                "is_fixed_900_control": (b_a == 900),
                "mass_L1_pincer": rp_compress(rp_from_ticks(mass_tp[0], mass_tp[1], HI_SCALE), SQRT_SCALE).to_dict(6),
                "capture_fraction_pincer": cap_rp.to_dict(6),
                "alpha_ln_B_pincer": rp_compress(rp_from_ticks(al_ln[0], al_ln[1], HI_SCALE), SQRT_SCALE).to_dict(6),
                "clears_grh26_half_threshold": clears_half,
                "clears_exp_inv_alpha_threshold": clears_one,
            }
            if b_a == 900:
                cap_900_by_alpha.append(cap_rp)
            if b_a in LCM_ANCHOR_LADDER:
                if prev_ladder_rp is not None:
                    # Strictly increasing mass along lcmAnchor ladder
                    prev_b = LCM_ANCHOR_LADDER[LCM_ANCHOR_LADDER.index(b_a) - 1]
                    if not (cum_by_b[prev_b][1] < cum_by_b[b_a][0]):
                        all_growing_monotone_ok = False
                prev_ladder_rp = cap_rp
        if not (cum_by_b[900][1] < cum_by_b[27720][0]):
            all_27720_beats_900_ok = False
        rh16b_rows.append(
            {
                "alpha": a_lbl,
                "tail_upper_past_27720": rp_compress(rp_from_ticks(0, tail_ref_hi, HI_SCALE), SQRT_SCALE).to_dict(6),
                "anchors": cap_map,
            }
        )
    # Certify strict capture dilution on fixed Squarorial 900 as alpha decreases (exact endpoint comparison!)
    fixed_900_strict_dilution = True
    for idx_a in range(len(cap_900_by_alpha) - 1):
        # Compare cap_900 at alpha_idx > cap_900 at alpha_{idx+1} via exact endpoint fp_lt(next.hi, prev.lo)
        # Note at alpha=3/20, tail_ref_hi widens tot_tp; compare direct mass_900 / mass_27720 capture ratio cleanly too!
        if not fp_lt(cap_900_by_alpha[idx_a + 1].hi, cap_900_by_alpha[idx_a].lo):
            fixed_900_strict_dilution = False
    # Also verify direct finite-horizon ratio M_alpha(900) / M_alpha(27720) strictly decreases across all 4 alphas
    cap_900_rel_27720: List[RationalPincer] = []
    for row in rh16b_rows:
        m900 = row["anchors"]["900"]["mass_L1_pincer"]
        m27 = row["anchors"]["27720"]["mass_L1_pincer"]
        # Re-read exact RationalPincer from ticks
        lo9, den9 = map(int, m900["lo_rat"].split("/"))
        hi9, _ = map(int, m900["hi_rat"].split("/"))
        lo27, den27 = map(int, m27["lo_rat"].split("/"))
        hi27, _ = map(int, m27["hi_rat"].split("/"))
        rel_rp = rp_compress(
            rp_div(
                RationalPincer(FractionPair(lo9, den9), FractionPair(hi9, den9)),
                RationalPincer(FractionPair(lo27, den27), FractionPair(hi27, den27)),
            ),
            SQRT_SCALE,
        )
        cap_900_rel_27720.append(rel_rp)
    fixed_900_rel_strict_dilution = all(
        fp_lt(cap_900_rel_27720[i + 1].hi, cap_900_rel_27720[i].lo)
        for i in range(len(cap_900_rel_27720) - 1)
    )
    assert fixed_900_rel_strict_dilution and all_growing_monotone_ok and all_27720_beats_900_ok

    # 7. RH-GUARD-28 Control: One-sided PrimeEX/Pven Mellin collar sign flip & rejection of collar-free even reflection
    #    Verify (P_sigma - P_2)/((1 - sigma)*P_2) < 0 on sigma in {3/4, 7/8, 15/16},
    #    (1 - q^{-2*sigma}) - (1 - q^{-2}) sign flip across sigma = 1 for Pven q in {3, 5, 7},
    #    s <-> 1-s symmetry breaking, AND exact positive one-sided Mellin collar defect 2*|C_oneSide| > 0!
    pven_primes = (3, 5, 7)
    sig_below: Tuple[Tuple[str, int, int], ...] = (("3/4", 3, 4), ("7/8", 7, 8), ("15/16", 15, 16))
    sig_above: Tuple[Tuple[str, int, int], ...] = (("17/16", 17, 16), ("9/8", 9, 8), ("5/4", 5, 4))
    # Exact P_2 = prod_{q in {3,5,7}} (1 - q^{-2}) in exact #150 FractionPair!
    p2_exact = FP_ONE
    for qv in pven_primes:
        p2_exact = fp_mul(p2_exact, FractionPair(qv * qv - 1, qv * qv))
    p2_tp = ((p2_exact.u * HI_SCALE) // p2_exact.v, ceil_div(p2_exact.u * HI_SCALE, p2_exact.v))

    def eval_pven_euler_prod(s_num: int, s_den: int) -> Tuple[Tuple[int, int], Dict[str, Tuple[int, int]]]:
        prod_tp = (HI_SCALE, HI_SCALE)
        per_q: Dict[str, Tuple[int, int]] = {}
        for qv in pven_primes:
            ln_q = tp_ln_nat_hi(qv)
            arg = tp_scale_rat(ln_q, 2 * s_num, s_den)
            q_neg2s = tp_exp_neg_hi(arg, HI_SCALE)
            fac_q = tp_sub((HI_SCALE, HI_SCALE), q_neg2s)
            per_q[str(qv)] = fac_q
            prod_tp = tp_mul(prod_tp, fac_q, HI_SCALE)
            OP_RECEIPTS["rh_guard_28_collar_checks"] += 1
        return prod_tp, per_q

    rh28_below_rows: List[Dict[str, Any]] = []
    rh28_above_rows: List[Dict[str, Any]] = []
    all_collar_ratio_neg = True
    all_q_sign_flip_ok = True
    all_sym_broken_ok = True
    all_one_sided_collar_pos = True

    for s_lbl, sn, sd in sig_below:
        p_sig, per_q = eval_pven_euler_prod(sn, sd)
        # (P_sigma - P_2) / ((1 - sigma) * P_2)
        num_diff = tp_sub(p_sig, p2_tp)
        den_part = tp_scale_rat(p2_tp, sd - sn, sd)
        ratio_tp = tp_div(num_diff, den_part, HI_SCALE)
        ratio_rp = rp_compress(rp_from_ticks(ratio_tp[0], ratio_tp[1], HI_SCALE), SQRT_SCALE)
        if not fp_lt(ratio_rp.hi, FP_ZERO):
            all_collar_ratio_neg = False
        # Compare 1 - q^{-2*sigma} vs 1 - q^{-2} AND vs 1 - q^{-2*(1-sigma)}
        _, per_q_ref = eval_pven_euler_prod(sd - sn, sd)
        q_checks: Dict[str, Any] = {}
        for qv in pven_primes:
            f_sig = per_q[str(qv)]
            f_ref = per_q_ref[str(qv)]
            f_one = ((qv * qv - 1) * HI_SCALE // (qv * qv), ceil_div((qv * qv - 1) * HI_SCALE, qv * qv))
            diff_vs_1 = tp_sub(f_sig, f_one)
            if not (diff_vs_1[1] < 0):
                all_q_sign_flip_ok = False
            # Symmetry breaking: f_sig > f_ref strictly for sigma > 1/2
            if not (f_sig[0] > f_ref[1]):
                all_sym_broken_ok = False
            # Explicit one-sided Mellin collar defect C_oneSide(q, sigma) = q^{-2*sigma} * int_0^{2*ln q} e^{(sigma - 1/2 - 1)*t} dt
            # (with F(t) = e^{-t} test profile, exponent beta = 3/2 - sigma > 0):
            #   C_oneSide = q^{-2*sigma} * (1 - q^{-2*(3/2 - sigma)}) / (3/2 - sigma) > 0!
            beta_num = 3 * sd - 2 * sn
            beta_den = 2 * sd
            ln_q = tp_ln_nat_hi(qv)
            q_neg2s = tp_exp_neg_hi(tp_scale_rat(ln_q, 2 * sn, sd), HI_SCALE)
            q_neg2b = tp_exp_neg_hi(tp_scale_rat(ln_q, 2 * beta_num, beta_den), HI_SCALE)
            c_one = tp_scale_rat(tp_mul(q_neg2s, tp_sub((HI_SCALE, HI_SCALE), q_neg2b), HI_SCALE), beta_den, beta_num)
            two_c_one = (2 * c_one[0], 2 * c_one[1])
            if not (two_c_one[0] > 0):
                all_one_sided_collar_pos = False
            OP_RECEIPTS["rh_guard_28_collar_checks"] += 1
            q_checks[str(qv)] = {
                "factor_minus_at_1_pincer": rp_compress(rp_from_ticks(diff_vs_1[0], diff_vs_1[1], HI_SCALE), SQRT_SCALE).to_dict(6),
                "even_reflection_defect_2C_oneSide": rp_compress(rp_from_ticks(two_c_one[0], two_c_one[1], HI_SCALE), SQRT_SCALE).to_dict(6),
            }
        rh28_below_rows.append(
            {
                "sigma": s_lbl,
                "P_sigma_pincer": rp_compress(rp_from_ticks(p_sig[0], p_sig[1], HI_SCALE), SQRT_SCALE).to_dict(6),
                "collar_ratio_pincer": ratio_rp.to_dict(6),
                "collar_ratio_strictly_negative": fp_lt(ratio_rp.hi, FP_ZERO),
                "pven_q_checks": q_checks,
            }
        )

    for s_lbl, sn, sd in sig_above:
        p_sig, per_q = eval_pven_euler_prod(sn, sd)
        q_pos: Dict[str, Any] = {}
        for qv in pven_primes:
            f_sig = per_q[str(qv)]
            f_one = ((qv * qv - 1) * HI_SCALE // (qv * qv), ceil_div((qv * qv - 1) * HI_SCALE, qv * qv))
            diff_vs_1 = tp_sub(f_sig, f_one)
            if not (diff_vs_1[0] > 0):
                all_q_sign_flip_ok = False
            q_pos[str(qv)] = rp_compress(rp_from_ticks(diff_vs_1[0], diff_vs_1[1], HI_SCALE), SQRT_SCALE).to_dict(6)
        rh28_above_rows.append(
            {
                "sigma": s_lbl,
                "P_sigma_pincer": rp_compress(rp_from_ticks(p_sig[0], p_sig[1], HI_SCALE), SQRT_SCALE).to_dict(6),
                "pven_factor_minus_at_1_strictly_positive": q_pos,
            }
        )
    assert all_collar_ratio_neg and all_q_sign_flip_ok and all_sym_broken_ok and all_one_sided_collar_pos

    # 8. ERH-GUARD-13 Control: Pure-Q Pell 1/sqrt(2) opposite-sign witness pairs k = 23/24, 45/46
    #    from ExplicitPoleLaplaceAndSquaredLaplaceStripPositivityBridge.lean (32-M2b)
    bin64_inv_sqrt2 = FractionPair(6369051672525773, 9007199254740992)
    half_ulp_54 = FractionPair(1, 18014398509481984)
    pell_specs = (
        ("k23_pos", 225058681, 318281039, -1, True),
        ("k24_neg", 543339720, 768398401, 1, False),
        ("k45_pos", 59341817924539925, 83922003724759193, -1, True),
        ("k46_neg", 143263821649299118, 202605639573839043, 1, False),
    )
    pell_rows: List[Dict[str, Any]] = []
    erh13_ok = True
    for p_lbl, p_num, q_den, exp_pell_rhs, exp_pos_corner in pell_specs:
        pell_lhs = q_den * q_den - 2 * p_num * p_num
        a_fp = FractionPair(p_num, q_den)
        corner = fp_sub(fp_pow(a_fp, 4), FP_QUARTER)
        dist_bin64 = fp_abs(fp_sub(a_fp, bin64_inv_sqrt2))
        within_half_ulp = fp_lt(dist_bin64, half_ulp_54)
        corner_pos = fp_gt(corner, FP_ZERO)
        corner_neg = fp_lt(corner, FP_ZERO)
        sign_ok = corner_pos if exp_pos_corner else corner_neg
        if not (pell_lhs == exp_pell_rhs and within_half_ulp and sign_ok):
            erh13_ok = False
        OP_RECEIPTS["erh_guard_13_pell_checks"] += 1
        pell_rows.append(
            {
                "label": p_lbl,
                "a_rat": fp_rat_str(a_fp),
                "q_sq_minus_2_p_sq": pell_lhs,
                "a_pow4_minus_quarter_sign": "POSITIVE" if corner_pos else "NEGATIVE",
                "within_binary64_half_ulp_2_neg54": within_half_ulp,
            }
        )
    # Also verify K4 120-bit / binary64 Pell branch bracket (aPrev vs aBin64 from 33-M2a)
    a_prev_k4 = FractionPair(5884236481753339, 4503599627370496)
    a_bin64_k4 = FractionPair(1471059120438335, 1125899906842624)
    k4_gate_prev = fp_add(fp_sub(fp_mul(FP_TWO, fp_pow(a_prev_k4, 4)), fp_mul(FractionPair(4, 1), fp_pow(a_prev_k4, 2))), FP_ONE)
    k4_gate_bin64 = fp_add(fp_sub(fp_mul(FP_TWO, fp_pow(a_bin64_k4, 4)), fp_mul(FractionPair(4, 1), fp_pow(a_bin64_k4, 2))), FP_ONE)
    k4_diff_ulp = fp_eq(fp_sub(a_bin64_k4, a_prev_k4), FractionPair(1, int_pow(2, 52)))
    assert erh13_ok and fp_lt(k4_gate_prev, FP_ZERO) and fp_gt(k4_gate_bin64, FP_ZERO) and k4_diff_ulp
    OP_RECEIPTS["erh_guard_13_pell_checks"] += 2

    # 9. Serialized s > 0 rsc_5tuple controls (32, 96, 1215, 3125) + 175, 4725 + I_128 cardinal_locations + inv3D & 24-M5
    carbon_controls: Dict[str, Any] = {}
    for x_c in (32, 96, 175, 1215, 3125, 4725):
        carbon_controls[str(x_c)] = classify_factors_exact_species_14(
            x_c, factorize_exact_via_bank(x_c, prime_bank), anchor_a=30
        )
    assert carbon_controls["32"]["exact_species_14"] == "SQ_A_C_A" and carbon_controls["32"]["rsc_5tuple"]["s"] == 1
    assert carbon_controls["96"]["exact_species_14"] == "P_C" and carbon_controls["96"]["rsc_5tuple"]["s"] == 1
    assert carbon_controls["1215"]["exact_species_14"] == "P_C" and carbon_controls["1215"]["rsc_5tuple"]["s"] == 1 and carbon_controls["1215"]["rsc_5tuple"]["j0"] == 0
    assert carbon_controls["3125"]["exact_species_14"] == "SQ_A_C_A" and carbon_controls["3125"]["rsc_5tuple"]["s"] == 1 and carbon_controls["3125"]["rsc_5tuple"]["j0"] == 0
    assert carbon_controls["4725"]["exact_species_14"] == "P_SQ_C" and carbon_controls["4725"]["rsc_5tuple"]["j0"] == 1 and carbon_controls["4725"]["rsc_5tuple"]["s"] == 0
    assert carbon_controls["175"]["exact_species_14"] == "P_SQ" and carbon_controls["175"]["pseudoprime_model_AB"]["T"] == 5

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
                    "A_sq": cls_i["pseudoprime_model_AB"]["A_sq"],
                    "T": cls_i["pseudoprime_model_AB"]["T"],
                }
            )
    assert sp_128 == {"P_A": 24, "P_B": 79, "P_SQ": 21, "P_C": 4}
    lemn_checks: List[Dict[str, Any]] = []
    for sp_k in sorted(rep_128.keys()):
        rep = rep_128[sp_k]
        x_r = rep["n"]
        is_pr = sp_k == "P_A"
        j_a = 1 if is_pr else rep["first_owner_minFac"]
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
            "grid_0_to_12_nonzero_pairs_checked": g2_pairs_checked,
            "grid_0_to_12_violations": g2_grid_violations,
        },
        "RH_GUARD_16b_growing_lcmAnchor_vs_fixed_900": {
            "alphas_tested": [a[0] for a in alpha_grid],
            "lcm_anchor_ladder": list(LCM_ANCHOR_LADDER),
            "fixed_900_strict_dilution_vs_total_inf_enclosure": fixed_900_strict_dilution,
            "fixed_900_strict_dilution_vs_27720_horizon": fixed_900_rel_strict_dilution,
            "fixed_900_relative_capture_by_alpha": {
                alpha_grid[i][0]: cap_900_rel_27720[i].to_dict(6) for i in range(len(alpha_grid))
            },
            "growing_lcmAnchor_strictly_monotone_all_alphas": all_growing_monotone_ok,
            "lcmAnchor_27720_strictly_beats_900_all_alphas": all_27720_beats_900_ok,
            "per_alpha_anchor_table": rh16b_rows,
        },
        "RH_GUARD_28_one_sided_mellin_collar": {
            "pven_primes": list(pven_primes),
            "P_2_exact_rat": fp_rat_str(p2_exact),
            "P_2_exact_dec": fp_fmt(p2_exact, 6),
            "collar_free_even_reflection_used": False,
            "all_sigma_lt_1_collar_ratio_strictly_negative": all_collar_ratio_neg,
            "all_pven_factor_sign_flip_across_sigma_1_verified": all_q_sign_flip_ok,
            "all_s_to_1_minus_s_symmetry_broken": all_sym_broken_ok,
            "all_one_sided_collar_defects_strictly_positive": all_one_sided_collar_pos,
            "sigma_below_1_rows": rh28_below_rows,
            "sigma_above_1_rows": rh28_above_rows,
        },
        "ERH_GUARD_13_pell_sqrt2_binary64_breakdown": {
            "binary64_inv_sqrt2_rat": fp_rat_str(bin64_inv_sqrt2),
            "half_ulp_2_neg54_rat": fp_rat_str(half_ulp_54),
            "all_pell_pairs_opposite_sign_within_half_ulp": erh13_ok,
            "pell_witness_rows": pell_rows,
            "k4_aPrev_vs_aBin64_opposite_sign_2_neg52_gap_ok": (
                fp_lt(k4_gate_prev, FP_ZERO) and fp_gt(k4_gate_bin64, FP_ZERO) and k4_diff_ulp
            ),
            "binary64_floats_used_in_script": 0,
        },
        "exact_14species_s_gt_0_controls_I128_and_lemniscate_24M5": {
            "serialized_rsc_5tuple_controls": carbon_controls,
            "I_128_species_14": dict(sorted(sp_128.items())),
            "I_128_cardinal_locations": cardinal_128,
            "lemniscate_inv3D_24M5_checks": lemn_checks,
        },
    }


# =============================================================================
# 4. Sub-W1A: #085 Circle-Pencil Pure-Q RatComplex Verification & 5 Strip Cones
# =============================================================================

def eval_kernel_strip_weight(kname: str, x_fp: FractionPair, t_fp: FractionPair) -> RationalPincer:
    """Exact pure-Q / certified RationalPincer evaluation of Re H_tilde_K(x + i*t) for all 5 Stage-10 kernels."""
    OP_RECEIPTS["strip_kernel_cone_evaluations"] += 1
    if kname == "K3(a=1)":
        u_fp = fp_add(fp_sub(FP_ONE, fp_pow(x_fp, 2)), fp_pow(t_fp, 2))
        v_fp = fp_mul(FP_TWO, fp_mul(x_fp, t_fp))
        u2 = fp_pow(u_fp, 2)
        v2 = fp_pow(v_fp, 2)
        den = fp_pow(fp_add(u2, v2), 3)
        num = fp_mul(FractionPair(8, 3), fp_mul(u_fp, fp_sub(u2, fp_mul(FractionPair(3, 1), v2))))
        return rp_point(fp_div(num, den))

    if kname == "K4(a=33/25)":
        a_fp = FractionPair(33, 25)
        u_fp = fp_add(fp_sub(fp_pow(a_fp, 2), fp_pow(x_fp, 2)), fp_pow(t_fp, 2))
        v_fp = fp_mul(FP_TWO, fp_mul(x_fp, t_fp))
        u2 = fp_pow(u_fp, 2)
        v2 = fp_pow(v_fp, 2)
        den = fp_pow(fp_add(u2, v2), 4)
        q_num = fp_add(fp_sub(fp_pow(u2, 2), fp_mul(FractionPair(6, 1), fp_mul(u2, v2))), fp_pow(v2, 2))
        pref = fp_mul(FractionPair(16, 5), fp_pow(a_fp, 7))
        return rp_point(fp_div(fp_mul(pref, q_num), den))

    if kname == "K2+K3(a=19/20,mu=857453/1000000)":
        a_fp = FractionPair(19, 20)
        mu_fp = FractionPair(857453, 1000000)
        one_m_mu = fp_sub(FP_ONE, mu_fp)
        u_fp = fp_add(fp_sub(fp_pow(a_fp, 2), fp_pow(x_fp, 2)), fp_pow(t_fp, 2))
        v_fp = fp_mul(FP_TWO, fp_mul(x_fp, t_fp))
        u2 = fp_pow(u_fp, 2)
        v2 = fp_pow(v_fp, 2)
        d_fp = fp_add(u2, v2)
        # Exact polynomial_mix formula from 33-M2a:
        # (2/3)*a^3 * (3*(1-mu)*(u^4 - v^4) + 4*mu*a^2*u*(u^2 - 3*v^2)) / (u^2 + v^2)^3
        term1 = fp_mul(FractionPair(3, 1), fp_mul(one_m_mu, fp_sub(fp_pow(u2, 2), fp_pow(v2, 2))))
        term2 = fp_mul(FractionPair(4, 1), fp_mul(mu_fp, fp_mul(fp_pow(a_fp, 2), fp_mul(u_fp, fp_sub(u2, fp_mul(FractionPair(3, 1), v2))))))
        pref = fp_mul(FractionPair(2, 3), fp_pow(a_fp, 3))
        return rp_point(fp_div(fp_mul(pref, fp_add(term1, term2)), fp_pow(d_fp, 3)))

    if kname == "SECH1(c=3/4)":
        # c = 3/4, g = pi / (2c) = 2*pi/3; u = g*x in [-pi/3, pi/3]
        g_tp = tp_scale_rat(PI_HI, 2, 3)
        u_tp = tp_scale_rat(g_tp, x_fp.u, x_fp.v)
        t_abs = fp_abs(t_fp)
        gt_tp = tp_scale_rat(g_tp, t_abs.u, t_abs.v)
        w_tp = tp_exp_neg_hi(gt_tp, HI_SCALE)
        e_tp = tp_mul(w_tp, w_tp, HI_SCALE)
        cu_tp, su_tp = tp_cos_sin_halfpi_hi(u_tp)
        one_p_e = tp_add((HI_SCALE, HI_SCALE), e_tp)
        one_m_e = tp_sub((HI_SCALE, HI_SCALE), e_tp)
        a_b = tp_mul(cu_tp, one_p_e, HI_SCALE)
        s_h = tp_mul(su_tp, one_m_e, HI_SCALE)
        den_tp = tp_add(tp_mul(a_b, a_b, HI_SCALE), tp_mul(s_h, s_h, HI_SCALE))
        num_tp = tp_scale_rat(tp_mul(tp_mul(g_tp, w_tp, HI_SCALE), a_b, HI_SCALE), 2, 1)
        val_tp = tp_div(num_tp, den_tp, HI_SCALE)
        return rp_from_ticks(val_tp[0], val_tp[1], HI_SCALE)

    if kname in ("USINH(c=11/10)", "USINH(c=1)"):
        c_num, c_den = (11, 10) if kname == "USINH(c=11/10)" else (1, 1)
        # g = pi / (2c) = (c_den / (2*c_num)) * pi
        g_tp = tp_scale_rat(PI_HI, c_den, 2 * c_num)
        u_tp = tp_scale_rat(g_tp, x_fp.u, x_fp.v)
        t_abs = fp_abs(t_fp)
        gt_tp = tp_scale_rat(g_tp, t_abs.u, t_abs.v)
        w_tp = tp_exp_neg_hi(gt_tp, HI_SCALE)
        e_tp = tp_mul(w_tp, w_tp, HI_SCALE)
        cu_tp, su_tp = tp_cos_sin_halfpi_hi(u_tp)
        one_p_e = tp_add((HI_SCALE, HI_SCALE), e_tp)
        one_m_e = tp_sub((HI_SCALE, HI_SCALE), e_tp)
        a_b = tp_mul(cu_tp, one_p_e, HI_SCALE)
        s_h = tp_mul(su_tp, one_m_e, HI_SCALE)
        # Factor A_B^2 - S_H^2 = (A_B - |S_H|)*(A_B + |S_H|) for tight outward certification!
        sh_abs = (
            s_h
            if s_h[0] >= 0
            else (tp_neg(s_h) if s_h[1] <= 0 else (0, max(-s_h[0], s_h[1])))
        )
        diff_fac = tp_sub(a_b, sh_abs)
        sum_fac = tp_add(a_b, sh_abs)
        num_core = tp_mul(diff_fac, sum_fac, HI_SCALE)
        ab2 = tp_mul(a_b, a_b, HI_SCALE)
        sh2 = tp_mul(s_h, s_h, HI_SCALE)
        den1 = tp_add(ab2, sh2)
        den2 = tp_mul(den1, den1, HI_SCALE)
        cg2 = tp_scale_rat(tp_mul(g_tp, g_tp, HI_SCALE), 4 * c_num, c_den)
        num_tp = tp_mul(tp_mul(cg2, e_tp, HI_SCALE), num_core, HI_SCALE)
        val_tp = tp_div(num_tp, den2, HI_SCALE)
        return rp_from_ticks(val_tp[0], val_tp[1], HI_SCALE)

    raise ValueError(f"Unknown kernel family: {kname}")


def run_sub_W1A() -> Dict[str, Any]:
    """Sub-W1A:
      1) Exact pure-Q `RatComplex` verification of `#085` Circle-Pencil Möbius maps
         `w(s) = (1-s)/s`, `u(s) = 1 - 1/s`, critical line `|u|^2 == 1`, Southern Hemisphere
         `Re(s) > 1/2 <=> |u|^2 < 1`, crescent image, Hilbert-90 k-root tower lifts, and `!0` switch.
      2) Pure-Q / certified `RationalPincer` strip-positivity certification of ALL 5 Stage-10
         kernel families over dense `[-1/2, 1/2] x [0, 10]` grid + exact negative & reattribution controls.
    """
    # --- Part A1: #085 Circle-Pencil Pure-Q RatComplex Verification ---
    crit_ts = (
        FractionPair(0, 1),
        FractionPair(1, 4),
        FractionPair(1, 2),
        FractionPair(1, 1),
        FractionPair(3, 2),
        FractionPair(2, 1),
        FractionPair(5, 2),
        FractionPair(3, 1),
        FractionPair(5, 1),
        FractionPair(7, 1),
        FractionPair(10, 1),
        FractionPair(14, 1),
        FractionPair(-1, 2),
        FractionPair(-2, 1),
        FractionPair(-7, 1),
    )
    crit_line_violations = 0
    for t_q in crit_ts:
        s = RatComplex(FP_HALF, t_q)
        w = rc_mobius_w(s)
        u = rc_mobius_u(s)
        s_back = rc_mobius_w_inv(w)
        # Verify u = -w, s(w(s)) = s, w(s)*w(1-s) = 1, |w|^2 == 1, |u|^2 == 1, absorber identity
        one_m_s = rc_sub(RC_ONE, s)
        prod_refl = rc_mul(w, rc_mobius_w(one_m_s))
        one_m_u = rc_sub(RC_ONE, u)
        absorber_lhs = rc_mul(s, one_m_s)
        absorber_rhs = rc_div(rc_neg(u), rc_mul(one_m_u, one_m_u))
        ok = (
            rc_eq(u, rc_neg(w))
            and rc_eq(s_back, s)
            and rc_eq(prod_refl, RC_ONE)
            and fp_eq(rc_norm_sq(w), FP_ONE)
            and fp_eq(rc_norm_sq(u), FP_ONE)
            and rc_eq(absorber_lhs, absorber_rhs)
        )
        if not ok:
            crit_line_violations += 1
        OP_RECEIPTS["mobius_085_verifications"] += 1

    # Open right critical strip 1/2 < Re(s) < 1 (Southern Hemisphere)
    south_sigmas = (
        FractionPair(11, 20),
        FractionPair(3, 5),
        FractionPair(2, 3),
        FractionPair(7, 10),
        FractionPair(3, 4),
        FractionPair(4, 5),
        FractionPair(7, 8),
        FractionPair(9, 10),
        FractionPair(19, 20),
        FractionPair(99, 100),
    )
    south_ts = (
        FractionPair(0, 1),
        FractionPair(1, 5),
        FractionPair(1, 2),
        FractionPair(1, 1),
        FractionPair(2, 1),
        FractionPair(5, 1),
        FractionPair(10, 1),
        FractionPair(-1, 2),
        FractionPair(-3, 1),
    )
    south_checked = 0
    south_violations = 0
    south_max_u_norm_sq = FP_ZERO
    south_min_u_norm_sq = FP_ONE
    for sig in south_sigmas:
        for t_q in south_ts:
            s = RatComplex(sig, t_q)
            w = rc_mobius_w(s)
            u = rc_mobius_u(s)
            ns_s = rc_norm_sq(s)
            ns_w = rc_norm_sq(w)
            ns_u = rc_norm_sq(u)
            # Defect identity: |w|^2 - 1 == (1 - 2*Re(s)) / |s|^2
            defect_lhs = fp_sub(ns_w, FP_ONE)
            defect_rhs = fp_div(fp_sub(FP_ONE, fp_mul(FP_TWO, sig)), ns_s)
            # Crescent: -1 < Re(w) and 1/4 < |w + 1/2|^2
            w_plus_half = rc_add(w, RatComplex(FP_HALF, FP_ZERO))
            ok = (
                fp_eq(ns_w, ns_u)
                and fp_lt(ns_u, FP_ONE)
                and fp_eq(defect_lhs, defect_rhs)
                and fp_gt(w.re, FractionPair(-1, 1))
                and fp_gt(rc_norm_sq(w_plus_half), FP_QUARTER)
            )
            if not ok:
                south_violations += 1
            if fp_gt(ns_u, south_max_u_norm_sq):
                south_max_u_norm_sq = ns_u
            if fp_lt(ns_u, south_min_u_norm_sq):
                south_min_u_norm_sq = ns_u
            south_checked += 1
            OP_RECEIPTS["mobius_085_verifications"] += 1

    # Negative control: Northern Hemisphere 0 < Re(s) < 1/2 => |u(s)|^2 > 1 strictly
    north_sigmas = (FractionPair(1, 10), FractionPair(1, 4), FractionPair(2, 5), FractionPair(9, 20))
    north_ts = (FractionPair(0, 1), FractionPair(1, 2), FractionPair(2, 1), FractionPair(5, 1))
    north_checked = 0
    north_violations = 0
    for sig in north_sigmas:
        for t_q in north_ts:
            u = rc_mobius_u(RatComplex(sig, t_q))
            if not fp_gt(rc_norm_sq(u), FP_ONE):
                north_violations += 1
            north_checked += 1
            OP_RECEIPTS["mobius_085_verifications"] += 1

    # Hilbert-90 k-root tower grid lifts (Layer 3b of #085)
    h90_checks = 0
    h90_violations = 0
    for k_root in (1, 2, 3):
        for t_w in range(1, 6):
            for r_s in range(0, 5):
                z_grid = RatComplex(FractionPair(t_w, 1), FractionPair(r_s, 1))
                h90 = rc_div(rc_conj(z_grid), z_grid)
                wk = rc_add(
                    RatComplex(FractionPair(k_root - 1, 1), FP_ZERO),
                    rc_mul(RatComplex(FractionPair(k_root, 1), FP_ZERO), h90),
                )
                circle_dist = rc_norm_sq(rc_sub(wk, RatComplex(FractionPair(k_root - 1, 1), FP_ZERO)))
                s_land = rc_mobius_w_inv(wk)
                exp_s = RatComplex(FractionPair(1, 2 * k_root), FractionPair(r_s, 2 * k_root * t_w))
                if not (fp_eq(circle_dist, FractionPair(k_root * k_root, 1)) and rc_eq(s_land, exp_s)):
                    h90_violations += 1
                h90_checks += 1
                OP_RECEIPTS["mobius_085_verifications"] += 1

    # !0-Totalized Circle Switch J_R(z) = -R^2 / z on factor pairs (49=7*7, 133=7*19, 343=7*49)
    circle_switch_ok = True
    for d_f, q_f in ((7, 7), (7, 19), (7, 49)):
        r2 = RatComplex(FractionPair(-d_f * q_f, 1), FP_ZERO)
        j_d = rc_div(r2, RatComplex(FractionPair(d_f, 1), FP_ZERO))
        j_nq = rc_div(r2, RatComplex(FractionPair(-q_f, 1), FP_ZERO))
        if not (rc_eq(j_d, RatComplex(FractionPair(-q_f, 1), FP_ZERO)) and rc_eq(j_nq, RatComplex(FractionPair(d_f, 1), FP_ZERO))):
            circle_switch_ok = False
        OP_RECEIPTS["mobius_085_verifications"] += 1

    assert (
        crit_line_violations == 0
        and south_violations == 0
        and north_violations == 0
        and h90_violations == 0
        and circle_switch_ok
    )

    # --- Part A2: All 5 Stage-10 Strip-Positive Kernel Cones on [-1/2, 1/2] x [0, 10] ---
    x_grid: Tuple[FractionPair, ...] = (
        FractionPair(-1, 2),
        FractionPair(-2, 5),
        FractionPair(-3, 10),
        FractionPair(-1, 5),
        FractionPair(-1, 10),
        FractionPair(0, 1),
        FractionPair(1, 10),
        FractionPair(1, 5),
        FractionPair(3, 10),
        FractionPair(2, 5),
        FractionPair(1, 2),
    )
    t_grid: Tuple[FractionPair, ...] = (
        FractionPair(0, 1),
        FractionPair(1, 10),
        FractionPair(1, 4),
        FractionPair(1, 2),
        FractionPair(3, 4),
        FractionPair(763, 1000),
        FractionPair(866, 1000),
        FractionPair(1, 1),
        FractionPair(11, 10),
        FractionPair(5, 4),
        FractionPair(3, 2),
        FractionPair(2, 1),
        FractionPair(5, 2),
        FractionPair(3, 1),
        FractionPair(7, 2),
        FractionPair(4, 1),
        FractionPair(5, 1),
        FractionPair(6, 1),
        FractionPair(7, 1),
        FractionPair(8, 1),
        FractionPair(9, 1),
        FractionPair(10, 1),
    )
    five_kernels = (
        "K3(a=1)",
        "K4(a=33/25)",
        "K2+K3(a=19/20,mu=857453/1000000)",
        "SECH1(c=3/4)",
        "USINH(c=11/10)",
    )
    kernel_reports: Dict[str, Any] = {}
    total_strip_points = 0
    total_strip_violations = 0

    for kname in five_kernels:
        k_viol = 0
        min_rp: Optional[RationalPincer] = None
        max_rp: Optional[RationalPincer] = None
        for x_fp in x_grid:
            for t_fp in t_grid:
                val_rp = eval_kernel_strip_weight(kname, x_fp, t_fp)
                if fp_lt(val_rp.lo, FP_ZERO):
                    k_viol += 1
                if min_rp is None or fp_lt(val_rp.lo, min_rp.lo):
                    min_rp = val_rp
                if max_rp is None or fp_gt(val_rp.hi, max_rp.hi):
                    max_rp = val_rp
                total_strip_points += 1
        assert min_rp is not None and max_rp is not None
        total_strip_violations += k_viol
        pole_half_rp = eval_kernel_strip_weight(kname, FP_HALF, FP_ZERO)
        zero_rp = eval_kernel_strip_weight(kname, FP_ZERO, FP_ZERO)
        kernel_reports[kname] = {
            "grid_points_checked": len(x_grid) * len(t_grid),
            "strip_violations": k_viol,
            "min_strip_weight_pincer": rp_compress(min_rp, SQRT_SCALE).to_dict(8),
            "max_strip_weight_pincer": rp_compress(max_rp, SQRT_SCALE).to_dict(6),
            "H_at_0_pincer": rp_compress(zero_rp, SQRT_SCALE).to_dict(6),
            "H_at_half_pincer": rp_compress(pole_half_rp, SQRT_SCALE).to_dict(6),
        }

    # Exact algebraic witness checks for all 5 cones & guard controls:
    # 1) K3(a=1): exact identity U^2 - 3V^2 - (t^2 - 3/4)^2 == (1/4 - x^2)*(7/4 - x^2 + 14*t^2) & rational pole 1024/81
    k3_identity_violations = 0
    for x_fp in x_grid:
        for t_fp in t_grid:
            u_fp = fp_add(fp_sub(FP_ONE, fp_pow(x_fp, 2)), fp_pow(t_fp, 2))
            v_fp = fp_mul(FP_TWO, fp_mul(x_fp, t_fp))
            lhs = fp_sub(fp_sub(fp_pow(u_fp, 2), fp_mul(FractionPair(3, 1), fp_pow(v_fp, 2))), fp_pow(fp_sub(fp_pow(t_fp, 2), FractionPair(3, 4)), 2))
            rhs = fp_mul(fp_sub(FP_QUARTER, fp_pow(x_fp, 2)), fp_add(fp_sub(FractionPair(7, 4), fp_pow(x_fp, 2)), fp_mul(FractionPair(14, 1), fp_pow(t_fp, 2))))
            if not (fp_eq(lhs, rhs) and fp_ge(rhs, FP_ZERO)):
                k3_identity_violations += 1
    k3_pole_pair = fp_mul(FP_TWO, fp_div(FractionPair(8, 3), fp_pow(fp_sub(FP_ONE, FP_QUARTER), 3)))
    assert k3_identity_violations == 0 and fp_eq(k3_pole_pair, FractionPair(1024, 81))

    # 2) K4(a=33/25) branch lock + ERH-GUARD-16 spurious lower branch a = 1/2 negative control
    a_k4 = FractionPair(33, 25)
    k4_a2_gt_1 = fp_gt(fp_pow(a_k4, 2), FP_ONE)
    k4_poly_33_25 = fp_add(fp_sub(fp_mul(FP_TWO, fp_pow(a_k4, 4)), fp_mul(FractionPair(4, 1), fp_pow(a_k4, 2))), FP_ONE)
    a_spur = FP_HALF
    k4_poly_spur = fp_add(fp_sub(fp_mul(FP_TWO, fp_pow(a_spur, 4)), fp_mul(FractionPair(4, 1), fp_pow(a_spur, 2))), FP_ONE)
    # At a=1/2, x=1/2, t=1: U = 1, V = 1 -> U^4 - 6*U^2*V^2 + V^4 = -4 < 0
    k4_spur_num = fp_add(fp_sub(FP_ONE, FractionPair(6, 1)), FP_ONE)
    assert k4_a2_gt_1 and fp_gt(k4_poly_33_25, FP_ZERO) and fp_eq(k4_poly_spur, FractionPair(1, 8)) and fp_eq(k4_spur_num, FractionPair(-4, 1))

    # 3) Subthreshold K2+K3 (ERH-GUARD-16): mu_hi = 857454/10^6 negative control at x=1/2, t=763/1000
    a_mix = FractionPair(19, 20)
    mu_hi = FractionPair(857454, 1000000)
    t_v = FractionPair(763, 1000)
    u_v = fp_add(fp_sub(fp_pow(a_mix, 2), FP_QUARTER), fp_pow(t_v, 2))
    v_v = t_v
    u2_v, v2_v = fp_pow(u_v, 2), fp_pow(v_v, 2)
    mix_hi_num = fp_add(
        fp_mul(FractionPair(3, 1), fp_mul(fp_sub(FP_ONE, mu_hi), fp_sub(fp_pow(u2_v, 2), fp_pow(v2_v, 2)))),
        fp_mul(FractionPair(4, 1), fp_mul(mu_hi, fp_mul(fp_pow(a_mix, 2), fp_mul(u_v, fp_sub(u2_v, fp_mul(FractionPair(3, 1), v2_v)))))),
    )
    assert fp_lt(mix_hi_num, FP_ZERO)

    # 4) ERH-GUARD-17: strictly distinguish USINH(11/10) from USINH(1)
    usinh_1_half = eval_kernel_strip_weight("USINH(c=1)", FP_HALF, FP_ZERO)
    usinh_11_10_half = eval_kernel_strip_weight("USINH(c=11/10)", FP_HALF, FP_ZERO)
    # Exact 33-M2b D=1007 height chain: 1059345/10^6 < 4443219/2^22 < 4443220/2^22 < 10773/10^4 < 1077345/10^6 < 4518714/2^22 < 4518715/2^22 < 1084399/10^6 < 4548303/2^22
    erh17_chain = (
        FractionPair(1059345, 1000000),
        FractionPair(4443219, 4194304),
        FractionPair(4443220, 4194304),
        FractionPair(10773, 10000),
        FractionPair(1077345, 1000000),
        FractionPair(4518714, 4194304),
        FractionPair(4518715, 4194304),
        FractionPair(1084399, 1000000),
        FractionPair(4548303, 4194304),
    )
    erh17_chain_ok = all(fp_lt(erh17_chain[i], erh17_chain[i + 1]) for i in range(len(erh17_chain) - 1))
    usinh_distinct_ok = fp_lt(usinh_11_10_half.hi, usinh_1_half.lo) and erh17_chain_ok
    assert usinh_distinct_ok and total_strip_violations == 0

    return {
        "mobius_085_rat_complex": {
            "critical_line_points_checked": len(crit_ts),
            "critical_line_violations": crit_line_violations,
            "southern_hemisphere_points_checked": south_checked,
            "southern_hemisphere_violations": south_violations,
            "southern_hemisphere_min_u_norm_sq_dec": fp_fmt(south_min_u_norm_sq, 6),
            "southern_hemisphere_max_u_norm_sq_dec": fp_fmt(south_max_u_norm_sq, 6),
            "northern_hemisphere_neg_control_checked": north_checked,
            "northern_hemisphere_neg_control_violations": north_violations,
            "hilbert90_k_root_tower_checks": h90_checks,
            "hilbert90_k_root_tower_violations": h90_violations,
            "bang_zero_circle_switch_factor_pairs_ok": circle_switch_ok,
        },
        "five_strip_positive_kernel_cones": {
            "grid_dimensions": {"x_points": len(x_grid), "t_points": len(t_grid), "per_kernel": len(x_grid) * len(t_grid)},
            "total_strip_points_evaluated": total_strip_points,
            "total_strip_violations": total_strip_violations,
            "kernels": kernel_reports,
            "exact_algebraic_and_guard_controls": {
                "K3_a1_identity_violations": k3_identity_violations,
                "K3_a1_exact_rational_pole": fp_rat_str(k3_pole_pair),
                "K4_33_25_branch_lock_a2_gt_1": k4_a2_gt_1,
                "K4_33_25_gate_poly_rat": fp_rat_str(k4_poly_33_25),
                "K4_spurious_a_half_gate_poly_rat": fp_rat_str(k4_poly_spur),
                "K4_spurious_a_half_strip_num_at_half_1": fp_rat_str(k4_spur_num),
                "ERH_GUARD_16_K2K3_mu_hi_857454_violates_at_763_1000": fp_lt(mix_hi_num, FP_ZERO),
                "ERH_GUARD_17_USINH1_H_half_pincer": rp_compress(usinh_1_half, SQRT_SCALE).to_dict(6),
                "ERH_GUARD_17_USINH_11_10_H_half_pincer": rp_compress(usinh_11_10_half, SQRT_SCALE).to_dict(6),
                "ERH_GUARD_17_D1007_reattribution_chain_verified": erh17_chain_ok,
                "ERH_GUARD_17_USINH_11_10_distinct_from_USINH1": usinh_distinct_ok,
            },
        },
    }


# =============================================================================
# 5. Sub-W1B: All-Dimension Pole-Killed Weil Operator W = D_+ + R_+
#    (Compact Hat-Spline Toeplitz Exact Formulation + Pure-Int Bareiss PD & Bisection)
# =============================================================================

def b3_spline_tp(s_tp: Tuple[int, int], scale: int) -> Tuple[int, int]:
    """Exact certified cubic B-spline autocorrelation B3(s) at `scale`:
      0 <= |s| <= 1: 2/3 - s^2 + s^3 / 2   (strictly decreasing on [0, 1])
      1 <= |s| <= 2: (2 - |s|)^3 / 6        (strictly decreasing on [1, 2])
      |s| >= 2: 0
    Since B3(|s|) is strictly decreasing in |s| >= 0, interval evaluation is 100% monotone!
    """
    # Compute |s| interval [a_lo, a_hi]
    if s_tp[0] >= 0:
        a_lo, a_hi = s_tp[0], s_tp[1]
    elif s_tp[1] <= 0:
        a_lo, a_hi = -s_tp[1], -s_tp[0]
    else:
        a_lo = 0
        a_hi = -s_tp[0] if (-s_tp[0]) > s_tp[1] else s_tp[1]

    def b3_scalar(x: int) -> Tuple[int, int]:
        two_s = 2 * scale
        if x >= two_s:
            return (0, 0)
        if x <= scale:
            # 2/3 - x^2/S^2 + x^3/(2*S^3)
            s2 = scale * scale
            s3 = s2 * scale
            num = 4 * s3 - 6 * x * x * scale + 3 * x * x * x
            den = 6 * s2
            return (num // den, ceil_div(num, den))
        # (2*S - x)^3 / (6 * S^2)
        t = two_s - x
        num = t * t * t
        den = 6 * scale * scale
        return (num // den, ceil_div(num, den))

    val_lo = b3_scalar(a_hi)[0]
    val_hi = b3_scalar(a_lo)[1]
    return (val_lo, val_hi)


def eval_kernel_time_hi(kname: str, u_hi: Tuple[int, int], time_scale: int = 1) -> Tuple[int, int]:
    """Certified HI_SCALE TickPincer evaluation of time-domain kernel h_K(time_scale * |u|)."""
    assert u_hi[0] >= 0 and time_scale >= 1
    su = (u_hi[0] * time_scale, u_hi[1] * time_scale)
    if kname == "K3(a=1)":
        # (1 + u + u^2/3) * exp(-u)
        e_tp = tp_exp_neg_hi(su, HI_SCALE)
        u2 = tp_mul(su, su, HI_SCALE)
        poly = tp_add(tp_add((HI_SCALE, HI_SCALE), su), tp_scale_rat(u2, 1, 3))
        return tp_mul(poly, e_tp, HI_SCALE)
    if kname == "K4(a=33/25)":
        # au = (33/25)*u; (1 + au + (2/5)*au^2 + (1/15)*au^3) * exp(-au)
        au = tp_scale_rat(su, 33, 25)
        e_tp = tp_exp_neg_hi(au, HI_SCALE)
        au2 = tp_mul(au, au, HI_SCALE)
        au3 = tp_mul(au2, au, HI_SCALE)
        poly = tp_add(
            tp_add((HI_SCALE, HI_SCALE), au),
            tp_add(tp_scale_rat(au2, 2, 5), tp_scale_rat(au3, 1, 15)),
        )
        return tp_mul(poly, e_tp, HI_SCALE)
    if kname == "K2+K3(a=19/20,mu=857453/1000000)":
        # au = (19/20)*u; (1 + au + (mu/3)*au^2) * exp(-au)
        au = tp_scale_rat(su, 19, 20)
        e_tp = tp_exp_neg_hi(au, HI_SCALE)
        au2 = tp_mul(au, au, HI_SCALE)
        poly = tp_add(tp_add((HI_SCALE, HI_SCALE), au), tp_scale_rat(au2, 857453, 3000000))
        return tp_mul(poly, e_tp, HI_SCALE)
    if kname == "SECH1(c=3/4)":
        # 2*e / (1 + e^2) where e = exp(-(3/4)*u)
        cu = tp_scale_rat(su, 3, 4)
        e_tp = tp_exp_neg_hi(cu, HI_SCALE)
        e2 = tp_mul(e_tp, e_tp, HI_SCALE)
        return tp_div((2 * e_tp[0], 2 * e_tp[1]), tp_add((HI_SCALE, HI_SCALE), e2), HI_SCALE)
    if kname == "USINH(c=11/10)":
        # au / sinh(au) = 2*au*e / (1 - e^2) for au > 0, and 1 at au = 0
        if su[1] == 0:
            return (HI_SCALE, HI_SCALE)
        au = tp_scale_rat(su, 11, 10)
        if au[0] == 0:
            # Tiny bracket near 0: 1 - au^2/6 <= au/sinh(au) <= 1
            au2 = tp_mul(au, au, HI_SCALE)
            return (HI_SCALE - ceil_div(au2[1], 6), HI_SCALE)
        e_tp = tp_exp_neg_hi(au, HI_SCALE)
        e2 = tp_mul(e_tp, e_tp, HI_SCALE)
        num = tp_scale_rat(tp_mul(au, e_tp, HI_SCALE), 2, 1)
        den = tp_sub((HI_SCALE, HI_SCALE), e2)
        return tp_div(num, den, HI_SCALE)
    raise ValueError(f"Unknown kernel: {kname}")


def compute_arch_toeplitz_certified(m_lags: int, h_tp: Tuple[int, int]) -> Tuple[List[int], List[int]]:
    """Exact certified pure-integer Archimedean Toeplitz vector A_toep[0..m_lags-1] at MAT_SCALE.
    Returns `(mid_list, rad_list)` where true value lies strictly inside `[mid - rad, mid + rad] / MAT_SCALE`!
    Uses precomputed geometric exponential grid `e^{-y/2}` (1 `exp` call per resolution) + exact composite
    5-point Boole's rule (`nsub_0 = 128` for `d < 4`, `nsub_f = 32` for `4 <= d < 16`, `nsub_c = 16` for
    `d >= 16`) with rigorous block-split 6th-derivative Cauchy/Leibniz remainder bounds folded outwardly
    into `rad_list`:
      - For `d < 4`, `blk = 0` (`y in [0, h]`, `h <= 1`) uses the analytic removable-singularity Cauchy
        disk `|z - y_0| = 1` bound `h^7 * ||f_d^(6)||_{[0,h]} <= 6240 * h^5`, while EVERY `blk = m >= 1`
        (`y in [m*h, (m+1)*h]`) adds the exact pole-driven `1/(m*h)^7` complete-monotonicity + Leibniz
        6th-derivative Boole remainder (`R40B-BLOCK-01` fix!).
      - For `d >= 4`, all 4 support blocks stay at `y >= (d - 2)*h` and use the exact `1/((d - 2)*h)^7`
        Leibniz 6th-derivative Boole remainder.
    """
    h_lo, h_hi = h_tp
    assert h_hi <= HI_SCALE, "Mesh spacing h must satisfy h <= 1 for the blk = 0 Cauchy disk estimate!"
    nsub_0 = 128  # 32 Boole panels of 4 steps per h-block for d in {0, 1, 2, 3}
    nsub_f = 32  # 8 Boole panels of 4 steps per h-block for 4 <= d < 16
    nsub_c = 16  # 4 Boole panels of 4 steps per h-block for d >= 16
    d_fine_cut = 16
    ds_0 = (h_lo // nsub_0, ceil_div(h_hi, nsub_0))
    ds_f = (h_lo // nsub_f, ceil_div(h_hi, nsub_f))
    ds_c = (h_lo // nsub_c, ceil_div(h_hi, nsub_c))

    def build_exp_grid(ds_tp: Tuple[int, int], count: int) -> Tuple[List[Tuple[int, int]], List[Tuple[int, int]]]:
        step_half = (ds_tp[0] // 2, ceil_div(ds_tp[1], 2))
        r_tp = tp_exp_neg_hi(step_half, HI_SCALE)
        ehalf: List[Tuple[int, int]] = [(HI_SCALE, HI_SCALE)]
        etwo: List[Tuple[int, int]] = [(HI_SCALE, HI_SCALE)]
        cur = (HI_SCALE, HI_SCALE)
        for _ in range(count):
            cur = tp_mul(cur, r_tp, HI_SCALE)
            ehalf.append(cur)
            e1 = tp_mul(cur, cur, HI_SCALE)
            etwo.append(tp_mul(e1, e1, HI_SCALE))
        return ehalf, etwo

    eh_0, e2_0 = build_exp_grid(ds_0, 5 * nsub_0)
    fine_blocks = min(m_lags + 2, d_fine_cut + 2)
    eh_f, e2_f = build_exp_grid(ds_f, fine_blocks * nsub_f)
    eh_c, e2_c = build_exp_grid(ds_c, (m_lags + 2) * nsub_c)

    k_fine: List[Tuple[int, int]] = [(0, 0)]
    for j in range(1, len(eh_f)):
        k_fine.append(tp_div(eh_f[j], tp_sub((HI_SCALE, HI_SCALE), e2_f[j]), HI_SCALE))
    k_coarse: List[Tuple[int, int]] = [(0, 0)]
    for j in range(1, len(eh_c)):
        k_coarse.append(tp_div(eh_c[j], tp_sub((HI_SCALE, HI_SCALE), e2_c[j]), HI_SCALE))

    def boole_weights(nsub: int) -> List[int]:
        assert nsub % 4 == 0
        ws = [0] * (nsub + 1)
        for p_idx in range(0, nsub, 4):
            ws[p_idx] += 7
            ws[p_idx + 1] += 32
            ws[p_idx + 2] += 12
            ws[p_idx + 3] += 32
            ws[p_idx + 4] += 7
        return ws

    bw_0 = boole_weights(nsub_0)
    bw_f = boole_weights(nsub_f)
    bw_c = boole_weights(nsub_c)

    def build_b3_rel(nsub: int) -> Dict[int, List[Tuple[int, int]]]:
        table: Dict[int, List[Tuple[int, int]]] = {}
        for rel in (-2, -1, 0, 1):
            arr: List[Tuple[int, int]] = []
            for j in range(nsub + 1):
                s_num = rel * nsub + j
                s_t = ((s_num * HI_SCALE) // nsub, ceil_div(s_num * HI_SCALE, nsub))
                arr.append(b3_spline_tp(s_t, HI_SCALE))
            table[rel] = arr
        return table

    b3_f_rel = build_b3_rel(nsub_f)
    b3_c_rel = build_b3_rel(nsub_c)

    boole_den_0 = 945 * int_pow(nsub_0, 6)
    boole_den_f = 945 * int_pow(nsub_f, 6)
    boole_den_c = 945 * int_pow(nsub_c, 6)
    h2_hi = ceil_div(h_hi * h_hi, HI_SCALE)
    h4_hi = ceil_div(h2_hi * h2_hi, HI_SCALE)
    h5_hi = ceil_div(h4_hi * h_hi, HI_SCALE)

    mid_out: List[int] = [0] * m_lags
    rad_out: List[int] = [0] * m_lags

    for d in range(m_lags):
        OP_RECEIPTS["weil_toeplitz_arch_integrals"] += 1
        if d < 4:
            g0 = tp_mul(h_tp, b3_spline_tp((d * HI_SCALE, d * HI_SCALE), HI_SCALE), HI_SCALE)
            sum_lo = 0
            sum_hi = 0
            for blk in range(0, d + 2):
                for j in range(nsub_0 + 1):
                    w_b = bw_0[j]
                    idx_g = blk * nsub_0 + j
                    if idx_g == 0:
                        val = tp_scale_rat(g0, -3, 4)
                    else:
                        sm_n = (blk - d) * nsub_0 + j
                        sp_n = (blk + d) * nsub_0 + j
                        b_m = b3_spline_tp(((sm_n * HI_SCALE) // nsub_0, ceil_div(sm_n * HI_SCALE, nsub_0)), HI_SCALE)
                        b_p = b3_spline_tp(((sp_n * HI_SCALE) // nsub_0, ceil_div(sp_n * HI_SCALE, nsub_0)), HI_SCALE)
                        gy = tp_scale_rat(tp_mul(h_tp, tp_add(b_m, b_p), HI_SCALE), 1, 2)
                        num = tp_sub(tp_mul(e2_0[idx_g], g0, HI_SCALE), tp_mul(eh_0[idx_g], gy, HI_SCALE))
                        den = tp_sub((HI_SCALE, HI_SCALE), e2_0[idx_g])
                        val = tp_div(num, den, HI_SCALE)
                    sum_lo += w_b * val[0]
                    sum_hi += w_b * val[1]
            # 2 * (2 * ds_0 / 45) = 4 * ds_0 / 45
            two_int = tp_scale_rat(tp_mul((sum_lo, sum_hi), ds_0, HI_SCALE), 4, 45)
            # Rigorous block-split 6th-derivative Boole remainder on [0, (d + 2)*h] with nsub_0 = 128:
            # (1) blk = 0 (y in [0, h], removable singularity): exact Cauchy disk |z - y_0| = 1 (h <= 1) gives
            #     h^7 * ||f_d^(6)||_{[0,h]} <= 6240 * h^5 -> (4 / (945 * nsub_0^6)) * 6240 * h^5.
            rem_blk0 = ceil_div(24960 * h5_hi, boole_den_0)
            # (2) blk = m in 1..d+1 (y in [m*h, (m+1)*h]): spline switches branch so g_d(0) != g_d(y), leaving
            #     exact pole-driven 1/(m*h)^7 derivatives of g_d(0)*Q(y) - K(y)*g_d(y) (B3(d) = q_num / 6).
            q_num = 4 if d == 0 else (1 if d == 1 else 0)
            rem_pole_hi = 0
            for m_blk in range(1, d + 2):
                m2 = m_blk * m_blk
                m3 = m2 * m_blk
                m4 = m2 * m2
                m5 = m4 * m_blk
                m6 = m3 * m3
                m7 = m6 * m_blk
                blk_h_terms = (
                    ceil_div((240 + 60 * q_num) * h_hi, m7)
                    + ceil_div(240 * h_hi, m6)
                    + ceil_div(360 * h_hi, m5)
                    + ceil_div(180 * h_hi, m4)
                )
                blk_h2_terms = (
                    ceil_div((155 + 39 * q_num) * h2_hi, m6)
                    + ceil_div(172 * h2_hi, m5)
                    + ceil_div(300 * h2_hi, m4)
                    + ceil_div(180 * h2_hi, m3)
                )
                rem_pole_hi += ceil_div(4 * (blk_h_terms + blk_h2_terms), boole_den_0)
            rem_hi = rem_blk0 + rem_pole_hi + 100
            two_int = (two_int[0] - rem_hi, two_int[1] + rem_hi)
            if g0[1] > 0:
                const_t = tp_neg(tp_mul(GAMMA_PLUS_LN_PI_HI, g0, HI_SCALE))
                e2_cut = e2_0[(d + 2) * nsub_0]
                ln_cut = tp_ln_pincer_hi(tp_sub((HI_SCALE, HI_SCALE), e2_cut), HI_SCALE)
                tail_t = tp_neg(tp_mul(ln_cut, g0, HI_SCALE))
                total_hi_sc = tp_add(tp_add(const_t, two_int), tail_t)
            else:
                total_hi_sc = two_int
        else:
            use_fine = d < d_fine_cut
            nsub_u = nsub_f if use_fine else nsub_c
            ds_u = ds_f if use_fine else ds_c
            bw_u = bw_f if use_fine else bw_c
            k_grid = k_fine if use_fine else k_coarse
            b3_rel = b3_f_rel if use_fine else b3_c_rel
            b_den = boole_den_f if use_fine else boole_den_c
            sum_lo = 0
            sum_hi = 0
            for rel in (-2, -1, 0, 1):
                blk = d + rel
                b_arr = b3_rel[rel]
                base_j = blk * nsub_u
                for j in range(nsub_u + 1):
                    w_b = bw_u[j]
                    prod = tp_mul(k_grid[base_j + j], b_arr[j], HI_SCALE)
                    sum_lo += w_b * prod[0]
                    sum_hi += w_b * prod[1]
            # Multiply by h * (2 * ds_u / 45)
            val_pos = tp_scale_rat(tp_mul(h_tp, tp_mul((sum_lo, sum_hi), ds_u, HI_SCALE), HI_SCALE), 2, 45)
            # Exact certified 6th-derivative Boole remainder: (8 / (945 * nsub^6)) * (h_terms + h2_terms)
            dm2 = d - 2
            dm2_2 = dm2 * dm2
            dm2_3 = dm2_2 * dm2
            dm2_4 = dm2_2 * dm2_2
            dm2_5 = dm2_4 * dm2
            dm2_6 = dm2_3 * dm2_3
            dm2_7 = dm2_6 * dm2
            h_terms = (
                ceil_div(240 * h_hi, dm2_7)
                + ceil_div(270 * h_hi, dm2_6)
                + ceil_div(360 * h_hi, dm2_5)
                + ceil_div(180 * h_hi, dm2_4)
            )
            h2_terms = (
                ceil_div(486 * h2_hi, dm2_6)
                + ceil_div(440 * h2_hi, dm2_5)
                + ceil_div(480 * h2_hi, dm2_4)
                + ceil_div(203 * h2_hi, dm2_3)
            )
            rem_hi = ceil_div(8 * (h_terms + h2_terms), b_den) + 100
            total_hi_sc = (-val_pos[1] - rem_hi, -val_pos[0] + rem_hi)

        m_tp = tp_compress(total_hi_sc, HI_SCALE, MAT_SCALE)
        mid_v = (m_tp[0] + m_tp[1]) // 2
        rad_v = max(mid_v - m_tp[0], m_tp[1] - mid_v)
        mid_out[d] = mid_v
        rad_out[d] = rad_v
    return mid_out, rad_out


def verify_arch_toeplitz_256boole_low_lags(
    h_tp: Tuple[int, int], at_mid: Sequence[int], at_rad: Sequence[int]
) -> Tuple[List[int], int, FractionPair]:
    """Independent 256-subinterval composite Boole cross-check on lags d in {0, 1, 2, 3} (`R40B-BLOCK-01` gate).
    Returns `(ref256_mid_low4, violation_count, max_err_over_rad_fp)` at MAT_SCALE.
    """
    h_lo, h_hi = h_tp
    nsub_r = 256
    ds_r = (h_lo // nsub_r, ceil_div(h_hi, nsub_r))
    step_half = (ds_r[0] // 2, ceil_div(ds_r[1], 2))
    r_tp = tp_exp_neg_hi(step_half, HI_SCALE)
    eh_r: List[Tuple[int, int]] = [(HI_SCALE, HI_SCALE)]
    e2_r: List[Tuple[int, int]] = [(HI_SCALE, HI_SCALE)]
    cur = (HI_SCALE, HI_SCALE)
    for _ in range(5 * nsub_r):
        cur = tp_mul(cur, r_tp, HI_SCALE)
        eh_r.append(cur)
        e1 = tp_mul(cur, cur, HI_SCALE)
        e2_r.append(tp_mul(e1, e1, HI_SCALE))

    bw_r = [0] * (nsub_r + 1)
    for p_idx in range(0, nsub_r, 4):
        bw_r[p_idx] += 7
        bw_r[p_idx + 1] += 32
        bw_r[p_idx + 2] += 12
        bw_r[p_idx + 3] += 32
        bw_r[p_idx + 4] += 7

    ref_mid: List[int] = [0, 0, 0, 0]
    viol_cnt = 0
    max_ratio = FP_ZERO
    for d in range(4):
        g0 = tp_mul(h_tp, b3_spline_tp((d * HI_SCALE, d * HI_SCALE), HI_SCALE), HI_SCALE)
        sum_lo = 0
        sum_hi = 0
        for blk in range(0, d + 2):
            for j in range(nsub_r + 1):
                w_b = bw_r[j]
                idx_g = blk * nsub_r + j
                if idx_g == 0:
                    val = tp_scale_rat(g0, -3, 4)
                else:
                    sm_n = (blk - d) * nsub_r + j
                    sp_n = (blk + d) * nsub_r + j
                    b_m = b3_spline_tp(((sm_n * HI_SCALE) // nsub_r, ceil_div(sm_n * HI_SCALE, nsub_r)), HI_SCALE)
                    b_p = b3_spline_tp(((sp_n * HI_SCALE) // nsub_r, ceil_div(sp_n * HI_SCALE, nsub_r)), HI_SCALE)
                    gy = tp_scale_rat(tp_mul(h_tp, tp_add(b_m, b_p), HI_SCALE), 1, 2)
                    num = tp_sub(tp_mul(e2_r[idx_g], g0, HI_SCALE), tp_mul(eh_r[idx_g], gy, HI_SCALE))
                    den = tp_sub((HI_SCALE, HI_SCALE), e2_r[idx_g])
                    val = tp_div(num, den, HI_SCALE)
                sum_lo += w_b * val[0]
                sum_hi += w_b * val[1]
        two_int = tp_scale_rat(tp_mul((sum_lo, sum_hi), ds_r, HI_SCALE), 4, 45)
        if g0[1] > 0:
            const_t = tp_neg(tp_mul(GAMMA_PLUS_LN_PI_HI, g0, HI_SCALE))
            e2_cut = e2_r[(d + 2) * nsub_r]
            ln_cut = tp_ln_pincer_hi(tp_sub((HI_SCALE, HI_SCALE), e2_cut), HI_SCALE)
            tail_t = tp_neg(tp_mul(ln_cut, g0, HI_SCALE))
            tot_r = tp_add(tp_add(const_t, two_int), tail_t)
        else:
            tot_r = two_int
        hi_ratio = HI_SCALE // MAT_SCALE
        rm_hi = (tot_r[0] + tot_r[1]) // 2
        rr_hi = max(rm_hi - tot_r[0], tot_r[1] - rm_hi)
        ref_mid[d] = rm_hi // hi_ratio
        err_worst_hi = abs(rm_hi - at_mid[d] * hi_ratio) + rr_hi
        rad_hi = at_rad[d] * hi_ratio
        if err_worst_hi > rad_hi or rad_hi <= 0:
            viol_cnt += 1
        if rad_hi > 0:
            ratio_fp = FractionPair(err_worst_hi, rad_hi)
            if fp_gt(ratio_fp, max_ratio):
                max_ratio = ratio_fp
    return ref_mid, viol_cnt, max_ratio


def compute_prime_toeplitz_certified(
    m_lags: int,
    h_tp: Tuple[int, int],
    b_cut: int,
    pp_table: Sequence[Tuple[int, int, int, Tuple[int, int], Tuple[int, int]]],
) -> Tuple[List[int], List[int]]:
    """Exact certified pure-integer Prime-Power Toeplitz vector P_toep[0..m_lags-1] at MAT_SCALE."""
    lo_acc = [0] * m_lags
    hi_acc = [0] * m_lags
    for pm, _, _, y_tp, wt_tp in pp_table:
        if pm > b_cut:
            break
        s_tp = tp_div(y_tp, h_tp, HI_SCALE)
        q_lo = s_tp[0] // HI_SCALE
        q_hi = s_tp[1] // HI_SCALE
        d_min = max(0, q_lo - 1)
        d_max = min(m_lags - 1, q_hi + 2)
        wt_h = tp_mul(wt_tp, h_tp, HI_SCALE)
        for d in range(d_min, d_max + 1):
            b_tp = b3_spline_tp((s_tp[0] - d * HI_SCALE, s_tp[1] - d * HI_SCALE), HI_SCALE)
            if b_tp[1] > 0:
                term = tp_mul(wt_h, b_tp, HI_SCALE)
                lo_acc[d] += term[0]
                hi_acc[d] += term[1]
        for d in (0, 1):
            if d < m_lags and (s_tp[0] + d * HI_SCALE < 2 * HI_SCALE):
                b_tp = b3_spline_tp((s_tp[0] + d * HI_SCALE, s_tp[1] + d * HI_SCALE), HI_SCALE)
                if b_tp[1] > 0:
                    term = tp_mul(wt_h, b_tp, HI_SCALE)
                    lo_acc[d] += term[0]
                    hi_acc[d] += term[1]
        OP_RECEIPTS["weil_prime_power_accumulations"] += 1

    mid_out = [0] * m_lags
    rad_out = [0] * m_lags
    for d in range(m_lags):
        m_tp = tp_compress((lo_acc[d], hi_acc[d]), HI_SCALE, MAT_SCALE)
        mid_v = (m_tp[0] + m_tp[1]) // 2
        rad_v = max(mid_v - m_tp[0], m_tp[1] - mid_v)
        mid_out[d] = mid_v
        rad_out[d] = rad_v
    return mid_out, rad_out


def build_folded_toeplitz_matrix(
    t_mid: Sequence[int], t_rad: Sequence[int], h_half: int
) -> Tuple[List[List[int]], List[List[int]], List[List[int]]]:
    """Precompute symmetric even-folded Toeplitz matrices `(tf_m, tf_abs, tf_r)` ONCE per frame."""
    n_pts = h_half + 1
    tf_m: List[List[int]] = [[0] * n_pts for _ in range(n_pts)]
    tf_abs: List[List[int]] = [[0] * n_pts for _ in range(n_pts)]
    tf_r: List[List[int]] = [[0] * n_pts for _ in range(n_pts)]
    tf_m[0][0] = t_mid[0]
    tf_abs[0][0] = abs(t_mid[0])
    tf_r[0][0] = t_rad[0]
    for b in range(1, n_pts):
        v_m = 2 * t_mid[b]
        v_a = abs(v_m)
        v_r = 2 * t_rad[b]
        tf_m[0][b] = v_m
        tf_m[b][0] = v_m
        tf_abs[0][b] = v_a
        tf_abs[b][0] = v_a
        tf_r[0][b] = v_r
        tf_r[b][0] = v_r
    for a in range(1, n_pts):
        row_m = tf_m[a]
        row_a = tf_abs[a]
        row_r = tf_r[a]
        for b in range(1, n_pts):
            d1 = a - b if a >= b else b - a
            d2 = a + b
            v_m = 2 * (t_mid[d1] + t_mid[d2])
            row_m[b] = v_m
            row_a[b] = abs(v_m)
            row_r[b] = 2 * (t_rad[d1] + t_rad[d2])
    return tf_m, tf_abs, tf_r


def folded_toeplitz_gram_certified(
    c_mid: Sequence[Sequence[int]],
    c_rad: Sequence[Sequence[int]],
    tf_m: Sequence[Sequence[int]],
    tf_abs: Sequence[Sequence[int]],
    tf_r: Sequence[Sequence[int]],
    dim: int,
    h_half: int,
) -> Tuple[List[List[int]], List[List[int]]]:
    """Exact certified even-folded symmetric matrix product G = C * T_fold * C^T at MAT_SCALE,
    returning `(G_mid, G_rad)` with strict outward interval error propagation!
    """
    n_pts = h_half + 1
    ms = MAT_SCALE
    tc_mid: List[List[int]] = [[0] * n_pts for _ in range(dim)]
    tc_rad: List[List[int]] = [[0] * n_pts for _ in range(dim)]

    for j in range(dim):
        cm = c_mid[j]
        cr = c_rad[j]
        car = [abs(cm[b]) + cr[b] for b in range(n_pts)]
        out_m = tc_mid[j]
        out_r = tc_rad[j]
        for a in range(n_pts):
            tm_row = tf_m[a]
            ta_row = tf_abs[a]
            tr_row = tf_r[a]
            sm = sum(x * y for x, y in zip(tm_row, cm))
            sr = sum(x * y for x, y in zip(ta_row, cr)) + sum(x * y for x, y in zip(tr_row, car))
            out_m[a] = sm // ms
            out_r[a] = ceil_div(sr, ms) + 1

    g_mid: List[List[int]] = [[0] * dim for _ in range(dim)]
    g_rad: List[List[int]] = [[0] * dim for _ in range(dim)]
    for i in range(dim):
        ci_m = c_mid[i]
        ci_r = c_rad[i]
        ci_a = [abs(x) for x in ci_m]
        for j in range(i, dim):
            tj_m = tc_mid[j]
            tj_r = tc_rad[j]
            tj_ar = [abs(tj_m[a]) + tj_r[a] for a in range(n_pts)]
            sm = sum(x * y for x, y in zip(ci_m, tj_m))
            sr = sum(x * y for x, y in zip(ci_a, tj_r)) + sum(x * y for x, y in zip(ci_r, tj_ar))
            mv = sm // ms
            rv = ceil_div(sr, ms) + 1
            g_mid[i][j] = mv
            g_mid[j][i] = mv
            g_rad[i][j] = rv
            g_rad[j][i] = rv
    return g_mid, g_rad


def bareiss_sylvester_pd(mat: Sequence[Sequence[int]]) -> Tuple[bool, int]:
    """Exact fraction-free symmetric upper-triangle integer Bareiss elimination verifying strict
    Sylvester PD (ALL leading principal minors strictly > 0). Returns `(is_pd, positive_minors_count)`.
    """
    OP_RECEIPTS["bareiss_integer_eliminations"] += 1
    n = len(mat)
    a_work: List[List[int]] = [list(row) for row in mat]
    prev = 1
    pos_cnt = 0
    for k in range(n):
        row_k = a_work[k]
        piv = row_k[k]
        if piv <= 0:
            return False, pos_cnt
        pos_cnt += 1
        for i in range(k + 1, n):
            row_i = a_work[i]
            aik = row_k[i]  # Symmetric matrix: A[i][k] == A[k][i]
            for j in range(i, n):
                num = piv * row_i[j] - aik * row_k[j]
                assert num % prev == 0, "Bareiss exact division invariant violated!"
                row_i[j] = num // prev
        prev = piv
    return True, pos_cnt


def cert_gershgorin_op_radius(rad_mat: Sequence[Sequence[int]]) -> int:
    """Exact Gershgorin / induced L_inf operator-norm upper bound on symmetric error matrix |dM| <= rad_mat."""
    n = len(rad_mat)
    max_row = 0
    for i in range(n):
        rs = sum(rad_mat[i])
        if rs > max_row:
            max_row = rs
    return max_row


def cert_rayleigh_ratio_bareiss_bisect(
    d_mid: Sequence[Sequence[int]],
    d_eps: int,
    r_mid: Sequence[Sequence[int]],
    r_eps: int,
    bisect_steps: int = RAYLEIGH_BISECT_STEPS,
) -> Tuple[bool, RationalPincer]:
    """Exact pure-Q Bareiss Sylvester bisection certifying the generalized Rayleigh ratio
      rho = max_{x != 0} |x^T R_true x| / (x^T D_true x)
    under conservative symmetric spectral perturbations ||dD|| <= d_eps and ||dR|| <= r_eps:
      - Upper certificate: lam*(D_mid - d_eps*I) - R_mid - r_eps*I > 0 AND lam*(D_mid - d_eps*I) + R_mid - r_eps*I > 0
        ==> unconditionally rho_true < lam!
      - Lower certificate: EITHER lam*(D_mid + d_eps*I) - R_mid + r_eps*I OR lam*(D_mid + d_eps*I) + R_mid + r_eps*I
        fails Sylvester PD ==> unconditionally rho_true >= lam!
    Returns `(d_certified_pd, RationalPincer(lo, hi))` with width < 10^{-6}.
    """
    n = len(d_mid)
    d_lo_mat = [[d_mid[i][j] - (d_eps if i == j else 0) for j in range(n)] for i in range(n)]
    d_hi_mat = [[d_mid[i][j] + (d_eps if i == j else 0) for j in range(n)] for i in range(n)]
    d_pd, _ = bareiss_sylvester_pd(d_lo_mat)
    if not d_pd:
        return False, RationalPincer(FractionPair(-1, 1), FractionPair(-1, 1))

    def upper_holds(p_num: int, q_den: int) -> bool:
        m_minus = [
            [p_num * d_lo_mat[i][j] - q_den * r_mid[i][j] - (q_den * r_eps if i == j else 0) for j in range(n)]
            for i in range(n)
        ]
        ok1, _ = bareiss_sylvester_pd(m_minus)
        if not ok1:
            return False
        m_plus = [
            [p_num * d_lo_mat[i][j] + q_den * r_mid[i][j] - (q_den * r_eps if i == j else 0) for j in range(n)]
            for i in range(n)
        ]
        ok2, _ = bareiss_sylvester_pd(m_plus)
        return ok2

    def lower_still_fails(p_num: int, q_den: int) -> bool:
        m_minus = [
            [p_num * d_hi_mat[i][j] - q_den * r_mid[i][j] + (q_den * r_eps if i == j else 0) for j in range(n)]
            for i in range(n)
        ]
        ok1, _ = bareiss_sylvester_pd(m_minus)
        if not ok1:
            return True
        m_plus = [
            [p_num * d_hi_mat[i][j] + q_den * r_mid[i][j] + (q_den * r_eps if i == j else 0) for j in range(n)]
            for i in range(n)
        ]
        ok2, _ = bareiss_sylvester_pd(m_plus)
        return not ok2

    # Find initial integer upper bound hi_u
    hi_u = 1
    while not upper_holds(hi_u, 1):
        hi_u *= 2
        assert hi_u <= 128, "Rayleigh upper bound exceeded 128."

    # Bisect upper certificate [lo_u, hi_u] / den
    lo_u = 0
    den_u = 1
    for _ in range(bisect_steps):
        lo_u *= 2
        hi_u *= 2
        den_u *= 2
        mid_u = (lo_u + hi_u) // 2
        if upper_holds(mid_u, den_u):
            hi_u = mid_u
        else:
            lo_u = mid_u

    # Fast certified lower bracket: step back from lo_u in powers of 2 until lower_still_fails holds,
    # then refine only that narrow interval (cuts Bareiss calls ~2x with 100% identical rigor!)
    if not lower_still_fails(0, den_u):
        lo_fp = FP_ZERO
    else:
        cand = lo_u
        step = 1
        while cand > 0 and (not lower_still_fails(cand, den_u)):
            cand = cand - step if cand > step else 0
            step *= 2
        hi_l = lo_u
        lo_l = cand
        while hi_l - lo_l > 1:
            mid_l = (lo_l + hi_l) // 2
            if lower_still_fails(mid_l, den_u):
                lo_l = mid_l
            else:
                hi_l = mid_l
        lo_fp = FractionPair(lo_l, den_u)

    hi_fp = FractionPair(hi_u, den_u)
    assert fp_le(lo_fp, hi_fp)
    return True, RationalPincer(lo_fp, hi_fp)


def compute_pure_q_scaled_gershgorin_ub(
    d_mid: Sequence[Sequence[int]],
    d_eps: int,
    r_mid: Sequence[Sequence[int]],
    r_eps: int,
) -> Dict[str, Any]:
    """Exact pure-Q diagonally-scaled Gershgorin upper bound on generalized Rayleigh ratio rho:
      mu_D = 1 - max_i sum_{j != i} |D_ij| / sqrt(D_ii D_jj) - d_eps / min_i D_ii
      nu_R = max_i sum_{j != i} |R_ij| / sqrt(D_ii D_jj) + r_eps / min_i D_ii
      If mu_D > 0, then unconditionally rho <= nu_R / mu_D!
    """
    OP_RECEIPTS["gershgorin_pure_q_bounds"] += 1
    n = len(d_mid)
    diag_lo = [d_mid[i][i] - d_eps for i in range(n)]
    if min(diag_lo) <= 0:
        return {"valid_mu_D_positive": False, "mu_D_dec": "-1.000000", "nu_R_dec": "-1.000000", "gershgorin_ub_dec": "UNBOUNDED"}
    # Precompute certified lower bound of sqrt(diag_lo[i]) at SQRT_SCALE
    sq_d_lo = [tp_sqrt_scalar_rat(diag_lo[i], 1, SQRT_SCALE)[0] for i in range(n)]
    max_d_off = FP_ZERO
    max_r_off = FP_ZERO
    for i in range(n):
        sd_i = sq_d_lo[i]
        row_d = FP_ZERO
        row_r = FP_ZERO
        for j in range(n):
            if i == j:
                continue
            den_ij = sd_i * sq_d_lo[j]  # lower bound on sqrt(d_i d_j) * SQRT_SCALE^2
            if d_mid[i][j] != 0:
                row_d = fp_add(row_d, FractionPair(abs(d_mid[i][j]) * SQRT_SCALE * SQRT_SCALE, den_ij))
            if r_mid[i][j] != 0:
                row_r = fp_add(row_r, FractionPair(abs(r_mid[i][j]) * SQRT_SCALE * SQRT_SCALE, den_ij))
        # Compress row sums outwardly to SQRT_SCALE to keep denominators crisp
        row_d = rp_compress(rp_point(row_d), SQRT_SCALE).hi
        row_r = rp_compress(rp_point(row_r), SQRT_SCALE).hi
        if fp_gt(row_d, max_d_off):
            max_d_off = row_d
        if fp_gt(row_r, max_r_off):
            max_r_off = row_r
    min_d = min(diag_lo)
    eps_d_term = rp_compress(rp_point(FractionPair(d_eps, min_d)), SQRT_SCALE).hi
    eps_r_term = rp_compress(rp_point(FractionPair(r_eps, min_d)), SQRT_SCALE).hi
    mu_d = fp_sub(FP_ONE, fp_add(max_d_off, eps_d_term))
    nu_r = fp_add(max_r_off, eps_r_term)
    if fp_gt(mu_d, FP_ZERO):
        ub = rp_compress(rp_point(fp_div(nu_r, mu_d)), SQRT_SCALE).hi
        return {
            "valid_mu_D_positive": True,
            "mu_D_dec": fp_fmt(mu_d, 6),
            "nu_R_dec": fp_fmt(nu_r, 6),
            "gershgorin_ub_dec": fp_fmt(ub, 6),
            "gershgorin_ub_rat": fp_rat_str(ub),
            "gershgorin_alone_proves_lt_1": fp_lt(ub, FP_ONE),
        }
    return {
        "valid_mu_D_positive": False,
        "mu_D_dec": fp_fmt(mu_d, 6),
        "nu_R_dec": fp_fmt(nu_r, 6),
        "gershgorin_ub_dec": "UNBOUNDED",
        "gershgorin_alone_proves_lt_1": False,
    }


def evaluate_weil_suite_for_scale(
    time_scale: int,
    kernel_names: Sequence[str],
    pp_table: Sequence[Tuple[int, int, int, Tuple[int, int], Tuple[int, int]]],
    shared_frame_cache: Dict[int, Dict[str, Any]],
) -> Dict[str, Any]:
    """Evaluate all 5 kernel families across all 5 (dim, B) frames at given time_scale (1 = canonical, 2 = 2x ray)."""
    per_kernel: Dict[str, Dict[str, Any]] = {kn: {} for kn in kernel_names}
    all_25_d_pd = True
    all_25_w_pd = True
    all_25_arch_pd = True
    a_mat_256boole_low4_viols = 0
    max_a_mat_low4_err_over_rad = FP_ZERO
    scale_ratio = MAT_SCALE // BAREISS_SCALE  # 10^3

    for dim, b_cut, h_half in FRAME_SPECS:
        fr = shared_frame_cache[dim]
        af_m, af_a, af_r = fr["af_m"], fr["af_a"], fr["af_r"]
        pf_m, pf_a, pf_r = fr["pf_m"], fr["pf_a"], fr["pf_r"]
        us_hi = fr["us_hi"]
        coshs_hi = fr["coshs_hi"]
        cos_om_u = fr["cos_om_u"]
        n_pts = h_half + 1

        for kname in kernel_names:
            hk_hi = [eval_kernel_time_hi(kname, us_hi[a], time_scale) for a in range(n_pts)]
            # Pole value p0 = sum_{a=0..H} mult[a] * hk[a] * cosh(u_a / 2)
            p0_lo = 0
            p0_hi = 0
            for a in range(n_pts):
                m_f = 1 if a == 0 else 2
                prod = tp_mul(hk_hi[a], coshs_hi[a], HI_SCALE)
                p0_lo += m_f * prod[0]
                p0_hi += m_f * prod[1]
            p0_tp = (p0_lo, p0_hi)
            assert p0_tp[0] > 0

            # Build exact pole-killed basis C[j][a] = hk[a]*cos(om_j*u_a) - c_j*hk[a] at MAT_SCALE
            c_mid: List[List[int]] = []
            c_rad: List[List[int]] = []
            max_pole_resid_hi = 0
            for j in range(dim):
                cos_j = cos_om_u[j]
                wj_hi = [tp_mul(hk_hi[a], cos_j[a], HI_SCALE) for a in range(n_pts)]
                pj_lo = 0
                pj_hi = 0
                for a in range(n_pts):
                    m_f = 1 if a == 0 else 2
                    prod = tp_mul(wj_hi[a], coshs_hi[a], HI_SCALE)
                    pj_lo += m_f * prod[0]
                    pj_hi += m_f * prod[1]
                cj_tp = tp_div((pj_lo, pj_hi), p0_tp, HI_SCALE)
                # Verify pole killing: sum mult[a]*(wj - cj*hk)*cosh contains 0!
                pole_check_lo = 0
                pole_check_hi = 0
                row_m = [0] * n_pts
                row_r = [0] * n_pts
                for a in range(n_pts):
                    phi_tp = tp_sub(wj_hi[a], tp_mul(cj_tp, hk_hi[a], HI_SCALE))
                    m_f = 1 if a == 0 else 2
                    pc = tp_mul(phi_tp, coshs_hi[a], HI_SCALE)
                    pole_check_lo += m_f * pc[0]
                    pole_check_hi += m_f * pc[1]
                    comp = tp_compress(phi_tp, HI_SCALE, MAT_SCALE)
                    mv = (comp[0] + comp[1]) // 2
                    rv = max(mv - comp[0], comp[1] - mv)
                    row_m[a] = mv
                    row_r[a] = rv
                assert pole_check_lo <= 0 <= pole_check_hi, "Exact pole killing failed!"
                p_res = max(-pole_check_lo, pole_check_hi)
                if p_res > max_pole_resid_hi:
                    max_pole_resid_hi = p_res
                c_mid.append(row_m)
                c_rad.append(row_r)

            a_mid, a_rad = folded_toeplitz_gram_certified(c_mid, c_rad, af_m, af_a, af_r, dim, h_half)
            p_mid, p_rad = folded_toeplitz_gram_certified(c_mid, c_rad, pf_m, pf_a, pf_r, dim, h_half)

            # Fast exact banded check of A_mat against 256-Boole low-lag reference (R40B-BLOCK-01 gate):
            delta_low4 = fr["delta_low4"]
            tc_delta: List[List[int]] = [[0] * n_pts for _ in range(dim)]
            for r_j in range(dim):
                cm_j = c_mid[r_j]
                out_d = tc_delta[r_j]
                for a_i in range(n_pts):
                    acc_d = 0
                    if a_i == 0:
                        acc_d += delta_low4[0] * cm_j[0]
                        for b_k in range(1, min(4, n_pts)):
                            acc_d += 2 * delta_low4[b_k] * cm_j[b_k]
                    else:
                        if a_i < 4:
                            acc_d += 2 * delta_low4[a_i] * cm_j[0]
                        b_lo = max(1, a_i - 3)
                        b_hi = min(n_pts - 1, a_i + 3)
                        for b_k in range(b_lo, b_hi + 1):
                            d1 = a_i - b_k if a_i >= b_k else b_k - a_i
                            d2 = a_i + b_k
                            v_d = delta_low4[d1] + (delta_low4[d2] if d2 < 4 else 0)
                            acc_d += 2 * v_d * cm_j[b_k]
                        # Also catch b_k outside [a_i-3, a_i+3] only impossible since d2 = a_i + b_k >= 2 > 3 whenever b_k > a_i+3
                    out_d[a_i] = acc_d // MAT_SCALE
            for i_e in range(dim):
                ci_m = c_mid[i_e]
                for j_e in range(i_e, dim):
                    td_j = tc_delta[j_e]
                    da_ij = abs(sum(x * y for x, y in zip(ci_m, td_j)) // MAT_SCALE) + 2
                    ar_ij = a_rad[i_e][j_e]
                    if da_ij > ar_ij or ar_ij <= 0:
                        a_mat_256boole_low4_viols += 1
                    if ar_ij > 0:
                        r_fp = FractionPair(da_ij, ar_ij)
                        if fp_gt(r_fp, max_a_mat_low4_err_over_rad):
                            max_a_mat_low4_err_over_rad = r_fp

            # Scale matrices cleanly to BAREISS_SCALE (10^11) with conservative outward error rounding!
            a_b = [[a_mid[i][j] // scale_ratio for j in range(dim)] for i in range(dim)]
            a_err_b = [[ceil_div(a_rad[i][j], scale_ratio) + 1 for j in range(dim)] for i in range(dim)]
            p_b = [[p_mid[i][j] // scale_ratio for j in range(dim)] for i in range(dim)]
            p_err_b = [[ceil_div(p_rad[i][j], scale_ratio) + 1 for j in range(dim)] for i in range(dim)]

            # Canonical pole-killed Weil operator W = D_+ + R_+ = W_arch - P(B)
            # where D_+ = W_arch - diag(P(B)), R_+ = -offdiag(P(B))
            d_b = [[a_b[i][j] - (p_b[i][j] if i == j else 0) for j in range(dim)] for i in range(dim)]
            d_err_b = [[a_err_b[i][j] + (p_err_b[i][j] if i == j else 0) for j in range(dim)] for i in range(dim)]
            r_b = [[-(p_b[i][j] if i != j else 0) for j in range(dim)] for i in range(dim)]
            r_err_b = [[(p_err_b[i][j] if i != j else 0) for j in range(dim)] for i in range(dim)]
            w_b = [[d_b[i][j] + r_b[i][j] for j in range(dim)] for i in range(dim)]
            w_err_b = [[d_err_b[i][j] + r_err_b[i][j] for j in range(dim)] for i in range(dim)]
            neg_p_b = [[-p_b[i][j] for j in range(dim)] for i in range(dim)]

            eps_a = cert_gershgorin_op_radius(a_err_b)
            eps_p = cert_gershgorin_op_radius(p_err_b)
            eps_d = cert_gershgorin_op_radius(d_err_b)
            eps_r = cert_gershgorin_op_radius(r_err_b)
            eps_w = cert_gershgorin_op_radius(w_err_b)

            # Exact integer Bareiss Sylvester PD on W_arch - eps_a*I, D_+ - eps_d*I, W - eps_w*I!
            a_pd, a_minors = bareiss_sylvester_pd([[a_b[i][j] - (eps_a if i == j else 0) for j in range(dim)] for i in range(dim)])
            d_pd, d_minors = bareiss_sylvester_pd([[d_b[i][j] - (eps_d if i == j else 0) for j in range(dim)] for i in range(dim)])
            w_pd, w_minors = bareiss_sylvester_pd([[w_b[i][j] - (eps_w if i == j else 0) for j in range(dim)] for i in range(dim)])
            if not a_pd:
                all_25_arch_pd = False
            if not d_pd:
                all_25_d_pd = False
            if not w_pd:
                all_25_w_pd = False

            # Exact pure-Q Bareiss Sylvester Rayleigh bisection on (D_+, R_+) AND on (W_arch, -P(B))!
            # Canonical s=1 primary (D_+, R_+) certified to full 22-step (< 5e-7 < 1e-6); companion metrics at 16-step!
            primary_steps = RAYLEIGH_BISECT_STEPS if time_scale == 1 else 16
            d_ok_bis, rho_dr_rp = cert_rayleigh_ratio_bareiss_bisect(d_b, eps_d, r_b, eps_r, primary_steps)
            a_ok_bis, rho_ap_rp = cert_rayleigh_ratio_bareiss_bisect(a_b, eps_a, neg_p_b, eps_p, 16)
            assert d_ok_bis == d_pd and a_ok_bis == a_pd
            gersh_dr = compute_pure_q_scaled_gershgorin_ub(d_b, eps_d, r_b, eps_r)

            # Verify Gershgorin upper bound >= exact Bareiss lower bound whenever valid!
            if gersh_dr["valid_mu_D_positive"]:
                g_u, g_v = map(int, gersh_dr["gershgorin_ub_rat"].split("/"))
                assert fp_le(rho_dr_rp.lo, FractionPair(g_u, g_v))

            per_kernel[kname][f"dim_{dim}"] = {
                "dim": dim,
                "lcm_anchor_B": b_cut,
                "hat_half_nodes_H": h_half,
                "arch_bareiss_pd": a_pd,
                "D_plus_bareiss_pd": d_pd,
                "W_bareiss_pd": w_pd,
                "bareiss_positive_minors": {"W_arch": a_minors, "D_plus": d_minors, "W": w_minors},
                "outward_op_error_ticks_1e11": {"eps_arch": eps_a, "eps_D": eps_d, "eps_R": eps_r, "eps_W": eps_w},
                "pole_killing_enclosure_contains_zero": True,
                "max_pole_interval_halfwidth_1e18": max_pole_resid_hi,
                "rayleigh_rho_D_plus_R_plus": rho_dr_rp.to_dict(6),
                "rayleigh_rho_D_plus_R_plus_str": rho_dr_rp.bracket_str(6),
                "rho_strictly_below_1": fp_lt(rho_dr_rp.hi, FP_ONE),
                "gershgorin_pure_q_ub": gersh_dr,
                "unabsorbed_arch_rayleigh_rho_A_negP": rho_ap_rp.to_dict(6),
                "unabsorbed_arch_rho_strictly_below_1": fp_lt(rho_ap_rp.hi, FP_ONE),
            }

    return {
        "time_scale": time_scale,
        "all_25_W_arch_bareiss_pd": all_25_arch_pd,
        "all_25_D_plus_bareiss_pd": all_25_d_pd,
        "all_25_W_bareiss_pd": all_25_w_pd,
        "a_mat_256boole_low4_violations": a_mat_256boole_low4_viols,
        "max_a_mat_low4_err_over_rad_dec": fp_fmt(max_a_mat_low4_err_over_rad, 6),
        "max_a_mat_low4_err_over_rad_rat": fp_rat_str(max_a_mat_low4_err_over_rad),
        "per_kernel": per_kernel,
    }


def run_sub_W1B(
    pp_table: Sequence[Tuple[int, int, int, Tuple[int, int], Tuple[int, int]]],
) -> Dict[str, Any]:
    """Sub-W1B: All-Dimension Pole-Killed Weil Operator W = D_+ + R_+ across
      dims = [4, 8, 12, 16, 24], lcmAnchor B = [12, 60, 720, 2520, 27720],
      comparing ALL 5 Stage-10 kernel families at canonical s = 1 AND scaled strip-positive ray s = 2.
    """
    five_kernels = (
        "K3(a=1)",
        "K4(a=33/25)",
        "K2+K3(a=19/20,mu=857453/1000000)",
        "SECH1(c=3/4)",
        "USINH(c=11/10)",
    )

    # Precompute shared frame Toeplitz vectors & cosine tables ONCE across all kernels and scales!
    shared_frame_cache: Dict[int, Dict[str, Any]] = {}
    toep_low4_total_viols = 0
    toep_low4_max_err_over_rad = FP_ZERO
    toep_low4_per_dim: Dict[str, Any] = {}
    for dim, b_cut, h_half in FRAME_SPECS:
        ln_b = tp_ln_nat_hi(b_cut)
        l_tp = tp_scale_rat(ln_b, 1, 2)
        h_tp = tp_scale_rat(l_tp, 1, h_half + 1)
        m_lags = 2 * h_half + 1
        at_mid, at_rad = compute_arch_toeplitz_certified(m_lags, h_tp)
        ref256_low4, v_low4, mr_low4 = verify_arch_toeplitz_256boole_low_lags(h_tp, at_mid, at_rad)
        toep_low4_total_viols += v_low4
        if fp_gt(mr_low4, toep_low4_max_err_over_rad):
            toep_low4_max_err_over_rad = mr_low4
        toep_low4_per_dim[f"dim_{dim}"] = {
            "lags_checked": 4,
            "violations": v_low4,
            "max_err_over_rad_dec": fp_fmt(mr_low4, 6),
            "max_err_over_rad_rat": fp_rat_str(mr_low4),
        }
        delta_low4 = [ref256_low4[d_i] - at_mid[d_i] for d_i in range(4)]
        pt_mid, pt_rad = compute_prime_toeplitz_certified(m_lags, h_tp, b_cut, pp_table)
        af_m, af_a, af_r = build_folded_toeplitz_matrix(at_mid, at_rad, h_half)
        pf_m, pf_a, pf_r = build_folded_toeplitz_matrix(pt_mid, pt_rad, h_half)
        us_hi = [(a * h_tp[0], a * h_tp[1]) for a in range(h_half + 1)]
        coshs_hi = [tp_cosh_hi(tp_scale_rat(u_a, 1, 2), HI_SCALE) for u_a in us_hi]
        cos_om_u: List[List[Tuple[int, int]]] = []
        for j in range(dim):
            om = FREQ_BASE + FREQ_STEP * j
            cos_om_u.append([tp_cos_any_hi((om * u_a[0], om * u_a[1])) for u_a in us_hi])
        shared_frame_cache[dim] = {
            "af_m": af_m,
            "af_a": af_a,
            "af_r": af_r,
            "pf_m": pf_m,
            "pf_a": pf_a,
            "pf_r": pf_r,
            "us_hi": us_hi,
            "coshs_hi": coshs_hi,
            "cos_om_u": cos_om_u,
            "delta_low4": delta_low4,
        }

    # Primary canonical suite (s = 1, exact Sub-W1A parameters)
    suite_s1 = evaluate_weil_suite_for_scale(1, five_kernels, pp_table, shared_frame_cache)
    # Companion 2x scaled strip-positive ray suite (s = 2: 2*a_K inside certified strip-positive cone)
    suite_s2 = evaluate_weil_suite_for_scale(2, five_kernels, pp_table, shared_frame_cache)

    # Select best_kernel_family dynamically on canonical s = 1 by minimizing worst-case rho_hi across all 5 dims!
    best_kernel = ""
    best_max_rho_hi: Optional[FractionPair] = None
    kernel_summary_s1: Dict[str, Any] = {}
    for kname in five_kernels:
        k_dims = suite_s1["per_kernel"][kname]
        worst_hi = FP_ZERO
        all_lt_1 = True
        all_pd = True
        for dim in DIMS_EVALUATED:
            rec = k_dims[f"dim_{dim}"]
            hi_u, hi_v = map(int, rec["rayleigh_rho_D_plus_R_plus"]["hi_rat"].split("/"))
            hi_fp = FractionPair(hi_u, hi_v)
            if fp_gt(hi_fp, worst_hi):
                worst_hi = hi_fp
            if not rec["rho_strictly_below_1"]:
                all_lt_1 = False
            if not (rec["D_plus_bareiss_pd"] and rec["W_bareiss_pd"]):
                all_pd = False
        kernel_summary_s1[kname] = {
            "all_dims_bareiss_pd": all_pd,
            "rho_strictly_below_1_all_5_dims": all_lt_1,
            "max_rho_hi_across_5_dims_dec": fp_fmt(worst_hi, 6),
            "max_rho_hi_across_5_dims_rat": fp_rat_str(worst_hi),
            "rho_by_dim_str": {f"dim_{d}": k_dims[f"dim_{d}"]["rayleigh_rho_D_plus_R_plus_str"] for d in DIMS_EVALUATED},
        }
        if all_pd and (best_max_rho_hi is None or fp_lt(worst_hi, best_max_rho_hi)):
            best_max_rho_hi = worst_hi
            best_kernel = kname

    assert best_kernel != "" and best_max_rho_hi is not None
    best_dims = suite_s1["per_kernel"][best_kernel]
    best_all_lt_1 = all(best_dims[f"dim_{d}"]["rho_strictly_below_1"] for d in DIMS_EVALUATED)
    # Enforce < 10^-6 certified RationalPincer enclosure width on ALL 5 tested dims for winning kernel!
    one_micro = FractionPair(1, 1000000)
    best_all_width_lt_1e6 = True
    for d_chk in DIMS_EVALUATED:
        r_d = best_dims[f"dim_{d_chk}"]["rayleigh_rho_D_plus_R_plus"]
        lo_u, lo_v = map(int, r_d["lo_rat"].split("/"))
        hi_u, hi_v = map(int, r_d["hi_rat"].split("/"))
        if not fp_lt(fp_sub(FractionPair(hi_u, hi_v), FractionPair(lo_u, lo_v)), one_micro):
            best_all_width_lt_1e6 = False
    assert best_all_width_lt_1e6, "Winning kernel Rayleigh enclosure width exceeded 1e-6!"
    best_rho_by_dim = {f"dim_{d}": best_dims[f"dim_{d}"]["rayleigh_rho_D_plus_R_plus_str"] for d in DIMS_EVALUATED}

    # Summarize s = 2 ray companion (showing how s = 2 brings even unabsorbed rho(W_arch, -P) < 1 on 3/5 kernels!)
    s2_unabsorbed_all_lt_1 = {
        kname: all(suite_s2["per_kernel"][kname][f"dim_{d}"]["unabsorbed_arch_rho_strictly_below_1"] for d in DIMS_EVALUATED)
        for kname in five_kernels
    }

    w1_guards = [
        (
            "R40B-GUARD-W1-01 (Finite-Dim Bareiss Certification vs. All-Dimension Uniform Closure Obligation): "
            f"Exact integer Bareiss Sylvester PD + certified <1e-6 Rayleigh bisection verifies W = D_+ + R_+ > 0 "
            f"on all 25/25 canonical (kernel x dim, B) frames (dims 4..24, lcmAnchor B = 12..27,720) with "
            f"{best_kernel} strictly clearing rho(dim, B) < 1 on all 5 tested dims (max rho_hi = "
            f"{fp_fmt(best_max_rho_hi, 6)}), yet an all-dimension uniform operator bound sup_{{n, B}} rho(n, B) < 1 "
            "remains UNPROVED (`all_dim_uniform_operator_bound_proved = false`) because arbitrary frequency-gap "
            "refinement Delta_omega -> 0 and B -> infinity require a symbolic off-diagonal prime-phase cancellation law."
        ),
        (
            "R40B-GUARD-W1-02 (Zero-Spike Positive-Eigenvalue Asymmetry on Unabsorbed W_arch vs. -P(B)): "
            "On canonical unscaled s = 1 packets, W = W_arch - P(B) stays strictly PD on all 25/25 frames "
            "(every eigenvalue of W_arch^{-1/2}(-P)W_arch^{-1/2} stays strictly > -1), YET its positive "
            "zero-spike eigenvalue lambda_max exceeds +1 at dim >= 12 (2.06 for SECH1(3/4) at dim = 24), "
            "separating the two-sided norm |x^T P x| < x^T W_arch x from one-sided positivity W_arch - P > 0; "
            "moving inward along the certified strip-positive ray (s = 2) restores even the two-sided unabsorbed "
            "bound rho(W_arch, -P) < 1 across all 5 dims for SECH1(3/2), USINH(11/5), and K4(66/25)."
        ),
        (
            "R40B-GUARD-W1-03 (Exponential Fourier Localization & Gershgorin Insufficiency on Intermediate Dims): "
            "SECH1(c=3/4) strictly beats all 4 rival kernels on canonical s = 1 because exponential Fourier decay "
            "suppresses cross-mode off-diagonal prime coupling R_+ (whereas polynomial-tail K3, K4, K2+K3 and "
            "USINH(11/10) exceed rho = 1 at dim = 8); furthermore, pure-Q scaled Gershgorin upper bounds exceed 1 "
            "at dim = 8 and dim = 12 even for SECH1(3/4), proving exact Bareiss Sylvester bisection is strictly "
            "sharper than diagonal-dominance estimates."
        ),
        (
            "R40B-GUARD-W1-04 (RH-GUARD-16b Growing Anchor & RH-GUARD-28 One-Sided Mellin Collar Lock): "
            "Zero-tail compact Guinand-Weil support [-ln(B)/2, ln(B)/2] grows strictly with lcmAnchor B in "
            "{12, 60, 720, 2520, 27720} (rejecting fixed Squarorial 900 under bandwidth dilution), and zero "
            "collar-free even reflection is invoked anywhere."
        ),
    ]

    return {
        "dims_evaluated": list(DIMS_EVALUATED),
        "lcm_anchor_ladder": list(LCM_ANCHOR_LADDER),
        "frequency_ladder_spec": {"omega_base": FREQ_BASE, "omega_step": FREQ_STEP, "formula": "omega_j = 32 + 4*j"},
        "bareiss_pd_all_25_canonical_frames": bool(
            suite_s1["all_25_W_arch_bareiss_pd"]
            and suite_s1["all_25_D_plus_bareiss_pd"]
            and suite_s1["all_25_W_bareiss_pd"]
        ),
        "bareiss_pd_all_25_scaled_s2_frames": bool(
            suite_s2["all_25_W_arch_bareiss_pd"]
            and suite_s2["all_25_D_plus_bareiss_pd"]
            and suite_s2["all_25_W_bareiss_pd"]
        ),
        "best_kernel_family": best_kernel,
        "best_kernel_rho_strictly_below_1_all_tested_dims": best_all_lt_1,
        "best_kernel_rayleigh_ratio_rho_by_dim": best_rho_by_dim,
        "canonical_s1_kernel_summary": kernel_summary_s1,
        "canonical_s1_full_suite": suite_s1,
        "scaled_ray_s2_unabsorbed_rho_lt_1_all_5_dims": s2_unabsorbed_all_lt_1,
        "scaled_ray_s2_full_suite": suite_s2,
        "r40b_block_01_arch_toep_256boole_crosscheck": {
            "low_lags_checked_total": 20,
            "a_toep_0_to_3_violations": toep_low4_total_viols,
            "max_a_toep_err_over_rad_dec": fp_fmt(toep_low4_max_err_over_rad, 6),
            "max_a_toep_err_over_rad_rat": fp_rat_str(toep_low4_max_err_over_rad),
            "per_dim": toep_low4_per_dim,
            "s1_a_mat_low4_violations_across_25_frames": suite_s1["a_mat_256boole_low4_violations"],
            "s1_max_a_mat_low4_err_over_rad_dec": suite_s1["max_a_mat_low4_err_over_rad_dec"],
            "s2_a_mat_low4_violations_across_25_frames": suite_s2["a_mat_256boole_low4_violations"],
            "s2_max_a_mat_low4_err_over_rad_dec": suite_s2["max_a_mat_low4_err_over_rad_dec"],
            "strictly_below_half_rad": fp_lt(toep_low4_max_err_over_rad, FractionPair(1, 2)),
        },
        "all_dim_uniform_operator_bound_proved": False,
        "w1_guards": w1_guards,
    }


# =============================================================================
# 6. Built-In Strict NFF-LAW-2c+ AST Self-Audit, Zero-Float & Zero-Timing Validators
# =============================================================================

def self_audit_nff_law_2c(script_path: Path) -> Dict[str, Any]:
    """AST self-audit verifying 0 ast.Pow, 0 pow(), 0 math.log/exp/sin/cos/pi/sqrt,
    0 float()/float literals, 0 ast.Div (`/`), 0 complex/1j, 0 gcd/lcm/Fraction,
    0 slice steps, and 0 banned names/tables.
    """
    src = script_path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(script_path))

    banned_imports = {"sym" + "py", "c" + "sv", "frac" + "tions", "mp" + "math", "num" + "py", "c" + "math", "ES_" + "Zeros", "Fiber" + "Space", "Five" + "UP"}
    banned_attrs = {
        "g" + "cd",
        "l" + "cm",
        "l" + "og",
        "log" + "2",
        "log" + "10",
        "e" + "xp",
        "s" + "in",
        "c" + "os",
        "t" + "an",
        "si" + "nh",
        "co" + "sh",
        "sq" + "rt",
        "p" + "i",
        "to_" + "csv",
        "e" + "1",
    }
    banned_names = {
        "build_" + "spf",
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
    transcendental_math_count = 0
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
                if isinstance(node.value, ast.Name) and node.value.id == "math":
                    transcendental_math_count += 1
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
        and transcendental_math_count == 0
        and float_literal_count == 0
        and float_call_count == 0
        and truediv_count == 0
        and complex_const_count == 0
        and complex_call_count == 0
        and slice_step_count == 0
        and len(banned_hits) == 0
    )
    assert passed, (
        f"Self-audit failed: pow={ast_pow_count}/{pow_call_count}, math_trans={transcendental_math_count}, "
        f"float={float_literal_count}/{float_call_count}, div={truediv_count}, "
        f"complex={complex_const_count}/{complex_call_count}, slice={slice_step_count}, hits={banned_hits}"
    )
    return {
        "audit_passed": passed,
        "ast_pow_count": ast_pow_count,
        "pow_call_count": pow_call_count,
        "transcendental_math_count": transcendental_math_count,
        "float_literal_count": float_literal_count,
        "float_call_count": float_call_count,
        "truediv_count": truediv_count,
        "complex_const_count": complex_const_count,
        "complex_call_count": complex_call_count,
        "slice_step_count": slice_step_count,
        "banned_hits": banned_hits,
    }


def count_json_floats_recursive(obj: Any) -> int:
    """Recursively verify ZERO Python/JSON float instances anywhere in the receipt."""
    if isinstance(obj, float):
        return 1
    if isinstance(obj, dict):
        return sum(count_json_floats_recursive(v) for v in obj.values())
    if isinstance(obj, (list, tuple)):
        return sum(count_json_floats_recursive(v) for v in obj)
    return 0


def count_timing_artifacts_in_json(obj: Any) -> List[str]:
    """WARN-1 guard: verify 0 wall-clock timestamps, elapsed durations, or archived timing strings in JSON."""
    hits: List[str] = []
    banned_key_fragments = ("timestamp", "elapsed", "duration", "wall_clock", "runtime_s", "runtime_ms", "started_at", "finished_at")
    iso_re = re.compile(r"\b20\d{2}-\d{2}-\d{2}[T ]\d{2}:\d{2}")

    def _walk(node: Any, path: str) -> None:
        if isinstance(node, dict):
            for k, v in node.items():
                k_low = str(k).lower()
                if any(frag in k_low for frag in banned_key_fragments):
                    hits.append(f"key:{path}.{k}")
                _walk(v, f"{path}.{k}")
        elif isinstance(node, (list, tuple)):
            for idx, item in enumerate(node):
                _walk(item, f"{path}[{idx}]")
        elif isinstance(node, str):
            if iso_re.search(node):
                hits.append(f"iso_str:{path}")

    _walk(obj, "$")
    return hits


def fingerprint_custody_files() -> Dict[str, Any]:
    files_map: Dict[str, Any] = {}
    for label, rel_path in CUSTODY_FILES.items():
        full_path = EFT_ROOT.joinpath(rel_path)
        assert full_path.is_file(), f"Missing custody file: {full_path}"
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
# 7. Deterministic Main
# =============================================================================

def main() -> int:
    t0_ns = time.perf_counter_ns()

    # 1. Seal PROSPECTIVE_FORECAST BEFORE reading external files or opening physical loops
    prospective_sha = sha256_bytes(canonical_json_bytes(PROSPECTIVE_FORECAST))
    print(f"[R40B-W1] Prospective forecast SHA-256: {prospective_sha}", flush=True)

    # 2. Strict NFF-LAW-2c+ AST self-audit
    self_audit = self_audit_nff_law_2c(SCRIPT_PATH)
    print(
        "[R40B-W1] Self-audit NFF-LAW-2c+: PASS "
        "(0 ast.Pow, 0 pow, 0 math-trans, 0 float, 0 complex, 0 TrueDiv, 0 slice-step, 0 gcd/lcm/Fraction)",
        flush=True,
    )

    # 3. Fingerprint read-only custody files AFTER sealing forecast
    custody_rec = fingerprint_custody_files()

    # 4. Build pure-addition prime bank & prime-power table up to B_max = 27,720
    prime_bank = build_prime_bank_pure_addition(BANK_PRIME_LIMIT)
    main_bank_check = verify_full_prefix_prime_bank(
        prime_bank, LCM_ANCHOR_LADDER[-1] * LCM_ANCHOR_LADDER[-1], "main_bank_27750_for_B27720"
    )
    assert main_bank_check["accepted"]
    pp_table = build_prime_power_table(prime_bank, LCM_ANCHOR_LADDER[-1])
    t1_ns = time.perf_counter_ns()
    print(
        f"[R40B-W1] Prime bank ({len(prime_bank)} primes) + prime-power table ({len(pp_table)} p^m <= 27720) "
        f"ready in {_fmt_ns_elapsed(t1_ns - t0_ns)}",
        flush=True,
    )

    # 5. Mandatory EFT + Stage-10 Hard Guards
    guards_rec = run_mandatory_guards_and_stage10_controls(prime_bank, pp_table)
    t2_ns = time.perf_counter_ns()
    print(
        f"[R40B-W1] Mandatory EFT + Stage-10 Guards (FLK/V21/W2W/R39C/RH-16b/RH-28/ERH-13 + 14-Sp + inv3D) "
        f"in {_fmt_ns_elapsed(t2_ns - t1_ns)}",
        flush=True,
    )

    # 6. Sub-W1A: #085 Circle-Pencil Pure-Q RatComplex + 5 Strip-Positive Kernel Cones
    sub_w1a = run_sub_W1A()
    t3_ns = time.perf_counter_ns()
    print(
        f"[R40B-W1] Sub-W1A (#085 RatComplex + 5 Stage-10 Strip-Positive Kernel Cones) "
        f"in {_fmt_ns_elapsed(t3_ns - t2_ns)}",
        flush=True,
    )

    # 7. Sub-W1B: All-Dimension Pole-Killed Weil Operator W = D_+ + R_+ (dims 4..24, B = 12..27720)
    sub_w1b = run_sub_W1B(pp_table)
    t4_ns = time.perf_counter_ns()
    print(
        f"[R40B-W1] Sub-W1B (All-Dim Pole-Killed Weil W=D_++R_+ Bareiss PD & <1e-6 Rayleigh Bisection) "
        f"in {_fmt_ns_elapsed(t4_ns - t3_ns)}",
        flush=True,
    )

    # 8. Assemble exact CROSSCHECK_R40B_S25 block (ZERO JSON floats!)
    rh16b_ok = bool(
        guards_rec["RH_GUARD_16b_growing_lcmAnchor_vs_fixed_900"]["fixed_900_strict_dilution_vs_27720_horizon"]
        and guards_rec["RH_GUARD_16b_growing_lcmAnchor_vs_fixed_900"]["growing_lcmAnchor_strictly_monotone_all_alphas"]
        and guards_rec["RH_GUARD_16b_growing_lcmAnchor_vs_fixed_900"]["lcmAnchor_27720_strictly_beats_900_all_alphas"]
    )
    rh28_ok = bool(
        (not guards_rec["RH_GUARD_28_one_sided_mellin_collar"]["collar_free_even_reflection_used"])
        and guards_rec["RH_GUARD_28_one_sided_mellin_collar"]["all_sigma_lt_1_collar_ratio_strictly_negative"]
        and guards_rec["RH_GUARD_28_one_sided_mellin_collar"]["all_pven_factor_sign_flip_across_sigma_1_verified"]
        and guards_rec["RH_GUARD_28_one_sided_mellin_collar"]["all_s_to_1_minus_s_symmetry_broken"]
        and guards_rec["RH_GUARD_28_one_sided_mellin_collar"]["all_one_sided_collar_defects_strictly_positive"]
    )
    mobius_ok = bool(
        sub_w1a["mobius_085_rat_complex"]["critical_line_violations"] == 0
        and sub_w1a["mobius_085_rat_complex"]["southern_hemisphere_violations"] == 0
        and sub_w1a["mobius_085_rat_complex"]["northern_hemisphere_neg_control_violations"] == 0
        and sub_w1a["mobius_085_rat_complex"]["hilbert90_k_root_tower_violations"] == 0
        and sub_w1a["mobius_085_rat_complex"]["bang_zero_circle_switch_factor_pairs_ok"]
    )
    bareiss_all_ok = bool(
        sub_w1b["bareiss_pd_all_25_canonical_frames"] and sub_w1b["bareiss_pd_all_25_scaled_s2_frames"]
    )

    crosscheck_r40b_s25: Dict[str, Any] = {
        "schema_id": "CROSSCHECK_R40B_S25",
        "w1_gap_r1_pole_killed_weil_operator": {
            "dims_evaluated": list(DIMS_EVALUATED),
            "lcm_anchor_ladder": list(LCM_ANCHOR_LADDER),
            "rh_guard_16b_growing_anchor_enforced": rh16b_ok,
            "rh_guard_28_one_sided_mellin_collar_enforced": rh28_ok,
            "mobius_085_southern_hemisphere_verified": mobius_ok,
            "bareiss_pd_all_pole_killed_gram_frames": bareiss_all_ok,
            "best_kernel_family": sub_w1b["best_kernel_family"],
            "rayleigh_ratio_rho_by_dim": sub_w1b["best_kernel_rayleigh_ratio_rho_by_dim"],
            "rho_strictly_below_1_all_tested_dims": bool(sub_w1b["best_kernel_rho_strictly_below_1_all_tested_dims"]),
            "all_dim_uniform_operator_bound_proved": False,
            "w1_guards": sub_w1b["w1_guards"],
        },
    }

    # 9. Verify every OP_RECEIPTS entry is strictly int > 0 (0 bools, 0 zeros)
    for k_op, v_op in OP_RECEIPTS.items():
        assert isinstance(v_op, int) and (not isinstance(v_op, bool)) and v_op > 0, (k_op, v_op)

    forecast_unmodified = sha256_bytes(canonical_json_bytes(PROSPECTIVE_FORECAST)) == prospective_sha

    # 10. Dynamic checks dictionary (NO hardcoded True!)
    g_flk1 = guards_rec["FLK_V21_GUARD_01"]
    g_flk2 = guards_rec["FLK_V21_GUARD_02"]
    g_w2w = guards_rec["W2W_GUARD_01"]
    g_r01 = guards_rec["R39C_GUARD_01_sign_duality"]
    g_r02 = guards_rec["R39C_GUARD_02_G2_bonf_guard"]
    g_erh13 = guards_rec["ERH_GUARD_13_pell_sqrt2_binary64_breakdown"]
    g_sp14 = guards_rec["exact_14species_s_gt_0_controls_I128_and_lemniscate_24M5"]
    w1a_cones = sub_w1a["five_strip_positive_kernel_cones"]
    w1a_ctrl = w1a_cones["exact_algebraic_and_guard_controls"]

    checks: Dict[str, bool] = {
        "self_audit_nff_law_2c_passed": bool(self_audit["audit_passed"]),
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
        "rh_guard_16b_growing_lcmAnchor_vs_fixed_900_enforced": rh16b_ok,
        "rh_guard_28_one_sided_mellin_collar_enforced": rh28_ok,
        "erh_guard_13_pell_sqrt2_and_zero_binary64_floats_ok": (
            bool(g_erh13["all_pell_pairs_opposite_sign_within_half_ulp"])
            and bool(g_erh13["k4_aPrev_vs_aBin64_opposite_sign_2_neg52_gap_ok"])
            and (g_erh13["binary64_floats_used_in_script"] == 0)
        ),
        "serialized_s_gt_0_rsc_5tuple_controls_32_96_1215_3125_and_half1_active": (
            all(
                g_sp14["serialized_rsc_5tuple_controls"][str(xc)]["rsc_5tuple"]["s"] > 0
                and g_sp14["serialized_rsc_5tuple_controls"][str(xc)]["rsc_5tuple"]["j0"] == 0
                for xc in (32, 96, 1215, 3125)
            )
            and (OP_RECEIPTS["lemniscate_inv3D_points"] > 0)
            and (OP_RECEIPTS["four_quadrant_8octant_checks"] > 0)
        ),
        "sub_w1a_mobius_085_southern_hemisphere_and_hilbert90_0_viol": mobius_ok,
        "sub_w1a_all_5_strip_positive_cones_0_viol_and_erh16_17_controls_ok": (
            (w1a_cones["total_strip_violations"] == 0)
            and (w1a_ctrl["K3_a1_identity_violations"] == 0)
            and (w1a_ctrl["K3_a1_exact_rational_pole"] == "1024/81")
            and bool(w1a_ctrl["K4_33_25_branch_lock_a2_gt_1"])
            and bool(w1a_ctrl["ERH_GUARD_16_K2K3_mu_hi_857454_violates_at_763_1000"])
            and bool(w1a_ctrl["ERH_GUARD_17_USINH_11_10_distinct_from_USINH1"])
        ),
        "sub_w1b_all_50_pole_killed_weil_frames_bareiss_pd_and_best_rho_lt_1": (
            bareiss_all_ok
            and bool(sub_w1b["best_kernel_rho_strictly_below_1_all_tested_dims"])
            and (not bool(sub_w1b["all_dim_uniform_operator_bound_proved"]))
        ),
        "r40b_block_01_arch_toep_0_to_3_and_A_mat_256boole_0_viol": (
            (sub_w1b["r40b_block_01_arch_toep_256boole_crosscheck"]["a_toep_0_to_3_violations"] == 0)
            and (sub_w1b["r40b_block_01_arch_toep_256boole_crosscheck"]["s1_a_mat_low4_violations_across_25_frames"] == 0)
            and (sub_w1b["r40b_block_01_arch_toep_256boole_crosscheck"]["s2_a_mat_low4_violations_across_25_frames"] == 0)
            and bool(sub_w1b["r40b_block_01_arch_toep_256boole_crosscheck"]["strictly_below_half_rad"])
        ),
        "prospective_forecast_unmodified": forecast_unmodified,
    }

    all_checks_ok = all(bool(v) for v in checks.values())
    assert all_checks_ok, f"Check failed: {[k for k, v in checks.items() if not v]}"

    # Dynamic verdict via explicit if/else predicate (ADV-WARN cleanup!)
    if (
        all_checks_ok
        and bareiss_all_ok
        and bool(sub_w1b["best_kernel_rho_strictly_below_1_all_tested_dims"])
        and (not bool(sub_w1b["all_dim_uniform_operator_bound_proved"]))
    ):
        verdict = (
            f"KEEP_FINITE_NARROW_GLOBAL: {sub_w1b['best_kernel_family']} certifies Bareiss Sylvester PD and "
            "rho(dim, B) < 1 on all 5 tested dims (4..24) along lcmAnchor B = 12..27,720 with 0 strip/085 "
            "violations; all-dimension uniform operator bound remains open pending symbolic off-diagonal phase control."
        )
    elif all_checks_ok and bareiss_all_ok:
        verdict = "NARROW: Pole-killed Weil frames certified Bareiss PD, but Rayleigh ratio rho >= 1 on >= 1 tested dim."
    else:
        verdict = "REJECT: One or more mandatory EFT/Stage-10 guards or Bareiss PD certifications failed."

    results: Dict[str, Any] = {
        "FLK_V21_GUARD_01_main_bank": main_bank_check,
        "mandatory_guards_and_stage10_controls": guards_rec,
        "Sub_W1A_mobius_085_and_5_strip_positive_cones": sub_w1a,
        "Sub_W1B_pole_killed_weil_operator_all_dims": sub_w1b,
        "CROSSCHECK_R40B_S25": crosscheck_r40b_s25,
        "checks": checks,
    }
    results_sha = sha256_bytes(canonical_json_bytes(results))
    receipt: Dict[str, Any] = {
        "worker": "worker_b1",
        "run": "Run40B",
        "track": "Track R — GAP-R1: All-Dimension Pole-Killed Weil Operator |x^T R_+ x| < x^T D_+ x + #085 Circle-Pencil Pure-Q Cones",
        "all_checks_ok": all_checks_ok,
        "verdict": verdict,
        "self_audit_nff_law_2c": self_audit,
        "native_operator_receipts": dict(OP_RECEIPTS),
        "prospective_forecast": PROSPECTIVE_FORECAST,
        "prospective_forecast_sha256": prospective_sha,
        "custody_files_sha256": custody_rec,
        "results": results,
        "results_sha256": results_sha,
    }

    # Recursively verify ZERO JSON floats & ZERO timing strings/timestamps BEFORE writing!
    json_float_cnt = count_json_floats_recursive(receipt)
    timing_hits = count_timing_artifacts_in_json(receipt)
    assert json_float_cnt == 0, f"Found {json_float_cnt} JSON floats in receipt!"
    assert len(timing_hits) == 0, f"Found timing artifacts in JSON (WARN-1): {timing_hits}"

    RECEIPT_PATH.write_text(
        json.dumps(receipt, indent=2, sort_keys=True, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )

    total_ns = time.perf_counter_ns() - t0_ns
    rec_bytes, rec_sha = sha256_file(RECEIPT_PATH)
    print(f"[R40B-W1] Checks: {len(checks)}/{len(checks)} OK | JSON floats: {json_float_cnt} | Timing hits: {len(timing_hits)}", flush=True)
    print(f"[R40B-W1] Best kernel: {sub_w1b['best_kernel_family']} | rho_by_dim={sub_w1b['best_kernel_rayleigh_ratio_rho_by_dim']}", flush=True)
    print(f"[R40B-W1] Receipt written: {RECEIPT_PATH.name} ({rec_bytes} bytes, sha256={rec_sha})", flush=True)
    print(f"[R40B-W1] Canonical results_sha256: {results_sha}", flush=True)
    print(f"[R40B-W1] Total elapsed time: {_fmt_ns_elapsed(total_ns)}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
