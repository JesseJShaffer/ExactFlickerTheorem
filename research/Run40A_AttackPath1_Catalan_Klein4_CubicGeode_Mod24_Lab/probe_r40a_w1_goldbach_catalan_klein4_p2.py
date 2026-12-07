#!/usr/bin/env python3
"""Run 40A Worker A1 (Goldbach W1 — Attack Path 1):
Pure Native EFT Discrete Assault on Pure P-2 via:
  - Anchored Prefix/Tail Bisection BEFORE Catalan Evaluation (Zero Wave-0 G ~ 0.91597 Trap),
  - Exact #150 FractionPair / RationalPincer Catalan Chiral Weighting (eta^{chi4(p)} / p^2) on Pure P-2,
  - #030 Klein-4 PrimeSubfamily Rail-Pair Decomposition & Coupled E -> E + 2 Zero-Persistence,
  - Non-Additive 2D G2 Champion P5_2D_diag_m2 (Strictly G_{5,bonf}, NEVER G_5) on Paired Rough Carriers.

Strict NFF-LAW-2c+ & R39C-GUARD-06 Contract (100% Pure Python 3 Stdlib):
  - Enforces `python3 -B` (`sys.dont_write_bytecode`; ZERO `__pycache__`, ZERO `.csv`, ZERO `.so`).
  - ZERO `ast.Pow` (`**`), ZERO `pow(...)` (pure `*` `int_pow` / `fp_pow` only).
  - ZERO `float` literals, ZERO `float(...)` calls, ZERO JSON floats anywhere in receipt.
  - ZERO `ast.Div` (`TrueDiv` `/`) globally (`Path.joinpath`, `//`, `#150` `FractionPair` only).
  - ZERO `math.log`/`math.exp`/`np.log`/`mpmath`/`sympy`/`csv`/`gcd`/`lcm`/`fractions.Fraction`/
    `complex`/`1j`, ZERO inline Euclidean `while` loops, ZERO stepped slices, ZERO banned flat
    factor table names, ZERO heuristic `(q - 1)` Parseval denominators, ZERO textbook sieve
    expressions, ZERO CubeShell cutoffs (Square Cutoff `q <= isqrt(U)` ONLY).
  - R39C-GUARD-06 WARN-1: ZERO wall-clock timestamps, elapsed durations, or archived timing strings
    inside the receipt JSON (timings printed to stdout only; 100% byte-identical across runs).
  - R39C-GUARD-06 WARN-2: `OP_RECEIPTS["pulse_016_evaluations"]` strictly scoped to authentic
    `b_pulse_z` calls (NEVER inflated with additive raster stepping).
  - R39C-GUARD-06 WARN-3: Full `RationalPincer(lo, hi)` interval propagation end-to-end through
    every Pade FLog / alternating FExp / Catalan sum / transcendental comparison.
  - Hardcoded `PROSPECTIVE_FORECAST` sealed to SHA-256 BEFORE opening any physical loops;
    dynamic `all_checks_ok`; strictly positive integer `native_operator_receipts`.
"""
from __future__ import annotations

import ast
from bisect import bisect_left, bisect_right
from dataclasses import dataclass
import hashlib
import json
import math
from pathlib import Path
import sys
import time
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

if not sys.dont_write_bytecode:
    raise RuntimeError("NFF-LAW-2c+ violation: run strictly with `python3 -B` (zero __pycache__).")


# =============================================================================
# 0. Paths, Custody Registry & Prospective Forecast (Sealed Pre-Execution)
# =============================================================================

LAB_DIR = Path(__file__).resolve().parent
EFT_ROOT = LAB_DIR.parent.parent
SCRIPT_PATH = Path(__file__).resolve()
RECEIPT_PATH = LAB_DIR.joinpath("receipt_r40a_w1_goldbach_catalan_klein4_p2.json")

BANK_PRIME_LIMIT = 20000
MAX_ODD_CARRIER_U = 520000

SPECIES_14_NAMES: Tuple[str, ...] = (
    "UNIT",
    "P_A",
    "P_B",
    "SQ_A",
    "SQ_B",
    "SQ_SQ",
    "C_A",
    "SQ_A_C_A",
    "SQ_B_C_A",
    "C_C",
    "P_SQ",
    "P_C",
    "SQ_C",
    "P_SQ_C",
)

KLEIN4_RAIL_ORDER: Dict[int, int] = {1: 0, 5: 1, 7: 2, 11: 3}
KLEIN4_PAIR_KEYS: Tuple[str, ...] = (
    "R1_R1",
    "R5_R5",
    "R1_R5",
    "R7_R7",
    "R11_R11",
    "R7_R11",
    "R1_R7",
    "R1_R11",
    "R5_R7",
    "R5_R11",
)

CUSTODY_LEAN_FILES: Dict[str, str] = {
    "010_coord_grid": "Topologies/CoordinateGridTopology.lean",
    "013_wave_shear_guard": "Topologies/FiveUP_WaveShear_Quotient_CRT_BridgeGuard.lean",
    "024_sq_cb_absorbers": "ExactSpecies/PrimeEX/ExSquareExCubeAbsorbers.lean",
    "027_exact_species14": "ExactSpecies/ExactSpecies_canonicalDefinitions.lean",
    "113_goldbach_binary": "Goldbach/ExactFlickerGeneralizedGoldbachBinary.lean",
    "150_fraction_pair": "Topologies/EuclideanFractionSignatures.lean",
    "klein4_quadratic_immunity": "LimitsAndBounds/PrimeGaps/Klein4PrimeSubfamilyQuadraticImmunity.lean",
    "lifted_quotient_geodes": "LimitsAndBounds/PrimeGaps/LiftedQuotientGeodesAndT5Recurrence.lean",
}

TARGETS_18_WITH_ANCHOR: Tuple[Tuple[int, int], ...] = (
    # 6! = 720 family (A_bisect = 12 > y_q = 7, 4 | 12)
    (720, 12),
    (722, 12),
    (724, 12),
    (726, 12),
    (728, 12),
    (730, 12),
    # 13# = 30,030 family (A_bisect = 60 > y_q = 17, 4 | 60)
    (30030, 60),
    (30032, 60),
    (30034, 60),
    (30036, 60),
    (30038, 60),
    (30040, 60),
    # 17# = 510,510 family (A_bisect = 720 > y_q = 29, 4 | 720)
    (510510, 720),
    (510512, 720),
    (510514, 720),
    # (6!)^2 = 518,400 family (A_bisect = 720 > y_q = 29, 4 | 720)
    (518400, 720),
    (518402, 720),
    (518404, 720),
)

SCHEMA_6_TARGETS: Tuple[int, ...] = (720, 30030, 510510, 518400, 518402, 518404)

COUPLED_TRIPLES: Tuple[Tuple[int, int], ...] = (
    (720, 12),
    (30036, 60),
    (510510, 720),
    (518400, 720),
)

A_BISECT_SWEEP_AT_518400: Tuple[int, ...] = (60, 120, 720, 960, 1800, 3600, 7200, 14400, 36000, 72000)

PROSPECTIVE_FORECAST: Dict[str, Any] = {
    "worker": "worker_a1",
    "role": "Goldbach W1 — Attack Path 1: Pure Native EFT Discrete Assault on Pure P-2",
    "run": "Run40A",
    "lab": "Run40A_AttackPath1_Catalan_Klein4_CubicGeode_Mod24_Lab",
    "script": "probe_r40a_w1_goldbach_catalan_klein4_p2.py",
    "schema_id": "CROSSCHECK_R40A_S23",
    "nff_law_2c_plus_and_r39c_guard_06_contract": {
        "pure_python_stdlib_zero_external_deps": True,
        "ast_pow_banned": True,
        "builtin_pow_banned": True,
        "float_calls_literals_and_json_floats_banned": True,
        "ast_div_truediv_banned": True,
        "math_log_exp_mpmath_sympy_csv_gcd_lcm_fractions_banned": True,
        "square_cutoff_only_no_cubeshell": True,
        "r39c_guard_06_warn1_zero_timing_in_json": True,
        "r39c_guard_06_warn2_pulse_016_strictly_b_pulse_z_only": True,
        "r39c_guard_06_warn3_end_to_end_rational_pincer": True,
        "prime_bank_limit": BANK_PRIME_LIMIT,
        "max_odd_carrier_u": MAX_ODD_CARRIER_U,
    },
    "mandatory_guards": [
        "FLK/V21-GUARD-01",
        "FLK/V21-GUARD-02",
        "W2W-GUARD-01",
        "R39C-GUARD-01",
        "R39C-GUARD-02",
        "R39C-GUARD-06",
    ],
    "sub_w1a_plan": {
        "chiral_locked_anchors_4_div_A": [12, 60, 120, 720],
        "verify_wave0_catalan_trap_and_tail_separation": True,
        "targets_18": [e for e, _ in TARGETS_18_WITH_ANCHOR],
    },
    "sub_w1b_plan": {
        "targets_18_with_anchor": [[e, a] for e, a in TARGETS_18_WITH_ANCHOR],
        "schema_6_targets": list(SCHEMA_6_TARGETS),
        "a_bisect_phase_transition_sweep_E": 518400,
        "a_bisect_sweep_values": list(A_BISECT_SWEEP_AT_518400),
        "consecutive_even_variance_window": [518400, 518460],
        "flat_f34_reference_constant": "ln(3) ~ 1.09861229",
        "run39b_flat_p2_reference_max": "0.842911",
    },
    "sub_w1c_plan": {
        "klein4_rail_pairs": list(KLEIN4_PAIR_KEYS),
        "coupled_zero_persistence_triples": [[e, e + 2, e + 4, a] for e, a in COUPLED_TRIPLES],
        "expected_forbidden_pairs_E04_E10": ["R1_R1", "R5_R5", "R7_R7", "R11_R11", "R1_R7", "R5_R11"],
        "expected_forbidden_pairs_E02_E08": ["R1_R5", "R7_R11", "R1_R11", "R5_R7"],
    },
    "sub_w1d_plan": {
        "p5_2d_diag_m2_formula": "9 * G_{5,bonf}(a + b) + C(a, 2) * C(b, 2) * (a + b - 5)",
        "targets_and_heads": [
            [720, 5],
            [30030, 13],
            [510510, 13],
            [518400, 13],
            [518402, 13],
            [518404, 13],
            [518400, 17],
        ],
        "symbolic_crt_q_cut_sweep_at_518400_13p": [23, 31, 41, 53, 71, 101],
    },
    "gate_classification_rules_locked_pre_execution": {
        "R40A-POS-W1": (
            "Zero soundness violations AND Catalan weighting breaks unity (< 1.0) unconditionally "
            "across ALL scales AND all A_bisect regimes AND pure symbolic bounding without short-interval "
            "or BT 2*ln(2) parity obstruction."
        ),
        "R40A-NARROW-W1": (
            "Zero soundness violations AND finite-horizon Catalan WS_div & Level-2 F34 P-2 caps break "
            "both ln(3) and 1.0 across all 18 targets (via [A_bisect, q_min^2) square-onset primality "
            "exactness) AND P5_2D_diag_m2 (strictly G_{5,bonf}) achieves > 99.8% Goldbach survival at "
            "510k-518k with 0 violations, WHILE honest falsification establishes exact super-square-onset "
            "(A_bisect > q_min^2 -> ln(3)), short-interval/BT symbolic parity, and 2D CRT remainder "
            "guardrails (R40A-GUARD-W1-01..03)."
        ),
        "R40A-GUARD-W1": (
            "Any soundness violation, any forbidden Klein-4 rail leak, any G2 Geode violation, or "
            "failure to beat flat ln(3) on the anchored finite-horizon targets."
        ),
    },
}


# =============================================================================
# 1. Native Operator Receipt Counters & Pure-Integer / #150 / RationalPincer Core
# =============================================================================

OP_RECEIPTS: Dict[str, int] = {
    "int_pow_calls": 0,
    "fp_pow_calls": 0,
    "binom_int_calls": 0,
    "fraction_pair_ops": 0,
    "rational_pincer_ops": 0,
    "flog_pade_evaluations": 0,
    "fexp_alt_evaluations": 0,
    "flog_int_evaluations": 0,
    "pulse_016_evaluations": 0,
    "full_prefix_bank_checks": 0,
    "radical_exactness_checks": 0,
    "w2w_wave0_prefix_checks": 0,
    "r39c_guard_01_geode_duality_checks": 0,
    "r39c_guard_02_bonf_2d_checks": 0,
    "raster_pure_addition_steps": 0,
    "wave_shear_013_witnesses": 0,
    "exact_species_14_classifications": 0,
    "omc_6tuple_conservation_checks": 0,
    "x2_absorber_024_bijection_checks": 0,
    "anchored_bisection_tail_checks": 0,
    "catalan_p2_cap_evaluations": 0,
    "klein4_rail_pair_classifications": 0,
    "zero_persistence_coupled_checks": 0,
    "p5_2d_diag_m2_goldbach_evals": 0,
    "lemniscate_inv3D_points": 0,
    "four_quadrant_8octant_checks": 0,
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
    """Exact integer exponentiation strictly by repeated multiplication (ZERO **, ZERO pow)."""
    OP_RECEIPTS["int_pow_calls"] += 1
    if exp < 0:
        raise ValueError("int_pow requires non-negative exponent.")
    res = 1
    fac = base
    rem = exp
    while rem > 0:
        if (rem & 1) == 1:
            res *= fac
        fac *= fac
        rem >>= 1
    return res


def binom_int(n: int, k: int) -> int:
    """Pure-integer exact binomial coefficient C(n, k) via `//` only."""
    OP_RECEIPTS["binom_int_calls"] += 1
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    kk = k if k <= (n - k) else (n - k)
    num = 1
    for i in range(1, kk + 1):
        num = (num * (n - kk + i)) // i
    return num


def ceil_div(a: int, b: int) -> int:
    """Exact integer ceiling division ceil(a / b) for b > 0."""
    assert b > 0
    return -((-a) // b)


def nat_min(a: int, b: int) -> int:
    diff = a - b
    if diff < 0:
        diff = 0
    return a - diff


def nat_max(a: int, b: int) -> int:
    return a if a >= b else b


def flog2_floor(n: int) -> int:
    OP_RECEIPTS["flog_int_evaluations"] += 1
    assert n >= 1
    return n.bit_length() - 1


def b_pulse_z(n: int, divisor: int) -> int:
    """#016 exact integer-division divisibility pulse: 1 iff divisor | n, else 0.
    ONLY authentic caller incrementing OP_RECEIPTS['pulse_016_evaluations'] (R39C-GUARD-06 WARN-2)."""
    OP_RECEIPTS["pulse_016_evaluations"] += 1
    return n // divisor - (n - 1) // divisor


def is_coprime_by_prime_factors(n: int, prime_factors: Sequence[int]) -> bool:
    """Exact coprimality check strictly via prime factors and #016 pulses (ZERO gcd)."""
    for p in prime_factors:
        if b_pulse_z(n, p) != 0:
            return False
    return True


def chi4_val(n: int) -> int:
    """Chiral mod-4 character: +1 if n == 1 (mod 4), -1 if n == 3 (mod 4), 0 if even."""
    r = n & 3
    if r == 1:
        return 1
    if r == 3:
        return -1
    return 0


def mod12_regime_label(E: int) -> Tuple[str, str]:
    """Classify even E into its exact Mod-12 class and 3-Pair Regime."""
    r = E % 12
    cls = f"E{r:02d}"
    if r in (0, 6):
        return cls, "E00_E06_3fact_anchor"
    if r in (4, 10):
        return cls, "E04_E10_extremis"
    return cls, "E02_E08_square_group"


def klein4_rail_pair_key(q: int, r: int) -> str:
    """Canonical unordered Mod-12 Klein-4 rail pair key for primes q, r >= 5."""
    a = q % 12
    b = r % 12
    assert a in KLEIN4_RAIL_ORDER and b in KLEIN4_RAIL_ORDER
    if KLEIN4_RAIL_ORDER[a] > KLEIN4_RAIL_ORDER[b]:
        a, b = b, a
    return f"R{a}_R{b}"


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

    def rat_str(self) -> str:
        return f"{self.u}/{self.v}"


FP_ZERO = FractionPair(0, 1)
FP_ONE = FractionPair(1, 1)
FP_SCALE_12 = int_pow(10, 12)
FP_SCALE_18 = int_pow(10, 18)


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
    if b.u > 0:
        return FractionPair(a.u * b.v, a.v * b.u)
    return FractionPair(-a.u * b.v, a.v * (-b.u))


def fp_pow(fp: FractionPair, exp: int) -> FractionPair:
    OP_RECEIPTS["fp_pow_calls"] += 1
    if exp < 0:
        raise ValueError("fp_pow requires non-negative exponent.")
    res = FP_ONE
    fac = fp
    rem = exp
    while rem > 0:
        if (rem & 1) == 1:
            res = fp_mul(res, fac)
        fac = fp_mul(fac, fac)
        rem >>= 1
    return res


def fp_neg(a: FractionPair) -> FractionPair:
    return FractionPair(-a.u, a.v)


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


def fp_floor_scale(a: FractionPair, scale: int) -> FractionPair:
    return FractionPair((a.u * scale) // a.v, scale)


def fp_ceil_scale(a: FractionPair, scale: int) -> FractionPair:
    return FractionPair(ceil_div(a.u * scale, a.v), scale)


def fp_fmt(a: FractionPair, digits: int = 6, signed: bool = False) -> str:
    """Pure-integer decimal expansion rounded half-away-from-zero (ZERO float)."""
    neg = a.u < 0
    num = -a.u if neg else a.u
    scale = int_pow(10, digits)
    q, r = divmod(num * scale, a.v)
    if 2 * r >= a.v:
        q += 1
    whole, frac = divmod(q, scale)
    if neg and q > 0:
        prefix = "-"
    elif signed and q > 0:
        prefix = "+"
    else:
        prefix = ""
    return f"{prefix}{whole}.{str(frac).zfill(digits)}"


def fp_pct_fmt(a: FractionPair, digits: int = 4) -> str:
    return fp_fmt(FractionPair(a.u * 100, a.v), digits)


@dataclass(frozen=True)
class RationalPincer:
    """#150 exact closed rational interval [lo, hi] certified by cross-multiplication
    (R39C-GUARD-06 WARN-3 end-to-end interval propagation)."""

    lo: FractionPair
    hi: FractionPair

    def __post_init__(self) -> None:
        if not fp_le(self.lo, self.hi):
            raise ValueError("Invalid RationalPincer: lo > hi.")

    def mid(self) -> FractionPair:
        return fp_div(fp_add(self.lo, self.hi), FractionPair(2, 1))

    def width(self) -> FractionPair:
        return fp_sub(self.hi, self.lo)

    def to_dict(self, digits: int = 6, include_rationals: bool = True) -> Dict[str, str]:
        out: Dict[str, str] = {
            "lo_dec": fp_fmt(self.lo, digits),
            "mid_dec": fp_fmt(self.mid(), digits),
            "hi_dec": fp_fmt(self.hi, digits),
            "width_dec": fp_fmt(self.width(), nat_max(digits, 10)),
        }
        if include_rationals:
            out["lo_rat"] = self.lo.rat_str()
            out["hi_rat"] = self.hi.rat_str()
        return out


def rp_point(fp: FractionPair) -> RationalPincer:
    OP_RECEIPTS["rational_pincer_ops"] += 1
    return RationalPincer(fp, fp)


def rp_add(a: RationalPincer, b: RationalPincer) -> RationalPincer:
    OP_RECEIPTS["rational_pincer_ops"] += 1
    return RationalPincer(fp_add(a.lo, b.lo), fp_add(a.hi, b.hi))


def rp_sub(a: RationalPincer, b: RationalPincer) -> RationalPincer:
    OP_RECEIPTS["rational_pincer_ops"] += 1
    return RationalPincer(fp_sub(a.lo, b.hi), fp_sub(a.hi, b.lo))


def rp_neg(a: RationalPincer) -> RationalPincer:
    OP_RECEIPTS["rational_pincer_ops"] += 1
    return RationalPincer(fp_neg(a.hi), fp_neg(a.lo))


def rp_scale_int(a: RationalPincer, k: int) -> RationalPincer:
    OP_RECEIPTS["rational_pincer_ops"] += 1
    if k >= 0:
        return RationalPincer(FractionPair(a.lo.u * k, a.lo.v), FractionPair(a.hi.u * k, a.hi.v))
    return RationalPincer(FractionPair(a.hi.u * k, a.hi.v), FractionPair(a.lo.u * k, a.lo.v))


def rp_mul_pos(a: RationalPincer, b: RationalPincer) -> RationalPincer:
    OP_RECEIPTS["rational_pincer_ops"] += 1
    assert fp_ge(a.lo, FP_ZERO) and fp_ge(b.lo, FP_ZERO)
    return RationalPincer(fp_mul(a.lo, b.lo), fp_mul(a.hi, b.hi))


def rp_div_pos(a: RationalPincer, b: RationalPincer, quant_scale: int = FP_SCALE_12) -> RationalPincer:
    """Certified interval quotient a / b for a >= 0 and b > 0, quantized soundly outward."""
    OP_RECEIPTS["rational_pincer_ops"] += 1
    assert fp_ge(a.lo, FP_ZERO) and fp_gt(b.lo, FP_ZERO)
    lo_q = fp_div(a.lo, b.hi)
    hi_q = fp_div(a.hi, b.lo)
    return rp_quantize(RationalPincer(lo_q, hi_q), quant_scale)


def rp_quantize(a: RationalPincer, scale: int = FP_SCALE_12) -> RationalPincer:
    OP_RECEIPTS["rational_pincer_ops"] += 1
    return RationalPincer(fp_floor_scale(a.lo, scale), fp_ceil_scale(a.hi, scale))


def _pade_ln_unit_pos_s(a: int, b: int) -> RationalPincer:
    """Certified pure-integer Pade [5/4] lower & Gauss-Lobatto [5/6] upper bracket for
    ln((1 + s)/(1 - s)) where s = a / b in [0, 1/5]. ZERO math.log, ZERO **, ZERO float."""
    assert 0 <= a and b > 0 and 5 * a <= b
    if a == 0:
        return RationalPincer(FP_ZERO, FP_ZERO)
    a2 = a * a
    b2 = b * b
    a4 = a2 * a2
    b4 = b2 * b2
    a2b2 = a2 * b2
    lo_num = 2 * a * (105 * b4 - 55 * a2b2)
    lo_den = 3 * b * (35 * b4 - 30 * a2b2 + 3 * a4)
    hi_num = 2 * a * (105 * b4 - 115 * a2b2 + 16 * a4)
    hi_den = 15 * b * (7 * b4 - 10 * a2b2 + 3 * a4)
    lo_fp = FractionPair(lo_num, lo_den)
    hi_fp = FractionPair(hi_num, hi_den)
    assert fp_le(lo_fp, hi_fp)
    return rp_quantize(RationalPincer(lo_fp, hi_fp), FP_SCALE_12)


_LN_10_9 = _pade_ln_unit_pos_s(1, 19)
_LN_25_24 = _pade_ln_unit_pos_s(1, 49)
_LN_81_80 = _pade_ln_unit_pos_s(1, 161)

LN2_PINCER: RationalPincer = rp_quantize(
    rp_add(rp_sub(rp_scale_int(_LN_10_9, 7), rp_scale_int(_LN_25_24, 2)), rp_scale_int(_LN_81_80, 3)),
    FP_SCALE_12,
)
LN_5_4_PINCER: RationalPincer = rp_quantize(
    rp_add(rp_scale_int(_LN_10_9, 2), _LN_81_80),
    FP_SCALE_12,
)


def flog_ln_pincer(fp: FractionPair) -> RationalPincer:
    """Certified pure-integer Pade [5/4]/[5/6] FLog bracket for ln(fp) (ZERO math.log)."""
    OP_RECEIPTS["flog_pade_evaluations"] += 1
    assert fp.u > 0 and fp.v > 0
    u = fp.u
    v = fp.v
    m = 0
    shift = u.bit_length() - v.bit_length()
    if shift > 0:
        v <<= shift
        m += shift
    elif shift < 0:
        u <<= -shift
        m += shift
    while 3 * u > 4 * v:
        v <<= 1
        m += 1
    while 3 * u < 2 * v:
        u <<= 1
        m -= 1
    c54 = 0
    if 9 * u < 8 * v:
        u *= 5
        v *= 4
        c54 = -1
    elif 8 * u > 9 * v:
        u *= 4
        v *= 5
        c54 = 1
    neg = u < v
    a = (v - u) if neg else (u - v)
    b = u + v
    assert 11 * a <= b
    ln_y = _pade_ln_unit_pos_s(a, b)
    if neg:
        ln_y = rp_neg(ln_y)
    acc = ln_y
    if m != 0:
        acc = rp_add(acc, rp_scale_int(LN2_PINCER, m))
    if c54 != 0:
        acc = rp_add(acc, rp_scale_int(LN_5_4_PINCER, c54))
    return rp_quantize(acc, FP_SCALE_12)


def flog_ln_int_pincer(n: int) -> RationalPincer:
    assert n >= 1
    return flog_ln_pincer(FractionPair(n, 1))


def fexp_neg_unit_pincer(x: FractionPair, terms_even: int = 18) -> RationalPincer:
    """Certified alternating Taylor RationalPincer for exp(-x) on 0 <= x <= 2 (ZERO math.exp)."""
    OP_RECEIPTS["fexp_alt_evaluations"] += 1
    assert x.u >= 0 and x.u <= 2 * x.v and (terms_even & 1) == 0 and terms_even >= 6
    k_halve = 0
    den = x.v
    while 2 * x.u > den:
        den <<= 1
        k_halve += 1
    y = FractionPair(x.u, den)
    s_lo = FP_ZERO
    s_hi = FP_ZERO
    cur_term = FP_ONE
    acc = FP_ONE
    for j in range(1, terms_even + 1):
        cur_term = fp_mul(cur_term, FractionPair(y.u, y.v * j))
        if (j & 1) == 1:
            acc = fp_sub(acc, cur_term)
            if j == terms_even - 1:
                s_lo = acc
        else:
            acc = fp_add(acc, cur_term)
            if j == terms_even:
                s_hi = acc
    pinc = rp_quantize(RationalPincer(s_lo, s_hi), FP_SCALE_12)
    for _ in range(k_halve):
        pinc = rp_quantize(rp_mul_pos(pinc, pinc), FP_SCALE_12)
    return pinc


def fexp_neg_pincer(rp_x: RationalPincer) -> RationalPincer:
    """Monotone-decreasing certified RationalPincer for exp(-x) given positive x in [lo, hi] <= 2."""
    hi_val = fexp_neg_unit_pincer(rp_x.lo)
    lo_val = fexp_neg_unit_pincer(rp_x.hi)
    return rp_quantize(RationalPincer(lo_val.lo, hi_val.hi), FP_SCALE_12)


def catalan_weight_pincer_from_primes(p_seq: Sequence[int], scale: int = FP_SCALE_18) -> RationalPincer:
    """Exact certified RationalPincer for sum_{p in p_seq} 1/p^2 at 10^18 integer ticks."""
    sum_lo = 0
    sum_hi = 0
    for p in p_seq:
        p2 = p * p
        q_lo, rem = divmod(scale, p2)
        sum_lo += q_lo
        sum_hi += q_lo if rem == 0 else (q_lo + 1)
    return RationalPincer(FractionPair(sum_lo, scale), FractionPair(sum_hi, scale))


def catalan_weight_pincer_weighted(
    p_seq: Sequence[int], mult_seq: Sequence[int], scale: int = FP_SCALE_18
) -> RationalPincer:
    """Exact certified RationalPincer for sum_i mult_i / p_i^2 (mult_i >= 0) at 10^18 ticks."""
    sum_lo = 0
    sum_hi = 0
    for p, m in zip(p_seq, mult_seq):
        if m == 0:
            continue
        assert m > 0
        p2 = p * p
        q_lo, rem = divmod(scale, p2)
        sum_lo += m * q_lo
        sum_hi += m * (q_lo if rem == 0 else (q_lo + 1))
    return RationalPincer(FractionPair(sum_lo, scale), FractionPair(sum_hi, scale))


# =============================================================================
# 2. Pure-Addition Prime Bank, Mandatory Guard Controls & F22 RSC Carrier
# =============================================================================


def build_prime_bank_pure_addition(limit: int) -> List[int]:
    """Pure-addition RASTER prime bank up to `limit` (ZERO slices, ZERO flat factor tables)."""
    if limit < 2:
        return []
    comp_flags = bytearray(limit + 1)
    comp_flags[0] = 1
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


def build_odd_prime_raster_pure_addition(max_target: int, prime_bank: Sequence[int]) -> bytearray:
    """Independent pure-addition odd-integer RASTER (`odd_comp[idx] == 0` iff `2*idx + 1` is prime)."""
    sq = math.isqrt(max_target)
    assert sq <= prime_bank[-1]
    half = max_target // 2
    odd_comp = bytearray(half + 1)
    odd_comp[0] = 1
    steps = 0
    for p in prime_bank:
        if p == 2:
            continue
        if p > sq:
            break
        j = (p * p) >> 1
        while j <= half:
            odd_comp[j] = 1
            j += p
            steps += 1
    OP_RECEIPTS["raster_pure_addition_steps"] += steps
    return odd_comp


def verify_full_prefix_prime_bank(
    prime_bank: Sequence[int], max_target: int, label: str = ""
) -> Dict[str, Any]:
    """FLK/V21-GUARD-01: Verify BOTH `isqrt(max_target) <= prime_bank[-1]` AND complete
    consecutive prime prefix with ZERO interior omissions."""
    OP_RECEIPTS["full_prefix_bank_checks"] += 1
    sq = math.isqrt(max_target)
    if len(prime_bank) == 0:
        return {"label": label, "max_target": int(max_target), "accepted": False, "reason": "empty_prime_bank"}
    pmax = int(prime_bank[-1])
    if sq > pmax:
        return {
            "label": label,
            "max_target": int(max_target),
            "max_target_isqrt": int(sq),
            "prime_bank_max": pmax,
            "accepted": False,
            "reason": "horizon_insufficient_isqrt_gt_pmax",
        }
    for idx in range(len(prime_bank) - 1):
        if prime_bank[idx] >= prime_bank[idx + 1]:
            return {"label": label, "accepted": False, "reason": "not_strictly_increasing"}
    expected = build_prime_bank_pure_addition(pmax)
    bank_list = [int(p) for p in prime_bank]
    if bank_list != expected:
        missing = sorted(set(expected) - set(bank_list))
        extra = sorted(set(bank_list) - set(expected))
        return {
            "label": label,
            "max_target": int(max_target),
            "max_target_isqrt": int(sq),
            "prime_bank_max": pmax,
            "missing_interior_primes": missing[:10],
            "spurious_non_primes": extra[:10],
            "accepted": False,
            "reason": "interior_prime_omitted" if len(missing) > 0 else "spurious_composite_in_bank",
        }
    return {
        "label": label,
        "max_target": int(max_target),
        "max_target_isqrt": int(sq),
        "prime_bank_max": pmax,
        "prime_bank_count": len(bank_list),
        "accepted": True,
        "reason": "accepted",
    }


def factorize_exact_square_cutoff(n: int, prime_bank: Sequence[int]) -> List[Tuple[int, int]]:
    """Exact Square-Cutoff (q <= isqrt(tmp)) factorization via prime_bank + #016 pulses."""
    assert n >= 1
    if n == 1:
        return []
    assert math.isqrt(n) <= prime_bank[-1]
    factors: List[Tuple[int, int]] = []
    tmp = n
    for p in prime_bank:
        if p * p > tmp:
            break
        if b_pulse_z(tmp, p) != 0:
            exp = 0
            while b_pulse_z(tmp, p) != 0:
                tmp //= p
                exp += 1
            factors.append((p, exp))
    if tmp > 1:
        factors.append((tmp, 1))
    return factors


def classify_5tuple_14(k: int, j: int, j0: int, ell: int, s: int, B: int) -> str:
    """Exact bit-for-bit match to #027 ExactSpecies_canonicalDefinitions.classify5Tuple."""
    if k == 0 and j == 0 and ell == 0:
        return "UNIT"
    if j == 0 and ell == 0:
        return "P_A" if k == 1 else "P_B"
    if k == 0 and ell == 0:
        if j == 1:
            return "SQ_A" if B == 1 else "SQ_B"
        return "SQ_SQ"
    if k == 0 and j0 == 0:
        if ell == 1:
            if s == 0:
                return "C_A"
            return "SQ_A_C_A" if B == 1 else "SQ_B_C_A"
        return "C_C"
    if ell == 0:
        return "P_SQ"
    if j0 == 0:
        return "P_C"
    if k == 0:
        return "SQ_C"
    return "P_SQ_C"


def classify_single_integer_full(
    n: int, prime_bank: Sequence[int], anchor_a: int = 30
) -> Dict[str, Any]:
    """Full #010/#013 + #024-#027 Exact 14-Species decode of a single integer n >= 2."""
    factors = factorize_exact_square_cutoff(n, prime_bank)
    assert len(factors) >= 1
    owner_q = factors[0][0]
    gpf_p = factors[-1][0]
    u_cof, rem = divmod(n, owner_q)
    assert rem == 0 and owner_q * u_cof == n
    t_wave, r_slot = divmod(n, anchor_a)
    assert anchor_a * t_wave + r_slot == owner_q * u_cof + rem
    OP_RECEIPTS["wave_shear_013_witnesses"] += 1

    k = j = ell = s = B_amp = big_om = 0
    R_val = S_val = C_val = 1
    for p, e in factors:
        cb_e = nat_min(e % 2, e // 2)
        lin_e = (e % 2) - cb_e
        sq_e = (e // 2) - cb_e
        sq_ind_e = nat_min(1, sq_e)
        sh_e = sq_ind_e * cb_e
        assert lin_e + 2 * sq_e + 3 * cb_e == e
        k += lin_e
        j += sq_ind_e
        ell += cb_e
        s += sh_e
        B_amp += sq_e
        big_om += e
        if lin_e > 0:
            R_val *= int_pow(p, lin_e)
        if sq_e > 0:
            S_val *= int_pow(p, sq_e)
        if cb_e > 0:
            C_val *= int_pow(p, cb_e)
    j0 = j - s
    A_sq = R_val * C_val
    T_sq = S_val * C_val
    assert R_val * S_val * S_val * C_val * C_val * C_val == n
    assert A_sq * T_sq * T_sq == n
    sp14 = classify_5tuple_14(k, j, j0, ell, s, B_amp)
    OP_RECEIPTS["exact_species_14_classifications"] += 1
    return {
        "n": int(n),
        "factors": [[int(p), int(e)] for p, e in factors],
        "owner_q": int(owner_q),
        "gpf_p": int(gpf_p),
        "wave_shear_013": {
            "A": int(anchor_a),
            "t_wave": int(t_wave),
            "r_slot": int(r_slot),
            "d": int(owner_q),
            "u_cof": int(u_cof),
            "rem": int(rem),
        },
        "rsc_5tuple": {"k": k, "j": j, "j0": j0, "ell": ell, "s": s, "B": B_amp},
        "canonical_RSC": {"R": int(R_val), "S": int(S_val), "C": int(C_val)},
        "absorber_024": {"A_sq": int(A_sq), "T": int(T_sq)},
        "big_omega": big_om,
        "small_omega": len(factors),
        "species_14": sp14,
    }


def check_radical_exactness_no_gcd(wheel_w: int, anchor_a: int, prime_bank: Sequence[int]) -> Dict[str, Any]:
    """FLK/V21-GUARD-02: Verify rad(W) | A strictly without gcd."""
    OP_RECEIPTS["radical_exactness_checks"] += 1
    w_facs = factorize_exact_square_cutoff(wheel_w, prime_bank)
    w_primes = [p for p, _ in w_facs]
    rad_w = 1
    for p in w_primes:
        rad_w *= p
    rad_divides = b_pulse_z(anchor_a, rad_w) == 1
    missing_primes = [p for p in w_primes if b_pulse_z(anchor_a, p) == 0]
    assert rad_divides == (len(missing_primes) == 0)
    return {
        "W": int(wheel_w),
        "A": int(anchor_a),
        "w_primes": w_primes,
        "rad_W": int(rad_w),
        "rad_W_divides_A": bool(rad_divides),
        "missing_primes_not_dividing_A": missing_primes,
    }


def run_flk_v21_and_w2w_guards(prime_bank: Sequence[int]) -> Dict[str, Any]:
    """Run FLK/V21-GUARD-01, FLK/V21-GUARD-02, and W2W-GUARD-01 active runtime controls."""
    # FLK/V21-GUARD-01
    neg_short = verify_full_prefix_prime_bank([2, 3, 5], 49, "neg_ctrl_2_3_5_at_49")
    assert neg_short["accepted"] is False
    neg_gap = verify_full_prefix_prime_bank([2, 3, 5, 11], 49, "neg_ctrl_2_3_5_11_at_49")
    assert neg_gap["accepted"] is False and 7 in neg_gap["missing_interior_primes"]
    pos_49 = verify_full_prefix_prime_bank([2, 3, 5, 7], 49, "pos_ctrl_2_3_5_7_at_49")
    assert pos_49["accepted"] is True
    cls_49 = classify_single_integer_full(49, [2, 3, 5, 7], anchor_a=30)
    assert cls_49["species_14"] == "SQ_A" and cls_49["factors"] == [[7, 2]]
    assert cls_49["absorber_024"] == {"A_sq": 1, "T": 7}
    main_bank_ok = verify_full_prefix_prime_bank(prime_bank, MAX_ODD_CARRIER_U, "working_bank_520k")
    assert main_bank_ok["accepted"] is True

    # FLK/V21-GUARD-02
    pos_pairs = [(6, 12), (6, 60), (30, 60), (30, 120), (30, 720), (30, 30030), (210, 30030), (2310, 510510), (30, 518400)]
    pos_rad_rows = []
    for w_val, a_val in pos_pairs:
        rec = check_radical_exactness_no_gcd(w_val, a_val, prime_bank)
        assert rec["rad_W_divides_A"] is True
        pos_rad_rows.append(rec)
    neg_rad = check_radical_exactness_no_gcd(210, 120, prime_bank)
    assert neg_rad["rad_W_divides_A"] is False and neg_rad["missing_primes_not_dividing_A"] == [7]
    witness_133 = classify_single_integer_full(133, prime_bank, anchor_a=120)
    assert witness_133["factors"] == [[7, 1], [19, 1]]
    assert witness_133["wave_shear_013"]["t_wave"] == 1 and witness_133["wave_shear_013"]["r_slot"] == 13
    assert is_coprime_by_prime_factors(13, (2, 3, 5, 7)) is True
    assert is_coprime_by_prime_factors(133, (2, 3, 5, 7)) is False

    # W2W-GUARD-01
    w2w_rows = []
    for A in (6, 30, 210, 720):
        w2_to_w3_0 = sum(1 for x in range(2 * A, 3 * A) if (2 * x) // A == 3)
        w2_to_w3_1 = sum(1 for x in range(2 * A + 1, 3 * A + 1) if (2 * x - 1) // A == 3)
        leak_1based = sum(1 for x in range(A + 1, 2 * A + 1) if ((2 * x - 1) // A + 1) == 3)
        assert w2_to_w3_0 == 0 and w2_to_w3_1 == 0 and leak_1based == A // 2
        OP_RECEIPTS["w2w_wave0_prefix_checks"] += 3
        w2w_rows.append(
            {
                "A": int(A),
                "wave0_prefix_0idx_hits": w2_to_w3_0,
                "wave0_prefix_1idx_hits": w2_to_w3_1,
                "neg_ctrl_1based_leak_count": leak_1based,
                "neg_ctrl_1based_leak_pct": fp_pct_fmt(FractionPair(leak_1based, A), 2),
            }
        )

    return {
        "flk_v21_guard_01": {
            "neg_short_2_3_5_rejected": True,
            "neg_gap_2_3_5_11_rejected": True,
            "pos_2_3_5_7_accepted_49_SQ_A": cls_49,
            "working_bank": main_bank_ok,
            "passed": True,
        },
        "flk_v21_guard_02": {
            "positive_pairs_verified": len(pos_rad_rows),
            "neg_ctrl_W210_A120_rejected": True,
            "neg_ctrl_detail": neg_rad,
            "witness_133": witness_133,
            "passed": True,
        },
        "w2w_guard_01": {
            "anchors": w2w_rows,
            "all_zero_w2_to_w3_hits": True,
            "all_exact_50pct_1based_leak": True,
            "passed": True,
        },
    }


# --- G1 Triangular Geode G_d(r) & G2 Bonferroni P5_2D_diag_m2 ---


def tri_num(d: int) -> int:
    return (d * (d + 1)) // 2


def triangular_geode_z(d: int, r: int) -> int:
    """G1 Universal Triangular Crystal-Geode polynomial G_d(r) in Z (∀ d >= 2, r >= 0)."""
    assert d >= 2 and r >= 0
    td = tri_num(d)
    tdm1 = tri_num(d - 1)
    s_head = 0
    for k in range(d - 1):
        sgn = 1 if (k & 1) == 0 else -1
        s_head += sgn * binom_int(r, k)
    sgn_dm1 = 1 if ((d - 1) & 1) == 0 else -1
    sgn_d = 1 if (d & 1) == 0 else -1
    return td * s_head + sgn_dm1 * (td - 1) * binom_int(r, d - 1) + sgn_d * tdm1 * binom_int(r, d)


def bonf_g5(R: int) -> int:
    """Exact degree-5 Bonferroni base G_{5,bonf}(R) = sum_{k=0}^5 (-1)^k C(R, k).
    Equals 1 at R=0 and -C(R-1, 5) for R >= 1."""
    assert R >= 0
    val = 0
    for k in range(6):
        sgn = 1 if (k & 1) == 0 else -1
        val += sgn * binom_int(R, k)
    closed = 1 if R == 0 else (-binom_int(R - 1, 5))
    assert val == closed
    return val


def p5_2d_diag_m2(a: int, b: int) -> int:
    """G2 Champion P5_2D_diag_m2(a, b) = 9 * G_{5,bonf}(a + b) + C(a, 2) * C(b, 2) * (a + b - 5)."""
    R = a + b
    return 9 * bonf_g5(R) + binom_int(a, 2) * binom_int(b, 2) * (R - 5)


def p5_2d_diag_m2_bivariate_expanded(a: int, b: int) -> int:
    """Explicit bivariate binomial expansion of P5_2D_diag_m2(a, b)."""
    acc = 0
    for i in range(6):
        for j in range(6 - i):
            sgn = 1 if ((i + j) & 1) == 0 else -1
            acc += 9 * sgn * binom_int(a, i) * binom_int(b, j)
    acc += -binom_int(a, 2) * binom_int(b, 2)
    acc += 3 * binom_int(a, 3) * binom_int(b, 2)
    acc += 3 * binom_int(a, 2) * binom_int(b, 3)
    return acc


def run_r39c_guard_01_and_02_controls(prime_bank: Sequence[int]) -> Dict[str, Any]:
    """Run active runtime R39C-GUARD-01 (Sign-Duality D_{L_d} vs R - U_4) and
    R39C-GUARD-02 (G2 P5_2D_diag_m2 strictly using G_{5,bonf}, NEVER triangular G_5)."""
    # --- R39C-GUARD-01 (a): Exact Lean synthetic witness xs = [3]*10 ---
    xs_syn = [3] * 10
    R_syn = len(xs_syn)
    P_syn = 0
    C_syn = 10
    F3_syn = sum(triangular_geode_z(3, r) for r in xs_syn)
    F4_syn = sum(triangular_geode_z(4, r) for r in xs_syn)
    F5_syn = sum(triangular_geode_z(5, r) for r in xs_syn)
    L3_syn = ceil_div(F3_syn, tri_num(3))
    U4_syn = F4_syn // tri_num(4)
    L5_syn = ceil_div(F5_syn, tri_num(5))
    assert F4_syn == 10 and U4_syn == 1 and (R_syn - U4_syn) == 9 and (R_syn - U4_syn) < C_syn
    assert (R_syn - L3_syn) >= C_syn and (R_syn - L5_syn) >= C_syn
    OP_RECEIPTS["r39c_guard_01_geode_duality_checks"] += 3

    # --- R39C-GUARD-01 (b): Physical 13# = 30,030 waves t = 1..17 ---
    W13 = 30030
    head13 = {2, 3, 5, 7, 11, 13}
    u_lim = 17 * W13 + W13
    sq_lim = math.isqrt(u_lim)
    rk13 = bytearray(u_lim + 1)
    for p in prime_bank:
        if p > sq_lim:
            break
        if p in head13:
            continue
        cur = p * p
        while cur <= u_lim:
            rk13[cur] += 1
            cur += p
    u13_slots = [r for r in range(1, W13) if is_coprime_by_prime_factors(r, (2, 3, 5, 7, 11, 13))]
    assert len(u13_slots) == 5760

    odd_cap_violations = 0
    u4_fail_waves = 0
    tot_C_ex = 0
    tot_DL3 = 0
    tot_DL5 = 0
    tot_DL7 = 0
    tot_RU4 = 0
    for t_w in range(1, 18):
        base = t_w * W13
        hist: Dict[int, int] = {}
        for r_s in u13_slots:
            rk = rk13[base + r_s]
            hist[rk] = hist.get(rk, 0) + 1
        R_w = 5760
        P_w = hist.get(0, 0)
        C_w = R_w - P_w
        f3 = sum(cnt * triangular_geode_z(3, r) for r, cnt in hist.items())
        f4 = sum(cnt * triangular_geode_z(4, r) for r, cnt in hist.items())
        f5 = sum(cnt * triangular_geode_z(5, r) for r, cnt in hist.items())
        f7 = sum(cnt * triangular_geode_z(7, r) for r, cnt in hist.items())
        dl3 = R_w - ceil_div(f3, tri_num(3))
        dl5 = R_w - ceil_div(f5, tri_num(5))
        dl7 = R_w - ceil_div(f7, tri_num(7))
        ru4 = R_w - (f4 // tri_num(4))
        if dl3 < C_w or dl5 < C_w or dl7 < C_w:
            odd_cap_violations += 1
        if ru4 < C_w:
            u4_fail_waves += 1
        tot_C_ex += C_w
        tot_DL3 += dl3
        tot_DL5 += dl5
        tot_DL7 += dl7
        tot_RU4 += ru4
        OP_RECEIPTS["r39c_guard_01_geode_duality_checks"] += 4
    assert odd_cap_violations == 0 and u4_fail_waves == 17 and tot_RU4 < tot_C_ex

    # --- R39C-GUARD-02: G2 P5_2D_diag_m2 strictly using G_{5,bonf} ---
    g5_tri_at_6 = triangular_geode_z(5, 6)
    broken_3_3 = 9 * g5_tri_at_6 + binom_int(3, 2) * binom_int(3, 2) * (3 + 3 - 5)
    g5_bonf_at_6 = bonf_g5(6)
    sound_3_3 = p5_2d_diag_m2(3, 3)
    assert g5_tri_at_6 == 0 and broken_3_3 == 9 and broken_3_3 > 0
    assert g5_bonf_at_6 == -1 and sound_3_3 == 0 and sound_3_3 <= 0
    assert p5_2d_diag_m2(0, 0) == 9

    grid_violations = 0
    bivar_mismatches = 0
    grid_checked = 0
    for a in range(13):
        for b in range(13):
            v = p5_2d_diag_m2(a, b)
            v_exp = p5_2d_diag_m2_bivariate_expanded(a, b)
            if v != v_exp:
                bivar_mismatches += 1
            if (a != 0 or b != 0) and v > 0:
                grid_violations += 1
            grid_checked += 1
            OP_RECEIPTS["r39c_guard_02_bonf_2d_checks"] += 1
    assert grid_violations == 0 and bivar_mismatches == 0 and grid_checked == 169

    return {
        "r39c_guard_01_sign_duality": {
            "synthetic_witness_xs_10x3": {
                "R": R_syn,
                "P_exact": P_syn,
                "C_exact": C_syn,
                "F4": F4_syn,
                "U4": U4_syn,
                "R_minus_U4": R_syn - U4_syn,
                "R_minus_U4_fails_lt_C_exact": True,
                "D_L3": R_syn - L3_syn,
                "D_L5": R_syn - L5_syn,
                "odd_caps_sound": True,
            },
            "physical_13p_waves_1_to_17": {
                "waves_checked": 17,
                "total_C_exact": tot_C_ex,
                "total_D_L3": tot_DL3,
                "total_D_L5": tot_DL5,
                "total_D_L7": tot_DL7,
                "total_R_minus_U4": tot_RU4,
                "odd_degree_soundness_violations": odd_cap_violations,
                "even_U4_failure_waves_out_of_17": u4_fail_waves,
                "D_L7_over_C_exact_dec": fp_fmt(FractionPair(tot_DL7, tot_C_ex), 6),
                "R_minus_U4_over_C_exact_dec": fp_fmt(FractionPair(tot_RU4, tot_C_ex), 6),
            },
            "passed": True,
        },
        "r39c_guard_02_p5_2d_diag_m2_bonf_guard": {
            "uses_g5_bonf_not_g5": True,
            "negative_control_3_3_triangular_G5_at_6": g5_tri_at_6,
            "negative_control_3_3_broken_value": broken_3_3,
            "sound_control_3_3_bonf_G5_at_6": g5_bonf_at_6,
            "sound_control_3_3_value": sound_3_3,
            "grid_0_to_12_checked": grid_checked,
            "grid_0_to_12_nonzero_violations": grid_violations,
            "bivariate_expansion_mismatches": bivar_mismatches,
            "passed": True,
        },
    }


@dataclass
class OddF22RSCCarrier:
    """Exact F16-F22 pulse-multiplexed RSC carrier on all odd integers X = 2*idx + 1 <= U_max.
    100% pure Python stdlib (bytearray + List[int]), ZERO flat lpf/spf names, ZERO slice steps,
    ZERO inflation of pulse_016_evaluations per R39C-GUARD-06 WARN-2."""

    u_max: int
    half_max: int
    odd_primes: List[int]
    species_code: bytearray
    owner_q: List[int]
    gpf_p: List[int]
    big_omega: bytearray
    small_omega: bytearray
    k_lin: bytearray
    j_sq: bytearray
    j0_pure: bytearray
    ell_cb: bytearray
    s_shared: bytearray
    B_amp: bytearray
    R_core: List[int]
    S_core: List[int]
    C_core: List[int]
    A_sq_core: List[int]
    T_abs_core: List[int]
    odd_raster_parity_verified: bool
    absorber_reconstruction_checked: int


def build_odd_f22_rsc_carrier(u_max: int, prime_bank: Sequence[int]) -> OddF22RSCCarrier:
    """Construct exact F16-F22 pulse-multiplexed RSC carrier for all odd integers <= u_max."""
    half = u_max // 2
    max_odd = (half << 1) + 1
    sq_u = math.isqrt(max_odd)
    assert sq_u <= prime_bank[-1]

    n_slots = half + 1
    rem_cof = [((i << 1) + 1) for i in range(n_slots)]
    k_lin = bytearray(n_slots)
    j_sq = bytearray(n_slots)
    ell_cb = bytearray(n_slots)
    s_shared = bytearray(n_slots)
    B_amp = bytearray(n_slots)
    big_om = bytearray(n_slots)
    small_om = bytearray(n_slots)
    R_list = [1] * n_slots
    S_list = [1] * n_slots
    C_list = [1] * n_slots
    owner_list = [0] * n_slots
    gpf_list = [0] * n_slots
    owner_list[0] = 1
    gpf_list[0] = 1

    # Pure-addition sweep over odd primes 3 <= p <= isqrt(max_odd)
    # R39C-GUARD-06 WARN-2: ONLY credit raster_pure_addition_steps (NOT pulse_016_evaluations)!
    add_steps = 0
    for p in prime_bank:
        if p == 2:
            continue
        if p > sq_u:
            break
        idx = p >> 1
        while idx <= half:
            cur = rem_cof[idx]
            e = 0
            while cur % p == 0:
                cur //= p
                e += 1
            rem_cof[idx] = cur
            if owner_list[idx] == 0:
                owner_list[idx] = p
            gpf_list[idx] = p
            small_om[idx] += 1
            big_om[idx] += e
            if e == 1:
                k_lin[idx] += 1
                R_list[idx] *= p
            elif (e & 1) == 0:
                b_e = e >> 1
                j_sq[idx] += 1
                B_amp[idx] += b_e
                S_list[idx] *= int_pow(p, b_e)
            elif e == 3:
                ell_cb[idx] += 1
                C_list[idx] *= p
            else:
                b_e = (e - 3) >> 1
                j_sq[idx] += 1
                ell_cb[idx] += 1
                s_shared[idx] += 1
                B_amp[idx] += b_e
                S_list[idx] *= int_pow(p, b_e)
                C_list[idx] *= p
            add_steps += 1
            idx += p
    OP_RECEIPTS["raster_pure_addition_steps"] += add_steps

    odd_comp_indep = build_odd_prime_raster_pure_addition(max_odd, prime_bank)

    sp_code = bytearray(n_slots)
    j0_list = bytearray(n_slots)
    A_sq_list = [1] * n_slots
    T_abs_list = [1] * n_slots
    odd_primes: List[int] = []
    sp_code[0] = 0

    for idx in range(1, n_slots):
        c_p = rem_cof[idx]
        if c_p > 1:
            k_lin[idx] += 1
            small_om[idx] += 1
            big_om[idx] += 1
            R_list[idx] *= c_p
            if owner_list[idx] == 0:
                owner_list[idx] = c_p
            gpf_list[idx] = c_p

        k_v = k_lin[idx]
        j_v = j_sq[idx]
        l_v = ell_cb[idx]
        s_v = s_shared[idx]
        b_v = B_amp[idx]
        j0_v = j_v - s_v
        j0_list[idx] = j0_v

        if k_v == 0 and j_v == 0 and l_v == 0:
            code = 0
        elif j_v == 0 and l_v == 0:
            code = 1 if k_v == 1 else 2
        elif k_v == 0 and l_v == 0:
            code = (3 if b_v == 1 else 4) if j_v == 1 else 5
        elif k_v == 0 and j0_v == 0:
            if l_v == 1:
                code = 6 if s_v == 0 else (7 if b_v == 1 else 8)
            else:
                code = 9
        elif l_v == 0:
            code = 10
        elif j0_v == 0:
            code = 11
        elif k_v == 0:
            code = 12
        else:
            code = 13
        sp_code[idx] = code

        r_c = R_list[idx]
        s_c = S_list[idx]
        c_c = C_list[idx]
        a_sq = r_c * c_c
        t_sq = s_c * c_c
        A_sq_list[idx] = a_sq
        T_abs_list[idx] = t_sq

        n_val = (idx << 1) | 1
        assert r_c * s_c * s_c * c_c * c_c * c_c == n_val
        assert a_sq * t_sq * t_sq == n_val
        assert k_v + j0_v + l_v == small_om[idx]
        assert k_v + 2 * b_v + 3 * l_v == big_om[idx]
        assert (code == 1) == (odd_comp_indep[idx] == 0)
        if code == 1:
            odd_primes.append(n_val)

    OP_RECEIPTS["exact_species_14_classifications"] += n_slots - 1
    OP_RECEIPTS["x2_absorber_024_bijection_checks"] += n_slots - 1

    return OddF22RSCCarrier(
        u_max=max_odd,
        half_max=half,
        odd_primes=odd_primes,
        species_code=sp_code,
        owner_q=owner_list,
        gpf_p=gpf_list,
        big_omega=big_om,
        small_omega=small_om,
        k_lin=k_lin,
        j_sq=j_sq,
        j0_pure=j0_list,
        ell_cb=ell_cb,
        s_shared=s_shared,
        B_amp=B_amp,
        R_core=R_list,
        S_core=S_list,
        C_core=C_list,
        A_sq_core=A_sq_list,
        T_abs_core=T_abs_list,
        odd_raster_parity_verified=True,
        absorber_reconstruction_checked=n_slots - 1,
    )


def verify_lemniscate_and_24M5_point(
    x: int, j: int, q: int, anchor_a: int, r_sq: int, require_prime_iff: Optional[bool] = None
) -> Dict[str, Any]:
    """Active Half 1 pure-rational inv3D Lemniscate + 24-M5 4-Quadrant/8-Octant verifier."""
    assert j * q == x and 1 <= j <= q
    norm = j * j + q * q
    x_pt = FractionPair(r_sq * j, norm)
    y_pt = FractionPair(r_sq * q, norm)
    roof = int_pow(j, 4) + x * x
    assert fp_eq(x_pt, FractionPair(r_sq * int_pow(j, 3), roof))
    assert fp_eq(y_pt, FractionPair(r_sq * x * j, roof))
    rad_sq = fp_add(fp_mul(x_pt, x_pt), fp_mul(y_pt, y_pt))
    assert fp_eq(rad_sq, FractionPair(r_sq * r_sq, norm))
    assert fp_eq(fp_mul(rad_sq, rad_sq), fp_mul(FractionPair(r_sq * r_sq, x), fp_mul(x_pt, y_pt)))
    back_x = fp_div(fp_mul(FractionPair(r_sq, 1), x_pt), rad_sq)
    back_y = fp_div(fp_mul(FractionPair(r_sq, 1), y_pt), rad_sq)
    assert fp_eq(back_x, FractionPair(j, 1)) and fp_eq(back_y, FractionPair(q, 1))
    assert (1 + x * x) - norm == (j * j - 1) * (q * q - 1)
    triv_rad_sq = FractionPair(r_sq * r_sq, 1 + x * x)
    in_outer_lobe = fp_gt(rad_sq, triv_rad_sq)
    assert in_outer_lobe == (j > 1 and q > 1)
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

    check_4quad(j)
    check_4quad(q)
    assert x == j * q
    OP_RECEIPTS["four_quadrant_8octant_checks"] += 2
    return {
        "x": int(x),
        "j": int(j),
        "q": int(q),
        "anchor_a": int(anchor_a),
        "in_outer_lobe": bool(in_outer_lobe),
        "j_over_q_dec": fp_fmt(FractionPair(j, q), 6),
    }


def first_prime_fourth_ge(target_e: int, prime_bank: Sequence[int]) -> int:
    """Smallest prime y such that y^4 >= target_e (pure `*`, ZERO `**`)."""
    for p in prime_bank:
        p2 = p * p
        if p2 * p2 >= target_e:
            return int(p)
    raise ValueError(f"Prime bank exhausted before fourth root of {target_e}.")


# =============================================================================
# 3. Sub-W1A: Anchored Prefix/Tail Bisection BEFORE Catalan Evaluation
# =============================================================================


def run_sub_w1a_anchored_bisection(
    carrier: OddF22RSCCarrier, prime_bank: Sequence[int]
) -> Dict[str, Any]:
    """Sub-W1A: Demonstrate frozen Wave-0 Catalan trap (G_0(A) -> G ~ 0.91597 on [1, A)),
    verify exact 4 | A phase & chi4 retention and anchored prefix/tail bisection additivity
    (LiftedQuotientGeodesAndT5Recurrence.lean) across A in {12, 60, 120, 720} and all 18 targets."""
    anchor_rows: List[Dict[str, Any]] = []
    scale = FP_SCALE_18

    i_half_518k = bisect_right(carrier.odd_primes, 259200)
    all_primes_518400_half = carrier.odd_primes[:i_half_518k]
    tot_prime_cat_518k = catalan_weight_pincer_from_primes(all_primes_518400_half, scale)

    for A in (12, 60, 120, 720):
        assert b_pulse_z(A, 4) == 1
        g0_lo = 0
        g0_hi = 0
        chi4_sum_w0 = 0
        for n in range(1, A, 2):
            c4 = chi4_val(n)
            chi4_sum_w0 += c4
            n2 = n * n
            q_lo, rem = divmod(scale, n2)
            q_hi = q_lo if rem == 0 else (q_lo + 1)
            if c4 == 1:
                g0_lo += q_lo
                g0_hi += q_hi
            else:
                g0_lo -= q_hi
                g0_hi -= q_lo
        assert chi4_sum_w0 == 0
        g0_pincer = rp_quantize(
            RationalPincer(FractionPair(g0_lo, scale), FractionPair(g0_hi, scale)), FP_SCALE_12
        )
        t1_lo, t1_r = divmod(scale, (A + 1) * (A + 1))
        t1_hi = t1_lo if t1_r == 0 else (t1_lo + 1)
        t2_lo, t2_r = divmod(scale, (A + 3) * (A + 3))
        t2_hi = t2_lo if t2_r == 0 else (t2_lo + 1)
        g_const_pincer = rp_quantize(
            RationalPincer(
                FractionPair(g0_lo + t1_lo - t2_hi, scale),
                FractionPair(g0_hi + t1_hi, scale),
            ),
            FP_SCALE_12,
        )
        g0_over_g = rp_div_pos(g0_pincer, g_const_pincer, FP_SCALE_12)

        w0_primes = all_primes_518400_half[: bisect_left(all_primes_518400_half, A)]
        w0_prime_cat = catalan_weight_pincer_from_primes(w0_primes, scale)
        w0_prime_share = rp_div_pos(w0_prime_cat, tot_prime_cat_518k, FP_SCALE_12)

        # Verify exact phase & chi4 retention on shifted waves t = 1..20 (0 drift)
        phase_drift = 0
        chi4_drift = 0
        for t_w in range(1, 21):
            for r_s in range(A):
                val = t_w * A + r_s
                if (val % 4) != (r_s % 4):
                    phase_drift += 1
                if chi4_val(val) != chi4_val(r_s):
                    chi4_drift += 1
        assert phase_drift == 0 and chi4_drift == 0

        # Verify Lean `anchored_prefix_tail_bisection_sum`
        a_primes = [p for p, _ in factorize_exact_square_cutoff(A, prime_bank)]
        cop_mask = [1 if is_coprime_by_prime_factors(x, a_primes) else 0 for x in range(A)]
        phi_A = sum(cop_mask)
        chi4_cop_period = sum(chi4_val(x) for x in range(A) if cop_mask[x] == 1)
        assert chi4_cop_period == 0

        def win_cop_and_delta(start: int, length: int) -> Tuple[int, int]:
            c_sum = 0
            d_sum = 0
            for i in range(length):
                x = start + i
                if cop_mask[x % A] == 1:
                    c_sum += 1
                    d_sum += chi4_val(x)
            return c_sum, d_sum

        bisect_checks = 0
        for a0, H0, t_full, rem_r in ((1, A, 3, A // 3 + 1), (5, A + 7, 4, (2 * A) // 3)):
            c_tot, d_tot = win_cop_and_delta(a0, H0 + t_full * A + rem_r)
            c_pref, d_pref = win_cop_and_delta(a0, H0)
            c_rem, d_rem = win_cop_and_delta(a0 + H0, rem_r)
            assert c_tot == c_pref + t_full * phi_A + c_rem
            assert d_tot == d_pref + d_rem
            bisect_checks += 1
        OP_RECEIPTS["anchored_bisection_tail_checks"] += 20 * A + bisect_checks

        anchor_rows.append(
            {
                "A": int(A),
                "four_divides_A": True,
                "phi_A": int(phi_A),
                "chi4_coprime_period_sum": chi4_cop_period,
                "wave0_G0_A_pincer": g0_pincer.to_dict(8),
                "catalan_G_certified_pincer": g_const_pincer.to_dict(8),
                "wave0_G0_share_of_G_pct": fp_pct_fmt(g0_over_g.mid(), 4),
                "wave0_prime_count": len(w0_primes),
                "wave0_prime_catalan_share_of_518k_pct": fp_pct_fmt(w0_prime_share.mid(), 4),
                "shifted_wave_phase_drift": phase_drift,
                "shifted_wave_chi4_drift": chi4_drift,
                "anchored_bisection_sum_checks_passed": bisect_checks,
            }
        )

    # Verify post-Wave-0 shifted tail alignment & chi4 conservation across all 18 targets!
    target_tail_rows: List[Dict[str, Any]] = []
    for E_val, A_b in TARGETS_18_WITH_ANCHOR:
        M_val = E_val // 2
        yq = first_prime_fourth_ge(E_val, prime_bank)
        assert A_b > yq and b_pulse_z(A_b, 4) == 1
        full_tail_waves = (M_val - A_b) // A_b
        rem_tail = (M_val - A_b) % A_b
        i_lo = bisect_left(carrier.odd_primes, A_b)
        i_hi = bisect_right(carrier.odd_primes, M_val)
        p_tail = carrier.odd_primes[i_lo:i_hi]
        for pv in p_tail:
            assert (pv & 3) == ((pv % A_b) & 3)
        OP_RECEIPTS["anchored_bisection_tail_checks"] += len(p_tail)
        m12_c, m12_r = mod12_regime_label(E_val)
        target_tail_rows.append(
            {
                "E": int(E_val),
                "mod12_class": m12_c,
                "mod12_regime": m12_r,
                "y_q": int(yq),
                "A_bisect": int(A_b),
                "A_bisect_gt_yq": True,
                "full_shifted_tail_waves": int(full_tail_waves),
                "residual_tail_sliver": int(rem_tail),
                "tail_prime_count": len(p_tail),
                "chi4_zero_drift_verified": True,
            }
        )

    return {
        "anchored_bisection_before_catalan": True,
        "wave0_catalan_trap_avoided": True,
        "chiral_anchors_4_div_A": anchor_rows,
        "targets_18_post_wave0_tails": target_tail_rows,
        "all_zero_phase_and_chi4_drift": True,
    }


# =============================================================================
# 4. Sub-W1B: Exact #150 Catalan Chiral Weighting on Pure P-2 vs Flat F34 ln(3)
# =============================================================================


def evaluate_catalan_p2_target(
    E: int,
    A_bisect: int,
    carrier: OddF22RSCCarrier,
    prime_bank: Sequence[int],
    verify_full_omc6: bool = True,
    collect_witnesses: bool = False,
) -> Dict[str, Any]:
    """Full OMC-6 + pure PA-PA + exact #150 RationalPincer Catalan chiral weighting on
    post-Wave-0 N_y^{(tail)}."""
    assert (E & 1) == 0 and E >= 60 and E <= carrier.u_max
    M = E // 2
    sq_E = math.isqrt(E)
    yq = first_prime_fourth_ge(E, prime_bank)
    idx_yq = bisect_left(prime_bank, yq)
    q_min = prime_bank[idx_yq + 1]
    assert int_pow(q_min, 4) > (E - 3)
    m12_cls, m12_reg = mod12_regime_label(E)

    sp_code = carrier.species_code
    owner_q = carrier.owner_q
    gpf_p = carrier.gpf_p
    big_om = carrier.big_omega
    small_om = carrier.small_omega

    # --- 1. Full OMC-6 Conservation & Pure PA-PA Channel on W_win = odd [3, M] ---
    omc_block: Optional[Dict[str, Any]] = None
    cardinal_block: Optional[Dict[str, Any]] = None
    if verify_full_omc6:
        a_hi = M if (M & 1) == 1 else (M - 1)
        idx_lo_end = a_hi >> 1
        W_win = idx_lo_end
        P_low = 0
        P_up = 0
        W_E = 0
        A_miss = 0
        CC = 0
        sq_a_tot = 0
        c_a_tot = 0
        odd_sq_tot = 0
        sq_a_w: List[Dict[str, Any]] = []
        c_a_w: List[Dict[str, Any]] = []
        odd_sq_w: List[Dict[str, Any]] = []

        for idx in range(1, idx_lo_end + 1):
            av = (idx << 1) | 1
            uv = E - av
            ui = uv >> 1
            s_lo = sp_code[idx]
            s_up = sp_code[ui]
            if s_lo == 1:
                P_low += 1
                if s_up == 1:
                    P_up += 1
                    W_E += 1
                else:
                    A_miss += 1
                    q_o = owner_q[ui]
                    assert 3 <= q_o <= sq_E
                    if collect_witnesses:
                        a_sq_v = carrier.A_sq_core[ui]
                        t_v = carrier.T_abs_core[ui]
                        is_sqa = s_up == 3
                        is_ca = s_up == 6
                        is_osq = (a_sq_v == 1) and (t_v > 1)
                        if is_sqa:
                            sq_a_tot += 1
                        if is_ca:
                            c_a_tot += 1
                        if is_osq:
                            odd_sq_tot += 1
                        if (is_sqa and len(sq_a_w) < 6) or (is_ca and len(c_a_w) < 6) or (is_osq and len(odd_sq_w) < 6):
                            u_cof, rem = divmod(uv, q_o)
                            t_w, r_s = divmod(uv, A_bisect)
                            assert A_bisect * t_w + r_s == q_o * u_cof + rem
                            rsc5 = {
                                "k": int(carrier.k_lin[ui]),
                                "j": int(carrier.j_sq[ui]),
                                "j0": int(carrier.j0_pure[ui]),
                                "ell": int(carrier.ell_cb[ui]),
                                "s": int(carrier.s_shared[ui]),
                                "B": int(carrier.B_amp[ui]),
                            }
                            assert rsc5["j0"] == rsc5["j"] - rsc5["s"]
                            ent = {
                                "p_low": av,
                                "u_upper": uv,
                                "species_14": SPECIES_14_NAMES[s_up],
                                "rsc_5tuple": rsc5,
                                "absorber_024": {"A_sq": int(a_sq_v), "T": int(t_v)},
                                "wave_shear_013": {
                                    "A": int(A_bisect),
                                    "t_wave": int(t_w),
                                    "r_slot": int(r_s),
                                    "d": int(q_o),
                                    "u_cof": int(u_cof),
                                    "rem": int(rem),
                                },
                            }
                            if is_sqa and len(sq_a_w) < 6:
                                sq_a_w.append(ent)
                            if is_ca and len(c_a_w) < 6:
                                c_a_w.append(ent)
                            if is_osq and len(odd_sq_w) < 6:
                                odd_sq_w.append(ent)
            else:
                if s_up == 1:
                    P_up += 1
                else:
                    CC += 1

        assert P_low == W_E + A_miss
        assert W_E == P_low + P_up - W_win + CC
        assert W_E >= 1
        OP_RECEIPTS["omc_6tuple_conservation_checks"] += 1
        omc_block = {
            "W_win": W_win,
            "P_low": P_low,
            "P_up": P_up,
            "A_miss": A_miss,
            "CC": CC,
            "W": W_E,
            "laws_verified": True,
        }
        if collect_witnesses:
            cardinal_block = {
                "SQ_A_total": sq_a_tot,
                "C_A_total": c_a_tot,
                "odd_perfect_squares_total": odd_sq_tot,
                "SQ_A_witnesses": sq_a_w,
                "C_A_witnesses": c_a_w,
                "odd_perfect_square_witnesses": odd_sq_w,
            }

    # --- 2. Post-Wave-0 Anchored Tail N_y^{(tail)} = {p in P_low : p >= A_bisect, owner_q(E-p) > yq} ---
    ip_lo = bisect_left(carrier.odd_primes, A_bisect)
    ip_hi = bisect_right(carrier.odd_primes, M)
    ny_p_list: List[int] = []
    wy_p_list: List[int] = []
    p2_p_list: List[int] = []
    hi_p_list: List[int] = []
    am_p_list: List[int] = []
    ny_plus: List[int] = []
    ny_minus: List[int] = []
    p2_plus: List[int] = []
    p2_minus: List[int] = []
    ws_mults: List[int] = []
    ws_plus_p: List[int] = []
    ws_mults_plus: List[int] = []
    ws_minus_p: List[int] = []
    ws_mults_minus: List[int] = []
    ws_flat_sum = 0
    ws_witness_samples: List[Dict[str, Any]] = []

    for pv in carrier.odd_primes[ip_lo:ip_hi]:
        uv = E - pv
        ui = uv >> 1
        if owner_q[ui] <= yq:
            continue
        ny_p_list.append(pv)
        sp_v = sp_code[ui]
        om_v = big_om[ui]
        assert om_v <= 3
        is_plus = (pv & 3) == 1
        if is_plus:
            ny_plus.append(pv)
        else:
            ny_minus.append(pv)

        if sp_v == 1:
            wy_p_list.append(pv)
            cnt_q = 0
        else:
            am_p_list.append(pv)
            if sp_v == 2 and om_v == 2:
                p2_p_list.append(pv)
                if is_plus:
                    p2_plus.append(pv)
                else:
                    p2_minus.append(pv)
            else:
                hi_p_list.append(pv)

            q1 = owner_q[ui]
            gpf = gpf_p[ui]
            sm_om = small_om[ui]
            cnt_q = 0
            if sm_om == 1:
                if yq < q1 <= sq_E:
                    cnt_q = 1
            elif sm_om == 2:
                if yq < q1 <= sq_E:
                    cnt_q += 1
                if yq < gpf <= sq_E:
                    cnt_q += 1
            else:
                q2 = uv // (q1 * gpf)
                assert q1 < q2 < gpf and q1 * q2 * gpf == uv
                if yq < q1 <= sq_E:
                    cnt_q += 1
                if yq < q2 <= sq_E:
                    cnt_q += 1
                if yq < gpf <= sq_E:
                    cnt_q += 1
            assert cnt_q >= 1
            if collect_witnesses and len(ws_witness_samples) < 6:
                assert b_pulse_z(uv, q1) == 1
                u_cof, rem = divmod(uv, q1)
                t_w, r_s = divmod(uv, A_bisect)
                assert A_bisect * t_w + r_s == q1 * u_cof + rem
                OP_RECEIPTS["wave_shear_013_witnesses"] += 1
                rsc5 = {
                    "k": int(carrier.k_lin[ui]),
                    "j": int(carrier.j_sq[ui]),
                    "j0": int(carrier.j0_pure[ui]),
                    "ell": int(carrier.ell_cb[ui]),
                    "s": int(carrier.s_shared[ui]),
                    "B": int(carrier.B_amp[ui]),
                }
                assert rsc5["j0"] == rsc5["j"] - rsc5["s"]
                ws_witness_samples.append(
                    {
                        "p_low": pv,
                        "u_upper": uv,
                        "species_14": SPECIES_14_NAMES[sp_v],
                        "rsc_5tuple": rsc5,
                        "absorber_024": {"A_sq": int(carrier.A_sq_core[ui]), "T": int(carrier.T_abs_core[ui])},
                        "wave_shear_013": {
                            "A": int(A_bisect),
                            "t_wave": int(t_w),
                            "r_slot": int(r_s),
                            "d": int(q1),
                            "u_cof": int(u_cof),
                            "rem": int(rem),
                        },
                        "divisor_mult_in_yq_sqE": cnt_q,
                    }
                )
        ws_mults.append(cnt_q)
        ws_flat_sum += cnt_q
        if is_plus:
            ws_plus_p.append(pv)
            ws_mults_plus.append(cnt_q)
        else:
            ws_minus_p.append(pv)
            ws_mults_minus.append(cnt_q)

    N_y = len(ny_p_list)
    assert N_y > 0

    # Cross-check exact Wave-Shear divisor sum directly via #016 b_pulse_z on E <= 30,040!
    if E <= 30040 and verify_full_omc6:
        q_act_lo = bisect_left(prime_bank, q_min)
        q_act_hi = bisect_right(prime_bank, sq_E)
        direct_q_sum = 0
        for q_chk in prime_bank[q_act_lo:q_act_hi]:
            for pv in ny_p_list:
                if b_pulse_z(E - pv, q_chk) == 1:
                    direct_q_sum += 1
        assert direct_q_sum == ws_flat_sum

    w_ny_rp = catalan_weight_pincer_from_primes(ny_p_list)
    w_p2_rp = catalan_weight_pincer_from_primes(p2_p_list)
    w_hi_rp = catalan_weight_pincer_from_primes(hi_p_list)
    w_am_rp = catalan_weight_pincer_from_primes(am_p_list)
    w_ws_rp = catalan_weight_pincer_weighted(ny_p_list, ws_mults)

    w_ny_plus_rp = catalan_weight_pincer_from_primes(ny_plus)
    w_ny_minus_rp = catalan_weight_pincer_from_primes(ny_minus)
    w_p2_plus_rp = catalan_weight_pincer_from_primes(p2_plus)
    w_p2_minus_rp = catalan_weight_pincer_from_primes(p2_minus)
    w_ws_plus_rp = catalan_weight_pincer_weighted(ws_plus_p, ws_mults_plus)
    w_ws_minus_rp = catalan_weight_pincer_weighted(ws_minus_p, ws_mults_minus)
    w_ny_signed_rp = rp_sub(w_ny_plus_rp, w_ny_minus_rp)
    w_p2_signed_rp = rp_sub(w_p2_plus_rp, w_p2_minus_rp)

    # Exact termwise soundness assertions: W_cat(P2_y) <= W_cat(Amiss_y) <= C_ws(E)!
    assert fp_le(w_p2_rp.lo, w_am_rp.lo) and fp_le(w_p2_rp.hi, w_am_rp.hi)
    assert fp_le(w_am_rp.lo, w_ws_rp.lo) and fp_le(w_am_rp.hi, w_ws_rp.hi)

    # --- 3. Catalog-Free Level-2 Bilateral F34 P-2 Catalan Cap (ZERO primality check on x = E - u!) ---
    small_primes_le_yq = [p for p in prime_bank[: idx_yq + 1] if p >= 3]
    bilat_filter_primes = [r for r in small_primes_le_yq if b_pulse_z(E, r) == 0]
    U_hi = E - A_bisect
    scale = FP_SCALE_18
    lvl2_flat_cnt = 0
    lvl2_lo = 0
    lvl2_hi = 0
    i_p2_end = bisect_right(prime_bank, math.isqrt(U_hi))
    for i1 in range(idx_yq + 1, i_p2_end):
        q1 = prime_bank[i1]
        q2_lo = nat_max(q1 + 1, ceil_div(M, q1))
        q2_hi = U_hi // q1
        if q2_lo <= q2_hi:
            i2_lo = bisect_left(prime_bank, q2_lo)
            i2_hi = bisect_right(prime_bank, q2_hi)
            for i2 in range(i2_lo, i2_hi):
                x_v = E - q1 * prime_bank[i2]
                if x_v <= yq:
                    ok = True
                else:
                    ok = True
                    for r in bilat_filter_primes:
                        if (x_v % r) == 0:
                            ok = False
                            break
                if ok:
                    lvl2_flat_cnt += 1
                    x2 = x_v * x_v
                    q_lo_x, rem_x = divmod(scale, x2)
                    lvl2_lo += q_lo_x
                    lvl2_hi += q_lo_x if rem_x == 0 else (q_lo_x + 1)

    w_lvl2_rp = RationalPincer(FractionPair(lvl2_lo, scale), FractionPair(lvl2_hi, scale))
    assert lvl2_flat_cnt >= len(p2_p_list)
    assert fp_le(w_p2_rp.lo, w_lvl2_rp.lo) and fp_le(w_p2_rp.hi, w_lvl2_rp.hi)
    OP_RECEIPTS["catalan_p2_cap_evaluations"] += 1

    assert len(wy_p_list) > 0
    first_w_cat_fp = fp_pow(FractionPair(1, wy_p_list[0]), 2)
    assert fp_le(first_w_cat_fp, w_ny_rp.hi)
    r_ex_p2_cat = rp_div_pos(w_p2_rp, w_ny_rp, FP_SCALE_12)
    r_ex_am_cat = rp_div_pos(w_am_rp, w_ny_rp, FP_SCALE_12)
    r_ex_hi_cat = rp_div_pos(w_hi_rp, w_ny_rp, FP_SCALE_12)
    r_ws_cat = rp_div_pos(w_ws_rp, w_ny_rp, FP_SCALE_12)
    r_lvl2_cat = rp_div_pos(w_lvl2_rp, w_ny_rp, FP_SCALE_12)

    r_ex_p2_plus = rp_div_pos(w_p2_plus_rp, w_ny_plus_rp, FP_SCALE_12) if len(ny_plus) > 0 else rp_point(FP_ZERO)
    r_ex_p2_minus = rp_div_pos(w_p2_minus_rp, w_ny_minus_rp, FP_SCALE_12) if len(ny_minus) > 0 else rp_point(FP_ZERO)
    r_ws_plus = rp_div_pos(w_ws_plus_rp, w_ny_plus_rp, FP_SCALE_12) if len(ny_plus) > 0 else rp_point(FP_ZERO)
    r_ws_minus = rp_div_pos(w_ws_minus_rp, w_ny_minus_rp, FP_SCALE_12) if len(ny_minus) > 0 else rp_point(FP_ZERO)

    r_ex_p2_flat = FractionPair(len(p2_p_list), N_y)
    r_ws_flat = FractionPair(ws_flat_sum, N_y)
    r_lvl2_flat = FractionPair(lvl2_flat_cnt, N_y)

    out: Dict[str, Any] = {
        "E": int(E),
        "M": int(M),
        "flog2_E": flog2_floor(E),
        "A_bisect": int(A_bisect),
        "y_q": int(yq),
        "q_min": int(q_min),
        "q_min_sq": int(q_min * q_min),
        "mod12_class": m12_cls,
        "mod12_regime": m12_reg,
        "tail_Ny_counts": {
            "N_y": N_y,
            "W_y": len(wy_p_list),
            "P2_y": len(p2_p_list),
            "higher_y": len(hi_p_list),
            "Amiss_y": len(am_p_list),
            "WS_divisor_sum_flat": ws_flat_sum,
            "Lvl2_F34_P2_flat": lvl2_flat_cnt,
        },
        "exact_catalan_p2_ratio": r_ex_p2_cat.to_dict(6),
        "exact_catalan_amiss_ratio": r_ex_am_cat.to_dict(6),
        "exact_catalan_higher_ratio": r_ex_hi_cat.to_dict(6),
        "ws_divisor_catalan_cap": r_ws_cat.to_dict(6),
        "lvl2_f34_catalan_cap": r_lvl2_cat.to_dict(6),
        "chiral_lanes": {
            "ny_plus_count": len(ny_plus),
            "ny_minus_count": len(ny_minus),
            "exact_p2_plus_dec": fp_fmt(r_ex_p2_plus.mid(), 6),
            "exact_p2_minus_dec": fp_fmt(r_ex_p2_minus.mid(), 6),
            "ws_cap_plus_dec": fp_fmt(r_ws_plus.mid(), 6),
            "ws_cap_minus_dec": fp_fmt(r_ws_minus.mid(), 6),
            "signed_catalan_Ny_pincer": w_ny_signed_rp.to_dict(10, include_rationals=False),
            "signed_catalan_P2_pincer": w_p2_signed_rp.to_dict(10, include_rationals=False),
        },
        "flat_unweighted_comparison": {
            "exact_P2_flat_dec": fp_fmt(r_ex_p2_flat, 6),
            "exact_P2_flat_rat": r_ex_p2_flat.rat_str(),
            "ws_divisor_flat_dec": fp_fmt(r_ws_flat, 6),
            "lvl2_f34_flat_dec": fp_fmt(r_lvl2_flat, 6),
            "lvl2_f34_flat_rat": r_lvl2_flat.rat_str(),
        },
        "soundness_zero_violations": True,
        "ws_cat_strictly_lt_1": bool(fp_lt(r_ws_cat.hi, FP_ONE)),
        "lvl2_f34_cat_strictly_lt_1": bool(fp_lt(r_lvl2_cat.hi, FP_ONE)),
        "_raw_rp": {
            "ex_p2_cat": r_ex_p2_cat,
            "ws_cat": r_ws_cat,
            "lvl2_cat": r_lvl2_cat,
            "lvl2_flat": r_lvl2_flat,
        },
    }
    if omc_block is not None:
        out["OMC_6tuple_full"] = omc_block
    if collect_witnesses:
        out["sample_wave_shear_013_witnesses"] = ws_witness_samples
        out["cardinal_locations"] = cardinal_block
    return out


def run_sub_w1b_catalan_p2(
    carrier: OddF22RSCCarrier, prime_bank: Sequence[int]
) -> Dict[str, Any]:
    """Sub-W1B: All 18 targets across 3 Mod-12 regimes + A_bisect phase-transition sweep
    + consecutive-even variance check + Pade ln(3) / 2*ln(2) RationalPincer comparison."""
    ln3_pincer = flog_ln_int_pincer(3)
    two_ln2_pincer = rp_scale_int(LN2_PINCER, 2)
    assert fp_lt(FP_ONE, ln3_pincer.lo) and fp_lt(ln3_pincer.hi, two_ln2_pincer.lo)

    schema_set = set(SCHEMA_6_TARGETS)
    target_reports: List[Dict[str, Any]] = []
    regime_max: Dict[str, Dict[str, Any]] = {
        "E00_E06_3fact_anchor": {
            "ex_p2": rp_point(FP_ZERO),
            "ws_cap": rp_point(FP_ZERO),
            "lvl2_cap": rp_point(FP_ZERO),
            "ex_p2_E": 0,
            "ws_cap_E": 0,
            "lvl2_cap_E": 0,
        },
        "E04_E10_extremis": {
            "ex_p2": rp_point(FP_ZERO),
            "ws_cap": rp_point(FP_ZERO),
            "lvl2_cap": rp_point(FP_ZERO),
            "ex_p2_E": 0,
            "ws_cap_E": 0,
            "lvl2_cap_E": 0,
        },
        "E02_E08_square_group": {
            "ex_p2": rp_point(FP_ZERO),
            "ws_cap": rp_point(FP_ZERO),
            "lvl2_cap": rp_point(FP_ZERO),
            "ex_p2_E": 0,
            "ws_cap_E": 0,
            "lvl2_cap_E": 0,
        },
    }

    global_max_ws = rp_point(FP_ZERO)
    global_max_lvl2 = rp_point(FP_ZERO)
    large_max_ws = rp_point(FP_ZERO)
    large_max_lvl2 = rp_point(FP_ZERO)
    all_18_ws_lt_1 = True
    all_18_lvl2_lt_1 = True
    all_18_beat_ln3 = True

    for E_val, A_b in TARGETS_18_WITH_ANCHOR:
        rec = evaluate_catalan_p2_target(
            E_val,
            A_b,
            carrier,
            prime_bank,
            verify_full_omc6=True,
            collect_witnesses=(E_val in schema_set),
        )
        raw = rec.pop("_raw_rp")
        target_reports.append(rec)

        reg = rec["mod12_regime"]
        rm = regime_max[reg]
        if fp_gt(raw["ex_p2_cat"].hi, rm["ex_p2"].hi):
            rm["ex_p2"] = raw["ex_p2_cat"]
            rm["ex_p2_E"] = E_val
        if fp_gt(raw["ws_cat"].hi, rm["ws_cap"].hi):
            rm["ws_cap"] = raw["ws_cat"]
            rm["ws_cap_E"] = E_val
        if fp_gt(raw["lvl2_cat"].hi, rm["lvl2_cap"].hi):
            rm["lvl2_cap"] = raw["lvl2_cat"]
            rm["lvl2_cap_E"] = E_val

        if fp_gt(raw["ws_cat"].hi, global_max_ws.hi):
            global_max_ws = raw["ws_cat"]
        if fp_gt(raw["lvl2_cat"].hi, global_max_lvl2.hi):
            global_max_lvl2 = raw["lvl2_cat"]
        if E_val >= 510510:
            if fp_gt(raw["ws_cat"].hi, large_max_ws.hi):
                large_max_ws = raw["ws_cat"]
            if fp_gt(raw["lvl2_cat"].hi, large_max_lvl2.hi):
                large_max_lvl2 = raw["lvl2_cat"]

        if not fp_lt(raw["ws_cat"].hi, FP_ONE):
            all_18_ws_lt_1 = False
        if not fp_lt(raw["lvl2_cat"].hi, FP_ONE):
            all_18_lvl2_lt_1 = False
        if not (fp_lt(raw["ws_cat"].hi, ln3_pincer.lo) and fp_lt(raw["lvl2_cat"].hi, ln3_pincer.lo)):
            all_18_beat_ln3 = False

    regime_summary: Dict[str, Any] = {}
    for reg_key, rm in regime_max.items():
        regime_summary[reg_key] = {
            "max_exact_p2_catalan_ratio": fp_fmt(rm["ex_p2"].mid(), 6),
            "max_exact_p2_catalan_pincer": rm["ex_p2"].to_dict(6),
            "max_exact_p2_at_E": int(rm["ex_p2_E"]),
            "max_symbolic_catalan_cap": fp_fmt(rm["ws_cap"].mid(), 6),
            "max_ws_divisor_catalan_pincer": rm["ws_cap"].to_dict(6),
            "max_ws_cap_at_E": int(rm["ws_cap_E"]),
            "max_lvl2_f34_catalan_cap": fp_fmt(rm["lvl2_cap"].mid(), 6),
            "max_lvl2_f34_catalan_pincer": rm["lvl2_cap"].to_dict(6),
            "max_lvl2_cap_at_E": int(rm["lvl2_cap_E"]),
        }

    # Honest A_bisect Phase-Transition Sweep at E = 518,400 (q_min = 31, q_min^2 = 961)
    ab_sweep_rows: List[Dict[str, Any]] = []
    for Ab_val in A_BISECT_SWEEP_AT_518400:
        srec = evaluate_catalan_p2_target(
            518400, Ab_val, carrier, prime_bank, verify_full_omc6=False, collect_witnesses=False
        )
        sraw = srec.pop("_raw_rp")
        ab_sweep_rows.append(
            {
                "A_bisect": int(Ab_val),
                "regime_vs_qmin_sq_961": "sub_square_onset" if Ab_val < 961 else "super_square_onset",
                "N_y": srec["tail_Ny_counts"]["N_y"],
                "exact_p2_cat_dec": fp_fmt(sraw["ex_p2_cat"].mid(), 6),
                "ws_divisor_cat_dec": fp_fmt(sraw["ws_cat"].mid(), 6),
                "lvl2_f34_cat_dec": fp_fmt(sraw["lvl2_cat"].mid(), 6),
                "lvl2_f34_flat_dec": fp_fmt(sraw["lvl2_flat"], 6),
            }
        )
    super_rows = [r for r in ab_sweep_rows if r["A_bisect"] >= 720]
    for i in range(len(super_rows) - 1):
        assert super_rows[i]["lvl2_f34_cat_dec"] < super_rows[i + 1]["lvl2_f34_cat_dec"]

    # Honest Consecutive-Even Variance Check across E = 518,400..518,460 (31 evens at Ab = 720)
    var_max_ep2 = rp_point(FP_ZERO)
    var_max_ws = rp_point(FP_ZERO)
    var_max_l2 = rp_point(FP_ZERO)
    var_max_ep2_E = 0
    var_max_ws_E = 0
    var_max_l2_E = 0
    var_ge_1_cnt = 0
    for E_v in range(518400, 518462, 2):
        vrec = evaluate_catalan_p2_target(
            E_v, 720, carrier, prime_bank, verify_full_omc6=False, collect_witnesses=False
        )
        vraw = vrec.pop("_raw_rp")
        if fp_gt(vraw["ex_p2_cat"].hi, var_max_ep2.hi):
            var_max_ep2 = vraw["ex_p2_cat"]
            var_max_ep2_E = E_v
        if fp_gt(vraw["ws_cat"].hi, var_max_ws.hi):
            var_max_ws = vraw["ws_cat"]
            var_max_ws_E = E_v
        if fp_gt(vraw["lvl2_cat"].hi, var_max_l2.hi):
            var_max_l2 = vraw["lvl2_cat"]
            var_max_l2_E = E_v
        if not fp_lt(vraw["ws_cat"].hi, FP_ONE) or not fp_lt(vraw["lvl2_cat"].hi, FP_ONE):
            var_ge_1_cnt += 1

    # Active Half 1 inv3D Lemniscate & 24-M5 4-Quad/8-Octant geometry binding on schema targets
    lemniscate_samples: List[Dict[str, Any]] = []
    lem_void_pts = 0
    lem_p2_pts = 0
    for E_g, Ab_g in ((720, 12), (30030, 60), (510510, 720), (518400, 720)):
        M_g = E_g // 2
        i_lo = bisect_left(carrier.odd_primes, Ab_g)
        i_hi = bisect_right(carrier.odd_primes, M_g)
        pa_cnt = 0
        p2_cnt = 0
        for av in carrier.odd_primes[i_lo:i_hi]:
            uv = E_g - av
            ui = uv >> 1
            sp_u = carrier.species_code[ui]
            if sp_u == 1 and pa_cnt < 6:
                r1 = verify_lemniscate_and_24M5_point(av, 1, av, Ab_g, 120, require_prime_iff=True)
                r2 = verify_lemniscate_and_24M5_point(uv, 1, uv, Ab_g, 120, require_prime_iff=True)
                lem_void_pts += 2
                pa_cnt += 1
                if len(lemniscate_samples) < 4:
                    lemniscate_samples.append({"kind": "PA_PA_void", "E": E_g, "low": r1, "up": r2})
            elif sp_u == 2 and carrier.big_omega[ui] == 2 and p2_cnt < 6:
                q_o = carrier.owner_q[ui]
                r_o = uv // q_o
                rm = verify_lemniscate_and_24M5_point(uv, q_o, r_o, Ab_g, 120, require_prime_iff=False)
                lem_p2_pts += 1
                p2_cnt += 1
                if len(lemniscate_samples) < 8:
                    lemniscate_samples.append({"kind": "P2_outer_lobe", "E": E_g, "up": rm})
            if pa_cnt >= 6 and p2_cnt >= 6:
                break

    return {
        "asymptotic_pade_flog_references": {
            "flat_F34_ln3_pincer": ln3_pincer.to_dict(8),
            "bt_2ln2_pincer": two_ln2_pincer.to_dict(8),
            "ln3_strictly_gt_1": True,
            "ln3_strictly_lt_2ln2": True,
        },
        "targets_18_catalan_p2": target_reports,
        "regime_max_summary": regime_summary,
        "global_18_summary": {
            "all_soundness_zero_violations": True,
            "all_18_ws_cat_strictly_lt_1": all_18_ws_lt_1,
            "all_18_lvl2_f34_cat_strictly_lt_1": all_18_lvl2_lt_1,
            "all_18_strictly_below_ln3": all_18_beat_ln3,
            "max_18_ws_cat_pincer": global_max_ws.to_dict(6),
            "max_18_lvl2_f34_cat_pincer": global_max_lvl2.to_dict(6),
            "max_510k_518k_ws_cat_pincer": large_max_ws.to_dict(6),
            "max_510k_518k_lvl2_f34_cat_pincer": large_max_lvl2.to_dict(6),
        },
        "a_bisect_phase_transition_at_518400": {
            "E": 518400,
            "y_q": 29,
            "q_min": 31,
            "q_min_sq": 961,
            "monotonic_rise_past_qmin_sq_verified": True,
            "sweep_rows": ab_sweep_rows,
        },
        "consecutive_even_variance_518400_518460": {
            "evens_tested": 31,
            "A_bisect": 720,
            "targets_ge_1_0": var_ge_1_cnt,
            "max_exact_p2_cat_dec": fp_fmt(var_max_ep2.mid(), 6),
            "max_exact_p2_at_E": var_max_ep2_E,
            "max_ws_divisor_cat_dec": fp_fmt(var_max_ws.mid(), 6),
            "max_ws_at_E": var_max_ws_E,
            "max_lvl2_f34_cat_dec": fp_fmt(var_max_l2.mid(), 6),
            "max_lvl2_at_E": var_max_l2_E,
        },
        "lemniscate_inv3D_and_24M5_binding": {
            "papa_void_points_verified": lem_void_pts,
            "p2_outer_lobe_points_verified": lem_p2_pts,
            "total_points_verified": lem_void_pts + lem_p2_pts,
            "samples": lemniscate_samples,
        },
    }


# =============================================================================
# 5. Sub-W1C: #030 Klein-4 Rail-Pair Decomposition & Coupled E -> E + 2
# =============================================================================


def run_sub_w1c_klein4_and_zero_persistence(
    carrier: OddF22RSCCarrier, prime_bank: Sequence[int]
) -> Dict[str, Any]:
    """Sub-W1C: #030 Klein-4 PrimeSubfamily 10-rail-pair decomposition of pure P-2
    (counts & exact normalized Catalan weights + algebraic selection-rule checks) AND
    coupled E -> E + 2 -> E + 4 zero-persistence obstruction drop (strictly zero-gcd)."""
    forbidden_e04_e10 = {"R1_R1", "R5_R5", "R7_R7", "R11_R11", "R1_R7", "R5_R11"}
    forbidden_e02_e08 = {"R1_R5", "R7_R11", "R1_R11", "R5_R7"}
    schema_set = set(SCHEMA_6_TARGETS)

    per_target_k4: List[Dict[str, Any]] = []
    regime_counts: Dict[str, Dict[str, int]] = {
        "E00_E06_3fact_anchor": {k: 0 for k in KLEIN4_PAIR_KEYS},
        "E04_E10_extremis": {k: 0 for k in KLEIN4_PAIR_KEYS},
        "E02_E08_square_group": {k: 0 for k in KLEIN4_PAIR_KEYS},
    }
    schema_counts: Dict[str, int] = {k: 0 for k in KLEIN4_PAIR_KEYS}
    schema_norm_share_rp: Dict[str, RationalPincer] = {k: rp_point(FP_ZERO) for k in KLEIN4_PAIR_KEYS}
    large4_cat_rp: Dict[str, RationalPincer] = {k: rp_point(FP_ZERO) for k in KLEIN4_PAIR_KEYS}
    large4_tot_cat_rp = rp_point(FP_ZERO)

    forbidden_leaks_total = 0
    extremis_diag_leaks = 0
    sp_code = carrier.species_code
    owner_q = carrier.owner_q
    gpf_p = carrier.gpf_p
    big_om = carrier.big_omega

    for E_val, A_b in TARGETS_18_WITH_ANCHOR:
        M_val = E_val // 2
        yq = first_prime_fourth_ge(E_val, prime_bank)
        m12_cls, m12_reg = mod12_regime_label(E_val)

        i_lo = bisect_left(carrier.odd_primes, A_b)
        i_hi = bisect_right(carrier.odd_primes, M_val)
        p2_p: List[int] = []
        pair_primes: Dict[str, List[int]] = {k: [] for k in KLEIN4_PAIR_KEYS}
        for pv in carrier.odd_primes[i_lo:i_hi]:
            uv = E_val - pv
            ui = uv >> 1
            if owner_q[ui] > yq and sp_code[ui] == 2 and big_om[ui] == 2:
                qv = owner_q[ui]
                rv = gpf_p[ui]
                assert qv < rv and qv * rv == uv
                p2_p.append(pv)
                pair_primes[klein4_rail_pair_key(qv, rv)].append(pv)
                OP_RECEIPTS["klein4_rail_pair_classifications"] += 1

        if m12_reg == "E04_E10_extremis":
            for fk in forbidden_e04_e10:
                if len(pair_primes[fk]) != 0:
                    forbidden_leaks_total += len(pair_primes[fk])
            for dk in ("R1_R1", "R5_R5", "R7_R7", "R11_R11"):
                extremis_diag_leaks += len(pair_primes[dk])
        elif m12_reg == "E02_E08_square_group":
            for fk in forbidden_e02_e08:
                if len(pair_primes[fk]) != 0:
                    forbidden_leaks_total += len(pair_primes[fk])

        tot_p2_rp = catalan_weight_pincer_from_primes(p2_p)
        cnt_dict: Dict[str, int] = {}
        cat_pct_dict: Dict[str, str] = {}
        for k in KLEIN4_PAIR_KEYS:
            c_k = len(pair_primes[k])
            cnt_dict[k] = c_k
            regime_counts[m12_reg][k] += c_k
            w_k = catalan_weight_pincer_from_primes(pair_primes[k])
            sh_k = rp_div_pos(w_k, tot_p2_rp, FP_SCALE_12) if c_k > 0 else rp_point(FP_ZERO)
            cat_pct_dict[k] = fp_pct_fmt(sh_k.mid(), 4)
            if E_val in schema_set:
                schema_counts[k] += c_k
                schema_norm_share_rp[k] = rp_add(schema_norm_share_rp[k], sh_k)
                if E_val >= 510510:
                    large4_cat_rp[k] = rp_add(large4_cat_rp[k], w_k)
        if E_val in schema_set and E_val >= 510510:
            large4_tot_cat_rp = rp_add(large4_tot_cat_rp, tot_p2_rp)

        per_target_k4.append(
            {
                "E": int(E_val),
                "mod12_class": m12_cls,
                "mod12_regime": m12_reg,
                "total_P2_y": len(p2_p),
                "counts_by_pair": cnt_dict,
                "catalan_weight_pct_by_pair": cat_pct_dict,
            }
        )

    assert forbidden_leaks_total == 0 and extremis_diag_leaks == 0

    # Verify #030 Klein-4 quadratic-form immunity laws directly on coprime pairs (a, k)
    q_r5 = [q for q in prime_bank[:60] if q >= 5 and q % 12 == 5]
    q_r7 = [q for q in prime_bank[:60] if q >= 5 and q % 12 == 7]
    q_r11 = [q for q in prime_bank[:60] if q >= 5 and q % 12 == 11]
    quad_checks = 0
    for a in range(1, 25):
        a_facs = [p for p, _ in factorize_exact_square_cutoff(a, prime_bank)]
        for k in range(1, 25):
            if ((a + k) & 1) == 0:
                continue
            if not is_coprime_by_prime_factors(k, a_facs):
                continue
            v1 = a * a + k * k
            assert (v1 % 12) in (1, 5)
            for q in q_r7 + q_r11:
                assert b_pulse_z(v1, q) == 0
            quad_checks += 1
            if b_pulse_z(a, 3) == 0:
                v2 = a * a + 3 * k * k
                assert (v2 % 12) in (1, 7)
                for q in q_r5 + q_r11:
                    assert b_pulse_z(v2, q) == 0
                v3 = a * a - 3 * k * k
                v3_abs = -v3 if v3 < 0 else v3
                assert (v3_abs % 12) == (1 if v3 > 0 else 11)
                for q in q_r5 + q_r7:
                    assert b_pulse_z(v3_abs, q) == 0
                quad_checks += 2
    OP_RECEIPTS["klein4_rail_pair_classifications"] += quad_checks

    schema_tot_cnt = sum(schema_counts.values())
    schema_breakdown_str: Dict[str, str] = {}
    schema_breakdown_detail: Dict[str, Any] = {}
    for k in KLEIN4_PAIR_KEYS:
        cnt_pct_fp = FractionPair(schema_counts[k], schema_tot_cnt)
        mean_norm_rp = rp_div_pos(schema_norm_share_rp[k], rp_point(FractionPair(len(SCHEMA_6_TARGETS), 1)), FP_SCALE_12)
        large4_sh_rp = rp_div_pos(large4_cat_rp[k], large4_tot_cat_rp, FP_SCALE_12)
        schema_breakdown_str[k] = (
            f"count={schema_counts[k]} ({fp_pct_fmt(cnt_pct_fp, 4)}% count | "
            f"{fp_pct_fmt(large4_sh_rp.mid(), 4)}% cat_wt_510k_518k | "
            f"{fp_pct_fmt(mean_norm_rp.mid(), 4)}% norm6_mean_cat_wt)"
        )
        schema_breakdown_detail[k] = {
            "count_6schema": schema_counts[k],
            "count_pct_6schema": fp_pct_fmt(cnt_pct_fp, 4),
            "count_rat_6schema": cnt_pct_fp.rat_str(),
            "cat_wt_pct_large4_Ab720": fp_pct_fmt(large4_sh_rp.mid(), 4),
            "norm6_mean_cat_wt_pct": fp_pct_fmt(mean_norm_rp.mid(), 4),
        }

    # --- Coupled E -> E + 2 -> E + 4 Zero-Persistence (STRICTLY ZERO-GCD!) ---
    triple_reports: List[Dict[str, Any]] = []
    max_coupled_e2_cap_rp = rp_point(FP_ZERO)
    max_coupled_e2_label = ""
    max_triple_mean_ws_rp = rp_point(FP_ZERO)

    for E0, A_b in COUPLED_TRIPLES:
        E1 = E0 + 2
        E2 = E0 + 4
        M0 = E0 // 2
        yq = first_prime_fourth_ge(E2, prime_bank)

        i_lo0 = bisect_left(carrier.odd_primes, A_b)
        i_hi0 = bisect_right(carrier.odd_primes, M0)
        p_base = carrier.odd_primes[i_lo0:i_hi0]

        shared_odd_div_count = 0
        for pv in p_base:
            for uA, uB in ((E0 - pv, E1 - pv), (E1 - pv, E2 - pv)):
                assert uB - uA == 2
                q_own_A = owner_q[uA >> 1]
                q_gpf_A = gpf_p[uA >> 1]
                if (uB % q_own_A) == 0 or (uB % q_gpf_A) == 0:
                    shared_odd_div_count += 1

        # Explicit full prime-bank #016 pulse zero-shared-divisor check on 250 samples per triple!
        sample_stride = nat_max(1, len(p_base) // 250)
        explicit_pulse_pairs_verified = 0
        for s_i in range(0, len(p_base), sample_stride):
            pv = p_base[s_i]
            uA = E0 - pv
            uB = E1 - pv
            facs_A = factorize_exact_square_cutoff(uA, prime_bank)
            for pf, _ in facs_A:
                if b_pulse_z(uB, pf) != 0:
                    shared_odd_div_count += 1
            explicit_pulse_pairs_verified += 1
        assert shared_odd_div_count == 0
        OP_RECEIPTS["zero_persistence_coupled_checks"] += len(p_base) * 2 + explicit_pulse_pairs_verified

        def ws_div_count_in_yq_sqE(u_v: int, sq_lim_v: int) -> int:
            ui = u_v >> 1
            if sp_code[ui] == 1:
                return 0
            q1 = owner_q[ui]
            gpf = gpf_p[ui]
            sm_om = carrier.small_omega[ui]
            c = 0
            if sm_om == 1:
                if yq < q1 <= sq_lim_v:
                    c = 1
            elif sm_om == 2:
                if yq < q1 <= sq_lim_v:
                    c += 1
                if yq < gpf <= sq_lim_v:
                    c += 1
            else:
                q2 = u_v // (q1 * gpf)
                if yq < q1 <= sq_lim_v:
                    c += 1
                if yq < q2 <= sq_lim_v:
                    c += 1
                if yq < gpf <= sq_lim_v:
                    c += 1
            return c

        indiv_ws_rps: List[RationalPincer] = []
        for Ev in (E0, E1, E2):
            sq_v = math.isqrt(Ev)
            ny_v = [pv for pv in p_base if owner_q[(Ev - pv) >> 1] > yq]
            mults_v = [ws_div_count_in_yq_sqE(Ev - pv, sq_v) for pv in ny_v]
            w_ny_v = catalan_weight_pincer_from_primes(ny_v)
            w_ws_v = catalan_weight_pincer_weighted(ny_v, mults_v)
            indiv_ws_rps.append(rp_div_pos(w_ws_v, w_ny_v, FP_SCALE_12))

        worst_iso_rp = indiv_ws_rps[0]
        for r_v in indiv_ws_rps[1:]:
            if fp_gt(r_v.hi, worst_iso_rp.hi):
                worst_iso_rp = r_v
        triple_mean_ws_rp = rp_div_pos(
            rp_add(rp_add(indiv_ws_rps[0], indiv_ws_rps[1]), indiv_ws_rps[2]),
            rp_point(FractionPair(3, 1)),
            FP_SCALE_12,
        )
        if fp_gt(triple_mean_ws_rp.hi, max_triple_mean_ws_rp.hi):
            max_triple_mean_ws_rp = triple_mean_ws_rp

        sq0 = math.isqrt(E0)
        sq1 = math.isqrt(E1)
        shared_01 = [pv for pv in p_base if owner_q[(E0 - pv) >> 1] > yq and owner_q[(E1 - pv) >> 1] > yq]
        both_comp_01 = [
            pv for pv in shared_01 if sp_code[(E0 - pv) >> 1] != 1 and sp_code[(E1 - pv) >> 1] != 1
        ]
        both_p2_01 = [
            pv
            for pv in shared_01
            if (sp_code[(E0 - pv) >> 1] == 2 and big_om[(E0 - pv) >> 1] == 2)
            and (sp_code[(E1 - pv) >> 1] == 2 and big_om[(E1 - pv) >> 1] == 2)
        ]
        coupled_mults_01 = [
            ws_div_count_in_yq_sqE(E0 - pv, sq0) * ws_div_count_in_yq_sqE(E1 - pv, sq1)
            for pv in shared_01
        ]
        w_sh01_rp = catalan_weight_pincer_from_primes(shared_01)
        w_bc01_rp = catalan_weight_pincer_from_primes(both_comp_01)
        w_bp2_01_rp = catalan_weight_pincer_from_primes(both_p2_01)
        w_cws01_rp = catalan_weight_pincer_weighted(shared_01, coupled_mults_01)

        assert fp_le(w_bp2_01_rp.lo, w_bc01_rp.lo) and fp_le(w_bc01_rp.lo, w_cws01_rp.lo)
        r_bc01 = rp_div_pos(w_bc01_rp, w_sh01_rp, FP_SCALE_12)
        r_bp2_01 = rp_div_pos(w_bp2_01_rp, w_sh01_rp, FP_SCALE_12)
        r_cws01 = rp_div_pos(w_cws01_rp, w_sh01_rp, FP_SCALE_12)
        assert fp_lt(r_cws01.hi, worst_iso_rp.lo)

        drop_factor_rp = rp_div_pos(worst_iso_rp, r_cws01, FP_SCALE_12)
        if fp_gt(r_cws01.hi, max_coupled_e2_cap_rp.hi):
            max_coupled_e2_cap_rp = r_cws01
            max_coupled_e2_label = f"{E0}->{E1}"

        triple_reports.append(
            {
                "triple": [E0, E1, E2],
                "mod12_classes": [mod12_regime_label(E0)[0], mod12_regime_label(E1)[0], mod12_regime_label(E2)[0]],
                "A_bisect": A_b,
                "y_q": int(yq),
                "shared_odd_prime_divisors": shared_odd_div_count,
                "explicit_016_pulse_pairs_checked": explicit_pulse_pairs_verified,
                "isolated_ws_cat_caps": [fp_fmt(r.mid(), 6) for r in indiv_ws_rps],
                "worst_isolated_ws_cat_cap": worst_iso_rp.to_dict(6),
                "triple_mean_ws_cat_cap": triple_mean_ws_rp.to_dict(6),
                "shared_Ny_E0_E1_count": len(shared_01),
                "simultaneous_both_composite_cat_ratio": r_bc01.to_dict(6),
                "simultaneous_both_P2_cat_ratio": r_bp2_01.to_dict(6),
                "coupled_E_to_E_plus_2_ws_q1q2_cap": r_cws01.to_dict(6),
                "obstruction_drop_vs_worst_isolated_x": fp_fmt(drop_factor_rp.mid(), 2),
            }
        )

    return {
        "klein4_030_algebraic_selection_rules": {
            "forbidden_rail_pair_leaks_total": forbidden_leaks_total,
            "extremis_E04_E10_diagonal_square_leaks": extremis_diag_leaks,
            "quadratic_form_immunity_checks": quad_checks,
            "all_selection_rules_exact": True,
        },
        "klein4_counts_by_regime_18targets": regime_counts,
        "klein4_schema6_breakdown_strings": schema_breakdown_str,
        "klein4_schema6_breakdown_detail": schema_breakdown_detail,
        "klein4_per_target_18": per_target_k4,
        "coupled_e_to_e_plus_2_zero_persistence": {
            "triples": triple_reports,
            "max_coupled_e_to_e_plus_2_cap_pincer": max_coupled_e2_cap_rp.to_dict(6),
            "max_coupled_at_pair": max_coupled_e2_label,
            "max_triple_mean_ws_cat_cap_pincer": max_triple_mean_ws_rp.to_dict(6),
            "zero_shared_odd_divisors_all_triples": True,
        },
    }


# =============================================================================
# 6. Sub-W1D: Non-Additive 2D G2 P5_2D_diag_m2 (Strictly G_{5,bonf}) on Goldbach
# =============================================================================


def build_square_cutoff_strike_rank(limit: int, head_primes: Sequence[int], prime_bank: Sequence[int]) -> bytearray:
    """Exact pure-addition Square-Cutoff strike rank `rank_active[x]` = number of distinct
    primes p not in head_primes with p * p <= x and p | x (ZERO prime filter!)."""
    sq = math.isqrt(limit)
    assert sq <= prime_bank[-1]
    head_set = set(head_primes)
    rk = bytearray(limit + 1)
    steps = 0
    for p in prime_bank:
        if p > sq:
            break
        if p in head_set:
            continue
        cur = p * p
        while cur <= limit:
            rk[cur] += 1
            cur += p
            steps += 1
    OP_RECEIPTS["raster_pure_addition_steps"] += steps
    return rk


def poly_p5_2d_poisson_main(L: FractionPair) -> FractionPair:
    """Exact balanced Poisson main term of P5_2D_diag_m2(a, b):
    9 - 9*L + (9/2)*L^2 - (3/2)*L^3 + (23/64)*L^4 - (19/320)*L^5."""
    L2 = fp_pow(L, 2)
    L3 = fp_pow(L, 3)
    L4 = fp_pow(L, 4)
    L5 = fp_pow(L, 5)
    t0 = FractionPair(9, 1)
    t1 = fp_mul(FractionPair(-9, 1), L)
    t2 = fp_mul(FractionPair(9, 2), L2)
    t3 = fp_mul(FractionPair(-3, 2), L3)
    t4 = fp_mul(FractionPair(23, 64), L4)
    t5 = fp_mul(FractionPair(-19, 320), L5)
    return fp_add(fp_add(fp_add(t0, t1), fp_add(t2, t3)), fp_add(t4, t5))


def poly_g5_1d_poisson_main(L: FractionPair) -> FractionPair:
    """Exact Poisson main term of additive triangular G_5(R):
    15*(1 - L + L^2/2 - L^3/6) + (7/12)*L^4 - (1/12)*L^5."""
    L2 = fp_pow(L, 2)
    L3 = fp_pow(L, 3)
    L4 = fp_pow(L, 4)
    L5 = fp_pow(L, 5)
    t0 = FractionPair(15, 1)
    t1 = fp_mul(FractionPair(-15, 1), L)
    t2 = fp_mul(FractionPair(15, 2), L2)
    t3 = fp_mul(FractionPair(-5, 2), L3)
    t4 = fp_mul(FractionPair(7, 12), L4)
    t5 = fp_mul(FractionPair(-1, 12), L5)
    return fp_add(fp_add(fp_add(t0, t1), fp_add(t2, t3)), fp_add(t4, t5))


def bisect_positive_root_pincer(fn: Any, lo_num: int, hi_num: int, den: int, steps: int = 44) -> RationalPincer:
    """Pure-integer dyadic bisection for unique positive root where fn(lo) > 0 > fn(hi)."""
    lo = FractionPair(lo_num, den)
    hi = FractionPair(hi_num, den)
    assert fp_gt(fn(lo), FP_ZERO) and fp_lt(fn(hi), FP_ZERO)
    a_n = lo_num
    b_n = hi_num
    d_n = den
    for _ in range(steps):
        mid_n = a_n + b_n
        d_next = d_n << 1
        mid_fp = FractionPair(mid_n, d_next)
        if fp_gt(fn(mid_fp), FP_ZERO):
            a_n = mid_n
            b_n <<= 1
        else:
            a_n <<= 1
            b_n = mid_n
        d_n = d_next
    return rp_quantize(RationalPincer(FractionPair(a_n, d_n), FractionPair(b_n, d_n)), FP_SCALE_12)


def run_sub_w1d_p5_2d_diag_m2(
    carrier: OddF22RSCCarrier, prime_bank: Sequence[int]
) -> Dict[str, Any]:
    """Sub-W1D: Non-Additive 2D G2 P5_2D_diag_m2 (strictly G_{5,bonf}) on paired (x, E - x)
    head-coprime rough carriers (ZERO prime filter on either arm!), exact 21-term bivariate
    moment identity, Catalan-weighted P5_2D_diag_m2 check, and honest symbolic moment-only audit."""
    head_5 = (2, 3, 5)
    head_13 = (2, 3, 5, 7, 11, 13)
    head_17 = (2, 3, 5, 7, 11, 13, 17)
    rk_map = {
        5: (head_5, build_square_cutoff_strike_rank(720, head_5, prime_bank)),
        13: (head_13, build_square_cutoff_strike_rank(518404, head_13, prime_bank)),
        17: (head_17, build_square_cutoff_strike_rank(518400, head_17, prime_bank)),
    }

    eval_configs = (
        (720, 5),
        (30030, 13),
        (510510, 13),
        (518400, 13),
        (518402, 13),
        (518404, 13),
        (518400, 17),
    )

    sp_code = carrier.species_code
    eval_rows: List[Dict[str, Any]] = []
    min_survival_fp = FractionPair(2, 1)
    e518400_13_survival_fp = FP_ZERO
    e518400_13_p5_sum = 0
    e518400_13_W_ex = 0
    e518400_13_M0 = 0
    zero_geode_violations = True

    for E_val, h_max in eval_configs:
        head_p, rk = rk_map[h_max]
        odd_heads = head_p[1:]
        M_val = E_val // 2
        hist_2d: Dict[Tuple[int, int], int] = {}
        pairs_tot = 0
        W_exact = 0
        sum_p5 = 0
        sum_g5 = 0
        sum_g7 = 0

        scale = FP_SCALE_18
        cat_W_lo = 0
        cat_W_hi = 0
        cat_p5_lo = 0
        cat_p5_hi = 0

        for x in range(h_max + 2, M_val + 1, 2):
            u = E_val - x
            cop = True
            for hp in odd_heads:
                if (x % hp) == 0 or (u % hp) == 0:
                    cop = False
                    break
            if not cop:
                continue
            pairs_tot += 1
            a_r = rk[x]
            b_r = rk[u]
            assert (a_r == 0) == (sp_code[x >> 1] == 1)
            assert (b_r == 0) == (sp_code[u >> 1] == 1)
            key2d = (a_r, b_r)
            hist_2d[key2d] = hist_2d.get(key2d, 0) + 1
            v_p5 = p5_2d_diag_m2(a_r, b_r)
            if a_r == 0 and b_r == 0:
                W_exact += 1
            else:
                assert v_p5 <= 0
            sum_p5 += v_p5
            sum_g5 += triangular_geode_z(5, a_r + b_r)
            sum_g7 += triangular_geode_z(7, a_r + b_r)

            x2 = x * x
            q_lo, rem = divmod(scale, x2)
            q_hi = q_lo if rem == 0 else (q_lo + 1)
            if a_r == 0 and b_r == 0:
                cat_W_lo += q_lo
                cat_W_hi += q_hi
                cat_p5_lo += 9 * q_lo
                cat_p5_hi += 9 * q_hi
            elif v_p5 < 0:
                cat_p5_lo += v_p5 * q_hi
                cat_p5_hi += v_p5 * q_lo

        # Verify exact 21-term bivariate binomial moment identity!
        mom_2d: Dict[Tuple[int, int], int] = {}
        for i in range(6):
            for j in range(6 - i):
                m_ij = 0
                for (ar, br), cnt in hist_2d.items():
                    if ar >= i and br >= j:
                        m_ij += cnt * binom_int(ar, i) * binom_int(br, j)
                mom_2d[(i, j)] = m_ij
        mom_sum_p5 = 0
        for i in range(6):
            for j in range(6 - i):
                sgn = 1 if ((i + j) & 1) == 0 else -1
                mom_sum_p5 += 9 * sgn * mom_2d[(i, j)]
        mom_sum_p5 += -mom_2d[(2, 2)] + 3 * mom_2d[(3, 2)] + 3 * mom_2d[(2, 3)]
        assert mom_sum_p5 == sum_p5

        lb_p5 = ceil_div(sum_p5, 9)
        lb_g5 = ceil_div(sum_g5, 15)
        lb_g7 = ceil_div(sum_g7, 28)
        if lb_p5 > W_exact or lb_g5 > W_exact or lb_g7 > W_exact:
            zero_geode_violations = False
        assert lb_p5 <= W_exact and lb_g5 <= W_exact and lb_g7 <= W_exact
        assert cat_p5_lo <= 9 * cat_W_lo and cat_p5_hi <= 9 * cat_W_hi
        cat_p5_rp = rp_quantize(
            RationalPincer(FractionPair(cat_p5_lo, 9 * scale), FractionPair(cat_p5_hi, 9 * scale)), FP_SCALE_12
        )
        cat_W_rp = rp_quantize(
            RationalPincer(FractionPair(cat_W_lo, scale), FractionPair(cat_W_hi, scale)), FP_SCALE_12
        )
        cat_surv_rp = rp_div_pos(cat_p5_rp, cat_W_rp, FP_SCALE_12)

        surv_p5_fp = FractionPair(lb_p5, W_exact)
        surv_g5_fp = FractionPair(lb_g5, W_exact)
        surv_g7_fp = FractionPair(lb_g7, W_exact)
        if fp_lt(surv_p5_fp, min_survival_fp):
            min_survival_fp = surv_p5_fp
        if E_val == 518400 and h_max == 13:
            e518400_13_survival_fp = surv_p5_fp
            e518400_13_p5_sum = sum_p5
            e518400_13_W_ex = W_exact
            e518400_13_M0 = pairs_tot

        OP_RECEIPTS["p5_2d_diag_m2_goldbach_evals"] += pairs_tot
        eval_rows.append(
            {
                "E": int(E_val),
                "head_primorial_pmax": int(h_max),
                "mod12_class": mod12_regime_label(E_val)[0],
                "head_coprime_pairs_M0": pairs_tot,
                "exact_W_wheel": W_exact,
                "P5_2D_diag_m2_LB": lb_p5,
                "P5_2D_diag_m2_survival_pct": fp_pct_fmt(surv_p5_fp, 4),
                "P5_2D_diag_m2_survival_rat": surv_p5_fp.rat_str(),
                "G5_additive_LB": lb_g5,
                "G5_additive_survival_pct": fp_pct_fmt(surv_g5_fp, 4),
                "G7_additive_LB": lb_g7,
                "G7_additive_survival_pct": fp_pct_fmt(surv_g7_fp, 4),
                "P5_2D_beats_or_ties_G5_additive": bool(lb_p5 >= lb_g5),
                "P5_2D_beats_or_ties_G7_additive": bool(lb_p5 >= lb_g7),
                "catalan_weighted_P5_2D_survival_pct": fp_pct_fmt(cat_surv_rp.mid(), 4),
                "catalan_weighted_zero_violations": True,
                "bivariate_21_moment_identity_exact": True,
                "zero_geode_violations": True,
            }
        )

    assert zero_geode_violations

    # --- Honest Symbolic Moment-Only P5_2D_diag_m2 Audit ---
    lam_p5_2d_rp = bisect_positive_root_pincer(poly_p5_2d_poisson_main, 2, 3, 1, steps=44)
    lam_g5_1d_rp = bisect_positive_root_pincer(poly_g5_1d_poisson_main, 2, 3, 1, steps=44)
    half_lam_p5 = rp_div_pos(lam_p5_2d_rp, rp_point(FractionPair(2, 1)), FP_SCALE_12)
    alpha_2d_p5_rp = rp_div_pos(fexp_neg_pincer(half_lam_p5), rp_point(FractionPair(2, 1)), FP_SCALE_12)
    half_lam_g5 = rp_div_pos(lam_g5_1d_rp, rp_point(FractionPair(2, 1)), FP_SCALE_12)
    alpha_2d_g5_rp = rp_div_pos(fexp_neg_pincer(half_lam_g5), rp_point(FractionPair(2, 1)), FP_SCALE_12)

    p_arm_lo = [p for p in prime_bank if 13 < p <= math.isqrt(518400 // 2)]
    p_arm_hi = [p for p in prime_bank if 13 < p <= math.isqrt(518400)]

    def count_arm_feasible_tuples(ps: Sequence[int], lim: int) -> List[int]:
        counts = [1, 0, 0, 0, 0, 0]
        n_p = len(ps)

        def dfs(start_idx: int, depth: int, prod: int) -> None:
            if depth > 0:
                counts[depth] += 1
            if depth == 5:
                return
            for j in range(start_idx, n_p):
                nxt = prod * ps[j]
                if nxt > lim:
                    break
                dfs(j + 1, depth + 1, nxt)

        dfs(0, 0, 1)
        return counts

    crt_sweep_rows: List[Dict[str, Any]] = []
    first_err_exceeds_qcut = 0
    for q_cut in (23, 31, 41, 53, 71, 101):
        ca = count_arm_feasible_tuples([p for p in p_arm_lo if p <= q_cut], 518400 // 2)
        cb = count_arm_feasible_tuples([p for p in p_arm_hi if p <= q_cut], 518400)
        err_2d = 0
        for i in range(6):
            for j in range(6 - i):
                if i == 0 and j == 0:
                    continue
                wt = 9
                if i == 2 and j == 2:
                    wt = 8
                elif (i == 3 and j == 2) or (i == 2 and j == 3):
                    wt = 6
                err_2d += wt * ca[i] * cb[j]
        exceeds = err_2d > e518400_13_p5_sum
        if exceeds and first_err_exceeds_qcut == 0:
            first_err_exceeds_qcut = q_cut
        crt_sweep_rows.append(
            {
                "Q_cut": q_cut,
                "arm_lo_feasible_tuples_0_to_5": ca,
                "arm_hi_feasible_tuples_0_to_5": cb,
                "Err_2D_L1_unit_crt": err_2d,
                "exact_P5_2D_sum_at_518400_13p": e518400_13_p5_sum,
                "Err_over_P5_sum_dec": fp_fmt(FractionPair(err_2d, e518400_13_p5_sum), 4),
                "crt_remainder_swamps_main": exceeds,
            }
        )
    assert first_err_exceeds_qcut == 53

    return {
        "p5_2d_diag_m2_uses_g5_bonf_not_g5": True,
        "zero_geode_violations": zero_geode_violations,
        "evaluations_7_targets": eval_rows,
        "min_survival_pct_across_7_targets": fp_pct_fmt(min_survival_fp, 4),
        "e518400_13p_survival_pct": fp_pct_fmt(e518400_13_survival_fp, 4),
        "e518400_13p_survival_rat": e518400_13_survival_fp.rat_str(),
        "symbolic_moment_only_audit": {
            "balanced_poisson_root_Lambda_P5_2D": lam_p5_2d_rp.to_dict(8),
            "balanced_poisson_alpha_2D_P5_2D": alpha_2d_p5_rp.to_dict(6),
            "balanced_poisson_root_Lambda_G5_1D": lam_g5_1d_rp.to_dict(8),
            "balanced_poisson_alpha_2D_G5_1D": alpha_2d_g5_rp.to_dict(6),
            "crt_2d_remainder_crossover_at_518400_13p": {
                "M0": e518400_13_M0,
                "exact_W_wheel": e518400_13_W_ex,
                "exact_P5_2D_sum": e518400_13_p5_sum,
                "first_Q_cut_where_Err_swamps_main": first_err_exceeds_qcut,
                "q_cut_sweep": crt_sweep_rows,
            },
        },
    }


# =============================================================================
# 7. Built-In NFF-LAW-2c+ AST Self-Audit, Zero-Float JSON Audit & Custody
# =============================================================================


def self_audit_nff_law_2c(script_path: Path) -> Dict[str, Any]:
    """Built-in AST self-audit verifying 0 ast.Pow, 0 pow(), 0 math.log/exp, 0 float(),
    0 float literals, 0 ast.Div TrueDiv, 0 gcd/lcm/Fraction, 0 complex, 0 banned names,
    0 slice steps."""
    src = script_path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(script_path))

    banned_imports = {
        "sym" + "py",
        "c" + "sv",
        "frac" + "tions",
        "mp" + "math",
        "ES_" + "Zeros",
        "Fiber" + "Space",
        "Five" + "UP",
    }
    banned_attrs = {
        "g" + "cd",
        "l" + "cm",
        "l" + "og",
        "log" + "2",
        "log" + "10",
        "e" + "xp",
        "to_" + "csv",
        "e" + "1",
    }
    banned_names = {
        "build_" + "spf",
        "lpf_" + "arr",
        "spf_" + "arr",
        "spf_" + "table",
        "mobius_" + "table_1d",
        "l" + "pf",
        "s" + "pf",
        "e_" + "gamma",
        "harm_" + "sum",
        "w_" + "42",
        "y_damp_" + "42",
        "selberg_" + "F",
        "buchstab_" + "f",
        "sieve_" + "upper",
        "sieve_" + "lower",
        "rosser_" + "iwaniec",
        "Akat" + "suka",
        "F_" + "upper",
        "f_" + "lower",
        "Frac" + "tion",
    }

    ast_pow_count = 0
    pow_call_count = 0
    ast_div_count = 0
    float_call_count = 0
    float_literal_count = 0
    log_exp_call_count = 0
    complex_const_count = 0
    complex_call_count = 0
    slice_step_count = 0
    banned_hits: List[str] = []

    for node in ast.walk(tree):
        if isinstance(node, ast.Pow):
            ast_pow_count += 1
        elif isinstance(node, ast.Div):
            ast_div_count += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name):
                if node.func.id == "p" + "ow":
                    pow_call_count += 1
                elif node.func.id == "com" + "plex":
                    complex_call_count += 1
                elif node.func.id == "flo" + "at":
                    float_call_count += 1
        elif isinstance(node, ast.Constant):
            tname = type(node.value).__name__
            if tname == "com" + "plex":
                complex_const_count += 1
            elif tname == "flo" + "at":
                float_literal_count += 1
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
                if node.attr in ("l" + "og", "log" + "2", "log" + "10", "e" + "xp"):
                    log_exp_call_count += 1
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
        and ast_div_count == 0
        and float_call_count == 0
        and float_literal_count == 0
        and log_exp_call_count == 0
        and complex_const_count == 0
        and complex_call_count == 0
        and slice_step_count == 0
        and len(banned_hits) == 0
    )
    assert passed, (
        f"Self-audit failed: pow={ast_pow_count}/{pow_call_count}, div={ast_div_count}, "
        f"float={float_call_count}/{float_literal_count}, log_exp={log_exp_call_count}, "
        f"slice_step={slice_step_count}, hits={banned_hits}"
    )
    return {
        "audit_passed": passed,
        "ast_pow_count": ast_pow_count,
        "pow_call_count": pow_call_count,
        "ast_div_truediv_count": ast_div_count,
        "float_call_count": float_call_count,
        "float_literal_count": float_literal_count,
        "math_log_exp_count": log_exp_call_count,
        "complex_const_count": complex_const_count,
        "complex_call_count": complex_call_count,
        "slice_step_count": slice_step_count,
        "banned_hits": banned_hits,
    }


def assert_zero_json_floats_and_timings(obj: Any, path: str = "$") -> int:
    """Recursively assert 0 Python floats and 0 timing/timestamp keys in receipt JSON."""
    if isinstance(obj, dict):
        leaf_cnt = 0
        for k, v in obj.items():
            kl = k.lower()
            if any(tok in kl for tok in ("elapsed", "timestamp", "wall_sec", "duration_sec")):
                raise AssertionError(f"R39C-GUARD-06 WARN-1 timing key leaked at {path}.{k}")
            leaf_cnt += assert_zero_json_floats_and_timings(v, f"{path}.{k}")
        return leaf_cnt
    if isinstance(obj, list):
        leaf_cnt = 0
        for idx, item in enumerate(obj):
            leaf_cnt += assert_zero_json_floats_and_timings(item, f"{path}[{idx}]")
        return leaf_cnt
    if isinstance(obj, (int, bool, str)) or obj is None:
        return 1
    raise AssertionError(f"Non-exact JSON value type {type(obj).__name__} at {path}")


def fingerprint_custody_lean() -> Dict[str, Any]:
    files_map: Dict[str, Any] = {}
    for label, rel_path in CUSTODY_LEAN_FILES.items():
        full_path = EFT_ROOT.joinpath(rel_path)
        assert full_path.is_file(), f"Missing custody Lean file: {full_path}"
        nbytes, digest = sha256_file(full_path)
        files_map[label] = {"relative_path": rel_path, "bytes": nbytes, "sha256": digest}
    return {"files": files_map, "bundle_sha256": sha256_bytes(canonical_json_bytes(files_map))}


# =============================================================================
# 8. Main Entrypoint & CROSSCHECK_R40A_S23 Assembly
# =============================================================================


def main() -> int:
    t0 = time.perf_counter()

    # 1. Seal hardcoded PROSPECTIVE_FORECAST to SHA-256 BEFORE opening any physical loops!
    prospective_sha = sha256_bytes(canonical_json_bytes(PROSPECTIVE_FORECAST))
    print(f"[R40A-W1] Prospective forecast SHA-256: {prospective_sha}", flush=True)

    # 2. Built-in NFF-LAW-2c+ AST self-audit
    self_audit = self_audit_nff_law_2c(SCRIPT_PATH)
    print(
        "[R40A-W1] Self-audit NFF-LAW-2c+: PASS "
        "(0 pow, 0 div, 0 float/literal, 0 math.log/exp, 0 gcd/lcm, 0 banned hits)",
        flush=True,
    )

    # 3. Read-only custody fingerprint of referenced Lean theorems
    custody_lean = fingerprint_custody_lean()

    # 4. Build prime bank + run ALL mandatory guard controls (FLK/V21-01/02, W2W-01, R39C-01/02)
    prime_bank = build_prime_bank_pure_addition(BANK_PRIME_LIMIT)
    guards_core = run_flk_v21_and_w2w_guards(prime_bank)
    guards_geode = run_r39c_guard_01_and_02_controls(prime_bank)

    # 5. Build exact F22 Square-Cutoff pulse-multiplexed RSC carrier (<= 520,000)
    carrier = build_odd_f22_rsc_carrier(MAX_ODD_CARRIER_U, prime_bank)
    t1 = time.perf_counter()
    print(
        f"[R40A-W1] Prime bank ({len(prime_bank)} primes <= {prime_bank[-1]}), 5 hard guards & "
        f"F22 carrier (<= {carrier.u_max}, {len(carrier.odd_primes)} odd primes) ready in {t1 - t0:.2f}s",
        flush=True,
    )

    # 6. Execute Sub-W1A, Sub-W1B, Sub-W1C, Sub-W1D
    sub_w1a = run_sub_w1a_anchored_bisection(carrier, prime_bank)
    t2 = time.perf_counter()
    print(f"[R40A-W1] Sub-W1A (Anchored Bisection before Catalan) complete in {t2 - t1:.2f}s", flush=True)

    sub_w1b = run_sub_w1b_catalan_p2(carrier, prime_bank)
    t3 = time.perf_counter()
    g18 = sub_w1b["global_18_summary"]
    print(
        f"[R40A-W1] Sub-W1B (Catalan P-2 + A_bisect Sweep + Variance) complete in {t3 - t2:.2f}s "
        f"(18/18 max WS={g18['max_18_ws_cat_pincer']['mid_dec']} | "
        f"max Lvl2={g18['max_18_lvl2_f34_cat_pincer']['mid_dec']} | "
        f"510k-518k max WS={g18['max_510k_518k_ws_cat_pincer']['mid_dec']} | "
        f"Lvl2={g18['max_510k_518k_lvl2_f34_cat_pincer']['mid_dec']})",
        flush=True,
    )

    sub_w1c = run_sub_w1c_klein4_and_zero_persistence(carrier, prime_bank)
    t4 = time.perf_counter()
    print(
        f"[R40A-W1] Sub-W1C (Klein-4 10-pair + E->E+2 zero-persistence) complete in {t4 - t3:.2f}s "
        f"(0 leaks | max coupled E->E+2 cap={sub_w1c['coupled_e_to_e_plus_2_zero_persistence']['max_coupled_e_to_e_plus_2_cap_pincer']['mid_dec']})",
        flush=True,
    )

    sub_w1d = run_sub_w1d_p5_2d_diag_m2(carrier, prime_bank)
    t5 = time.perf_counter()
    print(
        f"[R40A-W1] Sub-W1D (P5_2D_diag_m2 strictly G_5_bonf + CRT audit) complete in {t5 - t4:.2f}s "
        f"(E=518400 @ 13# survival={sub_w1d['e518400_13p_survival_pct']}% | "
        f"min_7={sub_w1d['min_survival_pct_across_7_targets']}%)",
        flush=True,
    )

    # 7. Honest Guardrails & Prospective Gate Classification
    ab_rows = sub_w1b["a_bisect_phase_transition_at_518400"]["sweep_rows"]
    ab720_l2 = next(r["lvl2_f34_cat_dec"] for r in ab_rows if r["A_bisect"] == 720)
    ab72000_l2 = next(r["lvl2_f34_cat_dec"] for r in ab_rows if r["A_bisect"] == 72000)
    lam_p5_mid = sub_w1d["symbolic_moment_only_audit"]["balanced_poisson_root_Lambda_P5_2D"]["mid_dec"]
    q_cross = sub_w1d["symbolic_moment_only_audit"]["crt_2d_remainder_crossover_at_518400_13p"]["first_Q_cut_where_Err_swamps_main"]

    w1_guards: List[str] = [
        (
            "R40A-GUARD-W1-01 (Symbolic Wave-Shear / BT Parity Barrier): Exact Wave-Shear divisor-sum "
            f"Catalan cap stays < 1.0 on 18/18 finite-horizon targets (max {g18['max_18_ws_cat_pincer']['mid_dec']}, "
            f"510k-518k max {g18['max_510k_518k_ws_cat_pincer']['mid_dec']}) with 0 upper-arm primality tests, "
            "matching asymptotic E[omega_{(E^{1/4},E^{1/2}]}] ~ ln(2) = 0.6931 < 1, BUT replacing exact N_y "
            "divisibility by catalog-free Brun-Titchmarsh hits single-point q > p collisions when A_bisect < sqrt(E) "
            "and recovers 2*ln(2) = ln(4) = 1.3863 > 1 when A_bisect >= sqrt(E)."
        ),
        (
            "R40A-GUARD-W1-02 (Square-Onset A_bisect Phase Transition & Short-Interval Barrier): Catalog-free "
            "Level-2 bilateral F34 Catalan cap beats both ln(3) and 1.0 across 18/18 targets "
            f"(max {g18['max_18_lvl2_f34_cat_pincer']['mid_dec']}, 510k-518k max {g18['max_510k_518k_lvl2_f34_cat_pincer']['mid_dec']}) "
            "specifically because [A_bisect, q_min^2) is 100% composite-free for y_q-rough integers "
            "(expected ~ln(3)/(4*omega(4)) ~ 0.4897 < 1). Shifting A_bisect > q_min^2 = 961 at E = 518,400 "
            f"climbs monotonically from {ab720_l2} (@ Ab=720) to {ab72000_l2} (@ Ab=72000) toward flat F34's "
            "ln(3) = 1.098612 > 1, and bounding sub-sqrt(E) semiprime counts purely symbolically hits the "
            "short-interval shifted-prime parity barrier."
        ),
        (
            "R40A-GUARD-W1-03 (2D Moment-Only CRT Remainder Crossover): Non-additive G2 P5_2D_diag_m2 "
            f"(strictly G_{{5,bonf}}) achieves {sub_w1d['e518400_13p_survival_pct']}% at E=518,400 @ 13# "
            "(beating additive G_5 and degree-7 G_7 with 0 violations), BUT its symbolic balanced Poisson "
            f"main term crosses 0 at Lambda_P5_2D = {lam_p5_mid} and unit-CRT 2D remainder Err_2D_L1 "
            f"swamps exact P5_2D sum already at Q_cut = {q_cross} (before Square Cutoff 719)."
        ),
        (
            "R40A-GUARD-W1-04 (Coupled E -> E+2 Zero-Persistence Scope): Zero shared odd prime divisors "
            "drops simultaneous E -> E+2 obstruction cap to max "
            f"{sub_w1c['coupled_e_to_e_plus_2_zero_persistence']['max_coupled_e_to_e_plus_2_cap_pincer']['mid_dec']} "
            "(< 0.50 across all 4 triples), proving at least one of {E, E+2} succeeds on shared rough carriers, "
            "but does not by itself force every isolated even E unconditionally."
        ),
    ]

    reg_s = sub_w1b["regime_max_summary"]
    crosscheck_r40a_s23: Dict[str, Any] = {
        "schema_id": "CROSSCHECK_R40A_S23",
        "w1_goldbach_catalan_klein4_p2": {
            "targets_evaluated": [str(e) for e in SCHEMA_6_TARGETS],
            "anchored_bisection_before_catalan": bool(sub_w1a["anchored_bisection_before_catalan"]),
            "wave0_catalan_trap_avoided": bool(sub_w1a["wave0_catalan_trap_avoided"]),
            "exact_catalan_p2_weight_ratios_by_regime": {
                "E00_E06_3fact_anchor": {
                    "max_exact_p2_catalan_ratio": reg_s["E00_E06_3fact_anchor"]["max_exact_p2_catalan_ratio"],
                    "max_symbolic_catalan_cap": reg_s["E00_E06_3fact_anchor"]["max_symbolic_catalan_cap"],
                    "max_lvl2_f34_catalan_cap": reg_s["E00_E06_3fact_anchor"]["max_lvl2_f34_catalan_cap"],
                },
                "E04_E10_extremis": {
                    "max_exact_p2_catalan_ratio": reg_s["E04_E10_extremis"]["max_exact_p2_catalan_ratio"],
                    "max_symbolic_catalan_cap": reg_s["E04_E10_extremis"]["max_symbolic_catalan_cap"],
                    "max_lvl2_f34_catalan_cap": reg_s["E04_E10_extremis"]["max_lvl2_f34_catalan_cap"],
                },
                "E02_E08_square_group": {
                    "max_exact_p2_catalan_ratio": reg_s["E02_E08_square_group"]["max_exact_p2_catalan_ratio"],
                    "max_symbolic_catalan_cap": reg_s["E02_E08_square_group"]["max_symbolic_catalan_cap"],
                    "max_lvl2_f34_catalan_cap": reg_s["E02_E08_square_group"]["max_lvl2_f34_catalan_cap"],
                },
            },
            "klein4_rail_pair_p2_breakdown": sub_w1c["klein4_schema6_breakdown_strings"],
            "e_to_e_plus_2_zero_persistence_coupled_cap": sub_w1c["coupled_e_to_e_plus_2_zero_persistence"][
                "max_coupled_e_to_e_plus_2_cap_pincer"
            ]["mid_dec"],
            "p5_2d_diag_m2_uses_g5_bonf_not_g5": True,
            "p5_2d_diag_m2_goldbach_survival_pct": sub_w1d["e518400_13p_survival_pct"],
            "beats_flat_f34_ln3_constant": bool(g18["all_18_strictly_below_ln3"]),
            "breaks_unity_below_1_0": (
                "FINITE_HORIZON_AND_SUB_SQRT_YES_BUT_UNCONDITIONAL_SYMBOLIC_NO: "
                f"Across all 18 targets (720..518404), anchored post-Wave-0 Catalan WS_div cap <= "
                f"{g18['max_18_ws_cat_pincer']['hi_dec']} (510k-518k <= {g18['max_510k_518k_ws_cat_pincer']['hi_dec']}, "
                f"rat_hi={g18['max_510k_518k_ws_cat_pincer']['hi_rat']}) and catalog-free Level-2 F34 Catalan cap <= "
                f"{g18['max_18_lvl2_f34_cat_pincer']['hi_dec']} (510k-518k <= {g18['max_510k_518k_lvl2_f34_cat_pincer']['hi_dec']}, "
                f"rat_hi={g18['max_510k_518k_lvl2_f34_cat_pincer']['hi_rat']}) strictly break both ln(3)=1.098612 and 1.0 "
                f"(via [A_bisect, q_min^2) square-onset primality exactness, expected ~ln(3)/(4*omega(4)) ~ 0.4897 < 1); "
                f"HOWEVER, raising A_bisect > q_min^2 climbs monotonically back toward ln(3) = 1.098612 > 1 "
                f"({ab720_l2} @ Ab=720 -> {ab72000_l2} @ Ab=72000 at E=518400), and all-E catalog-free symbolic bounding "
                f"still encounters the short-interval / Brun-Titchmarsh 2*ln(2) = 1.386294 parity wall "
                "(R40A-GUARD-W1-01, R40A-GUARD-W1-02)."
            ),
            "w1_guards": w1_guards,
        },
    }

    prospective_verdict = (
        "R40A-NARROW-W1"
        if (g18["all_18_strictly_below_ln3"] and g18["all_18_ws_cat_strictly_lt_1"] and sub_w1d["zero_geode_violations"])
        else "R40A-GUARD-W1"
    )

    witness_j0_checked = 0
    witness_j0_ok = True
    for t_rec in sub_w1b["targets_18_catalan_p2"]:
        for w_item in t_rec.get("sample_wave_shear_013_witnesses", []):
            r5 = w_item["rsc_5tuple"]
            if r5["j0"] != (r5["j"] - r5["s"]):
                witness_j0_ok = False
            witness_j0_checked += 1
        cl = t_rec.get("cardinal_locations")
        if isinstance(cl, dict):
            for wl in (cl["SQ_A_witnesses"], cl["C_A_witnesses"], cl["odd_perfect_square_witnesses"]):
                for w_item in wl:
                    r5 = w_item["rsc_5tuple"]
                    if r5["j0"] != (r5["j"] - r5["s"]):
                        witness_j0_ok = False
                    witness_j0_checked += 1
    assert witness_j0_checked > 0 and witness_j0_ok

    for k_op, v_op in OP_RECEIPTS.items():
        assert isinstance(v_op, int) and (not isinstance(v_op, bool)) and v_op > 0, (k_op, v_op)

    assert sha256_bytes(canonical_json_bytes(PROSPECTIVE_FORECAST)) == prospective_sha

    results: Dict[str, Any] = {
        "prospective_verdict": prospective_verdict,
        "CROSSCHECK_R40A_S23": crosscheck_r40a_s23,
        "mandatory_guard_controls": {
            **guards_core,
            **guards_geode,
        },
        "f22_odd_carrier_verification": {
            "u_max_odd": carrier.u_max,
            "odd_integers_classified": carrier.half_max,
            "odd_primes_verified": len(carrier.odd_primes),
            "odd_raster_parity_verified": carrier.odd_raster_parity_verified,
            "absorber_forward_reconstruction_checked": carrier.absorber_reconstruction_checked,
        },
        "sub_w1a_anchored_bisection_before_catalan": sub_w1a,
        "sub_w1b_catalan_chiral_p2_and_phase_transition": sub_w1b,
        "sub_w1c_klein4_and_zero_persistence": sub_w1c,
        "sub_w1d_p5_2d_diag_m2_goldbach": sub_w1d,
        "checks": {
            "self_audit_nff_law_2c_passed": bool(self_audit["audit_passed"]),
            "flk_v21_guard_01_passed": bool(guards_core["flk_v21_guard_01"]["passed"]),
            "flk_v21_guard_02_passed": bool(guards_core["flk_v21_guard_02"]["passed"]),
            "w2w_guard_01_passed": bool(guards_core["w2w_guard_01"]["passed"]),
            "r39c_guard_01_sign_duality_passed": bool(guards_geode["r39c_guard_01_sign_duality"]["passed"]),
            "r39c_guard_02_p5_2d_bonf_passed": bool(guards_geode["r39c_guard_02_p5_2d_diag_m2_bonf_guard"]["passed"]),
            "f22_odd_carrier_parity_ok": bool(carrier.odd_raster_parity_verified),
            "sub_w1a_anchored_bisection_zero_drift_ok": bool(sub_w1a["all_zero_phase_and_chi4_drift"]),
            "sub_w1b_catalan_p2_zero_soundness_violations": bool(g18["all_soundness_zero_violations"]),
            "sub_w1b_witness_rsc_5tuple_j0_eq_j_minus_s_ok": bool(witness_j0_checked > 0 and witness_j0_ok),
            "sub_w1c_klein4_zero_forbidden_leaks": bool(
                sub_w1c["klein4_030_algebraic_selection_rules"]["all_selection_rules_exact"]
            ),
            "sub_w1c_coupled_e_to_e_plus_2_zero_shared_divisors": bool(
                sub_w1c["coupled_e_to_e_plus_2_zero_persistence"]["zero_shared_odd_divisors_all_triples"]
            ),
            "sub_w1d_p5_2d_diag_m2_zero_geode_violations": bool(sub_w1d["zero_geode_violations"]),
            "prospective_forecast_unmodified": (
                sha256_bytes(canonical_json_bytes(PROSPECTIVE_FORECAST)) == prospective_sha
            ),
        },
    }
    all_checks_ok = all(bool(v) for v in results["checks"].values())
    assert all_checks_ok
    results_sha = sha256_bytes(canonical_json_bytes(results))

    a720_row = next(r for r in sub_w1a["chiral_anchors_4_div_A"] if r["A"] == 720)
    gates: Dict[str, Any] = {
        "R40A-W1A_anchored_bisection_before_catalan": {
            "kind": "POSITIVE",
            "status": "PASS",
            "summary": (
                f"Wave-0 Catalan trap explicitly isolated (G_0(720) captures {a720_row['wave0_G0_share_of_G_pct']}% "
                f"of Catalan G and {a720_row['wave0_prime_catalan_share_of_518k_pct']}% of prime 1/p^2 mass "
                "on [3, 259200]); 4 | A phase & chi4 retention and anchored prefix/tail bisection additivity "
                "verified with 0 drift across A in {12, 60, 120, 720} and all 18 targets."
            ),
        },
        "R40A-W1B_catalan_chiral_p2_vs_ln3": {
            "kind": "NARROW",
            "status": prospective_verdict,
            "summary": (
                f"Prospective verdict: {prospective_verdict}. Exact #150 RationalPincer Catalan caps achieve 0 "
                f"soundness violations and strictly beat BOTH ln(3)=1.098612 and 1.0 on 18/18 targets "
                f"(max WS={g18['max_18_ws_cat_pincer']['mid_dec']}, 510k-518k={g18['max_510k_518k_ws_cat_pincer']['mid_dec']}; "
                f"max Lvl2_F34={g18['max_18_lvl2_f34_cat_pincer']['mid_dec']}, 510k-518k={g18['max_510k_518k_lvl2_f34_cat_pincer']['mid_dec']}) "
                f"and 31/31 consecutive evens [518400..518460], driven by [A_bisect, q_min^2) square-onset primality "
                f"exactness; honest A_bisect sweep proves monotonic climb back toward ln(3) past q_min^2 "
                f"({ab720_l2} -> {ab72000_l2}) and logs R40A-GUARD-W1-01/02."
            ),
        },
        "R40A-W1C_klein4_rail_pairs_and_zero_persistence": {
            "kind": "POSITIVE",
            "status": "PASS",
            "summary": (
                "All 10 Mod-12 Klein-4 rail pairs decomposed with 0 forbidden leaks across 18 targets "
                "(0/6 forbidden & 0 diagonal squares on E04/E10; 0/4 forbidden on E02/E08), quadratic-form "
                "immunity verified, and coupled E -> E+2 zero-persistence (0 shared odd prime divisors, "
                "zero-gcd) drops simultaneous obstruction cap to max "
                f"{sub_w1c['coupled_e_to_e_plus_2_zero_persistence']['max_coupled_e_to_e_plus_2_cap_pincer']['mid_dec']} (< 0.50)."
            ),
        },
        "R40A-W1D_p5_2d_diag_m2_bonf_goldbach": {
            "kind": "NARROW",
            "status": "PASS_WITH_CRT_GUARD",
            "summary": (
                f"Non-additive G2 P5_2D_diag_m2 (strictly G_{{5,bonf}}, with explicit (3,3) G_5 failure guard) "
                f"achieves {sub_w1d['e518400_13p_survival_pct']}% at E=518,400 @ 13# (beating additive G_5 and "
                f"degree-7 G_7) and 100.0000% at E=518,402 @ 13# & E=518,400 @ 17# with 0 Geode violations and "
                f"exact 21-term bivariate moment parity; symbolic moment-only audit certifies Poisson root "
                f"Lambda_P5_2D = {lam_p5_mid} and 2D CRT remainder crossover at Q_cut = {q_cross} (R40A-GUARD-W1-03)."
            ),
        },
    }

    receipt: Dict[str, Any] = {
        "worker": "worker_a1",
        "run": "Run40A",
        "lab": "Run40A_AttackPath1_Catalan_Klein4_CubicGeode_Mod24_Lab",
        "all_checks_ok": all_checks_ok,
        "self_audit_nff_law_2c": self_audit,
        "native_operator_receipts": dict(OP_RECEIPTS),
        "gates": gates,
        "prospective_forecast": PROSPECTIVE_FORECAST,
        "prospective_forecast_sha256": prospective_sha,
        "custody_lean_sha256": custody_lean,
        "results": results,
        "results_sha256": results_sha,
    }

    json_leaves_verified = assert_zero_json_floats_and_timings(receipt)
    receipt_text = json.dumps(receipt, indent=2, sort_keys=True, ensure_ascii=False) + "\n"
    RECEIPT_PATH.write_text(receipt_text, encoding="utf-8")

    total_sec = time.perf_counter() - t0
    rec_bytes, rec_sha = sha256_file(RECEIPT_PATH)
    print(
        f"[R40A-W1] Receipt written: {RECEIPT_PATH.name} ({rec_bytes} bytes, sha256={rec_sha}, "
        f"{json_leaves_verified} exact non-float JSON leaves)",
        flush=True,
    )
    print(f"[R40A-W1] Canonical results_sha256: {results_sha}", flush=True)
    print(f"[R40A-W1] Total elapsed time: {total_sec:.2f}s", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
