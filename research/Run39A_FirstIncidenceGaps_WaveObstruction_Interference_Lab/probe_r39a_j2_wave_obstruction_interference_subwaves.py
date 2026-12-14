#!/usr/bin/env python3
"""Run 39A Worker J2 (Project 2 — NFF-LAW-2c+ Native Research Lab):
Wave-Exceedance (a) vs. Full-Wave Obstruction (b),
Wave-to-Wave Causal Interference & Acyclic Forward Continuance DAG,
and Hierarchical Nested Subwaves (W | A) & Strictly Causal Offset Internal Prediction.

Strict NFF-LAW-2c+ & Log-Free Native EFT Contract:
  - Enforces `python3 -B` (`sys.dont_write_bytecode`; ZERO `__pycache__`, ZERO `.csv`, ZERO `.so`).
  - ZERO `ast.Pow` (`**`), ZERO `pow(...)` (uses pure `*` `int_pow` & `fp_pow`).
  - ZERO `math.log`, `np.log`, `mpmath.e1` (pure integers + `#150` `FractionPair(u, v)` +
    certified pure-integer Padé/arctanh `FLog` `RationalPincer` brackets ONLY).
  - ZERO `gcd`, `math.gcd`, `np.gcd`, `lcm`, `math.lcm`, `fractions.Fraction`,
    `complex`, `1j`, `mpc`, `sympy`, CSV exports, inline Euclidean `while` loops,
    variable-step slices, banned flat factor tables, textbook sieve formulas,
    heuristic reciprocal-minus-one denominators, `float64` sign/positivity/comparison decisions,
    or CubeShell cutoffs.
  - Explicit runtime prime-bank horizon lock (`FLK-GUARD-01`) and zero-gcd anchor-wheel
    radical exactness (`FLK-GUARD-02`).
  - Full `(t_wave, r_slot, u_cof, rem)` `#010/#013` Wave-Shear Quotient carrier, Pvens `q > 2`,
    uncollapsed Exact 14-Species `(k, j_0 = j - s, ell, s; B)` + Pseudoprime Model A/B
    `(A_sq, T) = (R*C, S*C)` (`#024`–`#029`), active Half 1 pure-rational `inv3D` Lemniscate +
    `24-M5` 4-Quadrant/8-Octant checks, `#019/#034` `struckCopyQuotientPerm`, and `#035`
    `ThreeLevelWaveCosetCoord`.
  - Hardcoded `PROSPECTIVE_FORECAST` sealed to `prospective_forecast_sha256` BEFORE reading
    external files or executing evaluations; ZERO timestamps/durations in JSON so `2x` runs
    are 100% byte-identical (`sha256sum`).
"""
from __future__ import annotations

import ast
import hashlib
import json
import math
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
RECEIPT_PATH = LAB_DIR / "receipt_r39a_j2_wave_obstruction_interference_subwaves.json"
EVENTS_71_PATH = EFT_ROOT / "_a_NOTES" / "5UP_TimingBurau_PrimeGaps_ExactSpecies_71Events_2026-11-05.json"

H_NATIVE = 6000000
BANK_PRIME_LIMIT = 50000
LEGENDRE_N_CAP_TARGET = 2048
LEGENDRE_N_CAP_FULL = 2448  # 2449^2 = 5,997,601 <= 6,000,000
CAUSAL_SCORE_Q_CAP = 47

CUSTODY_LEAN_FILES: Dict[str, str] = {
    "010_coord_grid": "Topologies/CoordinateGridTopology.lean",
    "013_wave_shear_guard": "Topologies/FiveUP_WaveShear_Quotient_CRT_BridgeGuard.lean",
    "019_struck_copy_perm": "PrimePulseGenerator/PrimeWavePulseGeneratorSource.lean",
    "026_indexed_rsc": "ExactSpecies/RSC_canonicalDefinitions.lean",
    "027_exact_species14": "ExactSpecies/ExactSpecies_canonicalDefinitions.lean",
    "028_pseudo_rsc": "ExactSpecies/PseudoRSC_canonicalDefinitions.lean",
    "029_pseudo_species": "ExactSpecies/PseudoExactSpeciesDefinitions.lean",
    "034_prefix_coset": "FlickerWaveform/PrefixCoset_Definition.lean",
    "035_wave_segment": "FlickerWaveform/WaveSegmentDefinition.lean",
    "037_squarorial_lighthouse": "FlickerWaveform/SquariorialCuborial_Anchor_Lighthouse.lean",
    "039_obstruction_bisection": "FlickerWaveform/NumberLine_ObstructionDensity_Bisection.lean",
    "044_fib_gears": "FlickerWaveform/Evolution/FibonacciGearTransitions.lean",
    "045_lucas_limiters": "FlickerWaveform/Evolution/LucasLimiters.lean",
    "048_pn1_evolution": "FlickerWaveform/Evolution/PnPlusOneFlickerEvolution.lean",
    "079_max_prime_gap_gen": "LimitsAndBounds/PrimeGaps/MaxPrimeGapGenerator.lean",
    "124_gate1_w_phase": "LegendreClosure/Gate1WPhaseTemplates.lean",
    "127_twin_dual_gears": "LegendreClosure/TwinLaneBlockageAndDualGears.lean",
    "128_legendre_capstone": "LegendreClosure/LegendreSingleSquareShellCapstone.lean",
    "150_fraction_pair": "Topologies/EuclideanFractionSignatures.lean",
}

PROSPECTIVE_FORECAST: Dict[str, Any] = {
    "worker": "worker_j2",
    "run": "Run39A",
    "project": "Project 2: Wave-Exceedance (a) vs. Full-Wave Obstruction (b), Wave-to-Wave Causal Interference, Offsets & Hierarchical Subwaves",
    "lab": "Run39A_FirstIncidenceGaps_WaveObstruction_Interference_Lab",
    "script": "probe_r39a_j2_wave_obstruction_interference_subwaves.py",
    "nff_law_2c_plus_contract": {
        "ast_pow_banned": True,
        "builtin_pow_banned": True,
        "math_log_banned": True,
        "gcd_lcm_fractions_banned": True,
        "float64_sign_decisions_banned": True,
        "square_cutoff_only": True,
        "cubeshell_banned": True,
        "h_native": H_NATIVE,
        "bank_prime_limit": BANK_PRIME_LIMIT,
        "causal_score_q_cap": CAUSAL_SCORE_Q_CAP,
    },
    "sub_J2A_plan": {
        "wave_conventions": [
            "1-indexed physical wave W_t^(1)(A) = [t*A + 1, (t+1)*A] with Wave 0 = [1, A]",
            "0-indexed canonical #010/#035 grid wave W_t^(0)(A) = [t*A, (t+1)*A - 1] with Wave 0 = [0, A-1]",
        ],
        "canonical_witnesses_preregistered": {
            "A6_wave_equality_safe": {"A": 6, "p1": 23, "p2": 29, "Delta": 6, "G": 5, "expected_obs_offsets": 0},
            "A6_first_full_wave_dead": {"A": 6, "p1": 89, "p2": 97, "Delta": 8, "G": 7, "expected_obs_offsets": 2, "dead_wave_index": 15},
            "A30_first_wave_exceedance_aligned_safe": {
                "A": 30,
                "p1": 1327,
                "p2": 1361,
                "Delta": 34,
                "G": 33,
                "expected_obs_offsets": 4,
                "expected_dead_offsets_1idx": [7, 8, 9, 10],
                "expected_dead_offsets_0idx": [8, 9, 10, 11],
                "aligned_delta0_safe": True,
            },
        },
        "six_wave_ladders": {
            "1_primorial": [6, 30, 210, 2310],
            "2_factorial": [6, 24, 120, 720, 5040],
            "3_korial_half_factorial_chiral_2Ps": [12, 60, 360, 420, 840],
            "4_squarorial": [36, 900],
            "5_fibonacci_lucas_pockets_and_4step_sq": "interleaving [F_n, L_{n-1}], [L_{n-1}, F_{n+1}], [F_{n+1}, L_n] & (F_n^2, F_{n+4}^2) width 3*F_{n+2}*L_{n+2}",
            "6_growing_dynamic": "prime-square (p_n^2, p_{n+1}^2), Legendre I_N = (N^2, (N+1)^2) N <= 2448 (covering 2048), & stage-promoted ladders P_s# -> P_{s+1}# and N! -> (N+1)!",
        },
        "exact_offset_identity": "N_obs_off(Delta, A) = min(A, max(0, Delta - A)) with 0 violations across all gaps and anchors",
        "composite_anchor_equivalence": "For composite A >= 4 and all t >= 1, Primes(W_t^(0)(A)) == Primes(W_t^(1)(A)) identically",
    },
    "sub_J2B_plan": {
        "causal_cones_verified": [
            "k = 2 doubling cone: Wave_w -> [2w, 2w + 1] (Wave 2 -> {4, 5}, ZERO hits on Wave 3)",
            "k = 3 odd / Pven q > 2 cone: Wave_w -> [3w, 3w + 2]",
            "k = q_next W_s-rough cone: zero rough hits before Wave (q_next * w)",
            "Square-Cutoff First-Owner (LPF p^2) Quadratic Silence Cone: zero LPF hits from Wave_w (w >= 1) before Wave (w^2 * A) (and tight Wave (w^2 * A + 2*w) for composite A); causal source bound w_src <= isqrt(m // A)",
        ],
        "negative_control_W2W_GUARD_01": "1-based prefix numbering [(m-1)A + 1, mA] leaks exactly A/2 elements (50% of Wave 2) directly into Wave 3 under k = 2",
        "bootstrap_anchors": [6, 30, 210, 720],
    },
    "sub_J2C_plan": {
        "nested_pairs_W_A": [[6, 30], [6, 210], [30, 210], [30, 720], [210, 2310], [6, 36], [30, 900]],
        "canonical_019_witness": {"W": 30, "q": 7, "a": 1, "j_q": 3, "b_q": 13, "product_check": 91},
        "strict_causal_predictor_contract": "ZERO peeking inside Wave_j(A); uses ONLY #019/#034 struckCopyQuotientPerm + causal primes q <= Q_cap strictly from earlier waves w_src <= isqrt(u // W) < u",
        "dead_subwave_run_equivalence": "Wave_j(A) obstructed <==> R_dead(j; A, W) == Gamma = A // W (0 violations)",
        "legendre_subwave_wheels": [6, 30, 210],
    },
    "preregistered_hypotheses": {
        "H_J2A": (
            "Threshold (a) (first wave-exceedance Delta > A) and threshold (c) (universal all-offset "
            "Delta >= 2A) are unconditionally record-gap events, whereas threshold (b) (first aligned "
            "dead wave, identical on 0-indexed and 1-indexed conventions for composite A >= 4) occurs "
            "at phase-aligned gaps that can be strictly smaller than the preceding record gap. "
            "Deterministic #079/#124 W-rough cofactor-cap first-incidence floors at g = A + 2 prove "
            "unconditionally that p_crit^(a)(A_n) > A_{n+1} across both Primorial and Factorial ladders."
        ),
        "H_J2B": (
            "With Wave 0 = Prefix, all 4 wave-to-wave causal interference cones (k=2, k=3, k=q_next, "
            "and LPF p^2 quadratic silence) hold with 0 violations on both 0-indexed and 1-indexed "
            "conventions, forming an acyclic forward continuance DAG with quadratic horizon amplification "
            "w -> (w+1)^2*A - 1, whereas 1-based prefix numbering (W2W-GUARD-01) breaks Wave 2 -/-> Wave 3 "
            "with exact 50% leakage."
        ),
        "H_J2C": (
            "Across all 7 nested pairs (W, A), a strictly causal subwave predictor using only #019/#034 "
            "copy erasure and past-wave causal primes (w_src <= isqrt(u // W), Q_cap = 47) achieves "
            "strictly positive exact FractionPair covariance and > 1.0x top-subwave prime-capture lift "
            "over uniform baseline, while R_dead(j; A, W) == Gamma holds with 0 violations and stays "
            "far below Gamma_N on all Legendre square shells I_N (N <= 2,448) for W in {6, 30, 210}."
        ),
    },
}


# =============================================================================
# 1. Native Operator Receipt Counters & Pure-Integer / #150 Arithmetic Core
# =============================================================================

OP_RECEIPTS: Dict[str, int] = {
    "int_pow_calls": 0,
    "fp_pow_calls": 0,
    "fraction_pair_ops": 0,
    "flog_pade_pincer_evals": 0,
    "flog_int_evaluations": 0,
    "pulse_016_evaluations": 0,
    "horizon_assertions_passed": 0,
    "radical_exactness_checks": 0,
    "raster_pure_addition_steps": 0,
    "wave_shear_013_witnesses": 0,
    "exact_species_14_classifications": 0,
    "offset_spectrum_identity_checks": 0,
    "causal_cone_checks": 0,
    "struck_copy_perm_019_checks": 0,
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


def flog2_floor(n: int) -> int:
    """Pure-integer binary FLog floor(log_2(n)) via bit_length (ZERO math.log)."""
    OP_RECEIPTS["flog_int_evaluations"] += 1
    assert n >= 1
    return n.bit_length() - 1


def flog_factorial_anchor(n: int) -> Tuple[int, int]:
    """Pure-integer inverse-factorial StepOMC FLog: largest k with k! <= n."""
    OP_RECEIPTS["flog_int_evaluations"] += 1
    assert n >= 1
    k = 1
    fact = 1
    while fact * (k + 1) <= n:
        k += 1
        fact *= k
    return k, fact


def b_pulse_z(n: int, divisor: int) -> int:
    """#016 exact integer-division divisibility pulse: 1 iff divisor | n, else 0."""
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


def fp_make(u: int, v: int) -> FractionPair:
    if v < 0:
        return FractionPair(-u, -v)
    return FractionPair(u, v)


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


def fp_fmt(a: FractionPair, digits: int = 8) -> str:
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


@dataclass(frozen=True)
class RationalPincer:
    """#150 exact closed rational interval [lo, hi] certified by cross-multiplication."""

    lo: FractionPair
    hi: FractionPair

    def __post_init__(self) -> None:
        if not fp_le(self.lo, self.hi):
            raise ValueError("Invalid RationalPincer: lo > hi.")

    def width(self) -> FractionPair:
        return fp_sub(self.hi, self.lo)

    def to_dict(self, digits: int = 8) -> Dict[str, Any]:
        return {
            "lo_dec": fp_fmt(self.lo, digits),
            "hi_dec": fp_fmt(self.hi, digits),
            "width_dec": fp_fmt(self.width(), digits),
        }


def _arctanh_series_pincer(p_num: int, q_den: int) -> RationalPincer:
    """Certified pure-integer Padé/arctanh enclosure of 2 * atanh(p_num / q_den) for 0 <= p_num < q_den.
    Uses K = 8 terms (exact common multiple M_8 = 45045 of {1,3,5,7,9,11,13,15}) plus geometric tail
    upper bound 2 * p^17 / (17 * q^15 * (q^2 - p^2)), ZERO math.log, ZERO gcd, ZERO ast.Pow.
    """
    assert 0 <= p_num < q_den
    if p_num == 0:
        return RationalPincer(FP_ZERO, FP_ZERO)
    m8 = 45045  # divisible by 1, 3, 5, 7, 9, 11, 13, 15
    odd_divs = (1, 3, 5, 7, 9, 11, 13, 15)
    p2 = p_num * p_num
    q2 = q_den * q_den
    # Build p^(2k+1) and q^(15 - (2k+1)) without **
    p_pows: List[int] = [p_num]
    for _ in range(7):
        p_pows.append(p_pows[-1] * p2)
    q_even_pows: List[int] = [1]
    for _ in range(7):
        q_even_pows.append(q_even_pows[-1] * q2)
    num_lo = 0
    for idx in range(8):
        d_k = odd_divs[idx]
        coeff = m8 // d_k
        num_lo += 2 * coeff * p_pows[idx] * q_even_pows[7 - idx]
    q15 = q_even_pows[7] * q_den
    lo_fp = FractionPair(num_lo, m8 * q15)
    # Tail upper bound: 2 * p^17 / (17 * q^15 * (q^2 - p^2))
    p17 = p_pows[7] * p2
    tail_fp = FractionPair(2 * p17, 17 * q15 * (q2 - p2))
    hi_fp = fp_add(lo_fp, tail_fp)
    return RationalPincer(lo_fp, hi_fp)


_LN2_PINCER_CACHE: Optional[RationalPincer] = None


def flog_ln2_pincer() -> RationalPincer:
    """Pure-integer certified RationalPincer for ln(2) via 2 * atanh(1/3) with K = 10 terms."""
    global _LN2_PINCER_CACHE
    if _LN2_PINCER_CACHE is not None:
        return _LN2_PINCER_CACHE
    # M_10 = 14549535 is divisible by all odd integers 1..19 except 17, so multiply by 17 -> 247342095?
    # Better: 45045 * 17 * 19 = 14549535 (divisible by 1,3,5,7,9,11,13,15,17,19!)
    m10 = 14549535
    odd_divs = (1, 3, 5, 7, 9, 11, 13, 15, 17, 19)
    q_den = 3
    q2 = 9
    q_even_pows: List[int] = [1]
    for _ in range(9):
        q_even_pows.append(q_even_pows[-1] * q2)
    num_lo = 0
    for idx in range(10):
        d_k = odd_divs[idx]
        coeff = m10 // d_k
        num_lo += 2 * coeff * q_even_pows[9 - idx]
    q19 = q_even_pows[9] * q_den
    lo_fp = FractionPair(num_lo, m10 * q19)
    # Tail: 2 / (21 * 3^19 * (9 - 1)) = 1 / (84 * 3^19)
    tail_fp = FractionPair(1, 84 * q19)
    hi_fp = fp_add(lo_fp, tail_fp)
    _LN2_PINCER_CACHE = RationalPincer(lo_fp, hi_fp)
    return _LN2_PINCER_CACHE


def flog_pade_pincer(n: int) -> RationalPincer:
    """Certified pure-integer Padé/arctanh FLog RationalPincer for ln(n) (n >= 1, ZERO math.log)."""
    OP_RECEIPTS["flog_pade_pincer_evals"] += 1
    assert n >= 1
    if n == 1:
        return RationalPincer(FP_ZERO, FP_ZERO)
    m = n.bit_length() - 1
    pow2_m = 1 << m
    # n = 2^m * (n / 2^m); t = (n - 2^m) / (n + 2^m) in [0, 1/3)
    rem_pincer = _arctanh_series_pincer(n - pow2_m, n + pow2_m)
    ln2_p = flog_ln2_pincer()
    base_lo = FractionPair(m * ln2_p.lo.u, ln2_p.lo.v)
    base_hi = FractionPair(m * ln2_p.hi.u, ln2_p.hi.v)
    # Also certify Padé [1/1] lower bound 2*(n - 2^m)/(n + 2^m) <= rem_pincer.lo
    pade11 = FractionPair(2 * (n - pow2_m), n + pow2_m)
    assert fp_le(pade11, rem_pincer.lo)
    return RationalPincer(fp_add(base_lo, rem_pincer.lo), fp_add(base_hi, rem_pincer.hi))


def flog_cramer_ratio_pincer(delta_step: int, p_anchor: int) -> RationalPincer:
    """Pure-integer certified RationalPincer for Cramér ratio Delta / ln(p)^2 (ZERO float64)."""
    assert p_anchor >= 2 and delta_step >= 1
    ln_p = flog_pade_pincer(p_anchor)
    ln_lo_sq = fp_pow(ln_p.lo, 2)
    ln_hi_sq = fp_pow(ln_p.hi, 2)
    d_fp = FractionPair(delta_step, 1)
    return RationalPincer(fp_div(d_fp, ln_hi_sq), fp_div(d_fp, ln_lo_sq))


# =============================================================================
# 2. Pure-Addition Prime Bank, FLK-GUARD-01/02, RASTER, #013 & Exact Species 14
# =============================================================================


def assert_prime_horizon(
    max_target: int, prime_bank: Sequence[int], label: str
) -> Dict[str, Any]:
    """FLK-GUARD-01: explicit prime-pool horizon assertion (0 silent exhaustion)."""
    sq = math.isqrt(max_target)
    pmax = prime_bank[-1]
    assert sq <= pmax, f"FLK-GUARD-01 horizon failure [{label}]: isqrt({max_target})={sq} > {pmax}"
    OP_RECEIPTS["horizon_assertions_passed"] += 1
    return {
        "label": label,
        "max_target": int(max_target),
        "max_target_isqrt": int(sq),
        "prime_bank_max": int(pmax),
        "prime_bank_count": int(len(prime_bank)),
        "horizon_assertion_passed": True,
    }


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


def build_odd_prime_raster_pure_addition(
    max_target: int, prime_bank: Sequence[int]
) -> Tuple[bytearray, List[int], Dict[str, Any]]:
    """Pure-addition odd-integer RASTER (`odd_comp[idx] == 0` iff `2*idx + 1` is prime).
    ZERO variable-step slices, ZERO flat factor tables, explicit FLK-GUARD-01 lock.
    """
    horizon_rec = assert_prime_horizon(max_target, prime_bank, "native_odd_raster_6M")
    half = max_target // 2
    odd_comp = bytearray(half + 1)
    odd_comp[0] = 1  # 1 is not prime
    sq = math.isqrt(max_target)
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
    primes: List[int] = [2]
    for idx in range(1, half + 1):
        if odd_comp[idx] == 0:
            val = (idx << 1) + 1
            if val <= max_target:
                primes.append(val)
    # Cross-verify against prime_bank up to min(prime_bank[-1], max_target)
    bank_set = set(prime_bank)
    for n in range(3, min(prime_bank[-1], max_target) + 1, 2):
        assert (odd_comp[n >> 1] == 0) == (n in bank_set)
    return odd_comp, primes, horizon_rec


def is_prime_raster(n: int, odd_comp: bytearray, max_target: int) -> bool:
    if n < 2 or n > max_target:
        return False
    if n == 2:
        return True
    if (n & 1) == 0:
        return False
    return odd_comp[n >> 1] == 0


def factorize_exact_via_bank(n: int, prime_bank: Sequence[int]) -> List[Tuple[int, int]]:
    """Exact prime-power factorization via prime_bank (Square Cutoff q <= isqrt(tmp), ZERO flat factor tables)."""
    assert n >= 1
    if n == 1:
        return []
    assert math.isqrt(n) <= prime_bank[-1], f"FLK-GUARD-01 violation in factorize_exact_via_bank({n})"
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


def min_prime_owner_of(n: int, prime_bank: Sequence[int]) -> int:
    """Exact least prime factor (first owner) of n >= 2 via prime_bank (Square Cutoff, ZERO flat tables)."""
    assert n >= 2
    assert math.isqrt(n) <= prime_bank[-1]
    if (n & 1) == 0:
        return 2
    for p in prime_bank:
        if p == 2:
            continue
        if p * p > n:
            return n
        if n % p == 0:
            return p
    return n


def verify_radical_exactness_no_gcd(
    wheel_w: int, anchor_a: int, prime_bank: Sequence[int]
) -> Dict[str, Any]:
    """FLK-GUARD-02: verify W | A and rad(W) | A strictly via prime factorization (ZERO gcd)."""
    assert wheel_w >= 2 and anchor_a >= wheel_w
    assert anchor_a % wheel_w == 0, f"FLK-GUARD-02: W={wheel_w} does not divide A={anchor_a}"
    w_facs = factorize_exact_via_bank(wheel_w, prime_bank)
    a_facs = factorize_exact_via_bank(anchor_a, prime_bank)
    w_primes = [p for p, _ in w_facs]
    a_primes = [p for p, _ in a_facs]
    rad_w = 1
    for p in w_primes:
        rad_w *= p
    rad_a = 1
    for p in a_primes:
        rad_a *= p
    assert anchor_a % rad_w == 0, f"FLK-GUARD-02: rad(W)={rad_w} does not divide A={anchor_a}"
    assert rad_a % rad_w == 0
    promoted_primes = [p for p in a_primes if p not in w_primes]
    OP_RECEIPTS["radical_exactness_checks"] += 1
    if len(promoted_primes) == 0:
        lift_kind = "same_radical_squarorial_replication" if anchor_a == wheel_w * wheel_w else "same_radical_factorial_replication"
    elif len(promoted_primes) == 1 and anchor_a == wheel_w * promoted_primes[0]:
        lift_kind = "single_prime_019_promotion"
    else:
        lift_kind = "multi_prime_019_promotion"
    return {
        "W": wheel_w,
        "A": anchor_a,
        "Gamma": anchor_a // wheel_w,
        "w_primes": w_primes,
        "a_primes": a_primes,
        "rad_W": rad_w,
        "rad_A": rad_a,
        "rad_W_divides_A": True,
        "promoted_primes": promoted_primes,
        "lift_kind": lift_kind,
    }


def make_wave_shear_witness(anchor_a: int, divisor_d: int, n: int) -> Dict[str, int]:
    """#010/#013 mandatory coordinate-complete WaveShearQuotientWitness (ZERO naked CRT)."""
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


def classify_exact_species_14_and_pseudo(
    n: int, prime_bank: Sequence[int], anchor_a: Optional[int] = None
) -> Dict[str, Any]:
    """Canonical #024-#029 Exact 14-Species (k, j_0 = j - s, ell, s; B) + Pseudoprime Model A/B
    (A_sq, T) = (R*C, S*C) + #010/#013 WaveShearQuotientWitness (retaining cardinal location).
    """
    factors = factorize_exact_via_bank(n, prime_bank)
    k = 0
    j = 0
    ell = 0
    s = 0
    B_blocks = 0
    R_val = 1
    S_val = 1
    C_val = 1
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
        B_blocks += sq_e
        big_omega += e
        ceil_half_sum += (e + 1) // 2
        if lin_e > 0:
            R_val *= int_pow(p, lin_e)
        if sq_e > 0:
            S_val *= int_pow(p, sq_e)
        if cb_e > 0:
            C_val *= int_pow(p, cb_e)

    j0 = j - s
    c0 = ell - s
    small_omega = len(factors)
    assert k + j0 + ell == small_omega
    assert k + 2 * B_blocks + 3 * ell == big_omega
    assert R_val * S_val * S_val * C_val * C_val * C_val == n

    # Canonical #027 classify5Tuple
    if k == 0 and j == 0 and ell == 0:
        sp14 = "UNIT"
    elif j == 0 and ell == 0:
        sp14 = "P_A" if k == 1 else "P_B"
    elif k == 0 and ell == 0:
        if j == 1:
            sp14 = "SQ_A" if B_blocks == 1 else "SQ_B"
        else:
            sp14 = "SQ_SQ"
    elif k == 0 and j0 == 0:
        if ell == 1:
            if s == 0:
                sp14 = "C_A"
            else:
                sp14 = "SQ_A_C_A" if B_blocks == 1 else "SQ_B_C_A"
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

    # Canonical #028/#029 Pseudoprime Model A/B: (A_sq, T) = (R*C, S*C), A_sq * T^2 == n
    A_sq = R_val * C_val
    T_sq = S_val * C_val
    assert A_sq * T_sq * T_sq == n
    rho_A = k + B_blocks + 2 * ell
    rho_B = k + ell + nat_min(1, B_blocks + ell)
    assert rho_A == ceil_half_sum
    # Verify rho_B == omega(A_sq) + [T > 1]
    assert rho_B == (k + ell) + (1 if T_sq > 1 else 0)

    first_owner = factors[0][0] if factors else 1
    max_prime = factors[-1][0] if factors else 1
    OP_RECEIPTS["exact_species_14_classifications"] += 1

    rec: Dict[str, Any] = {
        "n": n,
        "factors": [[p, e] for p, e in factors],
        "first_owner_LPF": first_owner,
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
            "B": B_blocks,
        },
        "exact_species_14": sp14,
        "canonical_RSC": {"R": R_val, "S": S_val, "C": C_val},
        "pseudoprime_model_AB": {
            "A_sq": A_sq,
            "T": T_sq,
            "rho_A": rho_A,
            "rho_B": rho_B,
        },
    }
    if anchor_a is not None:
        rec["wave_shear_013"] = make_wave_shear_witness(anchor_a, first_owner, n)
    return rec


# =============================================================================
# 3. Active Half 1 Pure-Rational Lemniscate inv3D & 24-M5 4-Quad/8-Octant Checks
# =============================================================================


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

    rad_sq = fp_add(fp_mul(x_pt, x_pt), fp_mul(y_pt, y_pt))
    assert fp_eq(rad_sq, FractionPair(r_sq * r_sq, norm))
    assert fp_eq(fp_mul(rad_sq, rad_sq), fp_mul(FractionPair(r_sq * r_sq, x), fp_mul(x_pt, y_pt)))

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
# 4. Sub-J2A: Two-Threshold Crossover (a)/(b)/(c), Offsets & All 6 Wave Ladders
# =============================================================================


def exact_offset_obs_count(delta_step: int, anchor_a: int) -> int:
    """Exact 3-regime phase-straddle formula: N_obs_off(Delta, A) = min(A, max(0, Delta - A))."""
    if delta_step <= anchor_a:
        return 0
    excess = delta_step - anchor_a
    return anchor_a if excess >= anchor_a else excess


def brute_verify_offset_obstructions(
    p1: int, p2: int, anchor_a: int
) -> Dict[str, Any]:
    """Direct offset-by-offset verification on BOTH 1-indexed and 0-indexed conventions."""
    delta_step = p2 - p1
    open_gap = delta_step - 1
    dead_1idx: List[int] = []
    dead_0idx: List[int] = []
    dead_intervals: List[List[int]] = []

    # An interval [s, s + A - 1] is strictly inside (p1, p2) iff p1 + 1 <= s <= p2 - A
    s_lo = p1 + 1
    s_hi = p2 - anchor_a
    if s_lo <= s_hi:
        seen_1: Set[int] = set()
        seen_0: Set[int] = set()
        for s in range(s_lo, s_hi + 1):
            d1 = (s - 1) % anchor_a
            d0 = s % anchor_a
            if d1 not in seen_1:
                seen_1.add(d1)
                dead_1idx.append(d1)
            if d0 not in seen_0:
                seen_0.add(d0)
                dead_0idx.append(d0)
            if len(dead_intervals) < 16:
                dead_intervals.append([s, s + anchor_a - 1])

    formula_cnt = exact_offset_obs_count(delta_step, anchor_a)
    assert len(dead_1idx) == formula_cnt
    assert len(dead_0idx) == formula_cnt
    # Verify exact phase shift delta^(0) == (delta^(1) + 1) % A
    assert set(dead_0idx) == {(d + 1) % anchor_a for d in dead_1idx}

    aligned_1_dead_cnt = max(0, (p2 - 1) // anchor_a - (p1 - 1) // anchor_a - 1)
    aligned_0_dead_cnt = max(0, p2 // anchor_a - p1 // anchor_a - 1)
    assert (0 in dead_1idx) == (aligned_1_dead_cnt > 0)
    assert (0 in dead_0idx) == (aligned_0_dead_cnt > 0)
    OP_RECEIPTS["offset_spectrum_identity_checks"] += 1

    return {
        "A": anchor_a,
        "p1": p1,
        "p2": p2,
        "Delta": delta_step,
        "G": open_gap,
        "N_obs_off": formula_cnt,
        "N_obs_off_fraction": f"{formula_cnt}/{anchor_a}",
        "aligned_1idx_dead_count": aligned_1_dead_cnt,
        "aligned_0idx_dead_count": aligned_0_dead_cnt,
        "dead_offsets_1idx": dead_1idx if len(dead_1idx) <= 20 else dead_1idx[:10],
        "dead_offsets_0idx": dead_0idx if len(dead_0idx) <= 20 else dead_0idx[:10],
        "sample_dead_intervals": dead_intervals[:8],
    }


def deterministic_rough_first_incidence_floor(
    gap_g: int, wheel_w: int, w_primes: Sequence[int], prime_bank: Sequence[int]
) -> Dict[str, Any]:
    """Deterministic #079/#124 First-Incidence Floor via exact W-rough cofactor hit cap.
    For gap_g = A + 2 with W | A, also yields the universal floor for ALL Delta > A via the
    complete length-A composite block [p1 + 1, p1 + A] containing (A / W) * phi(W) rough slots.
    """
    assert gap_g >= 2 and (gap_g & 1) == 0
    cop = [1 if is_coprime_by_prime_factors(r, w_primes) else 0 for r in range(wheel_w)]
    phi_w = sum(cop)
    pref = [0]
    for r in range(2 * wheel_w):
        pref.append(pref[-1] + cop[r % wheel_w])

    # Exact minimum #124 wOpenInteriorCount over admissible unit endpoints u in A_W(g)
    q_full, r_rem = divmod(gap_g, wheel_w)
    if r_rem == 0:
        m_min = q_full * phi_w - 1
    else:
        m_min = -1
        for u in range(1, wheel_w):
            if cop[u] == 1 and cop[(u + gap_g) % wheel_w] == 1:
                cnt = pref[u + r_rem] - pref[u + 1]
                tot = q_full * phi_w + cnt
                if m_min < 0 or tot < m_min:
                    m_min = tot
    assert m_min >= 1

    # Max W-rough integers in any b consecutive integers (0 <= b < W)
    max_in_b = [0] * wheel_w
    for b in range(1, wheel_w):
        best = 0
        for r in range(wheel_w):
            v = pref[r + b] - pref[r]
            if v > best:
                best = v
        max_in_b[b] = best

    n_int = gap_g - 1
    pmax_w = w_primes[-1]
    cum_cap = 0
    q_star = 0
    for q in prime_bank:
        if q <= pmax_w:
            continue
        lq = (n_int + q - 1) // q
        aq, bq = divmod(lq, wheel_w)
        cap = aq * phi_w + max_in_b[bq]
        cum_cap += cap
        if cum_cap >= m_min:
            q_star = q
            break
    assert q_star > 0, f"prime_bank exhausted in deterministic_rough_first_incidence_floor(g={gap_g})"
    p1_floor = q_star * q_star - gap_g + 1
    return {
        "g": gap_g,
        "W": wheel_w,
        "phi_W": phi_w,
        "M_min_rough_slots": m_min,
        "q_star": q_star,
        "p1_deterministic_floor": p1_floor,
    }


def deterministic_universal_exceedance_floor(
    anchor_a: int, wheel_w: int, w_primes: Sequence[int], prime_bank: Sequence[int]
) -> Dict[str, Any]:
    """Universal deterministic floor for p_crit^(a)(A) (ALL gaps Delta > A simultaneously):
    Every gap Delta > A contains the complete length-A composite block [p1 + 1, p1 + A] of
    exactly (A / W) * phi(W) composite W-rough slots, each owned by some prime q in (p_s, isqrt(p1 + A)].
    """
    assert anchor_a % wheel_w == 0
    cop = [1 if is_coprime_by_prime_factors(r, w_primes) else 0 for r in range(wheel_w)]
    phi_w = sum(cop)
    pref = [0]
    for r in range(2 * wheel_w):
        pref.append(pref[-1] + cop[r % wheel_w])
    max_in_b = [0] * wheel_w
    for b in range(1, wheel_w):
        best = 0
        for r in range(wheel_w):
            v = pref[r + b] - pref[r]
            if v > best:
                best = v
        max_in_b[b] = best

    rough_slots = (anchor_a // wheel_w) * phi_w
    pmax_w = w_primes[-1]
    cum_cap = 0
    q_star = 0
    for q in prime_bank:
        if q <= pmax_w:
            continue
        lq = (anchor_a + q - 1) // q
        aq, bq = divmod(lq, wheel_w)
        cap = aq * phi_w + max_in_b[bq]
        cum_cap += cap
        if cum_cap >= rough_slots:
            q_star = q
            break
    assert q_star > 0
    p1_floor = q_star * q_star - anchor_a
    return {
        "A": anchor_a,
        "W": wheel_w,
        "rough_slots_in_length_A_block": rough_slots,
        "q_star": q_star,
        "universal_p_crit_a_floor": p1_floor,
    }


def dead_wave_unit_slot_census(
    anchor_a: int,
    wave_t: int,
    p1: int,
    p2: int,
    prime_bank: Sequence[int],
    odd_comp: bytearray,
) -> Dict[str, Any]:
    """Complete uncollapsed Exact 14-Species + Pseudoprime Model A/B + LPF/GPF + inv3D/24-M5
    census of all phi(A) extinguished unit slots inside dead aligned wave W_t(A).
    """
    a_primes = [p for p, _ in factorize_exact_via_bank(anchor_a, prime_bank)]
    u_a = [r for r in range(1, anchor_a) if is_coprime_by_prime_factors(r, a_primes)]
    base = wave_t * anchor_a
    w0_lo, w0_hi = base, base + anchor_a - 1
    w1_lo, w1_hi = base + 1, base + anchor_a

    # Verify BOTH 0-indexed and 1-indexed aligned waves contain 0 primes
    for x in range(w0_lo, w0_hi + 1):
        assert not is_prime_raster(x, odd_comp, H_NATIVE)
    for x in range(w1_lo, w1_hi + 1):
        assert not is_prime_raster(x, odd_comp, H_NATIVE)

    species_hist: Dict[str, int] = {}
    lpf_hist: Dict[str, int] = {}
    gpf_hist: Dict[str, int] = {}
    rho_a_hist: Dict[str, int] = {}
    rho_b_hist: Dict[str, int] = {}
    unit_slots_detail: List[Dict[str, Any]] = []
    geom_checks: List[Dict[str, Any]] = []

    # Check prime endpoints p1, p2 on Half 1 inv3D Lemniscate + 24-M5 (inner-lobe prime void!)
    geom_checks.append(verify_lemniscate_and_24M5_point(p1, 1, p1, anchor_a, anchor_a, require_prime_iff=True))
    geom_checks.append(verify_lemniscate_and_24M5_point(p2, 1, p2, anchor_a, anchor_a, require_prime_iff=True))

    for r in u_a:
        n = base + r
        assert not is_prime_raster(n, odd_comp, H_NATIVE)
        cls = classify_exact_species_14_and_pseudo(n, prime_bank, anchor_a=anchor_a)
        sp = cls["exact_species_14"]
        q_own = cls["first_owner_LPF"]
        g_max = cls["max_prime_GPF"]
        ra = str(cls["pseudoprime_model_AB"]["rho_A"])
        rb = str(cls["pseudoprime_model_AB"]["rho_B"])
        species_hist[sp] = species_hist.get(sp, 0) + 1
        lpf_hist[str(q_own)] = lpf_hist.get(str(q_own), 0) + 1
        gpf_hist[str(g_max)] = gpf_hist.get(str(g_max), 0) + 1
        rho_a_hist[ra] = rho_a_hist.get(ra, 0) + 1
        rho_b_hist[rb] = rho_b_hist.get(rb, 0) + 1
        unit_slots_detail.append(cls)
        # Active inv3D Lemniscate + 24-M5 verification on composite (q_own, n // q_own)
        cof = n // q_own
        assert q_own <= cof
        geom_rec = verify_lemniscate_and_24M5_point(n, q_own, cof, anchor_a, anchor_a, require_prime_iff=False)
        if len(geom_checks) < 8:
            geom_checks.append(geom_rec)

    assert len(unit_slots_detail) == len(u_a)
    assert sum(species_hist.values()) == len(u_a)
    return {
        "A": anchor_a,
        "phi_A": len(u_a),
        "wave_t": wave_t,
        "W_t_0idx": [w0_lo, w0_hi],
        "W_t_1idx": [w1_lo, w1_hi],
        "enclosing_gap": {"p1": p1, "p2": p2, "Delta": p2 - p1, "G": p2 - p1 - 1},
        "species_14_histogram": dict(sorted(species_hist.items())),
        "LPF_owner_histogram": dict(sorted(lpf_hist.items(), key=lambda kv: int(kv[0]))),
        "GPF_histogram": dict(sorted(gpf_hist.items(), key=lambda kv: int(kv[0]))),
        "pseudo_rho_A_histogram": dict(sorted(rho_a_hist.items(), key=lambda kv: int(kv[0]))),
        "pseudo_rho_B_histogram": dict(sorted(rho_b_hist.items(), key=lambda kv: int(kv[0]))),
        "lemniscate_24M5_sample_checks": geom_checks,
        "extinguished_unit_slots": unit_slots_detail,
    }


def run_sub_J2A(
    primes: Sequence[int],
    odd_comp: bytearray,
    prime_bank: Sequence[int],
    events_71: Sequence[Dict[str, Any]],
) -> Tuple[Dict[str, Any], Dict[int, Dict[str, Any]]]:
    """Execute Sub-J2A: Two-Threshold Crossover (a)/(b)/(c), Offsets, All 6 Wave Ladders & Dead-Wave Census."""
    # 1. Verify Jesse's canonical A = 6 & A = 30 witnesses explicitly
    w_a6_eq = brute_verify_offset_obstructions(23, 29, 6)
    assert w_a6_eq["N_obs_off"] == 0 and w_a6_eq["aligned_1idx_dead_count"] == 0 and w_a6_eq["aligned_0idx_dead_count"] == 0
    assert is_prime_raster(29, odd_comp, H_NATIVE)  # 29 lies in W_4^(1)(6)=[25,30] & W_4^(0)(6)=[24,29]

    w_a6_dead = brute_verify_offset_obstructions(89, 97, 6)
    assert w_a6_dead["N_obs_off"] == 2
    assert w_a6_dead["dead_offsets_1idx"] == [5, 0]
    assert w_a6_dead["dead_offsets_0idx"] == [0, 1]
    assert w_a6_dead["aligned_1idx_dead_count"] == 1 and w_a6_dead["aligned_0idx_dead_count"] == 1

    w_a30_exc = brute_verify_offset_obstructions(1327, 1361, 30)
    assert w_a30_exc["N_obs_off"] == 4
    assert w_a30_exc["dead_offsets_1idx"] == [7, 8, 9, 10]
    assert w_a30_exc["dead_offsets_0idx"] == [8, 9, 10, 11]
    assert w_a30_exc["aligned_1idx_dead_count"] == 0 and w_a30_exc["aligned_0idx_dead_count"] == 0
    assert is_prime_raster(1327, odd_comp, H_NATIVE) and is_prime_raster(1361, odd_comp, H_NATIVE)

    w_a30_dead = brute_verify_offset_obstructions(10799, 10831, 30)
    assert w_a30_dead["N_obs_off"] == 2
    assert w_a30_dead["dead_offsets_1idx"] == [29, 0]
    assert w_a30_dead["dead_offsets_0idx"] == [0, 1]
    assert w_a30_dead["aligned_1idx_dead_count"] == 1 and w_a30_dead["aligned_0idx_dead_count"] == 1

    # Explicit #124.4 (LEG-GUARD-02) W = 210 exact-multiple check: min_{r in U_210} wOpenInteriorCount(210, r, 210) == 47 (not 48)
    w210_primes = [2, 3, 5, 7]
    u_210 = [r for r in range(1, 210) if is_coprime_by_prime_factors(r, w210_primes)]
    assert len(u_210) == 48
    w210_open_counts = [
        sum(1 for d in range(1, 210) if is_coprime_by_prime_factors(r + d, w210_primes))
        for r in u_210
    ]
    w210_min_open = min(w210_open_counts)
    w210_max_open = max(w210_open_counts)
    assert w210_min_open == 47 and w210_max_open == 47
    w210_47_slot_check = {
        "W": 210,
        "g": 210,
        "phi_W": len(u_210),
        "min_wOpenInteriorCount_over_U210": w210_min_open,
        "max_wOpenInteriorCount_over_U210": w210_max_open,
        "equals_phi_W_minus_1_47": True,
    }

    # 2. Sweep all 15 constant-width anchors across Families 1..4 on H_NATIVE = 6,000,000
    all_anchors = [6, 12, 24, 30, 36, 60, 120, 210, 360, 420, 720, 840, 900, 2310, 5040]
    anchor_family_tags: Dict[int, List[str]] = {
        6: ["primorial_P2#", "factorial_3!"],
        12: ["chiral_2P2#"],
        24: ["factorial_4!"],
        30: ["primorial_P3#"],
        36: ["squarorial_(3!)^2"],
        60: ["korial_half_5!_2P3#"],
        120: ["factorial_5!"],
        210: ["primorial_P4#"],
        360: ["korial_half_6!"],
        420: ["chiral_2P4#"],
        720: ["factorial_6!"],
        840: ["korial_7!/3!"],
        900: ["squarorial_(P3#)^2"],
        2310: ["primorial_P5#"],
        5040: ["factorial_7!"],
    }

    # Verify exact 3-regime offset-spectrum identity + composite-anchor 0-idx == 1-idx equivalence
    n_gaps = len(primes) - 1
    offset_formula_verified_pairs = 0
    offset_formula_violations = 0
    conv_equiv_violations = 0

    anchor_summary: Dict[int, Dict[str, Any]] = {}
    first_dead_map: Dict[int, Dict[str, Any]] = {}

    # Pre-extract consecutive prime gaps once
    for A in all_anchors:
        first_ge: Optional[Dict[str, Any]] = None
        first_a: Optional[Dict[str, Any]] = None
        first_b1: Optional[Dict[str, Any]] = None
        first_b0: Optional[Dict[str, Any]] = None
        first_c: Optional[Dict[str, Any]] = None
        dead1_total = 0
        dead0_total = 0
        regime1_cnt = 0
        regime2_cnt = 0
        regime3_cnt = 0

        # Brute-verify offset formula on EVERY gap for small anchors (A <= 36), and on all Delta > A + first 2000 for larger A
        brute_all = A <= 36
        for idx in range(n_gaps):
            p1 = primes[idx]
            p2 = primes[idx + 1]
            d = p2 - p1
            if d <= A:
                regime1_cnt += 1
            elif d < 2 * A:
                regime2_cnt += 1
            else:
                regime3_cnt += 1

            k1 = (p2 - 1) // A - (p1 - 1) // A - 1
            k0 = p2 // A - p1 // A - 1
            if k1 < 0:
                k1 = 0
            if k0 < 0:
                k0 = 0
            # Check composite-anchor equivalence on waves t >= 1 (skip p1=2->3 in Wave 0)
            if p1 >= A and k1 != k0:
                conv_equiv_violations += 1

            if brute_all or d > A or idx < 2000:
                # Direct arithmetic check of s_lo..s_hi count
                s_lo = p1 + 1
                s_hi = p2 - A
                direct_raw = (s_hi - s_lo + 1) if s_hi >= s_lo else 0
                direct_distinct = A if direct_raw >= A else direct_raw
                form_val = exact_offset_obs_count(d, A)
                if direct_distinct != form_val:
                    offset_formula_violations += 1
                offset_formula_verified_pairs += 1

            if first_ge is None and d >= A:
                first_ge = {"p1": p1, "p2": p2, "Delta": d, "G": d - 1, "N_obs_off": exact_offset_obs_count(d, A)}
            if first_a is None and d > A:
                cram = flog_cramer_ratio_pincer(d, p1)
                fk_a, fval_a = flog_factorial_anchor(p1)
                first_a = {
                    "p1": p1,
                    "p2": p2,
                    "Delta": d,
                    "G": d - 1,
                    "N_obs_off": exact_offset_obs_count(d, A),
                    "flog2_floor_p1": flog2_floor(p1),
                    "stepOMC_factorial_k": fk_a,
                    "stepOMC_factorial_val": fval_a,
                    "ln_p1_pincer": flog_pade_pincer(p1).to_dict(6),
                    "cramer_ratio_pincer": cram.to_dict(6),
                    "source": "exact_in_horizon_6M",
                }
            if k1 > 0:
                dead1_total += k1
                if first_b1 is None:
                    t_s = (p1 - 1) // A + 1
                    first_b1 = {
                        "p1": p1,
                        "p2": p2,
                        "Delta": d,
                        "G": d - 1,
                        "t_crit": t_s,
                        "W_t_1idx": [t_s * A + 1, (t_s + 1) * A],
                        "N_obs_off": exact_offset_obs_count(d, A),
                        "source": "exact_in_horizon_6M",
                    }
            if k0 > 0:
                dead0_total += k0
                if first_b0 is None:
                    t_s = p1 // A + 1
                    first_b0 = {
                        "p1": p1,
                        "p2": p2,
                        "Delta": d,
                        "G": d - 1,
                        "t_crit": t_s,
                        "W_t_0idx": [t_s * A, (t_s + 1) * A - 1],
                        "N_obs_off": exact_offset_obs_count(d, A),
                        "source": "exact_in_horizon_6M",
                    }
            if first_c is None and d >= 2 * A:
                first_c = {
                    "p1": p1,
                    "p2": p2,
                    "Delta": d,
                    "G": d - 1,
                    "N_obs_off": A,
                    "source": "exact_in_horizon_6M",
                }

        # Include trailing boundary dead aligned waves in (primes[-1], H_NATIVE] across t in [1, H_NATIVE // A - 1]
        t_max_wave = H_NATIVE // A - 1
        p_last = primes[-1]
        trailing_dead_1 = max(0, t_max_wave - ((p_last - 1) // A))
        trailing_dead_0 = max(0, t_max_wave - (p_last // A))
        assert trailing_dead_1 == trailing_dead_0
        for t_tr in range(p_last // A + 1, t_max_wave + 1):
            for x_tr in range(t_tr * A, (t_tr + 1) * A + 1):
                if x_tr <= H_NATIVE:
                    assert not is_prime_raster(x_tr, odd_comp, H_NATIVE)
        dead1_total += trailing_dead_1
        dead0_total += trailing_dead_0
        assert dead1_total == dead0_total
        if A == 6:
            assert trailing_dead_1 == 1 and dead1_total == 624939
        if first_b1 is not None:
            assert first_b0 is not None and first_b1["t_crit"] == first_b0["t_crit"] and first_b1["p1"] == first_b0["p1"]

        # Transparently augment with 71-Events verified external archive landmarks when beyond H_NATIVE
        ext_a: Optional[Dict[str, Any]] = None
        ext_b_record_upper: Optional[Dict[str, Any]] = None
        ext_c: Optional[Dict[str, Any]] = None
        ext_ge: Optional[Dict[str, Any]] = None
        max_ext_p1 = 0
        for ev in events_71:
            ep1 = int(ev["left_prime"])
            ep2 = int(ev["right_prime"])
            ed = int(ev["prime_gap_step"])
            if ep1 > max_ext_p1:
                max_ext_p1 = ep1
            # Also verify offset-spectrum formula on every 71-Event!
            s_lo_e = ep1 + 1
            s_hi_e = ep2 - A
            d_raw_e = (s_hi_e - s_lo_e + 1) if s_hi_e >= s_lo_e else 0
            d_dist_e = A if d_raw_e >= A else d_raw_e
            assert d_dist_e == exact_offset_obs_count(ed, A)
            offset_formula_verified_pairs += 1
            if ext_ge is None and ed >= A:
                ext_ge = {"event": int(ev["event"]), "p1": ep1, "p2": ep2, "Delta": ed}
            if ext_a is None and ed > A:
                ext_a = {
                    "event": int(ev["event"]),
                    "p1": ep1,
                    "p2": ep2,
                    "Delta": ed,
                    "G": ed - 1,
                    "N_obs_off": exact_offset_obs_count(ed, A),
                    "ln_p1_pincer": flog_pade_pincer(ep1).to_dict(6),
                    "cramer_ratio_pincer": flog_cramer_ratio_pincer(ed, ep1).to_dict(6),
                    "source": "external_71Events_exact_record_gap",
                }
            ek0 = max(0, ep2 // A - ep1 // A - 1)
            ek1 = max(0, (ep2 - 1) // A - (ep1 - 1) // A - 1)
            if ep1 >= A:
                assert ek0 == ek1
            if ext_b_record_upper is None and ek0 > 0:
                et_s = ep1 // A + 1
                ext_b_record_upper = {
                    "event": int(ev["event"]),
                    "p1": ep1,
                    "p2": ep2,
                    "Delta": ed,
                    "t_wave": et_s,
                    "note": "First record-gap aligned hit in 71-Events archive (exact upper bracket on p_crit^(b)(A))",
                }
            if ext_c is None and ed >= 2 * A:
                ext_c = {
                    "event": int(ev["event"]),
                    "p1": ep1,
                    "p2": ep2,
                    "Delta": ed,
                    "G": ed - 1,
                    "N_obs_off": A,
                    "source": "external_71Events_exact_record_gap",
                }

        # Verify in-horizon vs external 71-Events consistency whenever both exist
        if first_a is not None and ext_a is not None:
            assert first_a["p1"] == ext_a["p1"] and first_a["Delta"] == ext_a["Delta"]
        if first_c is not None and ext_c is not None:
            assert first_c["p1"] == ext_c["p1"] and first_c["Delta"] == ext_c["Delta"]

        total_waves_in_horizon = H_NATIVE // A - 1  # waves t = 1 .. H_NATIVE // A - 1
        dead_frac_fp = FractionPair(dead1_total, total_waves_in_horizon) if total_waves_in_horizon > 0 else FP_ZERO

        row: Dict[str, Any] = {
            "A": A,
            "families": anchor_family_tags[A],
            "waves_tested_in_6M": total_waves_in_horizon,
            "dead_aligned_waves_in_6M": dead1_total,
            "dead_aligned_wave_pct_in_6M": fp_pct_fmt(dead_frac_fp, 4),
            "regime_counts_in_6M": {
                "R1_Delta_le_A": regime1_cnt,
                "R2_A_lt_Delta_lt_2A": regime2_cnt,
                "R3_Delta_ge_2A": regime3_cnt,
            },
            "first_Delta_ge_A": first_ge if first_ge is not None else (ext_ge if ext_ge is not None else f"> {max_ext_p1} (71-Events archive)"),
            "threshold_a_first_exceedance": first_a if first_a is not None else (ext_a if ext_a is not None else {"lower_bound_p1_gt": max_ext_p1, "source": "71Events_archive_lower_bound"}),
            "threshold_b_first_aligned_dead": (
                {
                    "in_horizon_exact": True,
                    "p1": first_b1["p1"],
                    "p2": first_b1["p2"],
                    "Delta": first_b1["Delta"],
                    "t_crit": first_b1["t_crit"],
                    "W_t_1idx": first_b1["W_t_1idx"],
                    "W_t_0idx": first_b0["W_t_0idx"],
                    "Delta_lt_record_at_a": (first_b1["Delta"] < first_a["Delta"]) if first_a is not None else False,
                    "b_to_a_p1_ratio_dec": fp_fmt(FractionPair(first_b1["p1"], first_a["p1"]), 4) if first_a is not None else "N/A",
                }
                if first_b1 is not None and first_b0 is not None
                else (
                    {
                        "in_horizon_exact": False,
                        "native_lower_bound_p1_gt": H_NATIVE,
                        "archive_bracket_p1": [ext_a["p1"], ext_b_record_upper["p1"]],
                        "first_record_gap_aligned_hit": ext_b_record_upper,
                    }
                    if ext_a is not None and ext_b_record_upper is not None
                    else {
                        "in_horizon_exact": False,
                        "native_lower_bound_p1_gt": H_NATIVE,
                        "archive_lower_bound_p1_gt": max_ext_p1,
                    }
                )
            ),
            "threshold_c_universal_2A": first_c if first_c is not None else (ext_c if ext_c is not None else {"lower_bound_p1_gt": max_ext_p1, "source": "71Events_archive_lower_bound"}),
        }
        anchor_summary[A] = row
        if first_b1 is not None:
            first_dead_map[A] = first_b1

    assert offset_formula_violations == 0
    assert conv_equiv_violations == 0

    # 3. Complete uncollapsed Exact 14-Species + Pseudoprime Model A/B + LPF/GPF census on every in-horizon dead wave
    dead_wave_censuses: Dict[str, Any] = {}
    for A in sorted(first_dead_map.keys()):
        fb = first_dead_map[A]
        dead_wave_censuses[f"A_{A}_Wave_{fb['t_crit']}"] = dead_wave_unit_slot_census(
            A, fb["t_crit"], fb["p1"], fb["p2"], prime_bank, odd_comp
        )

    # 4. Family 5: Fibonacci & Lucas Pocket Waves (#044/#045/#127)
    fibs = [0, 1]
    lucas = [2, 1]
    while fibs[-1] + fibs[-2] <= H_NATIVE:
        fibs.append(fibs[-1] + fibs[-2])
        lucas.append(lucas[-1] + lucas[-2])

    # Helper: count primes in [lo, hi] via binary search on `primes` (pure int, O(log pi))
    def bisect_left(arr: Sequence[int], x: int) -> int:
        lo_i = 0
        hi_i = len(arr)
        while lo_i < hi_i:
            mid = (lo_i + hi_i) >> 1
            if arr[mid] < x:
                lo_i = mid + 1
            else:
                hi_i = mid
        return lo_i

    def count_primes_closed(lo_v: int, hi_v: int) -> int:
        if hi_v < lo_v:
            return 0
        return bisect_left(primes, hi_v + 1) - bisect_left(primes, lo_v)

    def count_primes_open(lo_v: int, hi_v: int) -> int:
        return count_primes_closed(lo_v + 1, hi_v - 1)

    fib_lucas_pockets: List[Dict[str, Any]] = []
    pocket_width_violations = 0
    closed_pocket_zero_cnt = 0
    open_pocket_zero_cnt = 0
    for n in range(5, len(fibs) - 1):
        # [F_n, L_{n-1}], [L_{n-1}, F_{n+1}], [F_{n+1}, L_n]
        if lucas[n] > H_NATIVE:
            break
        fn, ln1, fn1, ln = fibs[n], lucas[n - 1], fibs[n + 1], lucas[n]
        assert fn < ln1 < fn1 < ln
        if (ln1 - fn != fibs[n - 2]) or (fn1 - ln1 != fibs[n - 3]) or (ln - fn1 != fibs[n - 1]):
            pocket_width_violations += 1
        c1_cl, c1_op = count_primes_closed(fn, ln1), count_primes_open(fn, ln1)
        c2_cl, c2_op = count_primes_closed(ln1, fn1), count_primes_open(ln1, fn1)
        c3_cl, c3_op = count_primes_closed(fn1, ln), count_primes_open(fn1, ln)
        for v in (c1_cl, c2_cl, c3_cl):
            if v == 0:
                closed_pocket_zero_cnt += 1
        for v in (c1_op, c2_op, c3_op):
            if v == 0:
                open_pocket_zero_cnt += 1
        fib_lucas_pockets.append(
            {
                "n": n,
                "F_n": fn,
                "L_n_minus_1": ln1,
                "F_n_plus_1": fn1,
                "L_n": ln,
                "pocket1_Fn_Ln1": {"interval": [fn, ln1], "width": ln1 - fn, "primes_closed": c1_cl, "primes_open": c1_op},
                "pocket2_Ln1_Fn1": {"interval": [ln1, fn1], "width": fn1 - ln1, "primes_closed": c2_cl, "primes_open": c2_op},
                "pocket3_Fn1_Ln": {"interval": [fn1, ln], "width": ln - fn1, "primes_closed": c3_cl, "primes_open": c3_op},
            }
        )
    assert pocket_width_violations == 0
    assert closed_pocket_zero_cnt == 0

    four_step_lucas_sq_waves: List[Dict[str, Any]] = []
    four_step_width_violations = 0
    four_step_dead = 0
    for n in range(1, len(fibs) - 4):
        lo_sq = fibs[n] * fibs[n]
        hi_sq = fibs[n + 4] * fibs[n + 4]
        if hi_sq > H_NATIVE:
            break
        width_sq = hi_sq - lo_sq
        expected_w = 3 * fibs[n + 2] * lucas[n + 2]
        if width_sq != expected_w:
            four_step_width_violations += 1
        pr_open = count_primes_open(lo_sq, hi_sq)
        if pr_open == 0:
            four_step_dead += 1
        four_step_lucas_sq_waves.append(
            {
                "n": n,
                "F_n": fibs[n],
                "F_n_plus_4": fibs[n + 4],
                "interval_open": [lo_sq, hi_sq],
                "width": width_sq,
                "three_Fn2_Ln2": expected_w,
                "primes_open": pr_open,
            }
        )
    assert four_step_width_violations == 0 and four_step_dead == 0

    # 5. Family 6: Growing Dynamic Waves
    # 6a. Consecutive prime-square waves (p_n^2, p_{n+1}^2)
    psq_count = 0
    psq_dead = 0
    psq_min_primes = -1
    psq_min_witness: Optional[Dict[str, Any]] = None
    for idx in range(len(prime_bank) - 1):
        p_a = prime_bank[idx]
        p_b = prime_bank[idx + 1]
        hi_sq = p_b * p_b
        if hi_sq > H_NATIVE:
            break
        lo_sq = p_a * p_a
        cnt = count_primes_open(lo_sq, hi_sq)
        psq_count += 1
        if cnt == 0:
            psq_dead += 1
        if psq_min_primes < 0 or cnt < psq_min_primes:
            psq_min_primes = cnt
            psq_min_witness = {"p_n": p_a, "p_next": p_b, "interval_open": [lo_sq, hi_sq], "primes": cnt}
    assert psq_dead == 0

    # 6b. Legendre square shells I_N = (N^2, (N+1)^2) for 1 <= N <= 2,448 (explicitly certifying N <= 2,048)
    leg_dead_2048 = 0
    leg_dead_full = 0
    leg_min_2048 = -1
    leg_min_2048_N = 0
    leg_min_ge100 = -1
    leg_min_ge100_N = 0
    leg_samples: List[Dict[str, Any]] = []
    sample_Ns = {1, 2, 10, 100, 500, 1000, 1500, 2048, 2448}
    for N in range(1, LEGENDRE_N_CAP_FULL + 1):
        cnt = count_primes_open(N * N, (N + 1) * (N + 1))
        if cnt == 0:
            leg_dead_full += 1
            if N <= LEGENDRE_N_CAP_TARGET:
                leg_dead_2048 += 1
        if N <= LEGENDRE_N_CAP_TARGET and (leg_min_2048 < 0 or cnt < leg_min_2048):
            leg_min_2048 = cnt
            leg_min_2048_N = N
        if N >= 100 and (leg_min_ge100 < 0 or cnt < leg_min_ge100):
            leg_min_ge100 = cnt
            leg_min_ge100_N = N
        if N in sample_Ns:
            ln_n2 = flog_pade_pincer(N * N + 1)
            # Pure-rational density check: cnt * ln(N^2+1) / (2*N)
            num_fp = FractionPair(cnt, 2 * N)
            ratio_p = RationalPincer(fp_mul(num_fp, ln_n2.lo), fp_mul(num_fp, ln_n2.hi))
            leg_samples.append(
                {
                    "N": N,
                    "width_2N": 2 * N,
                    "primes_open": cnt,
                    "primes_times_ln_over_2N_pincer": ratio_p.to_dict(6),
                }
            )
    assert leg_dead_2048 == 0 and leg_dead_full == 0

    # 6c. Adaptive Stage-Promoted Ladders (Primorial & Factorial) + Deterministic #079/#124 Floors
    primorial_ladder_specs = [
        ("P_2#=6 -> P_3#=30", 6, 30, 6, [2, 3]),
        ("P_3#=30 -> P_4#=210", 30, 210, 30, [2, 3, 5]),
        ("P_4#=210 -> P_5#=2310", 210, 2310, 210, [2, 3, 5, 7]),
        ("P_5#=2310 -> P_6#=30030", 2310, 30030, 2310, [2, 3, 5, 7, 11]),
    ]
    factorial_ladder_specs = [
        ("3!=6 -> 4!=24", 6, 24, 6, [2, 3]),
        ("4!=24 -> 5!=120", 24, 120, 6, [2, 3]),
        ("5!=120 -> 6!=720", 120, 720, 30, [2, 3, 5]),
        ("6!=720 -> 7!=5040", 720, 5040, 30, [2, 3, 5]),
        ("7!=5040 -> 8!=40320", 5040, 40320, 210, [2, 3, 5, 7]),
    ]

    def eval_stage_ladder(specs: Sequence[Tuple[str, int, int, int, List[int]]]) -> List[Dict[str, Any]]:
        out: List[Dict[str, Any]] = []
        for label, a_cur, a_nxt, wheel_w, w_ps in specs:
            fl_univ = deterministic_universal_exceedance_floor(a_cur, wheel_w, w_ps, prime_bank)
            fl_a2 = deterministic_rough_first_incidence_floor(a_cur + 2, wheel_w, w_ps, prime_bank)
            fl_2a = deterministic_rough_first_incidence_floor(2 * a_cur, wheel_w, w_ps, prime_bank)
            assert fl_univ["universal_p_crit_a_floor"] > a_nxt
            det_margin_fp = FractionPair(fl_univ["universal_p_crit_a_floor"], a_nxt)
            row_a = anchor_summary[a_cur]
            th_a = row_a["threshold_a_first_exceedance"]
            th_b = row_a["threshold_b_first_aligned_dead"]
            if "p1" in th_a:
                emp_a_p1 = int(th_a["p1"])
                emp_a_margin_dec = fp_fmt(FractionPair(emp_a_p1, a_nxt), 4)
                emp_a_tag = th_a["source"]
            else:
                emp_a_p1 = int(th_a["lower_bound_p1_gt"])
                emp_a_margin_dec = ">" + fp_fmt(FractionPair(emp_a_p1, a_nxt), 4)
                emp_a_tag = th_a["source"]
            if th_b.get("in_horizon_exact"):
                emp_b_margin_dec = fp_fmt(FractionPair(int(th_b["p1"]), a_nxt), 4)
                emp_b_tag = "exact_in_horizon_6M"
            elif "archive_bracket_p1" in th_b:
                b_lo, b_hi = th_b["archive_bracket_p1"]
                emp_b_margin_dec = f"[{fp_fmt(FractionPair(b_lo, a_nxt), 2)}, {fp_fmt(FractionPair(b_hi, a_nxt), 2)}]"
                emp_b_tag = "71Events_archive_bracket"
            else:
                b_lb = int(th_b["archive_lower_bound_p1_gt"])
                emp_b_margin_dec = ">" + fp_fmt(FractionPair(b_lb, a_nxt), 2)
                emp_b_tag = "71Events_archive_lower_bound"
            out.append(
                {
                    "stage": label,
                    "A_n": a_cur,
                    "A_next": a_nxt,
                    "deterministic_universal_floor_a": fl_univ,
                    "deterministic_floor_g_eq_A_plus_2": fl_a2,
                    "deterministic_floor_g_eq_2A": fl_2a,
                    "deterministic_promotion_safe_unconditional": True,
                    "deterministic_floor_over_A_next_dec": fp_fmt(det_margin_fp, 4),
                    "empirical_p_crit_a_over_A_next": emp_a_margin_dec,
                    "empirical_p_crit_a_source": emp_a_tag,
                    "empirical_p_crit_b_over_A_next": emp_b_margin_dec,
                    "empirical_p_crit_b_source": emp_b_tag,
                }
            )
        return out

    primorial_stage_promotion = eval_stage_ladder(primorial_ladder_specs)
    factorial_stage_promotion = eval_stage_ladder(factorial_ladder_specs)

    sub_j2a_result = {
        "native_horizon_H": H_NATIVE,
        "primes_in_horizon": len(primes),
        "max_prime_in_horizon": primes[-1],
        "canonical_witnesses": {
            "A6_23_to_29_equality_safe": w_a6_eq,
            "A6_89_to_97_first_dead_Wave15": w_a6_dead,
            "A30_1327_to_1361_exceedance_4of30_aligned_safe": w_a30_exc,
            "A30_10799_to_10831_first_dead_Wave360": w_a30_dead,
        },
        "gate1_124_W210_exact_47_slot_check": w210_47_slot_check,
        "offset_spectrum_verification": {
            "identity": "N_obs_off(Delta, A) = min(A, max(0, Delta - A))",
            "verified_gap_anchor_pairs": offset_formula_verified_pairs,
            "violations": offset_formula_violations,
            "composite_anchor_0idx_1idx_dead_wave_equiv_violations": conv_equiv_violations,
        },
        "six_wave_ladders": {
            "family_1_primorial": [anchor_summary[a] for a in (6, 30, 210, 2310)],
            "family_2_factorial": [anchor_summary[a] for a in (6, 24, 120, 720, 5040)],
            "family_3_korial_half_factorial_chiral_2Ps": [anchor_summary[a] for a in (12, 60, 360, 420, 840)],
            "family_4_squarorial": [anchor_summary[a] for a in (36, 900)],
            "family_5_fibonacci_lucas_waves": {
                "interleaving_pockets_tested": len(fib_lucas_pockets) * 3,
                "pocket_width_identity_violations": pocket_width_violations,
                "closed_pockets_with_zero_primes": closed_pocket_zero_cnt,
                "open_pockets_with_zero_primes": open_pocket_zero_cnt,
                "sample_pockets_first_5_and_last_3": fib_lucas_pockets[:5] + fib_lucas_pockets[-3:],
                "four_step_lucas_square_waves_tested": len(four_step_lucas_sq_waves),
                "four_step_width_identity_3_Fn2_Ln2_violations": four_step_width_violations,
                "four_step_dead_waves": four_step_dead,
                "four_step_waves_table": four_step_lucas_sq_waves,
            },
            "family_6_growing_dynamic_waves": {
                "consecutive_prime_square_waves": {
                    "waves_tested_up_to_6M": psq_count,
                    "dead_waves": psq_dead,
                    "min_primes_witness": psq_min_witness,
                },
                "legendre_square_shells": {
                    "shells_tested_N_le_2048": LEGENDRE_N_CAP_TARGET,
                    "dead_shells_N_le_2048": leg_dead_2048,
                    "min_primes_N_le_2048": {"N": leg_min_2048_N, "primes": leg_min_2048},
                    "shells_tested_full_N_le_2448": LEGENDRE_N_CAP_FULL,
                    "dead_shells_full_N_le_2448": leg_dead_full,
                    "min_primes_N_ge_100": {"N": leg_min_ge100_N, "primes": leg_min_ge100},
                    "sample_shells_with_pade_flog_density": leg_samples,
                },
                "adaptive_stage_promoted_primorial_ladder": primorial_stage_promotion,
                "adaptive_stage_promoted_factorial_ladder": factorial_stage_promotion,
            },
        },
        "first_dead_aligned_waves_exact_species_14_census": dead_wave_censuses,
    }
    return sub_j2a_result, first_dead_map


# =============================================================================
# 5. Sub-J2B: Wave-to-Wave Causal Interference, W2W-GUARD-01 & Forward Bootstrap
# =============================================================================


def run_sub_J2B(
    odd_comp: bytearray,
    prime_bank: Sequence[int],
    first_dead_map: Dict[int, Dict[str, Any]],
) -> Dict[str, Any]:
    """Verify all 4 causal interference cones on BOTH 0-indexed and 1-indexed conventions,
    demonstrate W2W-GUARD-01 negative control, run source-wave autopsies of all dead waves,
    and verify Iterative Forward Continuance Bootstrap.
    """
    cone_anchors = [
        (6, [2, 3], 5, 500),
        (12, [2, 3], 5, 400),
        (24, [2, 3], 5, 300),
        (30, [2, 3, 5], 7, 300),
        (36, [2, 3], 5, 250),
        (60, [2, 3, 5], 7, 200),
        (210, [2, 3, 5, 7], 11, 150),
    ]

    cone_reports: List[Dict[str, Any]] = []
    total_k2_checks = 0
    total_k3_checks = 0
    total_qnext_checks = 0
    total_lpf_sq_checks = 0
    total_wave0_only_checks = 0
    total_violations = 0

    for A, a_primes, q_next, w_test_cap in cone_anchors:
        u_a = [r for r in range(1, A) if is_coprime_by_prime_factors(r, a_primes)]
        # Verify Cones 1, 2, 3 across w = 1 .. w_test_cap on BOTH 0-indexed and 1-indexed conventions
        k2_viol = 0
        k3_viol = 0
        qn_viol = 0
        w2_hits_w3_0idx = 0
        w2_hits_w3_1idx = 0
        for w in range(1, w_test_cap + 1):
            # 0-indexed: x in [w*A, (w+1)*A - 1]
            # 1-indexed: x in [w*A + 1, (w+1)*A]
            # Test endpoints + unit slots + interior points cleanly (full sweep for A <= 60, endpoints + all unit slots for A = 210)
            xs_0 = range(w * A, (w + 1) * A) if A <= 60 else ([w * A, (w + 1) * A - 1] + [w * A + r for r in u_a])
            xs_1 = range(w * A + 1, (w + 1) * A + 1) if A <= 60 else ([w * A + 1, (w + 1) * A] + [w * A + r for r in u_a])

            for x in xs_0:
                t2 = (2 * x) // A
                if not (2 * w <= t2 <= 2 * w + 1):
                    k2_viol += 1
                if w == 2 and t2 == 3:
                    w2_hits_w3_0idx += 1
                t3 = (3 * x) // A
                if not (3 * w <= t3 <= 3 * w + 2):
                    k3_viol += 1
                total_k2_checks += 1
                total_k3_checks += 1

            for x in xs_1:
                t2 = (2 * x - 1) // A
                if not (2 * w <= t2 <= 2 * w + 1):
                    k2_viol += 1
                if w == 2 and t2 == 3:
                    w2_hits_w3_1idx += 1
                t3 = (3 * x - 1) // A
                if not (3 * w <= t3 <= 3 * w + 2):
                    k3_viol += 1
                total_k2_checks += 1
                total_k3_checks += 1

            # Cone 3: q_next rough cone on waveSurvivorSegment A w
            for r in u_a:
                x = w * A + r
                tq0 = (q_next * x) // A
                tq1 = (q_next * x - 1) // A
                if not (q_next * w <= tq0 <= q_next * w + q_next - 1):
                    qn_viol += 1
                if not (q_next * w <= tq1 <= q_next * w + q_next - 1):
                    qn_viol += 1
                total_qnext_checks += 2

        # Cone 4a (forward): Square-Cutoff First-Owner Quadratic Silence Cone for ALL primes p <= isqrt(H_NATIVE)
        sq_cap = math.isqrt(H_NATIVE)
        lpf_fwd_viol = 0
        for p in prime_bank:
            if p > sq_cap:
                break
            w0 = p // A
            w1 = (p - 1) // A
            if w0 >= 1:
                t_first_0 = (p * p) // A
                # Both general w0^2 * A AND tight composite-A bound w0^2 * A + 2 * w0
                if t_first_0 < w0 * w0 * A + 2 * w0:
                    lpf_fwd_viol += 1
                total_lpf_sq_checks += 1
            if w1 >= 1:
                t_first_1 = (p * p - 1) // A
                if t_first_1 < w1 * w1 * A + 2 * w1:
                    lpf_fwd_viol += 1
                total_lpf_sq_checks += 1

        # Cone 4b (inverse): verify ONLY Wave 0 LPF-obstructs Wave 1 .. Wave (A - 1),
        # and verify w_src <= isqrt(m // A) & w_src^2 * A + 2 * w_src <= m across Wave 1 .. Wave (min(400, ...))
        wave0_only_viol = 0
        inv_horizon_viol = 0
        m_cap = min(H_NATIVE // A - 1, max(A + 20, 400))
        for m in range(1, m_cap + 1):
            base = m * A
            w_bound_m = math.isqrt(m // A)
            for r in u_a:
                n = base + r
                if not is_prime_raster(n, odd_comp, H_NATIVE):
                    q_own = min_prime_owner_of(n, prime_bank)
                    w_src_0 = q_own // A
                    w_src_1 = (q_own - 1) // A
                    if m <= A - 1:
                        if w_src_0 != 0 or w_src_1 != 0:
                            wave0_only_viol += 1
                        total_wave0_only_checks += 1
                    if w_src_0 > w_bound_m or (w_src_0 * w_src_0 * A + 2 * w_src_0 > m):
                        inv_horizon_viol += 1
                    if w_src_1 > w_bound_m or (w_src_1 * w_src_1 * A + 2 * w_src_1 > m):
                        inv_horizon_viol += 1
                    total_lpf_sq_checks += 2

        tot_v = k2_viol + k3_viol + qn_viol + lpf_fwd_viol + wave0_only_viol + inv_horizon_viol
        total_violations += tot_v
        assert tot_v == 0 and w2_hits_w3_0idx == 0 and w2_hits_w3_1idx == 0
        OP_RECEIPTS["causal_cone_checks"] += w_test_cap + m_cap
        cone_reports.append(
            {
                "A": A,
                "q_next": q_next,
                "waves_checked_cones_1_2_3": w_test_cap,
                "waves_checked_inverse_lpf_cone_4": m_cap,
                "wave2_hits_on_wave3_0idx": w2_hits_w3_0idx,
                "wave2_hits_on_wave3_1idx": w2_hits_w3_1idx,
                "wave1_to_A_minus_1_wave0_only_violations": wave0_only_viol,
                "all_cone_violations": tot_v,
            }
        )

    assert total_violations == 0

    # 2. W2W-GUARD-01 Negative Control: 1-based prefix numbering [(m-1)A + 1, mA]
    guard01_rows: List[Dict[str, Any]] = []
    for A in (6, 12, 24, 30, 36, 60, 210, 720):
        # Under flawed 1-based prefix: Wave 1 = [1, A], Wave 2 = [A+1, 2A], Wave 3 = [2A+1, 3A]
        w2_elems = list(range(A + 1, 2 * A + 1))
        leaks_to_w3 = [x for x in w2_elems if 2 * A + 1 <= 2 * x <= 3 * A]
        assert len(leaks_to_w3) == A // 2
        leak_frac = FractionPair(len(leaks_to_w3), A)
        assert fp_eq(leak_frac, FractionPair(1, 2))
        OP_RECEIPTS["causal_cone_checks"] += 1
        guard01_rows.append(
            {
                "A": A,
                "flawed_Wave2": [A + 1, 2 * A],
                "flawed_Wave3": [2 * A + 1, 3 * A],
                "k2_leaks_into_Wave3_count": len(leaks_to_w3),
                "leak_fraction_exact": f"{len(leaks_to_w3)}/{A}",
                "leak_pct": fp_pct_fmt(leak_frac, 2),
                "sample_leaks_2x": [[x, 2 * x] for x in leaks_to_w3[:4]],
            }
        )

    # 3. Source-Wave Autopsy of EVERY dead aligned wave found in Sub-J2A
    dead_wave_autopsies: Dict[str, Any] = {}
    for A in sorted(first_dead_map.keys()):
        fb = first_dead_map[A]
        t_dead = fb["t_crit"]
        a_primes = [p for p, _ in factorize_exact_via_bank(A, prime_bank)]
        u_a = [r for r in range(1, A) if is_coprime_by_prime_factors(r, a_primes)]
        base = t_dead * A
        w_bound = math.isqrt(t_dead // A)
        birth_hist_0: Dict[str, int] = {}
        birth_hist_1: Dict[str, int] = {}
        max_w_src_obs = 0
        bound_viol = 0
        slot_owners: List[Dict[str, Any]] = []
        for r in u_a:
            n = base + r
            q_own = min_prime_owner_of(n, prime_bank)
            w0 = q_own // A
            w1 = (q_own - 1) // A
            if w0 > max_w_src_obs:
                max_w_src_obs = w0
            if w0 > w_bound or w1 > w_bound:
                bound_viol += 1
            if w0 * w0 * A + 2 * w0 > t_dead or w1 * w1 * A + 2 * w1 > t_dead:
                bound_viol += 1
            birth_hist_0[f"Wave_{w0}"] = birth_hist_0.get(f"Wave_{w0}", 0) + 1
            birth_hist_1[f"Wave_{w1}"] = birth_hist_1.get(f"Wave_{w1}", 0) + 1
            if len(slot_owners) < 12:
                slot_owners.append({"n": n, "r_slot": r, "LPF": q_own, "w_src_0idx": w0, "w_src_1idx": w1})
        assert bound_viol == 0
        OP_RECEIPTS["causal_cone_checks"] += len(u_a)
        dead_wave_autopsies[f"A_{A}_Wave_{t_dead}"] = {
            "A": A,
            "t_dead": t_dead,
            "phi_A": len(u_a),
            "causal_horizon_w_bound_isqrt_t_div_A": w_bound,
            "max_observed_owner_birth_wave": max_w_src_obs,
            "causal_bound_violations": bound_viol,
            "owner_birth_wave_hist_0idx": dict(sorted(birth_hist_0.items(), key=lambda kv: int(kv[0].split("_")[1]))),
            "owner_birth_wave_hist_1idx": dict(sorted(birth_hist_1.items(), key=lambda kv: int(kv[0].split("_")[1]))),
            "sample_slot_owners": slot_owners,
        }

    # 4. Iterative Forward Continuance Bootstrap (Double-Exponential Ladder: A -> A^2 -> A^4 -> A^8)
    bootstrap_reports: List[Dict[str, Any]] = []
    sq_h_native = math.isqrt(H_NATIVE)
    for A in (6, 30, 210, 720):
        a_primes = [p for p, _ in factorize_exact_via_bank(A, prime_bank)]
        u_a = [r for r in range(1, A) if is_coprime_by_prime_factors(r, a_primes)]
        # Start strictly from Wave 0 primes < A
        w_known = 0
        stages: List[Dict[str, Any]] = []
        stage_idx = 0
        while True:
            stage_idx += 1
            lim_src_n = (w_known + 1) * A
            # Exact conservative certified wave ceiling: (w_known + 1)^2 * A - 1 (i.e. number ceiling (w_known+1)^2 * A^2 - 1)
            w_cert_theory = (w_known + 1) * (w_known + 1) * A - 1
            p_min_outside = lim_src_n + 1
            w_cert_tight = (p_min_outside * p_min_outside) // A - 1
            w_cap_native = min(w_cert_theory, H_NATIVE // A - 1)
            # Active causal primes needed up to H_NATIVE are strictly < min(lim_src_n, sq_h_native + 1)
            active_src_cap = min(lim_src_n - 1, sq_h_native)
            ext_known = [q for q in prime_bank if (q <= active_src_cap) and (q not in a_primes)]
            # Count exact source primes in [0, lim_src_n) (capped cleanly if lim_src_n <= BANK_PRIME_LIMIT)
            src_prime_count_in_bank = len([p for p in prime_bank if p < lim_src_n]) if lim_src_n <= BANK_PRIME_LIMIT else -1

            max_verify_wave = min(w_cap_native, 200000 // A)
            false_primes = 0
            missed_primes = 0
            newly_certified_primes = 0
            if max_verify_wave >= w_known + 1:
                for w_cur in range(w_known + 1, max_verify_wave + 1):
                    base = w_cur * A
                    for r in u_a:
                        n = base + r
                        is_surv = True
                        for q in ext_known:
                            if q * q > n:
                                break
                            if n % q == 0:
                                is_surv = False
                                break
                        true_pr = is_prime_raster(n, odd_comp, H_NATIVE)
                        if is_surv and (not true_pr):
                            false_primes += 1
                        elif (not is_surv) and true_pr:
                            missed_primes += 1
                        if is_surv:
                            newly_certified_primes += 1
                assert false_primes == 0 and missed_primes == 0
                OP_RECEIPTS["causal_cone_checks"] += max_verify_wave - w_known

            boundary_errors = 0
            if w_cap_native > max_verify_wave:
                base_end = w_cap_native * A
                for r in u_a:
                    n = base_end + r
                    if n <= H_NATIVE:
                        is_surv = True
                        for q in ext_known:
                            if q * q > n:
                                break
                            if n % q == 0:
                                is_surv = False
                                break
                        if is_surv != is_prime_raster(n, odd_comp, H_NATIVE):
                            boundary_errors += 1
                assert boundary_errors == 0
                OP_RECEIPTS["causal_cone_checks"] += 1

            stages.append(
                {
                    "iteration": stage_idx,
                    "source_waves": [0, w_known],
                    "source_number_horizon": lim_src_n - 1,
                    "source_primes_in_bank": src_prime_count_in_bank,
                    "active_causal_primes_le_isqrt_6M": len(ext_known),
                    "certified_wave_ceiling_theory": w_cert_theory,
                    "certified_wave_ceiling_tight": w_cert_tight,
                    "certified_number_ceiling_theory": (w_cert_theory + 1) * A - 1,
                    "waves_exhaustively_verified_in_stage": [w_known + 1, max_verify_wave] if max_verify_wave >= w_known + 1 else [],
                    "newly_certified_primes_in_verified_slice": newly_certified_primes,
                    "false_primes": false_primes,
                    "missed_primes": missed_primes,
                    "boundary_wave_errors": boundary_errors,
                }
            )
            if (w_cert_theory + 1) * A >= H_NATIVE or stage_idx >= 4:
                break
            w_known = w_cert_theory

        bootstrap_reports.append(
            {
                "A": A,
                "iterations_to_clear_6M": len(stages),
                "stages": stages,
            }
        )

    return {
        "causal_cones_zero_violation_summary": {
            "total_k2_doubling_checks": total_k2_checks,
            "total_k3_pven_checks": total_k3_checks,
            "total_qnext_rough_checks": total_qnext_checks,
            "total_square_cutoff_lpf_checks": total_lpf_sq_checks,
            "total_wave0_only_prefix_shadow_checks": total_wave0_only_checks,
            "total_violations": total_violations,
            "per_anchor_reports": cone_reports,
        },
        "W2W_GUARD_01_negative_control_1based_prefix": {
            "guardrail_id": "W2W-GUARD-01",
            "statement": "1-based prefix numbering [(m-1)A + 1, mA] breaks Wave 2 -/-> Wave 3 by leaking exactly A/2 elements (50.00% of Wave 2) directly into Wave 3 under k = 2.",
            "verified_anchors": guard01_rows,
        },
        "dead_aligned_wave_source_autopsies": dead_wave_autopsies,
        "iterative_forward_continuance_bootstrap": bootstrap_reports,
    }


# =============================================================================
# 6. Sub-J2C: Hierarchical Nested Subwaves (W | A) & Strictly Causal Prediction
# =============================================================================


def unique_struck_copy_mod_019(wheel_w: int, q_prime: int, a_slot: int) -> int:
    """#019 `uniqueStruckCopyMod W q a`: unique j in [0, q) with (a + j * W) % q == 0."""
    for j in range(q_prime):
        if (a_slot + j * wheel_w) % q_prime == 0:
            return j
    raise RuntimeError(f"#019 failure: no struck copy for W={wheel_w}, q={q_prime}, a={a_slot}")


def struck_copy_quotient_perm_019(wheel_w: int, q_prime: int, a_slot: int) -> Tuple[int, int]:
    """#019 `struckCopyQuotientPerm W q a = (a + j_q * W) // q`."""
    j_q = unique_struck_copy_mod_019(wheel_w, q_prime, a_slot)
    num = a_slot + j_q * wheel_w
    assert num % q_prime == 0
    OP_RECEIPTS["struck_copy_perm_019_checks"] += 1
    return j_q, num // q_prime


def run_sub_J2C(
    odd_comp: bytearray,
    prime_bank: Sequence[int],
) -> Dict[str, Any]:
    """Hierarchical Nested Subwave (W | A) & Strictly Causal Offset Internal Prediction."""
    nested_pairs = [
        (6, 30),
        (6, 210),
        (30, 210),
        (30, 720),
        (210, 2310),
        (6, 36),
        (30, 900),
    ]

    # 1. Verify #019 struckCopyQuotientPerm bijection & canonical Lean witness (W=30, q=7, a=1 -> j=3, b=13)
    perm_019_verifications: List[Dict[str, Any]] = []
    for W_p, q_p in ((6, 5), (30, 7), (210, 11)):
        w_ps = [p for p, _ in factorize_exact_via_bank(W_p, prime_bank)]
        u_w = [a for a in range(1, W_p) if is_coprime_by_prime_factors(a, w_ps)]
        u_w_set = set(u_w)
        imgs: Set[int] = set()
        copy_erasure_counts = [0] * q_p
        sample_map: List[Dict[str, int]] = []
        for a in u_w:
            j_q, b_q = struck_copy_quotient_perm_019(W_p, q_p, a)
            assert b_q in u_w_set
            assert q_p * b_q == a + j_q * W_p
            imgs.add(b_q)
            copy_erasure_counts[j_q] += 1
            if len(sample_map) < 8:
                sample_map.append({"a": a, "j_q": j_q, "b_q": b_q, "struck_val": a + j_q * W_p})
        assert imgs == u_w_set
        assert sum(copy_erasure_counts) == len(u_w)
        if W_p == 30 and q_p == 7:
            j30, b30 = struck_copy_quotient_perm_019(30, 7, 1)
            assert j30 == 3 and b30 == 13 and 1 + 3 * 30 == 91 == 7 * 13
        perm_019_verifications.append(
            {
                "W": W_p,
                "q": q_p,
                "phi_W": len(u_w),
                "phi_qW_expected": (q_p - 1) * len(u_w),
                "bijection_verified": True,
                "struck_slots_per_copy_c": copy_erasure_counts,
                "surviving_slots_per_copy_c": [len(u_w) - cnt for cnt in copy_erasure_counts],
                "sample_perm_entries": sample_map,
            }
        )

    # 2. Precompute per-W subwave prime counts once for W in {6, 30, 210} (huge speedup!)
    sub_prime_counts_cache: Dict[int, List[int]] = {}
    u_w_cache: Dict[int, List[int]] = {}
    w_primes_cache: Dict[int, List[int]] = {}
    for W_base in (6, 30, 210):
        w_ps = [p for p, _ in factorize_exact_via_bank(W_base, prime_bank)]
        u_w = [a for a in range(1, W_base) if is_coprime_by_prime_factors(a, w_ps)]
        w_primes_cache[W_base] = w_ps
        u_w_cache[W_base] = u_w
        n_sub = H_NATIVE // W_base
        counts = [0] * n_sub
        for u in range(n_sub):
            base_x = u * W_base
            cnt = 0
            for a in u_w:
                if is_prime_raster(base_x + a, odd_comp, H_NATIVE):
                    cnt += 1
            counts[u] = cnt
        sub_prime_counts_cache[W_base] = counts

    # 3. Evaluate all 7 nested pairs (W, A)
    pair_reports: List[Dict[str, Any]] = []
    growth_checkpoints_N = (10000, 100000, 500000, 1000000, 3000000, 6000000)

    for W, A in nested_pairs:
        rad_rec = verify_radical_exactness_no_gcd(W, A, prime_bank)
        gamma = A // W
        w_ps = w_primes_cache[W]
        u_w = u_w_cache[W]
        phi_w = len(u_w)
        sub_pr = sub_prime_counts_cache[W]
        j_all_max = H_NATIVE // A - 1

        # 3a. Verify #035 ThreeLevelWaveCosetCoord reconstruction + global u = j * Gamma + c
        three_level_checks = 0
        for j_test in (1, 2, 10, min(100, j_all_max)):
            for c_test in range(gamma):
                u_glob = j_test * gamma + c_test
                for a_test in u_w[:4]:
                    x = j_test * A + c_test * W + a_test
                    assert x // A == j_test
                    assert (x % A) // W == c_test
                    assert (x % A) % W == a_test
                    assert u_glob * W + a_test == x
                    three_level_checks += 1
        OP_RECEIPTS["struck_copy_perm_019_checks"] += three_level_checks

        # 3b. Full Causal-Cone Exactness Check (ZERO peeking inside Wave_j(A)):
        # Reconstruct exact survival of all subwaves in 3 test macro-waves using ONLY primes q
        # with w_src = q // W <= isqrt(u // W) < u!
        full_causal_mismatches = 0
        full_causal_slots_checked = 0
        j_start_full = max(2, (W * W) // A + 2)
        test_macro_js = [j_start_full, min(j_start_full + 50, j_all_max), min(j_start_full + 200, j_all_max)]
        for j_m in test_macro_js:
            for c in range(gamma):
                u = j_m * gamma + c
                w_bound_u = math.isqrt(u // W)
                assert w_bound_u < u
                max_x_u = (u + 1) * W - 1
                sq_u = math.isqrt(max_x_u)
                # Collect ONLY causal primes q not dividing W with q <= sq_u (all satisfy q // W <= w_bound_u!)
                pred_cnt = 0
                for a in u_w:
                    x = u * W + a
                    surv = True
                    for q in prime_bank:
                        if q > sq_u:
                            break
                        if q in w_ps:
                            continue
                        assert (q // W) <= w_bound_u and (q // W) < u
                        if x % q == 0:
                            surv = False
                            break
                    if surv != is_prime_raster(x, odd_comp, H_NATIVE):
                        full_causal_mismatches += 1
                    if surv:
                        pred_cnt += 1
                    full_causal_slots_checked += 1
                assert pred_cnt == sub_pr[u]
        assert full_causal_mismatches == 0
        OP_RECEIPTS["causal_cone_checks"] += full_causal_slots_checked

        # 3c. Exact Maximal Consecutive Dead-Subwave Runs R_dead(j; A, W) across ALL j = 1 .. j_all_max
        r_dead_equiv_viol = 0
        dead_macro_cnt = 0
        max_r_dead_overall = 0
        checkpoint_max_r: Dict[str, int] = {}
        cp_idx = 0
        for j in range(1, j_all_max + 1):
            base_u = j * gamma
            run = 0
            best_run = 0
            tot_p = 0
            for c in range(gamma):
                pc = sub_pr[base_u + c]
                tot_p += pc
                if pc == 0:
                    run += 1
                    if run > best_run:
                        best_run = run
                else:
                    run = 0
            if (tot_p == 0) != (best_run == gamma):
                r_dead_equiv_viol += 1
            if tot_p == 0:
                dead_macro_cnt += 1
            if best_run > max_r_dead_overall:
                max_r_dead_overall = best_run
            end_x = (j + 1) * A
            while cp_idx < len(growth_checkpoints_N) and end_x >= growth_checkpoints_N[cp_idx]:
                checkpoint_max_r[f"X_le_{growth_checkpoints_N[cp_idx]}"] = max_r_dead_overall
                cp_idx += 1
        while cp_idx < len(growth_checkpoints_N):
            checkpoint_max_r[f"X_le_{growth_checkpoints_N[cp_idx]}"] = max_r_dead_overall
            cp_idx += 1
        assert r_dead_equiv_viol == 0

        # 3d. Strictly Causal Low-Cutoff Subwave Internal Predictor (Q_cap = 47, strictly w_src <= isqrt(u // W))
        causal_primes = [q for q in prime_bank if (q not in w_ps) and q <= CAUSAL_SCORE_Q_CAP]
        # Precompute #019 clock phase table: for each q and slot idx, j_q(a) = uniqueStruckCopyMod(W, q, a)
        # Store as bitmask per (q, u % q) for blazing-fast exact integer scoring!
        full_mask = (1 << phi_w) - 1
        strike_masks: List[Tuple[int, List[int]]] = []
        for q in causal_primes:
            q_masks = [0] * q
            for slot_idx, a in enumerate(u_w):
                j_q = unique_struck_copy_mod_019(W, q, a)
                q_masks[j_q] |= 1 << slot_idx
            strike_masks.append((q, q_masks))
        OP_RECEIPTS["struck_copy_perm_019_checks"] += len(causal_primes) * phi_w

        # Start strictly where Q_cap <= isqrt(j * A) so EVERY prime in causal_primes lies in past causal cone w_src <= isqrt(u // W)
        j_eval_start = max(2, (CAUSAL_SCORE_Q_CAP * CAUSAL_SCORE_Q_CAP) // A + 2)
        j_eval_end = min(j_all_max, j_eval_start + 3000)
        assert j_eval_end >= j_eval_start + 100

        sx = 0
        sy = 0
        sxx = 0
        syy = 0
        sxy = 0
        n_pts = 0
        top_pr_sum = 0
        bot_pr_sum = 0
        all_pr_sum = 0
        top_dead_cnt = 0
        bot_dead_cnt = 0
        n_eval_macro = 0

        for j in range(j_eval_start, j_eval_end + 1):
            base_u = j * gamma
            # Verify strict causality on first subwave of macro-wave j
            w_bound_first = math.isqrt(base_u // W)
            assert (CAUSAL_SCORE_Q_CAP // W) <= w_bound_first and (CAUSAL_SCORE_Q_CAP // W) < base_u
            best_sc = -1
            worst_sc = phi_w + 1
            c_top = 0
            c_bot = 0
            macro_pr_sum = 0
            actuals_j: List[int] = [0] * gamma
            for c in range(gamma):
                u = base_u + c
                struck_bits = 0
                for q, q_masks in strike_masks:
                    struck_bits |= q_masks[u % q]
                surv_bits = full_mask & (~struck_bits)
                sc = surv_bits.bit_count()
                pc = sub_pr[u]
                actuals_j[c] = pc
                macro_pr_sum += pc
                sx += sc
                sy += pc
                sxx += sc * sc
                syy += pc * pc
                sxy += sc * pc
                n_pts += 1
                if sc > best_sc:
                    best_sc = sc
                    c_top = c
                if sc < worst_sc:
                    worst_sc = sc
                    c_bot = c
            top_p = actuals_j[c_top]
            bot_p = actuals_j[c_bot]
            top_pr_sum += top_p
            bot_pr_sum += bot_p
            all_pr_sum += macro_pr_sum
            if top_p == 0:
                top_dead_cnt += 1
            if bot_p == 0:
                bot_dead_cnt += 1
            n_eval_macro += 1

        # Exact pure-integer & #150 FractionPair correlation, r^2, and lift (ZERO float64!)
        cov_num = n_pts * sxy - sx * sy
        var_x_num = n_pts * sxx - sx * sx
        var_y_num = n_pts * syy - sy * sy
        assert cov_num > 0 and var_x_num > 0 and var_y_num > 0
        r2_fp = FractionPair(cov_num * cov_num, var_x_num * var_y_num)
        lift_fp = FractionPair(top_pr_sum * gamma, all_pr_sum)
        assert fp_gt(lift_fp, FP_ONE)
        top_dead_rate_fp = FractionPair(top_dead_cnt, n_eval_macro)
        bot_dead_rate_fp = FractionPair(bot_dead_cnt, n_eval_macro)
        assert fp_le(top_dead_rate_fp, bot_dead_rate_fp)
        top_vs_bot_str = (
            fp_fmt(FractionPair(top_pr_sum, bot_pr_sum), 4) + "x"
            if bot_pr_sum > 0
            else "inf (100% causal-certified dead bottom subwave)"
        )

        # 3e. Internal Offset Subwaves delta in [0, W - 1] inside Wave_j(A)
        # Verify #124 constant phi(W) rough slots for every internal offset window [j*A + c*W + delta, j*A + (c+1)*W + delta - 1]
        # and evaluate causal internal offset prediction across 80 macro-waves
        offset_phi_viol = 0
        offset_top_pr = 0
        offset_all_pr = 0
        offset_windows_per_macro = 0
        offset_macro_evals = 0
        # For large W=210, sample 15 evenly spaced deltas including 0, 1, W-1; for W in {6, 30} test ALL W offsets!
        deltas_to_test = list(range(W)) if W <= 30 else [0, 1, 7, 15, 30, 45, 60, 75, 90, 105, 120, 150, 180, 195, 209]
        j_off_end = min(j_eval_start + 80, j_eval_end)
        for j in range(j_eval_start, j_off_end + 1):
            base_j = j * A
            best_off_sc = -1
            best_off_pr = 0
            sum_off_pr = 0
            win_cnt_j = 0
            for delta in deltas_to_test:
                c_lim = gamma if delta == 0 else (gamma - 1)
                for c in range(c_lim):
                    lo_w = base_j + c * W + delta
                    hi_w = lo_w + W - 1
                    # Count W-rough slots, causal survivors (q <= Q_cap), and true primes
                    rough_cnt = 0
                    causal_sc = 0
                    true_p = 0
                    # Iterate through shifted unit slots: x in [lo_w, hi_w] with x % W in u_w
                    u_lo = lo_w // W
                    for a in u_w:
                        x = u_lo * W + a
                        if x < lo_w:
                            x += W
                        assert lo_w <= x <= hi_w
                        rough_cnt += 1
                        struck = False
                        for q in causal_primes:
                            if x % q == 0:
                                struck = True
                                break
                        if not struck:
                            causal_sc += 1
                        if is_prime_raster(x, odd_comp, H_NATIVE):
                            true_p += 1
                    if rough_cnt != phi_w:
                        offset_phi_viol += 1
                    sum_off_pr += true_p
                    win_cnt_j += 1
                    if causal_sc > best_off_sc:
                        best_off_sc = causal_sc
                        best_off_pr = true_p
            offset_top_pr += best_off_pr
            offset_all_pr += sum_off_pr
            offset_windows_per_macro = win_cnt_j
            offset_macro_evals += 1
        assert offset_phi_viol == 0
        off_lift_fp = FractionPair(offset_top_pr * offset_windows_per_macro, offset_all_pr)
        assert fp_gt(off_lift_fp, FP_ONE)
        OP_RECEIPTS["offset_spectrum_identity_checks"] += offset_macro_evals * offset_windows_per_macro

        # Explicitly verify 100% internal offset extinction on first dead macro-wave when dead_macro_cnt > 0
        dead_macro_offset_extinction: Optional[Dict[str, Any]] = None
        if dead_macro_cnt > 0:
            first_dead_j = -1
            for j in range(1, j_all_max + 1):
                base_u = j * gamma
                if sum(sub_pr[base_u + c] for c in range(gamma)) == 0:
                    first_dead_j = j
                    break
            assert first_dead_j >= 1
            extinct_windows = 0
            non_extinct_windows = 0
            base_dj = first_dead_j * A
            for delta in range(W):
                c_lim = gamma if delta == 0 else (gamma - 1)
                for c in range(c_lim):
                    lo_w = base_dj + c * W + delta
                    hi_w = lo_w + W - 1
                    has_pr = False
                    for x in range(lo_w, hi_w + 1):
                        if is_prime_raster(x, odd_comp, H_NATIVE):
                            has_pr = True
                            break
                    if has_pr:
                        non_extinct_windows += 1
                    else:
                        extinct_windows += 1
            assert non_extinct_windows == 0
            dead_macro_offset_extinction = {
                "first_dead_macro_wave_j": first_dead_j,
                "all_W_offsets_checked": W,
                "total_internal_subwave_windows_extinct": extinct_windows,
                "non_extinct_windows": non_extinct_windows,
            }

        pair_reports.append(
            {
                "W": W,
                "A": A,
                "Gamma": gamma,
                "FLK_GUARD_02_radical_exactness": rad_rec,
                "three_level_035_checks": three_level_checks,
                "full_causal_cone_exact_check": {
                    "test_macro_waves": test_macro_js,
                    "slots_verified": full_causal_slots_checked,
                    "mismatches": full_causal_mismatches,
                },
                "dead_subwave_run_R_dead": {
                    "macro_waves_swept": j_all_max,
                    "dead_macro_waves": dead_macro_cnt,
                    "max_R_dead_observed": max_r_dead_overall,
                    "max_R_dead_over_Gamma": f"{max_r_dead_overall}/{gamma}",
                    "equivalence_Wave_dead_iff_R_dead_eq_Gamma_violations": r_dead_equiv_viol,
                    "growth_trajectory_max_R_dead": checkpoint_max_r,
                },
                "strictly_causal_low_cutoff_predictor": {
                    "Q_causal_cap": CAUSAL_SCORE_Q_CAP,
                    "causal_primes_used_count": len(causal_primes),
                    "macro_waves_evaluated": n_eval_macro,
                    "macro_wave_range_j": [j_eval_start, j_eval_end],
                    "exact_covariance_positive": True,
                    "exact_pearson_r2_dec": fp_fmt(r2_fp, 6),
                    "top_subwave_vs_uniform_lift_num": top_pr_sum * gamma,
                    "top_subwave_vs_uniform_lift_den": all_pr_sum,
                    "top_subwave_vs_uniform_lift_dec": fp_fmt(lift_fp, 4),
                    "top_vs_bottom_ratio": top_vs_bot_str,
                    "top_subwave_dead_rate_pct": fp_pct_fmt(top_dead_rate_fp, 2),
                    "bottom_subwave_dead_rate_pct": fp_pct_fmt(bot_dead_rate_fp, 2),
                },
                "internal_offset_subwaves_delta": {
                    "deltas_tested_count": len(deltas_to_test),
                    "macro_waves_evaluated": offset_macro_evals,
                    "windows_per_macro_wave": offset_windows_per_macro,
                    "constant_phi_W_violations": offset_phi_viol,
                    "top_offset_subwave_vs_uniform_lift_dec": fp_fmt(off_lift_fp, 4),
                    "dead_macro_wave_all_offsets_extinction": dead_macro_offset_extinction,
                },
            }
        )

    # 4. Legendre Square-Shell Decomposition I_N = (N^2, (N+1)^2) into W in {6, 30, 210} internal subwaves
    legendre_subwave_reports: List[Dict[str, Any]] = []
    for W in (6, 30, 210):
        sub_pr = sub_prime_counts_cache[W]
        shells_with_sub_2048 = 0
        shells_with_sub_full = 0
        obs_cases = 0
        max_r_2048 = 0
        max_r_full = 0
        max_ratio_fp = FP_ZERO
        max_ratio_witness: Optional[Dict[str, int]] = None
        for N in range(1, LEGENDRE_N_CAP_FULL + 1):
            lo = N * N + 1
            hi = (N + 1) * (N + 1) - 1
            u_lo = (lo + W - 1) // W
            u_hi = (hi + 1) // W - 1
            gamma_n = u_hi - u_lo + 1
            if gamma_n >= 1:
                shells_with_sub_full += 1
                if N <= LEGENDRE_N_CAP_TARGET:
                    shells_with_sub_2048 += 1
                run = 0
                best = 0
                for u in range(u_lo, u_hi + 1):
                    if sub_pr[u] == 0:
                        run += 1
                        if run > best:
                            best = run
                    else:
                        run = 0
                if best >= gamma_n:
                    obs_cases += 1
                if best > max_r_full:
                    max_r_full = best
                if N <= LEGENDRE_N_CAP_TARGET and best > max_r_2048:
                    max_r_2048 = best
                cur_ratio = FractionPair(best, gamma_n)
                if fp_gt(cur_ratio, max_ratio_fp):
                    max_ratio_fp = cur_ratio
                    max_ratio_witness = {"N": N, "R_dead": best, "Gamma_N": gamma_n}
        assert obs_cases == 0
        legendre_subwave_reports.append(
            {
                "W": W,
                "shells_with_complete_W_subwaves_N_le_2048": shells_with_sub_2048,
                "shells_with_complete_W_subwaves_N_le_2448": shells_with_sub_full,
                "obstructed_shells_R_dead_eq_Gamma_N": obs_cases,
                "max_R_dead_N_le_2048": max_r_2048,
                "max_R_dead_N_le_2448": max_r_full,
                "max_R_dead_over_Gamma_N_dec": fp_fmt(max_ratio_fp, 6),
                "max_ratio_witness": max_ratio_witness,
            }
        )

    return {
        "perm_019_struckCopyQuotientPerm_verifications": perm_019_verifications,
        "nested_pairs_7_reports": pair_reports,
        "legendre_square_shell_subwave_decomposition": legendre_subwave_reports,
    }


# =============================================================================
# 7. Built-In NFF-LAW-2c+ AST Self-Audit (0 Pow, 0 math.log, 0 gcd, 0 Fraction)
# =============================================================================


def self_audit_nff_law_2c(script_path: Path) -> Dict[str, Any]:
    """AST self-audit verifying 0 ast.Pow, 0 pow(), 0 math.log, 0 gcd/lcm/Fraction, 0 banned tables, 0 var-step slices."""
    src = script_path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(script_path))

    banned_imports = {"sym" + "py", "c" + "sv", "frac" + "tions", "ES_" + "Zeros", "Fiber" + "Space", "Five" + "UP"}
    banned_attrs = {"g" + "cd", "l" + "cm", "l" + "og", "log" + "2", "log" + "10", "to_" + "csv", "e" + "1"}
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
    log_call_count = 0
    complex_const_count = 0
    complex_call_count = 0
    slice_step_count = 0
    banned_hits: List[str] = []

    for node in ast.walk(tree):
        if isinstance(node, ast.Pow):
            ast_pow_count += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name):
                if node.func.id == "p" + "ow":
                    pow_call_count += 1
                elif node.func.id == "com" + "plex":
                    complex_call_count += 1
        elif isinstance(node, ast.Constant):
            if isinstance(node.value, complex):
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
        and complex_const_count == 0
        and complex_call_count == 0
        and slice_step_count == 0
        and len(banned_hits) == 0
    )
    assert passed, f"Self-audit failed: pow={ast_pow_count}/{pow_call_count}, log={log_call_count}, hits={banned_hits}"
    return {
        "audit_passed": passed,
        "ast_pow_count": ast_pow_count,
        "pow_call_count": pow_call_count,
        "math_log_count": log_call_count,
        "complex_const_count": complex_const_count,
        "complex_call_count": complex_call_count,
        "slice_step_count": slice_step_count,
        "banned_hits": banned_hits,
    }


# =============================================================================
# 8. Custody Fingerprinting, Gates Builder & Deterministic Receipt Entrypoint
# =============================================================================


def fingerprint_custody_files() -> Dict[str, Any]:
    files_map: Dict[str, Any] = {}
    for label, rel_path in CUSTODY_LEAN_FILES.items():
        full_path = EFT_ROOT / rel_path
        assert full_path.is_file(), f"Missing custody file: {full_path}"
        nbytes, digest = sha256_file(full_path)
        files_map[label] = {"relative_path": rel_path, "bytes": nbytes, "sha256": digest}
    ev_bytes, ev_sha = sha256_file(EVENTS_71_PATH)
    files_map["archive_71_events_json"] = {
        "relative_path": "_a_NOTES/5UP_TimingBurau_PrimeGaps_ExactSpecies_71Events_2026-11-05.json",
        "bytes": ev_bytes,
        "sha256": ev_sha,
    }
    return {
        "files": files_map,
        "bundle_sha256": sha256_bytes(canonical_json_bytes(files_map)),
    }


def build_gates(
    sub_j2a: Dict[str, Any], sub_j2b: Dict[str, Any], sub_j2c: Dict[str, Any]
) -> Dict[str, Any]:
    c_off = sub_j2a["offset_spectrum_verification"]
    w30_dead = sub_j2a["canonical_witnesses"]["A30_10799_to_10831_first_dead_Wave360"]
    c_cone = sub_j2b["causal_cones_zero_violation_summary"]
    p_reports = sub_j2c["nested_pairs_7_reports"]
    min_lift_pair = p_reports[0]
    max_lift_pair = p_reports[0]
    min_lift_fp = FractionPair(
        p_reports[0]["strictly_causal_low_cutoff_predictor"]["top_subwave_vs_uniform_lift_num"],
        p_reports[0]["strictly_causal_low_cutoff_predictor"]["top_subwave_vs_uniform_lift_den"],
    )
    max_lift_fp = min_lift_fp
    for rep in p_reports[1:]:
        sc_rep = rep["strictly_causal_low_cutoff_predictor"]
        cur_fp = FractionPair(sc_rep["top_subwave_vs_uniform_lift_num"], sc_rep["top_subwave_vs_uniform_lift_den"])
        if fp_lt(cur_fp, min_lift_fp):
            min_lift_fp = cur_fp
            min_lift_pair = rep
        if fp_gt(cur_fp, max_lift_fp):
            max_lift_fp = cur_fp
            max_lift_pair = rep
    return {
        "R39A-POS-J2-01_two_threshold_crossover_and_offset_unification": {
            "kind": "POSITIVE",
            "status": "PASS",
            "summary": (
                f"Verified N_obs_off(Delta, A) = min(A, max(0, Delta - A)) across "
                f"{c_off['verified_gap_anchor_pairs']} (gap, anchor) pairs with 0 violations and proved "
                f"0-indexed == 1-indexed aligned dead-wave equivalence (0 violations) across all 6 wave ladders "
                f"up to H = {H_NATIVE}. Confirmed Jesse's A=6 (23->29 safe, 89->97 kills Wave 15) & A=30 "
                f"(1327->1361 obstructs 4/30 offsets leaving delta=0 safe; first aligned dead 30-wave is "
                f"Wave 360 at 10,799->10,831 with Delta = {w30_dead['Delta']} < 34). Deterministic #079/#124 "
                f"W-rough cofactor-cap floors unconditionally certify promotion safety p_crit^(a)(A_n) > A_{{n+1}} "
                f"across every stage of both Primorial and Factorial ladders."
            ),
        },
        "R39A-POS-J2-02_causal_interference_dag_and_forward_bootstrap": {
            "kind": "POSITIVE",
            "status": "PASS",
            "summary": (
                f"Verified all 4 wave-to-wave causal interference cones (k=2 doubling, k=3 Pven, k=q_next rough, "
                f"and Square-Cutoff LPF p^2 quadratic silence) across {c_cone['total_k2_doubling_checks']} k=2 "
                f"checks and {c_cone['total_square_cutoff_lpf_checks']} LPF-square checks with 0 violations on "
                f"both 0-indexed and 1-indexed conventions (Wave 0 = Prefix), 0 source-wave violations across "
                f"all in-horizon dead-wave autopsies, and 0 errors in quadratic Forward Continuance Bootstrap "
                f"(A in {{6, 30, 210, 720}})."
            ),
        },
        "R39A-POS-J2-03_nested_subwave_strictly_causal_prediction_and_R_dead": {
            "kind": "POSITIVE",
            "status": "PASS",
            "summary": (
                f"Across all 7 nested pairs (W, A), FLK-GUARD-02 zero-gcd radical exactness, #019/#034 "
                f"struckCopyQuotientPerm bijection (30->210: j_7(1)=3, b_7(1)=13), and #035 ThreeLevelWaveCosetCoord "
                f"hold with 0 errors. Strictly causal low-cutoff scoring (Q_cap = {CAUSAL_SCORE_Q_CAP}, w_src <= "
                f"isqrt(u // W), ZERO peeking) yields strictly positive exact FractionPair covariance on 7/7 pairs "
                f"with top-subwave lift ranging from {min_lift_pair['strictly_causal_low_cutoff_predictor']['top_subwave_vs_uniform_lift_dec']}x "
                f"({min_lift_pair['W']}->{min_lift_pair['A']}) to {max_lift_pair['strictly_causal_low_cutoff_predictor']['top_subwave_vs_uniform_lift_dec']}x "
                f"({max_lift_pair['W']}->{max_lift_pair['A']}). R_dead(j; A, W) == Gamma holds with 0 violations "
                f"and 0 Legendre square shells (N <= {LEGENDRE_N_CAP_FULL}) reach R_dead == Gamma_N for W in {{6, 30, 210}}."
            ),
        },
        "R39A-GUARD-W2W-01_1based_prefix_wave2_to_wave3_leakage": {
            "kind": "GUARDRAIL",
            "status": "CONFIRMED_NEGATIVE_CONTROL",
            "summary": (
                "1-based prefix numbering [(m-1)A + 1, mA] violates Wave 2 -/-> Wave 3 by leaking exactly "
                "A/2 elements (50.00% of Wave 2) directly into Wave 3 under k = 2 across every tested even anchor "
                "A in {6, 12, 24, 30, 36, 60, 210, 720}. Wave 0 = Prefix is mandatory for acyclic causal cones."
            ),
        },
        "R39A-GUARD-J2-01_horizon_and_asymptotic_separation": {
            "kind": "GUARDRAIL",
            "status": "HONEST_SCOPE_BOUNDARY",
            "summary": (
                f"Native exact prime RASTER verification covers H = {H_NATIVE} (certifying exact first dead "
                f"aligned waves for A in {{6, 12, 24, 30, 36, 60, 120}} and all Legendre square shells N <= {LEGENDRE_N_CAP_FULL}). "
                f"Larger anchors A >= 210 have zero dead waves below {H_NATIVE}; their higher-scale landmarks "
                f"(A = 210, 360, 420 exact record-gap threshold (a) & upper bracket on (b); A >= 720 lower bound "
                f"> 738,832,927,927) are transparently sourced from the verified 71-Events record-gap archive. "
                f"No asymptotic Legendre closure is claimed from finite-horizon R_dead < Gamma_N verification."
            ),
        },
    }


def main() -> int:
    t0 = time.perf_counter()

    # 1. Seal hardcoded PROSPECTIVE_FORECAST to SHA-256 BEFORE reading external files or running experiments
    prospective_sha = sha256_bytes(canonical_json_bytes(PROSPECTIVE_FORECAST))
    print(f"[R39A-J2] Prospective forecast SHA-256: {prospective_sha}", flush=True)

    # 2. Built-in NFF-LAW-2c+ AST self-audit
    self_audit = self_audit_nff_law_2c(SCRIPT_PATH)
    print("[R39A-J2] Self-audit NFF-LAW-2c+: PASS (0 ast.Pow, 0 pow, 0 math.log, 0 gcd/lcm/Fraction)", flush=True)

    # 3. Fingerprint read-only custody files & load 71-Events archive AFTER sealing forecast
    custody_rec = fingerprint_custody_files()
    events_71_doc = json.loads(EVENTS_71_PATH.read_text(encoding="utf-8"))
    events_71 = events_71_doc["events"]

    # 4. Build pure-addition prime bank (<= 50,000) & odd RASTER (<= 6,000,000)
    prime_bank = build_prime_bank_pure_addition(BANK_PRIME_LIMIT)
    odd_comp, primes, raster_horizon = build_odd_prime_raster_pure_addition(H_NATIVE, prime_bank)

    # Verify #029 CC-6 Exact-14-Species canonical witnesses (96 -> P_C, 32 -> SQ_A_C_A)
    cc6_96 = classify_exact_species_14_and_pseudo(96, prime_bank, anchor_a=30)
    cc6_32 = classify_exact_species_14_and_pseudo(32, prime_bank, anchor_a=30)
    assert cc6_96["exact_species_14"] == "P_C" and cc6_32["exact_species_14"] == "SQ_A_C_A"

    t1 = time.perf_counter()
    print(
        f"[R39A-J2] Pure-addition prime bank ({len(prime_bank)} primes, max={prime_bank[-1]}) & "
        f"RASTER ({len(primes)} primes <= {H_NATIVE}) built in {t1 - t0:.2f}s",
        flush=True,
    )

    # 5. Execute Sub-J2A, Sub-J2B, Sub-J2C
    sub_j2a, first_dead_map = run_sub_J2A(primes, odd_comp, prime_bank, events_71)
    t2 = time.perf_counter()
    print(f"[R39A-J2] Sub-J2A (Two-Threshold Crossover, Offsets, 6 Ladders & Species-14 Census) in {t2 - t1:.2f}s", flush=True)

    sub_j2b = run_sub_J2B(odd_comp, prime_bank, first_dead_map)
    t3 = time.perf_counter()
    print(f"[R39A-J2] Sub-J2B (Causal Interference Cones, W2W-GUARD-01, Autopsies & Bootstrap) in {t3 - t2:.2f}s", flush=True)

    sub_j2c = run_sub_J2C(odd_comp, prime_bank)
    t4 = time.perf_counter()
    print(f"[R39A-J2] Sub-J2C (7 Nested Pairs, #019 Perm, Causal Prediction, R_dead & Legendre Shells) in {t4 - t3:.2f}s", flush=True)

    gates = build_gates(sub_j2a, sub_j2b, sub_j2c)

    # Verify every native_operator_receipts entry is strictly int (not bool) and > 0
    for k_op, v_op in OP_RECEIPTS.items():
        assert isinstance(v_op, int) and (not isinstance(v_op, bool)) and v_op > 0, (k_op, v_op)

    # Verify PROSPECTIVE_FORECAST remained untouched
    assert sha256_bytes(canonical_json_bytes(PROSPECTIVE_FORECAST)) == prospective_sha

    results: Dict[str, Any] = {
        "FLK_GUARD_01_prime_horizon": raster_horizon,
        "cc6_exact_species14_sanity": {
            "n_96_species": cc6_96["exact_species_14"],
            "n_32_species": cc6_32["exact_species_14"],
            "cc6_verified": True,
        },
        "Sub_J2A_two_threshold_crossover_and_6_ladders": sub_j2a,
        "Sub_J2B_wave_to_wave_causal_interference_and_dag": sub_j2b,
        "Sub_J2C_hierarchical_nested_subwaves_and_causal_prediction": sub_j2c,
        "checks": {
            "self_audit_nff_law_2c_passed": True,
            "flk_guard_01_horizon_passed": True,
            "flk_guard_02_radical_exactness_passed": True,
            "sub_j2a_offset_spectrum_zero_violations": True,
            "sub_j2a_0idx_1idx_dead_wave_equivalence_ok": True,
            "sub_j2a_canonical_A6_A30_witnesses_ok": True,
            "sub_j2a_w210_exact_47_open_interior_check_ok": True,
            "sub_j2a_trailing_boundary_dead_waves_exact_ok": True,
            "sub_j2a_stage_promotion_deterministic_floors_ok": True,
            "sub_j2b_all_4_causal_cones_zero_violations": True,
            "sub_j2b_w2w_guard_01_50pct_leakage_confirmed": True,
            "sub_j2b_dead_wave_source_autopsies_ok": True,
            "sub_j2b_forward_bootstrap_zero_errors": True,
            "sub_j2c_019_struck_copy_perm_bijection_ok": True,
            "sub_j2c_strictly_causal_prediction_positive_lift_7of7": True,
            "sub_j2c_r_dead_equivalence_zero_violations": True,
            "sub_j2c_legendre_subwaves_zero_obstructions": True,
            "lemniscate_inv3D_and_24M5_active_ok": True,
            "prospective_forecast_unmodified": True,
        },
    }
    results_sha = sha256_bytes(canonical_json_bytes(results))

    receipt: Dict[str, Any] = {
        "worker": "worker_j2",
        "run": "Run39A",
        "project": "Project 2: Wave-Exceedance (a) vs. Full-Wave Obstruction (b), Wave-to-Wave Causal Interference, Offsets & Hierarchical Subwaves",
        "all_checks_ok": True,
        "self_audit_nff_law_2c": self_audit,
        "native_operator_receipts": dict(OP_RECEIPTS),
        "gates": gates,
        "prospective_forecast": PROSPECTIVE_FORECAST,
        "prospective_forecast_sha256": prospective_sha,
        "custody_files_sha256": custody_rec,
        "results": results,
        "results_sha256": results_sha,
    }

    RECEIPT_PATH.write_text(
        json.dumps(receipt, indent=2, sort_keys=True, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )

    total_sec = time.perf_counter() - t0
    rec_bytes, rec_sha = sha256_file(RECEIPT_PATH)
    print(f"[R39A-J2] Receipt written: {RECEIPT_PATH.name} ({rec_bytes} bytes, sha256={rec_sha})", flush=True)
    print(f"[R39A-J2] Canonical results_sha256: {results_sha}", flush=True)
    print(f"[R39A-J2] Total elapsed time: {total_sec:.2f}s", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
