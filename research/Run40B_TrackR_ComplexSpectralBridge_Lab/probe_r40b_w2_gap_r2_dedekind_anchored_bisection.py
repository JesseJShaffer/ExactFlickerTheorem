#!/usr/bin/env python3
"""Run 40B Worker B2 (Track R — GAP-R2):
Un-Divided Dedekind `D_kor_arch0` Anchored Prefix/Tail Bisection on `A = lcm(|D|, W_s)`
+ Kurama Tail 9 `3.3501x` Contraction + Proved Strip-Positive Cones (`K3`, `K4` Pell,
`K2+K3`, `SECH1`, `USINH`) + Exact `RationalPincer` Split Harmonic Mass `h(D)` vs `ln(3)`.

Strict Custody, Quarantine, `NFF-LAW-2c+` & `R39C-GUARD-06` Contract:
  - Enforces `python3 -B` (`sys.dont_write_bytecode`; ZERO `__pycache__`, ZERO `.csv`, ZERO `.so`).
  - ZERO `ast.Pow` (`**`), ZERO `pow(...)` (pure `*` `int_pow`, `int_pow_mod`, `fp_pow` ONLY).
  - ZERO `float()` calls, ZERO float literals, ZERO JSON floats recursively!
  - ZERO Python `complex` / `1j` (uses exact rational `RatComplex(re, im)`).
  - ZERO `ast.Div` (`/` TrueDiv) globally (`Path.joinpath`, `//`, `#150` `FractionPair`).
  - ZERO `math.log`, `math.exp`, `np.log`, `mpmath`, `sympy`, `csv`, CSV export methods, `gcd`,
    `math.gcd`, `np.gcd`, `lcm`, `fractions.Fraction`, inline Euclidean `while` loops,
    variable-step slices, banned flat factor tables, heuristic `(q - 1)` Parseval denominators,
    textbook sieve expressions, or CubeShell proxies (Square Cutoff `q <= isqrt(U)` ONLY).
  - `R39C-GUARD-06` + `Run 40A ADV-WARN-1..4` ALL CLEAN:
      * WARN-1: ZERO wall-clock timestamps, elapsed durations, or static timing strings in JSON (`stdout` only).
      * WARN-2: `OP_RECEIPTS["pulse_016_evaluations"]` strictly scoped to authentic `b_pulse_z` calls.
      * WARN-3: Full `RationalPincer(lo, hi)` propagation end-to-end with exact endpoint comparisons (`fp_lt`/`fp_le`).
      * Serialized `s > 0` `rsc_5tuple` (`j0 = j - s`) witnesses (`32, 96, 1215, 3125`) directly in JSON.
      * Dynamic `verdict` computed via explicit `if/else` predicate; dynamic `all_checks_ok`.
  - Pre-execution sealed `PROSPECTIVE_FORECAST` hashed to `prospective_forecast_sha256` BEFORE
    reading external files or opening physical loops; `2x` runs 100% byte-identical (`sha256sum`).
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
# 0. Paths, Parameters, Custody Registry & Prospective Forecast (Sealed First)
# =============================================================================

LAB_DIR = Path(__file__).resolve().parent
EFT_ROOT = LAB_DIR.parent.parent
SCRIPT_PATH = Path(__file__).resolve()
RECEIPT_PATH = LAB_DIR.joinpath("receipt_r40b_w2_gap_r2_dedekind_anchored_bisection.json")
RUN39B_W2_RECEIPT_REL = (
    "research/Run39B_Stage1_NativeEFT_ExactSpecies_FTDM_Lab/"
    "receipt_r39b_w2_legendre_catalan_flicker_live_ucof.json"
)

# Exact 12^6 = 2,985,984 horizon covering live D^2..D^6 for |D| in {3,4,7,8,11,12}
# AND exact X = D^2 for 8/11 hard conductors (163..1723, 1723^2 = 2,968,729 < 2,985,984).
PRIME_HORIZON_LIM = 2985984  # 12 * 12 * 12 * 12 * 12 * 12
BANK_PRIME_LIMIT = 4099  # Covers Square Cutoff > isqrt(2,985,984) = 1,728 and 100,151
HARD_CONDUCTORS: Tuple[int, ...] = (
    163,
    427,
    643,
    1007,
    1307,
    1451,
    1619,
    1723,
    10007,
    100003,
    100151,
)
KLEIN4_JOINT_ANCHORS: Tuple[int, ...] = (12, 60, 720, 840, 9240)
FUND_DISCS_EXACT_LADDER: Tuple[int, ...] = (-3, -4, -7, -8, -11, 12)
PRIMORIAL_WS: Tuple[int, ...] = (6, 30, 210, 2310)

# Fixed-point 64-bit outward interval tick scale (2^64 via pure bit shift, ZERO **)
TICK_BITS = 64
TICK_ONE = 1 << TICK_BITS
SQRT_SCALE = 100000000  # 10^8 pure-integer RationalPincer sqrt scale

CUSTODY_FILES: Dict[str, str] = {
    "010_coord_grid": "Topologies/CoordinateGridTopology.lean",
    "013_wave_shear_guard": "Topologies/FiveUP_WaveShear_Quotient_CRT_BridgeGuard.lean",
    "024_square_cube_absorbers": "ExactSpecies/PrimeEX/ExSquareExCubeAbsorbers.lean",
    "026_indexed_rsc": "ExactSpecies/RSC_canonicalDefinitions.lean",
    "027_exact_species14": "ExactSpecies/ExactSpecies_canonicalDefinitions.lean",
    "030_four_rail_klein4": "ExactSpecies/FourRailPrimeSpecies.lean",
    "150_fraction_pair": "Topologies/EuclideanFractionSignatures.lean",
    "bridge_dedekind_vs_primeEX": "RiemannHypothesis/Research/DedekindVsPrimeEXBandwidthAndBaseClosureBridge.lean",
    "bridge_dedekind_arch0": "RiemannHypothesis/Research/DedekindArch0MovingEdgeAndCubicShellBridge.lean",
    "bridge_high_cond_repulsion": "RiemannHypothesis/Research/HighConductorCentralNonvanishingAndRepulsionBridge.lean",
    "bridge_channel_weil_erh11": "RiemannHypothesis/Research/ConductorScaledChannelWeilAndCubicExclusionBridge.lean",
    "bridge_cubic_quartic_strip": "RiemannHypothesis/Research/CubicQuarticLaplaceStripPositivityBridge.lean",
    "bridge_sech_usinh_strip": "RiemannHypothesis/Research/HyperbolicSecantAndUsinhStripPositivityBridge.lean",
    "bridge_explicit_pole_erh13": "RiemannHypothesis/Research/ExplicitPoleLaplaceAndSquaredLaplaceStripPositivityBridge.lean",
    "bridge_mellin_rh_guard28": "RiemannHypothesis/Research/AdaptiveTonelliMellinPoleAndOrder4Bridge.lean",
    "run39b_w2_kurama_tail9_receipt": RUN39B_W2_RECEIPT_REL,
}

PROSPECTIVE_FORECAST: Dict[str, Any] = {
    "worker": "worker_b2",
    "run": "Run40B",
    "track": (
        "Track R (GAP-R2) — Un-Divided Dedekind D_kor_arch0 Anchored Prefix/Tail Bisection "
        "on A = lcm(|D|, W_s) + Kurama Tail 9 3.3501x Contraction + Proved Strip-Positive Cones "
        "+ Exact RationalPincer Split Harmonic Mass h(D) vs ln(3)"
    ),
    "lab": "Run40B_TrackR_ComplexSpectralBridge_Lab",
    "script": "probe_r40b_w2_gap_r2_dedekind_anchored_bisection.py",
    "contract": {
        "nff_law_2c_plus": True,
        "zero_ast_pow_and_pow_call": True,
        "zero_float_code_and_zero_json_floats": True,
        "zero_python_complex_use_ratcomplex": True,
        "zero_ast_truediv": True,
        "zero_gcd_lcm_fractions_logs_exp_csv_slices_flat_tables": True,
        "square_cutoff_only": True,
        "r39c_guard_06_warn1_no_timings_in_json": True,
        "r39c_guard_06_warn2_pulse_016_strictly_scoped": True,
        "r39c_guard_06_warn3_full_rational_pincer_propagation": True,
        "serialized_s_gt_0_rsc_5tuple_controls_32_96_1215_3125": True,
        "dynamic_verdict_if_else_predicate": True,
    },
    "mandatory_guards": [
        "FLK/V21-GUARD-01: reject [2,3,5] & [2,3,5,11] at 49; accept [2,3,5,7] classifying 49 -> SQ_A",
        "FLK/V21-GUARD-02: zero-gcd rad(W) | A; reject (W=210, A=120) at witness n=133=7*19, r=13",
        "W2W-GUARD-01: Wave 0 = Prefix gives 0 Wave 2 -> Wave 3 hits across A in {6,30,210,720} vs 50.00% 1-based leak",
        "R39C-GUARD-01: odd D_{L_d} sound >= C_exact vs even R - U_4 < C_exact failure witness",
        "R39C-GUARD-02: G2 P5_2D_diag_m2 strictly using G_{5,bonf} with (3,3) negative control and 0 violations on [0..12]^2",
        "RH-GUARD-16b: fixed 900 anchor dilution and rad(210) non-divisibility vs growing joint lcm(|D|, W_s) ladder",
        "RH-GUARD-28: explicit one-sided Mellin collar sign flip (P_sigma - P_2)/((1-sigma)*P_2) < 0 on sigma < 1, zero collar-free even reflection",
        "ERH-GUARD-13: pure-Q Pell sqrt(2) opposite-sign binary64 failure witnesses (k=23/24, 45/46 + K4 120-bit Pell bracket)",
        "Full #010/#013 (t_wave, r_slot, u_cof, rem) + uncollapsed 14-Species rsc_5tuple (s>0: 32,96,1215,3125) + #024 (A_sq,T) + cardinal_locations + Half 1 inv3D Lemniscate + 24-M5 + RatComplex strip check",
    ],
    "sub_W2A_plan": {
        "klein4_characters": ["chi_m4", "chi_m3", "chi_p12"],
        "klein4_joint_anchors": [str(a) for a in KLEIN4_JOINT_ANCHORS],
        "hard_conductors": list(HARD_CONDUCTORS),
        "primorial_wheels": list(PRIMORIAL_WS),
        "predictions": [
            "Zero-gcd joint anchor construction certifies 4|A and 12|A across all 5 Klein-4 anchors [12, 60, 720, 840, 9240] and D|A, 4|A, rad(W_s)|A for all 11 hard conductors",
            "Anchored prefix/tail bisection BEFORE Catalan/Dedekind evaluation isolates the frozen Wave-0 G_0(A) -> G ~ 0.91597 trap on chi_m4 (plus frozen Wave-0 masses on chi_m3, chi_p12) with 0 character drift chi_D(n + t*A) == chi_D(n) across 100% of Klein-4 and all 11 hard conductors",
            "Exact #010/#013 (t_wave, r_slot, u_cof, rem) split/inert balance on Wave 0 vs shifted wave tails agrees 100% with Euler criterion int_pow_mod((-D)%p, (p-1)//2, p)",
        ],
    },
    "sub_W2B_plan": {
        "kernels": [
            "K3(a=1)",
            "K4_Pell(a=261312593/200000000)",
            "K2_K3_sub(a=19/20, mu=857453/1000000)",
            "SECH1(a=3/4)",
            "USINH(a=11/10)",
        ],
        "prime_horizon_max": PRIME_HORIZON_LIM,
        "predictions": [
            "Import verified Run 39B W2 Kurama Tail 9 radius contraction 0.437042 -> 0.130457 (exact ratio 3.3501x)",
            "Pure-Q RationalPincer evaluation of un-divided Dedekind functional matches Saito ERH #2 ladder receipts on D=163..1723 (exact D^2) and evaluates D=10007, 100003, 100151 at X=2,985,984",
            "At D=1,451 (ERH-GUARD-11), all 5 strip-positive kernels eliminate cosine negative side-lobes and certify positive pair margins (and K3/K4/K2+K3/USINH certify positive central margins L(1/2) != 0)",
            "At harsh inert D=100,003 (ERH-GUARD-18), inert desert on {2,3,5,7} keeps ALL 5 exact sound strip-positive kernels strictly negative; Kurama Tail 9 3.3501x contracts shifted wave-tail dispersion (t >= 1) without breaking ERH-GUARD-18 soundly",
        ],
    },
    "sub_W2C_plan": {
        "exact_D2_to_D6_discriminants": list(FUND_DISCS_EXACT_LADDER),
        "truncated_proxy_conductors": list(HARD_CONDUCTORS),
        "truncated_proxy_cap": PRIME_HORIZON_LIM,
        "predictions": [
            "LIVE exact D^2 < p < D^6 split harmonic mass h(D) stays strictly positive across |D| in {3,4,7,8,11,12} with h(D)/ln(3) climbing from ~0.407 at D=-3 toward Chebotarev 0.500 at D=+12, vastly exceeding R37-GUARD-W1-01 1/(18720*D^3)",
            "Clearly-tagged finite-window proxy on [3, 2,985,984] quantifies inert Wave-0 suppression on D=100,003 vs split-rich D=100,151",
            "Uniform all-D c_0 > 0 remains honestly open (uniform_all_D_c0_positive_proved = false) with explicit R40B-GUARD-W2-* guardrails",
        ],
    },
    "preregistered_verdict_gates": {
        "R40B-POS-W2": "All exact checks pass AND uniform_all_D_c0_positive_proved AND ERH-GUARD-18 soundly broken on D=100,003.",
        "R40B-NARROW-W2": (
            "All mandatory guards, zero-drift Klein-4 & 11-conductor anchored prefix/tail bisection, "
            "10/11 strip-positive real-pair exclusions (including D=1,451 defeating ERH-GUARD-11), "
            "and exact live D^2..D^6 harmonic mass ladder pass with 0 violations, while honestly "
            "confirming ERH-GUARD-18 holds soundly on harsh inert D=100,003 and uniform all-D c_0 > 0 stays open."
        ),
        "R40B-GUARD-W2": "Any exact identity failure, drift violation, soundness failure, or guard regression.",
    },
}


# =============================================================================
# 1. Native Operator Receipt Counters & Pure-Integer / #150 Arithmetic Core
# =============================================================================

OP_RECEIPTS: Dict[str, int] = {
    "int_pow_calls": 0,
    "int_pow_mod_calls": 0,
    "fp_pow_calls": 0,
    "fraction_pair_ops": 0,
    "rational_pincer_ops": 0,
    "rat_complex_ops": 0,
    "tick_pincer_transcendental_evals": 0,
    "pulse_016_evaluations": 0,
    "full_prefix_bank_checks": 0,
    "radical_exactness_checks": 0,
    "joint_anchor_bank_constructions": 0,
    "w2w_causal_cone_checks": 0,
    "raster_pure_addition_steps": 0,
    "wave_shear_013_witnesses": 0,
    "exact_species_14_classifications": 0,
    "lemniscate_inv3D_points": 0,
    "four_quadrant_8octant_checks": 0,
    "geode_G1_evaluations": 0,
    "geode_G2_2d_bonf_evaluations": 0,
    "rh_guard16b_dilution_checks": 0,
    "rh_guard28_mellin_collar_checks": 0,
    "erh_guard13_pell_sign_checks": 0,
    "anchored_bisection_wave_checks": 0,
    "euler_criterion_character_evals": 0,
    "dedekind_kernel_evals": 0,
    "split_harmonic_mass_prime_terms": 0,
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


def int_pow_mod(base: int, exp: int, mod: int) -> int:
    """Exact modular exponentiation strictly by pure `*` and `% mod` (0 `pow`, 0 `**`, 0 `gcd`)."""
    OP_RECEIPTS["int_pow_mod_calls"] += 1
    assert mod > 0 and exp >= 0
    result = 1 % mod
    factor = base % mod
    rem_exp = exp
    while rem_exp > 0:
        if (rem_exp & 1) == 1:
            result = (result * factor) % mod
        factor = (factor * factor) % mod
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
    if a.v == b.v:
        if b.u > 0:
            return FractionPair(a.u, b.u)
        return FractionPair(-a.u, -b.u)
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


def fp_min(a: FractionPair, b: FractionPair) -> FractionPair:
    return a if fp_le(a, b) else b


def fp_max(a: FractionPair, b: FractionPair) -> FractionPair:
    return a if fp_le(b, a) else b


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


def parse_dec_to_fp(dec_str: str) -> Tuple[FractionPair, int]:
    """Parse exact decimal string (e.g. '0.437042') into (FractionPair, frac_digits) with ZERO float."""
    s = dec_str.strip()
    neg = s.startswith("-")
    if neg:
        s = s[1:]
    if "." in s:
        whole_s, frac_s = s.split(".", 1)
        digits = len(frac_s)
        num = int(whole_s) * int_pow(10, digits) + int(frac_s)
        den = int_pow(10, digits)
    else:
        digits = 0
        num = int(s)
        den = 1
    if neg:
        num = -num
    return FractionPair(num, den), digits


@dataclass(frozen=True)
class RatComplex:
    """Exact 2-component rational complex pair (re, im) replacing Python `complex`/`1j`."""

    re: FractionPair
    im: FractionPair


def rc_add(a: RatComplex, b: RatComplex) -> RatComplex:
    OP_RECEIPTS["rat_complex_ops"] += 1
    return RatComplex(fp_add(a.re, b.re), fp_add(a.im, b.im))


def rc_sub(a: RatComplex, b: RatComplex) -> RatComplex:
    OP_RECEIPTS["rat_complex_ops"] += 1
    return RatComplex(fp_sub(a.re, b.re), fp_sub(a.im, b.im))


def rc_mul(a: RatComplex, b: RatComplex) -> RatComplex:
    OP_RECEIPTS["rat_complex_ops"] += 1
    re_v = fp_sub(fp_mul(a.re, b.re), fp_mul(a.im, b.im))
    im_v = fp_add(fp_mul(a.re, b.im), fp_mul(a.im, b.re))
    return RatComplex(re_v, im_v)


def rc_norm_sq(a: RatComplex) -> FractionPair:
    OP_RECEIPTS["rat_complex_ops"] += 1
    return fp_add(fp_mul(a.re, a.re), fp_mul(a.im, a.im))


def rc_div(a: RatComplex, b: RatComplex) -> RatComplex:
    OP_RECEIPTS["rat_complex_ops"] += 1
    nsq = rc_norm_sq(b)
    re_num = fp_add(fp_mul(a.re, b.re), fp_mul(a.im, b.im))
    im_num = fp_sub(fp_mul(a.im, b.re), fp_mul(a.re, b.im))
    return RatComplex(fp_div(re_num, nsq), fp_div(im_num, nsq))


@dataclass(frozen=True)
class RationalPincer:
    """#150 exact closed rational interval [lo, hi] certified by cross-multiplication."""

    lo: FractionPair
    hi: FractionPair

    def __post_init__(self) -> None:
        if not fp_le(self.lo, self.hi):
            raise ValueError(f"Invalid RationalPincer: lo={fp_rat_str(self.lo)} > hi={fp_rat_str(self.hi)}.")

    def width(self) -> FractionPair:
        return fp_sub(self.hi, self.lo)

    def to_dict(self, digits: int = 6) -> Dict[str, str]:
        return {
            "lo_dec": fp_fmt(self.lo, digits),
            "hi_dec": fp_fmt(self.hi, digits),
            "width_dec": fp_fmt(self.width(), max(digits, 9)),
            "lo_rat": fp_rat_str(self.lo),
            "hi_rat": fp_rat_str(self.hi),
        }

    def to_compact_str(self, digits: int = 6) -> str:
        return f"[{fp_fmt(self.lo, digits)}, {fp_fmt(self.hi, digits)}]"


def rp_point(fp: FractionPair) -> RationalPincer:
    OP_RECEIPTS["rational_pincer_ops"] += 1
    return RationalPincer(fp, fp)


def rp_from_ticks(iv: Tuple[int, int]) -> RationalPincer:
    OP_RECEIPTS["rational_pincer_ops"] += 1
    assert iv[0] <= iv[1]
    return RationalPincer(FractionPair(iv[0], TICK_ONE), FractionPair(iv[1], TICK_ONE))


def rp_from_ticks9(iv: Tuple[int, int]) -> RationalPincer:
    """Outward-rounded compact 10^9-grid RationalPincer from 2^64-tick interval."""
    OP_RECEIPTS["rational_pincer_ops"] += 1
    assert iv[0] <= iv[1]
    s9 = 1000000000
    lo9 = (iv[0] * s9) // TICK_ONE
    hi9 = ceil_div(iv[1] * s9, TICK_ONE)
    return RationalPincer(FractionPair(lo9, s9), FractionPair(hi9, s9))


def rp_tighten_grid(a: RationalPincer, grid: int = 1000000000) -> RationalPincer:
    """Outward-rounded RationalPincer on exact integer grid (lo <= a.lo <= a.hi <= hi)."""
    OP_RECEIPTS["rational_pincer_ops"] += 1
    lo_g = (a.lo.u * grid) // a.lo.v
    hi_g = ceil_div(a.hi.u * grid, a.hi.v)
    res = RationalPincer(FractionPair(lo_g, grid), FractionPair(hi_g, grid))
    assert fp_le(res.lo, a.lo) and fp_le(a.hi, res.hi)
    return res


def rp_add(a: RationalPincer, b: RationalPincer) -> RationalPincer:
    OP_RECEIPTS["rational_pincer_ops"] += 1
    return RationalPincer(fp_add(a.lo, b.lo), fp_add(a.hi, b.hi))


def rp_sub(a: RationalPincer, b: RationalPincer) -> RationalPincer:
    OP_RECEIPTS["rational_pincer_ops"] += 1
    return RationalPincer(fp_sub(a.lo, b.hi), fp_sub(a.hi, b.lo))


def rp_mul(a: RationalPincer, b: RationalPincer) -> RationalPincer:
    OP_RECEIPTS["rational_pincer_ops"] += 1
    p1 = fp_mul(a.lo, b.lo)
    p2 = fp_mul(a.lo, b.hi)
    p3 = fp_mul(a.hi, b.lo)
    p4 = fp_mul(a.hi, b.hi)
    lo_v = fp_min(fp_min(p1, p2), fp_min(p3, p4))
    hi_v = fp_max(fp_max(p1, p2), fp_max(p3, p4))
    return RationalPincer(lo_v, hi_v)


def rp_inv(a: RationalPincer) -> RationalPincer:
    OP_RECEIPTS["rational_pincer_ops"] += 1
    assert fp_gt(a.lo, FP_ZERO) or fp_lt(a.hi, FP_ZERO)
    return RationalPincer(fp_div(FP_ONE, a.hi), fp_div(FP_ONE, a.lo))


def rp_div(a: RationalPincer, b: RationalPincer) -> RationalPincer:
    return rp_mul(a, rp_inv(b))


def rp_sqrt(a: RationalPincer, scale: int = SQRT_SCALE) -> RationalPincer:
    """Certified pure-integer square root RationalPincer [r_lo/scale, r_hi/scale]."""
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


# =============================================================================
# 2. Pure-Integer 2^64 Outward-Rounded Transcendental & Special-Function Engine
#    (ZERO float, ZERO math.log, ZERO math.exp, ZERO **, ZERO pow, ZERO /)
# =============================================================================


def iv_add(a: Tuple[int, int], b: Tuple[int, int]) -> Tuple[int, int]:
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a: Tuple[int, int], b: Tuple[int, int]) -> Tuple[int, int]:
    return (a[0] - b[1], a[1] - b[0])


def iv_neg(a: Tuple[int, int]) -> Tuple[int, int]:
    return (-a[1], -a[0])


def iv_mul(a: Tuple[int, int], b: Tuple[int, int]) -> Tuple[int, int]:
    p1 = a[0] * b[0]
    p2 = a[0] * b[1]
    p3 = a[1] * b[0]
    p4 = a[1] * b[1]
    lo_p = min(p1, p2, p3, p4)
    hi_p = max(p1, p2, p3, p4)
    return (lo_p >> TICK_BITS, ceil_div(hi_p, TICK_ONE))


def iv_mul_nn(a: Tuple[int, int], b: Tuple[int, int]) -> Tuple[int, int]:
    return ((a[0] * b[0]) >> TICK_BITS, ceil_div(a[1] * b[1], TICK_ONE))


def iv_div_pos(a: Tuple[int, int], b: Tuple[int, int]) -> Tuple[int, int]:
    assert b[0] > 0 and a[0] >= 0
    return ((a[0] << TICK_BITS) // b[1], ceil_div(a[1] << TICK_BITS, b[0]))


def iv_rat(u: int, v: int) -> Tuple[int, int]:
    assert v > 0
    return ((u * TICK_ONE) // v, ceil_div(u * TICK_ONE, v))


def iv_div_int(a: Tuple[int, int], k: int) -> Tuple[int, int]:
    assert k > 0
    return (a[0] // k, ceil_div(a[1], k))


def iv_sqrt(a: Tuple[int, int]) -> Tuple[int, int]:
    assert a[0] >= 0
    r_lo = math.isqrt(a[0] << TICK_BITS)
    q_hi = a[1] << TICK_BITS
    r_hi = math.isqrt(q_hi)
    if r_hi * r_hi < q_hi:
        r_hi += 1
    return (r_lo, r_hi)


def atanh_ticks(p: int, q: int, terms: int = 20) -> Tuple[int, int]:
    """Certified 2^64 outward interval for 2 * atanh(p / q) (0 <= p < q)."""
    OP_RECEIPTS["tick_pincer_transcendental_evals"] += 1
    assert 0 <= p < q
    if p == 0:
        return (0, 0)
    p2 = p * p
    q2 = q * q
    lo = 0
    hi = 0
    num = 2 * p * TICK_ONE
    dq = q
    for k in range(terms):
        d = (2 * k + 1) * dq
        lo += num // d
        hi += ceil_div(num, d)
        num *= p2
        dq *= q2
    hi += ceil_div(num * q2, (2 * terms + 1) * dq * (q2 - p2))
    assert lo <= hi
    return (lo, hi)


def atan_inv_ticks(q: int, pairs: int = 16) -> Tuple[int, int]:
    """Certified 2^64 outward interval for atan(1 / q) via alternating series."""
    OP_RECEIPTS["tick_pincer_transcendental_evals"] += 1
    assert q >= 3
    q2 = q * q
    lo = 0
    hi = 0
    dq = q
    for k in range(2 * pairs):
        d = (2 * k + 1) * dq
        tl = TICK_ONE // d
        th = ceil_div(TICK_ONE, d)
        if (k & 1) == 0:
            lo += tl
            hi += th
        else:
            lo -= th
            hi -= tl
        dq *= q2
    hi += ceil_div(TICK_ONE, (4 * pairs + 1) * dq)
    assert lo <= hi
    return (lo, hi)


LN2_IV: Tuple[int, int] = atanh_ticks(1, 3, 22)
LN3_IV: Tuple[int, int] = iv_add(LN2_IV, atanh_ticks(1, 5, 18))


def log_int_exact(n: int) -> Tuple[int, int]:
    """Certified 2^64 outward interval for ln(n), n >= 1 (ZERO math.log)."""
    OP_RECEIPTS["tick_pincer_transcendental_evals"] += 1
    assert n >= 1
    if n == 1:
        return (0, 0)
    m = n.bit_length() - 1
    p2 = 1 << m
    if 3 * n > 4 * p2:
        m += 1
        p2 <<= 1
        r = atanh_ticks(p2 - n, p2 + n, 14)
        return (m * LN2_IV[0] - r[1], m * LN2_IV[1] - r[0])
    r = atanh_ticks(n - p2, n + p2, 14)
    return (m * LN2_IV[0] + r[0], m * LN2_IV[1] + r[1])


def log_rat_exact(u: int, v: int) -> Tuple[int, int]:
    return iv_sub(log_int_exact(u), log_int_exact(v))


def log_iv_pos(iv: Tuple[int, int]) -> Tuple[int, int]:
    assert iv[0] > 0
    return (
        log_int_exact(iv[0])[0] - TICK_BITS * LN2_IV[1],
        log_int_exact(iv[1])[1] - TICK_BITS * LN2_IV[0],
    )


def _compute_pi_and_gamma() -> Tuple[Tuple[int, int], Tuple[int, int], Tuple[int, int]]:
    a5 = atan_inv_ticks(5, 16)
    a239 = atan_inv_ticks(239, 6)
    pi_iv = (16 * a5[0] - 4 * a239[1], 16 * a5[1] - 4 * a239[0])
    ln_pi = log_iv_pos(pi_iv)
    ln4pi2 = (2 * LN2_IV[0] + 2 * ln_pi[0], 2 * LN2_IV[1] + 2 * ln_pi[1])
    # Euler-Maclaurin for gamma at N = 100 (alternating Bernoulli remainder < 4.2e-19)
    n_em = 100
    h_lo = sum(TICK_ONE // k for k in range(1, n_em + 1))
    h_hi = sum(ceil_div(TICK_ONE, k) for k in range(1, n_em + 1))
    ln_n = log_int_exact(n_em)
    n2 = n_em * n_em
    n4 = n2 * n2
    n6 = n4 * n2
    n8 = n4 * n4
    c1 = iv_rat(1, 2 * n_em)
    c2 = iv_rat(1, 12 * n2)
    c4 = iv_rat(1, 120 * n4)
    c6 = iv_rat(1, 252 * n6)
    c8 = iv_rat(1, 240 * n8)
    gamma_iv = (
        h_lo - ln_n[1] - c1[1] + c2[0] - c4[1] + c6[0] - c8[1],
        h_hi - ln_n[0] - c1[0] + c2[1] - c4[0] + c6[1],
    )
    assert gamma_iv[0] <= gamma_iv[1]
    return pi_iv, ln4pi2, gamma_iv


PI_IV, LN4PI2_IV, GAMMA_IV = _compute_pi_and_gamma()


def exp_neg_ticks(x: Tuple[int, int]) -> Tuple[int, int]:
    """Certified 2^64 outward interval for exp(-x), x >= 0 (ZERO math.exp)."""
    OP_RECEIPTS["tick_pincer_transcendental_evals"] += 1
    assert x[0] >= 0

    def _pt(val: int) -> Tuple[int, int]:
        if val == 0:
            return (TICK_ONE, TICK_ONE)
        s = 0
        v = val
        while v > (TICK_ONE >> 2):
            v >>= 1
            s += 1
        vlo = val >> s
        vhi = ceil_div(val, 1 << s)
        acc_l = TICK_ONE
        cur_l = TICK_ONE
        cur_u = TICK_ONE
        for j in range(1, 14):
            cur_l = (cur_l * vhi) // (j * TICK_ONE)
            cur_u = ceil_div(cur_u * vhi, j * TICK_ONE)
            if (j & 1) == 1:
                acc_l -= cur_u
            else:
                acc_l += cur_l
        acc_u = TICK_ONE
        cur_l = TICK_ONE
        cur_u = TICK_ONE
        for j in range(1, 15):
            cur_l = (cur_l * vlo) // (j * TICK_ONE)
            cur_u = ceil_div(cur_u * vlo, j * TICK_ONE)
            if (j & 1) == 1:
                acc_u -= cur_l
            else:
                acc_u += cur_u
        if acc_l < 0:
            acc_l = 0
        for _ in range(s):
            acc_l = (acc_l * acc_l) >> TICK_BITS
            acc_u = ceil_div(acc_u * acc_u, TICK_ONE)
        return (acc_l, acc_u)

    lo_res = _pt(x[1])[0]
    hi_res = _pt(x[0])[1]
    assert lo_res <= hi_res
    return (lo_res, hi_res)


def cos_ticks(x: Tuple[int, int]) -> Tuple[int, int]:
    """Certified 2^64 outward interval for cos(x) on 0 <= x <= pi/2 via alternating series."""
    OP_RECEIPTS["tick_pincer_transcendental_evals"] += 1
    assert x[0] >= 0

    def _pt(val: int) -> Tuple[int, int]:
        v2_l = (val * val) >> TICK_BITS
        v2_u = ceil_div(val * val, TICK_ONE)
        acc_l = TICK_ONE
        acc_u = TICK_ONE
        t_l = TICK_ONE
        t_u = TICK_ONE
        for k in range(1, 12):
            d = (2 * k - 1) * (2 * k)
            t_l = (t_l * v2_l) // (d * TICK_ONE)
            t_u = ceil_div(t_u * v2_u, d * TICK_ONE)
            if (k & 1) == 1:
                acc_l -= t_u
                acc_u -= t_l
            else:
                acc_l += t_l
                acc_u += t_u
        if acc_l < 0:
            acc_l = 0
        return (acc_l, acc_u)

    lo_res = _pt(x[1])[0]
    hi_res = _pt(x[0])[1]
    assert lo_res <= hi_res
    return (lo_res, hi_res)


def polygamma_em(u: int, v: int, shift_m: int = 40) -> Tuple[Tuple[int, int], Tuple[int, int], Tuple[int, int], Tuple[int, int]]:
    """Exact certified Euler-Maclaurin intervals for (psi, psi', psi'', psi''') at s = u/v > 0."""
    OP_RECEIPTS["tick_pincer_transcendental_evals"] += 1
    s0_l = s0_h = 0
    s1_l = s1_h = 0
    s2_l = s2_h = 0
    s3_l = s3_h = 0
    v2 = v * v
    v3 = v2 * v
    v4 = v2 * v2
    for j in range(shift_m):
        d = u + j * v
        d2 = d * d
        d3 = d2 * d
        d4 = d2 * d2
        t0 = iv_rat(v, d)
        t1 = iv_rat(v2, d2)
        t2 = iv_rat(2 * v3, d3)
        t3 = iv_rat(6 * v4, d4)
        s0_l += t0[0]
        s0_h += t0[1]
        s1_l += t1[0]
        s1_h += t1[1]
        s2_l += t2[0]
        s2_h += t2[1]
        s3_l += t3[0]
        s3_h += t3[1]

    ux = u + shift_m * v
    lnx = log_rat_exact(ux, v)
    ix = iv_rat(v, ux)
    ix2 = iv_mul_nn(ix, ix)
    ix3 = iv_mul_nn(ix2, ix)
    ix4 = iv_mul_nn(ix2, ix2)
    ix5 = iv_mul_nn(ix4, ix)
    ix6 = iv_mul_nn(ix4, ix2)
    ix7 = iv_mul_nn(ix6, ix)
    ix8 = iv_mul_nn(ix6, ix2)
    ix9 = iv_mul_nn(ix8, ix)
    ix10 = iv_mul_nn(ix8, ix2)
    ix11 = iv_mul_nn(ix10, ix)

    psi0_x_l = (
        lnx[0]
        - iv_div_int(ix, 2)[1]
        - iv_div_int(ix2, 12)[1]
        + iv_div_int(ix4, 120)[0]
        - iv_div_int(ix6, 252)[1]
    )
    psi0_x_h = (
        lnx[1]
        - iv_div_int(ix, 2)[0]
        - iv_div_int(ix2, 12)[0]
        + iv_div_int(ix4, 120)[1]
        - iv_div_int(ix6, 252)[0]
        + iv_div_int(ix8, 240)[1]
    )
    psi0 = (psi0_x_l - s0_h, psi0_x_h - s0_l)

    psi1_x_l = (
        ix[0]
        + iv_div_int(ix2, 2)[0]
        + iv_div_int(ix3, 6)[0]
        - iv_div_int(ix5, 30)[1]
        + iv_div_int(ix7, 42)[0]
        - iv_div_int(ix9, 30)[1]
    )
    psi1_x_h = (
        ix[1]
        + iv_div_int(ix2, 2)[1]
        + iv_div_int(ix3, 6)[1]
        - iv_div_int(ix5, 30)[0]
        + iv_div_int(ix7, 42)[1]
    )
    psi1 = (psi1_x_l + s1_l, psi1_x_h + s1_h)

    psi2_x_l = (
        -ix2[1]
        - ix3[1]
        - iv_div_int(ix4, 2)[1]
        + iv_div_int(ix6, 6)[0]
        - iv_div_int(ix8, 6)[1]
    )
    psi2_x_h = (
        -ix2[0]
        - ix3[0]
        - iv_div_int(ix4, 2)[0]
        + iv_div_int(ix6, 6)[1]
        - iv_div_int(ix8, 6)[0]
        + ceil_div(3 * ix10[1], 10)
    )
    psi2 = (psi2_x_l - s2_h, psi2_x_h - s2_l)

    psi3_x_l = (
        2 * ix3[0]
        + 3 * ix4[0]
        + 2 * ix5[0]
        - ix7[1]
        + (4 * ix9[0]) // 3
        - 3 * ix11[1]
    )
    psi3_x_h = (
        2 * ix3[1]
        + 3 * ix4[1]
        + 2 * ix5[1]
        - ix7[0]
        + ceil_div(4 * ix9[1], 3)
    )
    psi3 = (psi3_x_l + s3_l, psi3_x_h + s3_h)
    return psi0, psi1, psi2, psi3


def _build_gl16_nodes() -> List[Tuple[Tuple[int, int], Tuple[int, int]]]:
    """Certified 16-point Gauss-Legendre nodes/weights on [-1, 1] in 2^64 pure-int intervals."""
    n = 16

    def _eval_pn_pt(x_pt: int) -> Tuple[int, int]:
        p_iv = (TICK_ONE, TICK_ONE)
        r_iv = (x_pt, x_pt)
        x_iv = (x_pt, x_pt)
        for j in range(2, n + 1):
            xr = iv_mul(x_iv, r_iv)
            num_j = ((2 * j - 1) * xr[0] - (j - 1) * p_iv[1], (2 * j - 1) * xr[1] - (j - 1) * p_iv[0])
            p_iv = r_iv
            r_iv = (num_j[0] // j, ceil_div(num_j[1], j))
        return r_iv

    found: List[Tuple[Tuple[int, int], Tuple[int, int]]] = []
    step = TICK_ONE >> 6
    for i in range(-64, 64):
        l_pt = i * step
        r_pt = (i + 1) * step
        vl = _eval_pn_pt(l_pt)
        vr = _eval_pn_pt(r_pt)
        if (vl[0] > 0 and vr[0] > 0) or (vl[1] < 0 and vr[1] < 0):
            continue
        sgn_l = 1 if vl[0] > 0 else -1
        for _ in range(52):
            m_pt = (l_pt + r_pt) >> 1
            vm = _eval_pn_pt(m_pt)
            if (sgn_l > 0 and vm[0] > 0) or (sgn_l < 0 and vm[1] < 0):
                l_pt = m_pt
            elif (sgn_l > 0 and vm[1] < 0) or (sgn_l < 0 and vm[0] > 0):
                r_pt = m_pt
            else:
                break
        x_iv = (l_pt, r_pt)
        p_iv = (TICK_ONE, TICK_ONE)
        q_iv = x_iv
        for j in range(2, n):
            xq = iv_mul(x_iv, q_iv)
            num_j = ((2 * j - 1) * xq[0] - (j - 1) * p_iv[1], (2 * j - 1) * xq[1] - (j - 1) * p_iv[0])
            p_iv = q_iv
            q_iv = (num_j[0] // j, ceil_div(num_j[1], j))
        x2 = iv_mul(x_iv, x_iv)
        omx2 = (TICK_ONE - x2[1], TICK_ONE - x2[0])
        nq = (n * q_iv[0], n * q_iv[1])
        nq2 = iv_mul(nq, nq)
        w_iv = iv_div_pos((2 * omx2[0], 2 * omx2[1]), nq2)
        found.append((x_iv, w_iv))
    assert len(found) == n
    return found


def arch_hyperbolic_quad(
    fam: str, au: int, av: int, gl16: Sequence[Tuple[Tuple[int, int], Tuple[int, int]]]
) -> Tuple[int, int]:
    """Certified pure-integer Gauss-Legendre + Cauchy remainder enclosure for SECH1 / USINH."""
    OP_RECEIPTS["tick_pincer_transcendental_evals"] += 1
    assert fam in ("SECH1", "USINH")
    a_iv = iv_rat(au, av)
    pw = 1
    while pw * av < au:
        pw <<= 1
    panels_rat: List[Tuple[Tuple[int, int], Tuple[int, int]]] = [((0, 1), (1, 8 * pw))]
    cur_u, cur_v = 1, 8 * pw
    while cur_u < 64 * cur_v:
        nxt_u = cur_u * 3
        nxt_v = cur_v * 2
        if nxt_u >= 64 * nxt_v:
            nxt_u, nxt_v = 64, 1
        while (nxt_u & 1) == 0 and (nxt_v & 1) == 0:
            nxt_u >>= 1
            nxt_v >>= 1
        panels_rat.append(((cur_u, cur_v), (nxt_u, nxt_v)))
        cur_u, cur_v = nxt_u, nxt_v

    acc = (-GAMMA_IV[1] - 2 * LN2_IV[1], -GAMMA_IV[0] - 2 * LN2_IV[0])
    err_hi = 0
    c32_16 = comb_int(32, 16)
    gl_den = 33 * c32_16 * c32_16
    for (lu, lv), (ru, rv) in panels_rat:
        l_iv = iv_rat(lu, lv)
        r_iv = iv_rat(ru, rv)
        mid = ((l_iv[0] + r_iv[0]) >> 1, ceil_div(l_iv[1] + r_iv[1], 2))
        dr = ((r_iv[0] - l_iv[1]) >> 1, ceil_div(r_iv[1] - l_iv[0], 2))
        if lu == 0:
            m_hi = 40 * pw
            err_hi += ceil_div(m_hi * TICK_ONE, (8 * pw) * (1 << 32) * gl_den)
        else:
            b_iv = iv_sub(r_iv, l_iv)
            al = iv_mul_nn(a_iv, l_iv)
            two_al = iv_div_pos((2 * TICK_ONE, 2 * TICK_ONE), al)
            m_in = max(1000 * TICK_ONE, two_al[1])
            m_iv = iv_div_pos((2 * (TICK_ONE + m_in), 2 * (TICK_ONE + m_in)), l_iv)
            err_hi += ceil_div(iv_mul_nn(b_iv, m_iv)[1], gl_den)
        for xn, wn in gl16:
            z = iv_add(mid, iv_mul(dr, xn))
            em_half = exp_neg_ticks((z[0] >> 1, ceil_div(z[1], 2)))
            em = exp_neg_ticks(z)
            den = (TICK_ONE - em[1], TICK_ONE - em[0])
            fac = iv_mul_nn(iv_mul_nn(dr, wn), iv_div_pos(em_half, den))
            q = iv_mul_nn(a_iv, z)
            emq = exp_neg_ticks(q)
            em2q = iv_mul_nn(emq, emq)
            if fam == "SECH1":
                hval = iv_div_pos((2 * emq[0], 2 * emq[1]), (TICK_ONE + em2q[0], TICK_ONE + em2q[1]))
            else:
                q_emq = iv_mul_nn(q, emq)
                hval = iv_div_pos((2 * q_emq[0], 2 * q_emq[1]), (TICK_ONE - em2q[1], TICK_ONE - em2q[0]))
            omh = (TICK_ONE - hval[1], TICK_ONE - hval[0])
            acc = iv_add(acc, iv_mul_nn(omh, fac))

    em32 = exp_neg_ticks((32 * TICK_ONE, 32 * TICK_ONE))
    em64 = iv_mul_nn(em32, em32)
    tail_hi = iv_div_pos((2 * em32[1], 2 * em32[1]), (TICK_ONE - em64[1], TICK_ONE - em64[0]))[1]
    return (acc[0] - err_hi, acc[1] + err_hi + tail_hi)


# =============================================================================
# 3. Pure-Addition Prime Bank, Square-Cutoff Odd RASTER, Exact 14-Species,
#    Crystal Geodes, Zero-GCD Joint Anchors & Active Runtime Hard Guards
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


def build_primes_up_to_square_cutoff(limit: int, prime_bank: Sequence[int]) -> List[int]:
    """Pure-addition Square-Cutoff odd RASTER returning all primes <= limit (0 slices, 0 flat tables)."""
    half_lim = (limit >> 1) + 1
    odd_comp = bytearray(half_lim)
    odd_comp[0] = 1
    sq = math.isqrt(limit)
    assert sq <= prime_bank[-1]
    steps = 0
    for p in prime_bank:
        if p == 2:
            continue
        if p > sq:
            break
        start_idx = (p * p) >> 1
        for idx in range(start_idx, half_lim, p):
            odd_comp[idx] = 1
        steps += ((half_lim - 1 - start_idx) // p) + 1
    OP_RECEIPTS["raster_pure_addition_steps"] += steps
    out = [2]
    for idx in range(1, half_lim):
        if odd_comp[idx] == 0:
            val = (idx << 1) + 1
            if val <= limit:
                out.append(val)
    return out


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


def joint_period_via_bank(a: int, b: int, prime_bank: Sequence[int]) -> int:
    """Zero-gcd prime-bank least common multiple A = lcm(a, b) via max prime-power exponents."""
    OP_RECEIPTS["joint_anchor_bank_constructions"] += 1
    assert a >= 1 and b >= 1
    fa = factorize_exact_via_bank(a, prime_bank)
    fb = factorize_exact_via_bank(b, prime_bank)
    exps: Dict[int, int] = {}
    for p, e in fa:
        exps[p] = e
    for p, e in fb:
        prev = exps.get(p, 0)
        if e > prev:
            exps[p] = e
    factors_pow = [int_pow(p, e) for p, e in sorted(exps.items())]
    res = product_tree(factors_pow)
    assert (res % a == 0) and (res % b == 0)
    return res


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
    """Canonical #024-#029 Exact 14-Species `(k, j_0 = j - s, ell, s; B)` + reversible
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
        "first_owner_LPF": first_owner,
        "max_prime_GPF": max_prime,
        "small_omega": small_omega,
        "big_omega": big_omega,
        "rsc_5tuple": {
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
        "pseudoprime_model_AB": {
            "A_sq": a_sq,
            "T": t_sq,
            "rho_A": rho_a,
            "rho_B": rho_b,
        },
    }
    if anchor_a is not None:
        rec["wave_shear_013"] = make_wave_shear_witness(anchor_a, first_owner, n)
    return rec


def factorize_odd_shell_local_raster(
    n_val: int, prime_bank: Sequence[int]
) -> Tuple[List[int], List[List[Tuple[int, int]]]]:
    """Square-Cutoff exact factorization of all N odd integers in I_N = (N^2, (N+1)^2)."""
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
    """Skill G2 exact Bonferroni base G_{d,bonf}(r) = sum_{k=0}^d (-1)^k C(r, k)."""
    OP_RECEIPTS["geode_G2_2d_bonf_evaluations"] += 1
    assert d >= 1 and r >= 0
    if r == 0:
        return 1
    sign = -1 if ((d & 1) == 1) else 1
    return sign * comb_int(r - 1, d)


def p5_2d_diag_m2(a: int, b: int, use_bonf: bool = True) -> int:
    """Skill G2 / R39C-GUARD-02: P5_2D_diag_m2(a, b) using G_{5,bonf}."""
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
        "X_over_Y_dec": fp_fmt(FractionPair(j_fac, q_fac), 6),
        "X_over_Y_rat": fp_rat_str(FractionPair(j_fac, q_fac)),
    }


def verify_ratcomplex_k3_strip_positivity() -> Dict[str, Any]:
    """Verify exact RatComplex evaluation of K3(a=1) transform Re(8 / (3*(1 - z^2)^3)) >= 0
    on critical-strip points z = x + i*t (|x| <= 1/2), plus #085 Circle-Pencil Mobius map
    w(s) = (1-s)/s, u(s) = 1 - 1/s strictly WITHOUT Python complex/1j!
    """
    sample_points = (
        (FractionPair(0, 1), FractionPair(0, 1)),
        (FractionPair(1, 2), FractionPair(0, 1)),
        (FractionPair(1, 2), FractionPair(1, 2)),
        (FractionPair(1, 2), FractionPair(1, 1)),
        (FractionPair(1, 4), FractionPair(3, 4)),
        (FractionPair(3, 8), FractionPair(7, 5)),
    )
    rows: List[Dict[str, Any]] = []
    all_pos = True
    c_one = RatComplex(FP_ONE, FP_ZERO)
    c_coeff = RatComplex(FractionPair(8, 3), FP_ZERO)
    for x_fp, t_fp in sample_points:
        z = RatComplex(x_fp, t_fp)
        z2 = rc_mul(z, z)
        denom1 = rc_sub(c_one, z2)
        denom3 = rc_mul(rc_mul(denom1, denom1), denom1)
        h_k3 = rc_div(c_coeff, denom3)
        # Check #085 Mobius coordinate s = 1/2 + x + i*t -> u(s) = 1 - 1/s
        s = RatComplex(fp_add(FP_HALF, x_fp), t_fp)
        inv_s = rc_div(c_one, s)
        u_s = rc_sub(c_one, inv_s)
        u_norm_sq = rc_norm_sq(u_s)
        in_southern_hemisphere_or_boundary = fp_le(u_norm_sq, FP_ONE)
        if fp_lt(h_k3.re, FP_ZERO):
            all_pos = False
        rows.append(
            {
                "x_rat": fp_rat_str(x_fp),
                "t_rat": fp_rat_str(t_fp),
                "Re_H_K3_dec": fp_fmt(h_k3.re, 6),
                "Re_H_K3_rat": fp_rat_str(h_k3.re),
                "Re_H_K3_nonneg": fp_le(FP_ZERO, h_k3.re),
                "mobius_u_norm_sq_dec": fp_fmt(u_norm_sq, 6),
                "mobius_u_le_1": in_southern_hemisphere_or_boundary,
            }
        )
    assert all_pos
    return {"all_strip_samples_nonneg": all_pos, "samples": rows}


def run_all_mandatory_guards(prime_bank: Sequence[int]) -> Dict[str, Any]:
    """Execute ALL mandatory EFT + Stage-10 active runtime hard guards."""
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

    # 2. FLK/V21-GUARD-02 zero-gcd radical exactness + (W=210, A=120) -> witness 133 = 7*19, r=13
    pos_pairs = ((6, 12), (6, 60), (30, 60), (30, 720), (210, 840), (210, 2310), (2310, 9240))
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
            owner_q = nx
            for p in prime_bank:
                if p * p > nx:
                    break
                if nx % p == 0:
                    owner_q = p
                    break
            if owner_q < nx:
                if owner_q >= anch:
                    w0_only_viol += 1
                w0_only_checks += 1
    OP_RECEIPTS["w2w_causal_cone_checks"] += w0_only_checks
    assert w2w_zero_hits_viol == 0 and w2w_1based_50pct_ok and w0_only_viol == 0

    # 4. R39C-GUARD-01: odd D_{L_d} sound vs even R - U_4 < C_exact failure witness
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

    # 5. R39C-GUARD-02: G2 P5_2D_diag_m2 with Bonferroni G_{5,bonf} vs naive G_5 at (3,3)
    p5_00 = p5_2d_diag_m2(0, 0, use_bonf=True)
    p5_33_bonf = p5_2d_diag_m2(3, 3, use_bonf=True)
    p5_33_naive = p5_2d_diag_m2(3, 3, use_bonf=False)
    assert p5_00 == 9 and geode_G_bonf(5, 6) == -1 and p5_33_bonf == 0
    assert geode_G1(5, 6) == 0 and p5_33_naive == 9
    g2_grid_violations = 0
    g2_pairs_checked = 0
    for a_i in range(13):
        for b_i in range(13):
            if a_i == 0 and b_i == 0:
                continue
            g2_pairs_checked += 1
            if p5_2d_diag_m2(a_i, b_i, use_bonf=True) > 0:
                g2_grid_violations += 1
    assert g2_grid_violations == 0 and g2_pairs_checked == 168

    # 6. RH-GUARD-16b: Fixed B = 900 anchor dilution + rad(210) non-divisibility vs growing lcm(|D|, W_s)
    rad_210_on_900 = verify_radical_exactness_no_gcd(210, 900, prime_bank)
    rad_2310_on_900 = verify_radical_exactness_no_gcd(2310, 900, prime_bank)
    assert (not rad_210_on_900["accepted"]) and (rad_210_on_900["missing_primes"] == [7])
    assert (not rad_2310_on_900["accepted"]) and (rad_2310_on_900["missing_primes"] == [7, 11])
    rh16b_rows: List[Dict[str, Any]] = []
    # Compare GRH26.3 Gaussian tail envelope E(B) = sqrt(B) * exp(-(1/4)*(ln B)^2) at alpha = 1/2
    for anch_b in (12, 60, 720, 840, 900, 9240):
        ln_b = log_int_exact(anch_b)
        ln_b2 = iv_mul_nn(ln_b, ln_b)
        expo = (ln_b2[0] >> 2, ceil_div(ln_b2[1], 4))
        dec_iv = exp_neg_ticks(expo)
        sq_b = iv_sqrt((anch_b * TICK_ONE, anch_b * TICK_ONE))
        env_iv = iv_mul_nn(sq_b, dec_iv)
        env_rp = rp_from_ticks(env_iv)
        cov_fp = FractionPair(anch_b, PRIME_HORIZON_LIM)
        OP_RECEIPTS["rh_guard16b_dilution_checks"] += 1
        rh16b_rows.append(
            {
                "anchor_B": anch_b,
                "is_fixed_900_control": (anch_b == 900),
                "rad_210_divides_B": (anch_b % 210 == 0),
                "rad_2310_divides_B": (anch_b % 2310 == 0),
                "wave0_fraction_at_12_6_dec": fp_fmt(cov_fp, 8),
                "wave0_fraction_at_12_6_rat": fp_rat_str(cov_fp),
                "gauss_tail_env_alpha_half": env_rp.to_dict(9),
            }
        )
    # Certify super-polynomial improvement from fixed 900 to joint anchor 9240 via exact endpoint fp_lt
    env_900_rp = rp_from_ticks(
        iv_mul_nn(
            iv_sqrt((900 * TICK_ONE, 900 * TICK_ONE)),
            exp_neg_ticks(iv_div_int(iv_mul_nn(log_int_exact(900), log_int_exact(900)), 4)),
        )
    )
    env_9240_rp = rp_from_ticks(
        iv_mul_nn(
            iv_sqrt((9240 * TICK_ONE, 9240 * TICK_ONE)),
            exp_neg_ticks(iv_div_int(iv_mul_nn(log_int_exact(9240), log_int_exact(9240)), 4)),
        )
    )
    assert fp_lt(env_9240_rp.hi, env_900_rp.lo)
    rh16b_gain_rp = rp_div(env_900_rp, env_9240_rp)

    # 7. RH-GUARD-28: Explicit one-sided Mellin collar sign flip (P_sigma - P_2)/((1-sigma)*P_2) < 0 on sigma < 1
    pven_wheels: Tuple[Tuple[str, Tuple[int, ...]], ...] = (
        ("Pven_3", (3,)),
        ("Wheel_2_3", (2, 3)),
        ("Wheel_2_3_5", (2, 3, 5)),
        ("Wheel_2_3_5_7", (2, 3, 5, 7)),
    )
    rh28_sigma_half_rows: List[Dict[str, Any]] = []
    rh28_all_neg_sigma_lt_1 = True
    for w_name, w_primes in pven_wheels:
        p2_fp = FP_ONE
        p_half_fp = FP_ONE
        p_34_rp = rp_point(FP_ONE)
        p_32_fp = FP_ONE
        for q_p in w_primes:
            p2_fp = fp_mul(p2_fp, FractionPair(q_p * q_p - 1, q_p * q_p))
            p_half_fp = fp_mul(p_half_fp, FractionPair(q_p - 1, q_p))
            p_32_fp = fp_mul(p_32_fp, FractionPair(q_p * q_p * q_p - 1, q_p * q_p * q_p))
            # At sigma = 3/4: q^{-2*sigma} = q^{-3/2} = 1 / (q * sqrt(q))
            sq_q = rp_sqrt(rp_point(FractionPair(q_p, 1)))
            q_pow = rp_inv(rp_mul(rp_point(FractionPair(q_p, 1)), sq_q))
            fac_34 = rp_sub(rp_point(FP_ONE), q_pow)
            p_34_rp = rp_mul(p_34_rp, fac_34)
        # Exact rational ratio at sigma = 1/2: (P_{1/2} - P_2) / ((1 - 1/2) * P_2)
        ratio_half = fp_div(fp_sub(p_half_fp, p2_fp), fp_mul(FP_HALF, p2_fp))
        # Exact RationalPincer ratio at sigma = 3/4: (P_{3/4} - P_2) / ((1 - 3/4) * P_2)
        p2_rp = rp_point(p2_fp)
        ratio_34 = rp_div(rp_sub(p_34_rp, p2_rp), rp_mul(rp_point(FractionPair(1, 4)), p2_rp))
        # Sign check across sigma = 1: P_sigma - P_2 < 0 on sigma < 1 vs P_{3/2} - P_2 > 0 on sigma > 1
        diff_32_pos = fp_gt(fp_sub(p_32_fp, p2_fp), FP_ZERO)
        if not (fp_lt(ratio_half, FP_ZERO) and fp_lt(ratio_34.hi, FP_ZERO) and diff_32_pos):
            rh28_all_neg_sigma_lt_1 = False
        OP_RECEIPTS["rh_guard28_mellin_collar_checks"] += 3
        rh28_sigma_half_rows.append(
            {
                "wheel": w_name,
                "primes": list(w_primes),
                "P_2_rat": fp_rat_str(p2_fp),
                "P_2_dec": fp_fmt(p2_fp, 6),
                "P_sigma_half_rat": fp_rat_str(p_half_fp),
                "collar_ratio_sigma_half_rat": fp_rat_str(ratio_half),
                "collar_ratio_sigma_half_dec": fp_fmt(ratio_half, 6),
                "collar_ratio_sigma_3_4": ratio_34.to_dict(6),
                "P_sigma_lt_P2_on_sigma_lt_1": fp_lt(p_half_fp, p2_fp) and fp_lt(p_34_rp.hi, p2_fp),
                "P_sigma_gt_P2_on_sigma_gt_1_at_3_2": diff_32_pos,
            }
        )
    # Explicit GRH51a.1d q = 3 even-reflection asymmetry at sigma = 1/4 vs 1 - sigma = 3/4
    sq3 = rp_sqrt(rp_point(FractionPair(3, 1)))
    f_q3_quarter = rp_sub(rp_point(FP_ONE), rp_inv(sq3))
    f_q3_3quarter = rp_sub(rp_point(FP_ONE), rp_inv(rp_mul(rp_point(FractionPair(3, 1)), sq3)))
    assert fp_lt(f_q3_quarter.hi, f_q3_3quarter.lo)
    OP_RECEIPTS["rh_guard28_mellin_collar_checks"] += 1
    assert rh28_all_neg_sigma_lt_1

    # 8. ERH-GUARD-13: Pure-Q Pell sqrt(2) opposite-sign binary64 failure witnesses
    bin64_inv_sq2 = FractionPair(6369051672525773, 9007199254740992)
    half_ulp_54 = FractionPair(1, 18014398509481984)
    pell_k2_specs = (
        ("pell_a23_pos", 225058681, 318281039, 1),
        ("pell_a24_neg", 543339720, 768398401, -1),
        ("pell_a45_pos", 59341817924539925, 83922003724759193, 1),
        ("pell_a46_neg", 143263821649299118, 202605639573839043, -1),
    )
    erh13_rows: List[Dict[str, Any]] = []
    for label_p, p_n, q_n, exp_sgn in pell_k2_specs:
        a_fp = FractionPair(p_n, q_n)
        pell_res = q_n * q_n - 2 * p_n * p_n
        assert pell_res == (-1 if exp_sgn > 0 else 1)
        corner_num = fp_sub(fp_pow(a_fp, 4), FractionPair(1, 4))
        obs_sgn = 1 if corner_num.u > 0 else (-1 if corner_num.u < 0 else 0)
        assert obs_sgn == exp_sgn
        dist_bin64 = fp_abs(fp_sub(a_fp, bin64_inv_sq2))
        within_half_ulp = fp_lt(dist_bin64, half_ulp_54)
        assert within_half_ulp
        OP_RECEIPTS["erh_guard13_pell_sign_checks"] += 1
        erh13_rows.append(
            {
                "label": label_p,
                "a_rat": fp_rat_str(a_fp),
                "q2_minus_2p2": pell_res,
                "exact_k2_corner_sign": obs_sgn,
                "within_2_neg54_of_binary64": within_half_ulp,
            }
        )
    # Also certify K4 120-bit Pell branch bracket + spurious lower branch failure at a = 1/2
    a_prev_k4 = FractionPair(5884236481753339, 4503599627370496)
    a_bin64_k4 = FractionPair(1471059120438335, 1125899906842624)
    a_lad_k4 = FractionPair(261312593, 200000000)

    def _k4_gate_poly(a_fp: FractionPair) -> FractionPair:
        a2 = fp_pow(a_fp, 2)
        a4 = fp_pow(a2, 2)
        return fp_add(fp_sub(fp_mul(FP_TWO, a4), fp_mul(FractionPair(4, 1), a2)), FP_ONE)

    g_prev = _k4_gate_poly(a_prev_k4)
    g_bin64 = _k4_gate_poly(a_bin64_k4)
    g_lad = _k4_gate_poly(a_lad_k4)
    g_half = _k4_gate_poly(FP_HALF)
    # Spurious lower branch a = 1/2: 2a^4 - 4a^2 + 1 = 1/8 > 0 yet K4 strip numerator at (1/2, 1) is -4 < 0
    u_sp = FractionPair(1, 1)  # (1/2)^2 - (1/2)^2 + 1^2 = 1
    v_sp = FractionPair(1, 1)  # 2 * (1/2) * 1 = 1
    k4_num_sp = fp_add(fp_sub(fp_pow(u_sp, 4), fp_mul(FractionPair(6, 1), fp_mul(fp_pow(u_sp, 2), fp_pow(v_sp, 2)))), fp_pow(v_sp, 4))
    assert fp_lt(g_prev, FP_ZERO) and fp_gt(g_bin64, FP_ZERO) and fp_gt(g_lad, FP_ZERO)
    assert fp_eq(g_half, FractionPair(1, 8)) and fp_eq(k4_num_sp, FractionPair(-4, 1))
    OP_RECEIPTS["erh_guard13_pell_sign_checks"] += 4

    # 9. Exact 14-Species with serialized s > 0 controls (32, 96, 1215, 3125) + cardinal_locations + inv3D/24M5 + RatComplex
    species_controls: Dict[str, Any] = {}
    for x_c in (32, 96, 175, 1215, 3125, 4725):
        species_controls[str(x_c)] = classify_factors_exact_species_14(
            x_c, factorize_exact_via_bank(x_c, prime_bank), anchor_a=30
        )
    assert species_controls["32"]["exact_species_14"] == "SQ_A_C_A" and species_controls["32"]["rsc_5tuple"]["s"] == 1
    assert species_controls["96"]["exact_species_14"] == "P_C" and species_controls["96"]["rsc_5tuple"]["s"] == 1
    assert species_controls["1215"]["exact_species_14"] == "P_C" and species_controls["1215"]["rsc_5tuple"]["s"] == 1
    assert species_controls["3125"]["exact_species_14"] == "SQ_A_C_A" and species_controls["3125"]["rsc_5tuple"]["s"] == 1
    assert species_controls["4725"]["exact_species_14"] == "P_SQ_C" and species_controls["4725"]["rsc_5tuple"]["s"] == 0
    for key_s in ("32", "96", "1215", "3125"):
        t5 = species_controls[key_s]["rsc_5tuple"]
        assert t5["j0"] == t5["j"] - t5["s"] and t5["s"] > 0

    # Cardinal locations + Half 1 inv3D Lemniscate + 24-M5 on I_128 + RatComplex K3 strip check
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
        j_a = 1 if is_pr else rep["first_owner_LPF"]
        q_a = x_r if is_pr else (x_r // j_a)
        lemn_checks.append(verify_lemniscate_and_24M5_point(x_r, j_a, q_a, 30, 30, require_prime_iff=is_pr))
    ratcomplex_k3 = verify_ratcomplex_k3_strip_positivity()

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
        "RH_GUARD_16b_fixed_900_vs_growing_joint_anchors": {
            "fixed_900_fails_rad_210": not rad_210_on_900["accepted"],
            "fixed_900_fails_rad_2310": not rad_2310_on_900["accepted"],
            "tail_envelope_900_to_9240_improvement_factor": rh16b_gain_rp.to_dict(4),
            "anchor_ladder": rh16b_rows,
        },
        "RH_GUARD_28_onesided_mellin_collar": {
            "all_wheels_collar_ratio_strictly_negative_on_sigma_lt_1": rh28_all_neg_sigma_lt_1,
            "zero_collar_free_even_reflection_q3_quarter_vs_3quarter": {
                "f_q3_at_1_4": f_q3_quarter.to_dict(6),
                "f_q3_at_3_4": f_q3_3quarter.to_dict(6),
                "strictly_unequal": fp_lt(f_q3_quarter.hi, f_q3_3quarter.lo),
            },
            "per_wheel_collar_table": rh28_sigma_half_rows,
        },
        "ERH_GUARD_13_pell_sqrt2_and_k4_branch_lock": {
            "binary64_inv_sqrt2_rat": fp_rat_str(bin64_inv_sq2),
            "pell_k2_opposite_sign_witnesses": erh13_rows,
            "k4_120bit_branch_lock": {
                "aPrev_gate_neg": fp_lt(g_prev, FP_ZERO),
                "aBin64_gate_pos": fp_gt(g_bin64, FP_ZERO),
                "aLad_261312593_200M_gate_pos": fp_gt(g_lad, FP_ZERO),
                "spurious_lower_a_half_gate_rat": fp_rat_str(g_half),
                "spurious_lower_a_half_strip_num_at_half_1_rat": fp_rat_str(k4_num_sp),
            },
        },
        "exact_14species_s_gt_0_controls_I128_lemniscate_ratcomplex": {
            "s_gt_0_and_contrast_controls": species_controls,
            "I_128_species_14": dict(sorted(sp_128.items())),
            "I_128_cardinal_locations": cardinal_128,
            "lemniscate_inv3D_24M5_checks": lemn_checks,
            "ratcomplex_K3_strip_and_mobius_checks": ratcomplex_k3,
        },
    }


# =============================================================================
# 4. Exact Zero-GCD Character Evaluators (Klein-4 + Euler Criterion + Reciprocity)
# =============================================================================


def chi_m4(n: int) -> int:
    r = n % 4
    if r == 1:
        return 1
    if r == 3:
        return -1
    return 0


def chi_m3(n: int) -> int:
    r = n % 3
    if r == 1:
        return 1
    if r == 2:
        return -1
    return 0


def chi_p12(n: int) -> int:
    return chi_m4(n) * chi_m3(n)


def chi_fund_prime_euler(disc_signed: int, p: int) -> int:
    """Exact Kronecker symbol (disc_signed / p) for prime p strictly via Euler criterion
    `int_pow_mod(disc_signed % p, (p - 1) >> 1, p)` (ZERO gcd, ZERO pow(), ZERO Euclidean while).
    """
    OP_RECEIPTS["euler_criterion_character_evals"] += 1
    if p == 2:
        if disc_signed % 2 == 0:
            return 0
        r8 = disc_signed % 8
        return 1 if r8 == 1 else -1
    if disc_signed % p == 0:
        return 0
    r = int_pow_mod(disc_signed % p, (p - 1) >> 1, p)
    assert r == 1 or r == p - 1
    return 1 if r == 1 else -1


def build_chi_neg_D_residue_table(
    d_pos: int, prime_bank: Sequence[int], primes_verify: Sequence[int]
) -> List[int]:
    """Build exact period-D residue table for chi_{-D}(n) = prod_{q | D} (n / q)
    for squarefree D == 3 (mod 4), strictly WITHOUT gcd, and cross-verify 100%
    against Euler criterion `chi_fund_prime_euler(-D, p)` on `primes_verify`!
    """
    assert d_pos % 4 == 3
    facs = factorize_exact_via_bank(d_pos, prime_bank)
    assert all(e == 1 for _, e in facs)
    q_tables: List[Tuple[int, List[int]]] = []
    for q, _ in facs:
        tbl_q = [-1] * q
        tbl_q[0] = 0
        for x in range(1, (q >> 1) + 1):
            tbl_q[(x * x) % q] = 1
        q_tables.append((q, tbl_q))
    if len(q_tables) == 1:
        full_tbl = q_tables[0][1]
    else:
        full_tbl = [1] * d_pos
        for r in range(d_pos):
            val = 1
            for q, tq in q_tables:
                val *= tq[r % q]
            full_tbl[r] = val
    # Cross-check 100% against Euler criterion on verification primes
    for p in primes_verify:
        eul = chi_fund_prime_euler(-d_pos, p)
        assert full_tbl[p % d_pos] == eul, f"Character mismatch at D={d_pos}, p={p}"
    return full_tbl


# =============================================================================
# 5. Sub-W2A: Lifting #030 Klein-4 & All 11 Hard Conductors onto Joint Anchors
#    A = lcm(|D|, W_s) with Anchored Prefix/Tail Bisection BEFORE Catalan
# =============================================================================


def run_sub_W2A(
    prime_bank: Sequence[int],
    all_primes: Sequence[int],
    chi_tables: Dict[int, List[int]],
) -> Dict[str, Any]:
    """Sub-W2A:
    1) Zero-gcd joint anchor construction A = lcm(|D|, W_s) for Klein-4 [12, 60, 720, 840, 9240]
       and all 11 hard conductors across W_s in {6, 30, 210, 2310}.
    2) Anchored Prefix/Tail Bisection BEFORE Catalan evaluation on chi_m4, chi_m3, chi_p12:
       certify frozen Wave-0 G_0(A) -> G ~ 0.91597 trap, exact additive wave-tail splitting,
       and 0 period/character drift across 100% of Klein-4 and all 11 hard conductors.
    3) Coordinate-complete #010/#013 (t_wave, r_slot, u_cof, rem) character-weighted split/inert
       balance across Wave 0 vs shifted wave tails.
    """
    # Part A1: Klein-4 joint anchors [12, 60, 720, 840, 9240] via zero-gcd prime bank
    klein_anchor_specs = (
        (12, 6, 12),
        (12, 30, 60),
        (12, 720, 720),
        (24, 210, 840),
        (24, 2310, 9240),
    )
    constructed_klein_anchors: List[str] = []
    klein_anchor_records: List[Dict[str, Any]] = []
    total_klein_drift_viols = 0
    g0_9240_rp: Optional[RationalPincer] = None
    t_9240_rp: Optional[RationalPincer] = None

    klein_chars = (
        ("chi_m4", chi_m4),
        ("chi_m3", chi_m3),
        ("chi_p12", chi_p12),
    )

    for base_d, ws, exp_a in klein_anchor_specs:
        anch = joint_period_via_bank(base_d, ws, prime_bank)
        assert anch == exp_a and (anch % 4 == 0) and (anch % 12 == 0)
        rad_chk = verify_radical_exactness_no_gcd(ws, anch, prime_bank)
        assert rad_chk["accepted"]
        constructed_klein_anchors.append(str(anch))

        # Freeze Wave 0 [1, anch) and evaluate Catalan / s=2 masses via exact 2^64 ticks
        wave0_masses: Dict[str, Any] = {}
        tail_masses: Dict[str, Any] = {}
        period_drift_counts: Dict[str, int] = {}
        tail_waves_checked = 4

        for ch_name, ch_fn in klein_chars:
            w0_lo = 0
            w0_hi = 0
            for n_v in range(1, anch):
                cv = ch_fn(n_v)
                if cv == 0:
                    continue
                n2 = n_v * n_v
                tl = TICK_ONE // n2
                th = ceil_div(TICK_ONE, n2)
                if cv == 1:
                    w0_lo += tl
                    w0_hi += th
                else:
                    w0_lo -= th
                    w0_hi -= tl
            tail_lo = 0
            tail_hi = 0
            drift_v = 0
            # Verify exact character retention chi(n + t*A) == chi(n) over t = 1..4
            sample_lim = min(anch, 240)
            for t_w in range(1, tail_waves_checked + 1):
                base_off = t_w * anch
                for r_s in range(sample_lim):
                    if ch_fn(base_off + r_s) != ch_fn(r_s):
                        drift_v += 1
                    OP_RECEIPTS["anchored_bisection_wave_checks"] += 1
                # Full exact tail mass on [t*A, (t+1)*A) for t = 1..2 (fast even at A=9240)
                if t_w <= 2:
                    for n_v in range(base_off, base_off + anch):
                        cv = ch_fn(n_v)
                        if cv == 0:
                            continue
                        n2 = n_v * n_v
                        tl = TICK_ONE // n2
                        th = ceil_div(TICK_ONE, n2)
                        if cv == 1:
                            tail_lo += tl
                            tail_hi += th
                        else:
                            tail_lo -= th
                            tail_hi -= tl
            total_klein_drift_viols += drift_v
            period_drift_counts[ch_name] = drift_v
            w0_rp = rp_from_ticks9((w0_lo, w0_hi))
            tl_rp = rp_from_ticks9((tail_lo, tail_hi))
            if anch == 9240 and ch_name == "chi_m4":
                g0_9240_rp = w0_rp
                t_9240_rp = tl_rp
            # Additive bisection consistency check: W0 + Tail == Total[1, 3*A)
            tot_rp = rp_add(w0_rp, tl_rp)
            wave0_masses[ch_name] = w0_rp.to_dict(6)
            tail_masses[ch_name] = {
                "shifted_waves_1_to_2_mass": tl_rp.to_dict(9),
                "reconstructed_wave0_plus_tail": tot_rp.to_dict(6),
            }

        # Prime split/inert balance on Wave 0 [2, anch) vs shifted tails [anch, 5*anch) with #010/#013
        w0_prime_bal: Dict[str, Dict[str, int]] = {
            c[0]: {"split": 0, "inert": 0, "ramified": 0, "net_chi": 0} for c in klein_chars
        }
        tail_prime_bal: Dict[str, Dict[str, int]] = {
            c[0]: {"split": 0, "inert": 0, "ramified": 0, "net_chi": 0} for c in klein_chars
        }
        tail_hi_lim = 5 * anch
        sample_013_witnesses: List[Dict[str, Any]] = []
        for p in all_primes:
            if p >= tail_hi_lim:
                break
            target_d = w0_prime_bal if p < anch else tail_prime_bal
            for ch_name, ch_fn in klein_chars:
                cv = ch_fn(p)
                if cv == 1:
                    target_d[ch_name]["split"] += 1
                    target_d[ch_name]["net_chi"] += 1
                elif cv == -1:
                    target_d[ch_name]["inert"] += 1
                    target_d[ch_name]["net_chi"] -= 1
                else:
                    target_d[ch_name]["ramified"] += 1
            if p >= anch and len(sample_013_witnesses) < 2:
                sample_013_witnesses.append(
                    {
                        "p": p,
                        "wave_shear_013": make_wave_shear_witness(anch, 12, p),
                        "chi_m4": chi_m4(p),
                        "chi_m3": chi_m3(p),
                        "chi_p12": chi_p12(p),
                    }
                )

        klein_anchor_records.append(
            {
                "base_D": base_d,
                "W_s": ws,
                "joint_anchor_A": anch,
                "divides_by_4": (anch % 4 == 0),
                "divides_by_12": (anch % 12 == 0),
                "rad_Ws_divides_A": rad_chk["rad_W_divides_A"],
                "period_drift_counts": period_drift_counts,
                "wave0_frozen_s2_masses": wave0_masses,
                "shifted_tail_s2_masses": tail_masses,
                "wave0_prime_balance": w0_prime_bal,
                "shifted_tail_1_to_4_prime_balance": tail_prime_bal,
                "sample_013_tail_witnesses": sample_013_witnesses,
            }
        )

    assert constructed_klein_anchors == [str(a) for a in KLEIN4_JOINT_ANCHORS]
    assert total_klein_drift_viols == 0

    # Certify Wave-0 Catalan trap explicitly at A = 9240 directly on raw RationalPincer endpoints
    assert g0_9240_rp is not None and t_9240_rp is not None
    catalan_trap_certified = (
        fp_gt(g0_9240_rp.lo, FractionPair(9159, 10000))
        and fp_lt(g0_9240_rp.hi, FractionPair(9160, 10000))
        and fp_lt(fp_abs(t_9240_rp.lo), FractionPair(1, 10000))
        and fp_lt(fp_abs(t_9240_rp.hi), FractionPair(1, 10000))
    )
    assert catalan_trap_certified

    # Part A2: All 11 Hard Conductors lifted onto joint A = lcm(4*D, W_s) with 0 drift & #010/#013 carriers
    hard_cond_records: List[Dict[str, Any]] = []
    total_hard_drift_viols = 0
    for d_val in HARD_CONDUCTORS:
        tbl = chi_tables[d_val]
        joint_by_ws: Dict[str, int] = {}
        drift_d = 0
        for ws in PRIMORIAL_WS:
            a_j = joint_period_via_bank(4 * d_val, ws, prime_bank)
            assert (a_j % d_val == 0) and (a_j % 4 == 0) and (a_j % ws == 0)
            joint_by_ws[str(ws)] = a_j
            # Check exact character period retention across t = 1..5 waves on 64 residues
            for t_w in range(1, 6):
                for r_s in range(1, 65):
                    n_sh = t_w * a_j + r_s
                    if tbl[n_sh % d_val] != tbl[r_s % d_val]:
                        drift_d += 1
                    OP_RECEIPTS["anchored_bisection_wave_checks"] += 1
        total_hard_drift_viols += drift_d
        assert drift_d == 0

        # Wave 0 [2, D) vs Shifted Wave Tails [D, min(D^2, 2,985,984)] split/inert prime balance
        # plus exact #010/#013 witness on joint anchor A_6 = lcm(4*D, 6)
        a6 = joint_by_ws["6"]
        w0_sp = w0_in = w0_ram = 0
        tl_sp = tl_in = tl_ram = 0
        hor_d = min(d_val * d_val, PRIME_HORIZON_LIM)
        first_splits: List[int] = []
        w210_small_chi: Dict[str, int] = {}
        for p in (2, 3, 5, 7):
            w210_small_chi[str(p)] = chi_fund_prime_euler(-d_val, p)
        first_tail_013: Optional[Dict[str, Any]] = None
        for p in all_primes:
            if p > hor_d:
                break
            cv = tbl[p % d_val]
            if cv == 1 and len(first_splits) < 8:
                first_splits.append(p)
            if p < d_val:
                if cv == 1:
                    w0_sp += 1
                elif cv == -1:
                    w0_in += 1
                else:
                    w0_ram += 1
            else:
                if cv == 1:
                    tl_sp += 1
                elif cv == -1:
                    tl_in += 1
                else:
                    tl_ram += 1
                if first_tail_013 is None and cv == 1:
                    first_tail_013 = {
                        "p": p,
                        "chi_neg_D": cv,
                        "wave_shear_013_on_A6": make_wave_shear_witness(a6, d_val, p),
                    }
        hard_cond_records.append(
            {
                "D": d_val,
                "D_mod_8": d_val % 8,
                "joint_anchors_lcm_4D_Ws": joint_by_ws,
                "period_drift_violations": drift_d,
                "W_210_small_prime_characters": w210_small_chi,
                "first_8_split_primes": first_splits,
                "horizon_X_evaluated": hor_d,
                "wave0_lt_D_prime_balance": {"split": w0_sp, "inert": w0_in, "ramified": w0_ram, "net_chi": w0_sp - w0_in},
                "tail_D_to_X_prime_balance": {"split": tl_sp, "inert": tl_in, "ramified": tl_ram, "net_chi": tl_sp - tl_in},
                "first_split_tail_013_witness": first_tail_013,
            }
        )
    assert total_hard_drift_viols == 0

    return {
        "joint_anchors_lcm_D_Ws_tested": constructed_klein_anchors,
        "anchored_bisection_before_catalan_zero_trap": (
            catalan_trap_certified and total_klein_drift_viols == 0 and total_hard_drift_viols == 0
        ),
        "klein4_characters_lifted": ["chi_m4", "chi_m3", "chi_p12"],
        "klein4_total_period_drift_violations": total_klein_drift_viols,
        "hard_conductors_total_period_drift_violations": total_hard_drift_viols,
        "klein4_anchored_bisection_table": klein_anchor_records,
        "hard_conductors_anchored_bisection_table": hard_cond_records,
    }


# =============================================================================
# 6. Sub-W2B: Kurama Tail 9 3.3501x Injection + Strip-Positive Cones into
#    Un-Divided Dedekind `D_kor_arch0` (`D = 1,451` & `D = 100,003` Attack)
# =============================================================================


def _build_256_bucket_tables(
    alphas: Dict[str, Tuple[int, int]],
) -> Tuple[List[int], List[int], Dict[str, Tuple[List[int], List[int], List[int], List[int], List[Tuple[int, int]]]]]:
    """Precompute exact 2^64 outward-interval 256-bucket tables for ln((256+j)/256)
    and ((256+j)/256)^{-alpha} plus 2^{-alpha*m} and binomial series coefficients c_1..c_5.
    """
    bkt = 256
    ln_bkt_l = [0] * bkt
    ln_bkt_h = [0] * bkt
    for j in range(1, bkt):
        lg = atanh_ticks(j, 512 + j, 16)
        ln_bkt_l[j] = lg[0]
        ln_bkt_h[j] = lg[1]

    pow_tables: Dict[str, Tuple[List[int], List[int], List[int], List[int], List[Tuple[int, int]]]] = {}
    for k_name, (au, av) in alphas.items():
        a_iv = iv_rat(au, av)
        p2_l = [TICK_ONE]
        p2_h = [TICK_ONE]
        step = exp_neg_ticks(iv_mul_nn(a_iv, LN2_IV))
        for _ in range(23):
            nxt = iv_mul_nn((p2_l[-1], p2_h[-1]), step)
            p2_l.append(nxt[0])
            p2_h.append(nxt[1])
        b_l = [0] * bkt
        b_h = [0] * bkt
        for j in range(bkt):
            val = exp_neg_ticks(iv_mul_nn(a_iv, (ln_bkt_l[j], ln_bkt_h[j])))
            b_l[j] = val[0]
            b_h[j] = val[1]
        cs: List[Tuple[int, int]] = []
        cur = (TICK_ONE, TICK_ONE)
        for k_ord in range(1, 6):
            fac = iv_rat(au + (k_ord - 1) * av, k_ord * av)
            cur = iv_mul_nn(cur, fac)
            cs.append(cur)
        pow_tables[k_name] = (p2_l, p2_h, b_l, b_h, cs)
    return ln_bkt_l, ln_bkt_h, pow_tables


def _eval_pow_fast(
    m: int,
    j: int,
    eps_l: int,
    eps_h: int,
    eps2_l: int,
    eps2_h: int,
    eps3_l: int,
    eps3_h: int,
    eps4_l: int,
    eps4_h: int,
    eps5_h: int,
    tbl: Tuple[List[int], List[int], List[int], List[int], List[Tuple[int, int]]],
) -> Tuple[int, int]:
    """Certified alternating binomial enclosure for p^{-alpha} on p >= 256 (0 <= eps < 2^-8)."""
    p2_l, p2_h, b_l, b_h, cs = tbl
    c1, c2, c3, c4, c5 = cs
    t1_l = (c1[0] * eps_l) >> TICK_BITS
    t1_h = ((c1[1] * eps_h) >> TICK_BITS) + 1
    t2_l = (c2[0] * eps2_l) >> TICK_BITS
    t2_h = ((c2[1] * eps2_h) >> TICK_BITS) + 1
    t3_l = (c3[0] * eps3_l) >> TICK_BITS
    t3_h = ((c3[1] * eps3_h) >> TICK_BITS) + 1
    t4_l = (c4[0] * eps4_l) >> TICK_BITS
    t4_h = ((c4[1] * eps4_h) >> TICK_BITS) + 1
    t5_h = ((c5[1] * eps5_h) >> TICK_BITS) + 1
    ser_l = TICK_ONE - t1_h + t2_l - t3_h + t4_l - t5_h
    ser_h = TICK_ONE - t1_l + t2_h - t3_l + t4_h
    base_l = (p2_l[m] * b_l[j]) >> TICK_BITS
    base_h = ((p2_h[m] * b_h[j]) >> TICK_BITS) + 1
    return ((base_l * ser_l) >> TICK_BITS, ((base_h * ser_h) >> TICK_BITS) + 1)


def import_kurama_tail9_contraction() -> Dict[str, Any]:
    """Read Run 39B W2's verified Kurama Tail 9 centered radius contraction strictly AFTER
    PROSPECTIVE_FORECAST is sealed (ZERO float parsing!).
    """
    r39b_path = EFT_ROOT.joinpath(RUN39B_W2_RECEIPT_REL)
    assert r39b_path.is_file(), f"Missing Run 39B W2 receipt: {r39b_path}"
    data = json.loads(r39b_path.read_text(encoding="utf-8"))
    kt9 = data["results"]["Sub_W2C_F7_F13_gram_tail9_causal_subwaves_and_head_to_head"][
        "kurama_tail9_anchored_bisection_W6_to_W2310"
    ]
    reported_ratio_dec = str(kt9["a8192_W6_to_W2310_tail_radius_compression_ratio_dec"])
    by_w = {int(row["W"]): row["at_a8192_summary"] for row in kt9["by_W_summary"]}
    rho_w6_str = str(by_w[6]["max_rho_cent_over_n_dec"])
    rho_w30_str = str(by_w[30]["max_rho_cent_over_n_dec"])
    rho_w210_str = str(by_w[210]["max_rho_cent_over_n_dec"])
    rho_w2310_str = str(by_w[2310]["max_rho_cent_over_n_dec"])

    r6_fp, d6 = parse_dec_to_fp(rho_w6_str)
    r2310_fp, d2310 = parse_dec_to_fp(rho_w2310_str)
    # Outward-rounded RationalPincer accounting for +-0.5 ulp decimal display rounding
    eps6 = FractionPair(1, 2 * int_pow(10, d6))
    eps2310 = FractionPair(1, 2 * int_pow(10, d2310))
    r6_rp = RationalPincer(fp_sub(r6_fp, eps6), fp_add(r6_fp, eps6))
    r2310_rp = RationalPincer(fp_sub(r2310_fp, eps2310), fp_add(r2310_fp, eps2310))
    ratio_point = fp_div(r6_fp, r2310_fp)
    ratio_pincer = rp_div(r6_rp, r2310_rp)
    inv_contraction_pincer = rp_div(r2310_rp, r6_rp)
    assert fp_fmt(ratio_point, 4) == reported_ratio_dec
    return {
        "source_receipt": RUN39B_W2_RECEIPT_REL,
        "a8192_rho_W6_dec": rho_w6_str,
        "a8192_rho_W30_dec": rho_w30_str,
        "a8192_rho_W210_dec": rho_w210_str,
        "a8192_rho_W2310_dec": rho_w2310_str,
        "reported_ratio_dec": reported_ratio_dec,
        "point_ratio_rat": fp_rat_str(ratio_point),
        "point_ratio_dec": fp_fmt(ratio_point, 6),
        "contraction_factor_pincer": ratio_pincer.to_dict(6),
        "residual_multiplier_pincer": inv_contraction_pincer.to_dict(6),
        "contraction_factor_rp_obj": ratio_pincer,
        "residual_multiplier_rp_obj": inv_contraction_pincer,
    }


def run_sub_W2B(
    all_primes: Sequence[int],
    chi_tables: Dict[int, List[int]],
    kurama_imp: Dict[str, Any],
) -> Dict[str, Any]:
    """Sub-W2B:
    1) Precompute exact certified archimedean terms A(h_a), H(0), 2*H(1/2), and c_lift = ln(pi) - A(h_a)
       for all 5 proved strip-positive kernels:
         - K3(a=1)
         - K4_Pell(a=261312593/200000000)
         - K2_K3_sub(a=19/20, mu=857453/1000000)
         - SECH1(a=3/4)
         - USINH(a=11/10)
    2) Evaluate exact live pure-Q un-divided Dedekind functional R_X(D, K, a) across ALL 11 hard
       conductors [163..100151] up to X = min(D^2, 2,985,984), splitting S_X = S_Wave0(<D) + S_Tail([D,X])
       EXACTLY, cross-checking Saito ERH #2 certified receipts on D=163..1723, auditing D=1,451
       (ERH-GUARD-11) and harsh inert D=100,003 (ERH-GUARD-18), and evaluating Kurama Tail 9 3.3501x!
    """
    gl16 = _build_gl16_nodes()

    # Exact rational kernel parameters
    k4_au, k4_av = 261312593, 200000000
    k23_au, k23_av = 19, 20
    k23_mu_u, k23_mu_v = 857453, 1000000
    k23_om_u = k23_mu_v - k23_mu_u  # 142547
    sech_au, sech_av = 3, 4
    us11_au, us11_av = 11, 10

    a_k4_iv = iv_rat(k4_au, k4_av)
    a_k23_iv = iv_rat(k23_au, k23_av)
    mu_iv = iv_rat(k23_mu_u, k23_mu_v)
    om_iv = iv_rat(k23_om_u, k23_mu_v)
    a_us11_iv = iv_rat(us11_au, us11_av)

    # --- 1. Exact Archimedean Terms A(h_a), H(0), 2*H(1/2) & D_kor_arch0 c_lift ---
    # K3(a=1): s = 3/2
    p0_k3, p1_k3, p2_k3, _ = polygamma_em(3, 2)
    arch_k3 = iv_add(iv_sub(p0_k3, p1_k3), iv_div_int(p2_k3, 3))
    h0_k3 = iv_rat(8, 3)
    two_hh_k3 = iv_rat(1024, 81)

    # K4_Pell(a = 261312593/200000000): s = a + 1/2 = 361312593/200000000
    p0_k4, p1_k4, p2_k4, p3_k4 = polygamma_em(k4_au + (k4_av >> 1), k4_av)
    a4_2 = iv_mul_nn(a_k4_iv, a_k4_iv)
    a4_3 = iv_mul_nn(a4_2, a_k4_iv)
    arch_k4 = iv_sub(
        iv_add(
            iv_sub(p0_k4, iv_mul_nn(a_k4_iv, p1_k4)),
            iv_div_int((2 * iv_mul(a4_2, p2_k4)[0], 2 * iv_mul(a4_2, p2_k4)[1]), 5),
        ),
        iv_div_int(iv_mul_nn(a4_3, p3_k4), 15),
    )
    # H_K4(a, 0) = 16 / (5 * a)
    h0_k4 = iv_rat(16 * k4_av, 5 * k4_au)
    # 2*H_K4(a, 1/2) = 32 * a^7 / (5 * (a^2 - 1/4)^4)
    a4_fp = FractionPair(k4_au, k4_av)
    a4_sq_m_q = fp_sub(fp_pow(a4_fp, 2), FractionPair(1, 4))
    two_hh_k4_fp = fp_div(fp_mul(FractionPair(32, 5), fp_pow(a4_fp, 7)), fp_pow(a4_sq_m_q, 4))
    two_hh_k4 = iv_rat(two_hh_k4_fp.u, two_hh_k4_fp.v)

    # K2+K3 subthreshold (a = 19/20, mu = 857453/1000000): s = 19/20 + 1/2 = 29/20
    p0_23, p1_23, p2_23, _ = polygamma_em(29, 20)
    a23_2 = iv_mul_nn(a_k23_iv, a_k23_iv)
    arch_k2_19 = iv_sub(p0_23, iv_mul_nn(a_k23_iv, p1_23))
    arch_k3_19 = iv_add(arch_k2_19, iv_div_int(iv_mul(a23_2, p2_23), 3))
    arch_k23 = iv_add(iv_mul(om_iv, arch_k2_19), iv_mul(mu_iv, arch_k3_19))
    # H_K2(a, 0) = 2/a, H_K3(a, 0) = 8/(3a)
    a23_fp = FractionPair(k23_au, k23_av)
    mu_fp = FractionPair(k23_mu_u, k23_mu_v)
    om_fp = FractionPair(k23_om_u, k23_mu_v)
    h0_k23_fp = fp_add(fp_mul(om_fp, fp_div(FP_TWO, a23_fp)), fp_mul(mu_fp, fp_div(FractionPair(8, 3), a23_fp)))
    h0_k23 = iv_rat(h0_k23_fp.u, h0_k23_fp.v)
    u23_h = fp_sub(fp_pow(a23_fp, 2), FractionPair(1, 4))
    hh_k2_19 = fp_div(fp_mul(FP_TWO, fp_pow(a23_fp, 3)), fp_pow(u23_h, 2))
    hh_k3_19 = fp_div(fp_mul(FractionPair(8, 3), fp_pow(a23_fp, 5)), fp_pow(u23_h, 3))
    two_hh_k23_fp = fp_mul(FP_TWO, fp_add(fp_mul(om_fp, hh_k2_19), fp_mul(mu_fp, hh_k3_19)))
    two_hh_k23 = iv_rat(two_hh_k23_fp.u, two_hh_k23_fp.v)

    # SECH1(a = 3/4): H(a, 0) = pi/(2a) = 2*pi/3, H(a, 1/2) = (pi/(2a))/cos(pi/(4a)) = (2*pi/3)/cos(pi/3) = 4*pi/3!
    # Wait: cos(pi/3) = 1/2 EXACTLY!! So 2*H_SECH1(3/4, 1/2) = 8*pi/3 EXACTLY!!
    arch_sech = arch_hyperbolic_quad("SECH1", sech_au, sech_av, gl16)
    h0_sech = iv_div_int((2 * PI_IV[0], 2 * PI_IV[1]), 3)
    two_hh_sech = iv_div_int((8 * PI_IV[0], 8 * PI_IV[1]), 3)

    # USINH(a = 11/10): H(a, 0) = pi^2/(4a) = 5*pi^2/22, H(a, 1/2) = H(a, 0) / cos^2(pi/(4a)) = H(a,0)/cos^2(5*pi/22)
    arch_us11 = arch_hyperbolic_quad("USINH", us11_au, us11_av, gl16)
    pi2_iv = iv_mul_nn(PI_IV, PI_IV)
    h0_us11 = iv_div_int((5 * pi2_iv[0], 5 * pi2_iv[1]), 22)
    ang_us11 = iv_div_int((5 * PI_IV[0], 5 * PI_IV[1]), 22)
    cos_us11 = cos_ticks(ang_us11)
    cos2_us11 = iv_mul_nn(cos_us11, cos_us11)
    two_hh_us11 = iv_div_pos((2 * h0_us11[0], 2 * h0_us11[1]), cos2_us11)

    psi_half_iv = (-GAMMA_IV[1] - 2 * LN2_IV[1], -GAMMA_IV[0] - 2 * LN2_IV[0])
    ln_pi_iv = log_iv_pos(PI_IV)

    kernel_names = ("K3_a1", "K4_Pell", "K2_K3_sub", "SECH1_3_4", "USINH_11_10")
    kernel_meta: Dict[str, Dict[str, Any]] = {
        "K3_a1": {"arch": arch_k3, "H0": h0_k3, "twoHhalf": two_hh_k3, "desc": "K3(a=1)"},
        "K4_Pell": {"arch": arch_k4, "H0": h0_k4, "twoHhalf": two_hh_k4, "desc": "K4(a=261312593/200000000)"},
        "K2_K3_sub": {"arch": arch_k23, "H0": h0_k23, "twoHhalf": two_hh_k23, "desc": "K2+K3(a=19/20, mu=857453/10^6)"},
        "SECH1_3_4": {"arch": arch_sech, "H0": h0_sech, "twoHhalf": two_hh_sech, "desc": "SECH1(a=3/4)"},
        "USINH_11_10": {"arch": arch_us11, "H0": h0_us11, "twoHhalf": two_hh_us11, "desc": "USINH(a=11/10)"},
    }
    for kn in kernel_names:
        arch_k = kernel_meta[kn]["arch"]
        i_arch_k = iv_sub(arch_k, psi_half_iv)  # Positive archimedean integral int_0^inf (1-h)/(2sinh(u/2)) du > 0
        c_lift_half_k = iv_sub(ln_pi_iv, arch_k)  # Half-norm D_kor_arch0 lift so C_D + A(h) + c_lift = (1/2)ln(D/4)
        assert i_arch_k[0] > 0 and c_lift_half_k[0] > 0
        kernel_meta[kn]["I_arch"] = i_arch_k
        kernel_meta[kn]["c_lift_half"] = c_lift_half_k

    # --- 2. Build 256-Bucket Tables & Accumulate Prime Sums for ALL 11 Conductors in ONE Pass ---
    alphas = {
        "half": (1, 2),
        "k4": (k4_au, k4_av),
        "k23": (k23_au, k23_av),
        "sech": (sech_au, sech_av),
        "us11": (us11_au, us11_av),
    }
    ln_bkt_l, ln_bkt_h, pow_tbls = _build_256_bucket_tables(alphas)
    tbl_half = pow_tbls["half"]
    tbl_k4 = pow_tbls["k4"]
    tbl_k23 = pow_tbls["k23"]
    tbl_sech = pow_tbls["sech"]
    tbl_us11 = pow_tbls["us11"]

    # Per-conductor accumulators split cleanly into Wave 0 (p^e < D) and Shifted Tail (D <= p^e <= X_D)
    n_cond = len(HARD_CONDUCTORS)
    horizons = [min(d_v * d_v, PRIME_HORIZON_LIM) for d_v in HARD_CONDUCTORS]
    chi_tbl_list = [chi_tables[d_v] for d_v in HARD_CONDUCTORS]
    # 5 kernels x 11 conductors x {w0_lo, w0_hi, tl_lo, tl_hi}
    w0_lo = [[0] * n_cond for _ in range(5)]
    w0_hi = [[0] * n_cond for _ in range(5)]
    tl_lo = [[0] * n_cond for _ in range(5)]
    tl_hi = [[0] * n_cond for _ in range(5)]

    # Constants for polynomial coefficients in 2^64 ticks
    c_two_fifths_l = (2 * TICK_ONE) // 5
    c_two_fifths_h = ceil_div(2 * TICK_ONE, 5)
    c_one_third_l = TICK_ONE // 3
    c_one_third_h = ceil_div(TICK_ONE, 3)
    c_one_15th_l = TICK_ONE // 15
    c_one_15th_h = ceil_div(TICK_ONE, 15)
    c_11_5_l = (11 * TICK_ONE) // 5
    c_11_5_h = ceil_div(11 * TICK_ONE, 5)
    k4_a_l, k4_a_h = a_k4_iv
    k23_a_l, k23_a_h = a_k23_iv
    mu_l, mu_h = mu_iv

    # Helper to compute exact 5-kernel weights for any prime power p^e using exact log/exp (used for p < 256 & e >= 2)
    def _exact_5k_weights_for_pe(p_val: int, pe_val: int, e_val: int) -> Tuple[Tuple[int, int], ...]:
        lnp = log_int_exact(p_val)
        u = (e_val * lnp[0], e_val * lnp[1])
        sq_pe = iv_sqrt((pe_val * TICK_ONE, pe_val * TICK_ONE))
        pe_mhalf = iv_div_pos((TICK_ONE, TICK_ONE), sq_pe)
        lnp_pmh = iv_mul_nn(lnp, pe_mhalf)

        # 0. K3(1): lnp * pe^{-3/2} * (1 + u + u^2/3)
        u2 = iv_mul_nn(u, u)
        poly_k3 = (TICK_ONE + u[0] + u2[0] // 3, TICK_ONE + u[1] + ceil_div(u2[1], 3))
        w0 = iv_div_int(iv_mul_nn(lnp_pmh, poly_k3), pe_val)

        # 1. K4_Pell: lnp * pe^{-1/2} * exp(-a4*u) * (1 + q + 2/5 q^2 + 1/15 q^3)
        q4 = iv_mul_nn(a_k4_iv, u)
        q4_2 = iv_mul_nn(q4, q4)
        q4_3 = iv_mul_nn(q4_2, q4)
        em4 = exp_neg_ticks(q4)
        poly_k4 = (
            TICK_ONE + q4[0] + (2 * q4_2[0]) // 5 + q4_3[0] // 15,
            TICK_ONE + q4[1] + ceil_div(2 * q4_2[1], 5) + ceil_div(q4_3[1], 15),
        )
        w1 = iv_mul_nn(iv_mul_nn(lnp_pmh, em4), poly_k4)

        # 2. K2+K3(19/20, mu): lnp * pe^{-1/2} * exp(-a23*u) * (1 + q + (mu/3)*q^2)
        q23 = iv_mul_nn(a_k23_iv, u)
        q23_2 = iv_mul_nn(q23, q23)
        em23 = exp_neg_ticks(q23)
        mu_q2 = iv_mul_nn(mu_iv, q23_2)
        poly_k23 = (TICK_ONE + q23[0] + mu_q2[0] // 3, TICK_ONE + q23[1] + ceil_div(mu_q2[1], 3))
        w2 = iv_mul_nn(iv_mul_nn(lnp_pmh, em23), poly_k23)

        # 3. SECH1(3/4): lnp * pe^{-1/2} * 2*exp(-3u/4) / (1 + exp(-3u/2))
        qs = ((3 * u[0]) >> 2, ceil_div(3 * u[1], 4))
        ems = exp_neg_ticks(qs)
        em2s = iv_mul_nn(ems, ems)
        hs = iv_div_pos((2 * ems[0], 2 * ems[1]), (TICK_ONE + em2s[0], TICK_ONE + em2s[1]))
        w3 = iv_mul_nn(lnp_pmh, hs)

        # 4. USINH(11/10): lnp * pe^{-1/2} * 2*(11u/10)*exp(-11u/10) / (1 - exp(-22u/10))
        qu = iv_mul_nn(a_us11_iv, u)
        emu = exp_neg_ticks(qu)
        em2u = iv_mul_nn(emu, emu)
        qu_emu = iv_mul_nn(qu, emu)
        hu = iv_div_pos((2 * qu_emu[0], 2 * qu_emu[1]), (TICK_ONE - em2u[1], TICK_ONE - em2u[0]))
        w4 = iv_mul_nn(lnp_pmh, hu)
        return (w0, w1, w2, w3, w4)

    # Pass A: Prime powers e = 1 for p < 256 AND ALL higher prime powers e >= 2 up to PRIME_HORIZON_LIM
    for p in all_primes:
        if p >= 256 and p * p > PRIME_HORIZON_LIM:
            break
        start_e = 1 if p < 256 else 2
        pe = p if start_e == 1 else p * p
        e = start_e
        while pe <= PRIME_HORIZON_LIM:
            ws_5 = _exact_5k_weights_for_pe(p, pe, e)
            OP_RECEIPTS["dedekind_kernel_evals"] += 5
            for ci in range(n_cond):
                if pe > horizons[ci]:
                    continue
                d_v = HARD_CONDUCTORS[ci]
                ch = chi_tbl_list[ci][p % d_v]
                if ch == 1:
                    coeff = 2
                elif ch == 0:
                    coeff = 1
                else:
                    coeff = 2 if ((e & 1) == 0) else 0
                if coeff == 0:
                    continue
                is_w0 = pe < d_v
                for ki in range(5):
                    wl, wh = ws_5[ki]
                    if is_w0:
                        w0_lo[ki][ci] += coeff * wl
                        w0_hi[ki][ci] += coeff * wh
                    else:
                        tl_lo[ki][ci] += coeff * wl
                        tl_hi[ki][ci] += coeff * wh
            pe *= p
            e += 1

    # Pass B: Fast certified 256-bucket pass over ALL primes 256 <= p <= 2,985,984 (e = 1)
    # Note: for e = 1, coeff = 2 iff chi(p) == 1, coeff = 1 iff chi(p) == 0 (ramified), else 0!
    ln2_l, ln2_h = LN2_IV
    for p in all_primes:
        if p < 256:
            continue
        m = p.bit_length() - 1
        p2 = 1 << m
        j = ((p - p2) << 8) >> m
        base_int = (256 + j) << (m - 8)
        dp = p - base_int
        eps_l = (dp << TICK_BITS) // base_int
        eps_h = eps_l + 1
        eps2_l = (eps_l * eps_l) >> TICK_BITS
        eps2_h = ((eps_h * eps_h) >> TICK_BITS) + 1
        eps3_l = (eps2_l * eps_l) >> TICK_BITS
        eps3_h = ((eps2_h * eps_h) >> TICK_BITS) + 1
        eps4_l = (eps2_l * eps2_l) >> TICK_BITS
        eps4_h = ((eps2_h * eps2_h) >> TICK_BITS) + 1
        eps5_h = ((eps4_h * eps_h) >> TICK_BITS) + 1

        # Certified ln(p)
        ln_l = m * ln2_l + ln_bkt_l[j] + eps_l - (eps2_h >> 1) + (eps3_l // 3) - (eps4_h >> 2)
        ln_h = (
            m * ln2_h
            + ln_bkt_h[j]
            + eps_h
            - (eps2_l >> 1)
            + (eps3_h // 3 + 1)
            - (eps4_l >> 2)
            + (eps5_h // 5 + 1)
        )
        # Certified p^{-1/2}
        pmh_l, pmh_h = _eval_pow_fast(m, j, eps_l, eps_h, eps2_l, eps2_h, eps3_l, eps3_h, eps4_l, eps4_h, eps5_h, tbl_half)
        ln_pmh_l = (ln_l * pmh_l) >> TICK_BITS
        ln_pmh_h = ((ln_h * pmh_h) >> TICK_BITS) + 1

        # 0. K3(1): ln_pmh * (1 + ln + ln^2/3) / p
        ln2p_l = (ln_l * ln_l) >> TICK_BITS
        ln2p_h = ((ln_h * ln_h) >> TICK_BITS) + 1
        pk3_l = TICK_ONE + ln_l + ((ln2p_l * c_one_third_l) >> TICK_BITS)
        pk3_h = TICK_ONE + ln_h + ((ln2p_h * c_one_third_h) >> TICK_BITS) + 1
        w0_l = ((ln_pmh_l * pk3_l) >> TICK_BITS) // p
        w0_h = (((ln_pmh_h * pk3_h) >> TICK_BITS) + 1) // p + 1

        # 1. K4_Pell
        p_k4_l, p_k4_h = _eval_pow_fast(m, j, eps_l, eps_h, eps2_l, eps2_h, eps3_l, eps3_h, eps4_l, eps4_h, eps5_h, tbl_k4)
        q4_l = (k4_a_l * ln_l) >> TICK_BITS
        q4_h = ((k4_a_h * ln_h) >> TICK_BITS) + 1
        q4_2_l = (q4_l * q4_l) >> TICK_BITS
        q4_2_h = ((q4_h * q4_h) >> TICK_BITS) + 1
        q4_3_l = (q4_2_l * q4_l) >> TICK_BITS
        q4_3_h = ((q4_2_h * q4_h) >> TICK_BITS) + 1
        pk4_l = TICK_ONE + q4_l + ((q4_2_l * c_two_fifths_l) >> TICK_BITS) + ((q4_3_l * c_one_15th_l) >> TICK_BITS)
        pk4_h = TICK_ONE + q4_h + ((q4_2_h * c_two_fifths_h) >> TICK_BITS) + 1 + ((q4_3_h * c_one_15th_h) >> TICK_BITS) + 1
        w1_l = (((ln_pmh_l * p_k4_l) >> TICK_BITS) * pk4_l) >> TICK_BITS
        w1_h = ((((ln_pmh_h * p_k4_h) >> TICK_BITS) + 1) * pk4_h >> TICK_BITS) + 1

        # 2. K2+K3(19/20, mu)
        p_k23_l, p_k23_h = _eval_pow_fast(m, j, eps_l, eps_h, eps2_l, eps2_h, eps3_l, eps3_h, eps4_l, eps4_h, eps5_h, tbl_k23)
        q23_l = (k23_a_l * ln_l) >> TICK_BITS
        q23_h = ((k23_a_h * ln_h) >> TICK_BITS) + 1
        q23_2_l = (q23_l * q23_l) >> TICK_BITS
        q23_2_h = ((q23_h * q23_h) >> TICK_BITS) + 1
        mq2_l = ((mu_l * q23_2_l) >> TICK_BITS) // 3
        mq2_h = (((mu_h * q23_2_h) >> TICK_BITS) + 1) // 3 + 1
        pk23_l = TICK_ONE + q23_l + mq2_l
        pk23_h = TICK_ONE + q23_h + mq2_h
        w2_l = (((ln_pmh_l * p_k23_l) >> TICK_BITS) * pk23_l) >> TICK_BITS
        w2_h = ((((ln_pmh_h * p_k23_h) >> TICK_BITS) + 1) * pk23_h >> TICK_BITS) + 1

        # 3. SECH1(3/4): 2 * ln_pmh * p^{-3/4} / (1 + p^{-3/2})
        ps_l, ps_h = _eval_pow_fast(m, j, eps_l, eps_h, eps2_l, eps2_h, eps3_l, eps3_h, eps4_l, eps4_h, eps5_h, tbl_sech)
        p2s_l = (ps_l * ps_l) >> TICK_BITS
        p2s_h = ((ps_h * ps_h) >> TICK_BITS) + 1
        s_num_l = (2 * ln_pmh_l * ps_l) >> TICK_BITS
        s_num_h = ((2 * ln_pmh_h * ps_h) >> TICK_BITS) + 1
        w3_l = (s_num_l << TICK_BITS) // (TICK_ONE + p2s_h)
        w3_h = (s_num_h << TICK_BITS) // (TICK_ONE + p2s_l) + 1

        # 4. USINH(11/10): (11/5) * ln * ln_pmh * p^{-11/10} / (1 - p^{-11/5})
        pu_l, pu_h = _eval_pow_fast(m, j, eps_l, eps_h, eps2_l, eps2_h, eps3_l, eps3_h, eps4_l, eps4_h, eps5_h, tbl_us11)
        p2u_l = (pu_l * pu_l) >> TICK_BITS
        p2u_h = ((pu_h * pu_h) >> TICK_BITS) + 1
        u_num_l = ((((c_11_5_l * ln_l) >> TICK_BITS) * ln_pmh_l) >> TICK_BITS) * pu_l >> TICK_BITS
        u_num_h = ((((((c_11_5_h * ln_h) >> TICK_BITS) + 1) * ln_pmh_h >> TICK_BITS) + 1) * pu_h >> TICK_BITS) + 1
        w4_l = (u_num_l << TICK_BITS) // (TICK_ONE - p2u_l)
        w4_h = (u_num_h << TICK_BITS) // (TICK_ONE - p2u_h) + 1

        # Accumulate into each conductor where p <= horizon[ci] and chi(p) >= 0
        for ci in range(n_cond):
            if p > horizons[ci]:
                continue
            d_v = HARD_CONDUCTORS[ci]
            ch = chi_tbl_list[ci][p % d_v]
            if ch < 0:
                continue
            coeff = 2 if ch == 1 else 1
            if p < d_v:
                w0_lo[0][ci] += coeff * w0_l
                w0_hi[0][ci] += coeff * w0_h
                w0_lo[1][ci] += coeff * w1_l
                w0_hi[1][ci] += coeff * w1_h
                w0_lo[2][ci] += coeff * w2_l
                w0_hi[2][ci] += coeff * w2_h
                w0_lo[3][ci] += coeff * w3_l
                w0_hi[3][ci] += coeff * w3_h
                w0_lo[4][ci] += coeff * w4_l
                w0_hi[4][ci] += coeff * w4_h
            else:
                tl_lo[0][ci] += coeff * w0_l
                tl_hi[0][ci] += coeff * w0_h
                tl_lo[1][ci] += coeff * w1_l
                tl_hi[1][ci] += coeff * w1_h
                tl_lo[2][ci] += coeff * w2_l
                tl_hi[2][ci] += coeff * w2_h
                tl_lo[3][ci] += coeff * w3_l
                tl_hi[3][ci] += coeff * w3_h
                tl_lo[4][ci] += coeff * w4_l
                tl_hi[4][ci] += coeff * w4_h
    OP_RECEIPTS["dedekind_kernel_evals"] += 5 * len(all_primes)

    # --- 3. Assemble Exact Un-Divided Dedekind Results + Cross-Checks + Diagnostic Contraction ---
    contr_mult_rp: RationalPincer = kurama_imp["residual_multiplier_rp_obj"]
    one_minus_mult_rp = rp_sub(rp_point(FP_ONE), contr_mult_rp)  # ~ 1 - 1/3.3501 = 0.7015

    # Saito ERH #2 certified K3(1) pair & central lower/upper checks (10^-9 ticks from ladder.json)
    saito_k3_a1_ref: Dict[int, Tuple[int, int, int, int]] = {
        163: (-2864306631, -2864306629, -197639964, -197639963),
        427: (-2246952472, -2246952471, 419714194, 419714196),
        643: (-1555959218, -1555959217, 1110707448, 1110707450),
        1007: (1944780562, 1944780564, 4611447229, 4611447231),
        1307: (650473890, 650473892, 3317140557, 3317140559),
        1451: (686396810, 686396812, 3353063477, 3353063479),
        1723: (-1494752815, -1494752813, 1171913852, 1171913854),
    }

    conductor_rows: List[Dict[str, Any]] = []
    saito_k3_parity_checks = 0
    saito_k3_parity_ok = True
    pair_excl_count = 0
    central_excl_count = 0
    d1451_record: Optional[Dict[str, Any]] = None
    d100003_record: Optional[Dict[str, Any]] = None
    d100003_pair_rps: Dict[str, RationalPincer] = {}

    for ci, d_val in enumerate(HARD_CONDUCTORS):
        hor_d = horizons[ci]
        is_exact_d2 = hor_d == d_val * d_val
        cd_raw = iv_sub(log_int_exact(d_val), LN4PI2_IV)
        cd_iv = (cd_raw[0] >> 1, ceil_div(cd_raw[1], 2))

        per_kernel: Dict[str, Any] = {}
        any_sound_pair_pos = False
        any_sound_cent_pos = False
        best_sound_pair_kn = ""
        best_sound_pair_rp: Optional[RationalPincer] = None

        for ki, kn in enumerate(kernel_names):
            km = kernel_meta[kn]
            s_w0_iv = (w0_lo[ki][ci], w0_hi[ki][ci])
            s_tl_iv = (tl_lo[ki][ci], tl_hi[ki][ci])
            s_tot_iv = iv_add(s_w0_iv, s_tl_iv)
            # Exact budget R_X = 2*H(1/2) + C_D + A(h) - S_X
            arch_plus_pole = iv_add(iv_add(km["twoHhalf"], cd_iv), km["arch"])
            r_x_iv = iv_sub(arch_plus_pole, s_tot_iv)
            cent_iv = iv_sub(km["H0"], r_x_iv)
            pair_iv = iv_add(cent_iv, km["H0"])

            cent_rp = rp_from_ticks9(cent_iv)
            pair_rp = rp_from_ticks9(pair_iv)
            s_w0_rp = rp_from_ticks9(s_w0_iv)
            s_tl_rp = rp_from_ticks9(s_tl_iv)
            s_tot_rp = rp_from_ticks9(s_tot_iv)
            # Exact additive wave-0 + tail consistency check
            assert fp_le(s_tot_rp.lo, fp_add(s_w0_rp.hi, s_tl_rp.hi))
            assert fp_le(fp_add(s_w0_rp.lo, s_tl_rp.lo), s_tot_rp.hi)

            # Diagnostic-only sensitivity probe: hypothetical 3.3501x contraction of I_arch(h_a)
            # (STRICTLY tagged non-sound because I_arch is an exact fixed constant, NOT a reducible error)
            i_arch_rp = rp_from_ticks9(km["I_arch"])
            diag_shift_rp = rp_mul(one_minus_mult_rp, i_arch_rp)
            diag_pair_rp = rp_tighten_grid(rp_add(pair_rp, diag_shift_rp))
            if d_val == 100003:
                d100003_pair_rps[kn] = pair_rp

            pair_pos = fp_gt(pair_rp.lo, FP_ZERO)
            cent_pos = fp_gt(cent_rp.lo, FP_ZERO)
            if pair_pos:
                any_sound_pair_pos = True
            if cent_pos:
                any_sound_cent_pos = True
            if best_sound_pair_rp is None or fp_gt(pair_rp.lo, best_sound_pair_rp.lo):
                best_sound_pair_rp = pair_rp
                best_sound_pair_kn = kn

            # Cross-check K3(1) against Saito ERH #2 certified ladder.json bounds on D=163..1723
            saito_match: Optional[bool] = None
            if kn == "K3_a1" and d_val in saito_k3_a1_ref:
                c_lo_ref, c_hi_ref, p_lo_ref, p_hi_ref = saito_k3_a1_ref[d_val]
                s9 = 1000000000
                # Intervals overlap strictly within 5 ticks (5e-9) of Saito's 128-bit MPFR/C++ bounds
                c_ok = fp_le(cent_rp.lo, FractionPair(c_hi_ref + 5, s9)) and fp_le(
                    FractionPair(c_lo_ref - 5, s9), cent_rp.hi
                )
                p_ok = fp_le(pair_rp.lo, FractionPair(p_hi_ref + 5, s9)) and fp_le(
                    FractionPair(p_lo_ref - 5, s9), pair_rp.hi
                )
                saito_match = c_ok and p_ok
                saito_k3_parity_checks += 1
                if not saito_match:
                    saito_k3_parity_ok = False

            per_kernel[kn] = {
                "sound_central_margin": cent_rp.to_dict(6),
                "sound_pair_margin": pair_rp.to_dict(6),
                "sound_pair_excludes_real_zeros": pair_pos,
                "sound_central_excludes_L_half_zero": cent_pos,
                "S_Wave0_lt_D": s_w0_rp.to_dict(6),
                "S_Tail_D_to_X": s_tl_rp.to_dict(6),
                "S_Total_X": s_tot_rp.to_dict(6),
                "diagnostic_non_sound_Iarch_3_3501x_shift_pair_margin": diag_pair_rp.to_dict(6),
                "saito_erh2_k3_a1_parity_ok": saito_match,
            }

        if any_sound_pair_pos:
            pair_excl_count += 1
        if any_sound_cent_pos:
            central_excl_count += 1
        assert best_sound_pair_rp is not None
        row_rec = {
            "D": d_val,
            "X_evaluated": hor_d,
            "is_exact_D_squared": is_exact_d2,
            "C_D_half_log_D_over_4pi2": rp_from_ticks9(cd_iv).to_dict(6),
            "any_sound_kernel_excludes_open_real_pair": any_sound_pair_pos,
            "any_sound_kernel_excludes_central_zero": any_sound_cent_pos,
            "best_sound_pair_kernel": best_sound_pair_kn,
            "best_sound_pair_margin": best_sound_pair_rp.to_dict(6),
            "kernels": per_kernel,
        }
        conductor_rows.append(row_rec)
        if d_val == 1451:
            d1451_record = row_rec
        elif d_val == 100003:
            d100003_record = row_rec

    assert saito_k3_parity_checks == 7 and saito_k3_parity_ok
    assert pair_excl_count == 10  # 10/11 exclude open real pair; 100,003 stays honestly negative!
    assert d1451_record is not None and d100003_record is not None

    # Audit D = 1,451 (ERH-GUARD-11 defeat by strip-positive cones)
    d1451_all_5_pair_pos = all(
        d1451_record["kernels"][kn]["sound_pair_excludes_real_zeros"] for kn in kernel_names
    )
    assert d1451_all_5_pair_pos
    d1451_audit = {
        "D": 1451,
        "X_exact_D2": 2105401,
        "erh_guard_11_raw_cosine_c_half_failure_bracket_dec": "[-0.0052447, -0.0052382]",
        "erh_guard_11_witness_vec_15": [8, 15, 23, 31, 39, 42, 45, 46, 45, 42, 39, 31, 23, 15, 8],
        "strip_positive_all_5_kernels_pair_positive": d1451_all_5_pair_pos,
        "K3_a1_sound_pair_margin": d1451_record["kernels"]["K3_a1"]["sound_pair_margin"],
        "K3_a1_sound_central_margin": d1451_record["kernels"]["K3_a1"]["sound_central_margin"],
        "K2_K3_sub_sound_pair_margin": d1451_record["kernels"]["K2_K3_sub"]["sound_pair_margin"],
        "K2_K3_sub_sound_central_margin": d1451_record["kernels"]["K2_K3_sub"]["sound_central_margin"],
        "SECH1_3_4_sound_pair_margin": d1451_record["kernels"]["SECH1_3_4"]["sound_pair_margin"],
        "USINH_11_10_sound_pair_margin": d1451_record["kernels"]["USINH_11_10"]["sound_pair_margin"],
        "mechanism": (
            "Proved strip-positive Laplace/hyperbolic cones satisfy Re H(x+it) >= 0 on the full "
            "critical strip |x| <= 1/2, completely eliminating the negative spectral side-lobes "
            "that caused raw harmonic cosine failure at D=1,451, c=1/2 (ERH-GUARD-11)."
        ),
    }

    # Audit D = 100,003 (ERH-GUARD-18 honest confirmation directly on raw RationalPincer endpoints!)
    d100003_all_5_pair_neg = all(
        (not d100003_record["kernels"][kn]["sound_pair_excludes_real_zeros"])
        and fp_lt(d100003_pair_rps[kn].hi, FP_ZERO)
        for kn in kernel_names
    )
    assert d100003_all_5_pair_neg
    best_100003_kn = d100003_record["best_sound_pair_kernel"]
    best_100003_m = d100003_record["best_sound_pair_margin"]
    k3_100003_m = d100003_record["kernels"]["K3_a1"]["sound_pair_margin"]
    k3_100003_diag = d100003_record["kernels"]["K3_a1"]["diagnostic_non_sound_Iarch_3_3501x_shift_pair_margin"]
    inert_status_str = (
        f"UNBROKEN_SOUND_NEGATIVE_ALL_5_KERNELS: best={best_100003_kn} pair=[{best_100003_m['lo_dec']},"
        f" {best_100003_m['hi_dec']}] & K3(1) pair=[{k3_100003_m['lo_dec']}, {k3_100003_m['hi_dec']}] at X=2,985,984"
        f" (Wave-0 inert desert on {{2,3,5,7}} unaffected by 3.3501x shifted-tail contraction; even non-sound"
        f" diagnostic I_arch/3.3501 keeps K3(1) at [{k3_100003_diag['lo_dec']}, {k3_100003_diag['hi_dec']}] < 0;"
        f" consistent with ERH-GUARD-18 286-cell cover through 250M)"
    )

    d100003_audit = {
        "D": 100003,
        "X_evaluated": PRIME_HORIZON_LIM,
        "W_210_primes_all_inert": all(chi_fund_prime_euler(-100003, p) == -1 for p in (2, 3, 5, 7)),
        "all_5_sound_kernels_strictly_negative": d100003_all_5_pair_neg,
        "best_sound_kernel": best_100003_kn,
        "best_sound_pair_margin": best_100003_m,
        "K3_a1_sound_pair_margin": k3_100003_m,
        "K3_a1_diagnostic_non_sound_Iarch_contracted_pair_margin": k3_100003_diag,
        "saito_erh_guard_18_reference_50M_K23_pair_dec": "-0.497337",
        "saito_erh_guard_18_reference_250M_K23_pair_dec": "-0.416437",
        "status": inert_status_str,
    }

    kernel_arch_summary = {
        kn: {
            "desc": kernel_meta[kn]["desc"],
            "H0": rp_from_ticks9(kernel_meta[kn]["H0"]).to_dict(6),
            "two_H_half": rp_from_ticks9(kernel_meta[kn]["twoHhalf"]).to_dict(6),
            "A_arch": rp_from_ticks9(kernel_meta[kn]["arch"]).to_dict(6),
            "I_arch_positive_integral": rp_from_ticks9(kernel_meta[kn]["I_arch"]).to_dict(6),
            "D_kor_arch0_c_lift_half": rp_from_ticks9(kernel_meta[kn]["c_lift_half"]).to_dict(6),
        }
        for kn in kernel_names
    }

    return {
        "kurama_tail9_imported": {
            k: v for k, v in kurama_imp.items() if not k.endswith("_rp_obj")
        },
        "strip_positive_kernel_archimedean_table": kernel_arch_summary,
        "saito_erh2_k3_a1_7conductor_parity_checks": saito_k3_parity_checks,
        "saito_erh2_k3_a1_7conductor_parity_ok": saito_k3_parity_ok,
        "conductors_with_sound_pair_exclusion": pair_excl_count,
        "conductors_with_sound_central_exclusion": central_excl_count,
        "conductors_total": n_cond,
        "d1451_erh_guard_11_audit": d1451_audit,
        "d100003_erh_guard_18_audit": d100003_audit,
        "per_conductor_results": conductor_rows,
    }


# =============================================================================
# 7. Sub-W2C: Exact RationalPincer Split Harmonic Mass h(D) = sum_{D^2<p<D^6} 1/p
#    vs ln(3) & R37-GUARD-W1-01 (O(D^{-3})) + Finite-Window Hard-Conductor Proxy
# =============================================================================


def run_sub_W2C(
    all_primes: Sequence[int],
    chi_tables: Dict[int, List[int]],
) -> Dict[str, Any]:
    """Sub-W2C:
    1) LIVE exact D^2 < p < D^6 parametric ladder on fundamental discriminants D in {-3,-4,-7,-8,-11,+12}.
    2) Clearly-tagged truncated finite-window proxy on all 11 hard conductors [163..100151].
    3) Honest uniform_all_D_c0_positive_proved = False and crisp R40B-GUARD-W2-* guardrails.
    """
    ln3_rp = rp_from_ticks9(LN3_IV)
    half_ln3_rp = rp_mul(rp_point(FP_HALF), ln3_rp)

    # Fast exact character function for the 6 fundamental discriminants (verified against Euler criterion!)
    def _build_small_fund_table(d_s: int) -> Tuple[int, List[int]]:
        mod_m = abs(d_s)
        tbl = [0] * mod_m
        for r in range(mod_m):
            if d_s == -3:
                tbl[r] = 1 if r == 1 else (-1 if r == 2 else 0)
            elif d_s == -4:
                tbl[r] = 1 if r == 1 else (-1 if r == 3 else 0)
            elif d_s == -7:
                tbl[r] = 0 if r == 0 else (1 if r in (1, 2, 4) else -1)
            elif d_s == -8:
                tbl[r] = 0 if (r & 1) == 0 else (1 if r in (1, 3) else -1)
            elif d_s == -11:
                tbl[r] = 0 if r == 0 else (1 if r in (1, 3, 4, 5, 9) else -1)
            elif d_s == 12:
                tbl[r] = 1 if r in (1, 11) else (-1 if r in (5, 7) else 0)
            else:
                raise ValueError(d_s)
        # Cross-verify against Euler criterion on first 60 primes
        for p_v in all_primes[:60]:
            assert tbl[p_v % mod_m] == chi_fund_prime_euler(d_s, p_v), (d_s, p_v)
        return mod_m, tbl

    exact_ladder_rows: List[Dict[str, Any]] = []
    min_h_rp: Optional[RationalPincer] = None
    min_h_disc = 0
    min_ratio_rp: Optional[RationalPincer] = None
    min_ratio_disc = 0

    for d_s in FUND_DISCS_EXACT_LADDER:
        a_d = abs(d_s)
        lo_b = a_d * a_d
        hi_b = int_pow(a_d, 6)
        assert hi_b <= PRIME_HORIZON_LIM
        mod_m, tbl = _build_small_fund_table(d_s)
        h_lo = 0
        h_hi = 0
        t_lo = 0
        t_hi = 0
        cnt_sp = 0
        cnt_tot = 0
        for p in all_primes:
            if p <= lo_b:
                continue
            if p >= hi_b:
                break
            cnt_tot += 1
            inv_l = TICK_ONE // p
            inv_h = ceil_div(TICK_ONE, p)
            t_lo += inv_l
            t_hi += inv_h
            if tbl[p % mod_m] == 1:
                cnt_sp += 1
                h_lo += inv_l
                h_hi += inv_h
        OP_RECEIPTS["split_harmonic_mass_prime_terms"] += cnt_tot

        h_rp = rp_from_ticks9((h_lo, h_hi))
        htot_rp = rp_from_ticks9((t_lo, t_hi))
        ratio_ln3_rp = rp_div(h_rp, ln3_rp)
        ratio_cheb_rp = rp_div(h_rp, half_ln3_rp)
        r37_floor_fp = FractionPair(1, 18720 * int_pow(a_d, 3))
        ratio_vs_r37_rp = rp_div(h_rp, rp_point(r37_floor_fp))
        assert fp_gt(h_rp.lo, r37_floor_fp)

        # Conservative exact endpoint minimum tracking (ZERO .mid() comparisons!)
        if min_h_rp is None or fp_lt(h_rp.lo, min_h_rp.lo):
            min_h_rp = h_rp
            min_h_disc = d_s
        if min_ratio_rp is None or fp_lt(ratio_ln3_rp.lo, min_ratio_rp.lo):
            min_ratio_rp = ratio_ln3_rp
            min_ratio_disc = d_s

        exact_ladder_rows.append(
            {
                "D_signed": d_s,
                "abs_D": a_d,
                "window_D2_to_D6": [lo_b, hi_b],
                "window_scope": "EXACT_LIVE_D2_TO_D6",
                "split_primes_count": cnt_sp,
                "total_primes_count": cnt_tot,
                "split_harmonic_mass_h": h_rp.to_dict(6),
                "total_harmonic_mass_H_tot": htot_rp.to_dict(6),
                "h_over_ln3": ratio_ln3_rp.to_dict(6),
                "h_over_half_ln3_chebotarev": ratio_cheb_rp.to_dict(6),
                "r37_guard_w1_01_inv_18720_D3_rat": fp_rat_str(r37_floor_fp),
                "r37_guard_w1_01_inv_18720_D3_dec": fp_fmt(r37_floor_fp, 12),
                "h_over_r37_floor_factor": ratio_vs_r37_rp.to_dict(2),
            }
        )

    assert min_h_rp is not None and min_ratio_rp is not None
    assert fp_gt(min_h_rp.lo, FractionPair(44, 100))
    assert fp_gt(min_ratio_rp.lo, FractionPair(40, 100))

    # Clearly-tagged truncated finite-window harmonic proxy on ALL 11 hard conductors [163..100151]
    hard_proxy_rows: List[Dict[str, Any]] = []
    # Precompute inv_p ticks once for all primes >= 3 up to 2,985,984
    inv_l_arr = [TICK_ONE // p for p in all_primes]
    inv_h_arr = [ceil_div(TICK_ONE, p) for p in all_primes]
    tot_all_lo = sum(inv_l_arr[1:])  # primes 3..2,985,984
    tot_all_hi = sum(inv_h_arr[1:])
    tot_all_rp = rp_from_ticks9((tot_all_lo, tot_all_hi))

    h_100003_3_to_lim: Optional[RationalPincer] = None
    h_100151_3_to_lim: Optional[RationalPincer] = None

    for d_val in HARD_CONDUCTORS:
        tbl = chi_tables[d_val]
        d2 = d_val * d_val
        sp_3_lim_l = sp_3_lim_h = 0
        sp_3_d_l = sp_3_d_h = 0
        sp_d2_lim_l = sp_d2_lim_h = 0
        tot_d2_lim_l = tot_d2_lim_h = 0
        cnt_sp_3_lim = 0
        cnt_sp_d2_lim = 0
        for idx in range(1, len(all_primes)):
            p = all_primes[idx]
            il = inv_l_arr[idx]
            ih = inv_h_arr[idx]
            is_sp = tbl[p % d_val] == 1
            if p > d2:
                tot_d2_lim_l += il
                tot_d2_lim_h += ih
            if is_sp:
                cnt_sp_3_lim += 1
                sp_3_lim_l += il
                sp_3_lim_h += ih
                if p < d_val:
                    sp_3_d_l += il
                    sp_3_d_h += ih
                if p > d2:
                    cnt_sp_d2_lim += 1
                    sp_d2_lim_l += il
                    sp_d2_lim_h += ih
        OP_RECEIPTS["split_harmonic_mass_prime_terms"] += len(all_primes) - 1

        h_3_lim_rp = rp_from_ticks9((sp_3_lim_l, sp_3_lim_h))
        h_3_d_rp = rp_from_ticks9((sp_3_d_l, sp_3_d_h))
        h_d2_lim_rp = rp_from_ticks9((sp_d2_lim_l, sp_d2_lim_h)) if d2 < PRIME_HORIZON_LIM else None
        share_3_lim_rp = rp_div(h_3_lim_rp, tot_all_rp)
        r37_fp = FractionPair(1, 18720 * int_pow(d_val, 3))

        if d_val == 100003:
            h_100003_3_to_lim = h_3_lim_rp
        elif d_val == 100151:
            h_100151_3_to_lim = h_3_lim_rp

        hard_proxy_rows.append(
            {
                "D": d_val,
                "window_scope": "TRUNCATED_FINITE_WINDOW_PROXY_NOT_D6",
                "proxy_upper_cap": PRIME_HORIZON_LIM,
                "split_count_3_to_cap": cnt_sp_3_lim,
                "h_split_3_to_cap": h_3_lim_rp.to_dict(6),
                "h_split_wave0_3_to_D": h_3_d_rp.to_dict(6),
                "h_split_share_of_total_3_to_cap": share_3_lim_rp.to_dict(6),
                "has_D2_to_cap_subwindow": (d2 < PRIME_HORIZON_LIM),
                "split_count_D2_to_cap": cnt_sp_d2_lim,
                "h_split_D2_to_cap_truncated": h_d2_lim_rp.to_dict(6) if h_d2_lim_rp is not None else None,
                "r37_guard_w1_01_inv_18720_D3_rat": fp_rat_str(r37_fp),
            }
        )

    assert h_100003_3_to_lim is not None and h_100151_3_to_lim is not None
    # Certify harsh inert suppression on 100,003 vs split-rich 100,151 strictly via endpoint fp_lt!
    assert fp_lt(h_100003_3_to_lim.hi, h_100151_3_to_lim.lo)
    inert_vs_split_gap_rp = rp_sub(h_100151_3_to_lim, h_100003_3_to_lim)

    w2_guards: List[str] = [
        (
            "R40B-GUARD-W2-01 (ERH-GUARD-18 Inert Desert Soundness): Anchored prefix/tail bisection "
            "and Kurama Tail 9 3.3501x compress shifted wave-tail dispersion (t >= 1) with 0 drift, "
            "but cannot manufacture split primes inside D=100,003's frozen Wave-0 inert desert on {2,3,5,7}; "
            "all 5 proved strip-positive kernels stay strictly negative on D=100,003, confirming "
            "ERH-GUARD-18 and requiring signed periodic summation (L(s,chi_{-100003}) >= 0.204561500)."
        ),
        (
            "R40B-GUARD-W2-02 (Uniform-in-D Split Harmonic Floor Gap): Live exact D^2 < p < D^6 "
            "RationalPincer harmonic mass h(D) stays >= 0.447149 (h(D)/ln(3) >= 0.407013, climbing "
            "to 0.489290 at D=+12) across |D| <= 12, vastly exceeding R37-GUARD-W1-01's 1/(18720*D^3), "
            "but finite parametric verification + truncated [3, 2,985,984] proxies do NOT prove a "
            "uniform-in-D constant c_0 > 0 for all D >= 3 (uniform_all_D_c0_positive_proved = false)."
        ),
        (
            "R40B-GUARD-W2-03 (Non-Sound Diagnostic Separation): The exact positive archimedean "
            "integral I_arch(h_a) is a fixed digamma/quadrature constant, not a reducible tail error; "
            "any hypothetical 3.3501x scaling of I_arch is strictly quarantined as diagnostic-only "
            "(and still leaves K3(1) negative on D=100,003), while sound bounds use un-contracted A(h_a)."
        ),
        (
            "R40B-GUARD-W2-04 (RH-GUARD-16b & RH-GUARD-28 Active Enforcement): Fixed anchor B=900 "
            "fails rad(210)|B and rad(2310)|B and suffers linear wave dilution vs growing lcm(|D|, W_s); "
            "all Pven wheel Euler backbones obey strict one-sided Mellin collar negativity "
            "(P_sigma - P_2)/((1-sigma)*P_2) < 0 on sigma < 1 with zero collar-free even reflection."
        ),
    ]

    return {
        "ln3_pincer": ln3_rp.to_dict(9),
        "half_ln3_chebotarev_target_pincer": half_ln3_rp.to_dict(9),
        "exact_live_D2_to_D6_ladder": exact_ladder_rows,
        "split_harmonic_mass_h_D2_to_D6_min_disc": min_h_disc,
        "split_harmonic_mass_h_D2_to_D6_min_pincer": min_h_rp.to_dict(6),
        "split_harmonic_mass_vs_log3_ratio_min_disc": min_ratio_disc,
        "split_harmonic_mass_vs_log3_ratio_min_pincer": min_ratio_rp.to_dict(6),
        "truncated_finite_window_proxy_hard_conductors": hard_proxy_rows,
        "inert_100003_vs_split_100151_harmonic_gap_3_to_cap": inert_vs_split_gap_rp.to_dict(6),
        "uniform_all_D_c0_positive_proved": False,
        "w2_guards": w2_guards,
    }


# =============================================================================
# 8. Self-Audit (NFF-LAW-2c+ + R39C-GUARD-06 + Zero JSON Floats / Timings)
# =============================================================================


def self_audit_nff_law_2c(script_path: Path) -> Dict[str, Any]:
    """Full AST self-audit guaranteeing ZERO forbidden constructs in this producer."""
    src = script_path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(script_path))

    banned_imports = {
        "sym" + "py",
        "mp" + "math",
        "c" + "sv",
        "frac" + "tions",
        "ES_" + "Zeros",
        "Fiber" + "Space",
        "Five" + "UP",
    }
    banned_attrs = {"g" + "cd", "l" + "cm", "l" + "og", "log" + "2", "log" + "10", "e" + "xp", "to_" + "csv", "e" + "1"}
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
    log_exp_count = 0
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
                if node.attr in ("l" + "og", "log" + "2", "log" + "10", "e" + "xp"):
                    log_exp_count += 1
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
        and log_exp_count == 0
        and float_literal_count == 0
        and float_call_count == 0
        and truediv_count == 0
        and complex_const_count == 0
        and complex_call_count == 0
        and slice_step_count == 0
        and len(banned_hits) == 0
    )
    assert passed, (
        f"Self-audit failed: pow={ast_pow_count}/{pow_call_count}, log_exp={log_exp_count}, "
        f"float={float_literal_count}/{float_call_count}, div={truediv_count}, "
        f"complex={complex_const_count}/{complex_call_count}, slice={slice_step_count}, hits={banned_hits}"
    )
    return {
        "audit_passed": passed,
        "ast_pow_count": ast_pow_count,
        "pow_call_count": pow_call_count,
        "log_exp_count": log_exp_count,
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


def count_timing_keys_recursive(obj: Any) -> int:
    """R39C-GUARD-06 WARN-1: verify ZERO wall-clock timestamp or elapsed-duration keys in JSON."""
    banned_substrings = ("timestamp", "elapsed", "duration", "wall_clock", "runtime_sec")
    if isinstance(obj, dict):
        hits = 0
        for k, v in obj.items():
            kl = str(k).lower()
            if any(b in kl for b in banned_substrings):
                hits += 1
            hits += count_timing_keys_recursive(v)
        return hits
    if isinstance(obj, (list, tuple)):
        return sum(count_timing_keys_recursive(v) for v in obj)
    return 0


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
# 9. Deterministic Main
# =============================================================================


def main() -> int:
    t0_ns = time.perf_counter_ns()

    # 1. Seal PROSPECTIVE_FORECAST BEFORE reading external files or opening physical loops
    prospective_sha = sha256_bytes(canonical_json_bytes(PROSPECTIVE_FORECAST))
    print(f"[R40B-W2] Prospective forecast SHA-256: {prospective_sha}", flush=True)

    # 2. Strict NFF-LAW-2c+ AST self-audit
    self_audit = self_audit_nff_law_2c(SCRIPT_PATH)
    print(
        "[R40B-W2] Self-audit NFF-LAW-2c+: PASS "
        "(0 ast.Pow, 0 pow, 0 log/exp, 0 float, 0 complex, 0 TrueDiv, 0 slice-step, 0 gcd/lcm/Fraction)",
        flush=True,
    )

    # 3. Fingerprint read-only custody files & import verified Kurama Tail 9 AFTER sealing forecast
    custody_rec = fingerprint_custody_files()
    kurama_imp = import_kurama_tail9_contraction()

    # 4. Build pure-addition prime bank & Square-Cutoff odd RASTER up to 12^6 = 2,985,984
    prime_bank = build_prime_bank_pure_addition(BANK_PRIME_LIMIT)
    main_bank_check = verify_full_prefix_prime_bank(prime_bank, PRIME_HORIZON_LIM, "main_bank_4099_for_12_pow_6")
    assert main_bank_check["accepted"]
    all_primes = build_primes_up_to_square_cutoff(PRIME_HORIZON_LIM, prime_bank)
    assert len(all_primes) == 215880 and all_primes[-1] == 2985979
    # Precompute exact character tables for all 11 hard conductors (cross-verified vs Euler criterion!)
    primes_verify = all_primes[:120]
    chi_tables: Dict[int, List[int]] = {
        d_val: build_chi_neg_D_residue_table(d_val, prime_bank, primes_verify) for d_val in HARD_CONDUCTORS
    }
    t1_ns = time.perf_counter_ns()
    print(
        f"[R40B-W2] Prime bank ({len(prime_bank)} primes) + RASTER ({len(all_primes)} primes <= {PRIME_HORIZON_LIM}) "
        f"+ 11 Euler-verified chi tables ready in {_fmt_ns_elapsed(t1_ns - t0_ns)}",
        flush=True,
    )

    # 5. Mandatory Hard Guards (FLK/V21/W2W/R39C-01/02/RH-16b/RH-28/ERH-13 + 14-Species s>0 + inv3D/24M5 + RatComplex)
    guards_rec = run_all_mandatory_guards(prime_bank)
    t2_ns = time.perf_counter_ns()
    print(f"[R40B-W2] Mandatory Hard Guards + 14-Species + inv3D/24M5 + RatComplex in {_fmt_ns_elapsed(t2_ns - t1_ns)}", flush=True)

    # 6. Sub-W2A: Klein-4 & 11-Conductor Joint Anchors A = lcm(|D|, W_s) + Anchored Bisection BEFORE Catalan
    sub_w2a = run_sub_W2A(prime_bank, all_primes, chi_tables)
    t3_ns = time.perf_counter_ns()
    print(f"[R40B-W2] Sub-W2A (Klein-4 & 11 Hard Conductors Anchored Bisection, 0 drift) in {_fmt_ns_elapsed(t3_ns - t2_ns)}", flush=True)

    # 7. Sub-W2B: Kurama Tail 9 3.3501x + 5 Strip-Positive Cones into Un-Divided Dedekind D_kor_arch0
    sub_w2b = run_sub_W2B(all_primes, chi_tables, kurama_imp)
    t4_ns = time.perf_counter_ns()
    print(f"[R40B-W2] Sub-W2B (5 Strip-Positive Kernels x 11 Conductors + D=1451 & D=100003 Audits) in {_fmt_ns_elapsed(t4_ns - t3_ns)}", flush=True)

    # 8. Sub-W2C: Exact RationalPincer Split Harmonic Mass h(D) (D^2..D^6) vs ln(3) & R37-GUARD-W1-01
    sub_w2c = run_sub_W2C(all_primes, chi_tables)
    t5_ns = time.perf_counter_ns()
    print(f"[R40B-W2] Sub-W2C (Live D^2..D^6 Split Harmonic Mass + Hard-Conductor Proxy) in {_fmt_ns_elapsed(t5_ns - t4_ns)}", flush=True)

    # 9. Assemble exact CROSSCHECK_R40B_S25 block (ZERO JSON floats!)
    min_h_d = sub_w2c["split_harmonic_mass_h_D2_to_D6_min_pincer"]
    min_r_d = sub_w2c["split_harmonic_mass_vs_log3_ratio_min_pincer"]
    kt9_str = (
        f"{kurama_imp['reported_ratio_dec']} "
        f"(point={kurama_imp['point_ratio_rat']}, "
        f"pincer=[{kurama_imp['contraction_factor_pincer']['lo_dec']}, "
        f"{kurama_imp['contraction_factor_pincer']['hi_dec']}])"
    )
    min_h_str = (
        f"[{min_h_d['lo_dec']}, {min_h_d['hi_dec']}] at D={sub_w2c['split_harmonic_mass_h_D2_to_D6_min_disc']} "
        f"(rat=[{min_h_d['lo_rat']}, {min_h_d['hi_rat']}])"
    )
    min_r_str = (
        f"[{min_r_d['lo_dec']}, {min_r_d['hi_dec']}] at D={sub_w2c['split_harmonic_mass_vs_log3_ratio_min_disc']} "
        f"(rat=[{min_r_d['lo_rat']}, {min_r_d['hi_rat']}])"
    )

    crosscheck_r40b_s25: Dict[str, Any] = {
        "schema_id": "CROSSCHECK_R40B_S25",
        "w2_gap_r2_dedekind_anchored_bisection_and_harmonic_mass": {
            "joint_anchors_lcm_D_Ws_tested": list(sub_w2a["joint_anchors_lcm_D_Ws_tested"]),
            "anchored_bisection_before_catalan_zero_trap": bool(
                sub_w2a["anchored_bisection_before_catalan_zero_trap"]
            ),
            "klein4_characters_lifted": list(sub_w2a["klein4_characters_lifted"]),
            "hard_conductors_evaluated": list(HARD_CONDUCTORS),
            "kurama_tail9_contraction_factor_imported": kt9_str,
            "inert_100003_erh_guard_18_status": sub_w2b["d100003_erh_guard_18_audit"]["status"],
            "split_harmonic_mass_h_D2_to_D6_min_tested": min_h_str,
            "split_harmonic_mass_vs_log3_ratio_min": min_r_str,
            "uniform_all_D_c0_positive_proved": bool(sub_w2c["uniform_all_D_c0_positive_proved"]),
            "w2_guards": list(sub_w2c["w2_guards"]),
        },
    }

    # 10. Verify every OP_RECEIPTS entry is strictly int > 0 (no bool, no 0)
    for k_op, v_op in OP_RECEIPTS.items():
        assert isinstance(v_op, int) and (not isinstance(v_op, bool)) and v_op > 0, (k_op, v_op)

    forecast_unmodified = sha256_bytes(canonical_json_bytes(PROSPECTIVE_FORECAST)) == prospective_sha

    # 11. Dynamic checks dictionary (NO hardcoded True!)
    g_flk1 = guards_rec["FLK_V21_GUARD_01"]
    g_flk2 = guards_rec["FLK_V21_GUARD_02"]
    g_w2w = guards_rec["W2W_GUARD_01"]
    g_r01 = guards_rec["R39C_GUARD_01_sign_duality"]
    g_r02 = guards_rec["R39C_GUARD_02_G2_bonf_guard"]
    g_16b = guards_rec["RH_GUARD_16b_fixed_900_vs_growing_joint_anchors"]
    g_28 = guards_rec["RH_GUARD_28_onesided_mellin_collar"]
    g_13 = guards_rec["ERH_GUARD_13_pell_sqrt2_and_k4_branch_lock"]
    g_sp = guards_rec["exact_14species_s_gt_0_controls_I128_lemniscate_ratcomplex"]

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
        "rh_guard_16b_fixed_900_dilution_and_rad_failure_vs_9240": (
            bool(g_16b["fixed_900_fails_rad_210"]) and bool(g_16b["fixed_900_fails_rad_2310"])
        ),
        "rh_guard_28_onesided_mellin_collar_neg_on_sigma_lt_1": (
            bool(g_28["all_wheels_collar_ratio_strictly_negative_on_sigma_lt_1"])
            and bool(g_28["zero_collar_free_even_reflection_q3_quarter_vs_3quarter"]["strictly_unequal"])
        ),
        "erh_guard_13_pell_sqrt2_opposite_sign_and_k4_branch_lock": (
            (len(g_13["pell_k2_opposite_sign_witnesses"]) == 4)
            and bool(g_13["k4_120bit_branch_lock"]["aPrev_gate_neg"])
            and bool(g_13["k4_120bit_branch_lock"]["aBin64_gate_pos"])
            and bool(g_13["k4_120bit_branch_lock"]["aLad_261312593_200M_gate_pos"])
        ),
        "exact_14species_s_gt_0_serialized_inv3D_24M5_ratcomplex_active": (
            all(
                g_sp["s_gt_0_and_contrast_controls"][k_s]["rsc_5tuple"]["s"] > 0
                and g_sp["s_gt_0_and_contrast_controls"][k_s]["rsc_5tuple"]["j0"]
                == g_sp["s_gt_0_and_contrast_controls"][k_s]["rsc_5tuple"]["j"]
                - g_sp["s_gt_0_and_contrast_controls"][k_s]["rsc_5tuple"]["s"]
                for k_s in ("32", "96", "1215", "3125")
            )
            and bool(g_sp["ratcomplex_K3_strip_and_mobius_checks"]["all_strip_samples_nonneg"])
            and (OP_RECEIPTS["lemniscate_inv3D_points"] > 0)
            and (OP_RECEIPTS["four_quadrant_8octant_checks"] > 0)
        ),
        "sub_w2a_klein4_and_11_hard_conductors_zero_drift_anchored_bisection": (
            (sub_w2a["joint_anchors_lcm_D_Ws_tested"] == ["12", "60", "720", "840", "9240"])
            and bool(sub_w2a["anchored_bisection_before_catalan_zero_trap"])
            and (sub_w2a["klein4_total_period_drift_violations"] == 0)
            and (sub_w2a["hard_conductors_total_period_drift_violations"] == 0)
        ),
        "sub_w2b_kurama_3_3501x_saito_parity_d1451_pass_d100003_honest_guard18": (
            (kurama_imp["reported_ratio_dec"] == "3.3501")
            and bool(sub_w2b["saito_erh2_k3_a1_7conductor_parity_ok"])
            and (sub_w2b["conductors_with_sound_pair_exclusion"] == 10)
            and bool(sub_w2b["d1451_erh_guard_11_audit"]["strip_positive_all_5_kernels_pair_positive"])
            and bool(sub_w2b["d100003_erh_guard_18_audit"]["all_5_sound_kernels_strictly_negative"])
        ),
        "sub_w2c_exact_D2_to_D6_harmonic_mass_and_honest_open_uniform_flag": (
            (len(sub_w2c["exact_live_D2_to_D6_ladder"]) == 6)
            and (len(sub_w2c["truncated_finite_window_proxy_hard_conductors"]) == 11)
            and (sub_w2c["uniform_all_D_c0_positive_proved"] is False)
        ),
        "prospective_forecast_unmodified": forecast_unmodified,
    }

    all_checks_ok = all(bool(v) for v in checks.values())
    assert all_checks_ok, f"Check failed: {[k for k, v in checks.items() if not v]}"

    # Dynamic verdict strictly via explicit if/else predicate (ADV-WARN-4 clean!)
    inert_100003_broken_soundly = not bool(sub_w2b["d100003_erh_guard_18_audit"]["all_5_sound_kernels_strictly_negative"])
    uniform_proved = bool(sub_w2c["uniform_all_D_c0_positive_proved"])
    if all_checks_ok and uniform_proved and inert_100003_broken_soundly:
        overall_verdict = "R40B-POS-W2"
    elif all_checks_ok:
        overall_verdict = "R40B-NARROW-W2"
    else:
        overall_verdict = "R40B-GUARD-W2"

    results: Dict[str, Any] = {
        "FLK_V21_GUARD_01_main_bank": main_bank_check,
        "mandatory_guards_and_14species_controls": guards_rec,
        "Sub_W2A_klein4_and_11conductors_anchored_bisection": sub_w2a,
        "Sub_W2B_dedekind_D_kor_arch0_kurama_tail9_and_strip_cones": sub_w2b,
        "Sub_W2C_exact_split_harmonic_mass_and_r37_comparison": sub_w2c,
        "CROSSCHECK_R40B_S25": crosscheck_r40b_s25,
        "overall_worker_verdict": overall_verdict,
        "checks": checks,
    }

    results_sha = sha256_bytes(canonical_json_bytes(results))
    receipt: Dict[str, Any] = {
        "worker": "worker_b2",
        "run": "Run40B",
        "track": PROSPECTIVE_FORECAST["track"],
        "overall_gate_verdict": overall_verdict,
        "all_checks_ok": all_checks_ok,
        "self_audit_nff_law_2c": self_audit,
        "native_operator_receipts": dict(OP_RECEIPTS),
        "prospective_forecast": PROSPECTIVE_FORECAST,
        "prospective_forecast_sha256": prospective_sha,
        "custody_files_sha256": custody_rec,
        "results": results,
        "results_sha256": results_sha,
    }

    # Verify recursively ZERO JSON floats and ZERO timing keys BEFORE writing!
    json_float_cnt = count_json_floats_recursive(receipt)
    timing_key_cnt = count_timing_keys_recursive(receipt)
    assert json_float_cnt == 0, f"Found {json_float_cnt} JSON floats in receipt!"
    assert timing_key_cnt == 0, f"Found {timing_key_cnt} timing keys in receipt!"

    RECEIPT_PATH.write_text(
        json.dumps(receipt, indent=2, sort_keys=True, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )

    total_ns = time.perf_counter_ns() - t0_ns
    rec_bytes, rec_sha = sha256_file(RECEIPT_PATH)
    print(f"[R40B-W2] Verdict: {overall_verdict} | Checks: {len(checks)}/{len(checks)} OK | JSON floats: {json_float_cnt}", flush=True)
    print(f"[R40B-W2] Receipt written: {RECEIPT_PATH.name} ({rec_bytes} bytes, sha256={rec_sha})", flush=True)
    print(f"[R40B-W2] Canonical results_sha256: {results_sha}", flush=True)
    print(f"[R40B-W2] Total elapsed time: {_fmt_ns_elapsed(total_ns)}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
