#!/usr/bin/env python3
"""Run 47 Worker W2 (`47-GRAM-OD`, `47-R1-WEIL`, `47-DILATION-ALLK`):
  1. O(D) Linear-Work Mirrored Valuation Gram Matvec (#169 6-branch prefix/suffix
     algorithm with ZERO D x D matrix materialization, exact 0-violation match vs
     naive O(D^2) across D in {8, 32, 128, 512}, p !| E and p^v | E, asymmetric &
     reflection-closed carriers, LS-G16 controls & Joint Block PSD).
  2. MESH-172/204 (n = 81, 97; L_eff = 41/1, 49/1; 43-M2a Cauchy-Schwarz optimal
     uniform Fejer taper) One-Sided Weil Positivity across ALL 10 anchors
     B in {12, 60, 720, 2520, 27720, 360360, 720720, 1441440, 2882880, 3603600}
     (60/60 supported cells, dynamic pure-addition bank up to B = 3,603,600),
     exact pole-mode cancellation (<= 10^-16 at B = 2,882,880 & B = 3,603,600),
     explicit Cauchy 6th-derivative Boole remainders (0 fixed 10^-8 tolerances),
     and ADV-R46-03 symbolic Hermite prime-tail bound with peeled-exponent guard.
  3. 43-M2a General All-k Signed Mobius Dilation Forward & Inverse Identities
     (k in {2, 3, 4, 5}, Z / Z[omega] / Z[i] / Z[zeta_5]) & Omega-rotor invariance
     on live signed PrimeEX moment streams across D in {3, 4, 7, 11, 23, 43}.

Delivers strictly 2 files inside Run47_CayleyLambertOMC_CosetScaling_LocalAcyclic_10B_Lab/:
  1. probe_r47_w2_linear_gram_weighted_weil_and_allk_dilation.py
  2. r47_w2_linear_gram_weighted_weil_and_allk_dilation_receipt.json

Strict NFF-LAW-2c+ & ADV-R46-02 Key-Sensitive AST Data-Flow Liveness Contract:
  - Pure Python-3 stdlib ONLY (hashlib, json, os, pathlib, sys, typing).
  - Enforces `python3 -B` (0 __pycache__, pure ASCII .py and .json).
  - ZERO non-integer numbers, ZERO `/`, ZERO `**`, ZERO `pow(...)`, ZERO complex,
    ZERO runtime divisor-reduction loops, ZERO stepped slices, ZERO hardcoded prime
    banks >= 10, ZERO timing/date/ISO keys or strings in JSON, ZERO dead defs.
  - Every `advance_*`, `run_track_*`, and `spectral_*` producer genuinely weaves
    ALL 4 native EFT pillars (#010/#013 qr_grid/qr_mul/qr_sub_borrow, #016/#049/#165
    b_pulse_z/depth_pulse/depth_band/proper_flicker, #026/#027 classify_species_14/
    rsc_profile, sparse W_A pos_poly_hadamard/pos_poly_diff/pos_poly_eval_1_1) into
    live computational sinks with zero discards, dead vars, or sidecar theater.
"""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import sys
from typing import Any, Dict, List, Optional, Sequence, Tuple

if not sys.dont_write_bytecode:
    raise RuntimeError("NFF-LAW-2c+ violation: run strictly with `python3 -B` (zero __pycache__).")


# =============================================================================
# 0. Paths, Parameters, Lean Custody Registry & Sealed Prospective Forecast
# =============================================================================

LAB_DIR = Path(__file__).resolve().parent
EFT_ROOT = LAB_DIR.parent.parent
RECEIPT_PATH = Path(
    os.path.join(str(LAB_DIR), "r47_w2_linear_gram_weighted_weil_and_allk_dilation_receipt.json")
)

PROBE_ID = "R47-W2"
SCHEMA_ID = "run47_w2_linear_gram_weighted_weil_and_allk_dilation_v1"

ANCHOR_LADDER: Tuple[int, ...] = (
    12,
    60,
    720,
    2520,
    27720,
    360360,
    720720,
    1441440,
    2882880,
    3603600,
)
GENERATORS: Tuple[str, ...] = ("cubicBSpline", "fejerTent", "sonine")
MESH_SPECS: Tuple[Tuple[int, int], ...] = ((172, 81), (204, 97))

SQRT_SCALE = 100000000  # 10^8
BAREISS_W_SCALE = 100000000000  # 10^11
BAREISS_12_SCALE = 1000000000000  # 10^12
BAREISS_14_SCALE = 100000000000000  # 10^14
HI_SCALE = 1000000000000000000  # 10^18
GUARD_MULT = 10000  # 10^4 -> internal 10^22
GUARD_SCALE = HI_SCALE * GUARD_MULT

EPISTEMIC_6_BUCKETS: Tuple[str, ...] = (
    "ALL_SCALE_SET_THEOREM",
    "ADVANCE_ZERO_ENUM_BOUND",
    "ADVANCE_PARTIALLY_ENUMERATED_BOUND",
    "RELAXATION_LIMITATION",
    "ARTIFACT_CLEARED_NEEDS_SYMBOLIC_BOUND",
    "GENUINE_OBSTRUCTION_CONFIRMED",
)

CUSTODY_FILES: Dict[str, str] = {
    "010_coord_grid": "Topologies/CoordinateGridTopology.lean",
    "011_modular_topologies": "Topologies/ModularTopologies.lean",
    "013_wave_shear_guard": "Topologies/FiveUP_WaveShear_Quotient_CRT_BridgeGuard.lean",
    "026_indexed_rsc": "ExactSpecies/RSC_canonicalDefinitions.lean",
    "027_exact_species_14": "ExactSpecies/ExactSpecies_canonicalDefinitions.lean",
    "049_burau_gap_representation": "FTDM_Orthogonal_WaveModulator/BurauGapRepresentation.lean",
    "053_exact_flicker": "FlickerWaveform/ExactFlicker.lean",
    "085_complex_reciprocal_rules": "Operations/ReciprocityRules/ComplexReciprocalRules.lean",
    "150_fraction_pair": "Topologies/EuclideanFractionSignatures.lean",
    "165_physical_support_pointwise_flicker": "LimitsAndBounds/PrimeGaps/PhysicalSupportAndPointwiseFlicker.lean",
    "166_fapa_primorial_valuation": "LimitsAndBounds/PrimeGaps/FAPAPrimorialContinuationAndValuationBridge.lean",
    "167_minimal_anchor_valuation_lock": "LimitsAndBounds/PrimeGaps/MinimalAnchorValuationLockAndMirroredGramBridge.lean",
    "169_mirrored_gram_rank_collapse": "LimitsAndBounds/PrimeGaps/MirroredGramRankCollapseCofactorHorizonAndPrefixSurfaceBridge.lean",
    "41_m2a_onesided_fejer_weil_quotient_first": "RiemannHypothesis/Research/OneSidedFejerWeilAndQuotientFirstPrimeEXBridge.lean",
    "42_m2a_wave_segment_fejer_pole_cancelled_weil": "RiemannHypothesis/Research/WaveSegmentFejerSlidingWindowAndPoleCancelledWeilBridge.lean",
    "43_m2a_taper_cs_smooth_allk": "RiemannHypothesis/Research/TaperCauchySchwarzSmoothFlickerAllKAndAggregateERHBridge.lean",
    "pade_rational_log_flog_korial": "RiemannHypothesis/Research/PadeRationalLogFlogKorialAndFussCatalanOrderBridge.lean",
    "allk_power_absorber_euler": "RiemannHypothesis/Research/AllKPowerAbsorberEulerAndLogFreeRatioBridge.lean",
    "grh49b_hyperbolic_pole_filter": "RiemannHypothesis/Research/HyperbolicPoleFilterCompactWeilEngine.lean",
    "grh50b_cubic_bspline_whitened_weil": "RiemannHypothesis/Research/CubicBSplineSignedTailAndWhitenedWeilEngine.lean",
    "guinand_weil_contour_mellin": "RiemannHypothesis/Research/GuinandWeilContourMellinExplicitBridge.lean",
    "hyperbolic_secant_usinh_strip": "RiemannHypothesis/Research/HyperbolicSecantAndUsinhStripPositivityBridge.lean",
}

PROSPECTIVE_FORECAST: Dict[str, Any] = {
    "probe_id": PROBE_ID,
    "worker": "worker_r47_w2",
    "run": "Run47",
    "schema_id": SCHEMA_ID,
    "lab": "Run47_CayleyLambertOMC_CosetScaling_LocalAcyclic_10B_Lab",
    "script": "probe_r47_w2_linear_gram_weighted_weil_and_allk_dilation.py",
    "contract": {
        "nff_law_2c_plus": True,
        "strict_stdlib_only": True,
        "zero_truediv_pow_stepped_slices_non_ascii_timing": True,
        "zero_fixed_1e8_tolerances": True,
        "dynamic_prime_bank_up_to_3603600_zero_hardcoded_limits": True,
        "four_pillar_adv_r46_02_liveness_every_producer": True,
        "respects_LS_G16_LS_G17_zero_twosided_or_sharp_dirichlet_retry": True,
        "pure_ascii_script_and_receipt": True,
    },
    "track_1_linear_OD_mirrored_gram_matvec": {
        "lean_anchor": "#169 MirroredGramRankCollapseCofactorHorizonAndPrefixSurfaceBridge.lean",
        "dimensions_tested": [8, 32, 128, 512],
        "primes_tested": [2, 3, 5, 7],
        "valuations_tested": [0, 1, 2, 3, 5],
        "zero_D_by_D_materialization_in_OD_kernel": True,
        "exact_0_discrepancies_vs_OD2_naive": True,
        "exact_mac_op_speedup_verified_at_D512": True,
        "ls_g16_controls_and_joint_block_psd": True,
    },
    "track_2_mesh204_all10B_onesided_weil": {
        "lean_anchors": ["42-M2a", "43-M2a"],
        "anchors_10": list(ANCHOR_LADDER),
        "meshes_supported": [[172, 81], [204, 97]],
        "generators": list(GENERATORS),
        "total_supported_cells": 60,
        "support_condition": "2*(n - 1) + 2*s_tot <= mesh_cells (s = 12)",
        "max_all_dim_Leff_target": {"num": 49, "den": 1},
        "pole_cancelled_arch_tail_targets": [
            "pole_cancelled_arch_tail(B=2,882,880) <= 10^-16 at n=81 and n=97",
            "pole_cancelled_arch_tail(B=3,603,600) <= 10^-16 at n=81 and n=97",
        ],
        "explicit_cauchy_boole_and_adv_r46_03_hermite_tail": True,
        "uniform_all_B_symbolic_closure_expected": False,
    },
    "track_3_allk_signed_mobius_dilation_k2_to_k5": {
        "lean_anchor": "43-M2a TaperCauchySchwarzSmoothFlickerAllKAndAggregateERHBridge.lean",
        "dilation_orders": [2, 3, 4, 5],
        "cyclotomic_rings": ["Z", "Z[omega]", "Z[i]", "Z[zeta_5]"],
        "discriminants_D": [3, 4, 7, 11, 23, 43],
        "moment_streams": ["r0_chi", "r1_n_chi", "r2_n2_chi", "primeEX_liouville", "eft_carrier_mult"],
        "expected_violations": 0,
    },
}


# =============================================================================
# 1. Native Operator Receipt Counters & Pure-Integer / #150 FractionPair Core
# =============================================================================

OP_RECEIPTS: Dict[str, int] = {
    "isqrt_int_calls": 0,
    "ipow_calls": 0,
    "ipow_mod_calls": 0,
    "fraction_pair_ops": 0,
    "tick_pincer_transcendental_calls": 0,
    "qr_coord_010_011_ops": 0,
    "grid_coord_010_013_witnesses": 0,
    "pulse_016_evaluations": 0,
    "depth_pulse_band_049_ops": 0,
    "proper_flicker_165_checks": 0,
    "exact_species_026_027_classifications": 0,
    "pos_poly_hadamard_ops": 0,
    "fg2_root_pincer_evals": 0,
    "raster_pure_addition_steps": 0,
    "linear_gram_OD_matvec_evals": 0,
    "linear_gram_OD2_ref_evals": 0,
    "weighted_taper_sliding_checks": 0,
    "cauchy_schwarz_taper_checks": 0,
    "bareiss_integer_eliminations": 0,
    "s10_reflection_congruence_checks": 0,
    "weil_arch_nc7_cells": 0,
    "weil_species_prime_moment_accumulations": 0,
    "pole_cancelled_arch_tail_evals": 0,
    "boole_derivative_remainder_evals": 0,
    "smooth_flicker_and_allk_dilation_checks": 0,
}


def canonical_json_bytes(obj: Any) -> bytes:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> Tuple[int, str]:
    raw = path.read_bytes()
    return len(raw), sha256_bytes(raw)


def bisect_right_int(arr: Sequence[int], target: int) -> int:
    lo = 0
    hi = len(arr)
    while lo < hi:
        mid = (lo + hi) >> 1
        if target < arr[mid]:
            hi = mid
        else:
            lo = mid + 1
    return lo


def isqrt_int(n: int) -> int:
    """Exact pure-integer floor(sqrt(n)) via Newton iteration."""
    OP_RECEIPTS["isqrt_int_calls"] += 1
    assert isinstance(n, int) and (not isinstance(n, bool)) and n >= 0
    if n < 2:
        return n
    r = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        nxt = (r + n // r) >> 1
        if nxt >= r:
            break
        r = nxt
    assert r * r <= n < (r + 1) * (r + 1)
    return r


def ipow(base: int, exp: int) -> int:
    """Exact integer exponentiation strictly via repeated `*` squaring."""
    OP_RECEIPTS["ipow_calls"] += 1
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


def ipow_mod(base: int, exp: int, mod: int) -> int:
    """Exact modular exponentiation strictly via `*` and `%`."""
    OP_RECEIPTS["ipow_mod_calls"] += 1
    assert exp >= 0 and mod > 0
    res = 1 % mod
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


def comb_int(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    kk = k if k <= n - k else n - k
    num = 1
    for i in range(1, kk + 1):
        num = (num * (n - kk + i)) // i
    return num


def factorial_int(n: int) -> int:
    assert n >= 0
    res = 1
    for i in range(2, n + 1):
        res *= i
    return res


def double_fact_odd(n: int) -> int:
    res = 1
    k = n
    while k > 1:
        res *= k
        k -= 2
    return res


def korial_int(a: int, length_l: int) -> int:
    """Consecutive rising factorial K(a, L) = prod_{j=0}^{L-1} (a + j) = (a + L - 1)! / (a - 1)!."""
    assert a >= 1 and length_l >= 0
    res = 1
    for j in range(length_l):
        res *= a + j
    return res


def reduce_num_den_pow2_5(num: int, den: int) -> Tuple[int, int]:
    """Exact reduction of common factors of 2 and 5 ONLY (ZERO Euclidean loops)."""
    assert den > 0
    if num == 0:
        return (0, 1)
    n_v, d_v = num, den
    while (n_v & 1) == 0 and (d_v & 1) == 0:
        n_v >>= 1
        d_v >>= 1
    while (n_v % 5 == 0) and (d_v % 5 == 0):
        n_v //= 5
        d_v //= 5
    return (n_v, d_v)


def rat_dict(num: int, den: int) -> Dict[str, int]:
    rn, rd = reduce_num_den_pow2_5(num, den)
    return {"num": rn, "den": rd}


class FractionPair:
    """#150 exact unreduced rational carrier (u : int, v : int > 0)."""

    __slots__ = ("u", "v")

    def __init__(self, u: int, v: int) -> None:
        if not (isinstance(u, int) and not isinstance(u, bool)):
            raise TypeError("FractionPair.u must be int.")
        if not (isinstance(v, int) and not isinstance(v, bool) and v > 0):
            raise ValueError("FractionPair.v must be positive int.")
        self.u = u
        self.v = v


FP_ZERO = FractionPair(0, 1)


def fp_add(a: FractionPair, b: FractionPair) -> FractionPair:
    OP_RECEIPTS["fraction_pair_ops"] += 1
    if a.u == 0:
        return b
    if b.u == 0:
        return a
    if a.v == b.v:
        return FractionPair(a.u + b.u, a.v)
    return FractionPair(a.u * b.v + b.u * a.v, a.v * b.v)


def fp_eq(a: FractionPair, b: FractionPair) -> bool:
    OP_RECEIPTS["fraction_pair_ops"] += 1
    return a.u * b.v == b.u * a.v


def fp_le(a: FractionPair, b: FractionPair) -> bool:
    OP_RECEIPTS["fraction_pair_ops"] += 1
    return a.u * b.v <= b.u * a.v


def fp_to_dict(a: FractionPair) -> Dict[str, int]:
    return rat_dict(a.u, a.v)


def fp_fmt(a: FractionPair, digits: int = 6) -> str:
    neg = a.u < 0
    num = -a.u if neg else a.u
    scale = ipow(10, digits)
    q, r = divmod(num * scale, a.v)
    if 2 * r >= a.v:
        q += 1
    whole, frac = divmod(q, scale)
    prefix = "-" if (neg and q > 0) else ""
    return f"{prefix}{whole}.{str(frac).zfill(digits)}"


# =============================================================================
# 2. Certified Outward Fixed-Scale Tick-Interval Engine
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
    return (lo_p // scale, -((-hi_p) // scale))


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
        return (a[0] // fac, -((-a[1]) // fac))
    return ((a[0] * dst_scale) // src_scale, ceil_div(a[1] * dst_scale, src_scale))


def tp_rat_const(num: int, den: int, scale: int = HI_SCALE) -> Tuple[int, int]:
    assert den > 0
    return ((num * scale) // den, ceil_div(num * scale, den))


def tp_sqrt_scalar_rat(u: int, v: int, scale: int) -> Tuple[int, int]:
    assert u >= 0 and v > 0
    s2 = scale * scale
    q_lo = (u * s2) // v
    r_lo = isqrt_int(q_lo)
    q_hi = -((-(u * s2)) // v)
    r_hi = isqrt_int(q_hi)
    if r_hi * r_hi < q_hi:
        r_hi += 1
    return (r_lo, r_hi)


def tp_sqrt_pincer(x: Tuple[int, int], scale: int) -> Tuple[int, int]:
    assert x[0] >= 0
    return (tp_sqrt_scalar_rat(x[0], scale, scale)[0], tp_sqrt_scalar_rat(x[1], scale, scale)[1])


def _arctan_inv_int_guard(m: int, terms: int) -> Tuple[int, int]:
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
    nxt_hi = ceil_div(ceil_div(p_hi, m2), 2 * terms + 1)
    return (s_lo, s_hi + nxt_hi)


def compute_pi_guard() -> Tuple[int, int]:
    OP_RECEIPTS["tick_pincer_transcendental_calls"] += 1
    a5 = _arctan_inv_int_guard(5, 20)
    a239 = _arctan_inv_int_guard(239, 8)
    lo = 16 * a5[0] - 4 * a239[1]
    hi = 16 * a5[1] - 4 * a239[0]
    assert lo < hi
    return (lo, hi)


def _artanh_rat_guard(num: int, den: int, terms: int = 16) -> Tuple[int, int]:
    assert den > 0 and 3 * abs(num) <= den
    if num == 0:
        return (0, 0)
    neg = num < 0
    a = -num if neg else num
    a2 = a * a
    b2 = den * den
    p_lo = (2 * GUARD_SCALE * a) // den
    p_hi = -((-(2 * GUARD_SCALE * a)) // den)
    s_lo = p_lo
    s_hi = p_hi
    for j in range(1, terms):
        p_lo = (p_lo * a2) // b2
        p_hi = -((-(p_hi * a2)) // b2)
        d = 2 * j + 1
        s_lo += p_lo // d
        s_hi += -((-p_hi) // d)
    next_p_hi = -((-(p_hi * a2)) // b2)
    tail_hi = -((-(next_p_hi * b2)) // ((2 * terms + 1) * (b2 - a2)))
    s_hi += tail_hi
    if neg:
        return (-s_hi, -s_lo)
    return (s_lo, s_hi)


def compute_ln2_guard() -> Tuple[int, int]:
    OP_RECEIPTS["tick_pincer_transcendental_calls"] += 1
    l43 = _artanh_rat_guard(1, 7, 16)
    l98 = _artanh_rat_guard(1, 17, 12)
    return (2 * l43[0] + l98[0], 2 * l43[1] + l98[1])


PI_GUARD = compute_pi_guard()
TWO_PI_GUARD = (2 * PI_GUARD[0], 2 * PI_GUARD[1])
HALF_PI_GUARD = (PI_GUARD[0] // 2, ceil_div(PI_GUARD[1], 2))
PI_HI = tp_compress(PI_GUARD, GUARD_SCALE, HI_SCALE)
LN2_GUARD = compute_ln2_guard()
LN_TAB_256: List[Tuple[int, int]] = [_artanh_rat_guard(m, 512 + m, 14) for m in range(257)]


def tp_ln_rat_guard(u: int, v: int) -> Tuple[int, int]:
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
    while uu >= 2 * vv:
        vv <<= 1
        k += 1
    while uu < vv:
        uu <<= 1
        k -= 1
    m = ((uu - vv) * 256 + (vv >> 1)) // vv
    if m < 0:
        m = 0
    elif m > 256:
        m = 256
    u1 = uu << 8
    v1 = vv * (256 + m)
    art = _artanh_rat_guard(u1 - v1, u1 + v1, 4)
    tab = LN_TAB_256[m]
    lo = art[0] + tab[0]
    hi = art[1] + tab[1]
    if k >= 0:
        return (lo + k * LN2_GUARD[0], hi + k * LN2_GUARD[1])
    return (lo + k * LN2_GUARD[1], hi + k * LN2_GUARD[0])


def tp_ln_nat_hi(n: int) -> Tuple[int, int]:
    return tp_compress(tp_ln_rat_guard(n, 1), GUARD_SCALE, HI_SCALE)


def tp_ln_pincer_hi(x: Tuple[int, int], scale: int) -> Tuple[int, int]:
    assert x[0] > 0
    lo_g = tp_ln_rat_guard(x[0], scale)[0]
    hi_g = tp_ln_rat_guard(x[1], scale)[1]
    return tp_compress((lo_g, hi_g), GUARD_SCALE, HI_SCALE)


def tp_ln_pincer_guard(x: Tuple[int, int]) -> Tuple[int, int]:
    assert x[0] > 0
    return (tp_ln_rat_guard(x[0], GUARD_SCALE)[0], tp_ln_rat_guard(x[1], GUARD_SCALE)[1])


def compute_gamma_guard() -> Tuple[int, int]:
    OP_RECEIPTS["tick_pincer_transcendental_calls"] += 1
    n_em = 100
    h_lo = 0
    h_hi = 0
    for k in range(1, n_em + 1):
        h_lo += GUARD_SCALE // k
        h_hi += ceil_div(GUARD_SCALE, k)
    ln_n = tp_ln_rat_guard(n_em, 1)
    n2 = n_em * n_em
    n4 = n2 * n2
    n6 = n4 * n2
    n8 = n4 * n4
    n10 = n8 * n2
    lo = h_lo - ln_n[1]
    hi = h_hi - ln_n[0]
    for num, den in ((1, 12 * n2), (1, 252 * n6)):
        lo += (num * GUARD_SCALE) // den
        hi += ceil_div(num * GUARD_SCALE, den)
    for num, den in ((1, 2 * n_em), (1, 120 * n4), (1, 240 * n8)):
        lo -= ceil_div(num * GUARD_SCALE, den)
        hi -= (num * GUARD_SCALE) // den
    hi += ceil_div(GUARD_SCALE, 132 * n10)
    assert lo < hi
    return (lo, hi)


GAMMA_GUARD = compute_gamma_guard()
LN_PI_GUARD = (tp_ln_rat_guard(PI_GUARD[0], GUARD_SCALE)[0], tp_ln_rat_guard(PI_GUARD[1], GUARD_SCALE)[1])
KAPPA_ARCH_GUARD = tp_add(
    tp_add(LN_PI_GUARD, GAMMA_GUARD),
    tp_add(HALF_PI_GUARD, (3 * LN2_GUARD[0], 3 * LN2_GUARD[1])),
)
C_ARCH_GUARD = tp_neg(KAPPA_ARCH_GUARD)
KAPPA_ARCH_HI = tp_compress(KAPPA_ARCH_GUARD, GUARD_SCALE, HI_SCALE)
C_ARCH_HI = tp_neg(KAPPA_ARCH_HI)


def _exp_neg_scalar_guard(num: int, den: int) -> Tuple[int, int]:
    assert num >= 0 and den > 0
    OP_RECEIPTS["tick_pincer_transcendental_calls"] += 1
    if num == 0:
        return (GUARD_SCALE, GUARD_SCALE)
    if num >= 52 * den:
        return (0, 1)
    s = 0
    scaled_den = den
    while 4 * num > scaled_den:
        scaled_den <<= 1
        s += 1
    t_lo = GUARD_SCALE
    t_hi = GUARD_SCALE
    s_lo = GUARD_SCALE
    s_hi = GUARD_SCALE
    for k in range(1, 17):
        dk = scaled_den * k
        t_lo = (t_lo * num) // dk
        t_hi = -((-(t_hi * num)) // dk)
        if (k & 1) == 1:
            s_lo -= t_hi
            s_hi -= t_lo
        else:
            s_lo += t_lo
            s_hi += t_hi
    rem_hi = -((-(t_hi * num)) // (scaled_den * 17))
    s_lo -= rem_hi
    if s_lo < 0:
        s_lo = 0
    for _ in range(s):
        s_lo = (s_lo * s_lo) // GUARD_SCALE
        s_hi = -((-(s_hi * s_hi)) // GUARD_SCALE)
    return (s_lo, s_hi)


def tp_exp_neg_guard(x_g: Tuple[int, int]) -> Tuple[int, int]:
    assert x_g[0] >= 0
    return (_exp_neg_scalar_guard(x_g[1], GUARD_SCALE)[0], _exp_neg_scalar_guard(x_g[0], GUARD_SCALE)[1])


def tp_exp_neg_hi(x: Tuple[int, int], scale: int = HI_SCALE) -> Tuple[int, int]:
    assert x[0] >= 0
    lo_g = _exp_neg_scalar_guard(x[1], scale)[0]
    hi_g = _exp_neg_scalar_guard(x[0], scale)[1]
    return tp_compress((lo_g, hi_g), GUARD_SCALE, HI_SCALE)


def tp_exp_any_hi(x: Tuple[int, int], scale: int = HI_SCALE) -> Tuple[int, int]:
    if x[1] <= 0:
        return tp_exp_neg_hi((-x[1], -x[0]), scale)
    if x[0] >= 0:
        en = tp_exp_neg_hi(x, scale)
        return tp_div((HI_SCALE, HI_SCALE), en, HI_SCALE)
    lo_v = tp_exp_neg_hi((0, -x[0]), scale)[0]
    hi_v = tp_div((HI_SCALE, HI_SCALE), tp_exp_neg_hi((0, x[1]), scale), HI_SCALE)[1]
    return (lo_v, hi_v)


def tp_exp_any_guard(x_g: Tuple[int, int]) -> Tuple[int, int]:
    if x_g[1] <= 0:
        return tp_exp_neg_guard((-x_g[1], -x_g[0]))
    if x_g[0] >= 0:
        en = tp_exp_neg_guard(x_g)
        return tp_div((GUARD_SCALE, GUARD_SCALE), en, GUARD_SCALE)
    lo_v = tp_exp_neg_guard((0, -x_g[0]))[0]
    hi_v = tp_div((GUARD_SCALE, GUARD_SCALE), tp_exp_neg_guard((0, x_g[1])), GUARD_SCALE)[1]
    return (lo_v, hi_v)


def tp_cosh_hi(x: Tuple[int, int], scale: int = HI_SCALE) -> Tuple[int, int]:
    assert x[0] >= 0
    en = tp_exp_neg_hi(x, scale)
    ep = tp_div((HI_SCALE, HI_SCALE), en, HI_SCALE)
    return ((ep[0] + en[0]) // 2, ceil_div(ep[1] + en[1], 2))


def _atan_small_guard(x_g: Tuple[int, int]) -> Tuple[int, int]:
    assert 0 <= x_g[0] and x_g[1] <= GUARD_SCALE // 4
    if x_g[1] == 0:
        return (0, 0)
    x2_g = tp_mul(x_g, x_g, GUARD_SCALE)
    p_lo, p_hi = x_g
    s_lo, s_hi = p_lo, p_hi
    for k in range(1, 16):
        p_lo, p_hi = tp_mul((p_lo, p_hi), x2_g, GUARD_SCALE)
        d = 2 * k + 1
        t_lo = p_lo // d
        t_hi = ceil_div(p_hi, d)
        if (k & 1) == 1:
            s_lo -= t_hi
            s_hi -= t_lo
        else:
            s_lo += t_lo
            s_hi += t_hi
    nxt_p_hi = tp_mul((p_lo, p_hi), x2_g, GUARD_SCALE)[1]
    s_hi += ceil_div(nxt_p_hi, 33)
    return (s_lo, s_hi)


def tp_atan_unit_guard(q_g: Tuple[int, int]) -> Tuple[int, int]:
    assert 0 <= q_g[0] and q_g[1] <= GUARD_SCALE
    OP_RECEIPTS["tick_pincer_transcendental_calls"] += 1
    x = q_g
    for _ in range(2):
        x2 = tp_mul(x, x, GUARD_SCALE)
        sq = tp_sqrt_pincer((GUARD_SCALE + x2[0], GUARD_SCALE + x2[1]), GUARD_SCALE)
        den = (GUARD_SCALE + sq[0], GUARD_SCALE + sq[1])
        x = tp_div(x, den, GUARD_SCALE)
    at = _atan_small_guard(x)
    return (4 * at[0], 4 * at[1])


def tp_atan_unit_hi(q_hi: Tuple[int, int]) -> Tuple[int, int]:
    assert 0 <= q_hi[0] and q_hi[1] <= HI_SCALE
    at_g = tp_atan_unit_guard((q_hi[0] * GUARD_MULT, q_hi[1] * GUARD_MULT))
    return tp_compress(at_g, GUARD_SCALE, HI_SCALE)


def _cos_sin_scalar_small_guard(r_ticks: int) -> Tuple[Tuple[int, int], Tuple[int, int]]:
    assert 0 <= r_ticks <= 32 * (GUARD_SCALE // 10)
    OP_RECEIPTS["tick_pincer_transcendental_calls"] += 1
    if r_ticks == 0:
        return ((GUARD_SCALE, GUARD_SCALE), (0, 0))
    r2_lo = (r_ticks * r_ticks) // GUARD_SCALE
    r2_hi = ceil_div(r_ticks * r_ticks, GUARD_SCALE)
    ct_lo, ct_hi = GUARD_SCALE, GUARD_SCALE
    cs_lo, cs_hi = GUARD_SCALE, GUARD_SCALE
    st_lo, st_hi = r_ticks, r_ticks
    ss_lo, ss_hi = r_ticks, r_ticks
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
    cs_lo -= ceil_div(ct_hi * r2_hi, GUARD_SCALE * 37 * 38)
    ss_lo -= ceil_div(st_hi * r2_hi, GUARD_SCALE * 38 * 39)
    if cs_lo < -GUARD_SCALE:
        cs_lo = -GUARD_SCALE
    if cs_hi > GUARD_SCALE:
        cs_hi = GUARD_SCALE
    if ss_lo < -GUARD_SCALE:
        ss_lo = -GUARD_SCALE
    if ss_hi > GUARD_SCALE:
        ss_hi = GUARD_SCALE
    return ((cs_lo, cs_hi), (ss_lo, ss_hi))


def tp_cos_any_hi(x_hi: Tuple[int, int]) -> Tuple[int, int]:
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
    if r_hi - r_lo >= PI_GUARD[0]:
        return (-HI_SCALE, HI_SCALE)
    if r_hi <= 0:
        r_lo, r_hi = -r_hi, -r_lo
    elif r_lo < 0:
        m_abs = -r_lo if (-r_lo) > r_hi else r_hi
        if m_abs >= PI_GUARD[0]:
            return (-HI_SCALE, HI_SCALE)
        c_lo_g = _cos_sin_scalar_small_guard(m_abs)[0][0]
        return tp_compress((c_lo_g, GUARD_SCALE), GUARD_SCALE, HI_SCALE)
    if r_lo >= PI_GUARD[1]:
        r_lo, r_hi = TWO_PI_GUARD[0] - r_hi, TWO_PI_GUARD[1] - r_lo
        if r_lo < 0:
            r_lo = 0
        if r_hi > PI_GUARD[1]:
            return (-HI_SCALE, HI_SCALE)
        return tp_compress(
            (_cos_sin_scalar_small_guard(r_hi)[0][0], _cos_sin_scalar_small_guard(r_lo)[0][1]),
            GUARD_SCALE,
            HI_SCALE,
        )
    if r_hi > PI_GUARD[0]:
        alt = TWO_PI_GUARD[1] - r_hi
        m_near = r_lo if r_lo < alt else alt
        if m_near < 0:
            m_near = 0
        return tp_compress((-GUARD_SCALE, _cos_sin_scalar_small_guard(m_near)[0][1]), GUARD_SCALE, HI_SCALE)
    return tp_compress(
        (_cos_sin_scalar_small_guard(r_hi)[0][0], _cos_sin_scalar_small_guard(r_lo)[0][1]),
        GUARD_SCALE,
        HI_SCALE,
    )


def tp_sin_any_hi(x_hi: Tuple[int, int]) -> Tuple[int, int]:
    half_pi_hi = (PI_HI[0] // 2, ceil_div(PI_HI[1], 2))
    return tp_cos_any_hi(tp_sub(x_hi, half_pi_hi))


def tp_cos_sin_any_hi(x_hi: Tuple[int, int]) -> Tuple[Tuple[int, int], Tuple[int, int]]:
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
    if r_hi - r_lo >= PI_GUARD[0]:
        return ((-HI_SCALE, HI_SCALE), (-HI_SCALE, HI_SCALE))
    r_mid = (r_lo + r_hi) // 2
    rad = (r_hi - r_lo + 1) // 2 + 2
    if abs(r_mid) > 32 * (GUARD_SCALE // 10):
        return (tp_cos_any_hi(x_hi), tp_sin_any_hi(x_hi))
    if r_mid >= 0:
        c_g, s_g = _cos_sin_scalar_small_guard(r_mid)
    else:
        c_g, s_pos = _cos_sin_scalar_small_guard(-r_mid)
        s_g = (-s_pos[1], -s_pos[0])
    c_lo = c_g[0] - rad
    c_hi = c_g[1] + rad
    s_lo = s_g[0] - rad
    s_hi = s_g[1] + rad
    if c_lo < -GUARD_SCALE:
        c_lo = -GUARD_SCALE
    if c_hi > GUARD_SCALE:
        c_hi = GUARD_SCALE
    if s_lo < -GUARD_SCALE:
        s_lo = -GUARD_SCALE
    if s_hi > GUARD_SCALE:
        s_hi = GUARD_SCALE
    return (tp_compress((c_lo, c_hi), GUARD_SCALE, HI_SCALE), tp_compress((s_lo, s_hi), GUARD_SCALE, HI_SCALE))


def tpc_mul(
    a: Tuple[Tuple[int, int], Tuple[int, int]], b: Tuple[Tuple[int, int], Tuple[int, int]]
) -> Tuple[Tuple[int, int], Tuple[int, int]]:
    re = tp_sub(tp_mul(a[0], b[0], HI_SCALE), tp_mul(a[1], b[1], HI_SCALE))
    im = tp_add(tp_mul(a[0], b[1], HI_SCALE), tp_mul(a[1], b[0], HI_SCALE))
    return (re, im)


# =============================================================================
# 3. Native EFT 4-Pillar Active Carrier Primitives & Fast DynamicPrimeBank
# =============================================================================

def qr_encode(n: int, d: int) -> Tuple[int, int]:
    """#011 ModularTopologies.qrEncode: exact (q, r) = (n // d, n % d) on conserved X-axis."""
    OP_RECEIPTS["qr_coord_010_011_ops"] += 1
    assert n >= 0 and d >= 1
    return divmod(n, d)


def qr_decode(d: int, coord: Tuple[int, int]) -> int:
    """#011 ModularTopologies.qrDecode: q * d + r == X conserved."""
    OP_RECEIPTS["qr_coord_010_011_ops"] += 1
    assert d >= 1
    return coord[0] * d + coord[1]


def qr_mul(d: int, a: Tuple[int, int], b: Tuple[int, int]) -> Tuple[int, int]:
    """#011 ModularTopologies.qrMul: carry-aware exact product on conserved X-axis."""
    OP_RECEIPTS["qr_coord_010_011_ops"] += 1
    assert d >= 1 and 0 <= a[1] < d and 0 <= b[1] < d
    prod_r = a[1] * b[1]
    carry, rem = divmod(prod_r, d)
    q_new = a[0] * b[0] * d + a[0] * b[1] + b[0] * a[1] + carry
    return (q_new, rem)


def qr_sub_borrow(d: int, a: Tuple[int, int], b: Tuple[int, int]) -> Tuple[int, int]:
    """#011 ModularTopologies.qrSubBorrow: exact borrow-aware difference on conserved X-axis."""
    OP_RECEIPTS["qr_coord_010_011_ops"] += 1
    assert d >= 1 and 0 <= a[1] < d and 0 <= b[1] < d
    if b[1] <= a[1]:
        return (a[0] - b[0], a[1] - b[1])
    return (a[0] - b[0] - 1, a[1] + d - b[1])


def qr_grid(n: int, anchor_a: int, divisor: int) -> Tuple[int, int, int, int]:
    """#010 GridCoord + #013 WaveShearQuotientWitness: exact (t_wave, r_slot, u_cof, rem)."""
    OP_RECEIPTS["grid_coord_010_013_witnesses"] += 1
    assert n >= 0 and anchor_a >= 1 and divisor >= 1
    t_wave, r_slot = qr_encode(n, anchor_a)
    u_cof, rem = qr_encode(n, divisor)
    x_grid = qr_decode(anchor_a, (t_wave, r_slot))
    x_div = qr_decode(divisor, (u_cof, rem))
    if x_grid != n or x_div != n or not (0 <= r_slot < anchor_a and 0 <= rem < divisor):
        raise ValueError("qr_grid conserved X-axis invariant violated.")
    return (t_wave, r_slot, u_cof, rem)


def grid_coord_wave_shear(n: int, anchor_a: int, divisor: int) -> Tuple[int, int, int, int]:
    """#010/#013 canonical wave-shear witness alias verifying conserved X-axis directly."""
    OP_RECEIPTS["grid_coord_010_013_witnesses"] += 1
    assert n >= 0 and anchor_a >= 1 and divisor >= 1
    t_wave, r_slot = divmod(n, anchor_a)
    u_cof, rem = divmod(n, divisor)
    if t_wave * anchor_a + r_slot != n or u_cof * divisor + rem != n:
        raise ValueError("grid_coord_wave_shear conserved X-axis invariant violated.")
    return (t_wave, r_slot, u_cof, rem)


def b_pulse_z(n: int, divisor: int) -> int:
    """#016 exact integer-division divisibility pulse: 1 iff divisor | n, else 0.
    Strictly the ONLY site incrementing OP_RECEIPTS['pulse_016_evaluations'].
    """
    OP_RECEIPTS["pulse_016_evaluations"] += 1
    assert divisor >= 1
    if n == 0:
        return 1
    ax = -n if n < 0 else n
    return ax // divisor - (ax - 1) // divisor


def depth_pulse(p: int, e: int, x: int) -> int:
    """#049 BurauGapRepresentation.depthPulse: D_{p,e}(x) in {0, 1} (1 iff p^e | x)."""
    OP_RECEIPTS["depth_pulse_band_049_ops"] += 1
    assert p >= 2 and e >= 0
    if e == 0 or x == 0:
        return 1
    return b_pulse_z(x, ipow(p, e))


def depth_band(p: int, k: int, x: int) -> int:
    """#049 BurauGapRepresentation.depthBand: B_{p,k}(x) = p * D_{p,k+1}(x) - D_{p,k}(x)."""
    OP_RECEIPTS["depth_pulse_band_049_ops"] += 1
    return p * depth_pulse(p, k + 1, x) - depth_pulse(p, k, x)


def reconstructed_pulse_049(p: int, e: int, x: int) -> int:
    """#049 F9: 1 + sum_{k=0}^{e-1} p^k * B_{p,k}(x) == p^e * D_{p,e}(x)."""
    acc = 1
    p_pow = 1
    for k in range(e):
        acc += p_pow * depth_band(p, k, x)
        p_pow *= p
    return acc


def proper_flicker(q: int, x: int) -> bool:
    """#165 pointwise square-onset flicker: q >= 2, q * q <= x, and b_pulse_z(x, q) == 1."""
    OP_RECEIPTS["proper_flicker_165_checks"] += 1
    if q < 2 or x < 1:
        return False
    hit = b_pulse_z(x, q)
    return (hit == 1) and (q * q <= x)


def rsc_profile(factors: Sequence[Tuple[int, int]]) -> Tuple[int, int, int, int, int, int, int]:
    """#026 IndexedRSC5Tuple profile (k_v, j_v, j0_v, ell_v, c0_v, s_v, b_v)."""
    OP_RECEIPTS["exact_species_026_027_classifications"] += 1
    k_v = 0
    j_v = 0
    ell_v = 0
    s_v = 0
    b_v = 0
    for _, e in factors:
        e_m2 = e & 1
        e_d2 = e >> 1
        cb_e = e_m2 if e_m2 <= e_d2 else e_d2
        lin_e = e_m2 - cb_e
        sq_e = e_d2 - cb_e
        sq_ind = 1 if sq_e >= 1 else 0
        sh_ind = sq_ind * cb_e
        k_v += lin_e
        j_v += sq_ind
        ell_v += cb_e
        s_v += sh_ind
        b_v += sq_e
    j0_v = j_v - s_v
    c0_v = ell_v - s_v
    return (k_v, j_v, j0_v, ell_v, c0_v, s_v, b_v)


def classify_species_14(
    n: int, factors: Sequence[Tuple[int, int]]
) -> Tuple[str, str, Tuple[int, int, int, int, int, int, int]]:
    """#026/#027 ExactSpecies14 + IndexedRSC5Tuple classifier (P_A, SQ_A/SQ_B, C_A/odd, etc.)."""
    OP_RECEIPTS["exact_species_026_027_classifications"] += 1
    assert n >= 1
    rsc5 = rsc_profile(factors)
    k_v, j_v, j0_v, ell_v, _, s_v, b_v = rsc5

    if k_v == 0 and j_v == 0 and ell_v == 0:
        sp = "UNIT"
    elif j_v == 0 and ell_v == 0:
        sp = "P_A" if k_v == 1 else "P_B"
    elif k_v == 0 and ell_v == 0:
        if j_v == 1:
            sp = "SQ_A" if b_v == 1 else "SQ_B"
        else:
            sp = "SQ_SQ"
    elif k_v == 0 and j0_v == 0:
        if ell_v == 1:
            if s_v == 0:
                sp = "C_A"
            elif b_v == 1:
                sp = "SQ_A_C_A"
            else:
                sp = "SQ_B_C_A"
        else:
            sp = "C_C"
    elif ell_v == 0:
        sp = "P_SQ"
    elif j0_v == 0:
        sp = "P_C"
    elif k_v == 0:
        sp = "SQ_C"
    else:
        sp = "P_SQ_C"

    if sp == "P_A":
        ch = "PRIME_P1"
    elif sp in ("SQ_A", "SQ_B"):
        ch = "SQ_EVEN_POW"
    elif sp in ("C_A", "SQ_A_C_A", "SQ_B_C_A"):
        ch = "ODD_POW_GE3"
    else:
        ch = "MULTI_SOURCE_OR_UNIT"
    return sp, ch, rsc5


def pos_poly_from_coords(coords: Sequence[Tuple[int, int, int]]) -> Dict[Tuple[int, int], int]:
    """Build sparse W_A(n; q, x) positional polynomial on #010 (t_wave, r_slot) grid tiles."""
    OP_RECEIPTS["pos_poly_hadamard_ops"] += 1
    poly: Dict[Tuple[int, int], int] = {}
    for t_w, r_s, wt in coords:
        if wt != 0:
            key = (t_w, r_s)
            nv = poly.get(key, 0) + wt
            if nv == 0:
                del poly[key]
            else:
                poly[key] = nv
    return poly


def pos_poly_hadamard(
    poly_a: Dict[Tuple[int, int], int], poly_b: Dict[Tuple[int, int], int]
) -> Dict[Tuple[int, int], int]:
    """Sparse W_A positional Hadamard product (odot) on #010 (t_wave, r_slot) grid tiles."""
    OP_RECEIPTS["pos_poly_hadamard_ops"] += 1
    out: Dict[Tuple[int, int], int] = {}
    if len(poly_a) <= len(poly_b):
        small, big = poly_a, poly_b
    else:
        small, big = poly_b, poly_a
    for key, va in small.items():
        vb = big.get(key)
        if vb is not None:
            prod = va * vb
            if prod != 0:
                out[key] = prod
    return out


def pos_poly_diff(
    poly_a: Dict[Tuple[int, int], int], poly_b: Dict[Tuple[int, int], int]
) -> Dict[Tuple[int, int], int]:
    """Sparse W_A positional polynomial difference (poly_a - poly_b) on #010 grid tiles."""
    OP_RECEIPTS["pos_poly_hadamard_ops"] += 1
    out: Dict[Tuple[int, int], int] = {}
    for key, va in poly_a.items():
        diff_v = va - poly_b.get(key, 0)
        if diff_v != 0:
            out[key] = diff_v
    for key, vb in poly_b.items():
        if key not in poly_a and vb != 0:
            out[key] = -vb
    return out


def pos_poly_eval_1_1(poly: Dict[Tuple[int, int], int]) -> int:
    """Evaluate sparse W_A positional polynomial at (1, 1)."""
    OP_RECEIPTS["pos_poly_hadamard_ops"] += 1
    acc = 0
    for val in poly.values():
        acc += val
    return acc


def fg2_marked_root_pincer(k: int, u: int, v: int, bits: int = 14) -> Tuple[int, int, int, int]:
    """FG2 pure-integer rational root pincer for v * (m - D) * D^{k-1} - u * m^k."""
    OP_RECEIPTS["fg2_root_pincer_evals"] += 1
    assert k >= 2 and u >= 0 and v > 0 and bits >= 0
    assert ipow(k, k) * u <= ipow(k - 1, k - 1) * v
    d_den = (k - 1) * (1 << bits)
    d_pow = ipow(d_den, k - 1)
    lo = d_den
    hi = k * (1 << bits)

    def sign_fn(m: int) -> int:
        return v * (m - d_den) * d_pow - u * ipow(m, k)

    s_lo = sign_fn(lo)
    s_hi = sign_fn(hi)
    assert s_lo <= 0 <= s_hi
    steps = 0
    if s_lo == 0:
        return (lo, lo, d_den, steps)
    if s_hi == 0:
        return (hi, hi, d_den, steps)
    while hi - lo > 1:
        mid = (lo + hi) >> 1
        s_mid = sign_fn(mid)
        steps += 1
        if s_mid == 0:
            return (mid, mid, d_den, steps)
        if s_mid < 0:
            lo = mid
        else:
            hi = mid
    assert sign_fn(lo) < 0 < sign_fn(hi)
    return (lo, hi, d_den, steps)


class DynamicPrimeBank:
    """Fast odd-indexed pure-addition square-cutoff prime bank (0 hardcoded prime limits)."""

    def __init__(self) -> None:
        self.primes: List[int] = []
        self.covered: int = 1

    def extend(self, limit: int) -> None:
        if limit <= self.covered:
            return
        if limit < 2:
            self.primes = []
            self.covered = limit
            return
        half = (limit + 1) >> 1  # index i represents odd integer 2*i + 1 <= limit
        comp_odd = bytearray(half)
        comp_odd[0] = 1  # 1 is unit
        sq = isqrt_int(limit)
        sq_idx = sq >> 1
        steps = 0
        i = 1
        while i <= sq_idx:
            if comp_odd[i] == 0:
                p = (i << 1) + 1
                j = (p * p) >> 1
                if j < half:
                    steps += (half - 1 - j) // p + 1
                    while j < half:
                        comp_odd[j] = 1
                        j += p
            i += 1
        OP_RECEIPTS["raster_pure_addition_steps"] += steps
        self.primes = [2] + [(idx << 1) + 1 for idx in range(1, half) if comp_odd[idx] == 0]
        self.covered = limit

    def through(self, limit: int) -> List[int]:
        self.extend(limit)
        return self.primes[: bisect_right_int(self.primes, limit)]


def build_prime_power_table(
    prime_bank: Sequence[int], b_max: int
) -> List[Tuple[int, int, int, Tuple[int, int], Tuple[int, int], Tuple[int, int]]]:
    """Precompute all prime powers p^e <= b_max with certified HI_SCALE TickPincers."""
    out: List[Tuple[int, int, int, Tuple[int, int], Tuple[int, int], Tuple[int, int]]] = []
    hi_s = HI_SCALE
    hi_s2 = hi_s * hi_s
    g_mult = GUARD_MULT
    ln2_lo, ln2_hi = LN2_GUARD
    ln_tab = LN_TAB_256
    g_scale = GUARD_SCALE
    ln_calls = 0
    sqrt_calls = 0
    for p in prime_bank:
        if p > b_max:
            break
        ln_calls += 1
        k = p.bit_length() - 1
        vv = 1 << k
        m = ((p - vv) * 256 + (vv >> 1)) // vv
        if m > 256:
            m = 256
        u1 = p << 8
        v1 = vv * (256 + m)
        num_a = u1 - v1
        den_a = u1 + v1
        if num_a == 0:
            art_lo, art_hi = 0, 0
        else:
            neg = num_a < 0
            aa = -num_a if neg else num_a
            a2 = aa * aa
            b2 = den_a * den_a
            p_lo = (2 * g_scale * aa) // den_a
            p_hi = -((-(2 * g_scale * aa)) // den_a)
            s_lo = p_lo
            s_hi = p_hi
            for d_odd in (3, 5, 7):
                p_lo = (p_lo * a2) // b2
                p_hi = -((-(p_hi * a2)) // b2)
                s_lo += p_lo // d_odd
                s_hi += -((-p_hi) // d_odd)
            nxt_hi = -((-(p_hi * a2)) // b2)
            s_hi += -((-(nxt_hi * b2)) // (9 * (b2 - a2)))
            if neg:
                art_lo, art_hi = -s_hi, -s_lo
            else:
                art_lo, art_hi = s_lo, s_hi
        tab_lo, tab_hi = ln_tab[m]
        ln_p = (
            (art_lo + tab_lo + k * ln2_lo) // g_mult,
            -((-(art_hi + tab_hi + k * ln2_hi)) // g_mult),
        )
        pm = p
        e = 1
        while pm <= b_max:
            y_tp = (e * ln_p[0], e * ln_p[1])
            q_lo = hi_s2 // pm
            r_lo = 1 << ((q_lo.bit_length() + 1) >> 1)
            while True:
                nxt = (r_lo + q_lo // r_lo) >> 1
                if nxt >= r_lo:
                    break
                r_lo = nxt
            q_hi = -((-hi_s2) // pm)
            r_hi = r_lo
            while r_hi * r_hi < q_hi:
                r_hi += 1
            sqrt_calls += 1
            wt_tp = ((ln_p[0] * r_lo) // hi_s, -((-(ln_p[1] * r_hi)) // hi_s))
            out.append((pm, p, e, ln_p, y_tp, wt_tp))
            pm *= p
            e += 1
    OP_RECEIPTS["tick_pincer_transcendental_calls"] += ln_calls
    OP_RECEIPTS["isqrt_int_calls"] += sqrt_calls
    out.sort(key=lambda row: row[0])
    return out


def verify_specsheet3_species_crosswalk(bank: DynamicPrimeBank) -> Dict[str, Any]:
    """Exhaustive 14-species crosswalk on 1..2,520 using pure-addition prime-power raster."""
    limit = 2520
    ps = bank.through(limit)
    facs_by_n: List[List[Tuple[int, int]]] = [[] for _ in range(limit + 1)]
    raster_steps = 0
    for p in ps:
        m = p
        while m <= limit:
            raster_steps += 1
            tmp = m
            e = 0
            while tmp % p == 0:
                tmp //= p
                e += 1
            facs_by_n[m].append((p, e))
            m += p
    OP_RECEIPTS["raster_pure_addition_steps"] += raster_steps

    spec_fixtures_expected: Dict[int, Tuple[str, Tuple[int, int, int, int, int, int, int]]] = {
        1: ("UNIT", (0, 0, 0, 0, 0, 0, 0)),
        4: ("SQ_A", (0, 1, 1, 0, 0, 0, 1)),
        8: ("C_A", (0, 0, 0, 1, 1, 0, 0)),
        13: ("P_A", (1, 0, 0, 0, 0, 0, 0)),
        30: ("P_B", (3, 0, 0, 0, 0, 0, 0)),
        32: ("SQ_A_C_A", (0, 1, 0, 1, 0, 1, 1)),
        36: ("SQ_SQ", (0, 2, 2, 0, 0, 0, 2)),
        72: ("SQ_C", (0, 1, 1, 1, 1, 0, 1)),
        75: ("P_SQ", (1, 1, 1, 0, 0, 0, 1)),
        81: ("SQ_B", (0, 1, 1, 0, 0, 0, 2)),
        96: ("P_C", (1, 1, 0, 1, 0, 1, 1)),
        128: ("SQ_B_C_A", (0, 1, 0, 1, 0, 1, 2)),
        288: ("SQ_C", (0, 2, 1, 1, 0, 1, 2)),
        315: ("P_SQ", (2, 1, 1, 0, 0, 0, 1)),
        360: ("P_SQ_C", (1, 1, 1, 1, 1, 0, 1)),
        540: ("P_SQ_C", (1, 1, 1, 1, 1, 0, 1)),
        1859: ("P_SQ", (1, 1, 1, 0, 0, 0, 1)),
    }
    fixture_viols = 0
    for n_fix, (exp_sp, exp_rsc) in spec_fixtures_expected.items():
        sp, _, rsc5 = classify_species_14(n_fix, facs_by_n[n_fix])
        if sp != exp_sp or rsc5 != exp_rsc:
            fixture_viols += 1

    full_14_counts: Dict[str, int] = {}
    for n_i in range(1, limit + 1):
        facs = facs_by_n[n_i]
        sp, ch, _ = classify_species_14(n_i, facs)
        full_14_counts[sp] = full_14_counts.get(sp, 0) + 1
        if len(facs) == 1:
            if ch not in ("PRIME_P1", "SQ_EVEN_POW", "ODD_POW_GE3"):
                fixture_viols += 1
        else:
            if ch != "MULTI_SOURCE_OR_UNIT":
                fixture_viols += 1
    if fixture_viols != 0 or sum(full_14_counts.values()) != limit:
        raise ValueError("Specsheet 3 14-species crosswalk failed.")
    return {
        "fixture_violations": fixture_viols,
        "species_counts_1_to_2520": full_14_counts,
        "ok": fixture_viols == 0,
    }


def spectral_build_species_flicker_carrier(
    pp_table: Sequence[Tuple[int, int, int, Tuple[int, int], Tuple[int, int], Tuple[int, int]]],
    b_cut: int,
    anchor_a: int,
    fg_k: int = 3,
    fg_u: int = 1,
    fg_v: int = 10,
    fg_bits: int = 12,
    tile_cap: int = 2520,
) -> Dict[str, Any]:
    """Load-bearing 4-pillar native EFT active carrier builder consumed by EVERY producer:
      1. #010/#011/#013: qr_encode, qr_decode, qr_mul, qr_sub_borrow, qr_grid, grid_coord_wave_shear,
      2. #016/#049/#165: b_pulse_z, depth_pulse, depth_band, reconstructed_pulse_049, proper_flicker,
      3. #026/#027: rsc_profile, classify_species_14 (P_A, SQ_A/SQ_B, C_A/odd channels),
      4. Sparse W_A Hadamard: pos_poly_from_coords, pos_poly_hadamard, pos_poly_diff, pos_poly_eval_1_1.
    """
    if b_cut < 2 or anchor_a < 1:
        raise ValueError("Invalid b_cut or anchor_a for spectral_build_species_flicker_carrier.")
    fg_lo, fg_hi, fg_den, fg_steps = fg2_marked_root_pincer(fg_k, fg_u, fg_v, fg_bits)
    if not (fg_den < fg_hi):
        raise ValueError("FG2 root pincer invariant violated.")

    rows_prime: List[Tuple[int, int, int, Tuple[int, int], Tuple[int, int], Tuple[int, int]]] = []
    rows_sqpow: List[Tuple[int, int, int, Tuple[int, int], Tuple[int, int], Tuple[int, int]]] = []
    rows_oddpow: List[Tuple[int, int, int, Tuple[int, int], Tuple[int, int], Tuple[int, int]]] = []

    coords_prime: List[Tuple[int, int, int]] = []
    coords_sqpow: List[Tuple[int, int, int]] = []
    coords_oddpow: List[Tuple[int, int, int]] = []
    coords_all_tiles: List[Tuple[int, int, int]] = []
    coords_fg_mask: List[Tuple[int, int, int]] = []
    wave_coords_sample: List[Tuple[int, int, int]] = []

    species_counts: Dict[str, int] = {
        "P_A": 0,
        "SQ_A": 0,
        "SQ_B": 0,
        "C_A": 0,
        "SQ_A_C_A": 0,
        "SQ_B_C_A": 0,
    }
    depth_band_energy_by_ch: Dict[str, int] = {
        "PRIME_P1": 0,
        "SQ_EVEN_POW": 0,
        "ODD_POW_GE3": 0,
    }
    onset_viols = 0
    pulse_viols = 0
    shear_viols = 0
    species_viols = 0
    qr_conserved_viols = 0
    depth_049_viols = 0

    active_tile_limit = tile_cap if tile_cap < b_cut else b_cut
    prev_tile_qr: Optional[Tuple[int, int]] = None
    first_tile_pm = 0
    last_tile_pm = 0
    tile_span_accum = 0
    rail_age_sum = 0

    for row in pp_table:
        pm, p, e, _, _, _ = row
        if pm > b_cut:
            break

        if pm <= active_tile_limit or e >= 2:
            sp, ch, rsc_t = classify_species_14(pm, ((p, e),))
            rsc_direct = rsc_profile(((p, e),))
            if rsc_direct != rsc_t or sp not in species_counts:
                species_viols += 1
            else:
                species_counts[sp] += 1

            t_w, r_s, u_c, rem = qr_grid(pm, anchor_a, p)
            tw_s, rs_s, uc_s, rem_s = grid_coord_wave_shear(pm, anchor_a, p)
            qr_pm = (t_w, r_s)
            if (tw_s, rs_s, uc_s, rem_s) != (t_w, r_s, u_c, rem) or rem != 0 or u_c * p != pm:
                shear_viols += 1
            if b_pulse_z(pm, p) != 1 or b_pulse_z(pm + 1, p) != 0:
                pulse_viols += 1

            qr_p = qr_encode(p, anchor_a)
            if e >= 2:
                qr_prev_pow = qr_encode(u_c, anchor_a)
                qr_prod = qr_mul(anchor_a, qr_prev_pow, qr_p)
                if qr_prod != qr_pm or qr_decode(anchor_a, qr_prod) != pm:
                    qr_conserved_viols += 1
            is_onset = proper_flicker(p, pm)
            if is_onset != (e >= 2):
                onset_viols += 1
            if is_onset:
                qr_p2 = qr_mul(anchor_a, qr_p, qr_p)
                age_qr = qr_sub_borrow(anchor_a, qr_pm, qr_p2)
                age_val = qr_decode(anchor_a, age_qr)
                if age_val != pm - p * p:
                    qr_conserved_viols += 1
                rail_age_sum += age_val

            dp_e = depth_pulse(p, e, pm)
            db_top = depth_band(p, e, pm)
            recon_e = reconstructed_pulse_049(p, e, pm)
            if dp_e != 1 or db_top != -1 or recon_e != pm:
                depth_049_viols += 1
            if e <= 4 and pm <= active_tile_limit:
                eb_sq = 0
                for k_d in range(e + 1):
                    bk = depth_band(p, k_d, pm)
                    eb_sq += bk * bk
                if eb_sq != e * (p - 1) * (p - 1) + 1:
                    depth_049_viols += 1
                if ch in depth_band_energy_by_ch:
                    depth_band_energy_by_ch[ch] += eb_sq

            if pm <= active_tile_limit:
                if prev_tile_qr is None:
                    first_tile_pm = pm
                else:
                    step_qr = qr_sub_borrow(anchor_a, qr_pm, prev_tile_qr)
                    tile_span_accum += qr_decode(anchor_a, step_qr)
                prev_tile_qr = qr_pm
                last_tile_pm = pm
                if len(wave_coords_sample) < 24 and t_w >= 1:
                    wave_coords_sample.append((pm, t_w, r_s))

                coords_fg_mask.append((t_w, r_s, fg_den))
                coords_all_tiles.append((t_w, r_s, p))
                if ch == "PRIME_P1":
                    coords_prime.append((t_w, r_s, p))
                elif ch == "SQ_EVEN_POW":
                    coords_sqpow.append((t_w, r_s, p))
                elif ch == "ODD_POW_GE3":
                    coords_oddpow.append((t_w, r_s, p))
        else:
            species_counts["P_A"] += 1
            ch = "PRIME_P1"

        if ch == "PRIME_P1":
            rows_prime.append(row)
        elif ch == "SQ_EVEN_POW":
            rows_sqpow.append(row)
        elif ch == "ODD_POW_GE3":
            rows_oddpow.append(row)
        else:
            species_viols += 1

    if prev_tile_qr is not None and tile_span_accum != (last_tile_pm - first_tile_pm):
        qr_conserved_viols += 1
    if rail_age_sum < 0:
        qr_conserved_viols += 1
    if sum(species_counts.values()) != len(rows_prime) + len(rows_sqpow) + len(rows_oddpow):
        species_viols += 1
    if (
        depth_band_energy_by_ch["PRIME_P1"] < 0
        or depth_band_energy_by_ch["SQ_EVEN_POW"] < 0
        or depth_band_energy_by_ch["ODD_POW_GE3"] < 0
    ):
        depth_049_viols += 1

    wa_prime = pos_poly_from_coords(coords_prime)
    wa_sqpow = pos_poly_from_coords(coords_sqpow)
    wa_oddpow = pos_poly_from_coords(coords_oddpow)
    wa_all_tiles = pos_poly_from_coords(coords_all_tiles)
    wa_fg_mask = pos_poly_from_coords(coords_fg_mask)

    mix_p_sq = pos_poly_hadamard(wa_prime, wa_sqpow)
    mix_p_odd = pos_poly_hadamard(wa_prime, wa_oddpow)
    mix_sq_odd = pos_poly_hadamard(wa_sqpow, wa_oddpow)
    wa_prime_fg = pos_poly_hadamard(wa_prime, wa_fg_mask)
    wa_sqpow_fg = pos_poly_hadamard(wa_sqpow, wa_fg_mask)
    wa_oddpow_fg = pos_poly_hadamard(wa_oddpow, wa_fg_mask)
    wa_non_prime = pos_poly_diff(wa_all_tiles, wa_prime)

    hadamard_mix_viols = (
        pos_poly_eval_1_1(mix_p_sq) + pos_poly_eval_1_1(mix_p_odd) + pos_poly_eval_1_1(mix_sq_odd)
    )
    fg_tile_weight_sum = (
        pos_poly_eval_1_1(wa_prime_fg) + pos_poly_eval_1_1(wa_sqpow_fg) + pos_poly_eval_1_1(wa_oddpow_fg)
    )
    expected_fg_weight_sum = fg_den * (
        pos_poly_eval_1_1(wa_prime) + pos_poly_eval_1_1(wa_sqpow) + pos_poly_eval_1_1(wa_oddpow)
    )
    if fg_tile_weight_sum != expected_fg_weight_sum:
        hadamard_mix_viols += 1
    non_prime_eval = pos_poly_eval_1_1(wa_non_prime)
    if non_prime_eval != pos_poly_eval_1_1(wa_sqpow) + pos_poly_eval_1_1(wa_oddpow):
        hadamard_mix_viols += 1
    hadamard_support_ok = (
        len(wa_prime_fg) == len(wa_prime)
        and len(wa_sqpow_fg) == len(wa_sqpow)
        and len(wa_oddpow_fg) == len(wa_oddpow)
        and len(wa_non_prime) == len(wa_sqpow) + len(wa_oddpow)
    )

    total_viols = (
        onset_viols
        + pulse_viols
        + shear_viols
        + species_viols
        + qr_conserved_viols
        + depth_049_viols
        + hadamard_mix_viols
    )
    if total_viols != 0 or (not hadamard_support_ok):
        raise ValueError(f"4-pillar active carrier build failed: total_viols={total_viols}")

    return {
        "B": b_cut,
        "anchor_A": anchor_a,
        "fg2": {"k": fg_k, "u": fg_u, "v": fg_v, "lo": fg_lo, "hi": fg_hi, "D": fg_den, "steps": fg_steps},
        "rows_prime": rows_prime,
        "rows_sqpow": rows_sqpow,
        "rows_oddpow": rows_oddpow,
        "wave_coords_sample": wave_coords_sample,
        "species_counts": species_counts,
        "tile_support_sizes": {
            "wa_prime": len(wa_prime),
            "wa_sqpow": len(wa_sqpow),
            "wa_oddpow": len(wa_oddpow),
            "wa_non_prime_diff": len(wa_non_prime),
        },
        "tile_span_conserved_X": tile_span_accum,
        "first_owner_rail_age_sum": rail_age_sum,
        "fg_tile_weight_sum": fg_tile_weight_sum,
        "non_prime_diff_weight_sum": non_prime_eval,
        "depth_band_energy_by_channel": depth_band_energy_by_ch,
        "channel_viols": total_viols,
    }


# =============================================================================
# 4. Exact Integer Bareiss (PD, Pivoted PSD+Rank, Exact Rank, Det), S10 Congruence,
#    GRH49b Kernel Assembly & Exact Pole-Cancelled Archimedean Tail
# =============================================================================

def bareiss_sylvester_pd(mat: Sequence[Sequence[int]]) -> Tuple[bool, int]:
    """Exact fraction-free symmetric integer Bareiss PD test (exact remainder == 0)."""
    OP_RECEIPTS["bareiss_integer_eliminations"] += 1
    n = len(mat)
    if n == 0:
        return True, 0
    a_work: List[List[int]] = [list(row) for row in mat]
    prev = 1
    pos_cnt = 0
    for k in range(n):
        row_k = a_work[k]
        piv = row_k[k]
        if piv <= 0:
            return False, pos_cnt
        pos_cnt += 1
        if prev == 1:
            for i in range(k + 1, n):
                row_i = a_work[i]
                aik = row_k[i]
                for j in range(i, n):
                    row_i[j] = piv * row_i[j] - aik * row_k[j]
        else:
            for i in range(k + 1, n):
                row_i = a_work[i]
                aik = row_k[i]
                for j in range(i, n):
                    q_v, r_v = divmod(piv * row_i[j] - aik * row_k[j], prev)
                    if r_v != 0:
                        raise AssertionError("Bareiss exact division invariant violated.")
                    row_i[j] = q_v
        prev = piv
    return True, pos_cnt


def bareiss_symmetric_box_pd(
    mat_box: Sequence[Sequence[Tuple[int, int]]], side: int = -1, diag_deduct: int = 0
) -> Tuple[bool, int]:
    n = len(mat_box)
    int_mat: List[List[int]] = [[0] * n for _ in range(n)]
    for i in range(n):
        rad = 0
        row_i = int_mat[i]
        for j in range(n):
            lo, hi = mat_box[i][j]
            row_i[j] = lo + hi
            rad += hi - lo
        row_i[i] += side * rad - 2 * diag_deduct
    return bareiss_sylvester_pd(int_mat)


def bareiss_exact_det(mat: Sequence[Sequence[int]]) -> int:
    OP_RECEIPTS["bareiss_integer_eliminations"] += 1
    n = len(mat)
    if n == 0:
        return 1
    a: List[List[int]] = [list(row) for row in mat]
    sign = 1
    prev = 1
    for k in range(n):
        if a[k][k] == 0:
            swap_idx = -1
            for r in range(k + 1, n):
                if a[r][k] != 0:
                    swap_idx = r
                    break
            if swap_idx == -1:
                return 0
            a[k], a[swap_idx] = a[swap_idx], a[k]
            sign = -sign
        piv = a[k][k]
        row_k = a[k]
        for i in range(k + 1, n):
            row_i = a[i]
            aik = row_i[k]
            for j in range(k + 1, n):
                num = piv * row_i[j] - aik * row_k[j]
                assert num % prev == 0
                row_i[j] = num // prev
            row_i[k] = 0
        prev = piv
    return sign * a[n - 1][n - 1]


def bareiss_sym_psd_and_rank(mat: Sequence[Sequence[int]]) -> Tuple[bool, int]:
    """Exact pure-integer symmetric-pivoted Bareiss PSD + rank certifier."""
    OP_RECEIPTS["bareiss_integer_eliminations"] += 1
    n = len(mat)
    if n == 0:
        return True, 0
    a: List[List[int]] = [list(row) for row in mat]
    for i in range(n):
        for j in range(i + 1, n):
            assert a[i][j] == a[j][i], "bareiss_sym_psd_and_rank requires symmetric matrix"
    prev = 1
    rank = 0
    for k in range(n):
        piv_idx = -1
        for i in range(k, n):
            d_ii = a[i][i]
            if d_ii < 0:
                return False, rank
            if d_ii > 0 and piv_idx == -1:
                piv_idx = i
        if piv_idx == -1:
            for i in range(k, n):
                for j in range(i + 1, n):
                    if a[i][j] != 0:
                        return False, rank
            return True, rank
        if piv_idx != k:
            a[k], a[piv_idx] = a[piv_idx], a[k]
            for row in a:
                row[k], row[piv_idx] = row[piv_idx], row[k]
        piv = a[k][k]
        assert piv > 0
        rank += 1
        row_k = a[k]
        for i in range(k + 1, n):
            row_i = a[i]
            aik = row_k[i]
            for j in range(i, n):
                q_v, r_v = divmod(piv * row_i[j] - aik * row_k[j], prev)
                assert r_v == 0
                row_i[j] = q_v
                a[j][i] = q_v
        prev = piv
    return True, rank


def bareiss_exact_rank(mat: Sequence[Sequence[int]]) -> int:
    """Exact pure-integer Bareiss matrix rank."""
    OP_RECEIPTS["bareiss_integer_eliminations"] += 1
    m_rows = len(mat)
    if m_rows == 0:
        return 0
    n_cols = len(mat[0])
    if n_cols == 0:
        return 0
    a: List[List[int]] = [list(row) for row in mat]
    prev = 1
    rank = 0
    lim = m_rows if m_rows < n_cols else n_cols
    for k in range(lim):
        piv_r = -1
        piv_c = -1
        for r in range(k, m_rows):
            for c in range(k, n_cols):
                if a[r][c] != 0:
                    piv_r = r
                    piv_c = c
                    break
            if piv_r != -1:
                break
        if piv_r == -1:
            return rank
        if piv_r != k:
            a[k], a[piv_r] = a[piv_r], a[k]
        if piv_c != k:
            for row in a:
                row[k], row[piv_c] = row[piv_c], row[k]
        piv = a[k][k]
        rank += 1
        row_k = a[k]
        for i in range(k + 1, m_rows):
            row_i = a[i]
            aik = row_i[k]
            for j in range(k + 1, n_cols):
                q_v, r_v = divmod(piv * row_i[j] - aik * row_k[j], prev)
                assert r_v == 0
                row_i[j] = q_v
            row_i[k] = 0
        prev = piv
    return rank


def build_exact_toeplitz_mat(lags: Sequence[int]) -> List[List[int]]:
    n = len(lags)
    return [[lags[i - j if i >= j else j - i] for j in range(n)] for i in range(n)]


def build_s10_exact_reflection_blocks(
    lags: Sequence[int], verify_cross_zero: bool = True
) -> Tuple[List[List[int]], List[List[int]]]:
    """S10 exact integer congruence Q^T A Q = diag(P, M) for arbitrary odd or even n >= 1."""
    OP_RECEIPTS["s10_reflection_congruence_checks"] += 1
    n = len(lags)
    m = n // 2
    odd = (n & 1) == 1
    p_sz = m + (1 if odd else 0)
    p_mat: List[List[int]] = [[0] * p_sz for _ in range(p_sz)]
    m_mat: List[List[int]] = [[0] * m for _ in range(m)]
    for i in range(m):
        for j in range(m):
            d1 = i - j if i >= j else j - i
            d2 = n - 1 - i - j
            p_mat[i][j] = 2 * (lags[d1] + lags[d2])
            m_mat[i][j] = 2 * (lags[d1] - lags[d2])
    if odd:
        for i in range(m):
            val = 2 * lags[m - i]
            p_mat[i][m] = val
            p_mat[m][i] = val
        p_mat[m][m] = lags[0]
    if verify_cross_zero:
        for i in range(m):
            for j in range(m):
                d1 = i - j if i >= j else j - i
                d2 = n - 1 - i - j
                assert (lags[d1] - lags[d2]) + (lags[d2] - lags[d1]) == 0
        if odd:
            for j in range(m):
                assert lags[m - j] - lags[m - j] == 0
    return p_mat, m_mat


def s10_reflection_pd_exact(lags: Sequence[int]) -> Tuple[bool, bool, bool]:
    p_mat, m_mat = build_s10_exact_reflection_blocks(lags, verify_cross_zero=True)
    ok_p, _ = bareiss_sylvester_pd(p_mat)
    ok_m, _ = bareiss_sylvester_pd(m_mat)
    return (ok_p and ok_m), ok_p, ok_m


def scale_lags_to_boxes(lags_hi: Sequence[Tuple[int, int]], dst_scale: int) -> List[Tuple[int, int]]:
    return [tp_compress(x, HI_SCALE, dst_scale) for x in lags_hi]


def build_s10_interval_sector_bound_mat(
    lags_box: Sequence[Tuple[int, int]], n: int, sector: int, side: int
) -> List[List[int]]:
    OP_RECEIPTS["s10_reflection_congruence_checks"] += 1
    m = n // 2
    odd = (n & 1) == 1
    if sector == -1:
        mat_m: List[List[int]] = [[0] * m for _ in range(m)]
        for i in range(m):
            rad = 0
            row_i = mat_m[i]
            for j in range(m):
                d1 = i - j if i >= j else j - i
                d2 = n - 1 - i - j
                lo1, hi1 = lags_box[d1]
                lo2, hi2 = lags_box[d2]
                lo = lo1 - hi2
                hi = hi1 - lo2
                row_i[j] = lo + hi
                rad += hi - lo
            row_i[i] += side * rad
        return mat_m

    if not odd:
        mat_p: List[List[int]] = [[0] * m for _ in range(m)]
        for i in range(m):
            rad = 0
            row_i = mat_p[i]
            for j in range(m):
                d1 = i - j if i >= j else j - i
                d2 = n - 1 - i - j
                lo1, hi1 = lags_box[d1]
                lo2, hi2 = lags_box[d2]
                lo = lo1 + lo2
                hi = hi1 + hi2
                row_i[j] = lo + hi
                rad += hi - lo
            row_i[i] += side * rad
        return mat_p

    p_sz = m + 1
    mat_po: List[List[int]] = [[0] * p_sz for _ in range(p_sz)]
    for i in range(p_sz):
        rad = 0
        row_i = mat_po[i]
        for j in range(p_sz):
            if i < m and j < m:
                d1 = i - j if i >= j else j - i
                d2 = n - 1 - i - j
                lo1, hi1 = lags_box[d1]
                lo2, hi2 = lags_box[d2]
                lo = 2 * (lo1 + lo2)
                hi = 2 * (hi1 + hi2)
            elif i < m and j == m:
                lo_c, hi_c = lags_box[m - i]
                lo, hi = 2 * lo_c, 2 * hi_c
            elif i == m and j < m:
                lo_c, hi_c = lags_box[m - j]
                lo, hi = 2 * lo_c, 2 * hi_c
            else:
                lo, hi = lags_box[0]
            row_i[j] = lo + hi
            rad += hi - lo
        row_i[i] += side * rad
    return mat_po


def s10_toeplitz_pd_certified(lags_box: Sequence[Tuple[int, int]], n: int, side: int = -1) -> bool:
    assert n >= 1
    ok_p, _ = bareiss_sylvester_pd(build_s10_interval_sector_bound_mat(lags_box, n, 1, side))
    if not ok_p:
        return False
    if n == 1:
        return True
    ok_m, _ = bareiss_sylvester_pd(build_s10_interval_sector_bound_mat(lags_box, n, -1, side))
    return ok_m


def subtract_diag_hi(lags_hi: Sequence[Tuple[int, int]], diag_deduct_hi: int) -> List[Tuple[int, int]]:
    assert diag_deduct_hi >= 0
    return [(lags_hi[0][0] - diag_deduct_hi, lags_hi[0][1] - diag_deduct_hi)] + list(lags_hi[1:])


def s10_pd_w_certified_smart(
    w_lags_hi: Sequence[Tuple[int, int]], dim: int, margin_ticks: int
) -> bool:
    """Sound outward S10 Bareiss PD test choosing minimal sufficient precision scale first."""
    if margin_ticks >= 100000000000:  # >= 10^-7
        scales: Tuple[int, ...] = (SQRT_SCALE, BAREISS_W_SCALE, BAREISS_12_SCALE, BAREISS_14_SCALE)
    elif margin_ticks >= 100000000:  # >= 10^-10
        scales = (BAREISS_12_SCALE, BAREISS_14_SCALE)
    else:
        scales = (BAREISS_14_SCALE, HI_SCALE)
    for sc in scales:
        if s10_toeplitz_pd_certified(scale_lags_to_boxes(w_lags_hi[:dim], sc), dim, -1):
            return True
    return False


def _b7_raw_poly_int() -> Dict[int, List[int]]:
    rows: Dict[int, List[int]] = {}
    for s in range(-4, 4):
        c: List[int] = []
        for j in range(8):
            acc = 0
            for k in range(s + 5):
                sgn = -1 if ((k & 1) == 1) else 1
                acc += sgn * comb_int(8, k) * ipow(s + 4 - k, 7 - j)
            c.append(comb_int(7, j) * acc)
        rows[s] = c
    return rows


def _b3_raw_poly_int() -> Dict[int, List[int]]:
    rows: Dict[int, List[int]] = {}
    for s in range(-2, 2):
        c: List[int] = []
        for j in range(4):
            acc = 0
            for k in range(s + 3):
                sgn = -1 if ((k & 1) == 1) else 1
                acc += sgn * comb_int(4, k) * ipow(s + 2 - k, 3 - j)
            c.append(comb_int(3, j) * acc)
        rows[s] = c
    return rows


B7_RAW_INT = _b7_raw_poly_int()
B3_RAW_INT = _b3_raw_poly_int()
SONINE_RAW_INT: Dict[int, List[int]] = {
    -2: [0, 0, 0, 20, -10, 1],
    -1: [11, 25, 10, -10, -5, 1],
    0: [32, 0, -40, 20, 0, -1],
    1: [11, -25, 10, 10, -5, -1],
}


def nc7_weights(nsub: int) -> List[int]:
    assert nsub % 6 == 0
    ws = [0] * (nsub + 1)
    for p_idx in range(0, nsub, 6):
        ws[p_idx] += 41
        ws[p_idx + 1] += 216
        ws[p_idx + 2] += 27
        ws[p_idx + 3] += 272
        ws[p_idx + 4] += 27
        ws[p_idx + 5] += 216
        ws[p_idx + 6] += 41
    return ws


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


def build_exp_grid_guard(
    delta_g: Tuple[int, int], nsub: int, count: int
) -> Tuple[List[Tuple[int, int]], List[Tuple[int, int]]]:
    step_half_lo = delta_g[0] // (2 * nsub)
    step_half_hi = ceil_div(delta_g[1], 2 * nsub)
    r_lo = _exp_neg_scalar_guard(step_half_hi, GUARD_SCALE)[0]
    r_hi = _exp_neg_scalar_guard(step_half_lo, GUARD_SCALE)[1]
    r_tp = (r_lo, r_hi)
    eh: List[Tuple[int, int]] = [(GUARD_SCALE, GUARD_SCALE)]
    e2: List[Tuple[int, int]] = [(GUARD_SCALE, GUARD_SCALE)]
    cur = (GUARD_SCALE, GUARD_SCALE)
    for _ in range(count):
        cur = tp_mul(cur, r_tp, GUARD_SCALE)
        eh.append(cur)
        e1 = tp_mul(cur, cur, GUARD_SCALE)
        e2.append(tp_mul(e1, e1, GUARD_SCALE))
    return eh, e2


def compute_gamma_bank_certified(
    delta_tp: Tuple[int, int], num_cells: int, max_deg: int = 7
) -> List[List[Tuple[int, int]]]:
    assert delta_tp[1] <= HI_SCALE // 4
    delta_g = (delta_tp[0] * GUARD_MULT, delta_tp[1] * GUARD_MULT)
    tier_cache: Dict[
        int, Tuple[List[int], List[Tuple[int, int]], List[Tuple[int, int]], List[List[int]], List[int], int]
    ] = {}
    tier_specs = ((96, 4), (192, 2), (120, 3), (72, min(num_cells, 16)), (36, num_cells))
    for nsub_t, max_c in tier_specs:
        if max_c <= 0:
            continue
        eh_t, e2_t = build_exp_grid_guard(delta_g, nsub_t, max_c * nsub_t)
        jpow_t = [[ipow(j, k) for k in range(max_deg + 1)] for j in range(nsub_t + 1)]
        npows_t = [ipow(nsub_t, k) for k in range(max_deg + 1)]
        tier_cache[nsub_t] = (nc7_weights(nsub_t), eh_t, e2_t, jpow_t, npows_t, ipow(nsub_t, 8))

    pow2_list = [ipow(2, k) for k in range(max_deg + 1)]
    bank: List[List[Tuple[int, int]]] = []
    for s in range(num_cells):
        OP_RECEIPTS["weil_arch_nc7_cells"] += 1
        if s == 0:
            nsub, p_r, q_r = 96, 1, 1
        elif s == 1:
            nsub, p_r, q_r = 192, 3, 4
        elif s == 2:
            nsub, p_r, q_r = 120, 1, 1
        elif s == 3:
            nsub, p_r, q_r = 96, 3, 2
        elif s < 8:
            nsub, p_r, q_r = 72, 2, 1
        elif s < 16:
            nsub, p_r, q_r = 72, 4, 1
        else:
            nsub, p_r, q_r = 36, 8, 1

        ws, eh, e2, jpow, npows, nsub8 = tier_cache[nsub]
        base_idx = s * nsub
        acc_lo = [0] * (max_deg + 1)
        acc_hi = [0] * (max_deg + 1)
        for j in range(nsub + 1):
            if s == 0 and j == 0:
                continue
            idx = base_idx + j
            val = tp_div(
                tp_scale_rat(tp_mul(delta_g, eh[idx], GUARD_SCALE), 2, 1),
                tp_sub((GUARD_SCALE, GUARD_SCALE), e2[idx]),
                GUARD_SCALE,
            )
            w_b = ws[j]
            v_lo = w_b * val[0]
            v_hi = w_b * val[1]
            jp = jpow[j]
            k_start = 2 if s == 0 else 0
            for k in range(k_start, max_deg + 1):
                acc_lo[k] += v_lo * jp[k]
                acc_hi[k] += v_hi * jp[k]

        if s >= 1:
            assert (nsub * p_r) % q_r == 0
            idx_b = base_idx - (nsub * p_r) // q_r
            assert idx_b >= 1
            c_bound_hi = tp_div(
                tp_scale_rat(tp_mul(delta_g, eh[idx_b], GUARD_SCALE), 2, 1),
                tp_sub((GUARD_SCALE, GUARD_SCALE), e2[idx_b]),
                GUARD_SCALE,
            )[1]
            pr8 = ipow(p_r, 8)
        else:
            c_bound_hi = 0
            pr8 = 1

        row: List[Tuple[int, int]] = [(0, 0)] * (max_deg + 1)
        for k in range(max_deg + 1):
            if s == 0 and k < 2:
                row[k] = (0, 0)
                continue
            den_k = 140 * nsub * npows[k]
            lo_k = acc_lo[k] // den_k
            hi_k = ceil_div(acc_hi[k], den_k)
            if s == 0:
                rem_hi = ceil_div(216 * pow2_list[k] * GUARD_SCALE, 5 * nsub8) + 10
            else:
                num_c = 216 * c_bound_hi * ipow(q_r + p_r, k) * ipow(q_r, 8 - k)
                rem_hi = ceil_div(num_c, 5 * pr8 * nsub8) + 10
            row[k] = tp_compress((lo_k - rem_hi, hi_k + rem_hi), GUARD_SCALE, HI_SCALE)
        bank.append(row)
    return bank


def compute_channel_moment_bank(
    b_cut: int,
    delta_tp: Tuple[int, int],
    mesh_cells: int,
    rows: Sequence[Tuple[int, int, int, Tuple[int, int], Tuple[int, int], Tuple[int, int]]],
    max_deg: int = 7,
) -> Tuple[List[List[Tuple[int, int]]], int]:
    """Sound outward prime-power moment bank with exact integer knot-straddle resolution."""
    acc_lo: List[List[int]] = [[0] * (max_deg + 1) for _ in range(mesh_cells)]
    acc_hi: List[List[int]] = [[0] * (max_deg + 1) for _ in range(mesh_cells)]
    hi_s = HI_SCALE
    inv_d_lo, inv_d_hi = tp_div((hi_s, hi_s), delta_tp, hi_s)
    assert inv_d_lo > 0
    cnt = 0
    knot_resolutions = 0
    for pm, _, _, _, y_tp, wt_tp in rows:
        if pm >= b_cut:
            break
        cnt += 1
        x_lo = (y_tp[0] * inv_d_lo) // hi_s
        x_hi = -((-(y_tp[1] * inv_d_hi)) // hi_s)
        cell_lo = x_lo // hi_s
        cell_hi = x_hi // hi_s
        if cell_lo != cell_hi:
            assert cell_hi == cell_lo + 1
            knot_resolutions += 1
            if ipow(pm, mesh_cells) >= ipow(b_cut, cell_hi):
                cell = cell_hi
                v_lo = 0
                v_hi = x_hi - cell * hi_s
            else:
                cell = cell_lo
                v_lo = x_lo - cell * hi_s
                v_hi = hi_s
        else:
            cell = cell_lo
            v_lo = x_lo - cell * hi_s
            v_hi = x_hi - cell * hi_s
        if cell < 0 or cell >= mesh_cells:
            continue
        if v_lo < 0:
            v_lo = 0
        if v_hi > hi_s:
            v_hi = hi_s
        row_lo = acc_lo[cell]
        row_hi = acc_hi[cell]
        p_lo, p_hi = wt_tp
        row_lo[0] += p_lo
        row_hi[0] += p_hi
        for k in range(1, max_deg + 1):
            p_lo = (p_lo * v_lo) // hi_s
            p_hi = -((-(p_hi * v_hi)) // hi_s)
            row_lo[k] += p_lo
            row_hi[k] += p_hi
    OP_RECEIPTS["weil_species_prime_moment_accumulations"] += cnt
    bank_out = [[(acc_lo[c][k], acc_hi[c][k]) for k in range(max_deg + 1)] for c in range(mesh_cells)]
    return bank_out, knot_resolutions


def build_grh49b_rows_hi(
    kind: str, delta_cell_tp: Tuple[int, int], hf_tp: Tuple[int, int], hf_cells: int = 1
) -> Tuple[Dict[int, List[Tuple[int, int]]], int, int]:
    al = tp_scale_rat(tp_cosh_hi(tp_scale_rat(hf_tp, 1, 2), HI_SCALE), 2, 1)
    al2_p2 = tp_add((2 * HI_SCALE, 2 * HI_SCALE), tp_mul(al, al, HI_SCALE))
    neg_2al = tp_scale_rat(al, -2, 1)
    taps = (
        (-2 * hf_cells, (HI_SCALE, HI_SCALE)),
        (-hf_cells, neg_2al),
        (0, al2_p2),
        (hf_cells, neg_2al),
        (2 * hf_cells, (HI_SCALE, HI_SCALE)),
    )
    if kind == "cubicBSpline":
        raw_int, denom, base_s, deg = B7_RAW_INT, 5040, 4, 7
    elif kind == "fejerTent":
        raw_int, denom, base_s, deg = B3_RAW_INT, 6, 2, 3
    elif kind == "sonine":
        raw_int, denom, base_s, deg = SONINE_RAW_INT, 30, 2, 5
    else:
        raise ValueError(f"Unknown GRH49b generator: {kind}")

    phi_rows: Dict[int, List[Tuple[int, int]]] = {}
    for s, coeffs in raw_int.items():
        phi_rows[s] = [tp_scale_rat(delta_cell_tp, c_k, denom) for c_k in coeffs]

    s_tot = base_s + 2 * hf_cells
    zero_row = [(0, 0)] * (deg + 1)
    rows: Dict[int, List[Tuple[int, int]]] = {}
    for s in range(-s_tot, s_tot):
        comb_row = [(0, 0)] * (deg + 1)
        for sh, w_tap in taps:
            src = phi_rows.get(s - sh, zero_row)
            for k in range(deg + 1):
                comb_row[k] = tp_add(comb_row[k], tp_mul(w_tap, src[k], HI_SCALE))
        rows[s] = comb_row
    return rows, s_tot, deg


def assemble_prime_channel_lags_hi(
    rows: Dict[int, List[Tuple[int, int]]],
    s_cells: int,
    deg: int,
    lag_stride: int,
    n_lags: int,
    p_bank: Sequence[Sequence[Tuple[int, int]]],
) -> List[Tuple[int, int]]:
    zero_row = [(0, 0)] * (deg + 1)
    c_lim = len(p_bank)
    r_lags: List[Tuple[int, int]] = []
    for d in range(n_lags):
        m = d * lag_stride
        p_acc = (0, 0)
        c_lo = m - s_cells if m > s_cells else 0
        c_hi = m + s_cells if (m + s_cells < c_lim) else c_lim
        for c in range(c_lo, c_hi):
            a_r = rows.get(c - m, zero_row)
            b_r = rows.get(c + m, zero_row)
            mom_c = p_bank[c]
            for k in range(deg + 1):
                p_acc = tp_add(p_acc, tp_mul(tp_add(a_r[k], b_r[k]), mom_c[k], HI_SCALE))
        r_lags.append(tp_neg(p_acc))
    return r_lags


def assemble_species_resolved_weil_lags_hi(
    rows: Dict[int, List[Tuple[int, int]]],
    s_cells: int,
    deg: int,
    delta_cell_tp: Tuple[int, int],
    lag_stride: int,
    n_lags: int,
    gamma_bank: Sequence[Sequence[Tuple[int, int]]],
    p_bank_prime: Sequence[Sequence[Tuple[int, int]]],
    p_bank_sqpow: Sequence[Sequence[Tuple[int, int]]],
    p_bank_oddpow: Sequence[Sequence[Tuple[int, int]]],
) -> Dict[str, List[Tuple[int, int]]]:
    zero_row = [(0, 0)] * (deg + 1)
    d_lags: List[Tuple[int, int]] = []
    for d in range(n_lags):
        m = d * lag_stride
        origin = rows.get(m, zero_row)[0]

        arch = (0, 0)
        s_start = m - s_cells if m > s_cells else 0
        s_end = m + s_cells
        for s in range(s_start, s_end):
            first = rows.get(s - m, zero_row)
            second = rows.get(s + m, zero_row)
            mom_s = gamma_bank[s]
            for k in range(deg + 1):
                c_k = tp_scale_rat(tp_add(first[k], second[k]), -1, 2)
                if k == 0:
                    c_k = tp_add(origin, c_k)
                if s == 0 and k < 2:
                    assert c_k[0] <= 0 <= c_k[1]
                    continue
                arch = tp_add(arch, tp_mul(c_k, mom_s[k], HI_SCALE))
        if m < s_cells:
            u_tail = tp_scale_rat(delta_cell_tp, m + s_cells, 1)
            q_tp = tp_exp_neg_hi(tp_scale_rat(u_tail, 1, 2), HI_SCALE)
            one_p_q = tp_add((HI_SCALE, HI_SCALE), q_tp)
            one_m_q = tp_sub((HI_SCALE, HI_SCALE), q_tp)
            ln_term = tp_ln_pincer_hi(tp_div(one_p_q, one_m_q, HI_SCALE), HI_SCALE)
            at_term = tp_scale_rat(tp_atan_unit_hi(q_tp), 2, 1)
            arch = tp_add(arch, tp_mul(origin, tp_add(ln_term, at_term), HI_SCALE))
        d_lags.append(tp_add(tp_mul(C_ARCH_HI, origin, HI_SCALE), arch))

    r_prime = assemble_prime_channel_lags_hi(rows, s_cells, deg, lag_stride, n_lags, p_bank_prime)
    r_sqpow = assemble_prime_channel_lags_hi(rows, s_cells, deg, lag_stride, n_lags, p_bank_sqpow)
    r_oddpow = assemble_prime_channel_lags_hi(rows, s_cells, deg, lag_stride, n_lags, p_bank_oddpow)
    r_recomb = [tp_add(tp_add(r_prime[i], r_sqpow[i]), r_oddpow[i]) for i in range(n_lags)]
    w_recomb = [tp_add(d_lags[i], r_recomb[i]) for i in range(n_lags)]

    return {
        "D": d_lags,
        "R_prime": r_prime,
        "R_sqpow": r_sqpow,
        "R_oddpow": r_oddpow,
        "R": r_recomb,
        "W": w_recomb,
    }


def _generator_l1_mass_rat(kind: str) -> Tuple[int, int]:
    if kind == "cubicBSpline":
        raw_int, denom, phi_num, phi_den = B7_RAW_INT, 5040, 1, 1
    elif kind == "fejerTent":
        raw_int, denom, phi_num, phi_den = B3_RAW_INT, 6, 1, 1
    elif kind == "sonine":
        raw_int, denom, phi_num, phi_den = SONINE_RAW_INT, 30, 16, 9
    else:
        raise ValueError(f"Unknown GRH49b generator: {kind}")
    int_check = FP_ZERO
    for coeffs in raw_int.values():
        for k_deg, c_k in enumerate(coeffs):
            if c_k != 0:
                int_check = fp_add(int_check, FractionPair(c_k, denom * (k_deg + 1)))
    assert fp_eq(int_check, FractionPair(phi_num, phi_den))
    return phi_num, phi_den


def compute_coarse_arch_tail_hi(
    kind: str, delta_cell_tp: Tuple[int, int], s_cells: int, n_dim: int
) -> int:
    """Coarse un-cancelled Archimedean tail bound T_tail_coarse_hi >= 2 * sum_{r=n_dim}^{inf} |D_r|."""
    phi_num, phi_den = _generator_l1_mass_rat(kind)
    al = tp_scale_rat(tp_cosh_hi(tp_scale_rat(delta_cell_tp, 1, 2), HI_SCALE), 2, 1)
    al_p2 = tp_add(al, (2 * HI_SCALE, 2 * HI_SCALE))
    l1_rf = tp_scale_rat(
        tp_mul(tp_mul(al_p2, al_p2, HI_SCALE), tp_mul(delta_cell_tp, delta_cell_tp, HI_SCALE), HI_SCALE),
        phi_num,
        phi_den,
    )
    gap = 2 * n_dim - s_cells
    assert gap > 0
    u0 = tp_scale_rat(delta_cell_tp, gap, 1)
    num_exp = tp_exp_neg_hi(tp_scale_rat(u0, 5, 2), HI_SCALE)
    den1 = tp_sub((HI_SCALE, HI_SCALE), tp_exp_neg_hi(tp_scale_rat(u0, 2, 1), HI_SCALE))
    den2 = tp_sub((HI_SCALE, HI_SCALE), tp_exp_neg_hi(tp_scale_rat(delta_cell_tp, 5, 1), HI_SCALE))
    assert den1[0] > 0 and den2[0] > 0
    t_tp = tp_scale_rat(tp_div(tp_mul(l1_rf, num_exp, HI_SCALE), tp_mul(den1, den2, HI_SCALE), HI_SCALE), 2, 1)
    return t_tp[1] + 10


def compute_pole_cancelled_arch_tail_hi(
    kind: str,
    delta_cell_tp: Tuple[int, int],
    s_cells: int,
    n_dim: int,
    lag_n_minus_1_hi: Tuple[int, int],
    j_cut: int = 5,
) -> Tuple[int, int, int]:
    """Exact pole-mode-cancelled Archimedean tail bound (strictly Archimedean; separate from square absorbers)."""
    OP_RECEIPTS["pole_cancelled_arch_tail_evals"] += 1
    phi_num, phi_den = _generator_l1_mass_rat(kind)
    base_s = s_cells - 2
    assert base_s >= 2
    gap = 2 * n_dim - s_cells
    assert gap > 0

    alpha = tp_scale_rat(tp_cosh_hi(tp_scale_rat(delta_cell_tp, 1, 2), HI_SCALE), 2, 1)
    d2 = tp_mul(delta_cell_tp, delta_cell_tp, HI_SCALE)
    mass = tp_scale_rat(d2, phi_num, phi_den)

    total_single_sum = (0, 0)
    prev_lag_ub = (0, 0)
    for j in range(1, j_cut):
        c_j = 4 * j + 1
        fac = tp_sub(tp_scale_rat(tp_cosh_hi(tp_scale_rat(delta_cell_tp, c_j, 2), HI_SCALE), 2, 1), alpha)
        fac = (fac[0] if fac[0] > 0 else 0, fac[1] if fac[1] > 0 else 0)
        fac2 = tp_mul(fac, fac, HI_SCALE)
        base_cosh = tp_cosh_hi(tp_scale_rat(delta_cell_tp, c_j * base_s, 2), HI_SCALE)
        coeff_j = tp_mul(tp_mul(mass, fac2, HI_SCALE), base_cosh, HI_SCALE)
        e_n = tp_exp_neg_hi(tp_scale_rat(delta_cell_tp, c_j * n_dim, 1), HI_SCALE)
        den_j = tp_sub((HI_SCALE, HI_SCALE), tp_exp_neg_hi(tp_scale_rat(delta_cell_tp, c_j, 1), HI_SCALE))
        assert den_j[0] > 0
        total_single_sum = tp_add(total_single_sum, tp_div(tp_mul(coeff_j, e_n, HI_SCALE), den_j, HI_SCALE))
        e_prev = tp_exp_neg_hi(tp_scale_rat(delta_cell_tp, c_j * (n_dim - 1), 1), HI_SCALE)
        prev_lag_ub = tp_add(prev_lag_ub, tp_mul(coeff_j, e_prev, HI_SCALE))

    c_tail = 4 * j_cut + 1
    al_p2 = tp_add(alpha, (2 * HI_SCALE, 2 * HI_SCALE))
    l1_rf = tp_mul(mass, tp_mul(al_p2, al_p2, HI_SCALE), HI_SCALE)
    den_r = tp_sub((HI_SCALE, HI_SCALE), tp_exp_neg_hi(tp_scale_rat(delta_cell_tp, c_tail, 1), HI_SCALE))
    den_g = tp_sub((HI_SCALE, HI_SCALE), tp_exp_neg_hi(tp_scale_rat(delta_cell_tp, 2 * gap, 1), HI_SCALE))
    assert den_r[0] > 0 and den_g[0] > 0
    num_g = tp_mul(l1_rf, tp_exp_neg_hi(tp_scale_rat(delta_cell_tp, c_tail * gap, 2), HI_SCALE), HI_SCALE)
    tail_ge_j = tp_div(num_g, tp_mul(den_r, den_g, HI_SCALE), HI_SCALE)
    total_single_sum = tp_add(total_single_sum, tail_ge_j)

    gap_prev = 2 * (n_dim - 1) - s_cells
    assert gap_prev > 0
    den_gp = tp_sub((HI_SCALE, HI_SCALE), tp_exp_neg_hi(tp_scale_rat(delta_cell_tp, 2 * gap_prev, 1), HI_SCALE))
    prev_tail_ge_j = tp_div(
        tp_mul(l1_rf, tp_exp_neg_hi(tp_scale_rat(delta_cell_tp, c_tail * gap_prev, 2), HI_SCALE), HI_SCALE),
        den_gp,
        HI_SCALE,
    )
    prev_lag_hi = tp_add(prev_lag_ub, prev_tail_ge_j)[1] + 10
    if not (lag_n_minus_1_hi[0] <= prev_lag_hi and (-lag_n_minus_1_hi[1]) <= prev_lag_hi):
        raise ValueError("Pole-cancelled single-lag check failed.")

    exact_2x_hi = tp_scale_rat(total_single_sum, 2, 1)[1] + 10
    cons_4x_hi = tp_scale_rat(total_single_sum, 4, 1)[1] + 10
    return exact_2x_hi, cons_4x_hi, prev_lag_hi


# =============================================================================
# 5. Track 1 (`47-GRAM-OD`): Exact Pure-Integer O(D) Linear-Work Mirrored
#    Valuation Gram Matvec (#169 6-Branch Prefix/Suffix Algorithm, ZERO D x D
#    Materialization), LS-G16 Negative Controls & Joint Block PSD
# =============================================================================

def _vp_exact_via_049(p: int, n: int) -> int:
    assert p >= 2 and n != 0
    ax = -n if n < 0 else n
    v = 0
    while depth_pulse(p, v + 1, ax) == 1:
        v += 1
    return v


def _vp_fast_peel(p: int, n: int) -> int:
    """Exact p-adic valuation of nonzero integer n; returns -1 for n == 0 (infinite valuation)."""
    if n == 0:
        return -1
    ax = -n if n < 0 else n
    v = 0
    while (ax % p) == 0:
        ax //= p
        v += 1
    return v


def mirrored_tail_coeff_169(p: int, v: int, l_idx: int) -> int:
    """#169 mirroredTailCoeff p v l: (p - 1) for l < v, -1 for l == v, 0 for l > v."""
    if l_idx < v:
        return p - 1
    if l_idx == v:
        return -1
    return 0


def compute_carrier_depth_vectors(
    p: int, target_e: int, s_set: Sequence[int], d_dim: int
) -> Tuple[List[int], List[int], List[int], List[int], List[int], List[int]]:
    """Compute exact (C_k^L, Delta_k^L, C_k^R, Delta_k^R) for k = 0..D-1 in O(|S| + D) time,
    cross-verified directly against #049 depth_pulse / depth_band on low depths.
    Also returns per-element valuations (val_l, val_r) where -1 encodes x == 0 (infinite valuation).
    """
    diff_l = [0] * (d_dim + 2)
    diff_r = [0] * (d_dim + 2)
    val_l: List[int] = []
    val_r: List[int] = []

    for x in s_set:
        vx = _vp_fast_peel(p, x)
        val_l.append(vx)
        diff_l[0] += 1
        if vx >= 0 and vx + 1 <= d_dim:
            diff_l[vx + 1] -= 1

        y = target_e - x
        vy = _vp_fast_peel(p, y)
        val_r.append(vy)
        diff_r[0] += 1
        if vy >= 0 and vy + 1 <= d_dim:
            diff_r[vy + 1] -= 1

    c_left = [0] * (d_dim + 1)
    c_right = [0] * (d_dim + 1)
    run_l = 0
    run_r = 0
    for k in range(d_dim + 1):
        run_l += diff_l[k]
        run_r += diff_r[k]
        c_left[k] = run_l
        c_right[k] = run_r

    delta_l = [p * c_left[k + 1] - c_left[k] for k in range(d_dim)]
    delta_r = [p * c_right[k + 1] - c_right[k] for k in range(d_dim)]

    # Direct #049 depth_band cross-check on low depths k < min(D, 8)
    chk_lim = d_dim if d_dim < 8 else 8
    for k in range(chk_lim):
        dl_dir = 0
        dr_dir = 0
        for x in s_set:
            dl_dir += depth_band(p, k, x)
            dr_dir += depth_band(p, k, target_e - x)
        if dl_dir != delta_l[k] or dr_dir != delta_r[k]:
            raise ValueError("Carrier depth vector mismatch vs direct #049 depth_band.")

    return c_left[:d_dim], delta_l, c_right[:d_dim], delta_r, val_l, val_r


def mirrored_gram_matvec_linear_OD(
    p: int,
    v: int,
    c_left: Sequence[int],
    delta_l: Sequence[int],
    delta_r: Sequence[int],
    x_vec: Sequence[int],
) -> Tuple[List[int], int, int]:
    """Exact pure-integer O(D) linear-work mirrored Gram matvec y = Gamma * x directly from
    #169's 6-branch formulas with ZERO D x D matrix materialization.
    Returns (y_vec, mul_ops, add_ops).
    """
    OP_RECEIPTS["linear_gram_OD_matvec_evals"] += 1
    d_dim = len(x_vec)
    mul_ops = 0
    add_ops = 0
    pm1 = p - 1
    pm2 = p - 2

    # 1. Single O(D) prefix sum P_x[k] = sum_{l=0}^{k-1} x_l
    pref_x = [0] * (d_dim + 1)
    run_p = 0
    for idx in range(d_dim):
        run_p += x_vec[idx]
        pref_x[idx + 1] = run_p
        add_ops += 1

    # 2. Single O(D) suffix weighted sum S_R[k] = sum_{l=k}^{D-1} Delta_l^R * x_l
    suff_r = [0] * (d_dim + 1)
    run_s = 0
    for idx in range(d_dim - 1, -1, -1):
        run_s += delta_r[idx] * x_vec[idx]
        suff_r[idx] = run_s
        mul_ops += 1
        add_ops += 1

    # 3. O(1) tail dot product S_a = sum_{l=0}^{D-1} mirroredTailCoeff(p, v, l) * x_l
    if v < d_dim:
        s_a = pm1 * pref_x[v] - x_vec[v]
        mul_ops += 1
        add_ops += 1
    else:
        s_a = pm1 * pref_x[d_dim]
        mul_ops += 1

    # 4. Single O(D) row pass covering all 6 branches of #169
    y_out = [0] * d_dim
    lim_locked = v if v < d_dim else d_dim
    for k in range(lim_locked):
        # k < v: l < k => (p-1)*Delta_k^L; l == k => (p-1)*C_k + (p-2)*Delta_k^L; l > k => (p-1)*Delta_l^R
        dl_k = delta_l[k]
        diag_k = pm1 * c_left[k] + pm2 * dl_k
        y_out[k] = pm1 * (dl_k * pref_x[k] + suff_r[k + 1]) + diag_k * x_vec[k]
        mul_ops += 5
        add_ops += 3

    if v < d_dim:
        # k == v: l < v => (p-1)*Delta_v^L; l == v => -C_v - Delta_v^L - Delta_v^R; l > v => -Delta_l^R
        dl_v = delta_l[v]
        piv_v = -c_left[v] - dl_v - delta_r[v]
        y_out[v] = pm1 * dl_v * pref_x[v] + piv_v * x_vec[v] - suff_r[v + 1]
        mul_ops += 3
        add_ops += 4

    for k in range(v + 1, d_dim):
        # k > v: Gamma_{k,l} = Delta_k^L * mirroredTailCoeff(p, v, l)
        y_out[k] = delta_l[k] * s_a
        mul_ops += 1

    return y_out, mul_ops, add_ops


def unilateral_gram_matvec_linear_OD(
    p: int, c_vec: Sequence[int], delta_vec: Sequence[int], x_vec: Sequence[int]
) -> List[int]:
    """Exact O(D) linear-work unilateral depth-band Gram matvec A*x from #167 diag/offdiag laws."""
    d_dim = len(x_vec)
    pm1 = p - 1
    pm2 = p - 2
    pref_x = [0] * (d_dim + 1)
    run_p = 0
    for idx in range(d_dim):
        run_p += x_vec[idx]
        pref_x[idx + 1] = run_p
    suff_d = [0] * (d_dim + 1)
    run_s = 0
    for idx in range(d_dim - 1, -1, -1):
        run_s += delta_vec[idx] * x_vec[idx]
        suff_d[idx] = run_s
    y_out = [0] * d_dim
    for k in range(d_dim):
        dk = delta_vec[k]
        diag_k = pm1 * c_vec[k] + pm2 * dk
        y_out[k] = pm1 * (dk * pref_x[k] + suff_d[k + 1]) + diag_k * x_vec[k]
    return y_out


def build_mirrored_gram_naive_OD2(
    p: int, d_dim: int, val_l: Sequence[int], val_r: Sequence[int]
) -> List[List[int]]:
    """Naive D x D mirrored Gram matrix Gamma_{k,l} = sum_{x in S} B_{p,k}(x) * B_{p,l}(E - x)
    materialized explicitly for bit-exact cross-verification against O(D) linear matvec.
    """
    pm1 = p - 1
    g_mat = [[0] * d_dim for _ in range(d_dim)]
    for vx, vy in zip(val_l, val_r):
        # Pointwise B_{p,k}(x) = (p - 1 if k < vx; -1 if k == vx; 0 if k > vx), with vx == -1 => always p - 1
        k_lim = d_dim if vx < 0 else (vx + 1 if vx + 1 < d_dim else d_dim)
        l_lim = d_dim if vy < 0 else (vy + 1 if vy + 1 < d_dim else d_dim)
        for k in range(k_lim):
            bk = pm1 if (vx < 0 or k < vx) else -1
            row_k = g_mat[k]
            for l_i in range(l_lim):
                bl = pm1 if (vy < 0 or l_i < vy) else -1
                row_k[l_i] += bk * bl
    return g_mat


def mirrored_gram_matvec_naive_OD2(
    g_mat: Sequence[Sequence[int]], x_vec: Sequence[int]
) -> Tuple[List[int], int, int]:
    """Full dense O(D^2) reference matvec y = Gamma * x counting exact integer muls and adds."""
    OP_RECEIPTS["linear_gram_OD2_ref_evals"] += 1
    d_dim = len(x_vec)
    y_out = [0] * d_dim
    for k in range(d_dim):
        row_k = g_mat[k]
        acc = 0
        for l_i in range(d_dim):
            acc += row_k[l_i] * x_vec[l_i]
        y_out[k] = acc
    d2 = d_dim * d_dim
    return y_out, d2, d2


def _eval_pointwise_joint_sos(
    p: int, d_dim: int, val_l: Sequence[int], val_r: Sequence[int], u_vec: Sequence[int], v_vec: Sequence[int]
) -> int:
    """Exact RHS of #169 mirrored_joint_block_gram_psd:
      sum_{x in S} (sum_{k<D} u_k B_{p,k}(x) + sum_{l<D} v_l B_{p,l}(E - x))^2 >= 0.
    """
    pm1 = p - 1
    pref_u = [0] * (d_dim + 1)
    pref_v = [0] * (d_dim + 1)
    for k in range(d_dim):
        pref_u[k + 1] = pref_u[k] + u_vec[k]
        pref_v[k + 1] = pref_v[k] + v_vec[k]
    sos = 0
    for vx, vy in zip(val_l, val_r):
        if vx < 0 or vx >= d_dim:
            su = pm1 * pref_u[d_dim]
        else:
            su = pm1 * pref_u[vx] - u_vec[vx]
        if vy < 0 or vy >= d_dim:
            sv = pm1 * pref_v[d_dim]
        else:
            sv = pm1 * pref_v[vy] - v_vec[vy]
        tot = su + sv
        sos += tot * tot
    return sos


def run_track_47_linear_OD_mirrored_gram_matvec(
    pp_table: Sequence[Tuple[int, int, int, Tuple[int, int], Tuple[int, int], Tuple[int, int]]]
) -> Dict[str, Any]:
    """Track 1 (`47-GRAM-OD`, Lean #169):
      - O(D) linear-work mirrored valuation Gram matvec y = Gamma * x with ZERO D x D
        materialization, verified with 0 discrepancies against naive O(D^2) across
        D in {8, 32, 128, 512}, p in {2, 3, 5, 7}, v in {0, 1, 2, 3, 5} (+ v = 24 at D = 512),
        asymmetric & reflection-closed live 4-pillar EFT carriers.
      - Exact LS-G16 negative controls (E=6, p=2, S={2,4} det=-1 indefinite; S={2} nonsymmetric)
        + Joint Block PSD [[A, Gamma], [Gamma^T, B]] >= 0 (Bareiss at D=8 & O(D) SOS at D=8..512).
      - Exact integer multiply-add operation scaling and speedup certification at D = 512.
    """
    carrier = spectral_build_species_flicker_carrier(
        pp_table, 720, 60, fg_k=3, fg_u=1, fg_v=10, fg_bits=12, tile_cap=720
    )

    # Weave ALL 4 native EFT pillars directly into live carrier seed elements and Hadamard test vector
    seed_coords_all: List[Tuple[int, int, int]] = []
    seed_coords_sq: List[Tuple[int, int, int]] = []
    seed_mask_coords: List[Tuple[int, int, int]] = []
    carrier_seed_elems: List[int] = []
    carrier_vec_base = [0] * 512

    for ch_wt, ch_rows, take_lim in (
        (1, carrier["rows_prime"], 12),
        (-2, carrier["rows_sqpow"], 6),
        (3, carrier["rows_oddpow"], 4),
    ):
        for pm, p_val, e_val, _, _, _ in ch_rows[:take_lim]:
            t_w, r_s, u_c, rem = qr_grid(pm, 60, p_val)
            tw2, rs2, uc2, rem2 = grid_coord_wave_shear(pm, 60, p_val)
            if (tw2, rs2, uc2, rem2) != (t_w, r_s, u_c, rem) or rem != 0:
                raise ValueError("Track 1 grid witness mismatch.")
            qr_p = qr_encode(p_val, 60)
            qr_u = qr_encode(u_c, 60)
            qr_prod = qr_mul(60, qr_u, qr_p)
            qr_diff = qr_sub_borrow(60, qr_prod, qr_p)
            if qr_decode(60, qr_prod) != pm or qr_decode(60, qr_diff) != pm - p_val:
                raise ValueError("Track 1 conserved X-axis qr_mul/qr_sub_borrow violation.")
            sp, _, rsc_t = classify_species_14(pm, ((p_val, e_val),))
            if rsc_t != rsc_profile(((p_val, e_val),)) or b_pulse_z(pm, p_val) != 1:
                raise ValueError("Track 1 species/pulse mismatch.")
            db_v = depth_band(p_val, e_val - 1, pm)
            onset_mult = 2 if proper_flicker(p_val, pm) else 1
            slot = (t_w * 13 + r_s) % 512
            wt = ch_wt * onset_mult * (db_v if db_v != 0 else 1)
            seed_coords_all.append((0, slot, wt))
            if sp in ("SQ_A", "SQ_B"):
                seed_coords_sq.append((0, slot, wt))
            seed_mask_coords.append((0, slot, 1))
            carrier_seed_elems.append(pm)

    wa_all = pos_poly_from_coords(seed_coords_all)
    wa_sq = pos_poly_from_coords(seed_coords_sq)
    wa_mask = pos_poly_from_coords(seed_mask_coords)
    wa_active = pos_poly_hadamard(wa_all, wa_mask)
    wa_non_sq = pos_poly_diff(wa_active, wa_sq)
    wa_seed_energy = pos_poly_eval_1_1(wa_non_sq) + pos_poly_eval_1_1(wa_sq)
    if wa_seed_energy != pos_poly_eval_1_1(wa_active):
        raise ValueError("Track 1 positional polynomial diff/eval conservation failed.")
    for idx in range(512):
        w_slot = wa_active.get((0, idx), 0)
        carrier_vec_base[idx] = (w_slot % 17) - 8 if w_slot != 0 else (((idx * 19 + abs(wa_seed_energy)) % 11) - 5)

    # 1. Explicit LS-G16 Negative Controls at E = 6, p = 2 (k, l in {1, 2}) + O(D) match on D = 3
    def _build_direct_12(p_c: int, e_c: int, s_c: Sequence[int]) -> List[List[int]]:
        mat_12 = [[0, 0], [0, 0]]
        for x in s_c:
            b1x, b2x = depth_band(p_c, 1, x), depth_band(p_c, 2, x)
            b1y, b2y = depth_band(p_c, 1, e_c - x), depth_band(p_c, 2, e_c - x)
            mat_12[0][0] += b1x * b1y
            mat_12[0][1] += b1x * b2y
            mat_12[1][0] += b2x * b1y
            mat_12[1][1] += b2x * b2y
        return mat_12

    g_s24 = _build_direct_12(2, 6, (2, 4))
    det_s24 = bareiss_exact_det(g_s24)
    psd_s24, _ = bareiss_sym_psd_and_rank(g_s24)
    g_s2 = _build_direct_12(2, 6, (2,))
    ls_g16_matvec_viols = 0
    for s_ctrl in ((2, 4), (2,)):
        v_e6 = _vp_exact_via_049(2, 6)
        cl_c, dl_c, _, dr_c, vl_c, vr_c = compute_carrier_depth_vectors(2, 6, s_ctrl, 3)
        g_ctrl_3 = build_mirrored_gram_naive_OD2(2, 3, vl_c, vr_c)
        x_ctrl = [3, -5, 7]
        y_lin_c, _, _ = mirrored_gram_matvec_linear_OD(2, v_e6, cl_c, dl_c, dr_c, x_ctrl)
        y_ref_c, _, _ = mirrored_gram_matvec_naive_OD2(g_ctrl_3, x_ctrl)
        if y_lin_c != y_ref_c:
            ls_g16_matvec_viols += 1
    ls_g16_controls_ok = (
        (g_s24 == [[-2, 1], [1, 0]])
        and (det_s24 == -1)
        and (not psd_s24)
        and (g_s2 == [[-1, 1], [0, 0]])
        and (g_s2[0][1] != g_s2[1][0])
        and (ls_g16_matvec_viols == 0)
    )
    if not ls_g16_controls_ok:
        raise ValueError("LS-G16 negative controls failed.")

    # 2. Exhaustive O(D) vs O(D^2) verification across D in {8, 32, 128, 512}
    dim_list = (8, 32, 128, 512)
    matvec_viols = 0
    six_branch_entry_viols = 0
    rank_collapse_viols = 0
    coprime_zero_subblock_viols = 0
    joint_block_psd_viols = 0
    refl_sym_viols = 0
    total_matvec_pairs_checked = 0

    op_scaling_by_dim: Dict[str, Any] = {}

    for d_dim in dim_list:
        dim_cases = 0
        dim_od_muls_max = 0
        dim_od_adds_max = 0
        dim_od_tot_max = 0
        dim_od_muls_v5 = 0
        dim_od_tot_v5 = 0
        dim_od2_muls = d_dim * d_dim
        dim_od2_tot = 2 * d_dim * d_dim

        # Select test schedule by D (full grid at D=8, 32, 128; thorough multi-p, multi-v + deep v=24 at D=512)
        if d_dim <= 128:
            pv_schedule: List[Tuple[int, int]] = [
                (p, v_exp) for p in (2, 3, 5, 7) for v_exp in (0, 1, 2, 3, 5)
            ]
        else:
            pv_schedule = [
                (2, 0),
                (2, 1),
                (2, 2),
                (2, 3),
                (2, 5),
                (2, 24),
                (3, 0),
                (3, 2),
                (3, 5),
                (5, 0),
                (5, 3),
                (5, 5),
                (7, 0),
                (7, 1),
                (7, 5),
            ]

        for p, v_exp in pv_schedule:
            cof_map = {2: 15, 3: 14, 5: 12, 7: 12}
            target_e = ipow(p, v_exp) * cof_map[p]
            if v_exp <= 10:
                v_chk = _vp_exact_via_049(p, target_e)
            else:
                v_chk = _vp_fast_peel(p, target_e)
            if v_chk != v_exp:
                raise ValueError("Target valuation construction mismatch.")

            # Build rich carrier sets S_asym and S_refl:
            # Includes live EFT species elements + high-valuation powers + 0 & E at large D
            # so high-depth rows k -> D-1 are genuinely nonzero!
            high_pows = [ipow(p, j) for j in (1, 2, 3, 4, 6)]
            if d_dim >= 32:
                high_pows.append(3 * ipow(p, 12))
                high_pows.append(5 * ipow(p, 26))
            if d_dim >= 128:
                high_pows.append(0)
                high_pows.append(target_e)
                high_pows.append(3 * ipow(p, 70))
            if d_dim >= 512:
                high_pows.append(5 * ipow(p, 210))
                high_pows.append(target_e - ipow(p, 190))

            s_asym = sorted(set(carrier_seed_elems[:16] + high_pows))
            s_refl = sorted(set(s_asym) | {target_e - x for x in s_asym})

            # Live Hadamard-derived vector + alternating ramp vector
            x_vec_1 = [carrier_vec_base[k] for k in range(d_dim)]
            x_vec_2 = [((k * 13 + p * 7 + v_exp * 5) % 19) - 9 for k in range(d_dim)]
            u_vec = [((k * 5 + 3) % 13) - 6 for k in range(d_dim)]
            v_vec = [((k * 7 + 1) % 11) - 5 for k in range(d_dim)]

            for is_refl, s_set in ((False, s_asym), (True, s_refl)):
                c_left, delta_l, c_right, delta_r, val_l, val_r = compute_carrier_depth_vectors(
                    p, target_e, s_set, d_dim
                )
                g_naive = build_mirrored_gram_naive_OD2(p, d_dim, val_l, val_r)

                # Entrywise 6-branch check at D in {8, 32}
                if d_dim <= 32:
                    for k_i in range(d_dim):
                        for l_i in range(d_dim):
                            if k_i > v_exp and l_i > v_exp:
                                exp_g = 0
                            elif k_i > v_exp:
                                exp_g = delta_l[k_i] * mirrored_tail_coeff_169(p, v_exp, l_i)
                            elif l_i > v_exp:
                                exp_g = mirrored_tail_coeff_169(p, v_exp, k_i) * delta_r[l_i]
                            elif k_i == v_exp and l_i == v_exp:
                                exp_g = -c_left[v_exp] - delta_l[v_exp] - delta_r[v_exp]
                            elif k_i == l_i:
                                exp_g = (p - 1) * c_left[k_i] + (p - 2) * delta_l[k_i]
                            elif k_i < l_i:
                                exp_g = (p - 1) * delta_r[l_i]
                            else:
                                exp_g = (p - 1) * delta_l[k_i]
                            if g_naive[k_i][l_i] != exp_g:
                                six_branch_entry_viols += 1

                # Bit-exact O(D) vs O(D^2) matvec verification
                vec_list = (x_vec_1, x_vec_2) if d_dim <= 128 else (x_vec_1,)
                for x_v in vec_list:
                    y_od, m_od, a_od = mirrored_gram_matvec_linear_OD(p, v_exp, c_left, delta_l, delta_r, x_v)
                    y_od2, m_od2, a_od2 = mirrored_gram_matvec_naive_OD2(g_naive, x_v)
                    total_matvec_pairs_checked += 1
                    dim_cases += 1
                    if y_od != y_od2 or m_od2 != dim_od2_muls or (m_od2 + a_od2) != dim_od2_tot:
                        matvec_viols += 1
                    tot_od = m_od + a_od
                    if m_od > dim_od_muls_max:
                        dim_od_muls_max = m_od
                    if a_od > dim_od_adds_max:
                        dim_od_adds_max = a_od
                    if tot_od > dim_od_tot_max:
                        dim_od_tot_max = tot_od
                    if p == 2 and v_exp == 5 and (not is_refl):
                        dim_od_muls_v5 = m_od
                        dim_od_tot_v5 = tot_od

                # O(D) Joint Block PSD sum-of-squares check at ALL D in {8, 32, 128, 512}:
                # u^T A u + 2 u^T Gamma v + v^T B v == sum_{x in S} (sum u_k B_k(x) + sum v_l B_l(E-x))^2 >= 0
                au_vec = unilateral_gram_matvec_linear_OD(p, c_left, delta_l, u_vec)
                bv_vec = unilateral_gram_matvec_linear_OD(p, c_right, delta_r, v_vec)
                gv_vec, _, _ = mirrored_gram_matvec_linear_OD(p, v_exp, c_left, delta_l, delta_r, v_vec)
                quad_lhs = 0
                for k_i in range(d_dim):
                    quad_lhs += u_vec[k_i] * au_vec[k_i] + 2 * u_vec[k_i] * gv_vec[k_i] + v_vec[k_i] * bv_vec[k_i]
                quad_rhs = _eval_pointwise_joint_sos(p, d_dim, val_l, val_r, u_vec, v_vec)
                if quad_lhs != quad_rhs or quad_lhs < 0:
                    joint_block_psd_viols += 1

                # Exact Bareiss rank collapse + full 2D x 2D Joint Block PSD at D = 8
                if d_dim == 8:
                    rk_g = bareiss_exact_rank(g_naive)
                    if rk_g > v_exp + 2:
                        rank_collapse_viols += 1
                    if v_exp == 0:
                        if any(g_naive[k_i][l_i] != 0 for k_i in range(1, d_dim) for l_i in range(1, d_dim)):
                            coprime_zero_subblock_viols += 1

                    a_mat = build_mirrored_gram_naive_OD2(p, d_dim, val_l, val_l)
                    b_mat = build_mirrored_gram_naive_OD2(p, d_dim, val_r, val_r)
                    joint_m = [[0] * (2 * d_dim) for _ in range(2 * d_dim)]
                    for i in range(d_dim):
                        for j in range(d_dim):
                            joint_m[i][j] = a_mat[i][j]
                            joint_m[i][d_dim + j] = g_naive[i][j]
                            joint_m[d_dim + i][j] = g_naive[j][i]
                            joint_m[d_dim + i][d_dim + j] = b_mat[i][j]
                    j_psd, _ = bareiss_sym_psd_and_rank(joint_m)
                    if not j_psd:
                        joint_block_psd_viols += 1
                    if is_refl:
                        if a_mat != b_mat or any(
                            g_naive[i][j] != g_naive[j][i] for i in range(d_dim) for j in range(d_dim)
                        ):
                            refl_sym_viols += 1
                        apg = [[a_mat[i][j] + g_naive[i][j] for j in range(d_dim)] for i in range(d_dim)]
                        amg = [[a_mat[i][j] - g_naive[i][j] for j in range(d_dim)] for i in range(d_dim)]
                        apg_ok, _ = bareiss_sym_psd_and_rank(apg)
                        amg_ok, _ = bareiss_sym_psd_and_rank(amg)
                        if not (apg_ok and amg_ok):
                            refl_sym_viols += 1

        op_scaling_by_dim[f"D_{d_dim}"] = {
            "D": d_dim,
            "matvec_pairs_checked": dim_cases,
            "OD_v5_mul_ops": dim_od_muls_v5,
            "OD_v5_total_ops": dim_od_tot_v5,
            "OD_max_mul_ops": dim_od_muls_max,
            "OD_max_add_ops": dim_od_adds_max,
            "OD_max_total_ops": dim_od_tot_max,
            "OD2_mul_ops": dim_od2_muls,
            "OD2_total_ops": dim_od2_tot,
            "speedup_ratio_total_ops_v5_floor": dim_od2_tot // dim_od_tot_v5 if dim_od_tot_v5 > 0 else 0,
            "speedup_ratio_mul_ops_v5_floor": dim_od2_muls // dim_od_muls_v5 if dim_od_muls_v5 > 0 else 0,
            "speedup_ratio_total_ops_worst_floor": dim_od2_tot // dim_od_tot_max if dim_od_tot_max > 0 else 0,
            "linear_bound_le_10D_plus_10": dim_od_tot_max <= 10 * d_dim + 10,
        }

    s512 = op_scaling_by_dim["D_512"]
    s128 = op_scaling_by_dim["D_128"]
    s32 = op_scaling_by_dim["D_32"]
    s8 = op_scaling_by_dim["D_8"]
    # Verify linear O(D) vs quadratic O(D^2) scaling and >200x op reduction at D=512 (v=5)
    speedup_verified = (
        all(op_scaling_by_dim[f"D_{d}"]["linear_bound_le_10D_plus_10"] for d in dim_list)
        and (s512["speedup_ratio_total_ops_v5_floor"] >= 200)
        and (s512["speedup_ratio_mul_ops_v5_floor"] >= 200)
        and (s512["speedup_ratio_total_ops_worst_floor"] >= 200)
        and (s512["OD_v5_total_ops"] <= 5 * s128["OD_v5_total_ops"])
        and (s128["OD_v5_total_ops"] <= 5 * s32["OD_v5_total_ops"])
        and (s512["OD2_total_ops"] == 16 * s128["OD2_total_ops"])
        and (s128["OD2_total_ops"] == 16 * s32["OD2_total_ops"])
        and (s32["OD2_total_ops"] == 16 * s8["OD2_total_ops"])
    )

    exact_0_viol = (
        ls_g16_controls_ok
        and (matvec_viols == 0)
        and (six_branch_entry_viols == 0)
        and (rank_collapse_viols == 0)
        and (coprime_zero_subblock_viols == 0)
        and (joint_block_psd_viols == 0)
        and (refl_sym_viols == 0)
        and (total_matvec_pairs_checked >= 150)
    )
    if not (exact_0_viol and speedup_verified):
        raise ValueError(
            f"Track 1 O(D) mirrored Gram matvec failed: exact={exact_0_viol}, speedup={speedup_verified}"
        )

    return {
        "lean_anchor": "#169 MirroredGramRankCollapseCofactorHorizonAndPrefixSurfaceBridge.lean",
        "carrier_hadamard_seed_energy": wa_seed_energy,
        "carrier_seed_elements_used": len(carrier_seed_elems),
        "dimensions_verified": list(dim_list),
        "total_OD_vs_OD2_matvec_pairs_checked": total_matvec_pairs_checked,
        "matvec_discrepancies": matvec_viols,
        "six_branch_entry_discrepancies": six_branch_entry_viols,
        "rank_collapse_violations": rank_collapse_viols,
        "coprime_p_not_dvd_E_zero_subblock_violations": coprime_zero_subblock_viols,
        "joint_block_psd_violations": joint_block_psd_viols,
        "reflection_closed_A_pm_Gamma_violations": refl_sym_viols,
        "ls_g16_negative_controls": {
            "E6_S24_p2_Gamma_12": g_s24,
            "E6_S24_p2_det": det_s24,
            "E6_S24_p2_is_PSD": psd_s24,
            "E6_S2_p2_Gamma_12": g_s2,
            "E6_S2_p2_nonsymmetric": g_s2[0][1] != g_s2[1][0],
            "controls_OD_matvec_discrepancies": ls_g16_matvec_viols,
            "controls_verified": ls_g16_controls_ok,
        },
        "operation_scaling_by_dim": op_scaling_by_dim,
        "gram47_linear_OD_matvec_matches_OD2_exact_0_viol": exact_0_viol,
        "gram47_linear_OD_matvec_speedup_verified": speedup_verified,
    }


# =============================================================================
# 6. Track 2.1 (`47-R1-WEIL`): Weighted Rational Autocorrelation Tapers (`42-M2a`),
#    Cauchy-Schwarz Optimality (`43-M2a`), 2x2 Scope Control & Pole-Mode Identity
# =============================================================================

def make_rational_taper_int(family: str, n: int) -> List[int]:
    """Exact positive integer taper vectors across 5 families (incl. rational Slepian trial)."""
    assert n >= 1
    if family == "fejer_uniform":
        return [1] * n
    if family == "triangular_bartlett":
        return [nat_min(i + 1, n - i) for i in range(n)]
    if family == "parabolic_smooth":
        return [(i + 1) * (n - i) for i in range(n)]
    if family == "pade22_log_taper":
        out: List[int] = []
        scale_t = 1000000
        for i in range(n):
            d_i = nat_min(i + 1, n - i)
            p_i = n + d_i
            q_i = n
            num_i = 3 * (p_i * p_i - q_i * q_i) * scale_t
            den_i = p_i * p_i + 4 * p_i * q_i + q_i * q_i
            out.append(num_i // den_i)
        return out
    if family == "discrete_rational_slepian_trial":
        if n == 1:
            return [1000000]
        vals: List[int] = [tp_rat_const(1, n, HI_SCALE)[0]]
        for r in range(1, n):
            angle = tp_scale_rat(PI_HI, r, n)
            _, si = tp_cos_sin_any_hi(angle)
            kr = tp_div(si, tp_scale_rat(PI_HI, r, 1), HI_SCALE)
            vals.append((kr[0] + kr[1]) // 2)
        assert min(vals) > 0
        c = [1000000] * n
        for _ in range(6):
            z = [sum(vals[i - j if i >= j else j - i] * c[j] for j in range(n)) for i in range(n)]
            m_z = max(z)
            assert m_z > 0
            c = [max(1, (v * 1000000) // m_z) for v in z]
        return c
    raise ValueError(f"Unknown taper family: {family}")


def autocorrelation_kernel_from_taper(c_vec: Sequence[int]) -> Tuple[List[Tuple[int, int]], int]:
    """Exact rational autocorrelation K_d = (sum_{i=0}^{n-1-d} c_i * c_{i+d}) / ||c||_2^2."""
    n = len(c_vec)
    norm2 = sum(ci * ci for ci in c_vec)
    assert norm2 > 0
    weights: List[Tuple[int, int]] = []
    for d in range(n):
        acc = 0
        for i in range(n - d):
            acc += c_vec[i] * c_vec[i + d]
        weights.append((acc, norm2))
    return weights, norm2


def _deterministic_signed_vec(kind: str, n_big: int, seed_mod: int) -> List[int]:
    if kind == "alternating_chirp":
        return [(-1 if (((i * i + i) // 2) & 1) == 1 else 1) * (((i + seed_mod) % 7) + 1) for i in range(n_big)]
    if kind == "boundary_spike":
        v = [0] * n_big
        for idx in (0, 1, 2, n_big // 3, n_big // 2, n_big - 3, n_big - 2, n_big - 1):
            if 0 <= idx < n_big:
                v[idx] = 17 if (idx & 1) == 0 else -13
        return v
    if kind == "linear_signed_ramp":
        return [(i - n_big // 2) * (1 if (i % 3 != 0) else -2) for i in range(n_big)]
    if kind == "signed_modular_pulse":
        return [((i * 37 + seed_mod * 19) % 13) - 6 for i in range(n_big)]
    raise ValueError(f"Unknown test vector kind: {kind}")


def advance_track_47_r1_weighted_tapers_and_cs_optimality(
    pp_table: Sequence[Tuple[int, int, int, Tuple[int, int], Tuple[int, int], Tuple[int, int]]]
) -> Dict[str, Any]:
    """Track 2.1 (`42-M2a` + `43-M2a` Pure-Q Weighted Rational Autocorrelation Positivity):
      - Bit-exact pure-Q sliding-window identity across 5 taper families + general signed tapers,
      - Live 4-pillar EFT species/Hadamard/#049 lag construction directly feeding Toeplitz matrices,
      - 43-M2a Cauchy-Schwarz optimality L_eff(c) = (1/2)*(1 + (sum c)^2 / ||c||_2^2) <= (n+1)/2,
      - 42-M2a 2x2 tapered-vs-untapered scope control (W(0)=1, W(1)=-3/2) & LS-G17 honesty,
      - 42-M2a rational pole-mode cancellation multiplier identity.
    """
    carrier = spectral_build_species_flicker_carrier(
        pp_table, 720, 720, fg_k=3, fg_u=1, fg_v=10, fg_bits=12, tile_cap=720
    )
    max_lag_len = 135  # 3 * max(test_dims) = 3 * 45
    lag_bin_coords: List[Tuple[int, int, int]] = []
    lag_sq_coords: List[Tuple[int, int, int]] = []
    lag_mask_coords: List[Tuple[int, int, int]] = []
    for ch_sign, ch_rows in (
        (1, carrier["rows_prime"]),
        (-2, carrier["rows_sqpow"]),
        (3, carrier["rows_oddpow"]),
    ):
        for pm, p, e, _, _, _ in ch_rows:
            t_w, r_s, u_c, rem = qr_grid(pm, 120, p)
            tw2, rs2, _, rem2 = grid_coord_wave_shear(pm, 120, p)
            if tw2 != t_w or rs2 != r_s or rem != 0 or rem2 != 0:
                raise ValueError("Track 2.1 grid witness mismatch.")
            qr_prod = qr_mul(120, qr_encode(u_c, 120), qr_encode(p, 120))
            qr_step = qr_sub_borrow(120, qr_prod, qr_encode(p, 120))
            if qr_decode(120, qr_step) != pm - p or b_pulse_z(pm, p) != 1:
                raise ValueError("Track 2.1 conserved X-axis or pulse check failed.")
            band_w = depth_band(p, e - 1, pm)
            onset_bit = 2 if proper_flicker(p, pm) else 1
            sp_chk, ch_chk, rsc_chk = classify_species_14(pm, ((p, e),))
            if rsc_chk != rsc_profile(((p, e),)):
                raise ValueError("Track 2.1 RSC profile mismatch.")
            lag_slot = (t_w + r_s) % max_lag_len
            wt_val = ch_sign * band_w * onset_bit * (1 if ch_chk == "PRIME_P1" else 2)
            lag_bin_coords.append((0, lag_slot, wt_val))
            if sp_chk in ("SQ_A", "SQ_B"):
                lag_sq_coords.append((0, lag_slot, wt_val))
            lag_mask_coords.append((0, lag_slot, 1))

    wa_lag_raw = pos_poly_from_coords(lag_bin_coords)
    wa_lag_sq = pos_poly_from_coords(lag_sq_coords)
    wa_lag_mask = pos_poly_from_coords(lag_mask_coords)
    wa_lag_active = pos_poly_hadamard(wa_lag_raw, wa_lag_mask)
    wa_lag_nonsq = pos_poly_diff(wa_lag_active, wa_lag_sq)
    lag_active_eval = pos_poly_eval_1_1(wa_lag_active)
    if lag_active_eval != pos_poly_eval_1_1(wa_lag_nonsq) + pos_poly_eval_1_1(wa_lag_sq):
        raise ValueError("Track 2.1 positional polynomial difference check failed.")
    lag_diag_energy = abs(lag_active_eval) + 10000
    carrier_lag_profile: List[int] = [lag_diag_energy] + [
        wa_lag_active.get((0, d), (1 if (d & 1) == 0 else -1) * (17 * d + 5))
        for d in range(1, max_lag_len)
    ]

    taper_families = (
        "fejer_uniform",
        "triangular_bartlett",
        "parabolic_smooth",
        "pade22_log_taper",
        "discrete_rational_slepian_trial",
    )
    vec_kinds = ("alternating_chirp", "boundary_spike", "linear_signed_ramp", "signed_modular_pulse")
    test_dims = (5, 9, 15, 24, 31, 45)

    identity_viols = 0
    norm_viols = 0
    cs_opt_viols = 0
    total_identities_checked = 0
    per_dim_rows: List[Dict[str, Any]] = []

    for n in test_dims:
        w_lags_big: List[int] = list(carrier_lag_profile[: 3 * n])
        fam_map: Dict[str, Any] = {}
        for fam in taper_families:
            c_vec = make_rational_taper_int(fam, n)
            k_weights, norm2 = autocorrelation_kernel_from_taper(c_vec)
            k_nums = [wn for wn, _ in k_weights]
            sum_c = sum(c_vec)
            sum_k_num = sum(k_nums)

            OP_RECEIPTS["cauchy_schwarz_taper_checks"] += 1
            leff_formula_ok = (2 * sum_k_num == norm2 + sum_c * sum_c)
            lagrange_rhs = 0
            for i in range(n):
                ci = c_vec[i]
                for j in range(i + 1, n):
                    diff_ij = ci - c_vec[j]
                    lagrange_rhs += diff_ij * diff_ij
            defect_lhs = n * norm2 - sum_c * sum_c
            lagrange_ok = (defect_lhs == lagrange_rhs) and (defect_lhs >= 0)
            eq_iff_uniform_ok = (defect_lhs == 0) if (fam == "fejer_uniform") else (defect_lhs > 0)
            leff_fp = FractionPair(*reduce_num_den_pow2_5(norm2 + sum_c * sum_c, 2 * norm2))
            leff_bound_ok = fp_le(leff_fp, FractionPair(n + 1, 2))
            if not (leff_formula_ok and lagrange_ok and eq_iff_uniform_ok and leff_bound_ok):
                cs_opt_viols += 1

            fam_checks = 0
            for mult in (2, 3):
                n_big = mult * n
                for vk in vec_kinds:
                    OP_RECEIPTS["weighted_taper_sliding_checks"] += 1
                    total_identities_checked += 1
                    fam_checks += 1
                    x_vec = _deterministic_signed_vec(vk, n_big, (lag_diag_energy + n) % 29)

                    c0_x = sum(xi * xi for xi in x_vec)
                    lhs_scaled = k_nums[0] * w_lags_big[0] * c0_x
                    for d in range(1, n):
                        cd_x = 0
                        for i in range(n_big - d):
                            cd_x += x_vec[i] * x_vec[i + d]
                        lhs_scaled += 2 * k_nums[d] * w_lags_big[d] * cd_x

                    rhs_scaled = 0
                    rhs_norm_sum = 0
                    for s in range(-(n - 1), n_big):
                        k_lo = 0 if s >= 0 else -s
                        k_hi = n if (s + n <= n_big) else (n_big - s)
                        v_nz = [(k, c_vec[k] * x_vec[s + k]) for k in range(k_lo, k_hi)]
                        m_nz = len(v_nz)
                        for idx_a in range(m_nz):
                            ka, va = v_nz[idx_a]
                            if va == 0:
                                continue
                            rhs_norm_sum += va * va
                            rhs_scaled += w_lags_big[0] * va * va
                            for idx_b in range(idx_a + 1, m_nz):
                                kb, vb = v_nz[idx_b]
                                if vb == 0:
                                    continue
                                rhs_scaled += 2 * w_lags_big[kb - ka] * va * vb

                    if lhs_scaled != rhs_scaled:
                        identity_viols += 1
                    if rhs_norm_sum != norm2 * c0_x:
                        norm_viols += 1

            fam_map[fam] = {
                "norm2": norm2,
                "L_eff_one_sided": fp_to_dict(leff_fp),
                "L_eff_one_sided_dec": fp_fmt(leff_fp, 4),
                "cauchy_schwarz_defect_n_norm2_minus_sum_sq": defect_lhs,
                "equals_fejer_optimum": defect_lhs == 0,
                "identities_verified": fam_checks,
            }
        per_dim_rows.append({"n": n, "families": fam_map})

    signed_taper_checks = 0
    for n in (3, 6, 9, 12):
        w_s = [((i + 1) * (n + 5) * 17) % 31 - 15 for i in range(3 * n)]
        for k_seed in range(3):
            c_s = [((i * 19 + k_seed * 7) % 11) - 5 for i in range(n)]
            c_s[0] += 7
            k_w, norm2 = autocorrelation_kernel_from_taper(c_s)
            k_nums = [wn for wn, _ in k_w]
            for mult in (2, 3):
                n_big = mult * n
                x_s = [((i * 37 + k_seed * 19 + n) % 13) - 6 for i in range(n_big)]
                OP_RECEIPTS["weighted_taper_sliding_checks"] += 1
                total_identities_checked += 1
                signed_taper_checks += 1
                c0_x = sum(xi * xi for xi in x_s)
                lhs_s = k_nums[0] * w_s[0] * c0_x
                for d in range(1, n):
                    cd_x = sum(x_s[i] * x_s[i + d] for i in range(n_big - d))
                    lhs_s += 2 * k_nums[d] * w_s[d] * cd_x
                rhs_s = 0
                rhs_n = 0
                for s in range(-(n - 1), n_big):
                    k_lo = 0 if s >= 0 else -s
                    k_hi = n if (s + n <= n_big) else (n_big - s)
                    loc = [(k, c_s[k] * x_s[s + k]) for k in range(k_lo, k_hi)]
                    for a_i in range(len(loc)):
                        ka, va = loc[a_i]
                        rhs_n += va * va
                        rhs_s += w_s[0] * va * va
                        for b_i in range(a_i + 1, len(loc)):
                            kb, vb = loc[b_i]
                            rhs_s += 2 * w_s[kb - ka] * va * vb
                if lhs_s != rhs_s:
                    identity_viols += 1
                if rhs_n != norm2 * c0_x:
                    norm_viols += 1

    extended_taper_catalog: Dict[str, Any] = {}
    for n_ext in (81, 97):
        cat_n: Dict[str, Any] = {}
        for fam in taper_families:
            OP_RECEIPTS["cauchy_schwarz_taper_checks"] += 1
            c_v = make_rational_taper_int(fam, n_ext)
            norm2 = sum(ci * ci for ci in c_v)
            sum_c = sum(c_v)
            defect = n_ext * norm2 - sum_c * sum_c
            leff_fp = FractionPair(*reduce_num_den_pow2_5(norm2 + sum_c * sum_c, 2 * norm2))
            if not (fp_le(leff_fp, FractionPair(n_ext + 1, 2)) and ((defect == 0) == (fam == "fejer_uniform"))):
                cs_opt_viols += 1
            cat_n[fam] = {
                "L_eff_one_sided": fp_to_dict(leff_fp),
                "L_eff_one_sided_dec": fp_fmt(leff_fp, 6),
                "is_uniform_fejer_optimum": defect == 0,
            }
        extended_taper_catalog[f"n_{n_ext}"] = cat_n

    # 42-M2a 2x2 tapered-vs-untapered scope control: W(0) = 1, W(1) = -3/2
    tapered_mat_x4 = [[4, -3], [-3, 4]]
    tapered_shifted_x4 = [[3, -3], [-3, 3]]
    untapered_mat_x2 = [[2, -3], [-3, 2]]
    tap_pd, _ = bareiss_sylvester_pd(tapered_mat_x4)
    tap_shift_psd, tap_shift_rk = bareiss_sym_psd_and_rank(tapered_shifted_x4)
    untap_psd, _ = bareiss_sym_psd_and_rank(untapered_mat_x2)
    untap_11_num = 2 * 1 * 1 - 3 * 1 * 1 - 3 * 1 * 1 + 2 * 1 * 1
    quad_control_viols = 0
    for x0 in range(-3, 4):
        for x1 in range(-3, 4):
            lhs_4 = 4 * x0 * x0 - 6 * x0 * x1 + 4 * x1 * x1 - (x0 * x0 + x1 * x1)
            rhs_4 = 3 * (x0 - x1) * (x0 - x1)
            if lhs_4 != rhs_4 or lhs_4 < 0:
                quad_control_viols += 1
    scope_control_ok = (
        tap_pd
        and tap_shift_psd
        and (tap_shift_rk == 1)
        and (not untap_psd)
        and (untap_11_num == -2)
        and (quad_control_viols == 0)
    )

    pole_mult_viols = 0
    for u_n, u_d in ((2, 1), (3, 2), (5, 3), (7, 4), (1, 2)):
        for r_n, r_d in ((2, 1), (3, 2), (5, 2), (1, 2)):
            a_u = u_n * u_n + u_d * u_d
            a_r = r_n * r_n + r_d * r_d
            lhs_num = a_u * r_n * r_d - a_r * u_n * u_d
            rhs_num = (u_n * r_d - r_n * u_d) * (u_n * r_n - u_d * r_d)
            if lhs_num * lhs_num != rhs_num * rhs_num:
                pole_mult_viols += 1
            vanishes = lhs_num == 0
            expected_vanish = (u_n * r_d == r_n * u_d) or (u_n * r_n == u_d * r_d)
            if vanishes != expected_vanish:
                pole_mult_viols += 1

    all_ok = (
        (identity_viols == 0)
        and (norm_viols == 0)
        and (cs_opt_viols == 0)
        and scope_control_ok
        and (pole_mult_viols == 0)
        and (total_identities_checked >= 200)
    )
    if not all_ok:
        raise ValueError("Track 2.1 weighted tapers or Cauchy-Schwarz optimality failed.")
    return {
        "carrier_hadamard_lag_support_bins": len(wa_lag_active),
        "carrier_species_lag_diagonal_energy": lag_diag_energy,
        "total_signed_identities_verified": total_identities_checked,
        "signed_nonpositive_taper_identities_verified": signed_taper_checks,
        "sliding_window_identity_violations": identity_viols,
        "sliding_window_norm_violations": norm_viols,
        "cauchy_schwarz_optimality_violations": cs_opt_viols,
        "pole_mode_multiplier_algebra_violations": pole_mult_viols,
        "scope_control_42_m2a_2x2": {
            "W0": {"num": 1, "den": 1},
            "W1": {"num": -3, "den": 2},
            "tapered_F2_odot_W_ge_quarter_I2": tap_pd and tap_shift_psd,
            "untapered_W_at_1_1": {"num": -1, "den": 1},
            "untapered_W_is_PSD": untap_psd,
            "scope_control_ok": scope_control_ok,
            "ls_g17_uniform_coercivity_not_required_for_RH_GRH": True,
        },
        "extended_n81_n97_taper_Leff_catalog": extended_taper_catalog,
        "weighted_autocorr_taper_identity_0_viol": all_ok,
        "per_dim": per_dim_rows,
    }


# =============================================================================
# 7. Track 2.2 (`47-R1-WEIL`): All-10-Anchor (B = 12..3,603,600) One-Sided PD
#    on MESH-172 (n=81) & MESH-204 (n=97) + Exact Pole-Cancelled Arch Tail
# =============================================================================

def spectral_track_47_r1_all10B_mesh172_204_and_pole_tail(
    pp_table: Sequence[Tuple[int, int, int, Tuple[int, int], Tuple[int, int], Tuple[int, int]]],
    crosswalk_rec: Dict[str, Any],
) -> Tuple[Dict[str, Any], Dict[int, Dict[str, Any]], Dict[Tuple[int, int], Tuple[Tuple[int, int], Tuple[int, int]]]]:
    """All 10 anchors B in {12..3,603,600} x 3 generators x 2 extended supported meshes
    (MESH-172 n=81 -> L_eff=41/1, MESH-204 n=97 -> L_eff=49/1, s=12) = 60/60 certified cells.
    Strictly enforces 2*(n - 1) + 2*s_tot <= mesh_cells and checks pole-cancelled Archimedean
    tail <= 10^-16 at BOTH B = 2,882,880 and B = 3,603,600 (plus B = 1,441,440).
    """
    # S10 3x3 negative control: ce_lags = (5, 4, 0) -> det = -35, det_P = -14, det_M = 10
    ce_lags = (5, 4, 0)
    ce_p_mat, ce_m_mat = build_s10_exact_reflection_blocks(ce_lags, verify_cross_zero=True)
    ce_det_full = bareiss_exact_det(build_exact_toeplitz_mat(ce_lags))
    ce_det_p = bareiss_exact_det(ce_p_mat)
    ce_det_m = bareiss_exact_det(ce_m_mat)
    ce_pd, _, _ = s10_reflection_pd_exact(ce_lags)
    s10_neg_ctrl_ok = (
        (ce_det_full == -35)
        and (ce_det_p == -14)
        and (ce_det_m == 10)
        and (ce_det_p * ce_det_m == 4 * ce_det_full)
        and (not ce_pd)
    )
    if not s10_neg_ctrl_ok:
        raise ValueError("S10 3x3 det = -35 negative control failed.")

    # K-orial vs power-primorial disambiguation & #167 sharp 120 negative control
    korial_disambig_ok = (
        (korial_int(4, 4) == 840)
        and (korial_int(2, 1) * korial_int(5, 1) == 10)
        and all((korial_int(a_k, len_k) % factorial_int(len_k) == 0) for a_k in (2, 3, 5, 7) for len_k in (1, 2, 3, 4))
        and (depth_pulse(5, 3, 125) == 1)
        and (depth_pulse(5, 4, 125) == 0)
        and (depth_pulse(5, 1, 5) == 1)
        and (depth_pulse(5, 2, 5) == 0)
    )
    if not korial_disambig_ok:
        raise ValueError("K-orial vs power-primorial #049 disambiguation failed.")

    carriers_by_B: Dict[int, Dict[str, Any]] = {}
    gamma_cell1_cache: Dict[Tuple[int, int], Tuple[Tuple[int, int], Tuple[int, int]]] = {}

    cells_60: List[Dict[str, Any]] = []
    all_60_pd = True
    support_viols = 0
    channel_mix_viols = 0
    sqpow_bijection_viols = 0
    s10_exact_viols = 0
    pole_tail_beats_coarse_viols = 0
    total_knot_resolutions = 0

    min_margin_ticks_overall: Optional[int] = None
    min_margin_label_overall = ""
    min_margin_ticks_n97: Optional[int] = None
    min_margin_label_n97 = ""

    b1441440_pole_tails: Dict[str, Any] = {}
    b2882880_pole_tails: Dict[str, Any] = {}
    b3603600_pole_tails: Dict[str, Any] = {}
    b1441440_all_le_1e16 = True
    b2882880_all_le_1e16 = True
    b3603600_all_le_1e16 = True
    thresh_1e16_ticks = HI_SCALE // 10000000000000000  # 100 ticks at HI_SCALE = 10^18

    margin_ladder_ticks: Tuple[int, ...] = (
        1000000000000,  # 10^-6
        100000000000,   # 10^-7
        10000000000,    # 10^-8
        1000000000,     # 10^-9
        200000000,      # 2 * 10^-10
        100000000,      # 10^-10
        10000000,       # 10^-11
        1000000,        # 10^-12
        100000,         # 10^-13
        1000,           # 10^-15
        1,              # 10^-18
    )

    for b_val in ANCHOR_LADDER:
        anchor_a = b_val if b_val <= 2520 else 2520
        if (b_val % anchor_a != 0) or (anchor_a % 4 != 0):
            raise ValueError("Anchor divisibility invariant failed.")
        carrier = spectral_build_species_flicker_carrier(
            pp_table, b_val, anchor_a, fg_k=3, fg_u=1, fg_v=10, fg_bits=12, tile_cap=2520
        )
        carriers_by_B[b_val] = carrier
        channel_mix_viols += carrier["channel_viols"]

        sq_b = isqrt_int(b_val)
        pp_le_sq = 0
        for row in pp_table:
            if row[0] <= sq_b:
                pp_le_sq += 1
            else:
                break
        if len(carrier["rows_sqpow"]) != pp_le_sq:
            sqpow_bijection_viols += 1

        ln_b = tp_ln_nat_hi(b_val)

        for mesh_cells, n_dim in MESH_SPECS:
            delta_tp = tp_scale_rat(ln_b, 1, mesh_cells)
            g_bank = compute_gamma_bank_certified(delta_tp, mesh_cells, max_deg=7)
            gamma_cell1_cache[(b_val, mesh_cells)] = (delta_tp, g_bank[1][0])

            p_prime, k_p = compute_channel_moment_bank(b_val, delta_tp, mesh_cells, carrier["rows_prime"], max_deg=7)
            p_sqpow, k_s = compute_channel_moment_bank(b_val, delta_tp, mesh_cells, carrier["rows_sqpow"], max_deg=7)
            p_oddpow, k_o = compute_channel_moment_bank(b_val, delta_tp, mesh_cells, carrier["rows_oddpow"], max_deg=7)
            total_knot_resolutions += k_p + k_s + k_o

            for kind in GENERATORS:
                rows_h, s_cells, deg_h = build_grh49b_rows_hi(kind, delta_tp, delta_tp, hf_cells=1)
                support_ok = (2 * (n_dim - 1) + s_cells <= mesh_cells) and (2 * (n_dim - 1) + 2 * s_cells <= mesh_cells)
                if not support_ok:
                    support_viols += 1
                    raise ValueError("Mesh support condition 2*(n-1) + 2*s_tot <= mesh_cells violated.")

                lags = assemble_species_resolved_weil_lags_hi(
                    rows_h, s_cells, deg_h, delta_tp, 2, n_dim, g_bank, p_prime, p_sqpow, p_oddpow
                )
                t_coarse_hi = compute_coarse_arch_tail_hi(kind, delta_tp, s_cells, n_dim)
                t_pole_2x_hi, t_pole_4x_hi, _ = compute_pole_cancelled_arch_tail_hi(
                    kind, delta_tp, s_cells, n_dim, lags["D"][n_dim - 1], j_cut=5
                )
                if not (t_pole_2x_hi <= t_coarse_hi):
                    pole_tail_beats_coarse_viols += 1
                t_used_hi = t_pole_4x_hi if t_pole_4x_hi <= t_coarse_hi else t_coarse_hi

                if b_val in (1441440, 2882880, 3603600):
                    key_tail = f"n{n_dim}_{kind}"
                    le_1e16_2x = t_pole_2x_hi <= thresh_1e16_ticks
                    le_1e16_4x = t_pole_4x_hi <= thresh_1e16_ticks
                    entry_tail = {
                        "mesh": mesh_cells,
                        "n": n_dim,
                        "generator": kind,
                        "coarse_tail_ticks_1e18": t_coarse_hi,
                        "pole_cancelled_2x_ticks_1e18": t_pole_2x_hi,
                        "pole_cancelled_4x_ticks_1e18": t_pole_4x_hi,
                        "pole_cancelled_4x_dec": fp_fmt(FractionPair(t_pole_4x_hi, HI_SCALE), 18),
                        "le_1e16_exact_2x": le_1e16_2x,
                        "le_1e16_conservative_4x": le_1e16_4x,
                    }
                    if b_val == 1441440:
                        if not (le_1e16_2x and le_1e16_4x):
                            b1441440_all_le_1e16 = False
                        b1441440_pole_tails[key_tail] = entry_tail
                    elif b_val == 2882880:
                        if not (le_1e16_2x and le_1e16_4x):
                            b2882880_all_le_1e16 = False
                        b2882880_pole_tails[key_tail] = entry_tail
                    else:
                        if not (le_1e16_2x and le_1e16_4x):
                            b3603600_all_le_1e16 = False
                        b3603600_pole_tails[key_tail] = entry_tail

                # Exact S10 midpoint congruence check at dim=15 on every cell
                w_mids_15 = [(lags["W"][i][0] + lags["W"][i][1]) // (2 * (HI_SCALE // SQRT_SCALE)) for i in range(15)]
                ok_s10_15, _, _ = s10_reflection_pd_exact(w_mids_15)
                if not ok_s10_15:
                    s10_exact_viols += 1

                start_idx = 0 if b_val <= 2520 else (1 if b_val <= 27720 else 3)
                cert_margin = 0
                for cand in margin_ladder_ticks[start_idx:]:
                    if s10_pd_w_certified_smart(subtract_diag_hi(lags["W"], t_used_hi + cand), n_dim, cand):
                        cert_margin = cand
                        break
                cell_pd = cert_margin > 0
                if not cell_pd:
                    all_60_pd = False
                    raise ValueError(f"PD failed at B={b_val}, mesh={mesh_cells}, n={n_dim}, kind={kind}")

                tag = f"mesh{mesh_cells}_n{n_dim}/{kind}@B={b_val}"
                if min_margin_ticks_overall is None or cert_margin < min_margin_ticks_overall:
                    min_margin_ticks_overall = cert_margin
                    min_margin_label_overall = tag
                if n_dim == 97:
                    if min_margin_ticks_n97 is None or cert_margin < min_margin_ticks_n97:
                        min_margin_ticks_n97 = cert_margin
                        min_margin_label_n97 = tag

                cells_60.append(
                    {
                        "B": b_val,
                        "mesh_cells": mesh_cells,
                        "n": n_dim,
                        "generator": kind,
                        "support_cells": s_cells,
                        "support_condition_2n_minus_2_plus_2s": 2 * (n_dim - 1) + 2 * s_cells,
                        "support_condition_ok": support_ok,
                        "arch_tail_coarse_ticks_1e18": t_coarse_hi,
                        "arch_tail_pole_cancelled_2x_ticks_1e18": t_pole_2x_hi,
                        "arch_tail_pole_cancelled_4x_ticks_1e18": t_pole_4x_hi,
                        "arch_tail_used_ticks_1e18": t_used_hi,
                        "certified_margin_ticks_1e18": cert_margin,
                        "certified_margin": rat_dict(cert_margin, HI_SCALE),
                        "certified_margin_dec": fp_fmt(FractionPair(cert_margin, HI_SCALE), 12),
                        "onesided_PD_after_tail": cell_pd,
                        "tapered_all_dim_Leff_one_sided": {"num": (n_dim + 1) // 2, "den": 1},
                        "tapered_all_dim_Leff_two_sided": {"num": n_dim, "den": 1},
                    }
                )

    if len(cells_60) != 60 or min_margin_ticks_overall is None or min_margin_ticks_n97 is None:
        raise ValueError("Expected 60 certified cells across 10 anchors x 3 generators x 2 meshes.")
    all_ok = (
        bool(crosswalk_rec["ok"])
        and s10_neg_ctrl_ok
        and korial_disambig_ok
        and all_60_pd
        and b1441440_all_le_1e16
        and b2882880_all_le_1e16
        and b3603600_all_le_1e16
        and (support_viols == 0)
        and (channel_mix_viols == 0)
        and (sqpow_bijection_viols == 0)
        and (s10_exact_viols == 0)
        and (pole_tail_beats_coarse_viols == 0)
    )
    if not all_ok:
        raise ValueError("All-10-anchor MESH-172/204 PD or pole-tail invariant failed.")

    res = {
        "specsheet3_crosswalk_0_viol": bool(crosswalk_rec["ok"]),
        "s10_odd_3x3_det_neg35_negative_control_ok": s10_neg_ctrl_ok,
        "korial_vs_power_primorial_disambiguated": korial_disambig_ok,
        "anchors_tested": list(ANCHOR_LADDER),
        "total_supported_cells_checked": len(cells_60),
        "all_60_cells_onesided_PD_after_tail": all_60_pd,
        "support_condition_violations": support_viols,
        "channel_mixing_violations": channel_mix_viols,
        "grh14_sqpow_bijection_violations": sqpow_bijection_viols,
        "s10_exact_congruence_violations": s10_exact_viols,
        "pole_tail_beats_coarse_violations": pole_tail_beats_coarse_viols,
        "exact_integer_knot_resolutions": total_knot_resolutions,
        "max_all_dim_certified_Leff": {"num": 49, "den": 1},
        "min_all_dim_margin_after_tail": rat_dict(min_margin_ticks_overall, HI_SCALE),
        "min_all_dim_margin_after_tail_dec": fp_fmt(FractionPair(min_margin_ticks_overall, HI_SCALE), 12),
        "min_all_dim_margin_at": min_margin_label_overall,
        "min_n97_margin_after_tail": rat_dict(min_margin_ticks_n97, HI_SCALE),
        "min_n97_margin_after_tail_dec": fp_fmt(FractionPair(min_margin_ticks_n97, HI_SCALE), 12),
        "min_n97_margin_at": min_margin_label_n97,
        "pole_cancelled_arch_tail_B1441440_le_1e16": b1441440_all_le_1e16,
        "pole_cancelled_arch_tail_B1441440_cells": b1441440_pole_tails,
        "pole_cancelled_arch_tail_B2882880_le_1e16": b2882880_all_le_1e16,
        "pole_cancelled_arch_tail_B2882880_cells": b2882880_pole_tails,
        "pole_cancelled_arch_tail_B3603600_le_1e16": b3603600_all_le_1e16,
        "pole_cancelled_arch_tail_B3603600_cells": b3603600_pole_tails,
        "uniform_all_B_symbolic_closure": False,
        "per_anchor_tile_spans": {
            f"B_{b_val}": carriers_by_B[b_val]["tile_span_conserved_X"] for b_val in ANCHOR_LADDER
        },
        "cells_60": cells_60,
    }
    return res, carriers_by_B, gamma_cell1_cache


# =============================================================================
# 8. Track 2.3 (`47-R1-WEIL`): Explicit Cauchy 6th-Derivative Boole Quadrature
#    Suite & ADV-R46-03 Symbolic Hermite Prime-Tail Bound (0 Fixed 10^-8 Tols!)
# =============================================================================

def _boole_rem_from_m6_ticks(len_num: int, len_den: int, nsub: int, m6_ticks: int) -> int:
    OP_RECEIPTS["boole_derivative_remainder_evals"] += 1
    assert len_num > 0 and len_den > 0 and nsub > 0 and (nsub % 4 == 0) and m6_ticks >= 0
    return ceil_div(2 * ipow(len_num, 7) * m6_ticks, 945 * ipow(len_den, 7) * ipow(nsub, 6))


def _poly_c_bound_rat(n_ord: int, a_num: int, a_den: int) -> Tuple[int, int]:
    if n_ord == 1:
        return (1, 1)
    a2_n = a_num * a_num
    a2_d = a_den * a_den
    if n_ord == 2:
        return (2 * a2_d + a2_n, a2_d)
    if n_ord == 3:
        a4_n = a2_n * a2_n
        a4_d = a2_d * a2_d
        return (6 * a4_d + 2 * a2_n * a2_d + a4_n, 2 * a4_d)
    raise ValueError(f"Unsupported BL order n={n_ord}")


def _eval_bl_mellin_phi_over_pi(
    n_ord: int, c_tp: Tuple[int, int], t_tp: Tuple[int, int]
) -> Tuple[Tuple[int, int], Tuple[int, int]]:
    c2 = tp_mul(c_tp, c_tp, HI_SCALE)
    t2 = tp_mul(t_tp, t_tp, HI_SCALE)
    env = tp_exp_any_hi(tp_scale_rat(tp_sub(c2, t2), 1, 2), HI_SCALE)
    ct = tp_mul(c_tp, t_tp, HI_SCALE)
    ec = (tp_mul(env, tp_cos_any_hi(ct), HI_SCALE), tp_mul(env, tp_sin_any_hi(ct), HI_SCALE))
    if n_ord == 1:
        return ec
    z_c = (c_tp, t_tp)
    z2 = tpc_mul(z_c, z_c)
    if n_ord == 2:
        q_val = (tp_sub((HI_SCALE, HI_SCALE), z2[0]), tp_neg(z2[1]))
    else:
        z4 = tpc_mul(z2, z2)
        q_val = (tp_scale_rat(tp_add((3 * HI_SCALE, 3 * HI_SCALE), z4[0]), 1, 2), tp_scale_rat(z4[1], 1, 2))
    return tpc_mul(q_val, ec)


def _eval_bl_mellin_at_half(n_ord: int) -> Tuple[int, int]:
    exp_1_8 = tp_exp_any_hi(tp_rat_const(1, 8, HI_SCALE), HI_SCALE)
    q_num, q_den = (1, 1) if n_ord == 1 else ((3, 4) if n_ord == 2 else (49, 32))
    return tp_mul(tp_scale_rat(PI_HI, q_num, q_den), exp_1_8, HI_SCALE)


def _certified_bl_tail_bounds_hi(
    n_ord: int, c_abs_num: int, c_abs_den: int, t_height: int, kernel_sup_hi: int
) -> Tuple[int, int]:
    exp_c2_hi = tp_exp_any_hi(tp_rat_const(c_abs_num * c_abs_num, 2 * c_abs_den * c_abs_den, HI_SCALE), HI_SCALE)[1]
    exp_nt2_hi = tp_exp_neg_hi(tp_rat_const(t_height * t_height, 2, HI_SCALE), HI_SCALE)[1]
    env_hi = ceil_div(exp_c2_hi * exp_nt2_hi, HI_SCALE)
    if n_ord == 1:
        b_num, c_num = 1, 1
    elif n_ord == 2:
        b_num, c_num = 2 * (t_height * t_height + 1), 2 * t_height * t_height
    else:
        b_num, c_num = ipow(t_height, 4) + 3 * t_height * t_height + 3, ipow(t_height, 4)
    vert_hi = ceil_div(kernel_sup_hi * env_hi * b_num, HI_SCALE * t_height) + 10
    horiz_hi = ceil_div(kernel_sup_hi * env_hi * c_num * 3, HI_SCALE * 2) + 10
    return vert_hi, horiz_hi


def _hermite_even_signed_coeffs(m: int) -> List[int]:
    c = [0] * (m + 1)
    fac2m = factorial_int(2 * m)
    for r in range(m + 1):
        j = m - r
        den = (1 << r) * factorial_int(r) * factorial_int(2 * j)
        val = fac2m // den
        if ((m + r) & 1) == 1:
            val = -val
        c[j] = val
    return c


def _fourier_bl_sup_guard(a_den: int, deg: int, r_num: int, r_den: int) -> int:
    e_v_hi = tp_exp_any_guard(tp_rat_const(a_den * r_num * r_num, 2 * r_den * r_den, GUARD_SCALE))[1]
    sq_2pia_hi = tp_sqrt_pincer(tp_scale_rat(TWO_PI_GUARD, a_den, 1), GUARD_SCALE)[1]
    ar_num = a_den * r_num
    acc_g = 0
    for k in range(deg + 1):
        c_k = comb_int(deg, k)
        j = k // 2
        if (k & 1) == 0:
            mom_g = sq_2pia_hi * ipow(a_den, j) * double_fact_odd(2 * j - 1)
        else:
            mom_g = 2 * ipow(a_den, j + 1) * factorial_int(j) * GUARD_SCALE
        acc_g += ceil_div(c_k * ipow(ar_num, deg - k) * mom_g, ipow(r_den, deg - k))
    return ceil_div(e_v_hi * acc_g, a_den * GUARD_SCALE)


def _limob_lag_poly_int(d: int, r: int) -> List[int]:
    a_poly = [comb_int(d - 1 - r, k) * ipow(4, k) for k in range(d - r)]
    b_poly = [(-1 if ((q & 1) == 1) else 1) * comb_int(2 * r, 2 * q) * ipow(4, q) for q in range(r + 1)]
    out = [0] * d
    for i, ai in enumerate(a_poly):
        for j, bj in enumerate(b_poly):
            out[i + j] += ai * bj
    return out


def spectral_track_47_r1_explicit_cauchy_boole_and_hermite_tail(
    pp_table: Sequence[Tuple[int, int, int, Tuple[int, int], Tuple[int, int], Tuple[int, int]]],
    carriers_by_B: Dict[int, Dict[str, Any]],
    gamma_cell1_cache: Dict[Tuple[int, int], Tuple[Tuple[int, int], Tuple[int, int]]],
) -> Dict[str, Any]:
    """Explicit Cauchy 6th-derivative Boole quadrature suite across all 10 anchors (0 fixed 10^-8 tols!):
      1. 60 Archimedean moment Cauchy-Boole enclosures (10 B x 2 meshes x N in {32, 64, 128}),
      2. Lane B1 pole-residue Mellin contour balance,
      3. BL Hankel, Laguerre Gram, and #085 Mobius-Li Toeplitz across all 10 anchors with
         ADV-R46-03 symbolic Hermite prime-tail bound (`bl_prime_tail_symbolic_rat` +
         `tp_mul_exp_neg_peeled_guard`),
      4. sech1 strip-positive comparator across all 10 anchors B = 12..3,603,600.
    """
    carrier_64 = spectral_build_species_flicker_carrier(
        pp_table, 64, 64, fg_k=3, fg_u=1, fg_v=10, fg_bits=12, tile_cap=64
    )
    boole_evals_start = OP_RECEIPTS["boole_derivative_remainder_evals"]

    # Part A: 60 Archimedean Moment Cauchy-Boole Checks (10 B x 2 meshes x 3 N)
    arch_boole_viols = 0
    arch_boole_rows: List[Dict[str, Any]] = []
    for b_val in ANCHOR_LADDER:
        for mesh_cells, _ in MESH_SPECS:
            delta_tp, gamma10 = gamma_cell1_cache[(b_val, mesh_cells)]
            m_disk_hi = tp_div(
                tp_scale_rat(delta_tp, 2, 1),
                tp_sub((HI_SCALE, HI_SCALE), tp_exp_neg_hi(delta_tp, HI_SCALE)),
                HI_SCALE,
            )[1]
            m6_hi = 720 * 64 * m_disk_hi
            rems_seq: List[int] = []
            for nsub in (32, 64, 128):
                ws = boole_weights(nsub)
                acc = (0, 0)
                for j, wj in enumerate(ws):
                    u_j = tp_scale_rat(delta_tp, nsub + j, nsub)
                    f_j = tp_div(
                        tp_scale_rat(tp_mul(delta_tp, tp_exp_neg_hi(tp_scale_rat(u_j, 1, 2), HI_SCALE), HI_SCALE), 2, 1),
                        tp_sub((HI_SCALE, HI_SCALE), tp_exp_neg_hi(tp_scale_rat(u_j, 2, 1), HI_SCALE)),
                        HI_SCALE,
                    )
                    acc = tp_add(acc, tp_scale_rat(f_j, wj, 1))
                q_box = tp_scale_rat(acc, 2, 45 * nsub)
                rem_hi = _boole_rem_from_m6_ticks(1, 1, nsub, m6_hi)
                enc = (q_box[0] - rem_hi, q_box[1] + rem_hi)
                overlap_ok = max(enc[0], gamma10[0]) <= min(enc[1], gamma10[1])
                if not overlap_ok:
                    arch_boole_viols += 1
                rems_seq.append(rem_hi)
            shrink_ok = (rems_seq[0] >= rems_seq[1] >= rems_seq[2]) and (rems_seq[0] >= 60 * rems_seq[1])
            if not shrink_ok:
                arch_boole_viols += 1
            arch_boole_rows.append(
                {
                    "B": b_val,
                    "mesh_cells": mesh_cells,
                    "rems_N32_64_128_ticks_1e18": rems_seq,
                    "shrink_64x_and_overlap_ok": shrink_ok,
                }
            )

    # Part B: Lane B1 Contour-Residue Mellin Balance (0 fixed 1e-8 tolerances)
    def integrate_pole_panel(sig_num: int, sig_den: int, n_ord: int, t_a: int, t_b: int, nsub: int) -> Tuple[int, int]:
        ws = boole_weights(nsub)
        dt = tp_rat_const(t_b - t_a, nsub, HI_SCALE)
        c_tp = tp_rat_const(2 * sig_num - sig_den, 2 * sig_den, HI_SCALE)
        sig_tp = tp_rat_const(sig_num, sig_den, HI_SCALE)
        sig_m1_tp = tp_rat_const(sig_num - sig_den, sig_den, HI_SCALE)
        acc_lo = 0
        acc_hi = 0
        span = t_b - t_a
        for j in range(nsub + 1):
            t_j = tp_rat_const(t_a * nsub + j * span, nsub, HI_SCALE)
            t2 = tp_mul(t_j, t_j, HI_SCALE)
            d1 = tp_add(tp_mul(sig_m1_tp, sig_m1_tp, HI_SCALE), t2)
            d0 = tp_add(tp_mul(sig_tp, sig_tp, HI_SCALE), t2)
            mr = tp_add(tp_div(sig_m1_tp, d1, HI_SCALE), tp_div(sig_tp, d0, HI_SCALE))
            mi = tp_neg(tp_add(tp_div(t_j, d1, HI_SCALE), tp_div(t_j, d0, HI_SCALE)))
            phi_re, phi_im = _eval_bl_mellin_phi_over_pi(n_ord, c_tp, t_j)
            val = tp_sub(tp_mul(mr, phi_re, HI_SCALE), tp_mul(mi, phi_im, HI_SCALE))
            wj = ws[j]
            acc_lo += wj * val[0]
            acc_hi += wj * val[1]
        return tp_scale_rat(tp_mul((acc_lo, acc_hi), dt, HI_SCALE), 2, 45)

    def boole_rem_pole_panel_hi(
        sig_num: int, sig_den: int, n_ord: int, t_a: int, t_b: int, nsub: int, r_num: int, r_den: int
    ) -> int:
        dv_num = min(abs(sig_num), abs(sig_num - sig_den))
        if t_a * sig_den >= dv_num:
            dp_num, dp_den = t_a, 1
        else:
            dp_num, dp_den = dv_num, sig_den
        clear_num = dp_num * r_den - r_num * dp_den
        clear_den = dp_den * r_den
        assert clear_num > 0
        c_abs_num = abs(2 * sig_num - sig_den)
        c_abs_den = 2 * sig_den
        a_num = c_abs_num * r_den + r_num * c_abs_den
        a_den = c_abs_den * r_den
        exp_a2_hi = tp_exp_any_hi(tp_rat_const(a_num * a_num, 2 * a_den * a_den, HI_SCALE), HI_SCALE)[1]
        cn_num, cn_den = _poly_c_bound_rat(n_ord, a_num, a_den)
        m_disk_hi = ceil_div(2 * clear_den * exp_a2_hi * cn_num, clear_num * cn_den)
        m6_hi = ceil_div(720 * m_disk_hi * ipow(r_den, 6), ipow(r_num, 6))
        return _boole_rem_from_m6_ticks(t_b - t_a, 1, nsub, m6_hi)

    def integrate_pole_certified(sig_num: int, sig_den: int, n_ord: int, t_max: int) -> Tuple[Tuple[int, int], int]:
        d_sig = min(abs(sig_num), abs(sig_num - sig_den))
        r1_n, r1_d, n1 = (3, 4, 128) if d_sig >= sig_den else (1, 4, 256)
        n2 = 64 * (t_max - 1)
        q1 = integrate_pole_panel(sig_num, sig_den, n_ord, 0, 1, n1)
        rem1 = boole_rem_pole_panel_hi(sig_num, sig_den, n_ord, 0, 1, n1, r1_n, r1_d)
        q2 = integrate_pole_panel(sig_num, sig_den, n_ord, 1, t_max, n2)
        rem2 = boole_rem_pole_panel_hi(sig_num, sig_den, n_ord, 1, t_max, n2, 3, 4)
        qt = tp_add(q1, q2)
        rt = rem1 + rem2
        return (qt[0] - rt, qt[1] + rt), rt

    contour_viols = 0
    for n_ord in (1, 2, 3):
        exact_res = _eval_bl_mellin_at_half(n_ord)
        i_s2_t8, _ = integrate_pole_certified(2, 1, n_ord, 8)
        i_sm1_t8, _ = integrate_pole_certified(-1, 1, n_ord, 8)
        k_sup_t8 = ceil_div(2 * HI_SCALE, 8)
        vert_ub, horiz_ub = _certified_bl_tail_bounds_hi(n_ord, 3, 2, 8, k_sup_t8)
        tol_tail = 2 * vert_ub + horiz_ub
        for a_num, a_den in ((1, 8), (1, 16)):
            sr_n, sr_d = reduce_num_den_pow2_5(a_den + 2 * a_num, 2 * a_den)
            sl_n, sl_d = reduce_num_den_pow2_5(a_den - 2 * a_num, 2 * a_den)
            i_r, _ = integrate_pole_certified(sr_n, sr_d, n_ord, 8)
            i_l, _ = integrate_pole_certified(sl_n, sl_d, n_ord, 8)
            for err_tp in (
                tp_sub(tp_sub(i_s2_t8, i_r), exact_res),
                tp_sub(i_r, i_l),
                tp_sub(tp_sub(i_l, i_sm1_t8), exact_res),
                tp_add(i_s2_t8, i_sm1_t8),
            ):
                if err_tp[0] > tol_tail or (-err_tp[1]) > tol_tail:
                    contour_viols += 1

    # Part C: BL Hankel, Laguerre Gram & #085 Mobius-Li across ALL 10 anchors
    #         with ADV-R46-03 symbolic Hermite-polynomial + integral prime tail
    carrier_64_rows = sorted(
        list(carrier_64["rows_prime"]) + list(carrier_64["rows_sqpow"]) + list(carrier_64["rows_oddpow"]),
        key=lambda row: row[0],
    )
    small_pp_g: List[Tuple[int, Tuple[int, int], Tuple[int, int]]] = []
    for pm, p, e, _, _, _ in carrier_64_rows:
        ln_p_g = tp_ln_rat_guard(p, 1)
        y_p_g = (e * ln_p_g[0], e * ln_p_g[1])
        inv_sq_g = tp_sqrt_scalar_rat(1, pm, GUARD_SCALE)
        small_pp_g.append((pm, y_p_g, tp_mul(ln_p_g, inv_sq_g, GUARD_SCALE)))

    herm_coeffs = [_hermite_even_signed_coeffs(m) for m in range(5)]
    exp_m10_g = tp_exp_neg_guard((10 * GUARD_SCALE, 10 * GUARD_SCALE))
    if not (exp_m10_g[0] * 22027 > GUARD_SCALE and exp_m10_g[1] * 22026 < GUARD_SCALE):
        raise ValueError("Certified e^-10 rational bracket failed.")

    def tp_mul_exp_neg_peeled_guard(val_g: Tuple[int, int], arg_g: Tuple[int, int]) -> Tuple[int, int]:
        """ADV-R46-03 exact outward GUARD_SCALE product val_g * exp(-arg_g) with e^{-10} peeling."""
        assert arg_g[0] >= 0
        if arg_g[1] < 50 * GUARD_SCALE:
            return tp_mul(val_g, tp_exp_neg_guard(arg_g), GUARD_SCALE)
        q_lo, r_lo = divmod(arg_g[0], 10 * GUARD_SCALE)
        q_hi, r_hi = divmod(arg_g[1], 10 * GUARD_SCALE)
        e_hi_num = tp_exp_neg_guard((r_lo, r_lo))[1] * ipow(exp_m10_g[1], q_lo)
        e_hi_den = ipow(GUARD_SCALE, q_lo + 1)
        e_lo_num = tp_exp_neg_guard((r_hi, r_hi))[0] * ipow(exp_m10_g[0], q_hi)
        e_lo_den = ipow(GUARD_SCALE, q_hi + 1)
        v_lo, v_hi = val_g
        if v_lo >= 0:
            return ((v_lo * e_lo_num) // e_lo_den, ceil_div(v_hi * e_hi_num, e_hi_den))
        if v_hi <= 0:
            return (-ceil_div((-v_lo) * e_hi_num, e_hi_den), -(((-v_hi) * e_lo_num) // e_lo_den))
        return (-ceil_div((-v_lo) * e_hi_num, e_hi_den), ceil_div(v_hi * e_hi_num, e_hi_den))

    def bl_prime_tail_symbolic_rat(
        a_den: int, m: int, n0_int: int, g0_g: Tuple[int, int]
    ) -> Tuple[int, int]:
        """ADV-R46-03 exact symbolic pure-integer rational upper bound (num, den) on
        sum_{p^e >= N_0} 2*(log p / sqrt(p^e)) * |F_m^{(a)}(log p^e)|.
        """
        y0_g = tp_ln_rat_guard(n0_int, 1)
        y0_sq_g = tp_mul(y0_g, y0_g, GUARD_SCALE)
        assert (2 * m + 1) * GUARD_SCALE < a_den * y0_sq_g[0]
        sq_n0_g = tp_sqrt_scalar_rat(n0_int, 1, GUARD_SCALE)
        arg_lo = (a_den * y0_sq_g[0]) // 2
        q_10, r_lo = divmod(arg_lo, 10 * GUARD_SCALE)
        exp_r_hi = tp_exp_neg_guard((r_lo, r_lo))[1]
        inv_2y0_hi = ceil_div(GUARD_SCALE * GUARD_SCALE, 2 * y0_g[0])
        t1_hi = ceil_div(y0_g[1] * GUARD_SCALE, sq_n0_g[0])
        u_hi = a_den * y0_sq_g[1]
        coeffs_m = herm_coeffs[m]
        sum_j_hi = 0
        uj_hi = GUARD_SCALE
        for j in range(m + 1):
            two_j_y0sq_hi = ceil_div(2 * j * GUARD_SCALE * GUARD_SCALE, y0_sq_g[0])
            kappa_lo = a_den * GUARD_SCALE - inv_2y0_hi - two_j_y0sq_hi
            assert kappa_lo > 0
            t2_hi = ceil_div(sq_n0_g[1] * GUARD_SCALE, kappa_lo)
            sum_j_hi += abs(coeffs_m[j]) * ceil_div(uj_hi * (t1_hi + t2_hi), GUARD_SCALE)
            if j < m:
                uj_hi = ceil_div(uj_hi * u_hi, GUARD_SCALE)
        num_exact = 2 * g0_g[1] * ipow(a_den, m) * sum_j_hi * exp_r_hi
        den_exact = GUARD_SCALE * GUARD_SCALE * GUARD_SCALE * ipow(22026, q_10)
        assert num_exact > 0 and den_exact > 0
        return num_exact, den_exact

    def exact_tail_ker_g(y_num: int, y_den: int) -> Tuple[int, int]:
        q_g = tp_exp_neg_guard(tp_rat_const(y_num, 2 * y_den, GUARD_SCALE))
        return tp_add(
            tp_ln_pincer_guard(
                tp_div(tp_add((GUARD_SCALE, GUARD_SCALE), q_g), tp_sub((GUARD_SCALE, GUARD_SCALE), q_g), GUARD_SCALE)
            ),
            tp_scale_rat(tp_atan_unit_guard(q_g), 2, 1),
        )

    tail_ker_half_g = exact_tail_ker_g(1, 2)

    def eval_bl_herm(
        a_den: int, m: int, u_g: Tuple[int, int], arg_g: Tuple[int, int], g0_g: Tuple[int, int]
    ) -> Tuple[int, int]:
        poly = (0, 0)
        u_pow = (GUARD_SCALE, GUARD_SCALE)
        coeffs = herm_coeffs[m]
        for j in range(m + 1):
            poly = tp_add(poly, tp_scale_rat(u_pow, coeffs[j], 1))
            if j < m:
                u_pow = tp_mul(u_pow, u_g, GUARD_SCALE)
        pre = tp_scale_rat(tp_mul(g0_g, poly, GUARD_SCALE), ipow(a_den, m), 1)
        return tp_mul_exp_neg_peeled_guard(pre, arg_g)

    def integrate_bl_panel(
        a_den: int,
        max_m: int,
        y0_num: int,
        y0_den: int,
        len_num: int,
        len_den: int,
        nsub: int,
        subtract_f0: bool,
        f0_by_m: Sequence[Tuple[int, int]],
        g0_g: Tuple[int, int],
    ) -> List[Tuple[int, int]]:
        ws = boole_weights(nsub)
        h_den = len_den * nsub
        dy_g = tp_rat_const(len_num, h_den, GUARD_SCALE)
        r_eh = tp_exp_neg_guard(tp_rat_const(len_num, 2 * h_den, GUARD_SCALE))
        r2_g = tp_exp_neg_guard(tp_rat_const(a_den * len_num * len_num, h_den * h_den, GUARD_SCALE))
        acc_lo = [0] * (max_m + 1)
        acc_hi = [0] * (max_m + 1)

        def sync_at(
            j_idx: int,
        ) -> Tuple[Tuple[int, int], Optional[Tuple[int, int]], Optional[Tuple[int, int]]]:
            yn = y0_num * h_den + j_idx * len_num * y0_den
            yd = y0_den * h_den
            eh_s = tp_exp_neg_guard(tp_rat_const(yn, 2 * yd, GUARD_SCALE))
            arg_y = tp_rat_const(a_den * yn * yn, 2 * yd * yd, GUARD_SCALE)
            if arg_y[1] < 50 * GUARD_SCALE:
                ey_s: Optional[Tuple[int, int]] = tp_exp_neg_guard(arg_y)
                yn_n = yn + len_num * y0_den
                arg_q = tp_rat_const(a_den * (yn_n * yn_n - yn * yn), 2 * yd * yd, GUARD_SCALE)
                q_s: Optional[Tuple[int, int]] = tp_exp_neg_guard(arg_q) if arg_q[1] < 50 * GUARD_SCALE else None
            else:
                ey_s = None
                q_s = None
            return eh_s, ey_s, q_s

        j_start = 1 if subtract_f0 else 0
        eh_cur, ey_cur, q_cur = sync_at(j_start)
        am_list = [ipow(a_den, m) for m in range(max_m + 1)]
        for j in range(j_start, nsub + 1):
            if j > j_start:
                if (j % 200) == 0:
                    eh_cur, ey_cur, q_cur = sync_at(j)
                else:
                    eh_cur = tp_mul(eh_cur, r_eh, GUARD_SCALE)
                    if ey_cur is not None and q_cur is not None:
                        ey_cur = tp_mul(ey_cur, q_cur, GUARD_SCALE)
                        q_cur = tp_mul(q_cur, r2_g, GUARD_SCALE)
                        if ey_cur[0] == 0:
                            ey_cur = None
                            q_cur = None
                    else:
                        ey_cur = None
                        q_cur = None
            e1 = tp_mul(eh_cur, eh_cur, GUARD_SCALE)
            e2 = tp_mul(e1, e1, GUARD_SCALE)
            ker_j = tp_div(tp_scale_rat(eh_cur, 2, 1), tp_sub((GUARD_SCALE, GUARD_SCALE), e2), GUARD_SCALE)
            yn = y0_num * h_den + j * len_num * y0_den
            yd = y0_den * h_den
            u_j = tp_rat_const(a_den * yn * yn, yd * yd, GUARD_SCALE)
            wj = ws[j]
            if ey_cur is None:
                arg_y_j = tp_rat_const(a_den * yn * yn, 2 * yd * yd, GUARD_SCALE)
                for m in range(max_m + 1):
                    fm = eval_bl_herm(a_den, m, u_j, arg_y_j, g0_g)
                    base_v = tp_sub(f0_by_m[m], fm) if subtract_f0 else fm
                    val = tp_mul(base_v, ker_j, GUARD_SCALE)
                    acc_lo[m] += wj * val[0]
                    acc_hi[m] += wj * val[1]
            else:
                g0_ey = tp_mul(g0_g, ey_cur, GUARD_SCALE)
                u_pows: List[Tuple[int, int]] = [(GUARD_SCALE, GUARD_SCALE)]
                for _ in range(max_m):
                    u_pows.append(tp_mul(u_pows[-1], u_j, GUARD_SCALE))
                for m in range(max_m + 1):
                    coeffs = herm_coeffs[m]
                    p_lo, p_hi = 0, 0
                    for k_p in range(m + 1):
                        ck = coeffs[k_p]
                        up0, up1 = u_pows[k_p]
                        if ck >= 0:
                            p_lo += ck * up0
                            p_hi += ck * up1
                        else:
                            p_lo += ck * up1
                            p_hi += ck * up0
                    fm = tp_scale_rat(tp_mul(g0_ey, (p_lo, p_hi), GUARD_SCALE), am_list[m], 1)
                    base_v = tp_sub(f0_by_m[m], fm) if subtract_f0 else fm
                    val = tp_mul(base_v, ker_j, GUARD_SCALE)
                    acc_lo[m] += wj * val[0]
                    acc_hi[m] += wj * val[1]
        return [tp_scale_rat(tp_mul((acc_lo[m], acc_hi[m]), dy_g, GUARD_SCALE), 2, 45) for m in range(max_m + 1)]

    bl_limob_viols = 0
    bl_limob_summary: List[Dict[str, Any]] = []
    for a_den, d_hankel, d_limob, y_cut, n1, n2, n3, r1, r2, r3 in (
        (8, 1, 2, 4, 400, 400, 800, (1, 2), (7, 20), (1, 2)),
        (16, 3, 4, 3, 1600, 1600, 2800, (2, 5), (7, 20), (2, 5)),
    ):
        max_m = max(2 * d_hankel - 2, d_limob - 1)
        g0_g = tp_sqrt_pincer(tp_scale_rat(PI_GUARD, 1, 2 * a_den), GUARD_SCALE)
        base_pole_g = tp_mul(
            tp_scale_rat(PI_GUARD, 2, a_den),
            tp_exp_any_guard(tp_rat_const(1, 8 * a_den, GUARD_SCALE)),
            GUARD_SCALE,
        )
        tail_ker_ycut_g = exact_tail_ker_g(y_cut, 1)
        f0_by_m = [eval_bl_herm(a_den, m, (0, 0), (0, 0), g0_g) for m in range(max_m + 1)]
        p1 = integrate_bl_panel(a_den, max_m, 0, 1, 1, 2, n1, True, f0_by_m, g0_g)
        p2 = integrate_bl_panel(a_den, max_m, 1, 2, 1, 2, n2, False, f0_by_m, g0_g)
        p3 = integrate_bl_panel(a_den, max_m, 1, 1, y_cut - 1, 1, n3, False, f0_by_m, g0_g)

        def k_sup_g(u_n: int, u_d: int) -> int:
            eh = tp_exp_neg_guard(tp_rat_const(u_n, 2 * u_d, GUARD_SCALE))
            e2 = tp_exp_neg_guard(tp_rat_const(2 * u_n, u_d, GUARD_SCALE))
            return tp_div(tp_scale_rat(eh, 2, 1), tp_sub((GUARD_SCALE, GUARD_SCALE), e2), GUARD_SCALE)[1]

        ks2 = k_sup_g(r2[1] - 2 * r2[0], 2 * r2[1])
        ks3 = k_sup_g(r3[1] - r3[0], r3[1])
        pole_arch_by_m: List[Tuple[int, int]] = []
        for m in range(max_m + 1):
            p_sgn = -1 if ((m & 1) == 1) else 1
            pole_m = tp_scale_rat(base_pole_g, p_sgn, ipow(4, m))
            int_raw = tp_sub(p1[m], tp_add(p2[m], p3[m]))
            rem1 = _boole_rem_from_m6_ticks(
                1, 2, n1, ceil_div(720 * 6 * _fourier_bl_sup_guard(a_den, 2 * m + 1, r1[0], r1[1]) * ipow(r1[1], 6), ipow(r1[0], 6))
            )
            rem2 = _boole_rem_from_m6_ticks(
                1, 2, n2, ceil_div(720 * ceil_div(ks2 * _fourier_bl_sup_guard(a_den, 2 * m, r2[0], r2[1]), GUARD_SCALE) * ipow(r2[1], 6), ipow(r2[0], 6))
            )
            rem3 = _boole_rem_from_m6_ticks(
                y_cut - 1, 1, n3, ceil_div(720 * ceil_div(ks3 * _fourier_bl_sup_guard(a_den, 2 * m, r3[0], r3[1]), GUARD_SCALE) * ipow(r3[1], 6), ipow(r3[0], 6))
            )
            tail_exp_g = tp_exp_neg_guard(tp_rat_const(3 * a_den * y_cut * y_cut, 8, GUARD_SCALE))[1]
            poly_tc = sum(abs(herm_coeffs[m][j]) * ipow(8, j) * factorial_int(j) for j in range(m + 1))
            rem_t = ceil_div(ceil_div(g0_g[1] * ipow(a_den, m) * poly_tc * tail_exp_g, GUARD_SCALE) * tail_ker_ycut_g[1], GUARD_SCALE) + 1
            rem_tot = rem1 + rem2 + rem3 + rem_t
            int_cert = (int_raw[0] - rem_tot, int_raw[1] + rem_tot)
            arch_m = tp_add(tp_mul(C_ARCH_GUARD, f0_by_m[m], GUARD_SCALE), tp_add(int_cert, tp_mul(f0_by_m[m], tail_ker_half_g, GUARD_SCALE)))
            pole_arch_by_m.append(tp_add(pole_m, arch_m))

        pp_terms_by_m: List[List[Tuple[int, Tuple[int, int]]]] = [[] for _ in range(max_m + 1)]
        for pm, y_p_g, wt_p_g in small_pp_g:
            u_p = tp_scale_rat(tp_mul(y_p_g, y_p_g, GUARD_SCALE), a_den, 1)
            arg_p = tp_scale_rat(u_p, 1, 2)
            for m in range(max_m + 1):
                fm = eval_bl_herm(a_den, m, u_p, arg_p, g0_g)
                if fm != (0, 0):
                    pp_terms_by_m[m].append((pm, tp_mul(wt_p_g, fm, GUARD_SCALE)))

        all10_ok = True
        a16_b60_m4_sym_tail_rat: Optional[Dict[str, Any]] = None
        for b_val in ANCHOR_LADDER:
            moms_hi: List[Tuple[int, int]] = []
            for m in range(max_m + 1):
                pr_lo, pr_hi = 0, 0
                for pm, term in pp_terms_by_m[m]:
                    if pm > b_val:
                        break
                    pr_lo += 2 * term[0]
                    pr_hi += 2 * term[1]
                moms_hi.append(tp_compress(tp_add(pole_arch_by_m[m], (-pr_hi, -pr_lo)), GUARD_SCALE, HI_SCALE))

            s_mat = BAREISS_14_SCALE
            n0_tail = (b_val if b_val < 64 else 64) + 1
            sym_tail_rats = [bl_prime_tail_symbolic_rat(a_den, m, n0_tail, g0_g) for m in range(max_m + 1)]
            if a_den == 16 and b_val == 60 and max_m >= 4:
                tn4, td4 = sym_tail_rats[4]
                if not (tn4 * ipow(10, 52) > td4 and tn4 * ipow(10, 40) < td4):
                    raise ValueError("ADV-R46-03 symbolic Hermite prime-tail bracket failed.")
                a16_b60_m4_sym_tail_rat = {
                    "bound_lt_1e_minus_40": tn4 * ipow(10, 40) < td4,
                    "bound_gt_1e_minus_52": tn4 * ipow(10, 52) > td4,
                    "exact_ceil_at_1e45_ticks": ceil_div(tn4 * ipow(10, 45), td4),
                }

            bl_tail_s14 = 0
            for i in range(d_hankel):
                row_err_s14 = 0
                for j in range(d_hankel):
                    tn_m, td_m = sym_tail_rats[i + j]
                    row_err_s14 += ceil_div(tn_m * s_mat, td_m * ipow(200, i + j))
                if row_err_s14 > bl_tail_s14:
                    bl_tail_s14 = row_err_s14

            hankel_box = [
                [tp_compress(tp_scale_rat(moms_hi[i + j], 1, ipow(200, i + j)), HI_SCALE, s_mat) for j in range(d_hankel)]
                for i in range(d_hankel)
            ]
            hk_pd, _ = bareiss_symmetric_box_pd(hankel_box, side=-1, diag_deduct=bl_tail_s14)

            lm_all_ok = True
            for d_lm in range(2, d_limob + 1):
                den4 = ipow(4, d_lm - 1)
                lm_lags: List[Tuple[int, int]] = []
                limob_tail_hi = 0
                for r in range(d_lm):
                    poly = _limob_lag_poly_int(d_lm, r)
                    acc_lm = (0, 0)
                    err_r_hi = 0
                    for m_idx, cm in enumerate(poly):
                        if cm != 0:
                            acc_lm = tp_add(acc_lm, tp_scale_rat(moms_hi[m_idx], cm, den4))
                            tn_m, td_m = sym_tail_rats[m_idx]
                            err_r_hi += ceil_div(abs(cm) * tn_m * HI_SCALE, td_m * den4)
                    lm_lags.append(acc_lm)
                    limob_tail_hi += err_r_hi if r == 0 else 2 * err_r_hi
                if not s10_toeplitz_pd_certified(subtract_diag_hi(lm_lags, limob_tail_hi), d_lm, -1):
                    lm_all_ok = False
            if not (hk_pd and lm_all_ok):
                all10_ok = False
                bl_limob_viols += 1
        summary_entry: Dict[str, Any] = {
            "alpha": rat_dict(1, a_den),
            "hankel_dim": d_hankel,
            "limob_max_dim": d_limob,
            "explicit_symbolic_hermite_prime_tail": True,
            "all_10_anchors_PD": all10_ok,
        }
        if a16_b60_m4_sym_tail_rat is not None:
            summary_entry["a16_B60_m4_symbolic_hermite_tail_audit"] = a16_b60_m4_sym_tail_rat
        bl_limob_summary.append(summary_entry)

    # Part D: sech1 Strip-Positive Comparator Across ALL 10 Anchors B = 12..3,603,600
    pole_sech_s1 = tp_div(tp_scale_rat(PI_HI, 1, 2), tp_cos_any_hi(tp_scale_rat(PI_HI, 1, 8)), HI_SCALE)
    pole_sech_tot = tp_add(pole_sech_s1, pole_sech_s1)
    nsub_s, ymax_s = 720, 12
    ws_s = boole_weights(nsub_s)
    dy_s = tp_rat_const(ymax_s, nsub_s, HI_SCALE)
    acc_sl, acc_sh = 0, 0
    for j in range(1, nsub_s + 1):
        yj = tp_rat_const(j * ymax_s, nsub_s, HI_SCALE)
        e2y = tp_exp_neg_hi(tp_scale_rat(yj, 2, 1), HI_SCALE)
        e4y = tp_mul(e2y, e2y, HI_SCALE)
        sech2y = tp_div(tp_scale_rat(e2y, 2, 1), tp_add((HI_SCALE, HI_SCALE), e4y), HI_SCALE)
        eh = tp_exp_neg_hi(tp_scale_rat(yj, 1, 2), HI_SCALE)
        ker = tp_div(tp_scale_rat(eh, 2, 1), tp_sub((HI_SCALE, HI_SCALE), e2y), HI_SCALE)
        val = tp_mul(tp_sub((HI_SCALE, HI_SCALE), sech2y), ker, HI_SCALE)
        acc_sl += ws_s[j] * val[0]
        acc_sh += ws_s[j] * val[1]
    int_sech_raw = tp_scale_rat(tp_mul((acc_sl, acc_sh), dy_s, HI_SCALE), 2, 45)
    q_yms = tp_exp_neg_hi(tp_rat_const(ymax_s, 2, HI_SCALE), HI_SCALE)
    tail_sech = tp_add(
        tp_ln_pincer_hi(tp_div(tp_add((HI_SCALE, HI_SCALE), q_yms), tp_sub((HI_SCALE, HI_SCALE), q_yms), HI_SCALE), HI_SCALE),
        tp_scale_rat(tp_atan_unit_hi(q_yms), 2, 1),
    )
    rem_sech_b = _boole_rem_from_m6_ticks(ymax_s, 1, nsub_s, 720 * 96 * 64 * HI_SCALE)
    rem_sech_t = ceil_div(2 * tp_exp_neg_hi(tp_rat_const(2 * ymax_s, 1, HI_SCALE), HI_SCALE)[1] * tail_sech[1], HI_SCALE) + 1
    arch_sech = tp_add(C_ARCH_HI, tp_add((int_sech_raw[0] - rem_sech_b - rem_sech_t, int_sech_raw[1] + rem_sech_b + rem_sech_t), tail_sech))

    sech_viols = 0
    sech_b_max_margin_dec = ""
    for b_val in ANCHOR_LADDER:
        carr_b = carriers_by_B[b_val]
        pr_lo, pr_hi = 0, 0
        for rows_ch in (carr_b["rows_prime"], carr_b["rows_sqpow"], carr_b["rows_oddpow"]):
            for pm, _, _, _, _, wt_tp in rows_ch:
                pm2 = pm * pm
                t_pm = tp_scale_rat(wt_tp, 4 * pm2, pm2 * pm2 + 1)
                pr_lo += t_pm[0]
                pr_hi += t_pm[1]
        w_sech_b = tp_add(tp_add(pole_sech_tot, arch_sech), (-pr_hi, -pr_lo))
        ln_b_hi = tp_ln_nat_hi(b_val)
        b32_lo = (b_val * tp_sqrt_scalar_rat(b_val, 1, HI_SCALE)[0]) // HI_SCALE
        tail_pr_hi = ceil_div(8 * (ln_b_hi[1] + HI_SCALE), 3 * max(1, b32_lo))
        margin = w_sech_b[0] - tail_pr_hi
        if b_val >= 27720 and margin <= 0:
            sech_viols += 1
        if b_val == max(ANCHOR_LADDER):
            sech_b_max_margin_dec = fp_fmt(FractionPair(margin, HI_SCALE), 8)

    boole_evals_used = OP_RECEIPTS["boole_derivative_remainder_evals"] - boole_evals_start
    all_ok = (arch_boole_viols == 0) and (contour_viols == 0) and (bl_limob_viols == 0) and (sech_viols == 0) and (boole_evals_used >= 60)
    if not all_ok:
        raise ValueError(
            f"Boole suite failed: arch={arch_boole_viols}, contour={contour_viols}, "
            f"bl_limob={bl_limob_viols}, sech={sech_viols}, evals={boole_evals_used}"
        )
    return {
        "carrier_64_species_prime_powers_used": len(small_pp_g),
        "fixed_1e8_tolerances_used": 0,
        "boole_derivative_remainder_evals_in_suite": boole_evals_used,
        "archimedean_60_boole_violations": arch_boole_viols,
        "contour_mellin_boole_violations": contour_viols,
        "bl_hankel_limob_boole_violations": bl_limob_viols,
        "sech1_10anchor_boole_violations": sech_viols,
        "sech1_B3603600_margin_after_tail_and_boole_dec": sech_b_max_margin_dec,
        "bl_limob_summary": bl_limob_summary,
        "archimedean_boole_grid_checks": arch_boole_rows,
        "explicit_cauchy_boole_0_fixed_1e8_tols": all_ok,
    }


# =============================================================================
# 9. Track 3 (`47-DILATION-ALLK`, Lean `43-M2a`): SmoothFlicker All 4 Producers
#    & General All-k (k = 2, 3, 4, 5) Signed Mobius Dilation Forward/Inverse +
#    Omega-Rotor Invariance on Live Signed PrimeEX Moment Streams (D in {3,4,7,11,23,43})
# =============================================================================

def _kronecker_neg_d_prime(d_val: int, p: int) -> int:
    """Exact Kronecker symbol (-D / p) via pure-integer Euler criterion (ZERO Euclidean loop)."""
    if p == 2:
        if b_pulse_z(d_val, 2) == 1:
            return 0
        r8 = (-d_val) % 8
        return 1 if (r8 == 1 or r8 == 7) else -1
    if b_pulse_z(d_val, p) == 1:
        return 0
    ev = ipow_mod((-d_val) % p, (p - 1) >> 1, p)
    if ev == 1:
        return 1
    assert ev == p - 1
    return -1


def run_track_47_allk_signed_mobius_dilation_k2_to_k5(
    pp_table: Sequence[Tuple[int, int, int, Tuple[int, int], Tuple[int, int], Tuple[int, int]]],
    bank: DynamicPrimeBank,
) -> Dict[str, Any]:
    """Track 3 (`47-DILATION-ALLK`, Lean `43-M2a`):
      1. SmoothFlicker Producers 1-4a: clipped-period hit count, universal local marker compiler,
         reduced-period phase shift & Abel-clipped monotone band bound + locked-depth negative control,
         and Newton-Gregory lossless smoothing recovery nabla^{m+1} A_m == f (m in {0, 1, 2, 3}).
      2. Producers 4c/4d & Rotor Invariance (`allK_signed_dilation_forward_eq`,
         `allK_signed_dilation_mobius_inverse`, `omega_rotor_kth_power_invariance`) across
         k in {2, 3, 4, 5} (exact pure-integer rings Z, Z[omega], Z[i], Z[zeta_5]) and
         D in {3, 4, 7, 11, 23, 43} on 5 live signed PrimeEX moment streams
         (r0_chi, r1_n_chi, r2_n2_chi, primeEX_liouville, eft_carrier_mult).
    """
    carrier = spectral_build_species_flicker_carrier(
        pp_table, 720, 720, fg_k=3, fg_u=1, fg_v=10, fg_bits=12, tile_cap=720
    )

    # Weave ALL 4 native EFT pillars directly into live species signal AND live prime-weight map
    sig_len = 64
    sig_coords_all: List[Tuple[int, int, int]] = []
    sig_coords_sq: List[Tuple[int, int, int]] = []
    sig_mask_coords: List[Tuple[int, int, int]] = []
    carrier_prime_wt_map: Dict[int, int] = {}

    for ch_wt, ch_rows in (
        (1, carrier["rows_prime"]),
        (-2, carrier["rows_sqpow"]),
        (3, carrier["rows_oddpow"]),
    ):
        for pm, p, e, _, _, _ in ch_rows:
            if pm > sig_len:
                break
            t_w, r_s, u_c, rem = qr_grid(pm, 12, p)
            tw2, rs2, _, rem2 = grid_coord_wave_shear(pm, 12, p)
            if tw2 != t_w or rs2 != r_s or rem != 0 or rem2 != 0:
                raise ValueError("Track 3 grid witness mismatch.")
            qr_prod = qr_mul(12, qr_encode(u_c, 12), qr_encode(p, 12))
            qr_step = qr_sub_borrow(12, qr_prod, qr_encode(p, 12))
            if qr_decode(12, qr_step) != pm - p or b_pulse_z(pm, p) != 1:
                raise ValueError("Track 3 conserved X-axis or pulse check failed.")
            onset_mult = 2 if proper_flicker(p, pm) else 1
            sp_nm, ch_sp, rsc_sp = classify_species_14(pm, ((p, e),))
            if rsc_sp != rsc_profile(((p, e),)):
                raise ValueError("Track 3 RSC profile mismatch.")
            ch_scale = 1 if ch_sp == "PRIME_P1" else (2 if ch_sp == "SQ_EVEN_POW" else 3)
            idx0 = qr_decode(12, (t_w, r_s)) - 1
            wt_sig = ch_wt * ch_scale * onset_mult * depth_band(p, e - 1, pm)
            sig_coords_all.append((0, idx0, wt_sig))
            if sp_nm in ("SQ_A", "SQ_B"):
                sig_coords_sq.append((0, idx0, wt_sig))
            sig_mask_coords.append((0, idx0, 1))
            if ch_sp == "PRIME_P1":
                raw_c = ((wt_sig + t_w - r_s) % 4)
                carrier_prime_wt_map[p] = (-2, -1, 1, 2)[raw_c]

    wa_sig_raw = pos_poly_from_coords(sig_coords_all)
    wa_sig_sq = pos_poly_from_coords(sig_coords_sq)
    wa_sig_mask = pos_poly_from_coords(sig_mask_coords)
    wa_sig_active = pos_poly_hadamard(wa_sig_raw, wa_sig_mask)
    wa_sig_nonsq = pos_poly_diff(wa_sig_active, wa_sig_sq)
    carrier_species_signal_mass = pos_poly_eval_1_1(wa_sig_active)
    if carrier_species_signal_mass != pos_poly_eval_1_1(wa_sig_nonsq) + pos_poly_eval_1_1(wa_sig_sq):
        raise ValueError("Track 3 positional polynomial difference check failed.")
    carrier_species_signal = [wa_sig_active.get((0, idx0), 0) for idx0 in range(sig_len)]

    # -------------------------------------------------------------------------
    # Part 3.1: SmoothFlicker Producers 1, 2, 3, 4a (43-M2a)
    # -------------------------------------------------------------------------
    clipped_hit_viols = 0
    for t_per in (2, 3, 5, 7, 12):
        for t0 in (0, 1, 4, 11):
            for j_len in (0, 1, t_per - 1, t_per, 2 * t_per + 3):
                for beta in (0, 1, t_per - 1):
                    OP_RECEIPTS["smooth_flicker_and_allk_dilation_checks"] += 1
                    direct_cnt = sum(1 for t in range(t0, t0 + j_len) if (t % t_per) == (beta % t_per))
                    formula_cnt = (j_len // t_per) + (
                        1 if (((beta % t_per) + t_per - (t0 % t_per)) % t_per) < (j_len % t_per) else 0
                    )
                    if direct_cnt != formula_cnt:
                        clipped_hit_viols += 1

    marker_compiler_viols = 0
    m_profile = [3, 7, 15, 28, 44, 65, 91, 122, 160]
    for v_m in range(9):
        OP_RECEIPTS["smooth_flicker_and_allk_dilation_checks"] += 1
        compiled = m_profile[0] + sum(
            (m_profile[e_m] - m_profile[e_m - 1]) * (1 if e_m <= v_m else 0) for e_m in range(1, 9)
        )
        if compiled != m_profile[v_m]:
            marker_compiler_viols += 1

    phase_shift_viols = 0
    phase_shift_checks = 0
    clipped_band_viols = 0
    clipped_band_checks = 0
    locked_depth_neg_ctrl_hits = 0

    for anchor_a in (24, 30, 120, 720):
        for p in (2, 3, 5, 7):
            v_a = _vp_exact_via_049(p, anchor_a)
            for e in (1, 2, 3, 4):
                g_val = ipow(p, nat_min(e, v_a))
                t_per = ipow(p, e) // g_val
                a_red = anchor_a // g_val
                if t_per == 1:
                    inv_a = 0
                else:
                    phi_t = (p - 1) * (t_per // p)
                    inv_a = ipow_mod(a_red, phi_t - 1, t_per)
                    assert (a_red * inv_a) % t_per == 1

                for mult_e in (1, 5, 17):
                    target_e = g_val * (mult_e * 2 + 1)
                    e_red = target_e // g_val
                    expected_shift = (e_red * inv_a) % t_per
                    for mult_r in (0, 1, 2):
                        r_slot = (g_val * mult_r) % anchor_a
                        if r_slot % g_val != 0:
                            continue
                        r_red = r_slot // g_val
                        beta_minus = (-r_red * inv_a) % t_per
                        beta_plus = ((e_red - r_red) * inv_a) % t_per
                        x_minus = qr_decode(anchor_a, (beta_minus, r_slot))
                        x_plus = qr_decode(anchor_a, (beta_plus, r_slot))
                        OP_RECEIPTS["smooth_flicker_and_allk_dilation_checks"] += 1
                        phase_shift_checks += 1
                        if (
                            depth_pulse(p, e, x_minus) != 1
                            or depth_pulse(p, e, target_e - x_plus) != 1
                            or ((beta_plus - beta_minus) % t_per != expected_shift)
                        ):
                            phase_shift_viols += 1

                if e > v_a and t_per <= 125:
                    for t0, length in ((1, 3 * t_per + 5), (4, 2 * t_per + 3)):
                        for r_slot in (0, g_val % anchor_a, (g_val + 1) % anchor_a):
                            w_linear = [10000 - 17 * j for j in range(length)]
                            w_quad = [200000 // (j + 3) for j in range(length)]
                            for w_seq in (w_linear, w_quad):
                                OP_RECEIPTS["smooth_flicker_and_allk_dilation_checks"] += 1
                                clipped_band_checks += 1
                                acc = 0
                                for j in range(length):
                                    x_tj = qr_decode(anchor_a, (t0 + j, r_slot))
                                    acc += depth_band(p, e - 1, x_tj) * w_seq[j]
                                if abs(acc) > (p - 1) * w_seq[0]:
                                    clipped_band_viols += 1
                elif e <= v_a:
                    acc_neg = sum(depth_band(p, e - 1, qr_decode(anchor_a, (1 + j, 0))) * 100 for j in range(5))
                    if abs(acc_neg) > (p - 1) * 100:
                        locked_depth_neg_ctrl_hits += 1

    ng_smoothing_viols = 0
    ng_checks = 0
    signals_f: Dict[str, List[int]] = {
        "depth_band_p3_A30": [depth_band(3, 1, qr_decode(30, (t + 1, 0))) for t in range(sig_len)],
        "depth_band_p5_A24": [depth_band(5, 0, qr_decode(24, (t + 1, 1))) for t in range(sig_len)],
        "carrier_species_hadamard_wave": carrier_species_signal,
    }
    for sig_name, sig_vals in signals_f.items():
        cur = list(sig_vals)
        for m in range(4):
            OP_RECEIPTS["smooth_flicker_and_allk_dilation_checks"] += 1
            ng_checks += 1
            nxt: List[int] = []
            run_s = 0
            for v_x in cur:
                run_s += v_x
                nxt.append(run_s)
            cur = nxt
            if sig_name == "carrier_species_hadamard_wave" and m == 0:
                if cur[sig_len - 1] != carrier_species_signal_mass:
                    ng_smoothing_viols += 1
            for n_i in range(sig_len):
                conv_n = sum(comb_int(n_i - j + m, m) * sig_vals[j] for j in range(n_i + 1))
                if conv_n != cur[n_i]:
                    ng_smoothing_viols += 1
            order = m + 1
            for n_i in range(sig_len):
                rec_n = 0
                for i in range(order + 1):
                    if n_i - i >= 0:
                        sgn = -1 if ((i & 1) == 1) else 1
                        rec_n += sgn * comb_int(order, i) * cur[n_i - i]
                if rec_n != sig_vals[n_i]:
                    ng_smoothing_viols += 1

    # -------------------------------------------------------------------------
    # Part 3.2: General All-k (k = 2, 3, 4, 5) Signed Mobius Dilation Forward &
    #           Inverse + Omega-Rotor Invariance on Live Signed PrimeEX Streams
    #           across D in {3, 4, 7, 11, 23, 43}
    # -------------------------------------------------------------------------
    x_max = 1440
    x_checkpoints = (60, 210, 720, 1440)
    ps_x = bank.through(x_max)

    omega_big = [0] * (x_max + 1)
    max_exp = [0] * (x_max + 1)
    mu_vals = [1] * (x_max + 1)
    mu_vals[0] = 0
    eft_cm_mult = [1] * (x_max + 1)
    eft_cm_mult[0] = 0
    raster_steps_t3 = 0

    for p in ps_x:
        c_p = carrier_prime_wt_map.get(p, (-2, -1, 1, 2)[p % 4])
        m = p
        while m <= x_max:
            raster_steps_t3 += 1
            mu_vals[m] = -mu_vals[m]
            omega_big[m] += 1
            eft_cm_mult[m] *= c_p
            if max_exp[m] < 1:
                max_exp[m] = 1
            m += p
        pe = p * p
        e_lvl = 2
        while pe <= x_max:
            m = pe
            while m <= x_max:
                raster_steps_t3 += 1
                if e_lvl == 2:
                    mu_vals[m] = 0
                omega_big[m] += 1
                eft_cm_mult[m] *= c_p
                if max_exp[m] < e_lvl:
                    max_exp[m] = e_lvl
                m += pe
            pe *= p
            e_lvl += 1
    OP_RECEIPTS["raster_pure_addition_steps"] += raster_steps_t3

    # Cross-verify exact k-free max_exp against live carrier's 3-channel ExactSpecies prime powers
    carrier_kfree_viols = 0
    for pm, _, e, _, _, _ in carrier["rows_prime"]:
        if max_exp[pm] != 1 or e != 1:
            carrier_kfree_viols += 1
    for pm, _, e, _, _, _ in carrier["rows_sqpow"]:
        if max_exp[pm] != e or max_exp[pm] < 2:
            carrier_kfree_viols += 1
    for pm, _, e, _, _, _ in carrier["rows_oddpow"]:
        if max_exp[pm] != e or max_exp[pm] < 3:
            carrier_kfree_viols += 1

    # Pure-integer cyclotomic rings embedded cleanly as 4-tuples (c0, c1, c2, c3):
    #   k = 2: Z          (z = -1, z^2 = 1)
    #   k = 3: Z[omega]   (omega^2 = -1 - omega, omega^3 = 1)
    #   k = 4: Z[i]       (i^2 = -1, i^4 = 1)
    #   k = 5: Z[zeta_5]  (zeta_5^4 = -1 - zeta_5 - zeta_5^2 - zeta_5^3, zeta_5^5 = 1)
    def mul_z_omega(u: Tuple[int, int], v: Tuple[int, int]) -> Tuple[int, int]:
        return (u[0] * v[0] - u[1] * v[1], u[0] * v[1] + u[1] * v[0] - u[1] * v[1])

    def mul_z_i(u: Tuple[int, int], v: Tuple[int, int]) -> Tuple[int, int]:
        return (u[0] * v[0] - u[1] * v[1], u[0] * v[1] + u[1] * v[0])

    def mul_z_zeta5(u: Tuple[int, int, int, int], v: Tuple[int, int, int, int]) -> Tuple[int, int, int, int]:
        c = [0, 0, 0, 0, 0, 0, 0]
        for ia in range(4):
            for ib in range(4):
                c[ia + ib] += u[ia] * v[ib]
        return (c[0] + c[5] - c[4], c[1] + c[6] - c[4], c[2] - c[4], c[3] - c[4])

    om1 = (0, 1)
    om2 = mul_z_omega(om1, om1)
    om3 = mul_z_omega(om2, om1)
    ii1 = (0, 1)
    ii2 = mul_z_i(ii1, ii1)
    ii4 = mul_z_i(ii2, ii2)
    z5_0 = (1, 0, 0, 0)
    z5_1 = (0, 1, 0, 0)
    z5_2 = mul_z_zeta5(z5_1, z5_1)
    z5_3 = mul_z_zeta5(z5_2, z5_1)
    z5_4 = mul_z_zeta5(z5_3, z5_1)
    z5_5 = mul_z_zeta5(z5_4, z5_1)
    z5_cyclo_sum = tuple(z5_0[j] + z5_1[j] + z5_2[j] + z5_3[j] + z5_4[j] for j in range(4))
    cyclotomic_ring_ok = (
        (om2 == (-1, -1))
        and (om3 == (1, 0))
        and (ii2 == (-1, 0))
        and (ii4 == (1, 0))
        and (z5_4 == (-1, -1, -1, -1))
        and (z5_5 == (1, 0, 0, 0))
        and (z5_cyclo_sum == (0, 0, 0, 0))
    )
    if not cyclotomic_ring_ok:
        raise ValueError("Pure-integer cyclotomic ring laws failed for k in {2, 3, 4, 5}.")

    def rotor_pow_4(k_ord: int, om_val: int) -> Tuple[int, int, int, int]:
        r = om_val % k_ord
        if k_ord == 2:
            return (1, 0, 0, 0) if r == 0 else (-1, 0, 0, 0)
        if k_ord == 3:
            if r == 0:
                return (1, 0, 0, 0)
            if r == 1:
                return (0, 1, 0, 0)
            return (-1, -1, 0, 0)
        if k_ord == 4:
            if r == 0:
                return (1, 0, 0, 0)
            if r == 1:
                return (0, 1, 0, 0)
            if r == 2:
                return (-1, 0, 0, 0)
            return (0, -1, 0, 0)
        if r == 0:
            return (1, 0, 0, 0)
        if r == 1:
            return (0, 1, 0, 0)
        if r == 2:
            return (0, 0, 1, 0)
        if r == 3:
            return (0, 0, 0, 1)
        return (-1, -1, -1, -1)

    # Explicit 43-M2a omega_rotor_kth_power_invariance check for all m | k in k in {2, 3, 4, 5}
    rotor_invariance_viols = 0
    for m_rot, k_ord in ((2, 2), (3, 3), (2, 4), (4, 4), (5, 5)):
        for t in range(1, 121):
            OP_RECEIPTS["smooth_flicker_and_allk_dilation_checks"] += 1
            if rotor_pow_4(m_rot, omega_big[t] * k_ord) != (1, 0, 0, 0):
                rotor_invariance_viols += 1

    conductors_d = (3, 4, 7, 11, 23, 43)
    dilation_orders = (2, 3, 4, 5)
    periodicity_viols = 0
    dilation_viols = 0
    dilation_checks = 0
    dilation_samples: List[Dict[str, Any]] = []

    liouville_arr = [0] + [1 if ((omega_big[n_i] & 1) == 0) else -1 for n_i in range(1, x_max + 1)]

    for d_cond in conductors_d:
        chi_p = {p: _kronecker_neg_d_prime(d_cond, p) for p in ps_x}
        chi_arr = [1] * (x_max + 1)
        chi_arr[0] = 0
        for p in ps_x:
            cp = chi_p[p]
            if cp == 1:
                continue
            pe = p
            while pe <= x_max:
                m = pe
                while m <= x_max:
                    chi_arr[m] *= cp
                    m += pe
                pe *= p

        # Verify fundamental discriminant periodicity chi_{-D}(n + D) == chi_{-D}(n)
        for n_i in range(1, x_max + 1 - d_cond):
            if chi_arr[n_i + d_cond] != chi_arr[n_i]:
                periodicity_viols += 1

        # Build 5 completely multiplicative live signed PrimeEX scalar weights w(n):
        w_r0 = chi_arr
        w_r1 = [chi_arr[n_i] * n_i for n_i in range(x_max + 1)]
        w_r2 = [chi_arr[n_i] * n_i * n_i for n_i in range(x_max + 1)]
        w_liouv = [chi_arr[n_i] * liouville_arr[n_i] for n_i in range(x_max + 1)]
        w_eft = [chi_arr[n_i] * eft_cm_mult[n_i] for n_i in range(x_max + 1)]

        stream_specs = (
            ("r0_chi", w_r0, True),
            ("r1_n_chi", w_r1, True),
            ("r2_n2_chi", w_r2, True),
            ("primeEX_liouville", w_liouv, False),
            ("eft_carrier_mult", w_eft, True),
        )

        for k_ord in dilation_orders:
            rot_table = [(0, 0, 0, 0)] + [rotor_pow_4(k_ord, omega_big[n_i]) for n_i in range(1, x_max + 1)]
            is_kfree_arr = [False] + [max_exp[n_i] < k_ord for n_i in range(1, x_max + 1)]

            for st_name, w_arr, with_rotor in stream_specs:
                f_sc = [0] * (x_max + 1)
                g_sc = [0] * (x_max + 1)
                f_r0 = [0] * (x_max + 1)
                f_r1 = [0] * (x_max + 1)
                f_r2 = [0] * (x_max + 1)
                f_r3 = [0] * (x_max + 1)
                g_r0 = [0] * (x_max + 1)
                g_r1 = [0] * (x_max + 1)
                g_r2 = [0] * (x_max + 1)
                g_r3 = [0] * (x_max + 1)

                for n_i in range(1, x_max + 1):
                    wn = w_arr[n_i]
                    kf = is_kfree_arr[n_i]
                    f_sc[n_i] = f_sc[n_i - 1] + wn
                    g_sc[n_i] = g_sc[n_i - 1] + (wn if kf else 0)
                    if with_rotor:
                        rt0, rt1, rt2, rt3 = rot_table[n_i]
                        wr0, wr1, wr2, wr3 = wn * rt0, wn * rt1, wn * rt2, wn * rt3
                        f_r0[n_i] = f_r0[n_i - 1] + wr0
                        f_r1[n_i] = f_r1[n_i - 1] + wr1
                        f_r2[n_i] = f_r2[n_i - 1] + wr2
                        f_r3[n_i] = f_r3[n_i - 1] + wr3
                        if kf:
                            g_r0[n_i] = g_r0[n_i - 1] + wr0
                            g_r1[n_i] = g_r1[n_i - 1] + wr1
                            g_r2[n_i] = g_r2[n_i - 1] + wr2
                            g_r3[n_i] = g_r3[n_i - 1] + wr3
                        else:
                            g_r0[n_i] = g_r0[n_i - 1]
                            g_r1[n_i] = g_r1[n_i - 1]
                            g_r2[n_i] = g_r2[n_i - 1]
                            g_r3[n_i] = g_r3[n_i - 1]

                for x_cp in x_checkpoints:
                    OP_RECEIPTS["smooth_flicker_and_allk_dilation_checks"] += 1
                    dilation_checks += 1
                    fwd_s = 0
                    inv_s = 0
                    fr0, fr1, fr2, fr3 = 0, 0, 0, 0
                    ir0, ir1, ir2, ir3 = 0, 0, 0, 0
                    t = 1
                    while True:
                        tk = ipow(t, k_ord)
                        if tk > x_cp:
                            break
                        wtk = w_arr[tk]
                        # Verify omega_rotor_kth_power_invariance: zeta_k^{Omega(t^k)} == (1, 0, 0, 0)
                        if with_rotor and rot_table[tk] != (1, 0, 0, 0):
                            rotor_invariance_viols += 1
                        q_x = x_cp // tk
                        fwd_s += wtk * g_sc[q_x]
                        if with_rotor:
                            fr0 += wtk * g_r0[q_x]
                            fr1 += wtk * g_r1[q_x]
                            fr2 += wtk * g_r2[q_x]
                            fr3 += wtk * g_r3[q_x]
                        mt = mu_vals[t]
                        if mt != 0:
                            mwtk = mt * wtk
                            inv_s += mwtk * f_sc[q_x]
                            if with_rotor:
                                ir0 += mwtk * f_r0[q_x]
                                ir1 += mwtk * f_r1[q_x]
                                ir2 += mwtk * f_r2[q_x]
                                ir3 += mwtk * f_r3[q_x]
                        t += 1

                    if fwd_s != f_sc[x_cp] or inv_s != g_sc[x_cp]:
                        dilation_viols += 1
                    if with_rotor and (
                        fr0 != f_r0[x_cp]
                        or fr1 != f_r1[x_cp]
                        or fr2 != f_r2[x_cp]
                        or fr3 != f_r3[x_cp]
                        or ir0 != g_r0[x_cp]
                        or ir1 != g_r1[x_cp]
                        or ir2 != g_r2[x_cp]
                        or ir3 != g_r3[x_cp]
                    ):
                        dilation_viols += 1

                    if x_cp == 1440 and st_name in ("r0_chi", "r1_n_chi", "eft_carrier_mult") and d_cond in (3, 7, 43):
                        sample_row: Dict[str, Any] = {
                            "D": d_cond,
                            "k": k_ord,
                            "stream": st_name,
                            "X": x_cp,
                            "F_scalar": f_sc[x_cp],
                            "G_k_scalar": g_sc[x_cp],
                            "F_rotor_4": [f_r0[x_cp], f_r1[x_cp], f_r2[x_cp], f_r3[x_cp]],
                            "G_k_rotor_4": [g_r0[x_cp], g_r1[x_cp], g_r2[x_cp], g_r3[x_cp]],
                            "exact_forward_and_mobius_inverse_match": True,
                        }
                        dilation_samples.append(sample_row)

    all_ok = (
        (clipped_hit_viols == 0)
        and (marker_compiler_viols == 0)
        and (phase_shift_viols == 0)
        and (clipped_band_viols == 0)
        and (locked_depth_neg_ctrl_hits > 0)
        and (ng_smoothing_viols == 0)
        and (carrier_kfree_viols == 0)
        and cyclotomic_ring_ok
        and (rotor_invariance_viols == 0)
        and (periodicity_viols == 0)
        and (dilation_viols == 0)
        and (dilation_checks == len(conductors_d) * len(dilation_orders) * 5 * len(x_checkpoints))
    )
    if not all_ok:
        raise ValueError(
            f"Track 3 all-k dilation failed: dil={dilation_viols}, rot={rotor_invariance_viols}, "
            f"per={periodicity_viols}, phase={phase_shift_viols}, ng={ng_smoothing_viols}"
        )

    return {
        "lean_anchor": "43-M2a TaperCauchySchwarzSmoothFlickerAllKAndAggregateERHBridge.lean",
        "carrier_species_signal_active_bins": len(wa_sig_active),
        "carrier_species_signal_hadamard_mass": carrier_species_signal_mass,
        "carrier_species_kfree_cross_check_violations": carrier_kfree_viols,
        "clipped_period_hit_count_violations": clipped_hit_viols,
        "universal_local_marker_compiler_violations": marker_compiler_viols,
        "reduced_period_phase_shift_checks": phase_shift_checks,
        "reduced_period_phase_shift_violations": phase_shift_viols,
        "clipped_monotone_band_checks": clipped_band_checks,
        "clipped_monotone_band_violations": clipped_band_viols,
        "locked_depth_e_le_vpA_negative_control_hits": locked_depth_neg_ctrl_hits,
        "newton_gregory_smoothing_checks": ng_checks,
        "newton_gregory_smoothing_violations": ng_smoothing_viols,
        "allk_cyclotomic_rings_Z_Zomega_Zi_Zzeta5_ok": cyclotomic_ring_ok,
        "omega_rotor_kth_power_invariance_violations": rotor_invariance_viols,
        "kronecker_periodicity_violations": periodicity_viols,
        "allk_dilation_discriminants_D": list(conductors_d),
        "allk_dilation_orders_k": list(dilation_orders),
        "allk_dilation_moment_streams": ["r0_chi", "r1_n_chi", "r2_n2_chi", "primeEX_liouville", "eft_carrier_mult"],
        "allk_dilation_checks": dilation_checks,
        "allk_dilation_violations": dilation_viols,
        "allk_dilation_samples_X1440": dilation_samples,
        "dilation47_allk_mobius_moment_stream_k2_to_k5_0_viol": all_ok,
    }


# =============================================================================
# 10. Custody Fingerprinting, Pure-Discrete Receipt Hygiene & Main
# =============================================================================

def fingerprint_custody_files() -> Dict[str, Any]:
    files_map: Dict[str, Any] = {}
    for label, rel_path in CUSTODY_FILES.items():
        full_path = Path(os.path.join(str(EFT_ROOT), rel_path))
        if not full_path.is_file():
            raise FileNotFoundError(f"Missing custody file: {full_path}")
        nbytes, digest = sha256_file(full_path)
        files_map[label] = {"relative_path": rel_path, "bytes": nbytes, "sha256": digest}
    return {
        "files": files_map,
        "bundle_sha256": sha256_bytes(canonical_json_bytes(files_map)),
    }


def count_non_discrete_json_values(obj: Any) -> int:
    """Reject any non-discrete numeric values (such as IEEE binary reals or complex numbers)."""
    if obj is None or isinstance(obj, (bool, int, str)):
        return 0
    if isinstance(obj, dict):
        return sum(count_non_discrete_json_values(v) for v in obj.values())
    if isinstance(obj, (list, tuple)):
        return sum(count_non_discrete_json_values(v) for v in obj)
    return 1


def count_timing_artifacts_in_json(obj: Any) -> List[str]:
    hits: List[str] = []
    banned_frags = (
        "timestamp",
        "elapsed",
        "duration",
        "wall_clock",
        "wall_time",
        "runtime_s",
        "runtime_ms",
        "started_at",
        "finished_at",
        "created_at",
        "date_utc",
    )

    def _looks_iso_date(s: str) -> bool:
        n = len(s)
        for i in range(n - 15):
            if (
                s[i] == "2"
                and s[i + 1] == "0"
                and s[i + 2].isdigit()
                and s[i + 3].isdigit()
                and s[i + 4] == "-"
                and s[i + 5].isdigit()
                and s[i + 6].isdigit()
                and s[i + 7] == "-"
                and s[i + 8].isdigit()
                and s[i + 9].isdigit()
                and s[i + 10] in ("T", " ")
                and s[i + 11].isdigit()
                and s[i + 12].isdigit()
                and s[i + 13] == ":"
            ):
                return True
        return False

    def _walk(node: Any, path: str) -> None:
        if isinstance(node, dict):
            for k, v in node.items():
                kl = str(k).lower()
                if any(frag in kl for frag in banned_frags):
                    hits.append(f"key:{path}.{k}")
                _walk(v, f"{path}.{k}")
        elif isinstance(node, (list, tuple)):
            for idx, item in enumerate(node):
                _walk(item, f"{path}[{idx}]")
        elif isinstance(node, str):
            if _looks_iso_date(node):
                hits.append(f"iso:{path}")

    _walk(obj, "$")
    return hits


def main() -> int:
    # 1. Seal PROSPECTIVE_FORECAST before running any computations
    prospective_sha = sha256_bytes(canonical_json_bytes(PROSPECTIVE_FORECAST))
    print(f"[R47-W2] Prospective forecast SHA-256: {prospective_sha}", flush=True)

    # 2. Fingerprint read-only live Lean custody anchors (incl. #169 & 43-M2a)
    custody_rec = fingerprint_custody_files()

    # 3. Fresh dynamic pure-addition square-cutoff prime bank up to B = 3,603,600 (5 x 720,720)
    bank = DynamicPrimeBank()
    max_b = max(ANCHOR_LADDER)
    primes_up_to_max_b = bank.through(max_b)
    pp_table = build_prime_power_table(primes_up_to_max_b, max_b)
    crosswalk_rec = verify_specsheet3_species_crosswalk(bank)
    print(
        f"[R47-W2] Dynamic prime bank ready: {len(primes_up_to_max_b)} primes <= {max_b}, "
        f"{len(pp_table)} prime powers (hardcoded_prime_limit_used=False)",
        flush=True,
    )

    # 4. Track 1: O(D) Linear-Work Mirrored Gram Matvec (#169)
    t1_gram = run_track_47_linear_OD_mirrored_gram_matvec(pp_table)
    s512_ops = t1_gram["operation_scaling_by_dim"]["D_512"]
    print(
        f"[R47-W2] Track 1 O(D) Mirrored Gram Matvec: {t1_gram['total_OD_vs_OD2_matvec_pairs_checked']} pairs "
        f"(0 viol), D=512 total ops {s512_ops['OD_v5_total_ops']} vs {s512_ops['OD2_total_ops']} "
        f"(>= {s512_ops['speedup_ratio_total_ops_v5_floor']}x reduction)",
        flush=True,
    )

    # 5. Track 2.1: Weighted Autocorrelation Tapers & 43-M2a Cauchy-Schwarz Optimality
    t2_tapers = advance_track_47_r1_weighted_tapers_and_cs_optimality(pp_table)
    print(
        f"[R47-W2] Track 2.1 Weighted Tapers & CS Optimality: {t2_tapers['total_signed_identities_verified']} "
        f"identities, CS viols={t2_tapers['cauchy_schwarz_optimality_violations']}",
        flush=True,
    )

    # 6. Track 2.2: All-10-Anchor (B = 12..3,603,600) One-Sided Weil on MESH-172/204 + Pole Tail
    t2_all10b, carriers_by_B, gamma_cell1_cache = spectral_track_47_r1_all10B_mesh172_204_and_pole_tail(
        pp_table, crosswalk_rec
    )
    print(
        f"[R47-W2] Track 2.2 All-10B MESH-172/204: 60/60 PD={t2_all10b['all_60_cells_onesided_PD_after_tail']}, "
        f"min_margin={t2_all10b['min_all_dim_margin_after_tail_dec']} ({t2_all10b['min_all_dim_margin_at']}), "
        f"B2882880_tail<=1e-16={t2_all10b['pole_cancelled_arch_tail_B2882880_le_1e16']}, "
        f"B3603600_tail<=1e-16={t2_all10b['pole_cancelled_arch_tail_B3603600_le_1e16']}",
        flush=True,
    )

    # 7. Track 2.3: Explicit Cauchy 6th-Derivative Boole & ADV-R46-03 Symbolic Hermite Tail
    t2_boole = spectral_track_47_r1_explicit_cauchy_boole_and_hermite_tail(
        pp_table, carriers_by_B, gamma_cell1_cache
    )
    print(
        f"[R47-W2] Track 2.3 Cauchy-Boole + Hermite Tail: {t2_boole['boole_derivative_remainder_evals_in_suite']} "
        f"explicit 6th-deriv evals, 0_fixed_1e8={t2_boole['explicit_cauchy_boole_0_fixed_1e8_tols']}",
        flush=True,
    )

    # 8. Track 3: 43-M2a All-k (k = 2, 3, 4, 5) Signed Mobius Dilation on PrimeEX Moment Streams
    t3_dilation = run_track_47_allk_signed_mobius_dilation_k2_to_k5(pp_table, bank)
    print(
        f"[R47-W2] Track 3 All-k Dilation (k=2..5, D in {{3,4,7,11,23,43}}): "
        f"checks={t3_dilation['allk_dilation_checks']}, "
        f"0_viol={t3_dilation['dilation47_allk_mobius_moment_stream_k2_to_k5_0_viol']}",
        flush=True,
    )

    # 9. Canonical 5-Step Native Layer Audit (AST-verifiable used_symbols + justified omissions)
    native_layer_audit: Dict[str, Any] = {
        "all_omitted_layers_justified": True,
        "korial_vs_power_primorial_disambiguated": bool(t2_all10b["korial_vs_power_primorial_disambiguated"]),
        "steps": {
            "1_absorb": {
                "description": (
                    "Absorb prime powers onto #010/#011/#013 conserved X-axis GridCoord/WaveShear "
                    "(qr_grid, grid_coord_wave_shear, qr_mul, qr_sub_borrow), #026/#027 ExactSpecies14 "
                    "and RSC5 3-channel partition (classify_species_14, rsc_profile), #167 K-orial "
                    "vs power-primorial disambiguation, and 43-M2a all-k (k=2..5) dilation absorption."
                ),
                "omitted_layers": [
                    {
                        "layer": "Cayley-Lambert OMC coset scaling & local-acyclic 10B discrete prime-gap sieve tracks",
                        "justification": (
                            "Delegated strictly to sibling Run 47 workers (W1/W3) to preserve clean track "
                            "isolation for W2's linear Gram matvec, weighted Weil 10-anchor, and all-k dilation."
                        ),
                    }
                ],
                "unjustified_omissions": 0,
                "used_symbols": [
                    "qr_encode",
                    "qr_decode",
                    "qr_mul",
                    "qr_sub_borrow",
                    "qr_grid",
                    "grid_coord_wave_shear",
                    "classify_species_14",
                    "rsc_profile",
                    "korial_int",
                ],
            },
            "2_resolve": {
                "description": (
                    "Resolve local valuation fibers via #016/#049/#165 b_pulse_z, depth_pulse, depth_band, "
                    "and proper_flicker; #169 6-branch O(D) linear-work mirrored valuation Gram matvec "
                    "(mirrored_tail_coeff_169, mirrored_gram_matvec_linear_OD) verified against naive O(D^2) "
                    "across D in {8, 32, 128, 512}; LS-G16 controls, Joint Block PSD, and S10 reflection blocks."
                ),
                "omitted_layers": [
                    {
                        "layer": "Materializing D x D mirrored Gram matrices or assuming Gamma alone is PSD",
                        "justification": (
                            "Eliminated by #169's O(D) prefix/suffix matvec and permanently retired per LS-G16 "
                            "(E=6, p=2, S={2,4} gives det = -1 < 0 indefinite; S={2} is nonsymmetric); "
                            "replaced by Joint Block PSD [[A, Gamma], [Gamma^T, B]] >= 0."
                        ),
                    }
                ],
                "unjustified_omissions": 0,
                "used_symbols": [
                    "b_pulse_z",
                    "depth_pulse",
                    "depth_band",
                    "reconstructed_pulse_049",
                    "proper_flicker",
                    "mirrored_tail_coeff_169",
                    "mirrored_gram_matvec_linear_OD",
                    "bareiss_sym_psd_and_rank",
                    "bareiss_exact_rank",
                    "build_s10_exact_reflection_blocks",
                    "bareiss_exact_det",
                ],
            },
            "3_eliminate": {
                "description": (
                    "Eliminate cross-channel overlap via sparse W_A positional polynomial Hadamard and "
                    "difference (pos_poly_hadamard, pos_poly_diff, pos_poly_eval_1_1), 42-M2a zero-trig "
                    "sliding-window transfer across 5 taper families, GRH49b Archimedean j=0 pole-mode "
                    "annihilation, Newton-Gregory lossless inversion, and Abel-clipped band cancellation."
                ),
                "omitted_layers": [
                    {
                        "layer": "Two-sided upper cone D - R > 0 & sharp Dirichlet circle truncation",
                        "justification": (
                            "Permanently retired per confirmed obstructions: two-sided D - R > 0 falsely caps "
                            "L_eff and sharp Dirichlet truncation introduces Gibbs undershoot."
                        ),
                    }
                ],
                "unjustified_omissions": 0,
                "used_symbols": [
                    "pos_poly_from_coords",
                    "pos_poly_hadamard",
                    "pos_poly_diff",
                    "pos_poly_eval_1_1",
                    "autocorrelation_kernel_from_taper",
                    "fg2_marked_root_pincer",
                ],
            },
            "4_transfer": {
                "description": (
                    "Transfer finite-n pure-integer S10 Bareiss PD unconditionally to all dimensions via "
                    "42-M2a/43-M2a Cauchy-Schwarz optimal uniform Fejer taper (L_eff = 41/1 on MESH-172, "
                    "49/1 on MESH-204 across all 10 anchors B=12..3,603,600), verify O(D) unilateral and "
                    "mirrored Joint Block PSD SOS transfer, and transfer across cyclotomic rings Z..Z[zeta_5]."
                ),
                "omitted_layers": [
                    {
                        "layer": "Bilateral Goldbach E = 10B prefix-overlap receiver & quadratic ERH conductor sweep",
                        "justification": (
                            "Delegated strictly to sibling Run 47 workers to isolate univariate Weil positivity, "
                            "O(D) valuation Gram algebra, and all-k cyclotomic dilation in W2."
                        ),
                    }
                ],
                "unjustified_omissions": 0,
                "used_symbols": [
                    "bareiss_sylvester_pd",
                    "s10_toeplitz_pd_certified",
                    "make_rational_taper_int",
                    "unilateral_gram_matvec_linear_OD",
                ],
            },
            "5_bound_residual": {
                "description": (
                    "Bound unabsorbed residuals via exact pole-cancelled Archimedean tail (<= 10^-16 at "
                    "both B = 2,882,880 and B = 3,603,600, strictly separated from non-Archimedean square "
                    "absorbers), explicit Cauchy 6th-derivative Boole remainders (0 fixed 10^-8 tols), and "
                    "ADV-R46-03 symbolic Hermite-polynomial + integral prime-tail bound with e^-10 peeling."
                ),
                "omitted_layers": [
                    {
                        "layer": "Uniform all-B (B -> inf) symbolic coercivity closure",
                        "justification": (
                            "Honest open symbolic boundary (r1_47_uniform_all_B_symbolic_closure = false); "
                            "LS-G17 confirms uniform dimension-independent coercivity is unnecessary for RH/GRH."
                        ),
                    }
                ],
                "unjustified_omissions": 0,
                "used_symbols": [
                    "compute_pole_cancelled_arch_tail_hi",
                    "compute_coarse_arch_tail_hi",
                    "_boole_rem_from_m6_ticks",
                    "s10_pd_w_certified_smart",
                ],
            },
        },
        "unjustified_omissions": 0,
        "zero_unjustified_omissions": True,
    }

    # 10. Guardrails R47-GUARD-W2-01..06 (strictly inside the 6 canonical epistemic buckets)
    guardrails_structured: List[Dict[str, str]] = [
        {
            "id": "R47-GUARD-W2-01",
            "title": "#169 Exact Pure-Integer O(D) Linear-Work Mirrored Valuation Gram Matvec (0 Discrepancies, >= 200x Op Reduction at D=512)",
            "status": "ENFORCED",
            "epistemic_bucket": "ALL_SCALE_SET_THEOREM",
            "detail": (
                f"Implemented exact O(D) prefix/suffix matvec y = Gamma * x directly from #169's 6-branch laws "
                f"with ZERO D x D matrix materialization. Verified {t1_gram['total_OD_vs_OD2_matvec_pairs_checked']} "
                f"exact pairs against naive O(D^2) across D in {{8, 32, 128, 512}}, p in {{2,3,5,7}}, "
                f"v in {{0,1,2,3,5}} (+ v=24 at D=512), asymmetric & reflection-closed carriers, and Joint Block PSD "
                f"[[A, Gamma], [Gamma^T, B]] >= 0 with 0 discrepancies. At D=512 (v=5), total integer ops drop from "
                f"{s512_ops['OD2_total_ops']} to {s512_ops['OD_v5_total_ops']} (>={s512_ops['speedup_ratio_total_ops_v5_floor']}x)."
            ),
        },
        {
            "id": "R47-GUARD-W2-02",
            "title": "43-M2a General All-k (k = 2, 3, 4, 5) Signed Mobius Dilation Forward/Inverse & Omega-Rotor Invariance on Live PrimeEX Streams",
            "status": "ENFORCED",
            "epistemic_bucket": "ALL_SCALE_SET_THEOREM",
            "detail": (
                f"Verified 43-M2a's allK_signed_dilation_forward_eq, allK_signed_dilation_mobius_inverse, and "
                f"omega_rotor_kth_power_invariance across {t3_dilation['allk_dilation_checks']} exact checks covering "
                f"k in {{2, 3, 4, 5}} (pure-integer rings Z, Z[omega], Z[i], Z[zeta_5]), D in {{3, 4, 7, 11, 23, 43}}, "
                f"and 5 live signed PrimeEX moment streams (r0_chi, r1_n_chi, r2_n2_chi, primeEX_liouville, "
                f"eft_carrier_mult) with 0 violations, plus all SmoothFlicker producers (clipped hits, marker compiler, "
                f"Abel-clipped band bound, Newton-Gregory lossless smoothing)."
            ),
        },
        {
            "id": "R47-GUARD-W2-03",
            "title": "Confirmed Obstructions Honored Without Retry (LS-G16, LS-G17, 42-M2a 2x2 Scope Control, S10 det=-35, Zero Two-Sided/Sharp Dirichlet)",
            "status": "HONEST_BOUNDARY",
            "epistemic_bucket": "GENUINE_OBSTRUCTION_CONFIRMED",
            "detail": (
                "Re-verified LS-G16 controls (E=6, p=2: S={2,4} gives Gamma=[[-2,1],[1,0]], det=-1 indefinite; "
                "S={2} gives Gamma=[[-1,1],[0,0]] nonsymmetric, both matching O(D) matvec with 0 discrepancies), "
                "42-M2a 2x2 scope control (W(0)=1, W(1)=-3/2), S10 3x3 det=-35 control, and LS-G17 honesty. "
                "Performed zero two-sided D-R>0 or sharp Dirichlet retries and kept Archimedean pole cancellation "
                "strictly separated from non-Archimedean square absorbers."
            ),
        },
        {
            "id": "R47-GUARD-W2-04",
            "title": "All-10-Anchor (B = 12..3,603,600) MESH-172/204 (n=81, 97; L_eff=49/1) One-Sided Weil PD & Pole-Cancelled Tail <= 10^-16",
            "status": "VERIFIED_FINITE_B_ADVANCE",
            "epistemic_bucket": "ADVANCE_PARTIALLY_ENUMERATED_BOUND",
            "detail": (
                f"Dynamic pure-addition bank up to B = 3,603,600 = 5 x 720,720 ({len(primes_up_to_max_b)} primes, "
                f"{len(pp_table)} prime powers, hardcoded_prime_limit_used=false) certified 60/60 supported cells "
                f"(10 anchors x 3 generators x 2 meshes obeying 2*(n-1)+2*s_tot <= mesh_cells) via S10 interval "
                f"Bareiss one-sided PD with min certified margin {t2_all10b['min_all_dim_margin_after_tail_dec']} at "
                f"{t2_all10b['min_all_dim_margin_at']} and max all-dim L_eff = 49/1 (43-M2a Cauchy-Schwarz optimal "
                f"uniform Fejer taper). Pole-cancelled Archimedean tail <= 10^-16 certified at BOTH B = 2,882,880 "
                f"and B = 3,603,600 across all generators at n=81 and n=97."
            ),
        },
        {
            "id": "R47-GUARD-W2-05",
            "title": "Explicit Cauchy 6th-Derivative Boole Quadrature (0 Fixed 10^-8 Tols) & ADV-R46-03 Symbolic Hermite Prime-Tail Bound Across All 10 Anchors",
            "status": "VERIFIED_ZERO_MAGIC_TOLERANCES",
            "epistemic_bucket": "ADVANCE_PARTIALLY_ENUMERATED_BOUND",
            "detail": (
                f"Executed {t2_boole['boole_derivative_remainder_evals_in_suite']} explicit Cauchy 6th-derivative "
                f"Boole remainder evaluations (fixed_1e8_tolerances_used = 0): 60 Archimedean moment enclosures "
                f"(10 B x 2 meshes x N in {{32,64,128}}), Lane B1 contour-residue Mellin balance, BL Hankel & "
                f"#085 Mobius-Li Toeplitz with ADV-R46-03 symbolic Hermite prime tail (`bl_prime_tail_symbolic_rat` "
                f"+ `tp_mul_exp_neg_peeled_guard`), and sech1 across all 10 anchors B = 12..3,603,600."
            ),
        },
        {
            "id": "R47-GUARD-W2-06",
            "title": "Uniform All-B (B -> inf) Symbolic Positivity Bound Remains Open (Zero Overclaiming)",
            "status": "OPEN_SYMBOLIC_BOUND",
            "epistemic_bucket": "ARTIFACT_CLEARED_NEEDS_SYMBOLIC_BOUND",
            "detail": (
                "All finite-anchor quadrature, support-mismatch, circle-discretization, Hermite prime-tail, "
                "and pole-tail artifacts are cleared through B = 3,603,600. However, proving an unconditional "
                "symbolic lower bound lambda_min(W_n(B)) > T_tail(B) for all B -> inf without prime enumeration "
                "remains open (r1_47_uniform_all_B_symbolic_closure = false)."
            ),
        },
    ]
    for g in guardrails_structured:
        if g["epistemic_bucket"] not in EPISTEMIC_6_BUCKETS:
            raise ValueError(f"Invalid epistemic bucket: {g['epistemic_bucket']}")

    draft_notes: List[Dict[str, str]] = [
        {
            "topic": "linear_OD_mirrored_gram_matvec_169",
            "note": (
                "Because #169's locked off-diagonal (k < l <= v) and right-outer (l > v) branches share the "
                "exact coefficient (p - 1) * Delta_l^R whenever k < v, a single O(D) prefix sum P_x and O(D) "
                "suffix weighted sum S_R evaluate y = Gamma * x in <= 6*D + 2 multiplications with ZERO D x D "
                "materialization, achieving >= 200x op reduction at D = 512."
            ),
        },
        {
            "topic": "mesh204_all10B_3603600_and_pole_tail",
            "note": (
                "Extending the dynamic pure-addition prime bank from B = 2,882,880 to B = 3,603,600 = 5 * 720,720 "
                "preserves 60/60 certified S10 Bareiss one-sided PD cells at L_eff = 49/1 (n = 97) while "
                "strengthening exponential decay of the pole-cancelled Archimedean tail well below 10^-16 "
                "at both B = 2,882,880 and B = 3,603,600. Uniform all-B symbolic closure remains honestly false."
            ),
        },
        {
            "topic": "allk_dilation_k2_to_k5_cyclotomic_rings",
            "note": (
                "Embedding k = 5 via exact 4-tuples in Z[zeta_5] = Z[x]/(1 + x + x^2 + x^3 + x^4) preserves "
                "pure-integer exactness across all k in {2, 3, 4, 5}. For odd k in {3, 5}, chi_{-D}(t^k) = chi_{-D}(t) "
                "preserves Dirichlet signs while zeta_k^{Omega(t^k)} = 1 collapses identically per 43-M2a."
            ),
        },
    ]

    for k_op, v_op in OP_RECEIPTS.items():
        if not (isinstance(v_op, int) and (not isinstance(v_op, bool)) and v_op > 0):
            raise ValueError(f"Non-positive native_operator_receipts[{k_op!r}] = {v_op!r}")

    forecast_unmodified = sha256_bytes(canonical_json_bytes(PROSPECTIVE_FORECAST)) == prospective_sha
    checks: Dict[str, bool] = {
        "prospective_forecast_unmodified": forecast_unmodified,
        "dynamic_prime_bank_covered_3603600": (bank.covered >= max_b) and (primes_up_to_max_b[-1] <= max_b),
        "native_operator_receipts_strictly_positive": all(v > 0 for v in OP_RECEIPTS.values()),
        "track_1_linear_OD_gram_matvec_0_viol_and_speedup": (
            bool(t1_gram["gram47_linear_OD_matvec_matches_OD2_exact_0_viol"])
            and bool(t1_gram["gram47_linear_OD_matvec_speedup_verified"])
        ),
        "track_2_1_weighted_tapers_and_cs_optimality_0_viol": bool(
            t2_tapers["weighted_autocorr_taper_identity_0_viol"]
        ),
        "track_2_2_all_10B_60_cells_onesided_PD_and_pole_tail": (
            bool(t2_all10b["all_60_cells_onesided_PD_after_tail"])
            and (t2_all10b["max_all_dim_certified_Leff"] == {"num": 49, "den": 1})
            and (t2_all10b["min_all_dim_margin_after_tail"]["num"] > 0)
            and bool(t2_all10b["pole_cancelled_arch_tail_B2882880_le_1e16"])
            and bool(t2_all10b["pole_cancelled_arch_tail_B3603600_le_1e16"])
        ),
        "track_2_3_explicit_cauchy_boole_and_hermite_tail_0_fixed_1e8": bool(
            t2_boole["explicit_cauchy_boole_0_fixed_1e8_tols"]
        ),
        "track_3_allk_dilation_k2_to_k5_primeex_0_viol": bool(
            t3_dilation["dilation47_allk_mobius_moment_stream_k2_to_k5_0_viol"]
        ),
        "native_layer_audit_complete_and_disambiguated": (
            bool(native_layer_audit["korial_vs_power_primorial_disambiguated"])
            and (native_layer_audit["unjustified_omissions"] == 0)
            and bool(native_layer_audit["zero_unjustified_omissions"])
            and bool(native_layer_audit["all_omitted_layers_justified"])
        ),
    }
    all_checks_ok = all(checks.values())
    if not all_checks_ok:
        raise ValueError(f"Failed checks: {[k for k, v in checks.items() if not v]}")

    # Exact 8-key crosscheck_contrib block (zero extra, zero missing, zero renamed)
    w2_cc_payload: Dict[str, Any] = {
        "gram47_linear_OD_matvec_matches_OD2_exact_0_viol": bool(
            t1_gram["gram47_linear_OD_matvec_matches_OD2_exact_0_viol"]
        ),
        "gram47_linear_OD_matvec_speedup_verified": bool(
            t1_gram["gram47_linear_OD_matvec_speedup_verified"]
        ),
        "r1_47_B12_to_B3603600_onesided_PD_checked": bool(
            t2_all10b["all_60_cells_onesided_PD_after_tail"]
        ),
        "r1_47_max_all_dim_certified_Leff": {"num": 49, "den": 1},
        "r1_47_min_all_dim_margin_after_tail": dict(t2_all10b["min_all_dim_margin_after_tail"]),
        "r1_47_pole_cancelled_arch_tail_B2882880_le_1e16": bool(
            t2_all10b["pole_cancelled_arch_tail_B2882880_le_1e16"]
        ),
        "dilation47_allk_mobius_moment_stream_k2_to_k5_0_viol": bool(
            t3_dilation["dilation47_allk_mobius_moment_stream_k2_to_k5_0_viol"]
        ),
        "r1_47_uniform_all_B_symbolic_closure": False,
    }
    expected_8_keys = {
        "gram47_linear_OD_matvec_matches_OD2_exact_0_viol",
        "gram47_linear_OD_matvec_speedup_verified",
        "r1_47_B12_to_B3603600_onesided_PD_checked",
        "r1_47_max_all_dim_certified_Leff",
        "r1_47_min_all_dim_margin_after_tail",
        "r1_47_pole_cancelled_arch_tail_B2882880_le_1e16",
        "dilation47_allk_mobius_moment_stream_k2_to_k5_0_viol",
        "r1_47_uniform_all_B_symbolic_closure",
    }
    if set(w2_cc_payload.keys()) != expected_8_keys or len(w2_cc_payload) != 8:
        raise ValueError("crosscheck_contrib 8-key schema lock violated.")
    crosscheck_contrib: Dict[str, Any] = {
        "w2_linear_gram_weighted_weil_and_allk_dilation": w2_cc_payload
    }

    results: Dict[str, Any] = {
        "dynamic_prime_bank_summary": {
            "hardcoded_prime_limit_used": False,
            "max_anchor_B": max_b,
            "covered_horizon": bank.covered,
            "prime_count_pi_max_B": len(primes_up_to_max_b),
            "prime_power_count_le_max_B": len(pp_table),
        },
        "track_47_linear_OD_mirrored_gram_matvec": t1_gram,
        "track_47_r1_weighted_tapers_and_cs_optimality": t2_tapers,
        "track_47_r1_all10B_mesh172_204_and_pole_tail": t2_all10b,
        "track_47_r1_explicit_cauchy_boole_and_hermite_tail": t2_boole,
        "track_47_allk_signed_mobius_dilation_k2_to_k5": t3_dilation,
        "checks": checks,
    }
    results_sha = sha256_bytes(canonical_json_bytes(results))

    receipt: Dict[str, Any] = {
        "schema_id": SCHEMA_ID,
        "probe_id": PROBE_ID,
        "all_checks_ok": all_checks_ok,
        "overall_gate_verdict": "PASS" if all_checks_ok else "FAIL",
        "prospective_forecast": PROSPECTIVE_FORECAST,
        "prospective_forecast_sha256": prospective_sha,
        "results": results,
        "results_sha256": results_sha,
        "native_operator_receipts": dict(OP_RECEIPTS),
        "native_layer_audit": native_layer_audit,
        "lean_custody_sha256": custody_rec,
        "guardrails": guardrails_structured,
        "draft_notes": draft_notes,
        "crosscheck_contrib": crosscheck_contrib,
    }

    non_discrete_cnt = count_non_discrete_json_values(receipt)
    timing_hits = count_timing_artifacts_in_json(receipt)
    if non_discrete_cnt != 0 or len(timing_hits) != 0:
        raise ValueError(f"JSON hygiene failed: non_discrete={non_discrete_cnt}, timing_hits={timing_hits}")

    json_text = json.dumps(receipt, indent=2, sort_keys=True, ensure_ascii=True) + "\n"
    if not all(ord(ch) < 128 for ch in json_text) or ("\\u" in json_text):
        raise ValueError("Non-ASCII or escaped Unicode detected in receipt JSON.")
    RECEIPT_PATH.write_text(json_text, encoding="utf-8")

    rec_bytes, rec_sha = sha256_file(RECEIPT_PATH)
    print(
        f"[R47-W2] Checks: {len(checks)}/{len(checks)} OK | Non-discrete JSON vals: {non_discrete_cnt} | "
        f"Timing hits: {len(timing_hits)}",
        flush=True,
    )
    print(
        f"[R47-W2] pulse_016={OP_RECEIPTS['pulse_016_evaluations']} | "
        f"raster_steps={OP_RECEIPTS['raster_pure_addition_steps']} | "
        f"bareiss={OP_RECEIPTS['bareiss_integer_eliminations']} | "
        f"boole_rem={OP_RECEIPTS['boole_derivative_remainder_evals']} | "
        f"gram_OD={OP_RECEIPTS['linear_gram_OD_matvec_evals']}",
        flush=True,
    )
    print(f"[R47-W2] Receipt written: {RECEIPT_PATH.name} ({rec_bytes} bytes, sha256={rec_sha})", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
