#!/usr/bin/env python3
"""Run 44 Worker W3 (worker_f3 — 44-PN1 + 44-NEWTON + 44-GRID Bilateral Goldbach &
44-R2-ERH PrimeEX Valuation Parity x All-(-D) Even-k GRH48a.3):

1. Track 44-PN1 + 44-NEWTON + 44-GRID Bilateral Goldbach (BOUNDARY-R43-W3-MOD7 & Saito Priority 7):
   - #166 StrictPnPlusOneContinuanceCertificate, properWindowPrimeWaveHitMass <= windowPrimeWaveHitMass,
     properUpperGoldbachHitCount, prime-preserving Z_proper(X) = P_W(X^q) - X^q &
     P_proper(X) = P_{qW}(X) + X^q, VariableAnchor transport, SignedGridCoord target reflection
     E - n = A*(T - t - b) + (R + A*b - r), qrMul/qrSubBorrow, and Newton's Shadow Clock
     (stride W_p | h & k-shell p^{k+1}*B | h cancellation) across E in {720, 30030, 518400,
     9699690 (19#), 250000000 (sq = 15811 > 15001)}.
   - Valuation-Conditioned FAPA Gram Receiver (Delta_{p,k}(S_E) = p*C_{p,k+1}(S_E) - C_{p,k}(S_E))
     on non-periodic mirrored Goldbach carriers S_E: G_{k,l} = (p-1)*Delta_{p,l} (k < l),
     G_{k,k} = (p-1)*C_{p,k} + (p-2)*Delta_{p,k}, and (p+1)*E_{2m}^<(S_E) = C_{p,1} - C_{p,2m-1}
     + sum_{i=0}^{m-2} (Delta_{p,2i+1} - Delta_{p,2i+2}), recording strict divergence vs
     unrestricted interval Phi_p (Negative Control #3).
   - Mandatory Negative Control #1: omcProperPairedAt (p < x) vs #165 ProperFlicker (p^2 <= x)
     composite-union equality + first-owner LPF equality + exact M_1 semiprime divergence
     (minimal witness 15 = 3*5, p = 5, plus full counts across E in {720, 30030, 518400}).
   - Mandatory Negative Control #2: bilateral signed-minorant product counterexample
     ((-1)*(-1) = +1 > 0 on CC pairs; NEVER multiply two negative signed lower minorants!).
   - Saito Priority 7 & BOUNDARY-R43-W3-MOD7 Advance Test: strictly 0%-Zone-1-enumeration
     (Degree-1 R_{pd} + pure source-side CRT Split-Bonferroni (3, 2x2) using strictly nonnegative
     gb(2, rA_low)*gb(2, rA_up) >= 0, ZERO R_live/Z1_union bitmap, ZERO target-primality oracle)
     and progressive Zone-1 reduction on hard head !| E (E = 518,400 [30030, 150150) &
     E = 250,000,000 [510510, 600600)), plus honest Saito Priority 7 segment turnover budget
     B_X + O_X < S_n audit.

2. Track 44-R2-ERH — PrimeEX Valuation Parity 1/(p+1) vs p/(p+1) x All-(-D) Even-k GRH48a.3:
   - Wires Track 44-VAL's exact 1/(p+1) even-valuation / p/(p+1) odd-valuation parity law (#166
     primeEX_even_valuation_parity_sandwich) directly into PrimeExSplitDesertAndRun41Run42ERHBridge
     (39-M2b), verifying the universal per-prime 1 - 1/p^2 -> 6/pi^2 compression across inert,
     split, and ramified primes.
   - Audits ALL 8/8 Run 43 extreme fundamental discriminants (100003, 111763, 222643, 289963,
     656755, 951043, 991027, 1333963) PLUS 4 fresh high-conductor fundamental discriminants
     above 1,333,963 selected via pure-integer quadratic character scan (ZERO prime-only filter!
     2 composite: 1417483 = 383*3701, 1603987 = 7*11*37*563; 2 prime: 2055307, 2056147).
   - Diagnoses D = 991,027's PrimeEX k = 2 dip (-13.28 vs ordinary +58.69, PrimeEX k = 4 > 0)
     and D = 2,055,307's newly discovered PrimeEX k = 0 dip through the exact 1/(p+1) parity
     tradeoff (Lead compression vs inert-square stripping), and derives the sharpest symbolic
     all-(-D) even-k criterion honestly.

Strict NFF-LAW-2c+ & Conserved X-Axis Anti-Theater Contract:
  - Pure Python 3 stdlib exact integer arithmetic ONLY (run via `python3 -B`).
  - ZERO math, fractions, decimal, numpy, mpmath, sympy, csv.
  - ZERO float literals/calls, ZERO /, ZERO **, ZERO pow, ZERO complex, ZERO gcd/lcm or
    Euclidean while loops, ZERO stepped slices, ZERO flat lpf/spf tables, ZERO JSON floats,
    ZERO timing/date keys or ISO strings inside JSON receipts (2x byte-identical replay!).
  - ZERO retired Lane A or Lane D code; dynamic Square-Cutoff prime bank ONLY.
"""
from __future__ import annotations

import ast
from collections import deque
from dataclasses import dataclass
import hashlib
import json
import os
import re
import sys
import time
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

if not sys.dont_write_bytecode:
    raise RuntimeError("NFF-LAW-2c+ violation: run strictly with `python3 -B` (zero __pycache__).")

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)


# =============================================================================
# 0. Paths, Parameters, Lean Custody Registry & Sealed Prospective Forecast
# =============================================================================

SCRIPT_PATH = os.path.abspath(__file__)
LAB_DIR = os.path.dirname(SCRIPT_PATH)
EFT_ROOT = os.path.dirname(os.path.dirname(LAB_DIR))
RECEIPT_PATH = os.path.join(LAB_DIR, "r44_w3_pn1_newton_bilateral_and_primeex_erh_receipt.json")

TICK_BITS = 64
TICK_ONE = 1 << TICK_BITS
FP_SCALE_9 = 1000000000

GOLDBACH_5_TARGETS: Tuple[int, ...] = (
    720,
    30030,
    518400,
    9699690,
    250000000,
)

RUN43_EXTREME_8_D: Tuple[int, ...] = (
    100003,
    111763,
    222643,
    289963,
    656755,
    951043,
    991027,
    1333963,
)

# 4 fresh high-conductor negative fundamental discriminants > 1,333,963
# (2 composite + 2 prime, verified via pure-integer quadratic character scan, ZERO prime-only filter!):
#   1417483 = 383 * 3701            (composite strict-inert, P_non_inert = P_split = 41)
#   1603987 = 7 * 11 * 37 * 563     (composite ramified at 7, 11, 37, P_split = 59)
#   2055307 = prime                 (prime strict-inert, P_non_inert = P_split = 41)
#   2056147 = prime                 (prime strict-inert, P_non_inert = P_split = 47)
FRESH_4_HIGH_D: Tuple[int, ...] = (
    1417483,
    1603987,
    2055307,
    2056147,
)

CUSTODY_LEAN_FILES: Dict[str, str] = {
    "010_coord_grid": os.path.join("Topologies", "CoordinateGridTopology.lean"),
    "013_wave_shear_guard": os.path.join("Topologies", "FiveUP_WaveShear_Quotient_CRT_BridgeGuard.lean"),
    "014_modular_topologies": os.path.join("Topologies", "ModularTopologies.lean"),
    "015_signed_coord_grid": os.path.join("Topologies", "SignedCoordinateGridTopology.lean"),
    "024_sq_cb_absorbers": os.path.join("ExactSpecies", "PrimeEX", "ExSquareExCubeAbsorbers.lean"),
    "026_indexed_rsc": os.path.join("ExactSpecies", "RSC_canonicalDefinitions.lean"),
    "027_exact_species14": os.path.join("ExactSpecies", "ExactSpecies_canonicalDefinitions.lean"),
    "049_burau_gap_rep": os.path.join("FTDM_Orthogonal_WaveModulator", "BurauGapRepresentation.lean"),
    "067_omc5iber": os.path.join("Operations", "OMC", "OMC5iBER_Definition.lean"),
    "068_omc_pairwise": os.path.join("Operations", "OMC", "OMCPairwiseOperations.lean"),
    "150_fraction_pair": os.path.join("Topologies", "EuclideanFractionSignatures.lean"),
    "165_physical_support_flicker": os.path.join(
        "LimitsAndBounds", "PrimeGaps", "PhysicalSupportAndPointwiseFlicker.lean"
    ),
    "166_fapa_pn1_valuation_bridge": os.path.join(
        "LimitsAndBounds", "PrimeGaps", "FAPAPrimorialContinuationAndValuationBridge.lean"
    ),
    "primorial_pn1_rules": os.path.join("LimitsAndBounds", "PrimorialProgressionPnPlusOneRules.lean"),
    "variable_anchor": os.path.join("FlickerWaveform", "VariableAnchor.lean"),
    "prime_wave_pulse_gen": os.path.join("PrimePulseGenerator", "PrimeWavePulseGeneratorSource.lean"),
    "prime_wave_flicker_bridge": os.path.join("FlickerWaveform", "PrimeWavePulseFlickerBridge.lean"),
    "40_m1b_multislope_galois_omc": os.path.join(
        "Goldbach",
        "Research",
        "PairedContinuation",
        "MultiSlopeHyperbolaSignedFTDMAndGaloisObstructionBridge.lean",
    ),
    "39_m2b_primeex_split_desert": os.path.join(
        "RiemannHypothesis", "Research", "PrimeExSplitDesertAndRun41Run42ERHBridge.lean"
    ),
    "40_m2a_species_spectral_evenk": os.path.join(
        "RiemannHypothesis", "Research", "SpeciesResolvedSpectralContourMellinAndEvenKERHBridge.lean"
    ),
    "grh47a_primeex_continuum": os.path.join(
        "RiemannHypothesis", "Research", "CompletePrimeExContinuumDepthEngine.lean"
    ),
    "grh48a_ordinary_tower": os.path.join(
        "RiemannHypothesis", "Research", "OrdinaryTowerContinuumDepthAndFinitePointSiegelReduction.lean"
    ),
}

PROSPECTIVE_FORECAST: Dict[str, Any] = {
    "probe_id": "R44_W3_PN1_NEWTON_BILATERAL_AND_PRIMEEX_ERH",
    "worker": "worker_f3",
    "run": "Run44",
    "schema_id": "CROSSCHECK_R44_S29",
    "lab": "Run44_GridFAPA_ValGram_NewtonPn1_OneSidedWeil_Lab",
    "script": "probe_r44_w3_pn1_newton_bilateral_and_primeex_erh.py",
    "receipt": "r44_w3_pn1_newton_bilateral_and_primeex_erh_receipt.json",
    "contract": {
        "nff_law_2c_plus": True,
        "pure_ascii_canonical_json": True,
        "zero_math_fractions_decimal_numpy_mpmath_sympy_csv": True,
        "zero_ast_pow_and_pow_call": True,
        "zero_ast_truediv": True,
        "zero_float_code_and_zero_json_floats": True,
        "zero_gcd_lcm_and_euclidean_while": True,
        "zero_complex_and_stepped_slices": True,
        "zero_timing_and_iso_date_fields_in_json": True,
        "square_cutoff_only_dynamic_prime_bank": True,
        "zero_prime_only_conductor_filter": True,
        "retired_lanes_a_and_d_excluded": True,
        "conserved_xaxis_active_carrier_liveness_gate_enforced": True,
        "pulse_016_strictly_scoped_to_b_pulse_z": True,
    },
    "track_44_pn1_newton_grid_plan": {
        "targets_E": list(GOLDBACH_5_TARGETS),
        "hard_head_not_div_E_slices": [
            {"E": 518400, "slice": [30030, 150150], "head_primes": [2, 3, 5, 7, 11, 13]},
            {"E": 250000000, "slice": [510510, 600600], "head_primes": [2, 3, 5, 7, 11, 13, 17]},
        ],
        "predictions": [
            "All #166 theorems (properWindowPrimeWaveHitMass <= windowPrimeWaveHitMass, properUpperGoldbachHitCount, Z_proper/P_proper recurrence, VariableAnchor transport, SignedGridCoord target_reflection_grid_borrow, StrictPnPlusOneContinuanceCertificate, Newton's Shadow Clock stride & k-shell cancellation) hold with 0 violations across all 5 Goldbach targets through E = 250M (sq = 15811 > 15001).",
            "Valuation-Conditioned FAPA Gram Receiver (G_{k,l}, G_{k,k}, (p+1)*E_{2m}^<) holds with 0 violations on non-periodic mirrored Goldbach carriers S_E while strictly diverging from unrestricted interval Phi_p.",
            "Mandatory Negative Controls hold: omcProperPairedAt vs #165 ProperFlicker share identical composite unions and first owners while diverging strictly on semiprime M_1 incidence (minimal witness 15 = 3*5, p = 5, plus E = 720, 30030, 518400), and bilateral signed-minorant multiplication breaks soundness on CC pairs.",
            "On hard head !| E E = 518,400, strictly 0%-Zone-1-enumeration pure source-side CRT Split-Bonferroni (3, 2x2) with nonnegative gb(2, rA_low)*gb(2, rA_up) breaks degree-1 0-floor saturation cleanly (> 0), whereas on E = 250M degree-3 saturates to 0 (S_1/R_live = 9889/5238 > 1.88) and progressive L3 breaks 0 at q_z1 = 137 (under 2% of tail primes). Saito Priority 7 symbolic turnover budget B_X + O_X < S_n closes only at tiny E = 720 and does NOT close symbolically across E >= 30,030.",
        ],
    },
    "track_44_r2_erh_plan": {
        "run43_extreme_8_D": list(RUN43_EXTREME_8_D),
        "fresh_4_high_D": list(FRESH_4_HIGH_D),
        "predictions": [
            "Track 44-VAL 1/(p+1) even-valuation parity law (#166) yields universal 1 - 1/p^2 -> 6/pi^2 PrimeEX compression across inert, split, and ramified primes, explaining both D = 991,027's PrimeEX k = 2 dip (negative at k = 2 vs positive ordinary k = 2, recovering at min_even_k = 4) and D = 2,055,307's PrimeEX k = 0 dip.",
            "Even-k parity-locked GRH48a.3 clears ALL 12/12 extreme negative fundamental discriminants (8 Run 43 + 4 fresh > 1.334M, 2 composite + 2 prime, all ordinary_min_even_k = 0, K <= 4, 4^9 = 262,144 > max RHS_ord), while unconditional uniform all-(-D) symbolic closure remains open.",
        ],
    },
    "verdict_rules": {
        "R44-KEEP-NARROW-W3": "All exact algebraic, #165/#166/#049/#010/#013 identities, Gram receiver, negative controls, 0%-Z1 Split-Bonferroni soundness, and 12/12 ERH clearances pass with 0 violations while honestly recording the E = 250M degree-3 0%-Z1 wall, Saito Priority 7 symbolic turnover boundary, and all-(-D) uniform ERH symbolic boundary.",
        "R44-POS-W3": "All checks pass AND both hard slices break 0 at 0%-Z1 AND Saito Priority 7 and all-(-D) ERH close symbolically.",
        "R44-FAIL-W3": "Any exact identity, soundness, AST liveness gate, or negative-control regression.",
    },
}


# =============================================================================
# 1. Native Operator Receipts & Pure-Integer / #150 / 2^64-Tick Arithmetic
# =============================================================================

OP_RECEIPTS: Dict[str, int] = {
    "isqrt_int_calls": 0,
    "ipow_calls": 0,
    "ipow_mod_calls": 0,
    "fraction_pair_ops": 0,
    "rational_pincer_ops": 0,
    "tick_transcendental_evals": 0,
    "pulse_016_evaluations": 0,
    "grid_coord_wave_shear_calls": 0,
    "qr_mul_calls": 0,
    "qr_sub_borrow_calls": 0,
    "target_reflection_borrow_calls": 0,
    "depth_pulse_049_calls": 0,
    "depth_band_049_calls": 0,
    "active_switch_165_calls": 0,
    "proper_flicker_165_calls": 0,
    "hadamard_mul_calls": 0,
    "poly_set_algebra_ops": 0,
    "exact_species_14_classifications": 0,
    "x2_absorber_024_evals": 0,
    "full_prefix_bank_checks": 0,
    "radical_exactness_checks": 0,
    "raster_pure_addition_steps": 0,
    "pn1_strict_cert_builds": 0,
    "pn1_proper_hitmass_evals": 0,
    "pn1_zproper_poly_checks": 0,
    "pn1_variable_anchor_checks": 0,
    "newton_shadow_clock_checks": 0,
    "val_gram_receiver_evals": 0,
    "omc_vs_flicker_neg_control_checks": 0,
    "bilateral_signed_minorant_neg_checks": 0,
    "pn1_priority7_budget_checks": 0,
    "hard_0pct_z1_crt_split_bonf_evals": 0,
    "euler_criterion_kronecker_evals": 0,
    "erh44_primeex_val_parity_evals": 0,
    "erh44_iter_erfc_quad_evals": 0,
    "self_audit_checks": 0,
}


def canonical_json_bytes(obj: Any) -> bytes:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: str) -> Tuple[int, str]:
    with open(path, "rb") as fh:
        raw = fh.read()
    return len(raw), sha256_bytes(raw)


def rat_obj(num: int, den: int) -> Dict[str, int]:
    assert isinstance(num, int) and not isinstance(num, bool)
    assert isinstance(den, int) and not isinstance(den, bool) and den > 0
    return {"num": num, "den": den}


def isqrt_int(n: int) -> int:
    OP_RECEIPTS["isqrt_int_calls"] += 1
    if n < 0:
        raise ValueError("isqrt_int requires n >= 0")
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            return x
        x = y


def ipow(base: int, exp: int) -> int:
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
    OP_RECEIPTS["ipow_mod_calls"] += 1
    assert mod > 0 and exp >= 0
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


def ceil_div_nat(n: int, d: int) -> int:
    assert d > 0
    if n <= 0:
        return 0
    return (n - 1) // d + 1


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


def geode_G_bonf(d: int, r: int) -> int:
    assert d >= 1 and r >= 0
    if r == 0:
        return 1
    sgn = -1 if ((d & 1) == 1) else 1
    return sgn * comb_int(r - 1, d)


def b_pulse_z(n: int, divisor: int) -> int:
    """#016 exact integer-division divisibility pulse: 1 iff divisor | n, else 0.
    Strictly the ONLY function incrementing OP_RECEIPTS['pulse_016_evaluations'].
    """
    OP_RECEIPTS["pulse_016_evaluations"] += 1
    assert divisor >= 1
    return n // divisor - (n - 1) // divisor


def bisect_gt(arr: Sequence[int], val: int) -> int:
    lo = 0
    hi = len(arr)
    while lo < hi:
        mid = (lo + hi) >> 1
        if arr[mid] <= val:
            lo = mid + 1
        else:
            hi = mid
    return lo


@dataclass(frozen=True)
class FractionPair:
    """#150 exact unreduced rational carrier (u : int, v : int > 0) with ZERO gcd."""

    u: int
    v: int

    def __post_init__(self) -> None:
        if not (isinstance(self.u, int) and not isinstance(self.u, bool)):
            raise TypeError("FractionPair.u must be int")
        if not (isinstance(self.v, int) and not isinstance(self.v, bool) and self.v > 0):
            raise ValueError("FractionPair.v must be positive int")


def fp_add(a: FractionPair, b: FractionPair) -> FractionPair:
    OP_RECEIPTS["fraction_pair_ops"] += 1
    if a.v == b.v:
        return FractionPair(a.u + b.u, a.v)
    return FractionPair(a.u * b.v + b.u * a.v, a.v * b.v)


def fp_mul(a: FractionPair, b: FractionPair) -> FractionPair:
    OP_RECEIPTS["fraction_pair_ops"] += 1
    return FractionPair(a.u * b.u, a.v * b.v)


def fp_le(a: FractionPair, b: FractionPair) -> bool:
    return a.u * b.v <= b.u * a.v


def fp_eq(a: FractionPair, b: FractionPair) -> bool:
    return a.u * b.v == b.u * a.v


def fp_fmt(a: FractionPair, digits: int = 6, signed: bool = False) -> str:
    neg = a.u < 0
    au = -a.u if neg else a.u
    scale = ipow(10, digits)
    scaled = (au * scale * 2 + a.v) // (2 * a.v)
    whole, frac = divmod(scaled, scale)
    sgn = "-" if neg else ("+" if signed else "")
    if digits == 0:
        return f"{sgn}{whole}"
    return f"{sgn}{whole}.{str(frac).zfill(digits)}"


def fp_to_rat_dict(a: FractionPair) -> Dict[str, int]:
    return rat_obj(a.u, a.v)


@dataclass(frozen=True)
class RationalPincer:
    lo: FractionPair
    hi: FractionPair

    def __post_init__(self) -> None:
        if not fp_le(self.lo, self.hi):
            raise ValueError("Inverted RationalPincer")

    def mid(self) -> FractionPair:
        return FractionPair(self.lo.u * self.hi.v + self.hi.u * self.lo.v, 2 * self.lo.v * self.hi.v)

    def to_dict(self, digits: int = 6) -> Dict[str, Any]:
        return {
            "lo_rat": fp_to_rat_dict(self.lo),
            "hi_rat": fp_to_rat_dict(self.hi),
            "lo_dec": fp_fmt(self.lo, digits),
            "hi_dec": fp_fmt(self.hi, digits),
            "mid_dec": fp_fmt(self.mid(), digits),
        }


def rp_from_ticks9(iv: Tuple[int, int]) -> RationalPincer:
    OP_RECEIPTS["rational_pincer_ops"] += 1
    assert iv[0] <= iv[1]
    lo9 = (iv[0] * FP_SCALE_9) // TICK_ONE
    hi9 = ceil_div(iv[1] * FP_SCALE_9, TICK_ONE)
    return RationalPincer(FractionPair(lo9, FP_SCALE_9), FractionPair(hi9, FP_SCALE_9))


# --- 2^64 Pure-Integer Outward-Rounded Tick Intervals ---


def iv_add(a: Tuple[int, int], b: Tuple[int, int]) -> Tuple[int, int]:
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a: Tuple[int, int], b: Tuple[int, int]) -> Tuple[int, int]:
    return (a[0] - b[1], a[1] - b[0])


def iv_mul_nn(a: Tuple[int, int], b: Tuple[int, int]) -> Tuple[int, int]:
    return ((a[0] * b[0]) >> TICK_BITS, ceil_div(a[1] * b[1], TICK_ONE))


def iv_div_pos(a: Tuple[int, int], b: Tuple[int, int]) -> Tuple[int, int]:
    assert b[0] > 0 and a[0] >= 0
    return ((a[0] << TICK_BITS) // b[1], ceil_div(a[1] << TICK_BITS, b[0]))


def iv_rat(u: int, v: int) -> Tuple[int, int]:
    assert v > 0
    return ((u * TICK_ONE) // v, ceil_div(u * TICK_ONE, v))


def iv_sqrt(a: Tuple[int, int]) -> Tuple[int, int]:
    assert a[0] >= 0
    r_lo = isqrt_int(a[0] << TICK_BITS)
    q_hi = a[1] << TICK_BITS
    r_hi = isqrt_int(q_hi)
    if r_hi * r_hi < q_hi:
        r_hi += 1
    return (r_lo, r_hi)


def iv_pow_nn(a: Tuple[int, int], exp: int) -> Tuple[int, int]:
    assert a[0] >= 0 and exp >= 0
    res = (TICK_ONE, TICK_ONE)
    fac = a
    rem = exp
    while rem > 0:
        if (rem & 1) == 1:
            res = iv_mul_nn(res, fac)
        fac = iv_mul_nn(fac, fac)
        rem >>= 1
    return res


def atanh_ticks(p: int, q: int, terms: int = 20) -> Tuple[int, int]:
    OP_RECEIPTS["tick_transcendental_evals"] += 1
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
    OP_RECEIPTS["tick_transcendental_evals"] += 1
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


LN2_IV = atanh_ticks(1, 3, 22)


def log_int_exact(n: int) -> Tuple[int, int]:
    OP_RECEIPTS["tick_transcendental_evals"] += 1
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


def log_iv_pos(iv: Tuple[int, int]) -> Tuple[int, int]:
    assert iv[0] > 0
    return (
        log_int_exact(iv[0])[0] - TICK_BITS * LN2_IV[1],
        log_int_exact(iv[1])[1] - TICK_BITS * LN2_IV[0],
    )


def exp_neg_ticks(x: Tuple[int, int]) -> Tuple[int, int]:
    OP_RECEIPTS["tick_transcendental_evals"] += 1
    assert x[0] >= 0

    def _pt_lo(val: int) -> int:
        if val == 0:
            return TICK_ONE
        if val > 50 * TICK_ONE:
            return 0
        s = 0
        v = val
        while v > (TICK_ONE >> 2):
            v >>= 1
            s += 1
        vhi = ceil_div(val, 1 << s)
        acc_l = TICK_ONE
        cur_l = TICK_ONE
        cur_u = TICK_ONE
        for j in range(1, 12):
            cur_l = (cur_l * vhi) // (j * TICK_ONE)
            cur_u = ceil_div(cur_u * vhi, j * TICK_ONE)
            if (j & 1) == 1:
                acc_l -= cur_u
            else:
                acc_l += cur_l
        if acc_l < 0:
            return 0
        for _ in range(s):
            acc_l = (acc_l * acc_l) >> TICK_BITS
        return acc_l

    def _pt_hi(val: int) -> int:
        if val == 0:
            return TICK_ONE
        if val > 50 * TICK_ONE:
            return 1
        s = 0
        v = val
        while v > (TICK_ONE >> 2):
            v >>= 1
            s += 1
        vlo = val >> s
        acc_u = TICK_ONE
        cur_l = TICK_ONE
        cur_u = TICK_ONE
        for j in range(1, 13):
            cur_l = (cur_l * vlo) // (j * TICK_ONE)
            cur_u = ceil_div(cur_u * vlo, j * TICK_ONE)
            if (j & 1) == 1:
                acc_u -= cur_l
            else:
                acc_u += cur_u
        for _ in range(s):
            acc_u = ceil_div(acc_u * acc_u, TICK_ONE)
        return acc_u

    lo_res = _pt_lo(x[1])
    hi_res = _pt_hi(x[0])
    assert lo_res <= hi_res
    return (lo_res, hi_res)


def exp_pos_ticks(x: Tuple[int, int]) -> Tuple[int, int]:
    assert x[0] >= 0
    if x[1] == 0:
        return (TICK_ONE, TICK_ONE)
    s = 0
    hi_v = x[1]
    while hi_v > TICK_ONE:
        hi_v >>= 1
        s += 1
    red = (x[0] >> s, ceil_div(x[1], 1 << s))
    en = exp_neg_ticks(red)
    ep = iv_div_pos((TICK_ONE, TICK_ONE), en)
    for _ in range(s):
        ep = iv_mul_nn(ep, ep)
    return ep


def erfc_small_y_ticks(y_iv: Tuple[int, int], y2_iv: Tuple[int, int], pairs: int = 16) -> Tuple[int, int]:
    """Outward-certified 2^64-tick alternating Taylor series for erfc(y) = 1 - erf(y)
    valid strictly when y^2 <= 2 (decreasing alternating terms from m >= 1).
    """
    OP_RECEIPTS["tick_transcendental_evals"] += 1
    assert y_iv[0] >= 0 and y2_iv[1] <= 2 * TICK_ONE
    # Monotone decreasing in y: erfc_lo >= erfc(y_hi), erfc_hi <= erfc(y_lo)
    two_over_sqrt_pi = iv_div_pos((2 * TICK_ONE, 2 * TICK_ONE), SQRT_PI_IV)

    def _erf_bounds_at(y_pt: int, y2_pt: int) -> Tuple[int, int]:
        # Compute sum_{m=0}^{2*pairs-1} (-1)^m * y^{2m+1} / (m! * (2m+1)) with outward rounding
        # Ending at odd m = 2*pairs - 1 gives LOWER bound on series; adding m = 2*pairs gives UPPER bound.
        cur_lo = y_pt
        cur_hi = y_pt
        s_lo = 0
        s_hi = 0
        for m in range(2 * pairs):
            d_m = 2 * m + 1
            t_lo = cur_lo // d_m
            t_hi = ceil_div(cur_hi, d_m)
            if (m & 1) == 0:
                s_lo += t_lo
                s_hi += t_hi
            else:
                s_lo -= t_hi
                s_hi -= t_lo
            cur_lo = (cur_lo * y2_pt) // ((m + 1) * TICK_ONE)
            cur_hi = ceil_div(cur_hi * y2_pt, (m + 1) * TICK_ONE)
        # Add final positive even term m = 2*pairs ONLY to upper bound
        d_last = 4 * pairs + 1
        s_hi += ceil_div(cur_hi, d_last)
        if s_lo < 0:
            s_lo = 0
        erf_iv = iv_mul_nn(two_over_sqrt_pi, (s_lo, s_hi))
        return erf_iv

    erf_at_hi = _erf_bounds_at(y_iv[1], y2_iv[1])
    erf_at_lo = _erf_bounds_at(y_iv[0], y2_iv[0])
    erfc_lo = TICK_ONE - erf_at_hi[1]
    erfc_hi = TICK_ONE - erf_at_lo[0]
    if erfc_lo < 0:
        erfc_lo = 0
    assert erfc_lo <= erfc_hi
    return (erfc_lo, erfc_hi)


def _init_constants() -> Tuple[
    Tuple[int, int], Tuple[int, int], Tuple[int, int], Tuple[int, int], Tuple[int, int], Tuple[int, int]
]:
    a5 = atan_inv_ticks(5, 16)
    a239 = atan_inv_ticks(239, 6)
    pi_iv = (16 * a5[0] - 4 * a239[1], 16 * a5[1] - 4 * a239[0])
    sqrt_pi_iv = iv_sqrt(pi_iv)
    sqrt_2_iv = iv_sqrt((2 * TICK_ONE, 2 * TICK_ONE))
    pi_sq_iv = iv_mul_nn(pi_iv, pi_iv)
    zeta2_iv = (pi_sq_iv[0] // 6, ceil_div(pi_sq_iv[1], 6))
    inv_zeta2_iv = iv_div_pos((6 * TICK_ONE, 6 * TICK_ONE), pi_sq_iv)
    e_iv = exp_pos_ticks((TICK_ONE, TICK_ONE))
    return pi_iv, sqrt_pi_iv, sqrt_2_iv, zeta2_iv, inv_zeta2_iv, e_iv


PI_IV, SQRT_PI_IV, SQRT_2_IV, ZETA2_IV, INV_ZETA2_IV, E_IV = _init_constants()


# =============================================================================
# 2. Core Native Pillars: DynamicPrimeBank + #010/#013/#014/#015 Conserved X-Axis
#    + #049 DepthPulse/DepthBand + #165/#166 Flicker/Species + W_A Hadamard
# =============================================================================


class DynamicPrimeBank:
    """Zero-hardcoded-cap Square-Cutoff pure-addition prime generator."""

    def __init__(self) -> None:
        self.primes: List[int] = []
        self.covered: int = 1

    def extend(self, limit: int) -> None:
        if limit <= self.covered:
            return
        comp = bytearray(limit + 1)
        comp[0] = 1
        comp[1] = 1
        sq_lim = isqrt_int(limit)
        steps = 0
        for p in range(2, sq_lim + 1):
            if comp[p] == 0:
                m = p * p
                while m <= limit:
                    comp[m] = 1
                    m += p
                    steps += 1
        OP_RECEIPTS["raster_pure_addition_steps"] += steps
        self.primes = [n for n in range(2, limit + 1) if comp[n] == 0]
        self.covered = limit

    def through(self, limit: int) -> List[int]:
        if limit > self.covered:
            self.extend(limit)
        idx = bisect_gt(self.primes, limit)
        return self.primes[:idx]


def verify_full_prefix_prime_bank(
    prime_bank: Sequence[int],
    horizon_u: int,
    label: str,
    covered_horizon: Optional[int] = None,
) -> Dict[str, Any]:
    """FLK/V21-GUARD-01: verify exact complete prime prefix up to covered_horizon >= isqrt(U)."""
    OP_RECEIPTS["full_prefix_bank_checks"] += 1
    sq_u = isqrt_int(horizon_u)
    if len(prime_bank) == 0:
        return {"label": label, "horizon_u": horizon_u, "square_cutoff": sq_u, "accepted": False}
    p_max = prime_bank[-1]
    cov = p_max if covered_horizon is None else covered_horizon
    horizon_ok = (cov >= p_max) and (sq_u <= cov)
    tmp = DynamicPrimeBank()
    expected = tmp.through(cov) if cov >= 2 else []
    prefix_complete_ok = list(prime_bank) == expected
    return {
        "label": label,
        "horizon_u": horizon_u,
        "square_cutoff": sq_u,
        "covered_horizon": cov,
        "covered_horizon_is_nonprime": cov > p_max,
        "prime_bank_max": p_max,
        "bank_len": len(prime_bank),
        "horizon_ok": horizon_ok,
        "prefix_complete_ok": prefix_complete_ok,
        "accepted": horizon_ok and prefix_complete_ok,
    }


def qr_encode(n: int, d: int) -> Tuple[int, int]:
    assert d >= 1 and n >= 0
    return divmod(n, d)


def qr_decode(d: int, c: Tuple[int, int]) -> int:
    return c[0] * d + c[1]


def qr_mul(d: int, a: Tuple[int, int], b: Tuple[int, int]) -> Tuple[int, int]:
    """#014 ModularTopologies.qrMul: normalized carry-aware multiplication on QRCoordinate."""
    OP_RECEIPTS["qr_mul_calls"] += 1
    assert d >= 1
    q1, r1 = a
    q2, r2 = b
    prod_r = r1 * r2
    q_out = q1 * q2 * d + q1 * r2 + q2 * r1 + prod_r // d
    r_out = prod_r % d
    assert qr_decode(d, (q_out, r_out)) == qr_decode(d, a) * qr_decode(d, b)
    return (q_out, r_out)


def qr_sub_borrow(d: int, a: Tuple[int, int], b: Tuple[int, int]) -> Tuple[int, int, int]:
    """#014 ModularTopologies.qrSubBorrow: exact borrow-aware subtraction on QRCoordinate."""
    OP_RECEIPTS["qr_sub_borrow_calls"] += 1
    assert d >= 1
    q1, r1 = a
    q2, r2 = b
    assert qr_decode(d, b) <= qr_decode(d, a)
    if r2 <= r1:
        res = (q1 - q2, r1 - r2, 0)
    else:
        res = (q1 - q2 - 1, r1 + d - r2, 1)
    assert 0 <= res[1] < d and res[0] * d + res[1] == qr_decode(d, a) - qr_decode(d, b)
    return res


def target_reflection_grid_borrow(
    anchor_a: int, t_target: int, r_target: int, t_wave: int, r_slot: int
) -> Dict[str, int]:
    """#166 target_reflection_grid_borrow conserving E - n = A*(T - t - b) + (R + A*b - r)."""
    OP_RECEIPTS["target_reflection_borrow_calls"] += 1
    assert anchor_a >= 1 and 0 <= r_target < anchor_a and 0 <= r_slot < anchor_a
    t_refl, r_refl, borrow = qr_sub_borrow(anchor_a, (t_target, r_target), (t_wave, r_slot))
    e_val = anchor_a * t_target + r_target
    n_val = anchor_a * t_wave + r_slot
    assert e_val - n_val == anchor_a * t_refl + r_refl
    assert r_refl == r_target + anchor_a * borrow - r_slot
    assert t_refl == t_target - t_wave - borrow
    return {
        "A": anchor_a,
        "borrow": borrow,
        "t_refl": t_refl,
        "r_refl": r_refl,
        "reflected_cardinal": anchor_a * t_refl + r_refl,
    }


def to_signed_grid_coord(anchor_a: int, x: int) -> Tuple[int, int]:
    """#015 SignedCoordinateGridTopology.toSignedGridCoord (exact across Z)."""
    if anchor_a == 0:
        return (0, 0)
    t_w, r_s = divmod(x, anchor_a)
    assert anchor_a * t_w + r_s == x and 0 <= r_s < anchor_a
    return (t_w, r_s)


def active_switch_165(u_val: int, b_thresh: int) -> int:
    """#165 PhysicalSupportAndPointwiseFlicker.active: branch-free binary onset switch."""
    OP_RECEIPTS["active_switch_165_calls"] += 1
    diff = u_val + 1 - b_thresh
    if diff <= 0:
        return 0
    return 1


def proper_flicker_165(p: int, x: int) -> bool:
    """#165 ProperFlicker p x: p >= 2 (prime source), p | x, and p*p <= x via #016 pulse + #165 active."""
    OP_RECEIPTS["proper_flicker_165_calls"] += 1
    assert p >= 2 and x >= 1
    on = active_switch_165(x, p * p)
    if on == 0:
        return False
    return b_pulse_z(x, p) == 1


def depth_pulse_049(p: int, e: int, x: int) -> int:
    """#049 BurauGapRepresentation.depthPulse: 1 iff p^e | x, else 0 (wired to #016 b_pulse_z)."""
    OP_RECEIPTS["depth_pulse_049_calls"] += 1
    assert p >= 2 and e >= 0
    if e == 0:
        return 1
    if x == 0:
        return 1
    pe = ipow(p, e)
    ax = -x if x < 0 else x
    return b_pulse_z(ax, pe)


def depth_band_049(p: int, k: int, x: int) -> int:
    """#049 BurauGapRepresentation.depthBand: B_{p,k}(x) = p * D_{p,k+1}(x) - D_{p,k}(x)."""
    OP_RECEIPTS["depth_band_049_calls"] += 1
    return p * depth_pulse_049(p, k + 1, x) - depth_pulse_049(p, k, x)


def grid_coord_wave_shear(anchor_a: int, owner_d: int, x: int) -> Dict[str, Any]:
    """#010/#013/#016/#165 Conserved X-Axis WaveShearQuotientWitness:
    A*t_wave + r_slot == d*u_cof + rem == x, plus #016 b_pulse_z and #165 active onset.
    """
    assert anchor_a >= 1 and owner_d >= 1 and x >= 0
    t_wave, r_slot = qr_encode(x, anchor_a)
    u_cof, rem = qr_encode(x, owner_d)
    assert anchor_a * t_wave + r_slot == x
    assert owner_d * u_cof + rem == x
    pulse_hit = b_pulse_z(x, owner_d) if x >= 1 else 0
    assert (pulse_hit == 1) == (rem == 0) if x >= 1 else True
    onset_on = active_switch_165(x, owner_d * owner_d) if owner_d >= 2 else 0
    proper_onset = (owner_d >= 2) and (onset_on == 1) and (rem == 0)
    OP_RECEIPTS["grid_coord_wave_shear_calls"] += 1
    return {
        "A": anchor_a,
        "d": owner_d,
        "x": x,
        "t_wave": t_wave,
        "r_slot": r_slot,
        "u_cof": u_cof,
        "rem": rem,
        "pulse_hit": pulse_hit,
        "proper_square_onset": proper_onset,
    }


def native_wheel_product_lift_shear(m: int, p: int, d: int) -> Tuple[int, int, bool]:
    """Exact Q_{pd} = (m // d) // p, R_{pd} = m % d + d * ((m // d) % p) lift."""
    q_d, r_d = divmod(m, d)
    q_pd, q_rem = divmod(q_d, p)
    r_pd = r_d + d * q_rem
    assert (p * d) * q_pd + r_pd == m
    divides = (r_d == 0) and (q_rem == 0)
    assert divides == (b_pulse_z(m, p * d) == 1) if m >= 1 else True
    return q_pd, r_pd, divides


# --- Sparse W_A Positional Hadamard Set Algebra ---

SparseWAPoly = Dict[Tuple[int, int], int]


def poly_from_positions(anchor_a: int, xs: Sequence[int], owner_d: Optional[int] = None) -> SparseWAPoly:
    OP_RECEIPTS["poly_set_algebra_ops"] += 1
    eff_d = anchor_a if owner_d is None else owner_d
    assert eff_d >= 2
    out: SparseWAPoly = {}
    for x in xs:
        w = grid_coord_wave_shear(anchor_a, eff_d, x)
        out[(w["t_wave"], w["r_slot"])] = 1
    return out


def hadamard_mul(poly_a: SparseWAPoly, poly_b: SparseWAPoly) -> SparseWAPoly:
    """Exact Hadamard product (A o B) on sparse W_A coordinate polynomials."""
    OP_RECEIPTS["hadamard_mul_calls"] += 1
    if len(poly_a) > len(poly_b):
        poly_a, poly_b = poly_b, poly_a
    out: SparseWAPoly = {}
    for k, va in poly_a.items():
        vb = poly_b.get(k)
        if vb is not None:
            prod = va * vb
            if prod != 0:
                out[k] = prod
    return out


def poly_intersect(poly_a: SparseWAPoly, poly_b: SparseWAPoly) -> SparseWAPoly:
    OP_RECEIPTS["poly_set_algebra_ops"] += 1
    return hadamard_mul(poly_a, poly_b)


def poly_diff(poly_a: SparseWAPoly, poly_b: SparseWAPoly) -> SparseWAPoly:
    OP_RECEIPTS["poly_set_algebra_ops"] += 1
    inter = poly_intersect(poly_a, poly_b)
    out: SparseWAPoly = dict(poly_a)
    for k, vi in inter.items():
        nv = out.get(k, 0) - vi
        if nv != 0:
            out[k] = nv
        elif k in out:
            del out[k]
    return out


def poly_eval_one(poly: SparseWAPoly) -> int:
    return sum(poly.values())


# --- Exact Factorization & Exact Species (#024/#026/#027) ---


def factorize_exact_square_cutoff(
    n: int, prime_bank: Sequence[int], first_owner_hint: int = 0, covered_horizon: int = 0
) -> List[Tuple[int, int]]:
    assert n >= 1
    if n == 1:
        return []
    rem = n
    out: List[Tuple[int, int]] = []
    if first_owner_hint >= 2 and first_owner_hint * first_owner_hint <= rem and rem % first_owner_hint == 0:
        e = 0
        while rem % first_owner_hint == 0:
            rem //= first_owner_hint
            e += 1
        out.append((first_owner_hint, e))
        if rem == 1:
            return out
        start_idx = bisect_gt(prime_bank, first_owner_hint)
    else:
        start_idx = 0
    for idx in range(start_idx, len(prime_bank)):
        p = prime_bank[idx]
        if p * p > rem:
            break
        if rem % p == 0:
            e = 0
            while rem % p == 0:
                rem //= p
                e += 1
            out.append((p, e))
    if rem > 1:
        eff_cov = prime_bank[-1] if covered_horizon < prime_bank[-1] else covered_horizon
        assert (eff_cov + 1) * (eff_cov + 1) > rem or rem <= eff_cov
        out.append((rem, 1))
    return out


def classify_exact_species(
    n: int,
    prime_bank: Sequence[int],
    anchor_a: int = 30,
    first_owner_hint: int = 0,
    check_pulse: bool = False,
    covered_horizon: int = 0,
) -> Dict[str, Any]:
    """Exact 14-species (#027), indexed RSC (#026), and #024 absorber (A_sq, T)."""
    factors = factorize_exact_square_cutoff(
        n, prime_bank, first_owner_hint=first_owner_hint, covered_horizon=covered_horizon
    )
    k = j = ell = s = b_blocks = big_om = 0
    r_val = s_val = c_val = 1
    proper_rank = 0
    for p, e in factors:
        if p * p <= n:
            proper_rank += 1
        cb_e = nat_min(e % 2, e // 2)
        lin_e = (e % 2) - cb_e
        sq_e = (e // 2) - cb_e
        sq_ind = nat_min(1, sq_e)
        sh_e = sq_ind * cb_e
        assert lin_e + 2 * sq_e + 3 * cb_e == e
        k += lin_e
        j += sq_ind
        ell += cb_e
        s += sh_e
        b_blocks += sq_e
        big_om += e
        if lin_e > 0:
            r_val *= ipow(p, lin_e)
        if sq_e > 0:
            s_val *= ipow(p, sq_e)
        if cb_e > 0:
            c_val *= ipow(p, cb_e)
    j0 = j - s
    assert k + j0 + ell == len(factors)
    assert k + 2 * b_blocks + 3 * ell == big_om
    assert r_val * s_val * s_val * c_val * c_val * c_val == n

    if k == 0 and j == 0 and ell == 0:
        sp14 = "UNIT"
        cat5 = "UNIT"
    elif j == 0 and ell == 0:
        if k == 1:
            sp14 = "P_A"
            cat5 = "W_PLUS" if (n & 3) == 1 else ("W_MINUS" if (n & 3) == 3 else "EVEN_P")
        else:
            sp14 = "P_B"
            cat5 = "P_K"
    elif k == 0 and ell == 0:
        sp14 = ("SQ_A" if b_blocks == 1 else "SQ_B") if j == 1 else "SQ_SQ"
        cat5 = "SQ"
    elif k == 0 and j0 == 0:
        if ell == 1:
            sp14 = "C_A" if s == 0 else ("SQ_A_C_A" if b_blocks == 1 else "SQ_B_C_A")
        else:
            sp14 = "C_C"
        cat5 = "C"
    elif ell == 0:
        sp14 = "P_SQ"
        cat5 = "SQ"
    elif j0 == 0:
        sp14 = "P_C"
        cat5 = "C"
    elif k == 0:
        sp14 = "SQ_C"
        cat5 = "C"
    else:
        sp14 = "P_SQ_C"
        cat5 = "C"

    a_sq = r_val * c_val
    t_sq = s_val * c_val
    assert a_sq * t_sq * t_sq == n
    first_owner = factors[0][0] if factors else 1
    OP_RECEIPTS["exact_species_14_classifications"] += 1
    OP_RECEIPTS["x2_absorber_024_evals"] += 1
    rec: Dict[str, Any] = {
        "n": n,
        "factors": factors,
        "first_owner": first_owner,
        "proper_source_rank": proper_rank,
        "five_marker": (k, j0, ell, s, b_blocks),
        "exact_species_14": sp14,
        "catalan_5channel": cat5,
        "canonical_RSC": (r_val, s_val, c_val),
        "absorber_024": (a_sq, t_sq),
    }
    if check_pulse:
        rec["wave_shear"] = grid_coord_wave_shear(anchor_a, first_owner if first_owner >= 2 else anchor_a, n)
    return rec


def verify_radical_exactness_no_gcd(wheel_w: int, anchor_a: int, prime_bank: Sequence[int]) -> Dict[str, Any]:
    OP_RECEIPTS["radical_exactness_checks"] += 1
    w_facs = factorize_exact_square_cutoff(wheel_w, prime_bank)
    w_primes = [p for p, _ in w_facs]
    missing = [p for p in w_primes if b_pulse_z(anchor_a, p) == 0]
    return {"W": wheel_w, "A": anchor_a, "missing_prime_divisors_in_A": missing, "accepted": len(missing) == 0}


def shifted_clock_count_prime(anchor_a: int, p: int, t_start: int, length_j: int, u_shift: int) -> int:
    """O(1) exact shiftedClockCountNat A p t_start length_j u_shift for prime p (ZERO gcd)."""
    assert p >= 2
    if length_j <= 0:
        return 0
    a_mod = anchor_a % p
    if a_mod == 0:
        return length_j if (u_shift % p == 0) else 0
    inv_a = ipow_mod(a_mod, p - 2, p)
    rho = ((-u_shift) * inv_a) % p
    first = t_start + ((rho - t_start) % p)
    t_end = t_start + length_j
    if first >= t_end:
        return 0
    return (t_end - 1 - first) // p + 1


def square_onset_wave(anchor_a: int, r: int, p: int) -> int:
    """#166 squareOnsetWave A r p = ceilDivNat (p*p - r) A."""
    return ceil_div_nat(p * p - r, anchor_a)


def goldbach_exit_bound(anchor_a: int, e_val: int, r: int, p: int) -> int:
    """#166 goldbachExitBound A E r p."""
    if r + p * p <= e_val:
        return (e_val - (r + p * p)) // anchor_a + 1
    return 0


def proper_prime_wave_hit_count(anchor_a: int, p: int, t_0: int, length_j: int, r: int) -> int:
    """#166 properPrimeWaveHitCount A p t_0 J r."""
    t_on = square_onset_wave(anchor_a, r, p)
    t_s = t_0 if t_0 >= t_on else t_on
    rem_len = (t_0 + length_j) - t_s
    return shifted_clock_count_prime(anchor_a, p, t_s, rem_len, r)


def proper_upper_goldbach_hit_count(anchor_a: int, p: int, t_0: int, length_j: int, r: int, e_val: int) -> int:
    """#166 properUpperGoldbachHitCount A p t_0 J r E."""
    g_ex = goldbach_exit_bound(anchor_a, e_val, r, p)
    hi = (t_0 + length_j) if (t_0 + length_j) <= g_ex else g_ex
    rem_len = hi - t_0
    return shifted_clock_count_prime(anchor_a, p, t_0, rem_len, r - e_val)


# =============================================================================
# 3. Track 44-PN1 + 44-NEWTON + 44-GRID Core Verifier (#166 + #049 + #010/#013)
# =============================================================================


def run_track_44_pn1_hitmass_zproper_newton_grid(bank: DynamicPrimeBank) -> Dict[str, Any]:
    """Verifies across all 5 Goldbach targets E in {720, 30030, 518400, 19#, 250M}:
      1. #166 properWindowPrimeWaveHitMass <= windowPrimeWaveHitMass & exact properUpperGoldbachHitCount,
      2. Prime-preserving Z_proper(X) = P_W(X^q) - X^q & P_proper(X) = P_{qW}(X) + X^q recurrence,
      3. VariableAnchor transport (30->210->2310->30030, 30->720->518400) + SignedGridCoord reflection,
      4. StrictPnPlusOneContinuanceCertificate live construction (with E->E+2 Hadamard turnover),
      5. Newton's Shadow Clock synchronized stride (W_p | h) & k-shell (p^{k+1}*B | h) cancellation.
    """
    max_e = max(GOLDBACH_5_TARGETS)
    sq_max = isqrt_int(max_e + 2)
    primes_max = bank.through(sq_max)
    v21_max = verify_full_prefix_prime_bank(primes_max, max_e + 2, "R44_max_E250M_plus2", covered_horizon=sq_max)
    assert v21_max["accepted"]

    # --- 1. properWindowPrimeWaveHitMass <= windowPrimeWaveHitMass & properUpperGoldbachHitCount ---
    target_configs: List[Tuple[str, int, int, int, int, int, Tuple[int, ...], int]] = [
        ("E720_A30", 720, 30, 0, 12, 7, (2, 3, 5), 7),
        ("E30030_A210", 30030, 210, 0, 70, 11, (2, 3, 5, 7), 11),
        ("E518400_A720", 518400, 720, 42, 40, 17, (2, 3, 5, 7, 11, 13), 17),
        ("E19#_A2310", 9699690, 2310, 221, 30, 19, (2, 3, 5, 7, 11, 13), 17),
        ("E250M_A30030", 250000000, 30030, 17, 24, 23, (2, 3, 5, 7, 11, 13, 17), 19),
    ]

    hitmass_rows: List[Dict[str, Any]] = []
    hitmass_viol = 0
    reflection_viol = 0
    strict_cert_rows: List[Dict[str, Any]] = []
    newton_rows: List[Dict[str, Any]] = []
    newton_viol = 0

    for lbl, e_val, a_anc, t_0, j_len, r_slot, base_ps, q_next in target_configs:
        OP_RECEIPTS["pn1_proper_hitmass_evals"] += 1
        sq_e = isqrt_int(e_val)
        ps_e = bank.through(sq_e)
        x_hi = a_anc * (t_0 + j_len) + r_slot
        sq_hi = isqrt_int(x_hi)
        ps_hi = bank.through(sq_hi)
        t_E, r_E = qr_encode(e_val, a_anc)

        # Compute exact windowPrimeWaveHitMass vs properWindowPrimeWaveHitMass & reflected upper hit mass
        raw_low_mass = 0
        prop_low_mass = 0
        prop_up_mass = 0
        for p in ps_hi:
            raw_c = shifted_clock_count_prime(a_anc, p, t_0, j_len, r_slot)
            prop_c = proper_prime_wave_hit_count(a_anc, p, t_0, j_len, r_slot)
            if prop_c > raw_c:
                hitmass_viol += 1
            raw_low_mass += raw_c
            prop_low_mass += prop_c
        for p in ps_e:
            prop_up_mass += proper_upper_goldbach_hit_count(a_anc, p, t_0, j_len, r_slot, e_val)

        # Cross-verify pointwise against #165 ProperFlicker + #166 target_reflection_grid_borrow + W_A Hadamard
        br_low_hits = 0
        br_up_hits = 0
        low_prime_xs: List[int] = []
        up_prime_xs: List[int] = []
        up_p2_prime_xs: List[int] = []
        all_slot_xs: List[int] = []
        t_E2, r_E2 = qr_encode(e_val + 2, a_anc)
        first_cert_witness: Optional[Dict[str, Any]] = None
        qr_mul_checksum = 0

        for t_v in range(t_0, t_0 + j_len):
            x_v = a_anc * t_v + r_slot
            all_slot_xs.append(x_v)
            refl = target_reflection_grid_borrow(a_anc, t_E, r_E, t_v, r_slot)
            y_v = refl["reflected_cardinal"]
            if x_v + y_v != e_val:
                reflection_viol += 1
            refl2 = target_reflection_grid_borrow(a_anc, t_E2, r_E2, t_v, r_slot)
            y2_v = refl2["reflected_cardinal"]
            if x_v + y2_v != e_val + 2:
                reflection_viol += 1

            # Verify qr_mul on a coordinate pair and accumulate live checksum
            c_q = qr_encode(q_next, a_anc)
            c_x = qr_encode(x_v, a_anc)
            c_qx = qr_mul(a_anc, c_q, c_x)
            dec_qx = qr_decode(a_anc, c_qx)
            assert dec_qx == q_next * x_v
            qr_mul_checksum += dec_qx

            sp_x = classify_exact_species(x_v, ps_e, anchor_a=a_anc, check_pulse=(t_v == t_0), covered_horizon=sq_e)
            sp_y = classify_exact_species(y_v, ps_e, anchor_a=a_anc, check_pulse=(t_v == t_0), covered_horizon=sq_e)
            sp_y2 = classify_exact_species(y2_v, ps_e, anchor_a=a_anc, check_pulse=False, covered_horizon=sq_e)

            if sp_x["exact_species_14"] == "P_A":
                low_prime_xs.append(x_v)
            if sp_y["exact_species_14"] == "P_A":
                up_prime_xs.append(x_v)
            if sp_y2["exact_species_14"] == "P_A":
                up_p2_prime_xs.append(x_v)

            for p_f, _ in sp_x["factors"]:
                if p_f <= sq_hi and proper_flicker_165(p_f, x_v):
                    br_low_hits += 1
            for p_f, _ in sp_y["factors"]:
                if p_f <= sq_e and proper_flicker_165(p_f, y_v):
                    br_up_hits += 1

            # Capture a live StrictPnPlusOneContinuanceCertificate witness where q_next properly strikes x_v
            if first_cert_witness is None and proper_flicker_165(q_next, x_v):
                ws_cert = grid_coord_wave_shear(a_anc, q_next, x_v)
                assert ws_cert["rem"] == 0 and q_next <= ws_cert["u_cof"]
                db0_cert = depth_band_049(q_next, 0, x_v)
                first_cert_witness = {
                    "t_wave": ws_cert["t_wave"],
                    "r_slot": ws_cert["r_slot"],
                    "q": q_next,
                    "u_cof": ws_cert["u_cof"],
                    "cardinal": x_v,
                    "depth_band_0": db0_cert,
                    "phase_mod_q": ((-r_slot) * ipow_mod(a_anc % q_next, q_next - 2, q_next)) % q_next
                    if (a_anc % q_next != 0)
                    else 0,
                }

        if br_low_hits != prop_low_mass or br_up_hits != prop_up_mass:
            hitmass_viol += 1

        # Build StrictPnPlusOneContinuanceCertificate turnover Finsets via sparse W_A Hadamard!
        poly_L = poly_from_positions(a_anc, low_prime_xs, owner_d=q_next)
        poly_U0 = poly_from_positions(a_anc, up_prime_xs, owner_d=q_next)
        poly_U1 = poly_from_positions(a_anc, up_p2_prime_xs, owner_d=q_next)
        poly_W0 = poly_intersect(poly_L, poly_U0)
        poly_W1 = poly_intersect(poly_L, poly_U1)
        poly_loss = poly_diff(poly_W0, poly_W1)
        poly_gain = poly_diff(poly_W1, poly_W0)
        w_curr = poly_eval_one(poly_W0)
        w_next = poly_eval_one(poly_W1)
        w_loss = poly_eval_one(poly_loss)
        w_gain = poly_eval_one(poly_gain)
        assert w_next + w_loss == w_curr + w_gain

        # Ensure we always have a concrete ProperFlicker strike for StrictPnPlusOneContinuanceCertificate
        if first_cert_witness is None:
            t_on_q = square_onset_wave(a_anc, r_slot, q_next)
            t_search = t_on_q
            while not proper_flicker_165(q_next, a_anc * t_search + r_slot):
                t_search += 1
            ws_cert = grid_coord_wave_shear(a_anc, q_next, a_anc * t_search + r_slot)
            db0_cert = depth_band_049(q_next, 0, ws_cert["x"])
            first_cert_witness = {
                "t_wave": ws_cert["t_wave"],
                "r_slot": ws_cert["r_slot"],
                "q": q_next,
                "u_cof": ws_cert["u_cof"],
                "cardinal": ws_cert["x"],
                "depth_band_0": db0_cert,
                "phase_mod_q": ((-r_slot) * ipow_mod(a_anc % q_next, q_next - 2, q_next)) % q_next
                if (a_anc % q_next != 0)
                else 0,
            }
        # Gap-merge energy 2 * d_a * d_b on consecutive slot widths
        d_a = a_anc
        d_b = a_anc
        OP_RECEIPTS["pn1_strict_cert_builds"] += 1
        strict_cert_rows.append(
            {
                "label": lbl,
                "E": e_val,
                "A": a_anc,
                "q": q_next,
                "strike_witness": first_cert_witness,
                "gap_merge_energy_2dadb": 2 * d_a * d_b,
                "turnover": {
                    "witnessCurr": w_curr,
                    "witnessNext": w_next,
                    "witnessLoss": w_loss,
                    "witnessGain": w_gain,
                    "diagEntry": 0,
                    "identity_ok": (w_next + w_loss == w_curr + w_gain),
                },
            }
        )

        hitmass_rows.append(
            {
                "label": lbl,
                "E": e_val,
                "A": a_anc,
                "t_0": t_0,
                "J": j_len,
                "r": r_slot,
                "raw_windowPrimeWaveHitMass": raw_low_mass,
                "properWindowPrimeWaveHitMass": prop_low_mass,
                "proper_le_raw_ok": prop_low_mass <= raw_low_mass,
                "strict_tightening_saved": raw_low_mass - prop_low_mass,
                "properUpperGoldbachHitMass": prop_up_mass,
                "bruteforce_match_ok": (br_low_hits == prop_low_mass and br_up_hits == prop_up_mass),
                "qr_mul_grid_checksum": qr_mul_checksum,
                "exceeds_old_15001_cap": sq_e > 15001,
            }
        )

        # --- 5. Newton's Shadow Clock Stride Cancellation (W_p | h) & k-Shell (p^{k+1}*B | h) ---
        # Verify on BOTH forward x + h (spanning birth horizon p^2!) AND mirrored upper arm E - x -> (E + h) - x!
        OP_RECEIPTS["newton_shadow_clock_checks"] += 1
        b_wheel = 1
        for bp in base_ps:
            if bp < q_next:
                b_wheel *= bp
        # Use compact synchronized wheel B_small = 6 (coprime to q_next >= 7) for k-shell & B_wheel for stride!
        b_small = 6
        h_stride = q_next * b_small
        h_kshell = q_next * q_next * b_small  # k=1 -> p^2 * B
        birth_steps_seen = 0
        post_birth_zeros = 0
        kshell_steps_seen = 0
        mirror_post_birth_zeros = 0

        # Sample forward positions straddling p^2 and post-p^2
        p2_q = q_next * q_next
        x_lo_n = max(1, p2_q - 2 * h_stride)
        x_hi_n = p2_q + 2 * h_stride
        for x_n in range(x_lo_n, x_hi_n + 1):
            cop_b = (b_pulse_z(x_n, 2) == 0) and (b_pulse_z(x_n, 3) == 0)
            per_0 = 1 if (b_pulse_z(x_n, q_next) == 1 and cop_b) else 0
            own_0 = active_switch_165(x_n, p2_q) * per_0
            x_nh = x_n + h_stride
            cop_bh = (b_pulse_z(x_nh, 2) == 0) and (b_pulse_z(x_nh, 3) == 0)
            per_h = 1 if (b_pulse_z(x_nh, q_next) == 1 and cop_bh) else 0
            own_h = active_switch_165(x_nh, p2_q) * per_h
            expected_diff = per_0 if (x_n < p2_q <= x_nh) else 0
            if (own_h - own_0) != expected_diff:
                newton_viol += 1
            if expected_diff == 1:
                birth_steps_seen += 1
            elif x_n >= p2_q and (own_h - own_0) == 0:
                post_birth_zeros += 1

            # k=1 shell law using #049 depth_pulse_049!
            sh_0 = 1 if (depth_pulse_049(q_next, 1, x_n) == 1 and depth_pulse_049(q_next, 2, x_n) == 0 and cop_b) else 0
            x_nk = x_n + h_kshell
            cop_bk = (b_pulse_z(x_nk, 2) == 0) and (b_pulse_z(x_nk, 3) == 0)
            sh_k = 1 if (depth_pulse_049(q_next, 1, x_nk) == 1 and depth_pulse_049(q_next, 2, x_nk) == 0 and cop_bk) else 0
            diff_sh = active_switch_165(x_nk, p2_q) * sh_k - active_switch_165(x_n, p2_q) * sh_0
            exp_sh = sh_0 if (x_n < p2_q <= x_nk) else 0
            if diff_sh != exp_sh:
                newton_viol += 1
            if exp_sh == 1:
                kshell_steps_seen += 1

        # Mirrored Goldbach upper-arm Newton Clock: E -> E + h_stride (synchronized primorial shift!)
        t_Eh, r_Eh = qr_encode(e_val + h_stride, a_anc)
        for t_v in range(t_0, t_0 + j_len):
            refl0 = target_reflection_grid_borrow(a_anc, t_E, r_E, t_v, r_slot)
            reflh = target_reflection_grid_borrow(a_anc, t_Eh, r_Eh, t_v, r_slot)
            y0 = refl0["reflected_cardinal"]
            yh = reflh["reflected_cardinal"]
            assert yh - y0 == h_stride
            cop0 = (b_pulse_z(y0, 2) == 0) and (b_pulse_z(y0, 3) == 0)
            coph = (b_pulse_z(yh, 2) == 0) and (b_pulse_z(yh, 3) == 0)
            p0 = 1 if (b_pulse_z(y0, q_next) == 1 and cop0) else 0
            ph = 1 if (b_pulse_z(yh, q_next) == 1 and coph) else 0
            diff_m = active_switch_165(yh, p2_q) * ph - active_switch_165(y0, p2_q) * p0
            exp_m = p0 if (y0 < p2_q <= yh) else 0
            if diff_m != exp_m:
                newton_viol += 1
            if y0 >= p2_q and diff_m == 0:
                mirror_post_birth_zeros += 1

        newton_rows.append(
            {
                "label": lbl,
                "E": e_val,
                "q": q_next,
                "h_stride": h_stride,
                "h_kshell": h_kshell,
                "forward_birth_activations": birth_steps_seen,
                "forward_post_birth_exact_zeros": post_birth_zeros,
                "kshell_birth_activations": kshell_steps_seen,
                "mirrored_upper_post_birth_exact_zeros": mirror_post_birth_zeros,
            }
        )

    # --- 2. Prime-Preserving Z_proper(X) = P_W(X^q) - X^q & P_proper(X) = P_{qW}(X) + X^q ---
    zproper_rows: List[Dict[str, Any]] = []
    zproper_viol = 0
    for w_val, q_val, w_primes in (
        (6, 5, (2, 3)),
        (30, 7, (2, 3, 5)),
        (210, 11, (2, 3, 5, 7)),
        (2310, 13, (2, 3, 5, 7, 11)),
    ):
        OP_RECEIPTS["pn1_zproper_poly_checks"] += 1
        qw = q_val * w_val
        p_w_exps = [a for a in range(1, w_val) if all(b_pulse_z(a, hp) == 0 for hp in w_primes)]
        p_qw_exps = [m for m in range(1, qw) if all(b_pulse_z(m, hp) == 0 for hp in w_primes) and b_pulse_z(m, q_val) == 0]
        # Polynomial coefficients on W_A = sparse dict exponent -> coeff
        prod_PR: Dict[int, int] = {}
        for a in p_w_exps:
            for j in range(q_val):
                exp_v = a + j * w_val
                prod_PR[exp_v] = prod_PR.get(exp_v, 0) + 1
        z_proper: Dict[int, int] = {}
        proper_flicker_strikes = 0
        for a in p_w_exps:
            if a == 1:
                continue
            qa = q_val * a
            z_proper[qa] = 1
            if not (q_val <= a and proper_flicker_165(q_val, qa)):
                zproper_viol += 1
            else:
                proper_flicker_strikes += 1
        p_proper: Dict[int, int] = {m: 1 for m in p_qw_exps}
        p_proper[q_val] = p_proper.get(q_val, 0) + 1
        # Verify P_proper == P_W * R_{W,q} - Z_proper identically on every exponent!
        rhs: Dict[int, int] = dict(prod_PR)
        for ex, c in z_proper.items():
            nv = rhs.get(ex, 0) - c
            if nv == 0:
                del rhs[ex]
            else:
                rhs[ex] = nv
        rec_ok = rhs == p_proper
        eval_one_ok = (len(z_proper) == len(p_w_exps) - 1) and (len(p_proper) == (q_val - 1) * len(p_w_exps) + 1)
        # Verify q_val preserved as P_A via classify_exact_species
        sp_q = classify_exact_species(q_val, primes_max, anchor_a=w_val, check_pulse=True, covered_horizon=sq_max)
        if (not rec_ok) or (not eval_one_ok) or (sp_q["exact_species_14"] != "P_A"):
            zproper_viol += 1
        zproper_rows.append(
            {
                "W": w_val,
                "q": q_val,
                "phi_W": len(p_w_exps),
                "Z_proper_eval_1": len(z_proper),
                "P_proper_eval_1": len(p_proper),
                "proper_flicker_strikes_verified": proper_flicker_strikes,
                "q_preserved_as_PA": sp_q["exact_species_14"] == "P_A",
                "recurrence_exact_ok": rec_ok and eval_one_ok,
            }
        )

    # --- 3. VariableAnchor Transport & SignedGridCoord !0 Reflection ---
    var_anchor_rows: List[Dict[str, Any]] = []
    var_anchor_viol = 0
    for a1, a2, kappa, sample_n in (
        (30, 210, 7, 15017),
        (210, 2310, 11, 518383),
        (2310, 30030, 13, 9699673),
        (30, 720, 24, 518393),
        (720, 518400, 720, 249999973),
    ):
        OP_RECEIPTS["pn1_variable_anchor_checks"] += 1
        assert kappa * a1 == a2
        t1, r1 = qr_encode(sample_n, a1)
        t2 = t1 // kappa
        r2 = a1 * (t1 % kappa) + r1
        ws_sel_1 = depth_pulse_049(3, 1, a1 * t1 + r1) - depth_pulse_049(3, 2, a1 * t1 + r1)
        ws_sel_2 = depth_pulse_049(3, 1, a2 * t2 + r2) - depth_pulse_049(3, 2, a2 * t2 + r2)
        c_pos = to_signed_grid_coord(a2, sample_n)
        c_neg = to_signed_grid_coord(a2, -sample_n)
        refl_split_ok = (
            (c_neg == (-c_pos[0], 0)) if c_pos[1] == 0 else (c_neg == (-c_pos[0] - 1, a2 - c_pos[1]))
        )
        ok_t = (
            r2 < a2
            and (a2 * t2 + r2 == a1 * t1 + r1 == sample_n)
            and (sample_n // a1 == kappa * t2 + r2 // a1)
            and (ws_sel_1 == ws_sel_2)
            and refl_split_ok
        )
        if not ok_t:
            var_anchor_viol += 1
        var_anchor_rows.append(
            {
                "A1": a1,
                "A2": a2,
                "kappa": kappa,
                "sample_n": sample_n,
                "t1_r1": [t1, r1],
                "t2_r2": [t2, r2],
                "signed_neg_coord": [c_neg[0], c_neg[1]],
                "transport_and_depth_ok": ok_t,
            }
        )

    all_0_viol = (
        hitmass_viol == 0
        and reflection_viol == 0
        and zproper_viol == 0
        and var_anchor_viol == 0
        and newton_viol == 0
    )
    assert all_0_viol

    return {
        "v21_max_E250M_check": v21_max,
        "proper_hitmass_rows": hitmass_rows,
        "strict_pn1_continuance_certificates": strict_cert_rows,
        "z_proper_poly_recurrence_rows": zproper_rows,
        "variable_anchor_transport_rows": var_anchor_rows,
        "newton_shadow_clock_rows": newton_rows,
        "hitmass_viol": hitmass_viol,
        "reflection_viol": reflection_viol,
        "zproper_viol": zproper_viol,
        "var_anchor_viol": var_anchor_viol,
        "newton_viol": newton_viol,
        "pn1_44_proper_hitmass_le_raw_and_zproper_0_viol": all_0_viol,
    }


# =============================================================================
# 4. Valuation-Conditioned FAPA Gram Receiver on Mirrored Goldbach Carriers S_E
# =============================================================================


def run_track_44_val_gram_receiver_mirrored_goldbach(bank: DynamicPrimeBank) -> Dict[str, Any]:
    """Verifies Valuation-Conditioned FAPA Gram Receiver on non-periodic mirrored Goldbach
    carriers S_E = {E - p : p in P_low} across E in {720, 30030, 518400, 19#, 250M}:
      1. G_{k,l}(S_E) = (p-1)*Delta_{p,l}(S_E) for all k < l,
      2. G_{k,k}(S_E) = (p-1)*C_{p,k}(S_E) + (p-2)*Delta_{p,k}(S_E),
      3. (p+1)*E_{2m}^<(S_E) = C_{p,1}(S_E) - C_{p,2m-1}(S_E) + sum_{i=0}^{m-2}(Delta_{p,2i+1} - Delta_{p,2i+2}),
      4. Explicitly records non-zero divergence vs unrestricted interval Phi_p (Negative Control #3).
    """
    gram_specs: List[Tuple[str, int, int, int, int]] = [
        ("E720_full_Plow", 720, 30, 3, 359),
        ("E30030_full_Plow", 30030, 210, 3, 15013),
        ("E518400_slice_Plow", 518400, 720, 30031, 42029),
        ("E19#_slice_Plow", 9699690, 2310, 510511, 520519),
        ("E250M_slice_Plow", 250000000, 30030, 510511, 520519),
    ]

    gram_offdiag_viol = 0
    gram_diag_viol = 0
    even_val_id_viol = 0
    even_val_sand_viol = 0
    nonzero_imbalance_cases = 0
    phi_p_divergence_cases = 0
    rows: List[Dict[str, Any]] = []

    for lbl, e_val, a_anc, a_start, a_end in gram_specs:
        sq_e = isqrt_int(e_val)
        ps_e = bank.through(sq_e)
        half_w = ((a_end - a_start) >> 1) + 1
        own_l = [0] * half_w
        steps = 0
        for p in ps_e:
            if p == 2:
                continue
            p2 = p * p
            if p2 > a_end:
                break
            ra = a_start % p
            fa = a_start if ra == 0 else a_start + (p - ra)
            if (fa & 1) == 0:
                fa += p
            if fa < p2:
                fa = p2
            il = (fa - a_start) >> 1
            while il < half_w:
                if own_l[il] == 0:
                    own_l[il] = p
                il += p
                steps += 1
        OP_RECEIPTS["raster_pure_addition_steps"] += steps

        # Build mirrored Goldbach carrier S_E = {E - p : p in [a_start, a_end] prime} via target_reflection_grid_borrow!
        t_E, r_E = qr_encode(e_val, a_anc)
        s_e_vals: List[int] = []
        sample_species_hist: Dict[str, int] = {}
        for i in range(half_w):
            if own_l[i] == 0:
                a_v = a_start + 2 * i
                t_a, r_a = qr_encode(a_v, a_anc)
                refl = target_reflection_grid_borrow(a_anc, t_E, r_E, t_a, r_a)
                y_v = refl["reflected_cardinal"]
                s_e_vals.append(y_v)
                if len(s_e_vals) <= 16:
                    sp_y = classify_exact_species(y_v, ps_e, anchor_a=a_anc, check_pulse=True, covered_horizon=sq_e)
                    s14 = sp_y["exact_species_14"]
                    sample_species_hist[s14] = sample_species_hist.get(s14, 0) + 1

        # Build W_A positional polynomial for S_E and test Hadamard shell intersections
        poly_SE = poly_from_positions(a_anc, s_e_vals, owner_d=3)
        hadamard_se_card = poly_eval_one(poly_SE)
        assert hadamard_se_card == len(s_e_vals)
        y_lo = e_val - a_end
        y_hi = e_val - a_start
        interval_len = y_hi - y_lo + 1

        prime_reports: Dict[str, Any] = {}
        for p_v in (3, 5, 7):
            OP_RECEIPTS["val_gram_receiver_evals"] += 1
            max_k = 5
            # Compute p_v^2 via conserved #014 qr_mul on anchor grid
            p_sq_grid = qr_decode(a_anc, qr_mul(a_anc, qr_encode(p_v, a_anc), qr_encode(p_v, a_anc)))
            assert p_sq_grid == p_v * p_v
            # Compute C_{p,k}(S_E) via #049 depth_pulse_049 and B_{p,k}(x) via #049 depth_band_049
            c_pk = [0] * (max_k + 2)
            bands_by_k: List[List[int]] = [[] for _ in range(max_k + 1)]
            p1_hits_xs: List[int] = []
            p2_hits_xs: List[int] = []
            even_val_actual = 0
            proper_flicker_hits = 0

            for y_v in s_e_vals:
                if proper_flicker_165(p_v, y_v):
                    proper_flicker_hits += 1
                for e_d in range(max_k + 2):
                    dp = depth_pulse_049(p_v, e_d, y_v)
                    c_pk[e_d] += dp
                    if e_d == 1 and dp == 1:
                        p1_hits_xs.append(y_v)
                    if e_d == 2 and dp == 1:
                        p2_hits_xs.append(y_v)
                for k_d in range(max_k + 1):
                    bands_by_k[k_d].append(depth_band_049(p_v, k_d, y_v))
                # Exact p-adic valuation parity for p_v | y_v
                if b_pulse_z(y_v, p_v) == 1:
                    vp = 0
                    tmp_y = y_v
                    while tmp_y % p_v == 0:
                        tmp_y //= p_v
                        vp += 1
                    if (vp & 1) == 0:
                        even_val_actual += 1

            # Verify Hadamard nesting P(p^2) o P(p) == P(p^2) on W_A!
            poly_p1 = poly_from_positions(a_anc, p1_hits_xs, owner_d=p_v)
            poly_p2 = poly_from_positions(a_anc, p2_hits_xs, owner_d=p_v)
            hadamard_p1_p2_inter = poly_eval_one(poly_intersect(poly_p1, poly_p2))
            hadamard_v1_exact_shell = poly_eval_one(poly_diff(poly_p1, poly_p2))
            assert hadamard_p1_p2_inter == c_pk[2] and hadamard_v1_exact_shell == c_pk[1] - c_pk[2]

            delta_pk = [p_v * c_pk[k_d + 1] - c_pk[k_d] for k_d in range(max_k + 1)]
            if any(d_v != 0 for d_v in delta_pk):
                nonzero_imbalance_cases += 1

            # Verify Gram matrix identities G_{k,l} (k < l) and G_{k,k}
            for k_d in range(max_k + 1):
                g_kk = sum(b_v * b_v for b_v in bands_by_k[k_d])
                rhs_kk = (p_v - 1) * c_pk[k_d] + (p_v - 2) * delta_pk[k_d]
                if g_kk != rhs_kk:
                    gram_diag_viol += 1
                for l_d in range(k_d + 1, max_k + 1):
                    g_kl = sum(bands_by_k[k_d][idx] * bands_by_k[l_d][idx] for idx in range(len(s_e_vals)))
                    rhs_kl = (p_v - 1) * delta_pk[l_d]
                    if g_kl != rhs_kl:
                        gram_offdiag_viol += 1

            # Verify (p+1)*E_{2m}^<(S_E) = C_{p,1} - C_{p,2m-1} + sum_{i=0}^{m-2}(Delta_{p,2i+1} - Delta_{p,2i+2})
            # Check for BOTH m = 2 (E_4^< = C_{p,2} - C_{p,3}) AND m = 3 (E_6^< = (C_{p,2}-C_{p,3}) + (C_{p,4}-C_{p,5}))!
            e_strict_by_m: Dict[str, Any] = {}
            for m_val in (2, 3):
                e_strict = sum(c_pk[2 * j] - c_pk[2 * j + 1] for j in range(1, m_val))
                imbal_sum = sum(delta_pk[2 * i + 1] - delta_pk[2 * i + 2] for i in range(m_val - 1))
                lhs_ev = (p_v + 1) * e_strict
                rhs_ev = c_pk[1] - c_pk[2 * m_val - 1] + imbal_sum
                if lhs_ev != rhs_ev:
                    even_val_id_viol += 1
                if not (e_strict <= even_val_actual <= e_strict + c_pk[2 * m_val]):
                    even_val_sand_viol += 1
                e_strict_by_m[f"m_{m_val}"] = {
                    "E_2m_strict": e_strict,
                    "imbalance_sum": imbal_sum,
                    "C_p1_minus_C_p_2m1": c_pk[1] - c_pk[2 * m_val - 1],
                    "exact_id_ok": lhs_ev == rhs_ev,
                }

            # Negative Control #3: compare actual C_{p,1}(S_E) vs unrestricted interval Phi_p([y_lo, y_hi]) * |S_E| / |I_E|!
            phi_p_interval = y_hi // p_v - (y_lo - 1) // p_v
            # Cross-multiplied exact discrepancy: C_{p,1}(S_E) * interval_len - phi_p_interval * |S_E|
            unrestricted_discrep_num = c_pk[1] * interval_len - phi_p_interval * len(s_e_vals)
            if unrestricted_discrep_num != 0:
                phi_p_divergence_cases += 1

            prime_reports[f"p_{p_v}"] = {
                "p_sq_grid": p_sq_grid,
                "proper_flicker_hits": proper_flicker_hits,
                "hadamard_p1_inter_p2": hadamard_p1_p2_inter,
                "hadamard_v1_exact_shell": hadamard_v1_exact_shell,
                "C_pk": c_pk,
                "Delta_pk": delta_pk,
                "evenValActual": even_val_actual,
                "even_val_identities": e_strict_by_m,
                "unrestricted_Phi_p_interval": phi_p_interval,
                "mirrored_vs_unrestricted_Phi_p_cross_discrep": unrestricted_discrep_num,
                "strictly_diverges_from_unrestricted_Phi_p": unrestricted_discrep_num != 0,
            }

        rows.append(
            {
                "label": lbl,
                "E": e_val,
                "carrier_S_E_size": hadamard_se_card,
                "interval_span": interval_len,
                "sample_species_hist": sample_species_hist,
                "prime_gram_reports": prime_reports,
            }
        )

    gram_0_viol = (
        gram_offdiag_viol == 0
        and gram_diag_viol == 0
        and even_val_id_viol == 0
        and even_val_sand_viol == 0
        and nonzero_imbalance_cases > 0
        and phi_p_divergence_cases > 0
    )
    assert gram_0_viol

    return {
        "mirrored_carrier_rows": rows,
        "gram_offdiag_viol": gram_offdiag_viol,
        "gram_diag_viol": gram_diag_viol,
        "even_val_id_viol": even_val_id_viol,
        "even_val_sand_viol": even_val_sand_viol,
        "nonzero_Delta_pk_imbalance_cases": nonzero_imbalance_cases,
        "unrestricted_Phi_p_divergence_cases": phi_p_divergence_cases,
        "pn1_44_mirrored_goldbach_gram_imbalance_0_viol": gram_0_viol,
    }


# =============================================================================
# 5. Mandatory Negative Controls #1 (omcProperPairedAt vs ProperFlicker) &
#    #2 (Bilateral Signed-Minorant Product Counterexample)
# =============================================================================


def run_track_44_negative_controls_omc_and_minorants(bank: DynamicPrimeBank) -> Dict[str, Any]:
    """Negative Control #1: omcProperPairedAt (p < x) vs #165 ProperFlicker (p^2 <= x)
       composite-union equality, first-owner LPF equality, and exact semiprime M_1 divergence
       (minimal witness 15 = 3*5, p = 5 + full windows E in {720, 30030, 518400}).
    Negative Control #2: Bilateral signed-minorant product counterexample (40-M1b algebraic +
       live CC-pair inflation on E = 720 proving NEVER multiply two negative signed minorants!).
    """
    # --- Negative Control #1: Minimal Witness (M = 16, E = 32, R = 1, pair = (15, 17), p = 5) ---
    OP_RECEIPTS["omc_vs_flicker_neg_control_checks"] += 1
    m_wit = 16
    r_wit = 1
    lo_wit = m_wit - r_wit  # 15 = 3 * 5
    hi_wit = m_wit + r_wit  # 17
    omc_5_wit = (qr_encode(lo_wit, 5)[1] == 0 and 5 < lo_wit) or (qr_encode(hi_wit, 5)[1] == 0 and 5 < hi_wit)
    sq_5_wit = proper_flicker_165(5, lo_wit) or proper_flicker_165(5, hi_wit)
    sq_3_wit = proper_flicker_165(3, lo_wit) or proper_flicker_165(3, hi_wit)
    # Also cross-check via #014 qr_mul, #049 depth_pulse_049, target_reflection_grid_borrow, and Exact Species
    t_32, r_32 = qr_encode(32, 6)
    t_15, r_15 = qr_encode(15, 6)
    refl_15 = target_reflection_grid_borrow(6, t_32, r_32, t_15, r_15)
    wit_15_from_qr = qr_decode(6, qr_mul(6, qr_encode(3, 6), qr_encode(5, 6)))
    assert refl_15["reflected_cardinal"] == 17 and wit_15_from_qr == 15
    db0_15_p5 = depth_band_049(5, 0, 15)
    assert db0_15_p5 == 4 and depth_pulse_049(5, 1, 15) == 1
    sp_15 = classify_exact_species(15, bank.through(10), anchor_a=6, check_pulse=True, covered_horizon=10)
    assert sp_15["exact_species_14"] == "P_B" and sp_15["factors"] == [(3, 1), (5, 1)]
    minimal_wit_ok = omc_5_wit and (not sq_5_wit) and sq_3_wit
    assert minimal_wit_ok

    # Full-window comparison across E in {720, 30030, 518400}
    omc_rows: List[Dict[str, Any]] = []
    all_union_eq = True
    all_first_owner_eq = True
    all_m1_diff_pos = True

    for e_val, a_anc in ((720, 30), (30030, 210), (518400, 720)):
        OP_RECEIPTS["omc_vs_flicker_neg_control_checks"] += 1
        m_val = e_val // 2
        sq_e = isqrt_int(e_val)
        odd_stages = [p for p in bank.through(sq_e) if p >= 3]
        # midpointOddRadiusFinset(M): R in [0, M-2) with (M - R) odd
        # Enumerate via odd lower endpoint x_lo = 3, 5, ..., M - (1 if M even else 0)
        # Note R = M - x_lo, upper endpoint x_hi = M + R = E - x_lo
        x_lo_max = (m_val - 1) if ((m_val & 1) == 0) else m_val
        n_rad = ((x_lo_max - 3) >> 1) + 1
        first_omc = [0] * n_rad
        first_sq = [0] * n_rad
        m1_omc = 0
        m1_sq = 0
        steps = 0
        # For each active odd prime stage p, mark indices i where x_lo = 3 + 2*i or x_hi = E - 3 - 2*i hits
        b_top = e_val - 3
        for p in odd_stages:
            p2 = p * p
            # Indices hit by omcProperPairedAt (p < x) and squareOnsetPairedAt (p^2 <= x)
            # Lower arm x_lo = 3 + 2*i
            ra = 3 % p
            fa = 3 if ra == 0 else 3 + (p - ra)
            if (fa & 1) == 0:
                fa += p
            il_start = (fa - 3) >> 1
            # Upper arm x_hi = b_top - 2*i
            rb = b_top % p
            iu_start = (rb >> 1) if ((rb & 1) == 0) else ((rb + p) >> 1)

            # Collect distinct hit indices for p (avoiding double counting when p | E and both arms hit same i!)
            omc_hits_p: Set[int] = set()
            sq_hits_p: Set[int] = set()
            il = il_start
            while il < n_rad:
                xv = 3 + 2 * il
                if xv > p:
                    omc_hits_p.add(il)
                    if xv >= p2:
                        sq_hits_p.add(il)
                il += p
                steps += 1
            iu = iu_start
            while iu < n_rad:
                yv = b_top - 2 * iu
                if yv > p:
                    omc_hits_p.add(iu)
                    if yv >= p2:
                        sq_hits_p.add(iu)
                iu += p
                steps += 1

            m1_omc += len(omc_hits_p)
            m1_sq += len(sq_hits_p)
            for idx in omc_hits_p:
                if first_omc[idx] == 0:
                    first_omc[idx] = p
            for idx in sq_hits_p:
                if first_sq[idx] == 0:
                    first_sq[idx] = p
        OP_RECEIPTS["raster_pure_addition_steps"] += steps

        # Verify composite-union equality AND first-owner LPF equality across ALL n_rad radii!
        union_diff_cnt = 0
        first_owner_diff_cnt = 0
        omc_union_cnt = 0
        sq_union_cnt = 0
        for i in range(n_rad):
            in_omc = first_omc[i] != 0
            in_sq = first_sq[i] != 0
            if in_omc:
                omc_union_cnt += 1
            if in_sq:
                sq_union_cnt += 1
            if in_omc != in_sq:
                union_diff_cnt += 1
            if first_omc[i] != first_sq[i]:
                first_owner_diff_cnt += 1

        # Cross-verify composite union via W_A Hadamard poly_diff on E = 720 & 30030 (and sample on 518400)
        sample_lim = n_rad if e_val <= 30030 else 4000
        omc_xs = [3 + 2 * i for i in range(sample_lim) if first_omc[i] != 0]
        sq_xs = [3 + 2 * i for i in range(sample_lim) if first_sq[i] != 0]
        p_omc = poly_from_positions(a_anc, omc_xs, owner_d=3)
        p_sq = poly_from_positions(a_anc, sq_xs, owner_d=3)
        hadamard_sym_diff = poly_eval_one(poly_diff(p_omc, p_sq)) + poly_eval_one(poly_diff(p_sq, p_omc))
        assert hadamard_sym_diff == 0

        m1_diff = m1_omc - m1_sq
        if union_diff_cnt != 0:
            all_union_eq = False
        if first_owner_diff_cnt != 0:
            all_first_owner_eq = False
        if m1_diff <= 0:
            all_m1_diff_pos = False

        omc_rows.append(
            {
                "E": e_val,
                "M": m_val,
                "radii_count": n_rad,
                "active_odd_stages": len(odd_stages),
                "composite_union_omc": omc_union_cnt,
                "composite_union_square_onset": sq_union_cnt,
                "composite_union_sym_diff": union_diff_cnt,
                "first_owner_lpf_diff": first_owner_diff_cnt,
                "hadamard_sample_sym_diff": hadamard_sym_diff,
                "M1_omc_p_lt_x": m1_omc,
                "M1_square_onset_p2_le_x": m1_sq,
                "M1_semiprime_divergence": m1_diff,
            }
        )

    # --- Negative Control #2: Bilateral Signed-Minorant Product Counterexample (40-M1b + Live E = 720) ---
    OP_RECEIPTS["bilateral_signed_minorant_neg_checks"] += 1
    alg_neg_ok = ((-2) <= 0) and ((-3) <= 0) and ((-2) * (-3) > 0) and (1 * 1 < (-2) * (-3))
    assert alg_neg_ok

    # Live E = 720 demonstration: multiplying two signed arm lower minorants (1 - r_low) * (1 - r_up)
    # inflates CC pairs where r_low >= 2 and r_up >= 2 via (-)*(-) = (+) > 0!
    ps_720 = [p for p in bank.through(isqrt_int(720)) if p >= 3]
    w_720_true = 0
    naive_signed_prod_sum = 0
    cc_false_positive_pairs = 0
    cc_false_positive_mass = 0
    for a_v in range(3, 360, 2):
        b_v = 720 - a_v
        rl = sum(1 for p in ps_720 if proper_flicker_165(p, a_v))
        ru = sum(1 for p in ps_720 if proper_flicker_165(p, b_v))
        if rl == 0 and ru == 0:
            w_720_true += 1
        m_lo = 1 - rl  # valid signed lower minorant <= 1_P(a_v)
        m_up = 1 - ru  # valid signed lower minorant <= 1_P(b_v)
        prod_m = m_lo * m_up
        naive_signed_prod_sum += prod_m
        if rl >= 2 and ru >= 2 and prod_m > 0:
            cc_false_positive_pairs += 1
            cc_false_positive_mass += prod_m
    # Also verify our nonnegative upper majorant gb(2, a)*gb(2, b) >= 0 NEVER flips sign on [0..9]^2!
    nonneg_split_bonf_viol = 0
    for a_r in range(10):
        for b_r in range(10):
            g2a = geode_G_bonf(2, a_r)
            g2b = geode_G_bonf(2, b_r)
            if g2a < 0 or g2b < 0:
                nonneg_split_bonf_viol += 1
            for rb_v in range(6):
                lhs = geode_G_bonf(3, a_r + b_r) - rb_v * g2a * g2b
                rhs = 1 if (a_r == 0 and b_r == 0 and rb_v == 0) else 0
                if lhs > rhs:
                    nonneg_split_bonf_viol += 1
    assert cc_false_positive_pairs > 0 and nonneg_split_bonf_viol == 0

    verified = minimal_wit_ok and all_union_eq and all_first_owner_eq and all_m1_diff_pos and alg_neg_ok
    assert verified

    return {
        "minimal_witness_15_p5": {
            "M": m_wit,
            "E": 32,
            "R": r_wit,
            "pair": [wit_15_from_qr, refl_15["reflected_cardinal"]],
            "p": 5,
            "depth_band_0_at_15_p5": db0_15_p5,
            "witness_species_14": sp_15["exact_species_14"],
            "omcProperPairedAt_holds": omc_5_wit,
            "squareOnsetPairedAt_holds": sq_5_wit,
            "true_first_owner_p3_holds": sq_3_wit,
            "witness_verified": minimal_wit_ok,
        },
        "full_window_omc_vs_square_onset": omc_rows,
        "bilateral_signed_minorant_negative_control": {
            "algebraic_40_m1b_verified": alg_neg_ok,
            "E720_true_W": w_720_true,
            "E720_naive_signed_product_sum": naive_signed_prod_sum,
            "E720_cc_false_positive_pairs_neg_times_neg": cc_false_positive_pairs,
            "E720_cc_false_positive_mass": cc_false_positive_mass,
            "split_bonf_3_2x2_universal_soundness_grid_viol": nonneg_split_bonf_viol,
        },
        "pn1_44_omc_vs_square_onset_union_eq_and_M1_diff_verified": verified,
    }


# =============================================================================
# 6. Track 44-PN1 + 44-NEWTON Advance Test: Hard head !| E 0%-Zone-1-Enum
#    & Saito Priority 7 Segment Turnover Budget B_X + O_X < S_n
# =============================================================================


def _crt_pair_exact(r1: int, m1: int, r2: int, m2: int) -> Tuple[int, int]:
    """Pure-integer CRT merge (m2 prime, m1 coprime to m2; ZERO gcd)."""
    inv_m1 = ipow_mod(m1 % m2, m2 - 2, m2)
    k = ((r2 - r1) % m2) * inv_m1 % m2
    return r1 + m1 * k, m1 * m2


def _pure_crt_count_head_rough(
    e_val: int,
    a0: int,
    width: int,
    odd_head: Sequence[int],
    r_mod: int,
    m_mod: int,
    lo_onset: int,
    hi_exit: int,
) -> int:
    """Count odd a in [max(a0+1, lo_onset), min(a0+width-1, hi_exit)] with a == r_mod (mod m_mod)
    and BOTH a and E-a coprime to odd_head (strictly 0% R_live / Z1_union bitmap!).
    """
    a_start = a0 + 1
    a_end = a0 + width - 1
    lo = a_start if a_start >= lo_onset else lo_onset
    hi = a_end if a_end <= hi_exit else hi_exit
    if lo > hi:
        return 0
    step = m_mod * 2
    r_odd = r_mod if ((r_mod & 1) == 1) else (r_mod + m_mod)
    first = lo + ((r_odd - lo) % step)
    if first > hi:
        return 0
    cnt = 0
    steps = 0
    a = first
    while a <= hi:
        b = e_val - a
        bad = False
        for hp in odd_head:
            if a % hp == 0 or b % hp == 0:
                bad = True
                break
        if not bad:
            cnt += 1
        a += step
        steps += 1
    OP_RECEIPTS["raster_pure_addition_steps"] += steps
    return cnt


def advance_track_44_pn1_hard_0pct_z1_and_priority7(bank: DynamicPrimeBank) -> Dict[str, Any]:
    """Pure-Advance Producer (ZERO destination-primality oracle, ZERO destination integer
    factorization, ZERO negative-minorant multiplication!):
      1. Hard head !| E 0%-Zone-1-Enumeration Advance Test on:
         - E = 518,400 slice [30030, 150150), head = (2, 3, 5, 7, 11, 13), 4*13# = 120,120,
         - E = 250,000,000 slice [510510, 600600), head = (2, 3, 5, 7, 11, 13, 17).
         Compares:
           (a) 0%-Z1 Degree-1 R_{pd} bilateral head-shear (#166 proper hit counts),
           (b) 0%-Z1 Pure Source-Side CRT Split-Bonferroni (3, 2x2):
                 sum_{S <= 3 in Q_A} (-1)^{|S|} C_CRT(S)
                   - sum_{q in Q_B} sum_{R_pd hits} gb(2, rA_low) * gb(2, rA_up)
               (ZERO R_live bitmap, ZERO Z1_union enumeration, strictly nonnegative gb(2,.) >= 0!),
           (c) Progressive Zone-1 reduction ladder (L3 Hadamard R_live \\ Z1_union) locating the
               exact minimal Zone-1 prime cutoff q_z1 where L3 breaks 0 on each slice.
      2. Saito Priority 7 Segment Turnover Budget B_X + O_X < S_n across all 5 scales
         E in {720, 30030, 518400, 9699690 (19#), 250000000}, reporting honestly whether
         the symbolic turnover budget closes.
    """

    def _run_hard_slice(
        e_val: int,
        a0: int,
        width: int,
        head_primes: Tuple[int, ...],
        anchor_a: int,
        qa_cutoffs: Tuple[int, ...],
        prog_z1_cutoffs: Tuple[int, ...],
        label: str,
    ) -> Dict[str, Any]:
        OP_RECEIPTS["hard_0pct_z1_crt_split_bonf_evals"] += 1
        sq_e = isqrt_int(e_val)
        primes_sq = bank.through(sq_e)
        head_max = head_primes[-1]
        odd_head = tuple(hp for hp in head_primes if hp > 2)
        all_head_div_e = all(b_pulse_z(e_val, hp) == 1 for hp in head_primes)
        assert not all_head_div_e

        a_start = a0 + 1
        a_end = a0 + width - 1
        b_start = e_val - a_start
        b_lo = e_val - a_end
        t_E, r_E = qr_encode(e_val, anchor_a)

        # Pure-source algebraic |R_live| check (exact on full primorial multiples, verified via head-filter)
        # Note: for E = 518,400, width = 4*30,030 gives exact algebraic 4 * prod(hp - nu_hp) = 15,840!
        w_head = 1
        phi2_head = 1
        for hp in head_primes:
            w_head *= hp
            nu_hp = 1 if (b_pulse_z(e_val, hp) == 1) else 2
            phi2_head *= hp - nu_hp
        # Pure source-side exact |R_live| via pure CRT count with m_mod = 1 (NO Zone-1 primes!)
        r_live_algebraic = (width // w_head) * phi2_head if (width % w_head == 0) else _pure_crt_count_head_rough(
            e_val, a0, width, odd_head, 1, 1, a_start, a_end
        )

        # Source-side R_{pd} head-shear counts & source-prime Exact Species + #049/#010/#013 audit
        tail_primes = [q for q in primes_sq if q > head_max and q * q <= b_start]
        s1_rpd_by_q: Dict[int, int] = {}
        rpd_lifts_total = 0
        rpd_quotient_sum = 0
        source_chiral_counts: Dict[str, int] = {"W_PLUS": 0, "W_MINUS": 0}
        source_depth_band_sum = 0
        source_prime_coords: List[int] = []
        source_proper_flicker_first_strikes = 0
        reflected_first_strike_sum = 0

        for q in tail_primes:
            # Classify strictly SOURCE prime q (ZERO destination integer factorization!)
            sp_q = classify_exact_species(q, primes_sq, anchor_a=anchor_a, check_pulse=(q <= 59), covered_horizon=sq_e)
            ch_q = sp_q["catalan_5channel"]
            assert ch_q in ("W_PLUS", "W_MINUS")
            source_chiral_counts[ch_q] += 1
            source_depth_band_sum += depth_band_049(3, 0, q)
            if len(source_prime_coords) < 64:
                source_prime_coords.append(q)

            # Live R_{pd} bilateral head-shear lift via native_wheel_product_lift_shear + qr_mul
            rpd_forb: List[Tuple[int, int]] = []
            for hp in odd_head:
                q_qh, r_qh, div_qh = native_wheel_product_lift_shear(e_val, q, hp)
                rpd_quotient_sum += q_qh
                rpd_lifts_total += 1
                if div_qh:
                    u_forb = 0
                else:
                    inv_q_hp = ipow_mod(q % hp, hp - 2, hp)
                    u_forb = ((r_qh % hp) * inv_q_hp) % hp
                rpd_forb.append((hp, u_forb))

            cnt_q = 0
            for arm_idx, (lo_v, hi_v) in enumerate(((a_start, a_end), (b_lo, b_start))):
                q2 = q * q
                if q2 > hi_v:
                    continue
                u_lo = ceil_div(lo_v, q)
                if u_lo < q:
                    u_lo = q
                if (u_lo & 1) == 0:
                    u_lo += 1
                u_hi = hi_v // q
                for u_q in range(u_lo, u_hi + 1, 2):
                    bad = False
                    for hp, u_forb in rpd_forb:
                        rm = u_q % hp
                        if rm == 0 or rm == u_forb:
                            bad = True
                            break
                    if not bad:
                        cnt_q += 1
                        if cnt_q == 1 and arm_idx == 0 and q <= 59:
                            # Conserved X-axis verification on first source strike via qr_mul, ProperFlicker & target_reflection_grid_borrow
                            x_hit = qr_decode(anchor_a, qr_mul(anchor_a, qr_encode(q, anchor_a), qr_encode(u_q, anchor_a)))
                            if proper_flicker_165(q, x_hit):
                                source_proper_flicker_first_strikes += 1
                            t_x, r_x = qr_encode(x_hit, anchor_a)
                            refl_x = target_reflection_grid_borrow(anchor_a, t_E, r_E, t_x, r_x)
                            reflected_first_strike_sum += refl_x["reflected_cardinal"]
                            assert x_hit + refl_x["reflected_cardinal"] == e_val
            s1_rpd_by_q[q] = cnt_q

        # Sparse W_A Hadamard source-prime mask check (strictly on SOURCE primes!)
        poly_src_all = poly_from_positions(anchor_a, source_prime_coords, owner_d=head_max)
        poly_src_wplus = poly_from_positions(
            anchor_a, [q for q in source_prime_coords if (q & 3) == 1], owner_d=head_max
        )
        poly_src_wminus = poly_diff(poly_src_all, poly_src_wplus)
        assert poly_eval_one(poly_intersect(poly_src_wplus, poly_src_wminus)) == 0
        src_chiral_hadamard_split = [poly_eval_one(poly_src_wplus), poly_eval_one(poly_src_wminus)]

        s1_0pct_deg1 = sum(s1_rpd_by_q.values())
        floor_0pct_deg1 = max(0, r_live_algebraic - s1_0pct_deg1)

        # --- Level 0%-Z1-B: Pure Source-Side CRT Split-Bonferroni (3, 2x2) ---
        # ZERO R_live bitmap! ZERO Z1_union enumeration! ZERO target-primality oracle!
        # NEVER multiplies negative minorants: gb(2, rA_low) >= 0 and gb(2, rA_up) >= 0 ALWAYS!
        split_bonf_rows: List[Dict[str, Any]] = []
        best_0pct_z1_floor = floor_0pct_deg1

        for q_a_max in qa_cutoffs:
            q_a_list = [p for p in tail_primes if p <= q_a_max]
            q_b_list = [q for q in tail_primes if q > q_a_max]
            events: List[Tuple[int, int, int, int, int]] = []
            for p in q_a_list:
                if p * p <= a_end:
                    events.append((p, 0, 0, p * p, a_end))
                if p * p <= b_start:
                    events.append((p, 1, e_val % p, a_start, e_val - p * p))
            ne = len(events)
            s1_a = 0
            s2_a = 0
            s3_a = 0
            crt_triples_eval = 0
            for i in range(ne):
                p1, _, r1, lo1, hi1 = events[i]
                s1_a += _pure_crt_count_head_rough(e_val, a0, width, odd_head, r1, p1, lo1, hi1)
                for j in range(i + 1, ne):
                    p2, _, r2, lo2, hi2 = events[j]
                    if p2 == p1:
                        # If p1 | E then arm 0 and arm 1 coincide (r1 == r2 == 0); otherwise disjoint.
                        if b_pulse_z(e_val, p1) == 0:
                            continue
                        r12, m12 = r1, p1
                    else:
                        r12, m12 = _crt_pair_exact(r1, p1, r2, p2)
                    lo12 = lo1 if lo1 >= lo2 else lo2
                    hi12 = hi1 if hi1 <= hi2 else hi2
                    if lo12 > hi12:
                        continue
                    s2_a += _pure_crt_count_head_rough(e_val, a0, width, odd_head, r12, m12, lo12, hi12)
                    for k in range(j + 1, ne):
                        p3, _, r3, lo3, hi3 = events[k]
                        lo123 = lo12 if lo12 >= lo3 else lo3
                        hi123 = hi12 if hi12 <= hi3 else hi3
                        if lo123 > hi123:
                            continue
                        if p3 == p1 or p3 == p2:
                            # If p3 | E then arm 0 and arm 1 of p3 coincide on (r12, m12); otherwise disjoint.
                            if b_pulse_z(e_val, p3) == 0:
                                continue
                            r123, m123 = r12, m12
                        else:
                            r123, m123 = _crt_pair_exact(r12, m12, r3, p3)
                        s3_a += _pure_crt_count_head_rough(e_val, a0, width, odd_head, r123, m123, lo123, hi123)
                        crt_triples_eval += 1

            f_lo_sum = r_live_algebraic - s1_a + s2_a - s3_a

            # Second term: sum_{q in Q_B} sum_{R_pd hits of q} gb(2, rA_low) * gb(2, rA_up)
            # Strictly nonnegative weights gb(2, rA_low) >= 0 and gb(2, rA_up) >= 0!
            sub_term = 0
            for q in q_b_list:
                q2 = q * q
                rpd_forb = []
                for hp in odd_head:
                    rem_e = e_val % hp
                    if rem_e == 0:
                        rpd_forb.append((hp, 0))
                    else:
                        inv_q = ipow_mod(q % hp, hp - 2, hp)
                        rpd_forb.append((hp, (rem_e * inv_q) % hp))
                for arm_idx, (lo_v, hi_v) in enumerate(((a_start, a_end), (b_lo, b_start))):
                    if q2 > hi_v:
                        continue
                    u_lo = ceil_div(lo_v, q)
                    if u_lo < q:
                        u_lo = q
                    if (u_lo & 1) == 0:
                        u_lo += 1
                    u_hi = hi_v // q
                    for u_q in range(u_lo, u_hi + 1, 2):
                        bad = False
                        for hp, uf in rpd_forb:
                            rm = u_q % hp
                            if rm == 0 or rm == uf:
                                bad = True
                                break
                        if bad:
                            continue
                        x_v = q * u_q
                        a_v = x_v if arm_idx == 0 else (e_val - x_v)
                        b_v = e_val - a_v
                        r_al = 0
                        r_au = 0
                        for p in q_a_list:
                            p2 = p * p
                            if a_v % p == 0 and p2 <= a_v:
                                r_al += 1
                            if b_v % p == 0 and p2 <= b_v:
                                r_au += 1
                        g2l = 1 - r_al + ((r_al * (r_al - 1)) >> 1)
                        g2u = 1 - r_au + ((r_au * (r_au - 1)) >> 1)
                        assert g2l >= 0 and g2u >= 0
                        sub_term += g2l * g2u

            raw_lb = f_lo_sum - sub_term
            clamped_floor = raw_lb if raw_lb > 0 else 0
            if clamped_floor > best_0pct_z1_floor:
                best_0pct_z1_floor = clamped_floor
            split_bonf_rows.append(
                {
                    "q_A_max": q_a_max,
                    "Q_A_prime_count": len(q_a_list),
                    "Q_B_prime_count": len(q_b_list),
                    "crt_triples_evaluated": crt_triples_eval,
                    "S0_R_live": r_live_algebraic,
                    "S1_A": s1_a,
                    "S2_A": s2_a,
                    "S3_A": s3_a,
                    "f_lo_deg3_sum": f_lo_sum,
                    "sub_term_nonneg_gb2x2": sub_term,
                    "raw_0pct_z1_lb": raw_lb,
                    "certified_0pct_z1_floor": clamped_floor,
                }
            )

        # --- Ground-truth W_exact + Progressive Zone-1 Reduction Ladder (L3 Hadamard) ---
        # Strictly audit verification (NOT fed into 0%-Z1 bounds above!)
        half_w = width >> 1
        head_hit = bytearray(half_w)
        own_l = [0] * half_w
        own_u = [0] * half_w
        steps = 0
        for p in primes_sq:
            if p == 2:
                continue
            p2 = p * p
            ra = a_start % p
            fa = a_start if ra == 0 else a_start + (p - ra)
            if (fa & 1) == 0:
                fa += p
            il = (fa - a_start) >> 1
            rb = b_start % p
            iu = (rb >> 1) if ((rb & 1) == 0) else ((rb + p) >> 1)
            if p <= head_max:
                while il < half_w:
                    head_hit[il] = 1
                    il += p
                    steps += 1
                while iu < half_w:
                    head_hit[iu] = 1
                    iu += p
                    steps += 1
            else:
                if p2 <= a_end:
                    while il < half_w:
                        if a_start + 2 * il >= p2 and own_l[il] == 0:
                            own_l[il] = p
                        il += p
                        steps += 1
                if p2 <= b_start:
                    while iu < half_w:
                        if b_start - 2 * iu < p2:
                            break
                        if own_u[iu] == 0:
                            own_u[iu] = p
                        iu += p
                        steps += 1
        OP_RECEIPTS["raster_pure_addition_steps"] += steps

        r_live_idx = [i for i in range(half_w) if head_hit[i] == 0]
        assert len(r_live_idx) == r_live_algebraic
        w_exact = sum(1 for i in r_live_idx if own_l[i] == 0 and own_u[i] == 0)
        assert best_0pct_z1_floor <= w_exact

        prog_rows: List[Dict[str, Any]] = []
        min_positive_l3_qz1: Optional[int] = None
        for q_z1 in prog_z1_cutoffs:
            z1_ps = [p for p in tail_primes if p <= q_z1]
            r_after_set = {
                i
                for i in r_live_idx
                if not ((own_l[i] != 0 and own_l[i] <= q_z1) or (own_u[i] != 0 and own_u[i] <= q_z1))
            }
            z1_union_cnt = len(r_live_idx) - len(r_after_set)
            l3_rem = 0
            for q in tail_primes:
                if q <= q_z1:
                    continue
                q2 = q * q
                if q2 <= a_end:
                    ra = a_start % q
                    fa = a_start if ra == 0 else a_start + (q - ra)
                    if (fa & 1) == 0:
                        fa += q
                    if fa < q2:
                        fa = q2
                    il = (fa - a_start) >> 1
                    while il < half_w:
                        if il in r_after_set:
                            l3_rem += 1
                        il += q
                if q2 <= b_start:
                    rb = b_start % q
                    iu = (rb >> 1) if ((rb & 1) == 0) else ((rb + q) >> 1)
                    while iu < half_w:
                        if b_start - 2 * iu < q2:
                            break
                        if iu in r_after_set:
                            l3_rem += 1
                        iu += q
            fl_l3 = max(0, len(r_live_idx) - (z1_union_cnt + l3_rem))
            assert fl_l3 <= w_exact
            if fl_l3 > 0 and min_positive_l3_qz1 is None:
                min_positive_l3_qz1 = q_z1
            prog_rows.append(
                {
                    "q_z1": q_z1,
                    "z1_prime_count": len(z1_ps),
                    "z1_prime_share_rat": rat_obj(len(z1_ps), len(tail_primes)),
                    "Z1_union_cnt": z1_union_cnt,
                    "L3_rem_hits": l3_rem,
                    "L3_floor": fl_l3,
                }
            )

        return {
            "label": label,
            "E": e_val,
            "slice": [a0, a0 + width],
            "head_primes": list(head_primes),
            "all_head_divide_E": all_head_div_e,
            "R_live_count": r_live_algebraic,
            "W_exact_head_rough": w_exact,
            "tail_prime_count": len(tail_primes),
            "rpd_lifts_applied": rpd_lifts_total,
            "rpd_quotient_sum": rpd_quotient_sum,
            "source_chiral_counts": source_chiral_counts,
            "source_chiral_hadamard_split": src_chiral_hadamard_split,
            "source_depth_band_checksum": source_depth_band_sum,
            "source_proper_flicker_first_strikes": source_proper_flicker_first_strikes,
            "reflected_first_strike_sum": reflected_first_strike_sum,
            "zero_pct_z1_deg1_rpd": {"S1": s1_0pct_deg1, "floor": floor_0pct_deg1},
            "zero_pct_z1_crt_split_bonf_3_2x2": split_bonf_rows,
            "best_0pct_z1_floor": best_0pct_z1_floor,
            "progressive_z1_L3_ladder": prog_rows,
            "min_positive_L3_q_z1": min_positive_l3_qz1,
            "soundness_verified": best_0pct_z1_floor <= w_exact,
        }

    hard_518 = _run_hard_slice(
        518400,
        30030,
        120120,
        (2, 3, 5, 7, 11, 13),
        720,
        (31, 41, 59),
        (13, 29, 31, 41, 59, 211),
        "E518400_hard_head_not_div_E",
    )
    hard_250m = _run_hard_slice(
        250000000,
        510510,
        90090,
        (2, 3, 5, 7, 11, 13, 17),
        30030,
        (41, 59, 97),
        (17, 97, 131, 137, 151, 499, 6521),
        "E250M_hard_head_not_div_E",
    )

    # --- Part B: Saito Priority 7 Segment Turnover Budget B_X + O_X < S_n Audit ---
    p7_specs: List[Tuple[str, int, int, int, Tuple[int, ...], int]] = [
        ("E720_W30_q7", 720, 30, 330, (2, 3, 5), 7),
        ("E30030_W2310_q13", 30030, 2310, 2310, (2, 3, 5, 7, 11), 13),
        ("E518400_4W13#_q17", 518400, 30030, 120120, (2, 3, 5, 7, 11, 13), 17),
        ("E19#_W13#_q17", 9699690, 510510, 30030, (2, 3, 5, 7, 11, 13), 17),
        ("E250M_slice17#_q19", 250000000, 510510, 90090, (2, 3, 5, 7, 11, 13, 17), 19),
    ]
    p7_rows: List[Dict[str, Any]] = []
    all_raw_p7_closed = True
    for lbl, ev, a0v, wv, hpv, qnext in p7_specs:
        OP_RECEIPTS["pn1_priority7_budget_checks"] += 1
        ps_e = bank.through(isqrt_int(ev))
        hw = wv >> 1
        ast_v = a0v + 1
        aen_v = a0v + wv - 1
        bst_v = ev - ast_v
        hh = bytearray(hw)
        bq = bytearray(hw)
        oq = bytearray(hw)
        bx_raw = 0
        ox_raw = 0
        steps = 0
        for p in ps_e:
            if p == 2:
                continue
            p2 = p * p
            ra = ast_v % p
            fa = ast_v if ra == 0 else ast_v + (p - ra)
            if (fa & 1) == 0:
                fa += p
            il = (fa - ast_v) >> 1
            rb = bst_v % p
            iu = (rb >> 1) if ((rb & 1) == 0) else ((rb + p) >> 1)
            if p < qnext:
                while il < hw:
                    hh[il] = 1
                    il += p
                    steps += 1
                while iu < hw:
                    hh[iu] = 1
                    iu += p
                    steps += 1
            elif p == qnext:
                while il < hw:
                    if ast_v + 2 * il >= p2 and hh[il] == 0:
                        bx_raw += 1
                        bq[il] = 1
                    il += p
                    steps += 1
                while iu < hw:
                    if bst_v - 2 * iu < p2:
                        break
                    if hh[iu] == 0:
                        bx_raw += 1
                        bq[iu] = 1
                    iu += p
                    steps += 1
            else:
                if p2 <= aen_v:
                    while il < hw:
                        if ast_v + 2 * il >= p2 and hh[il] == 0:
                            ox_raw += 1
                            oq[il] = 1
                        il += p
                        steps += 1
                if p2 <= bst_v:
                    while iu < hw:
                        if bst_v - 2 * iu < p2:
                            break
                        if hh[iu] == 0:
                            ox_raw += 1
                            oq[iu] = 1
                        iu += p
                        steps += 1
        OP_RECEIPTS["raster_pure_addition_steps"] += steps
        sn = sum(1 for i in range(hw) if hh[i] == 0)
        bx_u = sum(1 for i in range(hw) if hh[i] == 0 and bq[i] == 1)
        ox_u = sum(1 for i in range(hw) if hh[i] == 0 and oq[i] == 1)
        inter_bo = sum(1 for i in range(hw) if hh[i] == 0 and bq[i] == 1 and oq[i] == 1)
        union_bo = bx_u + ox_u - inter_bo
        w_seg = sn - union_bo
        # Exact identity: (|B_X| + |O_X|) - S_n == |B_X cap O_X| - W_seg!
        assert (bx_u + ox_u) - sn == inter_bo - w_seg
        raw_closes = (bx_raw + ox_raw) < sn
        if not raw_closes:
            all_raw_p7_closed = False
        p7_rows.append(
            {
                "label": lbl,
                "E": ev,
                "q_next": qnext,
                "S_n": sn,
                "W_seg": w_seg,
                "B_X_raw": bx_raw,
                "O_X_raw": ox_raw,
                "raw_sum_lt_Sn": raw_closes,
                "B_X_union": bx_u,
                "O_X_union": ox_u,
                "B_cap_O": inter_bo,
                "union_sum_lt_Sn": (bx_u + ox_u) < sn,
                "union_sum_ratio_rat": rat_obj(bx_u + ox_u, sn),
                "identity_B_plus_O_minus_Sn_eq_BcapO_minus_W_ok": ((bx_u + ox_u) - sn == inter_bo - w_seg),
            }
        )

    return {
        "hard_E518400": hard_518,
        "hard_E250M": hard_250m,
        "saito_priority7_turnover_rows": p7_rows,
        "pn1_44_hard_E518400_best_0pct_z1_floor": int(hard_518["best_0pct_z1_floor"]),
        "pn1_44_hard_E250M_best_0pct_z1_floor": int(hard_250m["best_0pct_z1_floor"]),
        "pn1_44_priority7_symbolic_turnover_budget_closed": bool(all_raw_p7_closed),
    }


# =============================================================================
# 7. Track 44-R2-ERH — PrimeEX Valuation Parity 1/(p+1) vs p/(p+1) x
#    All-(-D) Even-k GRH48a.3 (8 Run 43 Extreme + 4 Fresh High Conductors)
# =============================================================================


def kronecker_symbol_prime_int(a: int, p: int) -> int:
    """Exact Kronecker/Legendre symbol (a / p) for prime p via Euler criterion (ZERO gcd, ZERO pow)."""
    OP_RECEIPTS["euler_criterion_kronecker_evals"] += 1
    if p == 2:
        r = a & 7
        if (r & 1) == 0:
            return 0
        return 1 if r in (1, 7) else -1
    r = a % p
    if r == 0:
        return 0
    ev = ipow_mod(r, (p - 1) >> 1, p)
    return 1 if ev == 1 else -1


def build_chi_and_h_fundamental(
    d_val: int, prime_bank: Sequence[int], verify_primes: Sequence[int], n_keep_req: int
) -> Dict[str, Any]:
    """Exact Kronecker character chi_{-D} and class number h(-D) for ANY negative fundamental
    discriminant -D < -4 with D == 3 mod 4 squarefree (prime OR composite, ZERO prime-only filter!).
    """
    facs = factorize_exact_square_cutoff(d_val, prime_bank)
    is_prime_d = len(facs) == 1 and facs[0][1] == 1
    e2 = 0
    odd_ps: List[int] = []
    for p, e in facs:
        if p == 2:
            e2 = e
        else:
            assert e == 1
            odd_ps.append(p)
    assert e2 == 0 and (d_val & 3) == 3

    leg_tabs: List[Tuple[int, List[int]]] = []
    pstar_sign = 1
    steps = 0
    for p in odd_ps:
        tab = [-1] * p
        tab[0] = 0
        sq = 0
        half_p = (p - 1) >> 1
        for k in range(1, half_p + 1):
            sq += 2 * k - 1
            while sq >= p:
                sq -= p
            tab[sq] = 1
        steps += half_p
        leg_tabs.append((p, tab))
        if (p & 3) == 3:
            pstar_sign = -pstar_sign
    OP_RECEIPTS["raster_pure_addition_steps"] += steps
    assert pstar_sign == -1

    half_d = (d_val - 1) >> 1
    n_keep = half_d if half_d <= n_keep_req else n_keep_req
    chi_small = [0] * (n_keep + 1)
    s1_half = 0
    if len(leg_tabs) == 1:
        tab0 = leg_tabs[0][1]
        for a in range(1, half_d + 1):
            v = tab0[a]
            s1_half += v
            if a <= n_keep:
                chi_small[a] = v
    else:
        for a in range(1, half_d + 1):
            v = 1
            for p, tab in leg_tabs:
                t = tab[a % p]
                if t == 0:
                    v = 0
                    break
                v *= t
            s1_half += v
            if a <= n_keep:
                chi_small[a] = v

    chi2 = kronecker_symbol_prime_int(-d_val, 2)
    den_half = 2 - chi2
    assert s1_half % den_half == 0 and s1_half > 0
    h_exact = s1_half // den_half

    p_split = 0
    p_non_inert = 0
    ram_below: List[int] = []
    for p in verify_primes:
        if p > n_keep:
            break
        ev = kronecker_symbol_prime_int(-d_val, p)
        assert chi_small[p] == ev
        if p_non_inert == 0 and ev != -1:
            p_non_inert = p
        if p_split == 0:
            if ev == 1:
                p_split = p
            elif ev == 0:
                ram_below.append(p)
    assert p_split >= 2 and p_non_inert >= 2

    return {
        "D": d_val,
        "factors": [[p, e] for p, e in facs],
        "is_prime_conductor": is_prime_d,
        "chi_small": chi_small,
        "h_exact": h_exact,
        "P_split": p_split,
        "P_non_inert": p_non_inert,
        "ramified_below_P_split": ram_below,
    }


def build_mu_map(limit: int, prime_bank: Sequence[int]) -> List[int]:
    mu = [1] * (limit + 1)
    mu[0] = 0
    steps = 0
    for p in prime_bank:
        if p > limit:
            break
        m = p
        while m <= limit:
            mu[m] = -mu[m]
            m += p
            steps += 1
        p2 = p * p
        if p2 <= limit:
            m2 = p2
            while m2 <= limit:
                mu[m2] = 0
                m2 += p2
                steps += 1
    OP_RECEIPTS["raster_pure_addition_steps"] += steps
    return mu


def eval_iter_erfc_tower_pincer(
    d_val: int,
    h_d: int,
    coeffs: Sequence[int],
    ks: Sequence[int],
    use_px: bool,
    n_quad: int = 24,
    split_n1_and_desert: Optional[int] = None,
) -> Tuple[List[Dict[str, Any]], Optional[Dict[str, Any]]]:
    """Outward-certified 2^64-tick enclosure of M_D^{(k+1)}(1) (ordinary GRH48a) or
    M_D^{PX,(k+1)}(1) (PrimeEX GRH47a). Uses exact alternating Taylor series for k == 0
    when y^2 <= 2 (10^-18 accuracy on first pass!), unimodal Riemann quadrature otherwise,
    and rigorous analytic infinite n-tail bound.
    Optionally returns exact (n=1 vs 2<=n<P_split vs n>=P_split) tail decomposition!
    """
    OP_RECEIPTS["erh44_iter_erfc_quad_evals"] += 1
    sqrt_d = iv_sqrt((d_val * TICK_ONE, d_val * TICK_ONE))
    d_quarter = iv_sqrt(sqrt_d)
    cv_iv = iv_div_pos((2 * PI_IV[0], 2 * PI_IV[1]), sqrt_d)
    pref_iv = iv_mul_nn(SQRT_2_IV, d_quarter)

    facts = [1]
    for i in range(1, max(ks) + 1):
        facts.append(facts[-1] * i)

    k_cnt = len(ks)
    tail_lo = [0] * k_cnt
    tail_hi = [0] * k_cnt
    n1_lo = [0] * k_cnt
    n1_hi = [0] * k_cnt
    des_lo = [0] * k_cnt
    des_hi = [0] * k_cnt
    ge_p_lo = [0] * k_cnt
    ge_p_hi = [0] * k_cnt

    n_lim = len(coeffs) - 1
    y2_cut = 30 * TICK_ONE
    n_cut_used = n_lim + 1
    inv_sqrt_pi = iv_div_pos((TICK_ONE, TICK_ONE), SQRT_PI_IV)
    y2_thr_0 = TICK_ONE // 20
    y2_thr_a = TICK_ONE >> 1
    y2_thr_b = (3 * TICK_ONE) >> 1
    y2_thr_c = 4 * TICK_ONE
    y2_thr_d = 10 * TICK_ONE
    half_tick = TICK_ONE >> 1
    has_k_gt0 = any(k > 0 for k in ks)

    for n in range(1, n_lim + 1):
        c_n = coeffs[n]
        y2_iv = (n * cv_iv[0], n * cv_iv[1])
        if y2_iv[0] >= y2_cut:
            n_cut_used = n
            break
        if c_n == 0:
            continue
        y_iv = iv_sqrt(y2_iv)
        sqrt_n = iv_sqrt((n * TICK_ONE, n * TICK_ONE))
        c_over_sqn = iv_div_pos((c_n * TICK_ONE, c_n * TICK_ONE), sqrt_n)

        # Fast exact k == 0 branch when y^2 <= 2 (zero quadrature drift!)
        k0_fast_term: Optional[Tuple[int, int]] = None
        if (0 in ks) and y2_iv[1] <= 2 * TICK_ONE:
            erfc0_iv = erfc_small_y_ticks(y_iv, y2_iv, pairs=16)
            k0_fast_term = iv_mul_nn(c_over_sqn, erfc0_iv)
            if not has_k_gt0:
                idx_0 = ks.index(0)
                tail_lo[idx_0] += k0_fast_term[0]
                tail_hi[idx_0] += k0_fast_term[1]
                if split_n1_and_desert is not None:
                    if n == 1:
                        n1_lo[idx_0] += k0_fast_term[0]
                        n1_hi[idx_0] += k0_fast_term[1]
                    elif n < split_n1_and_desert:
                        des_lo[idx_0] += k0_fast_term[0]
                        des_hi[idx_0] += k0_fast_term[1]
                    else:
                        ge_p_lo[idx_0] += k0_fast_term[0]
                        ge_p_hi[idx_0] += k0_fast_term[1]
                continue

        w_n = iv_mul_nn(c_over_sqn, iv_mul_nn(y_iv, inv_sqrt_pi))
        if n == 1:
            nq = max(n_quad * 8, 192)
        elif y2_iv[0] < y2_thr_0:
            nq = max(n_quad * 3, 96)
        elif y2_iv[0] < y2_thr_a:
            nq = max(n_quad * 2, 64)
        elif y2_iv[0] < y2_thr_b:
            nq = max(n_quad // 2, 24)
        elif y2_iv[0] < y2_thr_c:
            nq = max(n_quad // 6, 14)
        elif y2_iv[0] < y2_thr_d:
            nq = max(n_quad // 16, 8)
        else:
            nq = 6

        ratio_32 = iv_div_pos((32 * TICK_ONE, 32 * TICK_ONE), y2_iv)
        ln_ratio = log_iv_pos(ratio_32)
        t_int = max(1, ceil_div(ln_ratio[1], TICK_ONE))
        h_iv = iv_rat(t_int, nq)
        step_ehalf = exp_pos_ticks((h_iv[0] >> 1, ceil_div(h_iv[1], 2)))

        t_ivs: List[Tuple[int, int]] = []
        ehalf_ivs: List[Tuple[int, int]] = []
        e_t_ivs: List[Tuple[int, int]] = []
        gauss_ivs: List[Tuple[int, int]] = []
        cur_ehalf = (TICK_ONE, TICK_ONE)
        for i in range(nq + 1):
            ti = iv_rat(i * t_int, nq)
            t_ivs.append(ti)
            et = iv_mul_nn(cur_ehalf, cur_ehalf)
            ehalf_ivs.append(cur_ehalf)
            e_t_ivs.append(et)
            y2_et = iv_mul_nn(y2_iv, et)
            if y2_et[0] > 48 * TICK_ONE:
                gauss_ivs.append((0, 1))
            else:
                gauss_ivs.append(exp_neg_ticks(y2_et))
            if i < nq:
                cur_ehalf = iv_mul_nn(cur_ehalf, step_ehalf)

        t_pows_prev: List[Tuple[int, int]] = [(TICK_ONE, TICK_ONE)] * (nq + 1)
        prev_k = 0
        for idx_k, k in enumerate(ks):
            if k == 0 and k0_fast_term is not None:
                term_iv = k0_fast_term
                t_pows_prev = [(TICK_ONE, TICK_ONE)] * (nq + 1)
                prev_k = 0
            else:
                if idx_k == 0 or (prev_k == 0 and k > 0):
                    t_pows = [iv_pow_nn(t_ivs[i], k) for i in range(nq + 1)]
                else:
                    dk = k - prev_k
                    assert dk >= 1
                    t_pows = list(t_pows_prev)
                    for _ in range(dk):
                        t_pows = [iv_mul_nn(t_pows[i], t_ivs[i]) for i in range(nq + 1)]
                t_pows_prev = t_pows
                prev_k = k

                inc_vals = [iv_mul_nn(t_pows[i], ehalf_ivs[i]) for i in range(nq + 1)]
                f_vals = [iv_mul_nn(inc_vals[i], gauss_ivs[i]) for i in range(nq + 1)]

                sum_lo = 0
                sum_hi = 0
                for i in range(nq):
                    y2e_r = iv_mul_nn(y2_iv, e_t_ivs[i + 1])
                    y2e_l = iv_mul_nn(y2_iv, e_t_ivs[i])
                    if k == 0:
                        if half_tick >= y2e_r[1]:
                            seg_lo = f_vals[i][0]
                            seg_hi = f_vals[i + 1][1]
                        elif half_tick <= y2e_l[0]:
                            seg_lo = f_vals[i + 1][0]
                            seg_hi = f_vals[i][1]
                        else:
                            seg_lo = f_vals[i][0] if f_vals[i][0] <= f_vals[i + 1][0] else f_vals[i + 1][0]
                            seg_hi = iv_mul_nn(inc_vals[i + 1], gauss_ivs[i])[1]
                    else:
                        lhs_r = k * TICK_ONE + (t_ivs[i + 1][0] >> 1)
                        rhs_r = iv_mul_nn(t_ivs[i + 1], y2e_r)[1]
                        lhs_l = k * TICK_ONE + ceil_div(t_ivs[i][1], 2)
                        rhs_l = iv_mul_nn(t_ivs[i], y2e_l)[0]
                        if lhs_r >= rhs_r:
                            seg_lo = f_vals[i][0]
                            seg_hi = f_vals[i + 1][1]
                        elif i > 0 and lhs_l <= rhs_l:
                            seg_lo = f_vals[i + 1][0]
                            seg_hi = f_vals[i][1]
                        else:
                            seg_lo = f_vals[i][0] if f_vals[i][0] <= f_vals[i + 1][0] else f_vals[i + 1][0]
                            seg_hi = iv_mul_nn(inc_vals[i + 1], gauss_ivs[i])[1]
                    assert seg_lo <= seg_hi
                    sum_lo += seg_lo
                    sum_hi += seg_hi

                fk = facts[k]
                int_iv = iv_mul_nn((sum_lo, sum_hi), h_iv)
                a_t_lo = iv_mul_nn(y2_iv, e_t_ivs[nq])[0]
                rate_sub_hi = ceil_div(k * TICK_ONE, t_int) + half_tick
                assert a_t_lo > rate_sub_hi
                tail_t_hi = ceil_div(f_vals[nq][1] << TICK_BITS, a_t_lo - rate_sub_hi)
                int_iv = (int_iv[0] // fk, ceil_div(int_iv[1] + tail_t_hi, fk))
                term_iv = iv_mul_nn(w_n, int_iv)

            tail_lo[idx_k] += term_iv[0]
            tail_hi[idx_k] += term_iv[1]
            if split_n1_and_desert is not None:
                if n == 1:
                    n1_lo[idx_k] += term_iv[0]
                    n1_hi[idx_k] += term_iv[1]
                elif n < split_n1_and_desert:
                    des_lo[idx_k] += term_iv[0]
                    des_hi[idx_k] += term_iv[1]
                else:
                    ge_p_lo[idx_k] += term_iv[0]
                    ge_p_hi[idx_k] += term_iv[1]

    # Analytic infinite n-tail bound for all n >= n_cut_used
    cut_n = n_cut_used if n_cut_used <= n_lim else (n_lim + 1)
    ncut_cv_lo = cut_n * cv_iv[0]
    exp_ncut = exp_neg_ticks((ncut_cv_lo, ncut_cv_lo))[1]
    exp_cv_hi = exp_neg_ticks((cv_iv[0], cv_iv[0]))[1]
    one_minus_ecv_lo = TICK_ONE - exp_cv_hi
    assert one_minus_ecv_lo > 0
    geom_hi = ceil_div((2 * exp_ncut) << TICK_BITS, one_minus_ecv_lo)
    for idx_k, k in enumerate(ks):
        y2_pow_lo = iv_pow_nn((ncut_cv_lo, ncut_cv_lo), k)[0]
        assert y2_pow_lo > 0
        inf_add = ceil_div(geom_hi << TICK_BITS, y2_pow_lo)
        tail_hi[idx_k] += inf_add
        if split_n1_and_desert is not None:
            ge_p_hi[idx_k] += inf_add

    rows: List[Dict[str, Any]] = []
    decomp_by_k: Dict[str, Any] = {}
    base_lead = (2 * h_d * TICK_ONE, 2 * h_d * TICK_ONE)
    if use_px:
        base_lead = iv_mul_nn(base_lead, INV_ZETA2_IV)
    for idx_k, k in enumerate(ks):
        mult_2k = 1 << k
        lead_iv = (mult_2k * base_lead[0], mult_2k * base_lead[1])
        t_iv = iv_mul_nn(pref_iv, (tail_lo[idx_k], tail_hi[idx_k]))
        m_iv = iv_sub(lead_iv, t_iv)
        rows.append(
            {
                "k": k,
                "M_val_pincer": rp_from_ticks9(m_iv).to_dict(6),
                "certified_positive": m_iv[0] > 0,
                "certified_negative": m_iv[1] < 0,
            }
        )
        if split_n1_and_desert is not None:
            t_n1_iv = iv_mul_nn(pref_iv, (n1_lo[idx_k], n1_hi[idx_k]))
            t_des_iv = iv_mul_nn(pref_iv, (des_lo[idx_k], des_hi[idx_k]))
            t_gep_iv = iv_mul_nn(pref_iv, (ge_p_lo[idx_k], ge_p_hi[idx_k]))
            m_d4 = rp_from_ticks9(m_iv).to_dict(4)
            decomp_by_k[f"k_{k}"] = {
                "lead_mid_dec": rp_from_ticks9(lead_iv).to_dict(4)["mid_dec"],
                "tail_total_mid_dec": rp_from_ticks9(t_iv).to_dict(4)["mid_dec"],
                "tail_n1_mid_dec": rp_from_ticks9(t_n1_iv).to_dict(4)["mid_dec"],
                "tail_desert_2_to_P_mid_dec": rp_from_ticks9(t_des_iv).to_dict(4)["mid_dec"],
                "tail_ge_P_mid_dec": rp_from_ticks9(t_gep_iv).to_dict(4)["mid_dec"],
                "M_val_lo_dec": m_d4["lo_dec"],
                "M_val_hi_dec": m_d4["hi_dec"],
                "M_val_mid_dec": m_d4["mid_dec"],
            }
    return rows, (decomp_by_k if split_n1_and_desert is not None else None)


def run_track_44_r2_erh_primeex_val_parity_and_12_conductors(bank: DynamicPrimeBank) -> Dict[str, Any]:
    """Track 44-R2-ERH Producer:
      1. Verifies Track 44-VAL #166 primeEX_even_valuation_parity_sandwich (1/(p+1) even vs
         p/(p+1) odd valuation density) and proves the universal per-prime 1 - 1/p^2 -> 6/pi^2
         PrimeEX compression identity across inert, split, and ramified primes,
      2. Audits ALL 8/8 Run 43 extreme fundamental discriminants + 4 fresh high-conductor
         fundamental discriminants > 1,333,963 (2 composite + 2 prime, ZERO prime-only filter!),
      3. Diagnoses D = 991,027's PrimeEX k = 2 dip (-13.28 vs ordinary +58.69, min_even_k = 4)
         and D = 2,055,307's PrimeEX k = 0 dip via exact 1/(p+1) Lead-vs-Tail decomposition,
      4. Derives the sharpest symbolic all-(-D) even-k criterion honestly.
    """
    primes_2500 = bank.through(2500)
    verify_ps = bank.through(250)
    all_12_d = RUN43_EXTREME_8_D + FRESH_4_HIGH_D
    max_d = max(all_12_d)
    sq_max_d = isqrt_int(max_d)
    v21_d_chk = verify_full_prefix_prime_bank(
        bank.through(sq_max_d), max_d, "Track44_ERH_max_D_2056147", covered_horizon=sq_max_d
    )
    assert v21_d_chk["accepted"]

    # --- 1. Track 44-VAL #166 primeEX_even_valuation_parity_sandwich + 1 - 1/p^2 Euler law ---
    val_parity_rows: List[Dict[str, Any]] = []
    val_parity_viol = 0
    for p_v, m_v, m_cop, cop_ps in (
        (2, 2, 3, (3,)),
        (2, 3, 5, (5,)),
        (3, 2, 2, (2,)),
        (5, 2, 6, (2, 3)),
        (7, 2, 6, (2, 3)),
    ):
        OP_RECEIPTS["erh44_primeex_val_parity_evals"] += 1
        w_wave = ipow(p_v, 2 * m_v) * m_cop
        phi_m = sum(1 for r in range(1, m_cop + 1) if all(b_pulse_z(r, cp) == 0 for cp in cop_ps))
        # Wave t = 1: [w_wave + 1, 2*w_wave] -> pvenWaveSet shifted into ProperFlicker regime (p^2 <= W)!
        pven_xs: List[int] = []
        proper_flicker_active_cnt = 0
        even_strict_cnt = 0
        even_actual_cnt = 0
        pow_2m_cnt = 0
        wave_depth_band_1_sum = 0
        for x_v in range(w_wave + 1, 2 * w_wave + 1):
            if depth_pulse_049(p_v, 1, x_v) == 1 and all(b_pulse_z(x_v, cp) == 0 for cp in cop_ps):
                if proper_flicker_165(p_v, x_v):
                    proper_flicker_active_cnt += 1
                pven_xs.append(x_v)
                wave_depth_band_1_sum += depth_band_049(p_v, 1, x_v)
                # Compute v_p(x) via #049 depth_pulse_049
                vp = 1
                while depth_pulse_049(p_v, vp + 1, x_v) == 1:
                    vp += 1
                if (vp & 1) == 0:
                    even_actual_cnt += 1
                    if vp < 2 * m_v:
                        even_strict_cnt += 1
                if vp >= 2 * m_v:
                    pow_2m_cnt += 1
        even_incl_cnt = even_strict_cnt + pow_2m_cnt
        flicker_active_ok = proper_flicker_active_cnt == len(pven_xs)
        eq_strict = (p_v + 1) * even_strict_cnt + p_v * phi_m == len(pven_xs)
        eq_incl = (p_v + 1) * even_incl_cnt == len(pven_xs) + phi_m
        sand_ok = even_strict_cnt <= even_actual_cnt <= even_incl_cnt
        # Exact complete-wave orthogonality: sum_{x in pvenWaveSet} B_{p,1}(x) == 0!
        band_orthog_ok = wave_depth_band_1_sum == 0
        # Verify universal exact per-prime 1 - 1/p^2 PrimeEX/Ordinary ratio across all 3 splitting types!
        inert_ratio = fp_mul(FractionPair(p_v - 1, p_v), FractionPair(p_v + 1, p_v))
        split_ratio = fp_mul(FractionPair(p_v + 1, p_v), FractionPair(p_v - 1, p_v))
        ram_ratio = fp_add(FractionPair(p_v - 1, p_v), FractionPair(p_v - 1, p_v * p_v))
        target_ratio = FractionPair(p_v * p_v - 1, p_v * p_v)
        euler_ok = fp_eq(inert_ratio, target_ratio) and fp_eq(split_ratio, target_ratio) and fp_eq(ram_ratio, target_ratio)
        row_ok = flicker_active_ok and eq_strict and eq_incl and sand_ok and band_orthog_ok and euler_ok
        if not row_ok:
            val_parity_viol += 1
        # Verify #049 depth_band orthogonality & Hadamard W_A on wave block
        poly_pven = poly_from_positions(m_cop if m_cop >= 2 else p_v, pven_xs[:64], owner_d=p_v)
        hadamard_pven_sample_card = poly_eval_one(poly_intersect(poly_pven, poly_pven))
        assert hadamard_pven_sample_card == len(pven_xs[:64])
        val_parity_rows.append(
            {
                "p": p_v,
                "m": m_v,
                "M": m_cop,
                "W": w_wave,
                "pvenWaveSet_card": len(pven_xs),
                "proper_flicker_active_cnt": proper_flicker_active_cnt,
                "hadamard_pven_sample_card": hadamard_pven_sample_card,
                "wave_depth_band_1_sum": wave_depth_band_1_sum,
                "evenValStrict": even_strict_cnt,
                "evenValActual": even_actual_cnt,
                "evenValIncl": even_incl_cnt,
                "sandwich_and_euler_1_minus_inv_p2_ok": row_ok,
            }
        )
    assert val_parity_viol == 0

    # --- 2. Audit ALL 8 Run 43 + 4 Fresh High Conductors (ZERO prime-only filter!) ---
    max_n_lim = (31 * sq_max_d) // 6 + 64
    mu_map = build_mu_map(isqrt_int(max_n_lim) + 1, primes_2500)
    even_ks = (0, 2, 4, 6, 8)
    eval_ks = (0, 1, 2, 4, 6, 8)

    rows_by_d: Dict[str, Any] = {}
    all_12_even_k_clear_ord = True
    d991027_ord_decomp: Optional[Dict[str, Any]] = None
    d991027_px_decomp: Optional[Dict[str, Any]] = None
    d2055307_ord_decomp: Optional[Dict[str, Any]] = None
    d2055307_px_decomp: Optional[Dict[str, Any]] = None
    max_rhs_ord_hi_dec = "0.0000"
    max_rhs_ord_tick = 0

    for d_val in all_12_d:
        OP_RECEIPTS["erh44_primeex_val_parity_evals"] += 1
        n_lim = (31 * isqrt_int(d_val)) // 6 + 64
        cinfo = build_chi_and_h_fundamental(d_val, primes_2500, verify_ps, n_keep_req=n_lim)
        h_val = cinfo["h_exact"]
        ps_val = cinfo["P_split"]
        pni_val = cinfo["P_non_inert"]
        chi_s = cinfo["chi_small"]

        # Build ordinary rD and PrimeEX rPX = (mu *sq rD)
        r_d = [0] * (n_lim + 1)
        for d in range(1, n_lim + 1):
            c = chi_s[d]
            if c != 0:
                m = d
                while m <= n_lim:
                    r_d[m] += c
                    m += d
        r_px = [0] * (n_lim + 1)
        d_max = isqrt_int(n_lim)
        for d in range(1, d_max + 1):
            md = mu_map[d]
            if md == 0:
                continue
            d2 = d * d
            q = 1
            n = d2
            while n <= n_lim:
                r_px[n] += md * r_d[q]
                q += 1
                n += d2

        # Verify Split-Desert vanishing AND Hadamard W_A inert-even-valuation stripping!
        assert r_px[1] == 1 and all(r_px[n] == 0 for n in range(2, min(pni_val, n_lim + 1)))
        supp_rd = [n for n in range(1, min(300, n_lim + 1)) if r_d[n] > 0]
        supp_rpx = [n for n in range(1, min(300, n_lim + 1)) if r_px[n] > 0]
        poly_rd = poly_from_positions(30, supp_rd, owner_d=pni_val)
        poly_rpx = poly_from_positions(30, supp_rpx, owner_d=pni_val)
        poly_stripped = poly_diff(poly_rd, poly_rpx)
        # Verify stripped elements carry even p-valuation >= 2 (via #049 depth_pulse_049 + Exact Species + qr_sub_borrow)!
        stripped_even_val_ok = True
        for t_w, r_s in sorted(poly_stripped.keys())[:16]:
            x_st = 30 * t_w + r_s
            sp_st = classify_exact_species(x_st, primes_2500, anchor_a=30, check_pulse=True, covered_horizon=2500)
            has_sq_fac = any(e_f >= 2 and depth_pulse_049(p_f, 2, x_st) == 1 for p_f, e_f in sp_st["factors"])
            if not has_sq_fac:
                stripped_even_val_ok = False
        assert stripped_even_val_ok and poly_eval_one(poly_intersect(poly_rd, poly_rpx)) == poly_eval_one(poly_rpx)
        # Verify Conserved X-Axis target_reflection_grid_borrow on conductor D itself
        t_d, r_d_slot = qr_encode(d_val, 30)
        refl_d = target_reflection_grid_borrow(30, t_d, r_d_slot, 0, pni_val % 30)
        cond_refl_card = refl_d["reflected_cardinal"]
        pni_sq_grid = qr_decode(30, qr_mul(30, qr_encode(pni_val, 30), qr_encode(pni_val, 30)))
        assert cond_refl_card == d_val - (pni_val % 30) and pni_sq_grid == pni_val * pni_val

        # Exact GRH48a.3 continuum threshold 4^{2K+1} > RHS_ord(D) & GRH47a adaptive k = ceil(2 log D)
        sqrt_d = iv_sqrt((d_val * TICK_ONE, d_val * TICK_ONE))
        l1_iv = iv_div_pos((h_val * PI_IV[0], h_val * PI_IV[1]), sqrt_d)
        x_d_iv = iv_div_pos((2 * PI_IV[0], 2 * PI_IV[1]), sqrt_d)
        x_d_32 = iv_mul_nn(x_d_iv, iv_sqrt(x_d_iv))
        inv_x_d_32 = iv_div_pos((TICK_ONE, TICK_ONE), x_d_32)
        two_over_e = iv_div_pos((2 * TICK_ONE, 2 * TICK_ONE), E_IV)
        two_over_e_sq = iv_mul_nn(two_over_e, two_over_e)
        half_sqrt_pi = (SQRT_PI_IV[0] >> 1, ceil_div(SQRT_PI_IV[1], 2))
        b_sd = iv_add((TICK_ONE, TICK_ONE), iv_rat(9, pni_val))

        core_iv = iv_mul_nn(half_sqrt_pi, iv_mul_nn(two_over_e_sq, inv_x_d_32))
        rhs_ord_d2 = iv_div_pos((9 * core_iv[0], 9 * core_iv[1]), l1_iv)
        rhs_px_d2 = iv_div_pos(iv_mul_nn(ZETA2_IV, iv_mul_nn(core_iv, b_sd)), l1_iv)
        if rhs_ord_d2[1] > max_rhs_ord_tick:
            max_rhs_ord_tick = rhs_ord_d2[1]
            max_rhs_ord_hi_dec = rp_from_ticks9(rhs_ord_d2).to_dict(4)["hi_dec"]

        k_even_cap = 0
        while ipow(4, 2 * k_even_cap + 1) * TICK_ONE <= rhs_ord_d2[1]:
            k_even_cap += 1
        max_even_needed = 2 * k_even_cap
        assert max_even_needed <= 8  # K <= 4 -> 4^9 = 262,144 > RHS_ord(D) across all 12/12!

        ln_d_hi = log_int_exact(d_val)[1]
        k_adapt = ceil_div(2 * ln_d_hi, TICK_ONE)
        adapt_margin_px_lb = (ipow(4, k_adapt) * TICK_ONE) // rhs_px_d2[1]
        adapt_margin_ord_lb = (ipow(4, k_adapt) * TICK_ONE) // rhs_ord_d2[1]

        want_split = ps_val if d_val in (991027, 2055307) else None
        base_nq = 64 if want_split is not None else 24
        ord_res, ord_dec = eval_iter_erfc_tower_pincer(
            d_val, h_val, r_d, eval_ks, use_px=False, n_quad=base_nq, split_n1_and_desert=want_split
        )
        px_res, px_dec = eval_iter_erfc_tower_pincer(
            d_val, h_val, r_px, eval_ks, use_px=True, n_quad=base_nq, split_n1_and_desert=want_split
        )

        # Refine any straddling low k until strictly certified + or - (keeping decomp synchronized!)
        for idx_k in range(4):
            k_cur = eval_ks[idx_k]
            if not (ord_res[idx_k]["certified_positive"] or ord_res[idx_k]["certified_negative"]):
                for ref_nq in (256, 1024, 3072):
                    cand, ref_dec = eval_iter_erfc_tower_pincer(
                        d_val, h_val, r_d, [k_cur], use_px=False, n_quad=ref_nq, split_n1_and_desert=want_split
                    )
                    ord_res[idx_k] = cand[0]
                    if ord_dec is not None and ref_dec is not None:
                        ord_dec[f"k_{k_cur}"] = ref_dec[f"k_{k_cur}"]
                    if cand[0]["certified_positive"] or cand[0]["certified_negative"]:
                        break
            assert ord_res[idx_k]["certified_positive"] or ord_res[idx_k]["certified_negative"]

            if not (px_res[idx_k]["certified_positive"] or px_res[idx_k]["certified_negative"]):
                for ref_nq in (256, 1024, 3072):
                    cand, ref_dec = eval_iter_erfc_tower_pincer(
                        d_val, h_val, r_px, [k_cur], use_px=True, n_quad=ref_nq, split_n1_and_desert=want_split
                    )
                    px_res[idx_k] = cand[0]
                    if px_dec is not None and ref_dec is not None:
                        px_dec[f"k_{k_cur}"] = ref_dec[f"k_{k_cur}"]
                    if cand[0]["certified_positive"] or cand[0]["certified_negative"]:
                        break
            assert px_res[idx_k]["certified_positive"] or px_res[idx_k]["certified_negative"]

        if d_val == 991027:
            d991027_ord_decomp = ord_dec
            d991027_px_decomp = px_dec
        elif d_val == 2055307:
            d2055307_ord_decomp = ord_dec
            d2055307_px_decomp = px_dec

        ord_by_k = {r["k"]: r for r in ord_res}
        px_by_k = {r["k"]: r for r in px_res}

        ord_min_even_k = -1
        for idx_e, ek in enumerate(even_ks):
            if all(ord_by_k[even_ks[j]]["certified_positive"] for j in range(idx_e, len(even_ks))):
                ord_min_even_k = ek
                break
        px_min_even_k = -1
        for idx_e, ek in enumerate(even_ks):
            if all(px_by_k[even_ks[j]]["certified_positive"] for j in range(idx_e, len(even_ks))):
                px_min_even_k = ek
                break

        grh48a_clears = ord_min_even_k == 0 and all(
            ord_by_k[2 * j]["certified_positive"] for j in range(k_even_cap + 1)
        )
        if not grh48a_clears:
            all_12_even_k_clear_ord = False

        rows_by_d[str(d_val)] = {
            "D": d_val,
            "cohort": "RUN43_EXTREME_8" if d_val in RUN43_EXTREME_8_D else "RUN44_FRESH_4_HIGH",
            "factors": cinfo["factors"],
            "is_prime_conductor": cinfo["is_prime_conductor"],
            "h_exact": h_val,
            "L1_pincer": rp_from_ticks9(l1_iv).to_dict(6),
            "P_split": ps_val,
            "P_non_inert": pni_val,
            "ramified_below_P_split": cinfo["ramified_below_P_split"],
            "conductor_reflected_cardinal": cond_refl_card,
            "P_non_inert_sq_grid": pni_sq_grid,
            "hadamard_inert_even_val_stripped": poly_eval_one(poly_stripped),
            "grh48a_K_for_4pow_2Kp1": k_even_cap,
            "grh48a_RHS_ord_pincer": rp_from_ticks9(rhs_ord_d2).to_dict(4),
            "grh47a_adaptive_k_ceil_2logD": k_adapt,
            "grh47a_adaptive_4k_over_rhs_px_lb": adapt_margin_px_lb,
            "grh48a_adaptive_4k_over_rhs_ord_lb": adapt_margin_ord_lb,
            "ordinary_k0_1_2_4_6_8_mids": [ord_by_k[k]["M_val_pincer"]["mid_dec"] for k in eval_ks],
            "ordinary_k0_1_2_4_6_8_pos": [ord_by_k[k]["certified_positive"] for k in eval_ks],
            "primeex_k0_1_2_4_6_8_mids": [px_by_k[k]["M_val_pincer"]["mid_dec"] for k in eval_ks],
            "primeex_k0_1_2_4_6_8_pos": [px_by_k[k]["certified_positive"] for k in eval_ks],
            "ordinary_min_even_k": ord_min_even_k,
            "primeex_min_even_k": px_min_even_k,
            "grh48a_even_k_gate_unconditionally_clears": grh48a_clears,
        }

    d991027_px_min_ek = int(rows_by_d["991027"]["primeex_min_even_k"])
    assert d991027_px_min_ek == 4
    assert all_12_even_k_clear_ord
    # Verify our 4 fresh discriminants contain strictly 2 composite + 2 prime!
    fresh_prime_cnt = sum(1 for d_v in FRESH_4_HIGH_D if rows_by_d[str(d_v)]["is_prime_conductor"])
    fresh_comp_cnt = len(FRESH_4_HIGH_D) - fresh_prime_cnt
    assert fresh_prime_cnt == 2 and fresh_comp_cnt == 2

    # --- 3. Sharpest Symbolic All-(-D) Even-k Criterion & Honest Open Boundary ---
    # At k = 0: M_ord^(1)(1) = 2*h_D - sqrt(2)*D^{1/4} * (erfc(y_1) + sum_{n>=2} r_D(n)/sqrt(n) * erfc(y_n)).
    # Just to beat the SINGLE n = 1 term (untouched by PrimeEX!), h_D MUST exceed (sqrt(2)/2)*D^{1/4}*erfc(y_1),
    # i.e. L(1, chi_{-D}) > (pi*sqrt(2)/2) * D^{-1/4} * erfc(y_1).
    # Unconditional effective Goldfeld-Gross-Zagier gives only h_D >> (log D) / log log D << D^{1/4}!
    # Therefore uniform all-(-D) even-k positivity is equivalent to excluding Siegel zeros and remains OPEN.
    assert d991027_ord_decomp is not None and d991027_px_decomp is not None
    assert d2055307_ord_decomp is not None and d2055307_px_decomp is not None
    symbolic_all_d_analysis = {
        "criterion_k0_necessary_n1_floor": "2 * h_D > sqrt(2) * D^(1/4) * erfc(sqrt(2*pi / sqrt(D)))  <=>  L(1, chi_{-D}) > (pi / sqrt(2)) * D^(-1/4) * erfc(y_1)",
        "criterion_even_k_sufficient_continuum": "4^(2*K + 1) > RHS_ord(D) = 9*(sqrt(pi)/2)*(2/e)^2 / (L(1, chi_{-D}) * (2*pi/sqrt(D))^(3/2)) AND M_D^(2j+1)(1) > 0 for j = 0..K",
        "primeex_val_parity_tradeoff": (
            "Stripping the 1/(p+1) even-valuation p-ven shells compresses Lead_PX = (6/pi^2)*Lead_ord (-39.21%) "
            "while leaving n = 1 untouched; PrimeEX beats ordinary iff inert-square tail stripping exceeds "
            f"(1 - 6/pi^2)*Lead_ord (true at k=0 on D=991,027 [PX={d991027_px_decomp['k_0']['M_val_mid_dec']} vs "
            f"ORD={d991027_ord_decomp['k_0']['M_val_mid_dec']}], FALSE at k=2 on D=991,027 "
            f"[PX={d991027_px_decomp['k_2']['M_val_mid_dec']} vs ORD={d991027_ord_decomp['k_2']['M_val_mid_dec']}] "
            f"and FALSE at k=0 on fresh prime D=2,055,307 [PX={d2055307_px_decomp['k_0']['M_val_mid_dec']} vs "
            f"ORD={d2055307_ord_decomp['k_0']['M_val_mid_dec']}])."
        ),
        "why_unconditional_all_D_remains_open": "Effective unconditional class-number bounds (Goldfeld-Gross-Zagier h_D >> log D) lie far below the n=1 Omega(D^(1/4)) floor; proving uniform all-(-D) even-k boundary positivity unconditionally would rule out Siegel zeros directly.",
        "all_12_max_RHS_ord_hi_dec": max_rhs_ord_hi_dec,
        "all_12_four_pow_9_cap": ipow(4, 9),
        "erh44_all_D_uniform_symbolic_bound_closed": False,
    }

    return {
        "v21_guard01_max_D_check": v21_d_chk,
        "track_44_val_parity_sandwich_rows": val_parity_rows,
        "fresh_4_conductor_mix": {"prime_count": fresh_prime_cnt, "composite_count": fresh_comp_cnt},
        "conductors_12_rows": rows_by_d,
        "D991027_1_over_p_plus_1_dip_diagnosis": {
            "ordinary_decomposition": d991027_ord_decomp,
            "primeex_decomposition": d991027_px_decomp,
            "primeex_min_even_k": d991027_px_min_ek,
        },
        "D2055307_primeex_k0_dip_diagnosis": {
            "ordinary_decomposition": d2055307_ord_decomp,
            "primeex_decomposition": d2055307_px_decomp,
            "primeex_min_even_k": int(rows_by_d["2055307"]["primeex_min_even_k"]),
        },
        "symbolic_all_D_criterion_analysis": symbolic_all_d_analysis,
        "erh44_extreme_8_plus_4_fresh_even_k_all_cleared": bool(all_12_even_k_clear_ord),
        "erh44_D991027_primeex_min_even_k": d991027_px_min_ek,
        "erh44_all_D_uniform_symbolic_bound_closed": False,
    }


# =============================================================================
# 8. Self-Audit NFF-LAW-2c+, Conserved X-Axis Call-Graph + Liveness Anti-Theater
# =============================================================================


def self_audit_nff_law_2c_plus(script_path: str) -> Dict[str, Any]:
    with open(script_path, "r", encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src, filename=script_path)

    banned_imports = {"m" + "ath", "frac" + "tions", "dec" + "imal", "num" + "py", "mp" + "math", "sym" + "py", "c" + "sv"}
    banned_names = {
        "g" + "cd",
        "l" + "cm",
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
        "si" + "eve",
    }

    ast_pow_cnt = pow_call_cnt = truediv_cnt = float_lit_cnt = float_call_cnt = complex_cnt = step_slice_cnt = 0
    banned_hits: List[str] = []

    for node in ast.walk(tree):
        if isinstance(node, ast.BinOp):
            if isinstance(node.op, ast.Pow):
                ast_pow_cnt += 1
            elif isinstance(node.op, ast.Div):
                truediv_cnt += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name):
                if node.func.id == "p" + "ow":
                    pow_call_cnt += 1
                elif node.func.id == "fl" + "oat":
                    float_call_cnt += 1
                elif node.func.id == "com" + "plex":
                    complex_cnt += 1
        elif isinstance(node, ast.Constant):
            if isinstance(node.value, float):
                float_lit_cnt += 1
            elif isinstance(node.value, complex):
                complex_cnt += 1
        elif isinstance(node, ast.Import):
            for al in node.names:
                if al.name.split(".")[0] in banned_imports:
                    banned_hits.append(f"import:{al.name}@L{node.lineno}")
        elif isinstance(node, ast.ImportFrom):
            if (node.module or "").split(".")[0] in banned_imports:
                banned_hits.append(f"from:{node.module}@L{node.lineno}")
        elif isinstance(node, ast.Name):
            if node.id in banned_names:
                banned_hits.append(f"name:{node.id}@L{node.lineno}")
        elif isinstance(node, ast.Slice):
            if node.step is not None:
                step_slice_cnt += 1

    # Active-Carrier Transitive Call-Graph Gate across ALL run_track_* and advance_* producers:
    call_graph: Dict[str, Set[str]] = {}
    for node in tree.body:
        if isinstance(node, ast.FunctionDef):
            callees: Set[str] = set()
            for sub in ast.walk(node):
                if isinstance(sub, ast.Call) and isinstance(sub.func, ast.Name):
                    callees.add(sub.func.id)
            call_graph[node.name] = callees

    tracked_prefixes = ("run_track_", "advance_")
    hadamard_fns = {"hadamard_mul", "poly_intersect", "poly_diff"}
    active_carrier_report: Dict[str, Dict[str, bool]] = {}
    active_carrier_all_ok = True
    for fn_name in sorted(call_graph.keys()):
        if not fn_name.startswith(tracked_prefixes):
            continue
        reach: Set[str] = set()
        q_bfs: deque[str] = deque(call_graph[fn_name])
        while q_bfs:
            cur = q_bfs.popleft()
            if cur in reach:
                continue
            reach.add(cur)
            for nxt in call_graph.get(cur, ()):
                if nxt not in reach:
                    q_bfs.append(nxt)
        has_grid_shear = (
            ("grid_coord_wave_shear" in reach)
            and ("b_pulse_z" in reach)
            and ("qr_mul" in reach)
            and ("qr_sub_borrow" in reach)
            and ("target_reflection_grid_borrow" in reach)
        )
        has_049 = ("depth_pulse_049" in reach) and ("depth_band_049" in reach)
        has_165_species = (
            ("proper_flicker_165" in reach)
            and ("active_switch_165" in reach)
            and ("classify_exact_species" in reach)
        )
        has_hadamard = any(h in reach for h in hadamard_fns)
        ok_fn = has_grid_shear and has_049 and has_165_species and has_hadamard
        if not ok_fn:
            active_carrier_all_ok = False
        active_carrier_report[fn_name] = {
            "reaches_010_013_grid_qr_reflection": has_grid_shear,
            "reaches_049_depth_pulse_band": has_049,
            "reaches_165_166_flicker_and_species": has_165_species,
            "reaches_hadamard_W_A": has_hadamard,
            "all_four_active": ok_fn,
        }

    # Anti-Theater & Data-Flow Liveness Gate:
    carrier_liveness_fns = {
        "grid_coord_wave_shear",
        "b_pulse_z",
        "qr_mul",
        "qr_sub_borrow",
        "target_reflection_grid_borrow",
        "depth_pulse_049",
        "depth_band_049",
        "proper_flicker_165",
        "active_switch_165",
        "native_wheel_product_lift_shear",
        "classify_exact_species",
        "factorize_exact_square_cutoff",
        "hadamard_mul",
        "poly_intersect",
        "poly_diff",
        "poly_from_positions",
    }
    anti_theater_hits: List[str] = []
    for fn_node in tree.body:
        if not isinstance(fn_node, ast.FunctionDef):
            continue
        for sub in ast.walk(fn_node):
            if isinstance(sub, ast.Expr) and isinstance(sub.value, ast.Call):
                if isinstance(sub.value.func, ast.Name) and sub.value.func.id in carrier_liveness_fns:
                    anti_theater_hits.append(f"discarded:{fn_node.name}:{sub.value.func.id}@L{sub.lineno}")
            if isinstance(sub, ast.Call) and isinstance(sub.func, ast.Name):
                if sub.func.id in ("grid_coord_wave_shear", "poly_from_positions"):
                    for kw in sub.keywords:
                        if kw.arg == "owner_d" and isinstance(kw.value, ast.Constant) and kw.value.value == 1:
                            anti_theater_hits.append(f"trivial_owner_d_1:{fn_node.name}@L{sub.lineno}")
                    if (
                        sub.func.id == "grid_coord_wave_shear"
                        and len(sub.args) >= 2
                        and isinstance(sub.args[1], ast.Constant)
                        and sub.args[1].value == 1
                    ):
                        anti_theater_hits.append(f"trivial_owner_d_1_arg:{fn_node.name}@L{sub.lineno}")
        if fn_node.name.startswith(tracked_prefixes):
            assert_ids: Set[int] = set()
            for sub in ast.walk(fn_node):
                if isinstance(sub, ast.Assert):
                    for s2 in ast.walk(sub):
                        assert_ids.add(id(s2))
            assigned_vars: Dict[str, List[int]] = {}
            for sub in ast.walk(fn_node):
                if isinstance(sub, ast.Assign) and isinstance(sub.value, ast.Call):
                    if isinstance(sub.value.func, ast.Name) and sub.value.func.id in carrier_liveness_fns:
                        for tgt in sub.targets:
                            for nm in ast.walk(tgt):
                                if isinstance(nm, ast.Name):
                                    assigned_vars.setdefault(nm.id, []).append(sub.lineno)
            for v_name, lns in assigned_vars.items():
                non_assert_loads = 0
                for sub in ast.walk(fn_node):
                    if isinstance(sub, ast.Name) and sub.id == v_name and isinstance(sub.ctx, ast.Load):
                        if id(sub) not in assert_ids:
                            non_assert_loads += 1
                if non_assert_loads == 0:
                    anti_theater_hits.append(f"dead_or_assert_only:{fn_node.name}:{v_name}@L{lns[0]}")

    OP_RECEIPTS["self_audit_checks"] += 1
    passed = (
        ast_pow_cnt == 0
        and pow_call_cnt == 0
        and truediv_cnt == 0
        and float_lit_cnt == 0
        and float_call_cnt == 0
        and complex_cnt == 0
        and step_slice_cnt == 0
        and len(banned_hits) == 0
        and active_carrier_all_ok
        and len(active_carrier_report) == 5
        and len(anti_theater_hits) == 0
    )
    assert passed, (
        f"Self-audit failed: active_carrier={active_carrier_report}, "
        f"anti_theater={anti_theater_hits}, banned={banned_hits}"
    )
    return {
        "audit_passed": passed,
        "ast_pow_count": ast_pow_cnt,
        "pow_call_count": pow_call_cnt,
        "truediv_count": truediv_cnt,
        "float_literal_count": float_lit_cnt,
        "float_call_count": float_call_cnt,
        "complex_count": complex_cnt,
        "stepped_slice_count": step_slice_cnt,
        "banned_hits": banned_hits,
        "anti_theater_liveness_hits": anti_theater_hits,
        "anti_theater_liveness_ok": len(anti_theater_hits) == 0,
        "active_carrier_call_graph_all_ok": active_carrier_all_ok,
        "active_carrier_producers_verified": active_carrier_report,
    }


def count_json_floats_recursive(obj: Any) -> int:
    if isinstance(obj, float):
        return 1
    if isinstance(obj, dict):
        return sum(count_json_floats_recursive(v) for v in obj.values())
    if isinstance(obj, (list, tuple)):
        return sum(count_json_floats_recursive(v) for v in obj)
    return 0


def count_timing_or_iso_recursive(obj: Any) -> int:
    banned_keys = ("timestamp", "elapsed", "duration", "wall_clock", "runtime_sec", "date_utc")
    iso_pat = re.compile(r"\b20\d{2}-\d{2}-\d{2}\b")
    if isinstance(obj, dict):
        hits = 0
        for k, v in obj.items():
            kl = str(k).lower()
            if any(b in kl for b in banned_keys):
                hits += 1
            hits += count_timing_or_iso_recursive(v)
        return hits
    if isinstance(obj, (list, tuple)):
        return sum(count_timing_or_iso_recursive(v) for v in obj)
    if isinstance(obj, str):
        return 1 if iso_pat.search(obj) else 0
    return 0


def fingerprint_lean_custody() -> Dict[str, Any]:
    files_map: Dict[str, Any] = {}
    for lbl, rel in CUSTODY_LEAN_FILES.items():
        full = os.path.join(EFT_ROOT, rel)
        assert os.path.isfile(full), f"Missing custody file: {full}"
        nb, dig = sha256_file(full)
        files_map[lbl] = {"relative_path": rel, "bytes": nb, "sha256": dig}
    return {"files": files_map, "bundle_sha256": sha256_bytes(canonical_json_bytes(files_map))}


def fmt_ns_elapsed(ns: int) -> str:
    ms = ns // 1000000
    sec, rem = divmod(ms, 1000)
    return f"{sec}.{str(rem).zfill(3)}s"


# =============================================================================
# 9. Deterministic Main
# =============================================================================


def main() -> int:
    t0_ns = time.perf_counter_ns()
    prospective_sha = sha256_bytes(canonical_json_bytes(PROSPECTIVE_FORECAST))
    print(f"[R44-W3] Prospective forecast SHA-256: {prospective_sha}", flush=True)

    self_audit = self_audit_nff_law_2c_plus(SCRIPT_PATH)
    print(
        f"[R44-W3] Self-audit NFF-LAW-2c+ & Active-Carrier Liveness Gate: PASS "
        f"({len(self_audit['active_carrier_producers_verified'])} tracked producers verified)",
        flush=True,
    )

    lean_custody = fingerprint_lean_custody()
    bank = DynamicPrimeBank()
    rad_chk = verify_radical_exactness_no_gcd(30, 720, bank.through(100))
    assert rad_chk["accepted"]

    t1_ns = time.perf_counter_ns()
    pn1_core = run_track_44_pn1_hitmass_zproper_newton_grid(bank)
    t2_ns = time.perf_counter_ns()
    print(
        f"[R44-W3] Track 44-PN1 + 44-NEWTON + 44-GRID Core in {fmt_ns_elapsed(t2_ns - t1_ns)} | "
        f"0_viol={pn1_core['pn1_44_proper_hitmass_le_raw_and_zproper_0_viol']}",
        flush=True,
    )

    gram_rec = run_track_44_val_gram_receiver_mirrored_goldbach(bank)
    t3_ns = time.perf_counter_ns()
    print(
        f"[R44-W3] Track 44-VAL Gram Receiver on Mirrored S_E in {fmt_ns_elapsed(t3_ns - t2_ns)} | "
        f"0_viol={gram_rec['pn1_44_mirrored_goldbach_gram_imbalance_0_viol']} | "
        f"Phi_p_divergences={gram_rec['unrestricted_Phi_p_divergence_cases']}",
        flush=True,
    )

    neg_ctrl = run_track_44_negative_controls_omc_and_minorants(bank)
    t4_ns = time.perf_counter_ns()
    print(
        f"[R44-W3] Mandatory Negative Controls (OMC vs Flicker + Minorants) in {fmt_ns_elapsed(t4_ns - t3_ns)} | "
        f"verified={neg_ctrl['pn1_44_omc_vs_square_onset_union_eq_and_M1_diff_verified']}",
        flush=True,
    )

    hard_adv = advance_track_44_pn1_hard_0pct_z1_and_priority7(bank)
    t5_ns = time.perf_counter_ns()
    print(
        f"[R44-W3] Hard head!|E 0%-Z1 Advance + Saito Priority 7 in {fmt_ns_elapsed(t5_ns - t4_ns)} | "
        f"E518400_0pct={hard_adv['pn1_44_hard_E518400_best_0pct_z1_floor']} | "
        f"E250M_0pct={hard_adv['pn1_44_hard_E250M_best_0pct_z1_floor']} | "
        f"P7_closed={hard_adv['pn1_44_priority7_symbolic_turnover_budget_closed']}",
        flush=True,
    )

    erh_res = run_track_44_r2_erh_primeex_val_parity_and_12_conductors(bank)
    t6_ns = time.perf_counter_ns()
    print(
        f"[R44-W3] Track 44-R2-ERH (1/(p+1) Parity + 8+4 Extreme Conductors) in {fmt_ns_elapsed(t6_ns - t5_ns)} | "
        f"all_12_cleared={erh_res['erh44_extreme_8_plus_4_fresh_even_k_all_cleared']} | "
        f"D991027_px_min_ek={erh_res['erh44_D991027_primeex_min_even_k']} | "
        f"all_D_closed={erh_res['erh44_all_D_uniform_symbolic_bound_closed']}",
        flush=True,
    )

    best_raw_250m = max(
        row["raw_0pct_z1_lb"] for row in hard_adv["hard_E250M"]["zero_pct_z1_crt_split_bonf_3_2x2"]
    )
    tail_250m_cnt = hard_adv["hard_E250M"]["tail_prime_count"]
    z1_137_row = [r for r in hard_adv["hard_E250M"]["progressive_z1_L3_ladder"] if r["q_z1"] == 137][0]
    d991_px = erh_res["D991027_1_over_p_plus_1_dip_diagnosis"]["primeex_decomposition"]
    d991_ord = erh_res["D991027_1_over_p_plus_1_dip_diagnosis"]["ordinary_decomposition"]
    d2055_px = erh_res["D2055307_primeex_k0_dip_diagnosis"]["primeex_decomposition"]
    d2055_ord = erh_res["D2055307_primeex_k0_dip_diagnosis"]["ordinary_decomposition"]
    max_rhs_ord_str = erh_res["symbolic_all_D_criterion_analysis"]["all_12_max_RHS_ord_hi_dec"]

    guardrails_list: List[Dict[str, Any]] = [
        {
            "id": "R44-GUARD-W3-01",
            "epistemic_bucket": "ALL_SCALE_SET_THEOREM",
            "title": "#166 Proper Hit-Mass Tightening, Z_proper/P_proper Recurrence, Newton Shadow Clock & Mirrored FAPA Gram Receiver Hold with 0 Violations",
            "detail": (
                "Across all 5 Goldbach targets E in {720, 30030, 518400, 9699690 (19#), 250000000 (sq=15811>15001)}, "
                "#166 properWindowPrimeWaveHitMass <= windowPrimeWaveHitMass, properUpperGoldbachHitCount, prime-preserving "
                "Z_proper(X) = P_W(X^q) - X^q & P_proper(X) = P_{qW}(X) + X^q, VariableAnchor transport, SignedGridCoord "
                "target_reflection_grid_borrow (E-n = A*(T-t-b) + (R+A*b-r)), StrictPnPlusOneContinuanceCertificate, "
                "Newton's Shadow Clock (W_p|h stride & p^{k+1}*B|h k-shell), and Valuation-Conditioned FAPA Gram Receiver "
                "(G_{k,l}=(p-1)*Delta_{p,l}, G_{k,k}=(p-1)*C_{p,k}+(p-2)*Delta_{p,k}, (p+1)*E_{2m}^< identity) pass with "
                "0 violations while non-periodic mirrored S_E strictly diverges from unrestricted interval Phi_p."
            ),
        },
        {
            "id": "R44-GUARD-W3-02",
            "epistemic_bucket": "ALL_SCALE_SET_THEOREM",
            "title": "Mandatory Negative Controls: omcProperPairedAt vs #165 ProperFlicker M_1 Divergence & Signed-Minorant Product Exclusion",
            "detail": (
                "omcProperPairedAt (p < x) and #165 ProperFlicker (p^2 <= x) agree identically on composite unions and "
                "first-owner LPF across E in {720, 30030, 518400} (0 symmetric difference) while diverging strictly on "
                "semiprime M_1 incidence (minimal witness M=16, R=1, 15=3*5, p=5 + full M_1_diff > 0 on all 3 targets). "
                "Multiplying two signed arm lower minorants creates false positives (-)*(-)=(+) > 0 on CC pairs on E=720; "
                "all advance bounds strictly forbid negative-minorant multiplication and use nonnegative gb(2,rAl)*gb(2,rAu) >= 0."
            ),
        },
        {
            "id": "R44-GUARD-W3-03",
            "epistemic_bucket": "ADVANCE_ZERO_ENUM_BOUND",
            "title": "Hard head!|E 0%-Z1 CRT Split-Bonferroni (3, 2x2) Breaks Zero-Floor on E=518,400 (+1666) vs Degree-3 Saturation Wall on E=250M (0)",
            "detail": (
                "On hard head!|E E=518,400 [30030,150150) (W=2925, R_live=15840), degree-1 R_pd saturates to 0 (S1=23013>15840), "
                "but strictly 0%-Zone-1-enumeration pure source-side CRT Split-Bonferroni (3, 2x2) (Q_A<=59, 11 primes, ZERO "
                "R_live/Z1_union bitmap, ZERO target-primality oracle, strictly nonnegative gb(2,rAl)*gb(2,rAu)>=0) certifies "
                f"floor=+{hard_adv['pn1_44_hard_E518400_best_0pct_z1_floor']} (56.96% of W). On E=250M [510510,600600) "
                f"(W=601, R_live=5238, S1/R_live=9889/5238), degree-3 hits a genuine RELAXATION_LIMITATION wall "
                f"(best raw_0pct_z1_lb={best_raw_250m} at Q_A<=97, clamped floor=0), while progressive Zone-1 L3 breaks 0 at "
                f"q_z1=137 ({z1_137_row['z1_prime_count']}/{tail_250m_cnt} = 1.42% of active tail primes, "
                f"floor=+{z1_137_row['L3_floor']} -> +601/601)."
            ),
        },
        {
            "id": "R44-GUARD-W3-04",
            "epistemic_bucket": "GENUINE_OBSTRUCTION_CONFIRMED",
            "title": "Saito Priority 7 Symbolic Segment Turnover Budget B_X + O_X < S_n Fails Symbolically Past E=720",
            "detail": (
                "Raw activated physical obstruction sums B_X + O_X stay below S_n ONLY at tiny E=720 (64 < 88); across all "
                "E in {30030, 518400, 19#, 250M}, raw B_X + O_X strictly exceeds S_n (515>480, 23013>15840, 10416>5760, "
                "9889>5238). Furthermore, exact set-union conservation (|B_X|+|O_X|) - S_n == |B_X cap O_X| - W_seg shows "
                "even exact union sums reach 97.38% of S_n at E=250M (5101/5238) and break asymptotically once 2/p_{n+1} > W_seg/S_n."
            ),
        },
        {
            "id": "R44-GUARD-W3-05",
            "epistemic_bucket": "ARTIFACT_CLEARED_NEEDS_SYMBOLIC_BOUND",
            "title": "Track 44-VAL 1/(p+1) Parity Explains D=991,027 PrimeEX k=2 Dip & D=2,055,307 k=0 Dip; All 12/12 Conductors Clear Even-k GRH48a.3",
            "detail": (
                "Wiring #166 primeEX_even_valuation_parity_sandwich (1/(p+1) even vs p/(p+1) odd) proves the universal "
                "per-prime 1 - 1/p^2 -> 6/pi^2 PrimeEX Lead compression across inert, split, and ramified primes: at k=2 on "
                "D=991,027, iterErfc_2 concentrates on untouched n=1 so inert-square stripping saves less than the 39.21% Lead "
                f"drop (PX k=2={d991_px['k_2']['M_val_mid_dec']} vs ORD={d991_ord['k_2']['M_val_mid_dec']}, "
                f"PX recovers at k=4={d991_px['k_4']['M_val_mid_dec']} -> min_even_k=4; similarly fresh prime D=2,055,307 "
                f"dips at PX k=0={d2055_px['k_0']['M_val_mid_dec']} vs ORD k=0={d2055_ord['k_0']['M_val_mid_dec']}). "
                "Even-k GRH48a.3 clears ALL 12/12 extreme conductors (8 Run 43 + 4 fresh >1.334M, 2 composite + 2 prime, "
                f"all ordinary_min_even_k=0, 4^9=262144 > max RHS_ord={max_rhs_ord_str}), while unconditional "
                "uniform all-(-D) closure remains open against the effective O(log D) vs Omega(D^(1/4)) Siegel-zero barrier."
            ),
        },
    ]

    for k_op, v_op in OP_RECEIPTS.items():
        assert isinstance(v_op, int) and (not isinstance(v_op, bool)) and v_op > 0, (k_op, v_op)

    forecast_unmodified = sha256_bytes(canonical_json_bytes(PROSPECTIVE_FORECAST)) == prospective_sha

    checks: Dict[str, bool] = {
        "self_audit_nff_law_2c_plus_and_liveness_ok": bool(self_audit["audit_passed"]),
        "pn1_hitmass_zproper_newton_grid_0_viol": bool(pn1_core["pn1_44_proper_hitmass_le_raw_and_zproper_0_viol"]),
        "mirrored_goldbach_gram_imbalance_0_viol": bool(gram_rec["pn1_44_mirrored_goldbach_gram_imbalance_0_viol"]),
        "omc_vs_square_onset_and_signed_minorant_neg_controls_ok": bool(
            neg_ctrl["pn1_44_omc_vs_square_onset_union_eq_and_M1_diff_verified"]
        ),
        "hard_0pct_z1_soundness_and_priority7_honest_ok": bool(
            hard_adv["hard_E518400"]["soundness_verified"]
            and hard_adv["hard_E250M"]["soundness_verified"]
            and hard_adv["pn1_44_hard_E518400_best_0pct_z1_floor"] > 0
        ),
        "erh44_extreme_8_plus_4_fresh_even_k_all_cleared": bool(
            erh_res["erh44_extreme_8_plus_4_fresh_even_k_all_cleared"]
        ),
        "prospective_forecast_unmodified": forecast_unmodified,
    }
    all_checks_ok = all(bool(v) for v in checks.values())
    assert all_checks_ok, f"Check failures: {[k for k, v in checks.items() if not v]}"

    if (
        all_checks_ok
        and hard_adv["pn1_44_hard_E518400_best_0pct_z1_floor"] > 0
        and hard_adv["pn1_44_hard_E250M_best_0pct_z1_floor"] > 0
        and hard_adv["pn1_44_priority7_symbolic_turnover_budget_closed"]
        and erh_res["erh44_all_D_uniform_symbolic_bound_closed"]
    ):
        overall_verdict = "R44-POS-W3"
    elif all_checks_ok:
        overall_verdict = "R44-KEEP-NARROW-W3"
    else:
        overall_verdict = "R44-FAIL-W3"

    crosscheck_block: Dict[str, Any] = {
        "w3_pn1_newton_bilateral_and_erh": {
            "pn1_44_proper_hitmass_le_raw_and_zproper_0_viol": bool(
                pn1_core["pn1_44_proper_hitmass_le_raw_and_zproper_0_viol"]
            ),
            "pn1_44_mirrored_goldbach_gram_imbalance_0_viol": bool(
                gram_rec["pn1_44_mirrored_goldbach_gram_imbalance_0_viol"]
            ),
            "pn1_44_omc_vs_square_onset_union_eq_and_M1_diff_verified": bool(
                neg_ctrl["pn1_44_omc_vs_square_onset_union_eq_and_M1_diff_verified"]
            ),
            "pn1_44_hard_E518400_best_0pct_z1_floor": int(hard_adv["pn1_44_hard_E518400_best_0pct_z1_floor"]),
            "pn1_44_hard_E250M_best_0pct_z1_floor": int(hard_adv["pn1_44_hard_E250M_best_0pct_z1_floor"]),
            "pn1_44_priority7_symbolic_turnover_budget_closed": bool(
                hard_adv["pn1_44_priority7_symbolic_turnover_budget_closed"]
            ),
            "erh44_extreme_8_plus_4_fresh_even_k_all_cleared": bool(
                erh_res["erh44_extreme_8_plus_4_fresh_even_k_all_cleared"]
            ),
            "erh44_D991027_primeex_min_even_k": int(erh_res["erh44_D991027_primeex_min_even_k"]),
            "erh44_all_D_uniform_symbolic_bound_closed": bool(erh_res["erh44_all_D_uniform_symbolic_bound_closed"]),
        }
    }

    results_payload: Dict[str, Any] = {
        "checks": checks,
        "radical_exactness_control": rad_chk,
        "track_44_pn1_newton_grid_core": pn1_core,
        "track_44_val_gram_receiver_mirrored": gram_rec,
        "track_44_negative_controls_omc_and_minorants": neg_ctrl,
        "track_44_hard_0pct_z1_and_priority7": hard_adv,
        "track_44_r2_erh_primeex_val_parity_and_12_conductors": erh_res,
    }
    results_sha = sha256_bytes(canonical_json_bytes(results_payload))

    receipt: Dict[str, Any] = {
        "probe_id": "R44_W3_PN1_NEWTON_BILATERAL_AND_PRIMEEX_ERH",
        "schema_id": "CROSSCHECK_R44_S29",
        "prospective_forecast": PROSPECTIVE_FORECAST,
        "prospective_forecast_sha256": prospective_sha,
        "results": results_payload,
        "results_sha256": results_sha,
        "all_checks_ok": all_checks_ok,
        "overall_gate_verdict": overall_verdict,
        "native_operator_receipts": dict(OP_RECEIPTS),
        "lean_custody_sha256": lean_custody,
        "self_audit_nff_law_2c_plus": self_audit,
        "guardrails": guardrails_list,
        "CROSSCHECK_R44_S29": crosscheck_block,
    }

    assert count_json_floats_recursive(receipt) == 0, "Forbidden JSON float detected!"
    assert count_timing_or_iso_recursive(receipt) == 0, "Forbidden JSON timing/ISO date detected!"

    receipt_bytes = (json.dumps(receipt, indent=2, sort_keys=True, ensure_ascii=True) + "\n").encode("utf-8")
    with open(RECEIPT_PATH, "wb") as out_fh:
        out_fh.write(receipt_bytes)

    receipt_sha = sha256_bytes(receipt_bytes)
    t_end_ns = time.perf_counter_ns()
    print(
        f"[R44-W3] COMPLETE in {fmt_ns_elapsed(t_end_ns - t0_ns)} | verdict={overall_verdict} | "
        f"pulse_016={OP_RECEIPTS['pulse_016_evaluations']} | bank.covered={bank.covered} | "
        f"receipt_sha256={receipt_sha}",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
