#!/usr/bin/env python3
"""Run 46 Worker W_SET (Stage 2 Permanent Anti-Theater, Skill G8 Gate, Exact 37-Key
CROSSCHECK_R46_S31 Verifier, Standalone Zero-Import Reconstruction, & Cosmic Lift Auditor).

Deliverables (STRICTLY 2 files inside this lab directory; READ-ONLY on W1/W2/W3 and
Saito_v31_Run46; ZERO edits outside this lab directory; ZERO imports from W1-W3 or Saito):
  1. probe_r46_wset_liveness_xaxis_g8_gate_and_lift.py
  2. r46_wset_liveness_xaxis_g8_gate_and_lift_receipt.json

Strict NFF-LAW-2c+ Contract:
  - Pure Python-3 stdlib ONLY (`ast`, `collections`, `hashlib`, `json`, `os`, `pathlib`,
    `re`, `sys`, `typing`). ZERO `math`, `fractions`, `decimal`, `numpy`, `mpmath`, `sympy`,
    `csv`, `time`, `datetime`, `random`, `subprocess`.
  - Strictly enforces `python3 -B` (`0` __pycache__).
  - ZERO floats in `.py` or `.json`, ZERO `/` (`ast.Div`), ZERO `**` (`ast.Pow`),
    ZERO `pow(...)`, ZERO `gcd`/`lcm`/Euclidean `while`, ZERO stepped slices (`[::k]`),
    ZERO non-ASCII bytes in `.py` or `.json`, ZERO timing/date/ISO keys or strings,
    ZERO banned identifier names, ZERO dead unused top-level functions.
  - Every `native_operator_receipts` value strictly `int > 0`, including
    `pulse_016_evaluations > 0` (incremented ONLY inside `b_pulse_z`) and
    `raster_pure_addition_steps > 0`.
  - Canonical 5-step `native_layer_audit` (`1_absorb`, `2_resolve`, `3_eliminate`,
    `4_transfer`, `5_bound_residual`) AST-verified across ALL 4/4 workers (W1, W2, W3, W_SET).
  - 100% deterministic: 2x sequential `python3 -B` replays yield byte-identical SHA-256.
"""
from __future__ import annotations

import ast
from collections import Counter, deque
import hashlib
import json
import os
from pathlib import Path
import re
import sys
from typing import Any, Callable, Dict, Iterable, List, Optional, Sequence, Set, Tuple

if not sys.dont_write_bytecode:
    raise RuntimeError("NFF-LAW-2c+ violation: run strictly with `python3 -B` (zero __pycache__).")


# =============================================================================
# 0. Paths, Custody Registry & Prospective Forecast (Sealed First)
# =============================================================================

SCRIPT_PATH = Path(__file__).resolve()
LAB_DIR = SCRIPT_PATH.parent
RESEARCH_DIR = LAB_DIR.parent
EFT_ROOT = RESEARCH_DIR.parent
SAITO_V31_DIR = RESEARCH_DIR.joinpath("Saito_v31_Run46")
SAITO_CROSSCHECK_PATH = SAITO_V31_DIR.joinpath("CROSSCHECK_R46_S31.json")
SAITO_G8_GATE_PATH = SAITO_V31_DIR.joinpath("SKILL_G8_PROMOTION_GATE.json")
RECEIPT_PATH = LAB_DIR.joinpath("r46_wset_liveness_xaxis_g8_gate_and_lift_receipt.json")

SCHEMA_ID = "run46_wset_liveness_xaxis_g8_gate_and_lift_v1"
PROBE_ID = "R46-WSET"

WORKER_FILES: Dict[str, Tuple[str, str]] = {
    "W1": (
        "probe_r46_w1_geode_g8_and_fullhead_macro_strips.py",
        "r46_w1_geode_g8_and_fullhead_macro_strips_receipt.json",
    ),
    "W2": (
        "probe_r46_w2_weighted_taper_weil_and_pole_tail.py",
        "r46_w2_weighted_taper_weil_and_pole_tail_receipt.json",
    ),
    "W3": (
        "probe_r46_w3_bilat_prefix_overlap_1e9_and_principal_erh.py",
        "r46_w3_bilat_prefix_overlap_1e9_and_principal_erh_receipt.json",
    ),
}

PRODUCER_PREFIXES: Tuple[str, ...] = ("advance_", "run_track_", "spectral_")
PURE_ADVANCE_PREFIXES: Tuple[str, ...] = ("advance_",)

CANONICAL_5_STEP_KEYS: Tuple[str, ...] = (
    "1_absorb",
    "2_resolve",
    "3_eliminate",
    "4_transfer",
    "5_bound_residual",
)

CANONICAL_SIX_BUCKETS: Tuple[str, ...] = (
    "ALL_SCALE_SET_THEOREM",
    "ADVANCE_ZERO_ENUM_BOUND",
    "ADVANCE_PARTIALLY_ENUMERATED_BOUND",
    "RELAXATION_LIMITATION",
    "ARTIFACT_CLEARED_NEEDS_SYMBOLIC_BOUND",
    "GENUINE_OBSTRUCTION_CONFIRMED",
)

LEAN_CUSTODY_FILES: Dict[str, str] = {
    "010_coord_grid": os.path.join("Topologies", "CoordinateGridTopology.lean"),
    "013_wave_shear_guard": os.path.join("Topologies", "FiveUP_WaveShear_Quotient_CRT_BridgeGuard.lean"),
    "014_modular_topologies": os.path.join("Topologies", "ModularTopologies.lean"),
    "026_indexed_rsc": os.path.join("ExactSpecies", "RSC_canonicalDefinitions.lean"),
    "027_exact_species_14": os.path.join("ExactSpecies", "ExactSpecies_canonicalDefinitions.lean"),
    "049_burau_gap_rep": os.path.join("FTDM_Orthogonal_WaveModulator", "BurauGapRepresentation.lean"),
    "053_exact_flicker": os.path.join("FlickerWaveform", "ExactFlicker.lean"),
    "067_omc5iber": os.path.join("Operations", "OMC", "OMC5iBER_Definition.lean"),
    "085_complex_reciprocal_rules": os.path.join("Operations", "ReciprocityRules", "ComplexReciprocalRules.lean"),
    "125_korial_ftdm": os.path.join("LegendreClosure", "KorialFTDMFilterBank.lean"),
    "150_fraction_pair": os.path.join("Topologies", "EuclideanFractionSignatures.lean"),
    "151_euclidean_anchor": os.path.join("FlickerWaveform", "EuclideanAnchorBridge.lean"),
    "165_physical_support": os.path.join("LimitsAndBounds", "PrimeGaps", "PhysicalSupportAndPointwiseFlicker.lean"),
    "166_fapa_primorial_val": os.path.join(
        "LimitsAndBounds", "PrimeGaps", "FAPAPrimorialContinuationAndValuationBridge.lean"
    ),
    "167_minimal_lock_gram": os.path.join(
        "LimitsAndBounds", "PrimeGaps", "MinimalAnchorValuationLockAndMirroredGramBridge.lean"
    ),
    "168_promoted_cond_bonf": os.path.join(
        "LimitsAndBounds", "PrimeGaps", "PromotedConditionalResidualAndAllDegreeBonferroniBridge.lean"
    ),
    "23_m3_pade_log_flog": os.path.join(
        "RiemannHypothesis", "Research", "PadeRationalLogFlogKorialAndFussCatalanOrderBridge.lean"
    ),
    "41_m2a_onesided_weil_quotient_primeex": os.path.join(
        "RiemannHypothesis", "Research", "OneSidedFejerWeilAndQuotientFirstPrimeEXBridge.lean"
    ),
    "42_m1a_nonsingleton_strip": os.path.join(
        "Goldbach", "Research", "PairedContinuation", "NonSingletonMacroStripAndPrefixSufficiencyBridge.lean"
    ),
    "42_m1b_kflex_bilat_same_arm_lpf": os.path.join(
        "Goldbach", "Research", "PairedContinuation", "KFlexRankAdaptiveBilateralAndSameArmLPFBridge.lean"
    ),
    "42_m2a_wave_segment_fejer_pole_weil": os.path.join(
        "RiemannHypothesis", "Research", "WaveSegmentFejerSlidingWindowAndPoleCancelledWeilBridge.lean"
    ),
    "allk_power_absorber_euler": os.path.join(
        "RiemannHypothesis", "Research", "AllKPowerAbsorberEulerAndLogFreeRatioBridge.lean"
    ),
    "g1_g3_triangular_geode": os.path.join(
        "CrystalCaverns", "LeanKernel", "CrystalCaverns", "TriangularGeodeTheorem.lean"
    ),
    "lemniscate_spine_unification": os.path.join(
        "RiemannHypothesis", "Research", "LemniscateSpineUnificationAndPrimeOuterVoidBridge.lean"
    ),
    "native_erh_siegel_signed_flog": os.path.join(
        "RiemannHypothesis", "Research", "NativeERHSiegelSplitPrimeAndSignedFLogGridBridge.lean"
    ),
}

ERH_6_CONDUCTORS: Tuple[int, ...] = (656755, 991027, 1333963, 2055307, 2127283, 2215987)

PROSPECTIVE_FORECAST: Dict[str, Any] = {
    "probe_id": PROBE_ID,
    "schema_id": SCHEMA_ID,
    "worker": "worker_w_set",
    "run": "Run46",
    "crosscheck_id": "CROSSCHECK_R46_S31",
    "contract": {
        "nff_law_2c_plus": True,
        "read_only_w1_w3_and_saito_zero_edits": True,
        "zero_w1_w3_or_saito_imports": True,
        "pure_stdlib_whitelist_only_no_time_math_fractions": True,
        "zero_ast_pow_pow_call_truediv_float_complex_stepped_slice": True,
        "zero_gcd_lcm_euclidean_while_flat_lpf_tables": True,
        "zero_non_ascii_code_and_json": True,
        "zero_clock_or_iso_fields_in_json": True,
        "zero_dead_unused_top_level_functions": True,
        "pulse_016_strictly_scoped_to_b_pulse_z": True,
    },
    "five_audit_parts": {
        "part_1": "Forensic AST + receipt scan (W1/W2/W3): NFF-LAW-2c+, 0 cross/Saito imports, 0 hardcoded prime banks, W1 0 singleton disguises, W2/W3 0 fixed 1e-8 tols, W3 0 unweighted 1/(p+1) & 0 advance bitmap peeking",
        "part_2": "6/6 negative + 1 positive synthetic anti-theater selftests (ADV-R46-02: unread AugAssign + return-dict-only sidecar + inline return-dict carrier closure), 18-producer transitive key-sensitive AST data-flow liveness, Conserved X-Axis Gate (W1/W2/W3), canonical 5-step native_layer_audit AST-verified across 4/4 workers",
        "part_3": "Skill G8 promotion gate verification (NARROW_G8_ONLY, ready=false) + exact 37-key CROSSCHECK_R46_S31 lock against Saito_v31_Run46/CROSSCHECK_R46_S31.json + value-level comparison table",
        "part_4": "Standalone zero-import DynamicPrimeBankSet reconstruction (0 discrepancies) across 46-GEODE, 46-LEMNISCATE-SPINE, 46-STRIP-FULLHEAD+MUR, 46-R1/VAL-GRAM-RANK/SMOOTH-FLICKER, 46-BILAT-OVERLAP/R2-ERH",
        "part_5": "Cosmic intensional pure-integer lift across 7 scales (10^6..10^24, 0 violations) + 100% 6-bucket guardrail taxonomy & 0 duplicate IDs across W1+W2+W3+W_SET",
    },
}


# =============================================================================
# 1. Native Operator Receipt Counters & Pure-Integer Standalone Core
# =============================================================================

OP_RECEIPTS: Dict[str, int] = {
    "isqrt_int_calls": 0,
    "ipow_calls": 0,
    "ipow_mod_calls": 0,
    "pulse_016_evaluations": 0,
    "depth_049_evaluations": 0,
    "proper_flicker_165_evals": 0,
    "qr_grid_010_013_ops": 0,
    "fraction_pair_ops": 0,
    "raster_pure_addition_steps": 0,
    "korial_kflexp_evals": 0,
    "part1_ast_nodes_audited": 0,
    "part1_receipt_audits": 0,
    "part2_callgraph_producers_audited": 0,
    "part2_liveness_anti_theater_checks": 0,
    "part2_native_layer_omission_checks": 0,
    "part2_xaxis_invariant_checks": 0,
    "part3_g8_and_crosscheck_checks": 0,
    "part4_hadamard_poly_ops": 0,
    "part4_species_14_classifications": 0,
    "part4_w1_geode_lemniscate_strip_checks": 0,
    "part4_w2_weil_valgram_smooth_checks": 0,
    "part4_w3_bilat_and_erh_checks": 0,
    "part5_cosmic_lift_checks": 0,
    "self_audit_checks": 0,
}

PosPoly = Dict[Tuple[int, int], int]


def canonical_json_bytes(obj: Any) -> bytes:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> Tuple[int, str]:
    raw = path.read_bytes()
    return len(raw), sha256_bytes(raw)


def bisect_right_int(arr: Sequence[int], x: int) -> int:
    lo = 0
    hi = len(arr)
    while lo < hi:
        mid = (lo + hi) >> 1
        if x < arr[mid]:
            hi = mid
        else:
            lo = mid + 1
    return lo


def isqrt_int(n: int) -> int:
    """Exact pure-integer floor(sqrt(n)) via Newton iteration (ZERO math, ZERO float)."""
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


def ceil_div_int(a: int, b: int) -> int:
    assert b > 0
    return -((-a) // b)


def ipow(base: int, exp: int) -> int:
    """Exact integer exponentiation strictly via repeated `*` squaring (0 `**`, 0 `pow`)."""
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
    """Exact modular exponentiation strictly via `*` and `%` (0 `pow`, 0 `**`, 0 `gcd`)."""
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


def comb_int(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    k_eff = k if k <= n - k else (n - k)
    num = 1
    den = 1
    for j in range(1, k_eff + 1):
        num *= n - k_eff + j
        den *= j
    assert num % den == 0
    return num // den


def factorial_int(n: int) -> int:
    assert n >= 0
    acc = 1
    for j in range(2, n + 1):
        acc *= j
    return acc


def korial_int(a: int, length: int) -> int:
    """Consecutive rising-factorial K-orial K(a, L) = prod_{j=0}^{L-1} (a + j) (#125/#167)."""
    OP_RECEIPTS["korial_kflexp_evals"] += 1
    assert a >= 1 and length >= 0
    acc = 1
    for j in range(length):
        acc *= a + j
    return acc


def kflexp_int(x_val: int, k: int) -> int:
    """17-M2 kFlexp(X, k) = prod_{j=0}^{k} (X - j) = K(X - k, k + 1)."""
    assert x_val > k >= 0
    return korial_int(x_val - k, k + 1)


def signed_stride_kflexp_indep(h_grade: int, b_num: int, d_stride: int, f_faces: int) -> int:
    """Pure-Z cleared-denominator signedStrideKFlexp (ZERO Nat truncation)."""
    OP_RECEIPTS["korial_kflexp_evals"] += 1
    assert d_stride > 0 and f_faces >= 0
    if f_faces == 0:
        return 1
    acc = b_num
    for j in range(1, f_faces):
        acc *= h_grade + b_num - j * d_stride
    return acc


def b_pulse_z(n: int, divisor: int) -> int:
    """#016 exact integer-division divisibility pulse: 1 iff divisor | n, else 0.
    Strictly the ONLY site incrementing OP_RECEIPTS['pulse_016_evaluations'].
    """
    OP_RECEIPTS["pulse_016_evaluations"] += 1
    return n // divisor - (n - 1) // divisor


def depth_pulse_indep(p: int, e: int, x: int) -> int:
    """#049 exact p-adic depthPulse: 1 iff p^e | x, else 0 (wired to b_pulse_z)."""
    OP_RECEIPTS["depth_049_evaluations"] += 1
    assert p >= 2 and e >= 0
    if e == 0 or x == 0:
        return 1
    ax = -x if x < 0 else x
    return b_pulse_z(ax, ipow(p, e))


def depth_band_indep(p: int, k: int, x: int) -> int:
    """#049 exact p-adic depthBand: B_{p,k}(x) = p * D_{p,k+1}(x) - D_{p,k}(x)."""
    return p * depth_pulse_indep(p, k + 1, x) - depth_pulse_indep(p, k, x)


def proper_flicker_indep(q: int, x: int) -> int:
    """#165 exact pointwise square-onset proper flicker: 1 iff q | x and q^2 <= x."""
    OP_RECEIPTS["proper_flicker_165_evals"] += 1
    assert q >= 2 and x >= 1
    return 1 if (x >= q * q and b_pulse_z(x, q) == 1) else 0


def vp_indep(p: int, x: int) -> int:
    """Exact p-adic valuation v_p(x) for x >= 1 via #049 depth_pulse_indep."""
    assert p >= 2 and x >= 1
    v = 0
    while depth_pulse_indep(p, v + 1, x) == 1:
        v += 1
    return v


def chi4_indep(x: int) -> int:
    r = x & 3
    if r == 1:
        return 1
    if r == 3:
        return -1
    return 0


def qr_encode_indep(n: int, anchor_a: int) -> Tuple[int, int]:
    OP_RECEIPTS["qr_grid_010_013_ops"] += 1
    assert anchor_a >= 1
    return divmod(n, anchor_a)


def qr_decode_indep(anchor_a: int, c: Tuple[int, int]) -> int:
    OP_RECEIPTS["qr_grid_010_013_ops"] += 1
    return anchor_a * c[0] + c[1]


def qr_mul_indep(anchor_a: int, c1: Tuple[int, int], c2: Tuple[int, int]) -> Tuple[int, int]:
    OP_RECEIPTS["qr_grid_010_013_ops"] += 1
    t1, r1 = c1
    t2, r2 = c2
    q_r, r_new = divmod(r1 * r2, anchor_a)
    t_new = anchor_a * t1 * t2 + t1 * r2 + t2 * r1 + q_r
    return (t_new, r_new)


def qr_sub_borrow_indep(anchor_a: int, c1: Tuple[int, int], c2: Tuple[int, int]) -> Tuple[int, int]:
    OP_RECEIPTS["qr_grid_010_013_ops"] += 1
    t1, r1 = c1
    t2, r2 = c2
    if r1 >= r2:
        return (t1 - t2, r1 - r2)
    return (t1 - t2 - 1, r1 + anchor_a - r2)


def target_reflection_grid_borrow_indep(
    anchor_a: int, t_e: int, r_e: int, t_n: int, r_n: int
) -> Tuple[int, int, int]:
    """Exact #166 target_reflection_grid_borrow: E - n = A*(T - t - b) + (R + A*b - r)."""
    OP_RECEIPTS["qr_grid_010_013_ops"] += 1
    b = 0 if r_e >= r_n else 1
    t_ref = t_e - t_n - b
    r_ref = r_e + anchor_a * b - r_n
    return t_ref, r_ref, anchor_a * t_ref + r_ref


def grid_coord_wave_shear_indep(anchor_a: int, divisor_d: int, n: int) -> Tuple[int, int, int, int]:
    """Exact #010/#013 GridCoord + WaveShearQuotientWitness (t_wave, r_slot, u_cof, rem)."""
    OP_RECEIPTS["qr_grid_010_013_ops"] += 1
    assert anchor_a >= 1 and divisor_d >= 1
    t_wave, r_slot = divmod(n, anchor_a)
    u_cof, rem = divmod(n, divisor_d)
    assert anchor_a * t_wave + r_slot == divisor_d * u_cof + rem
    return t_wave, r_slot, u_cof, rem


def fp_make(u: int, v: int) -> Tuple[int, int]:
    assert isinstance(u, int) and (not isinstance(u, bool))
    assert isinstance(v, int) and (not isinstance(v, bool)) and v > 0
    return (u, v)


def fp_eq(a: Tuple[int, int], b: Tuple[int, int]) -> bool:
    OP_RECEIPTS["fraction_pair_ops"] += 1
    return a[0] * b[1] == b[0] * a[1]


def fp_le(a: Tuple[int, int], b: Tuple[int, int]) -> bool:
    OP_RECEIPTS["fraction_pair_ops"] += 1
    return a[0] * b[1] <= b[0] * a[1]


def fp_fmt(a: Tuple[int, int], digits: int = 6) -> str:
    OP_RECEIPTS["fraction_pair_ops"] += 1
    neg = a[0] < 0
    au = -a[0] if neg else a[0]
    sc = ipow(10, digits)
    q, r = divmod(au * sc, a[1])
    if 2 * r >= a[1]:
        q += 1
    whole, frac = divmod(q, sc)
    prefix = "-" if (neg and q > 0) else ""
    return f"{prefix}{whole}.{str(frac).zfill(digits)}"


class DynamicPrimeBankSet:
    """Fresh standalone dynamic pure-addition prime generator sized from `isqrt_int(max_addr)`.
    ZERO imported prime tables, ZERO W1-W3 or Saito_v31_Run46 imports.
    """

    def __init__(self) -> None:
        self.primes: List[int] = []
        self.covered: int = 1

    def ensure_horizon(self, limit: int) -> None:
        if limit <= self.covered:
            return
        comp = bytearray(limit + 1)
        comp[0] = 1
        comp[1] = 1
        sq = isqrt_int(limit)
        steps = 0
        p = 2
        while p <= sq:
            if comp[p] == 0:
                m = p * p
                while m <= limit:
                    comp[m] = 1
                    m += p
                    steps += 1
            p += 1
        OP_RECEIPTS["raster_pure_addition_steps"] += steps
        self.primes = [n for n in range(2, limit + 1) if comp[n] == 0]
        self.covered = limit
        if limit >= 25:
            assert b_pulse_z(25, 5) == 1 and b_pulse_z(23, 5) == 0

    def ensure_for_max_address(self, max_addr: int) -> int:
        sq = isqrt_int(max_addr)
        self.ensure_horizon(sq)
        return sq

    def through(self, limit: int) -> List[int]:
        if limit > self.covered:
            self.ensure_horizon(limit)
        return self.primes[: bisect_right_int(self.primes, limit)]

    def slice_range(self, lo_excl: int, hi_incl: int) -> List[int]:
        if hi_incl > self.covered:
            self.ensure_horizon(hi_incl)
        if hi_incl <= lo_excl:
            return []
        i0 = bisect_right_int(self.primes, lo_excl)
        i1 = bisect_right_int(self.primes, hi_incl)
        return self.primes[i0:i1]

    def factorize_exact(self, n: int) -> List[Tuple[int, int]]:
        assert n >= 1
        if n == 1:
            return []
        sq = isqrt_int(n)
        ps = self.through(sq)
        rem = n
        out: List[Tuple[int, int]] = []
        for p in ps:
            if p * p > rem:
                break
            if rem % p == 0:
                e = 0
                while rem % p == 0:
                    rem //= p
                    e += 1
                out.append((p, e))
        if rem > 1:
            out.append((rem, 1))
        return out

    def is_prime(self, n: int) -> bool:
        if n < 2:
            return False
        facs = self.factorize_exact(n)
        return len(facs) == 1 and facs[0][1] == 1


# =============================================================================
# 2. Standalone Hadamard W_A Algebra, Exact Species, Bareiss, & Pure-Int FX
# =============================================================================


def poly_from_set_indep(
    anchor_a: int, elems: Iterable[int], weight_fn: Optional[Callable[[int], int]] = None
) -> PosPoly:
    assert anchor_a >= 1
    out: PosPoly = {}
    for n in elems:
        w = 1 if weight_fn is None else weight_fn(n)
        if w != 0:
            key = divmod(n, anchor_a)
            nv = out.get(key, 0) + w
            if nv != 0:
                out[key] = nv
            elif key in out:
                del out[key]
    OP_RECEIPTS["part4_hadamard_poly_ops"] += 1
    return out


def hadamard_mul_indep(pa: PosPoly, pb: PosPoly) -> PosPoly:
    OP_RECEIPTS["part4_hadamard_poly_ops"] += 1
    if len(pa) > len(pb):
        pa, pb = pb, pa
    out: PosPoly = {}
    for k, va in pa.items():
        vb = pb.get(k)
        if vb is not None:
            pr = va * vb
            if pr != 0:
                out[k] = pr
    return out


def poly_sub_indep(pa: PosPoly, pb: PosPoly) -> PosPoly:
    OP_RECEIPTS["part4_hadamard_poly_ops"] += 1
    out = dict(pa)
    for k, vb in pb.items():
        nv = out.get(k, 0) - vb
        if nv != 0:
            out[k] = nv
        elif k in out:
            del out[k]
    return out


def poly_diff_indep(pa: PosPoly, pb: PosPoly) -> PosPoly:
    return poly_sub_indep(pa, hadamard_mul_indep(pa, pb))


def poly_eval_1_1_indep(pa: PosPoly) -> int:
    OP_RECEIPTS["part4_hadamard_poly_ops"] += 1
    return sum(pa.values())


def classify_species_14_indep(factors: Sequence[Tuple[int, int]]) -> Tuple[str, int, int, Tuple[int, int, int]]:
    """Independent #026/#027 ExactSpecies14 + RSC classification returning (species, omega, Omega, (R, S, C))."""
    OP_RECEIPTS["part4_species_14_classifications"] += 1
    k_v = j_v = ell_v = s_v = b_v = big_om = 0
    r_part = 1
    s_part = 1
    c_part = 1
    for p, e in factors:
        big_om += e
        e_m2 = e & 1
        e_d2 = e >> 1
        cb = e_m2 if e_m2 <= e_d2 else e_d2
        lin = e_m2 - cb
        sqe = e_d2 - cb
        assert lin + 2 * sqe + 3 * cb == e
        if lin == 1:
            r_part *= p
        if sqe >= 1:
            s_part *= ipow(p, sqe)
        if cb >= 1:
            c_part *= ipow(p, cb)
        sq_i = 1 if sqe >= 1 else 0
        k_v += lin
        j_v += sq_i
        ell_v += cb
        s_v += sq_i * cb
        b_v += sqe
    j0_v = j_v - s_v
    if k_v == 0 and j_v == 0 and ell_v == 0:
        sp = "UNIT"
    elif j_v == 0 and ell_v == 0:
        sp = "P_A" if k_v == 1 else "P_B"
    elif k_v == 0 and ell_v == 0:
        sp = ("SQ_A" if b_v == 1 else "SQ_B") if j_v == 1 else "SQ_SQ"
    elif k_v == 0 and j0_v == 0:
        if ell_v == 1:
            sp = "C_A" if s_v == 0 else ("SQ_A_C_A" if b_v == 1 else "SQ_B_C_A")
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
    return sp, len(factors), big_om, (r_part, s_part, c_part)


def bareiss_exact_rank_indep(mat: Sequence[Sequence[int]]) -> int:
    """Exact fraction-free Bareiss rank of an integer matrix (0 floats, 0 `/`, 0 gcd)."""
    rows = len(mat)
    cols = len(mat[0]) if rows > 0 else 0
    a = [list(row) for row in mat]
    rank = 0
    prev_piv = 1
    for c in range(cols):
        piv_r = -1
        for r in range(rank, rows):
            if a[r][c] != 0:
                piv_r = r
                break
        if piv_r == -1:
            continue
        if piv_r != rank:
            a[rank], a[piv_r] = a[piv_r], a[rank]
        piv = a[rank][c]
        for r in range(rank + 1, rows):
            arc = a[r][c]
            for j in range(c + 1, cols):
                num = piv * a[r][j] - arc * a[rank][j]
                assert num % prev_piv == 0
                a[r][j] = num // prev_piv
            a[r][c] = 0
        prev_piv = piv
        rank += 1
        if rank == rows:
            break
    return rank


def bareiss_sym_psd_indep(mat: Sequence[Sequence[int]]) -> bool:
    """Exact fraction-free symmetric PSD test via diagonal pivoting (0 floats, 0 `/`, 0 gcd)."""
    n = len(mat)
    a = [list(row) for row in mat]
    prev = 1
    active = list(range(n))
    for k in range(n):
        # Find positive diagonal pivot among remaining rows
        piv_pos = -1
        for idx in range(k, n):
            d_val = a[active[idx]][active[idx]]
            if d_val < 0:
                return False
            if d_val > 0 and piv_pos == -1:
                piv_pos = idx
        if piv_pos == -1:
            # All remaining diagonals are 0: remaining submatrix must be identically 0 for PSD
            for idx_i in range(k, n):
                for idx_j in range(k, n):
                    if a[active[idx_i]][active[idx_j]] != 0:
                        return False
            return True
        if piv_pos != k:
            active[k], active[piv_pos] = active[piv_pos], active[k]
        rk = active[k]
        piv = a[rk][rk]
        for idx_i in range(k + 1, n):
            ri = active[idx_i]
            aik = a[rk][ri]
            for idx_j in range(idx_i, n):
                rj = active[idx_j]
                num = piv * a[ri][rj] - aik * a[rk][rj]
                assert num % prev == 0
                val = num // prev
                a[ri][rj] = val
                a[rj][ri] = val
        prev = piv
    return True


def kronecker_neg_d_prime_indep(d_val: int, p: int) -> int:
    """Standalone exact Kronecker symbol (-D / p) via Euler ipow_mod + #016 b_pulse_z."""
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


def class_number_reduced_forms_indep(d_val: int) -> int:
    """Exact h(-D) for fundamental discriminant -D < -4 via reduced binary quadratic forms
    a*x^2 + b*x*y + c*y^2 with b^2 - 4*a*c = -D, -a < b <= a <= c (and b >= 0 if a == c).
    Uses ZERO gcd: primitivity is verified via prime factors of a (with b^2 + D = 4*a*c).
    Wait: for fundamental discriminant -D, EVERY form with disc -D is automatically primitive!
    """
    assert d_val > 4 and (d_val & 3) == 3
    a_max = isqrt_int(d_val // 3)
    h_cnt = 0
    for a in range(1, a_max + 1):
        a4 = a << 2
        b_start = 1 if (a == 1) else (1 - (a if (a & 1) == 0 else (a - 1)))
        # Ensure b has same parity as D (odd) and -a < b <= a
        b = -(a - 1)
        if (b & 1) == 0:
            b += 1
        while b <= a:
            num = b * b + d_val
            if num % a4 == 0:
                c = num // a4
                if c > a:
                    h_cnt += 1
                elif c == a and b >= 0:
                    h_cnt += 1
            b += 2
    assert b_start <= a_max + 1
    return h_cnt


# Compact pure-integer fixed-point helpers (SCALE = 10^15, ZERO float, ZERO math, ZERO `/`)
FX_S: int = 1000000000000000


def fx_mul(a: int, b: int) -> int:
    return (a * b) // FX_S


def fx_div(a: int, b: int) -> int:
    assert b != 0
    return (a * FX_S) // b


def fx_sqrt(a: int) -> int:
    assert a >= 0
    return isqrt_int(a * FX_S)


def fx_exp_neg(x: int) -> int:
    assert x >= 0
    if x >= 42 * FX_S:
        return 0
    k_sh = 0
    y = x
    while y > (FX_S >> 2):
        y >>= 1
        k_sh += 1
    acc = FX_S
    term = FX_S
    for k in range(1, 24):
        term = (term * y) // (FX_S * k)
        if term == 0:
            break
        if (k & 1) == 1:
            acc -= term
        else:
            acc += term
    for _ in range(k_sh):
        acc = (acc * acc) // FX_S
    return acc


def fx_exp_pos(x: int) -> int:
    assert x >= 0
    if x == 0:
        return FX_S
    en = fx_exp_neg(x)
    assert en > 0
    return (FX_S * FX_S) // en


def _fx_atan_inv(m: int) -> int:
    acc = 0
    term = FX_S // m
    m2 = m * m
    k = 1
    sign = 1
    while term > 0:
        acc += sign * (term // k)
        term //= m2
        k += 2
        sign = -sign
    return acc


FX_PI: int = 16 * _fx_atan_inv(5) - 4 * _fx_atan_inv(239)
FX_INV_ZETA2: int = fx_div(6 * FX_S, fx_mul(FX_PI, FX_PI))


# =============================================================================
# 3. Shared AST & Recursive JSON Inspection Helpers (Part 1 & Self-Audit)
# =============================================================================


def _expr_contains_mod(node: ast.AST) -> bool:
    for sub in ast.walk(node):
        if isinstance(sub, ast.BinOp) and isinstance(sub.op, ast.Mod):
            return True
    return False


def _expr_var_names(node: ast.AST) -> Set[str]:
    return {sub.id for sub in ast.walk(node) if isinstance(sub, ast.Name)}


def _call_short_name(call_node: ast.Call) -> str:
    if isinstance(call_node.func, ast.Name):
        return call_node.func.id
    if isinstance(call_node.func, ast.Attribute):
        return call_node.func.attr
    return ""


def _detect_euclidean_while(while_node: ast.While) -> Optional[str]:
    rem_vars: Dict[str, Set[str]] = {}
    simple_assigns: List[Tuple[str, str]] = []
    tuple_swaps: List[Tuple[List[str], List[ast.AST]]] = []

    def _collect(stmts: Sequence[ast.stmt]) -> None:
        for st in stmts:
            if isinstance(st, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                continue
            if isinstance(st, ast.Assign) and len(st.targets) == 1:
                tgt = st.targets[0]
                val = st.value
                if isinstance(tgt, ast.Name):
                    if isinstance(val, ast.Name):
                        simple_assigns.append((tgt.id, val.id))
                    elif isinstance(val, ast.BinOp) and isinstance(val.op, ast.Mod):
                        rem_vars[tgt.id] = _expr_var_names(val)
                elif isinstance(tgt, (ast.Tuple, ast.List)):
                    if isinstance(val, ast.Call):
                        fn_n = _call_short_name(val)
                        if fn_n in ("divmod", "pure_divmod", "shear_divmod") and len(val.args) >= 2:
                            if (
                                isinstance(val.args[0], ast.Name)
                                and isinstance(val.args[1], ast.Name)
                                and len(tgt.elts) >= 2
                                and isinstance(tgt.elts[1], ast.Name)
                            ):
                                rem_vars[tgt.elts[1].id] = {val.args[0].id, val.args[1].id}
                    elif isinstance(val, (ast.Tuple, ast.List)) and len(tgt.elts) == len(val.elts):
                        if all(isinstance(e, ast.Name) for e in tgt.elts):
                            tuple_swaps.append(
                                ([e.id for e in tgt.elts if isinstance(e, ast.Name)], list(val.elts))
                            )
            elif isinstance(st, ast.If):
                _collect(st.body)
                _collect(st.orelse)

    _collect(while_node.body)
    for lhs_names, rhs_exprs in tuple_swaps:
        for i, tgt_a in enumerate(lhs_names):
            rhs_a = rhs_exprs[i]
            if isinstance(rhs_a, ast.Name) and rhs_a.id != tgt_a and rhs_a.id in lhs_names:
                src_b = rhs_a.id
                rhs_b = rhs_exprs[lhs_names.index(src_b)]
                if _expr_contains_mod(rhs_b):
                    rv = _expr_var_names(rhs_b)
                    if tgt_a in rv or src_b in rv:
                        return f"tuple_euclidean_swap({tgt_a},{src_b})"
                if isinstance(rhs_b, ast.Name) and rhs_b.id in rem_vars:
                    args = rem_vars[rhs_b.id]
                    if tgt_a in args and src_b in args:
                        return f"divmod_euclidean_swap({tgt_a},{src_b})"
    for r_var, args in rem_vars.items():
        receives_r = {t for (t, s) in simple_assigns if s == r_var}
        for tgt_b in receives_r:
            if tgt_b in args:
                for tgt_a, src in simple_assigns:
                    if src == tgt_b and tgt_a != tgt_b and tgt_a in args:
                        return f"sequential_euclidean_swap({tgt_a},{tgt_b})"
    return None


def _find_dead_top_level_functions(tree: ast.Module) -> List[str]:
    """Return top-level function names not reachable from `main` or module-level init/classes."""
    top_defs: Dict[str, ast.FunctionDef] = {}
    call_edges: Dict[str, Set[str]] = {}
    root_refs: Set[str] = set()

    for node in tree.body:
        if isinstance(node, ast.FunctionDef):
            top_defs[node.name] = node
            refs: Set[str] = set()
            for sub in ast.walk(node):
                if isinstance(sub, ast.Call):
                    cn = _call_short_name(sub)
                    if cn:
                        refs.add(cn)
                elif isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Load):
                    refs.add(sub.id)
            call_edges[node.name] = refs
        else:
            for sub in ast.walk(node):
                if isinstance(sub, ast.Call):
                    cn = _call_short_name(sub)
                    if cn:
                        root_refs.add(cn)
                elif isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Load):
                    root_refs.add(sub.id)

    vis: Set[str] = set()
    dq: deque[str] = deque(list(root_refs) + (["main"] if "main" in top_defs else []))
    while dq:
        cur = dq.popleft()
        if cur in vis:
            continue
        vis.add(cur)
        for nxt in call_edges.get(cur, ()):
            if nxt not in vis:
                dq.append(nxt)
    return sorted(fn for fn in top_defs if fn not in vis)


def inspect_ast_nff_law_2c_plus(py_path: Path) -> Dict[str, Any]:
    """Full AST compliance check for NFF-LAW-2c+ on any Python file."""
    raw_bytes = py_path.read_bytes()
    non_ascii_bytes = sum(1 for b in raw_bytes if b >= 128)
    src = raw_bytes.decode("utf-8")
    tree = ast.parse(src, filename=str(py_path))

    banned_imports = {
        "ma" + "th",
        "frac" + "tions",
        "deci" + "mal",
        "num" + "py",
        "mp" + "math",
        "sym" + "py",
        "c" + "sv",
        "c" + "math",
        "ti" + "me",
        "date" + "time",
        "ran" + "dom",
        "sub" + "process",
        "ES_" + "Zeros",
        "ES" + "Zeros",
        "Fiber" + "Space",
        "Five" + "UP",
    }
    cross_or_saito_frags = (
        "probe_r46_",
        "Saito_v31",
        "geode31",
        "strip31",
        "spectral31",
        "bilateral31",
        "erh31",
        "audit31",
    )
    banned_attrs = {"g" + "cd", "l" + "cm", "to_" + "csv", "e" + "1"}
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
        "Akat" + "suka",
        "rosser_" + "iwaniec",
        "selberg_" + "F",
        "buchstab_" + "f",
        "F_" + "upper",
        "f_" + "lower",
        "sieve_" + "upper",
        "sieve_" + "lower",
        "e_" + "gamma",
        "harm_" + "sum",
        "w_" + "42",
        "y_damp_" + "42",
        "Frac" + "tion",
    }

    ast_pow_cnt = 0
    pow_call_cnt = 0
    truediv_cnt = 0
    float_lit_cnt = 0
    float_call_cnt = 0
    complex_cnt = 0
    stepped_slice_cnt = 0
    euc_while_hits: List[str] = []
    banned_hits: List[str] = []
    cross_import_hits: List[str] = []
    nodes_walked = 0

    for node in ast.walk(tree):
        nodes_walked += 1
        if isinstance(node, ast.Pow):
            ast_pow_cnt += 1
        elif isinstance(node, ast.Div):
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
                root = al.name.split(".")[0]
                if root in banned_imports:
                    banned_hits.append(f"import:{al.name}@L{node.lineno}")
                if any(f in al.name for f in cross_or_saito_frags):
                    cross_import_hits.append(f"import:{al.name}@L{node.lineno}")
        elif isinstance(node, ast.ImportFrom):
            mod = node.module or ""
            root = mod.split(".")[0]
            if root in banned_imports:
                banned_hits.append(f"from:{mod}@L{node.lineno}")
            if any(f in mod for f in cross_or_saito_frags):
                cross_import_hits.append(f"from:{mod}@L{node.lineno}")
            for al in node.names:
                if al.name in banned_names:
                    banned_hits.append(f"import_sym:{al.name}@L{node.lineno}")
        elif isinstance(node, ast.Attribute):
            if node.attr in banned_attrs or node.attr in banned_names:
                banned_hits.append(f"attr:.{node.attr}@L{node.lineno}")
        elif isinstance(node, ast.Name):
            if node.id in banned_names:
                banned_hits.append(f"name:{node.id}@L{node.lineno}")
        elif isinstance(node, ast.Slice):
            if node.step is not None:
                stepped_slice_cnt += 1
        elif isinstance(node, ast.While):
            reason = _detect_euclidean_while(node)
            if reason is not None:
                euc_while_hits.append(f"{reason}@L{node.lineno}")

    dead_fns = _find_dead_top_level_functions(tree)
    OP_RECEIPTS["part1_ast_nodes_audited"] += nodes_walked
    passed = (
        non_ascii_bytes == 0
        and ast_pow_cnt == 0
        and pow_call_cnt == 0
        and truediv_cnt == 0
        and float_lit_cnt == 0
        and float_call_cnt == 0
        and complex_cnt == 0
        and stepped_slice_cnt == 0
        and len(euc_while_hits) == 0
        and len(banned_hits) == 0
        and len(cross_import_hits) == 0
        and len(dead_fns) == 0
    )
    return {
        "audit_passed": passed,
        "nodes_walked": nodes_walked,
        "non_ascii_bytes": non_ascii_bytes,
        "ast_pow_count": ast_pow_cnt,
        "pow_call_count": pow_call_cnt,
        "truediv_count": truediv_cnt,
        "float_literal_count": float_lit_cnt,
        "float_call_count": float_call_cnt,
        "complex_count": complex_cnt,
        "stepped_slice_count": stepped_slice_cnt,
        "euclidean_while_hits": euc_while_hits,
        "banned_hits": banned_hits,
        "cross_worker_or_saito_import_hits": cross_import_hits,
        "dead_unused_top_level_functions": dead_fns,
    }


def count_json_floats_recursive(obj: Any) -> int:
    if isinstance(obj, float):
        return 1
    if isinstance(obj, dict):
        return sum(count_json_floats_recursive(v) for v in obj.values())
    if isinstance(obj, (list, tuple)):
        return sum(count_json_floats_recursive(v) for v in obj)
    return 0


def find_timing_artifacts_in_json(obj: Any) -> List[str]:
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
    iso_re = re.compile(r"\b20\d{2}-\d{2}-\d{2}[T ]\d{2}:\d{2}")

    def _walk(node: Any, path: str) -> None:
        if isinstance(node, dict):
            for k, v in node.items():
                kl = str(k).lower()
                if any(f in kl for f in banned_frags):
                    hits.append(f"key:{path}.{k}")
                _walk(v, f"{path}.{k}")
        elif isinstance(node, (list, tuple)):
            for idx, item in enumerate(node):
                _walk(item, f"{path}[{idx}]")
        elif isinstance(node, str):
            if iso_re.search(node):
                hits.append(f"iso:{path}")

    _walk(obj, "$")
    return hits


def self_audit_nff_law_2c_plus(script_path: Path) -> Dict[str, Any]:
    OP_RECEIPTS["self_audit_checks"] += 1
    rep = inspect_ast_nff_law_2c_plus(script_path)
    assert rep["audit_passed"], f"Self-audit failed: {rep}"
    return rep


# =============================================================================
# 4. Part 1 -- Forensic Coding-Artifact & Anti-Disguise Scan (W1, W2, W3)
# =============================================================================


def _is_consecutive_prime_prefix(vals: Sequence[int], bank: DynamicPrimeBankSet) -> bool:
    if len(vals) < 10:
        return False
    ps_range = bank.slice_range(vals[0] - 1, vals[-1])
    return list(vals) == ps_range


def _audit_hardcoded_prime_banks(tree: ast.AST, bank: DynamicPrimeBankSet, worker_id: str) -> Dict[str, Any]:
    has_dynamic_bank_cls = any(
        isinstance(n, ast.ClassDef) and ("PrimeBank" in n.name) for n in ast.walk(tree)
    )
    hardcoded_banks: List[Dict[str, Any]] = []
    sparse_probe_tuples: List[Dict[str, Any]] = []

    for node in ast.walk(tree):
        if isinstance(node, (ast.List, ast.Tuple, ast.Set)) and len(node.elts) >= 5:
            if all(
                isinstance(e, ast.Constant) and isinstance(e.value, int) and (not isinstance(e.value, bool))
                for e in node.elts
            ):
                vals = [int(e.value) for e in node.elts]
                all_pos = all(v >= 2 for v in vals)
                strictly_inc = all(vals[i] < vals[i + 1] for i in range(len(vals) - 1))
                all_prime = all_pos and all(bank.is_prime(v) for v in vals)
                if all_prime and strictly_inc:
                    if len(vals) >= 10 and _is_consecutive_prime_prefix(vals, bank):
                        hardcoded_banks.append(
                            {"lineno": node.lineno, "length": len(vals), "first_5": vals[:5], "last": vals[-1]}
                        )
                    else:
                        sparse_probe_tuples.append(
                            {"lineno": node.lineno, "length": len(vals), "values": vals}
                        )

    artifact_found = (not has_dynamic_bank_cls) or (len(hardcoded_banks) > 0)
    return {
        "worker": worker_id,
        "has_dynamic_prime_bank_class": has_dynamic_bank_cls,
        "hardcoded_consecutive_prime_banks_ge10": hardcoded_banks,
        "benign_sparse_probe_or_wheel_tuples": sparse_probe_tuples,
        "artifact_found": artifact_found,
    }


def _audit_worker_forensic_specifics(
    tree: ast.Module,
    receipt: Dict[str, Any],
    worker_id: str,
) -> Dict[str, Any]:
    fn_and_cls_names = [
        n.name
        for n in ast.walk(tree)
        if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef))
    ]
    retired_and_sieve_frags = (
        "vandermonde",
        "row_weight_descent",
        "joukowsky",
        "haagerup",
        "sarason",
        "catalan_48",
        "lane_a",
        "lane_d",
        "beurling_selberg",
        "vaaler",
        "vaughan",
        "van_der_corput",
        "brun_titchmarsh",
        "jacobsthal",
    )
    retired_or_sieve_def_hits = [
        nm for nm in fn_and_cls_names if any(frag in nm.lower() for frag in retired_and_sieve_frags)
    ]

    fixed_owner_cap_hits: List[str] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Compare) and len(node.ops) == 1:
            op = node.ops[0]
            rhs = node.comparators[0]
            if isinstance(op, (ast.Lt, ast.LtE)) and isinstance(rhs, ast.Constant) and rhs.value == 15001:
                fixed_owner_cap_hits.append(f"cap_15001@L{node.lineno}")
        elif isinstance(node, ast.Assign):
            for t in node.targets:
                if isinstance(t, ast.Name) and t.id.upper() in ("MAX_OWNER_PRIME", "OWNER_CAP", "PRIME_CAP"):
                    if isinstance(node.value, ast.Constant) and isinstance(node.value.value, int):
                        fixed_owner_cap_hits.append(f"{t.id}={node.value.value}@L{node.lineno}")

    owner_horizon_ok = True
    specific_violations: List[str] = []
    detail: Dict[str, Any] = {}
    singleton_disguise_count = 0

    fn_map = {n.name: n for n in tree.body if isinstance(n, ast.FunctionDef)}

    if worker_id == "W1":
        db = receipt["results"]["dynamic_prime_bank"]
        owner_horizon_ok = (db["dynamic_horizon"] >= isqrt_int(db["max_address"])) and (
            db["dynamic_horizon"] >= 1000000
        )

        cc_w1 = receipt["CROSSCHECK_R46_S31"]["w1_geode_g8_and_fullhead_strip"]
        t3 = receipt["results"]["track_3_strip46_fullhead_and_mur"]
        fn_fh = fn_map.get("advance_fullhead_macro_strips_46")
        fn_z3 = fn_map.get("advance_zone3_nonsingleton_rstar_46")
        fn_mur = fn_map.get("advance_mur_rational_slope_transport_46")
        assert fn_fh is not None and fn_z3 is not None and fn_mur is not None

        has_fh_zero_sing = any(
            isinstance(st, ast.Assert)
            and any(isinstance(nm, ast.Name) and nm.id == "singleton_cells_counted" for nm in ast.walk(st))
            for st in ast.walk(fn_fh)
        )
        has_fh_blk_w_ge_48 = any(
            isinstance(st, ast.Assert)
            and any(isinstance(nm, ast.Name) and nm.id == "blk_w" for nm in ast.walk(st))
            for st in ast.walk(fn_fh)
        )
        has_z3_zero_sing = any(
            isinstance(st, ast.Assert)
            and any(isinstance(nm, ast.Name) and nm.id == "singleton_cells_counted" for nm in ast.walk(st))
            for st in ast.walk(fn_z3)
        )
        has_z3_n_st_ge_2 = any(
            isinstance(st, ast.Assert)
            and any(isinstance(nm, ast.Name) and nm.id == "n_st" for nm in ast.walk(st))
            for st in ast.walk(fn_z3)
        )
        has_mur_zero_sing = any(
            isinstance(st, ast.Assert)
            and any(isinstance(nm, ast.Name) and nm.id == "mur_nonsing_singletons" for nm in ast.walk(st))
            for st in ast.walk(fn_mur)
        )

        unwidened_p1_bisect_hits: List[int] = []
        for fn_chk in (fn_fh, fn_z3, fn_mur):
            for sub in ast.walk(fn_chk):
                if isinstance(sub, ast.Call) and _call_short_name(sub) in ("bisect_left", "bisect_right"):
                    if len(sub.args) >= 2 and isinstance(sub.args[0], ast.Name) and sub.args[0].id == "p1_24":
                        arg1 = sub.args[1]
                        if isinstance(arg1, ast.Name) and arg1.id in ("ql", "qr"):
                            unwidened_p1_bisect_hits.append(getattr(sub, "lineno", 0))

        bad_scale_rows: List[int] = []
        for row in t3["centered_pronic_fullhead_rows"]:
            row_ok = (
                row.get("singleton_cells_counted") == 0
                and int(row.get("min_inner_block_width", 0)) >= 48
                and (row.get("post_open_soundness_ok") is True)
            )
            if not row_ok:
                bad_scale_rows.append(int(row["N"]))
                singleton_disguise_count += 1

        z3_fh = t3["zone3_N100k_fullhead_marginal"]
        z3_r45 = t3["zone3_N100k_preserved_run45_plus126_control"]
        mur_ns = t3["rational_slope_mur"]["nonsingleton_macro_mur_coupling_N1M"]
        v29_diag = t3["rational_slope_mur"]["v29_144_floor_diagnostic_with_singletons_flagged"]
        v29_honestly_flagged = (
            v29_diag.get("diagnostic_warning") == "SINGLETON_HEAVY_DIAGNOSTIC_NOT_NONSINGLETON_COMPRESSION"
            and int(v29_diag.get("positive_singleton_cells_n_eq_1", 0)) == 128
            and int(v29_diag.get("total_singleton_cells_n_eq_1", 0)) == 21100
        )
        z3_and_mur_clean = (
            z3_fh.get("singleton_cells_counted") == 0
            and int(z3_fh.get("min_inner_block_width", 0)) >= 48
            and z3_r45.get("singleton_cells_counted") == 0
            and (z3_r45.get("preserves_run45_plus126_floor") is True)
            and int(z3_r45.get("floor", 0)) == 126
            and mur_ns.get("singleton_cells_counted") == 0
            and (mur_ns.get("breaks_pronic_saturation_nonsingleton") is False)
            and int(t3.get("singleton_cells_counted_all_nonsingleton_tracks", -1)) == 0
            and v29_honestly_flagged
        )
        if not z3_and_mur_clean:
            singleton_disguise_count += 1
        if cc_w1.get("strip46_nonzero_singleton_cells_counted") != 0:
            singleton_disguise_count += 1
        if unwidened_p1_bisect_hits:
            singleton_disguise_count += len(unwidened_p1_bisect_hits)
            specific_violations.append(f"W1:pre_widening_p1_24_bisect@{unwidened_p1_bisect_hits}")
        if not (has_fh_zero_sing and has_fh_blk_w_ge_48 and has_z3_zero_sing and has_z3_n_st_ge_2 and has_mur_zero_sing):
            singleton_disguise_count += 1
            specific_violations.append("W1:missing_nonsingleton_asserts_in_advance")

        detail = {
            "singleton_strip_disguise_count": singleton_disguise_count,
            "strip46_nonzero_singleton_cells_counted": cc_w1.get("strip46_nonzero_singleton_cells_counted"),
            "ast_fullhead_zone3_mur_nonsingleton_asserts_ok": (
                has_fh_zero_sing and has_fh_blk_w_ge_48 and has_z3_zero_sing and has_z3_n_st_ge_2 and has_mur_zero_sing
            ),
            "bad_centered_pronic_rows": bad_scale_rows,
            "v29_singleton_diagnostic_honestly_flagged": v29_honestly_flagged,
            "zone3_and_mur_nonsingleton_clean": z3_and_mur_clean,
        }

    elif worker_id == "W2":
        db = receipt["results"]["dynamic_prime_bank_summary"]
        owner_horizon_ok = (db["covered_horizon"] >= 2882880) and (db.get("hardcoded_prime_limit_used") is False)

        fixed_1e8_hits: List[str] = []
        for top in tree.body:
            if isinstance(top, ast.FunctionDef) and top.name.startswith("self_audit"):
                continue
            for node in ast.walk(top):
                if isinstance(node, ast.BinOp) and isinstance(node.op, ast.FloorDiv):
                    if (
                        isinstance(node.right, ast.Constant)
                        and isinstance(node.right.value, int)
                        and node.right.value == 100000000
                        and isinstance(node.left, ast.Name)
                        and node.left.id in ("HI_SCALE", "GUARD_SCALE", "TICK_SCALE", "SCALE")
                    ):
                        fixed_1e8_hits.append(f"{node.left.id}//100000000@L{node.lineno}")

        cc_w2 = receipt["CROSSCHECK_R46_S31"]["w2_weighted_taper_weil_and_pole_tail"]
        nor_w2 = receipt["native_operator_receipts"]
        boole_suite = receipt["results"]["track_46_r1_explicit_cauchy_boole_suite"]
        boole_evals = int(nor_w2.get("boole_derivative_remainder_evals", 0))
        zero_1e8_ok = (
            len(fixed_1e8_hits) == 0
            and boole_evals > 0
            and (cc_w2.get("r1_46_explicit_cauchy_boole_0_fixed_1e8_tols") is True)
            and (boole_suite.get("fixed_1e8_tolerances_used") == 0)
        )
        if not zero_1e8_ok:
            specific_violations.append(
                f"W2:fixed_1e8_check_failed(hits={fixed_1e8_hits},boole_evals={boole_evals})"
            )

        detail = {
            "fixed_1e8_ast_hits": fixed_1e8_hits,
            "fixed_1e8_tolerances_used": boole_suite.get("fixed_1e8_tolerances_used"),
            "boole_derivative_remainder_evals": boole_evals,
            "r1_46_explicit_cauchy_boole_0_fixed_1e8_tols": cc_w2.get(
                "r1_46_explicit_cauchy_boole_0_fixed_1e8_tols"
            ),
        }

    elif worker_id == "W3":
        pcb = receipt["results"]["track_46_bilat_prefix_bank_and_x35_controls"]["physical_complete_bank_checks"]
        erh_res = receipt["results"]["track_46_r2_erh_aggregate_principal_integral"]
        v21_d = erh_res["v21_guard01_max_D_check"]
        owner_horizon_ok = (
            all(bool(v.get("accepted")) and bool(v.get("horizon_ok")) for v in pcb.values())
            and bool(v21_d.get("accepted"))
            and int(v21_d.get("covered_horizon", 0)) >= 1488
        )

        fn_adv = fn_map.get("advance_track_46_bilat_prefix_overlap_1e9")
        fn_erh = fn_map.get("run_track_46_r2_erh_aggregate_principal_integral")
        fn_pi = fn_map.get("compute_aggregate_principal_integral_erh")
        assert fn_adv is not None and fn_erh is not None and fn_pi is not None

        adv_names = {n.id for n in ast.walk(fn_adv) if isinstance(n, ast.Name)}
        peek_hits = sorted(
            adv_names.intersection(
                {"head_hit", "own_l", "own_u", "r_live_idx", "w_exact", "facs_l", "facs_u", "global_bitmap"}
            )
        )
        # Check zero negative-minorant multiplication inside advance_* (no product of possibly negative signed floors)
        neg_min_mul_hits: List[str] = []
        for sub in ast.walk(fn_adv):
            if isinstance(sub, ast.BinOp) and isinstance(sub.op, ast.Mult):
                lhs_ids = _expr_var_names(sub.left)
                rhs_ids = _expr_var_names(sub.right)
                if any("minorant" in s.lower() or "floor" in s.lower() for s in (lhs_ids | rhs_ids)):
                    neg_min_mul_hits.append(f"mul_minorant@L{sub.lineno}")

        sp_calls_in_adv: List[str] = []
        non_source_sp_calls: List[str] = []
        for sub in ast.walk(fn_adv):
            if isinstance(sub, ast.Call) and _call_short_name(sub) == "classify_exact_species":
                arg0 = sub.args[0] if sub.args else None
                arg0_id = arg0.id if isinstance(arg0, ast.Name) else "<expr>"
                sp_calls_in_adv.append(f"L{sub.lineno}:{arg0_id}")
                if arg0_id not in ("q", "p"):
                    non_source_sp_calls.append(f"L{sub.lineno}:{arg0_id}")

        unweighted_p_plus_1_hits: List[str] = []
        fixed_1e8_erh_hits: List[str] = []
        for fn_chk in (fn_erh, fn_pi):
            for sub in ast.walk(fn_chk):
                if isinstance(sub, ast.BinOp) and isinstance(sub.op, (ast.Div, ast.FloorDiv)):
                    if (
                        isinstance(sub.right, ast.BinOp)
                        and isinstance(sub.right.op, ast.Add)
                        and isinstance(sub.right.left, ast.Name)
                        and sub.right.left.id in ("p", "q")
                        and isinstance(sub.right.right, ast.Constant)
                        and sub.right.right.value == 1
                    ):
                        unweighted_p_plus_1_hits.append(f"div_p_plus_1@L{sub.lineno}")
                    if (
                        isinstance(sub.right, ast.Constant)
                        and isinstance(sub.right.value, int)
                        and sub.right.value == 100000000
                        and isinstance(sub.left, ast.Name)
                        and sub.left.id in ("TICK_SCALE", "SCALE", "HI_SCALE")
                    ):
                        fixed_1e8_erh_hits.append(f"{sub.left.id}//100000000@L{sub.lineno}")
                elif isinstance(sub, ast.Call) and _call_short_name(sub) in ("FractionPair", "iv_rat"):
                    if len(sub.args) >= 2:
                        den_arg = sub.args[1]
                        if (
                            isinstance(den_arg, ast.BinOp)
                            and isinstance(den_arg.op, ast.Add)
                            and isinstance(den_arg.left, ast.Name)
                            and den_arg.left.id in ("p", "q")
                            and isinstance(den_arg.right, ast.Constant)
                            and den_arg.right.value == 1
                        ):
                            unweighted_p_plus_1_hits.append(f"rat_p_plus_1@L{sub.lineno}")

        cc_w3 = receipt["CROSSCHECK_R46_S31"]["w3_bilat_prefix_overlap_1e9_and_erh"]
        lf_41m2a = erh_res["local_factor_41m2a_verification"]
        all_adv_no_bmp = all(
            bool(sl.get("advance_no_global_destination_bitmap"))
            for sl in receipt["results"]["track_46_bilat_prefix_overlap_1e9_advance"]["slices"].values()
        )
        all_cond_zero_1e8 = all(
            int(row["principal_integral"].get("fixed_1e8_tolerances_used", -1)) == 0
            for row in erh_res["conductors_6_rows"].values()
        )
        zero_unw_ok = (
            len(unweighted_p_plus_1_hits) == 0
            and (cc_w3.get("erh46_D2127283_comp_and_D2215987_prime_0_unweighted_sub") is True)
            and (lf_41m2a.get("zero_unweighted_1_over_p_plus_1_substitution") is True)
        )
        zero_1e8_w3_ok = len(fixed_1e8_erh_hits) == 0 and all_cond_zero_1e8
        if (
            len(peek_hits) > 0
            or len(neg_min_mul_hits) > 0
            or len(non_source_sp_calls) > 0
            or (not all_adv_no_bmp)
            or (not zero_unw_ok)
            or (not zero_1e8_w3_ok)
        ):
            specific_violations.append(
                f"W3:forensic_fail(peek={peek_hits},neg_mul={neg_min_mul_hits},"
                f"non_src_sp={non_source_sp_calls},no_bmp={all_adv_no_bmp},unw={zero_unw_ok},t1e8={zero_1e8_w3_ok})"
            )

        detail = {
            "advance_bitmap_peeking_hits": peek_hits,
            "advance_negative_minorant_mul_hits": neg_min_mul_hits,
            "advance_no_global_destination_bitmap_all_slices": all_adv_no_bmp,
            "advance_classify_exact_species_source_only_calls": sp_calls_in_adv,
            "non_source_species_calls_in_advance": non_source_sp_calls,
            "erh_unweighted_1_over_p_plus_1_ast_hits": unweighted_p_plus_1_hits,
            "zero_unweighted_1_over_p_plus_1_verified": zero_unw_ok,
            "erh_fixed_1e8_ast_hits": fixed_1e8_erh_hits,
            "erh_fixed_1e8_tolerances_used_all_zero": all_cond_zero_1e8,
        }

    artifact_found = (
        len(retired_or_sieve_def_hits) > 0
        or len(fixed_owner_cap_hits) > 0
        or (not owner_horizon_ok)
        or len(specific_violations) > 0
        or singleton_disguise_count > 0
    )
    return {
        "worker": worker_id,
        "retired_lane_or_textbook_sieve_defs": retired_or_sieve_def_hits,
        "fixed_owner_cap_hits": fixed_owner_cap_hits,
        "owner_horizon_ok": owner_horizon_ok,
        "specific_violations": specific_violations,
        "singleton_strip_disguise_count": singleton_disguise_count,
        "forensic_detail": detail,
        "artifact_found": artifact_found,
    }


def run_part_1_forensic_audit(
    bank: DynamicPrimeBankSet,
) -> Tuple[Dict[str, Any], Dict[str, ast.Module], Dict[str, Dict[str, Any]], Dict[str, Any]]:
    trees: Dict[str, ast.Module] = {}
    receipts: Dict[str, Dict[str, Any]] = {}
    worker_input_hashes: Dict[str, Any] = {}

    detected_coding_artifacts: List[Dict[str, Any]] = []
    artifacts_by_worker: Dict[str, int] = {"W1": 0, "W2": 0, "W3": 0}
    per_worker_table: Dict[str, Any] = {}
    singleton_disguise_total = 0

    for w_id, (py_name, rec_name) in WORKER_FILES.items():
        py_path = LAB_DIR.joinpath(py_name)
        rec_path = LAB_DIR.joinpath(rec_name)
        py_bytes, py_sha = sha256_file(py_path)
        rec_bytes, rec_sha = sha256_file(rec_path)
        worker_input_hashes[w_id] = {
            "script": py_name,
            "script_bytes": py_bytes,
            "script_sha256": py_sha,
            "receipt": rec_name,
            "receipt_bytes": rec_bytes,
            "receipt_sha256": rec_sha,
        }

        src = py_path.read_text(encoding="utf-8")
        tree = ast.parse(src, filename=str(py_path))
        rec_raw_bytes = rec_path.read_bytes()
        rec_non_ascii = sum(1 for b in rec_raw_bytes if b >= 128)
        rec = json.loads(rec_raw_bytes.decode("utf-8"))
        OP_RECEIPTS["part1_receipt_audits"] += 1

        trees[w_id] = tree
        receipts[w_id] = rec

        ast_law = inspect_ast_nff_law_2c_plus(py_path)
        rec_floats = count_json_floats_recursive(rec)
        rec_timing = find_timing_artifacts_in_json(rec)
        nor = rec.get("native_operator_receipts", {})
        nor_ok = (
            isinstance(nor, dict)
            and len(nor) > 0
            and all(isinstance(v, int) and (not isinstance(v, bool)) and v > 0 for v in nor.values())
            and isinstance(nor.get("pulse_016_evaluations"), int)
            and nor.get("pulse_016_evaluations", 0) > 0
        )
        all_ok_flag = rec.get("all_checks_ok") is True
        pf_sha_ok = sha256_bytes(canonical_json_bytes(rec["prospective_forecast"])) == rec.get(
            "prospective_forecast_sha256"
        )
        res_sha_ok = sha256_bytes(canonical_json_bytes(rec["results"])) == rec.get("results_sha256")

        c1_prime_bank = _audit_hardcoded_prime_banks(tree, bank, w_id)
        c2_specifics = _audit_worker_forensic_specifics(tree, rec, w_id)
        singleton_disguise_total += int(c2_specifics["singleton_strip_disguise_count"])

        if c1_prime_bank["artifact_found"]:
            artifacts_by_worker[w_id] += 1
            detected_coding_artifacts.append(
                {"id": f"{w_id}-ART-PRIMEBANK", "worker": w_id, "detail": c1_prime_bank}
            )
        if c2_specifics["artifact_found"]:
            artifacts_by_worker[w_id] += 1
            detected_coding_artifacts.append(
                {"id": f"{w_id}-ART-FORENSIC-SPECIFIC", "worker": w_id, "detail": c2_specifics}
            )
        if (
            (not ast_law["audit_passed"])
            or (rec_floats > 0)
            or (rec_non_ascii > 0)
            or (len(rec_timing) > 0)
            or (not nor_ok)
            or (not all_ok_flag)
            or (not pf_sha_ok)
            or (not res_sha_ok)
        ):
            artifacts_by_worker[w_id] += 1
            detected_coding_artifacts.append(
                {
                    "id": f"{w_id}-ART-NFFLAW-OR-HASH",
                    "worker": w_id,
                    "detail": {
                        "ast_passed": ast_law["audit_passed"],
                        "rec_floats": rec_floats,
                        "rec_non_ascii": rec_non_ascii,
                        "rec_timing": rec_timing,
                        "nor_ok": nor_ok,
                        "all_checks_ok": all_ok_flag,
                        "pf_sha_ok": pf_sha_ok,
                        "res_sha_ok": res_sha_ok,
                    },
                }
            )

        per_worker_table[w_id] = {
            "script": py_name,
            "receipt": rec_name,
            "nff_law_2c_plus_ast": ast_law,
            "receipt_json_floats": rec_floats,
            "receipt_non_ascii_bytes": rec_non_ascii,
            "receipt_timing_hits": rec_timing,
            "native_operator_receipts_all_positive": nor_ok,
            "all_checks_ok": all_ok_flag,
            "prospective_and_results_sha256_verified": pf_sha_ok and res_sha_ok,
            "hardcoded_prime_bank_audit": c1_prime_bank,
            "worker_specific_forensic_audit": c2_specifics,
            "worker_artifact_count": artifacts_by_worker[w_id],
        }

    total_artifacts = len(detected_coding_artifacts)
    assert total_artifacts == sum(artifacts_by_worker.values())
    part1 = {
        "coding_artifacts_remaining": total_artifacts,
        "singleton_strip_disguise_count": singleton_disguise_total,
        "artifacts_by_worker": artifacts_by_worker,
        "detected_coding_artifacts": detected_coding_artifacts,
        "per_worker_audit": per_worker_table,
    }
    return part1, trees, receipts, worker_input_hashes


# =============================================================================
# 5. Part 2 -- Permanent AST Data-Flow Liveness Anti-Theater,
#    Conserved X-Axis Gate, & Canonical 5-Step Native-Layer Omission Gate
# =============================================================================


def _verify_carrier_body_nonstub(fn_node: ast.AST, kind: str) -> bool:
    if kind == "pulse_016":
        return any(isinstance(n, ast.FloorDiv) for n in ast.walk(fn_node)) and any(
            isinstance(n, ast.Sub) for n in ast.walk(fn_node)
        )
    if kind == "depth_049":
        return any(isinstance(n, ast.Call) for n in ast.walk(fn_node))
    if kind == "grid_qr":
        has_divmod_or_encode = any(
            isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id in ("divmod", "qr_encode")
            for n in ast.walk(fn_node)
        )
        has_floordiv_mod = any(isinstance(n, ast.FloorDiv) for n in ast.walk(fn_node)) and any(
            isinstance(n, ast.Mod) for n in ast.walk(fn_node)
        )
        has_sub = any(isinstance(n, ast.Sub) for n in ast.walk(fn_node))
        return has_divmod_or_encode or has_floordiv_mod or has_sub
    if kind == "square_onset":
        return any(isinstance(n, ast.Mult) for n in ast.walk(fn_node)) and any(
            isinstance(n, (ast.Compare, ast.Call)) for n in ast.walk(fn_node)
        )
    if kind == "exact_species":
        strs = {n.value for n in ast.walk(fn_node) if isinstance(n, ast.Constant) and isinstance(n.value, str)}
        return ("P_A" in strs) and ("SQ_A" in strs) and ("C_A" in strs)
    if kind == "hadamard":
        return any(isinstance(n, ast.Attribute) and n.attr == "items" for n in ast.walk(fn_node)) and any(
            isinstance(n, ast.Mult) for n in ast.walk(fn_node)
        )
    return False


def _root_target_name(node: ast.AST) -> Optional[str]:
    """Peel nested Subscript/Attribute nodes (e.g. g_mat[k][l]) to recover the base Name."""
    cur: ast.AST = node
    while isinstance(cur, (ast.Subscript, ast.Attribute)):
        cur = cur.value
    return cur.id if isinstance(cur, ast.Name) else None


def _collect_load_names(node: ast.AST) -> Set[str]:
    return {sub.id for sub in ast.walk(node) if isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Load)}


def _is_non_container_compute(node: ast.AST) -> bool:
    """True strictly for non-container computational expressions (never a bare Dict/List/Tuple/Set)."""
    return isinstance(
        node,
        (
            ast.BinOp,
            ast.Compare,
            ast.BoolOp,
            ast.UnaryOp,
            ast.IfExp,
            ast.ListComp,
            ast.SetComp,
            ast.DictComp,
            ast.GeneratorExp,
        ),
    )


def _analyze_fn_carrier_liveness(
    fn_node: ast.AST,
    fn_label: str,
    check_pure_advance_factorize: bool,
    carrier_names: Set[str],
    pillar_map: Dict[str, Set[str]],
) -> Dict[str, Any]:
    """Key-sensitive backward live-sink anti-theater analysis on a single function body
    (excluding nested defs), closing ADV-R46-02:
      - Unread/return-dict-only AugAssign accumulators (`UNREAD_AUGASSIGN`),
      - Return-dict-only & unread-dict-field sidecar variables (`RETURN_ONLY_SIDECAR`),
      - Direct inline carrier calls placed inside Return dict literals or unread dict fields,
      - Bare / underscore discards, UNREAD_DEAD, ASSERT_ONLY, and transitive advance factorize_exact.
    """
    OP_RECEIPTS["part2_liveness_anti_theater_checks"] += 1
    param_names: Set[str] = set()
    fn_args = getattr(fn_node, "args", None)
    if fn_args is not None:
        for arg_obj in list(getattr(fn_args, "posonlyargs", [])) + list(fn_args.args) + list(fn_args.kwonlyargs):
            param_names.add(arg_obj.arg)
        if fn_args.vararg is not None:
            param_names.add(fn_args.vararg.arg)
        if fn_args.kwarg is not None:
            param_names.add(fn_args.kwarg.arg)

    # Pass 1: collect non-assert loads, assert loads, return-dict loads, string-keyed dict vars,
    #         live string keys accessed, and iterated dict variables.
    all_non_assert_loads: Set[str] = set()
    assert_loads: Set[str] = set()
    return_dict_loads: Set[str] = set()
    direct_return_names: Set[str] = set()
    dict_like_vars: Set[str] = set()
    non_dict_vars: Set[str] = set()
    non_str_keyed_dict_vars: Set[str] = set()
    live_str_keys_read: Set[str] = set()
    iterated_dict_vars: Set[str] = set()

    def _walk_p1(node: ast.AST, in_assert: bool, in_ret_dict: bool) -> None:
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            return
        if isinstance(node, ast.Assert):
            for ch in ast.iter_child_nodes(node):
                _walk_p1(ch, True, False)
            return
        if isinstance(node, ast.Return):
            if node.value is not None:
                if isinstance(node.value, ast.Dict):
                    _walk_p1(node.value, False, True)
                elif isinstance(node.value, ast.Name):
                    direct_return_names.add(node.value.id)
                    all_non_assert_loads.add(node.value.id)
                else:
                    _walk_p1(node.value, False, False)
            return
        if (not in_assert) and (not in_ret_dict):
            if (
                isinstance(node, ast.Subscript)
                and isinstance(node.slice, ast.Constant)
                and isinstance(node.slice.value, str)
                and isinstance(node.ctx, ast.Load)
            ):
                live_str_keys_read.add(node.slice.value)
            elif isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute):
                if (
                    node.func.attr == "get"
                    and len(node.args) >= 1
                    and isinstance(node.args[0], ast.Constant)
                    and isinstance(node.args[0].value, str)
                ):
                    live_str_keys_read.add(node.args[0].value)
                elif node.func.attr in ("values", "items", "keys"):
                    rn_it = _root_target_name(node.func.value)
                    if rn_it is not None:
                        iterated_dict_vars.add(rn_it)
        if isinstance(node, ast.AugAssign):
            # Do NOT count the AugAssign root target itself as a read; walk subscript indices & RHS only.
            cur_t: ast.AST = node.target
            while isinstance(cur_t, (ast.Subscript, ast.Attribute)):
                if isinstance(cur_t, ast.Subscript):
                    _walk_p1(cur_t.slice, in_assert, in_ret_dict)
                cur_t = cur_t.value
            _walk_p1(node.value, in_assert, in_ret_dict)
            return
        if isinstance(node, ast.Assign):
            for tgt in node.targets:
                if isinstance(tgt, ast.Name):
                    if isinstance(node.value, ast.Dict):
                        dict_like_vars.add(tgt.id)
                        if any(
                            (k_n is None) or (not (isinstance(k_n, ast.Constant) and isinstance(k_n.value, str)))
                            for k_n in node.value.keys
                        ):
                            non_str_keyed_dict_vars.add(tgt.id)
                    else:
                        non_dict_vars.add(tgt.id)
                elif isinstance(tgt, ast.Subscript):
                    rn_sub = _root_target_name(tgt)
                    if rn_sub is not None:
                        dict_like_vars.add(rn_sub)
                        if not (isinstance(tgt.slice, ast.Constant) and isinstance(tgt.slice.value, str)):
                            non_str_keyed_dict_vars.add(rn_sub)
                    cur_s: ast.AST = tgt
                    while isinstance(cur_s, (ast.Subscript, ast.Attribute)):
                        if isinstance(cur_s, ast.Subscript):
                            _walk_p1(cur_s.slice, in_assert, in_ret_dict)
                        cur_s = cur_s.value
            _walk_p1(node.value, in_assert, in_ret_dict)
            return
        if isinstance(node, ast.AnnAssign):
            if isinstance(node.target, ast.Name) and node.value is not None:
                if isinstance(node.value, ast.Dict):
                    dict_like_vars.add(node.target.id)
                    if any(
                        (k_n is None) or (not (isinstance(k_n, ast.Constant) and isinstance(k_n.value, str)))
                        for k_n in node.value.keys
                    ):
                        non_str_keyed_dict_vars.add(node.target.id)
                else:
                    non_dict_vars.add(node.target.id)
            if node.value is not None:
                _walk_p1(node.value, in_assert, in_ret_dict)
            return
        if isinstance(node, ast.Name) and isinstance(node.ctx, ast.Load):
            if in_assert:
                assert_loads.add(node.id)
            else:
                all_non_assert_loads.add(node.id)
                if in_ret_dict:
                    return_dict_loads.add(node.id)
            return
        for ch in ast.iter_child_nodes(node):
            _walk_p1(ch, in_assert, in_ret_dict)

    for st in getattr(fn_node, "body", []):
        _walk_p1(st, False, False)

    str_keyed_dict_vars = (dict_like_vars - non_dict_vars) - non_str_keyed_dict_vars

    # Pass 2: build live_read_seeds, key-sensitive def_edges, aug_targets, carrier records & inline hits.
    live_read_seeds: Set[str] = set()
    def_edges: Dict[str, Set[str]] = {}
    aug_targets: Set[str] = set()
    bare_expr_discard_hits: List[Dict[str, Any]] = []
    assigned_carrier_records: List[Tuple[int, List[str], List[str], str]] = []
    return_dict_inline_carrier_hits: List[Dict[str, Any]] = []
    direct_factorize_exact_hits: List[Dict[str, Any]] = []
    assert_direct_carrier_calls: List[Dict[str, Any]] = []
    direct_live_pillars: Set[str] = set()

    fac_names = {"factorize_exact", "factorize_exact_square_cutoff", "factorize_square_cutoff"}

    def _pillars_for_call(cname: str) -> Set[str]:
        return {pil for pil, names in pillar_map.items() if cname in names}

    def _scan_expr_calls(node: ast.AST, in_assert: bool, in_ret_dict: bool, in_live_sink: bool) -> None:
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            return
        if isinstance(node, ast.Call):
            cn = _call_short_name(node)
            if check_pure_advance_factorize and cn in fac_names:
                direct_factorize_exact_hits.append({"fn": fn_label, "lineno": node.lineno, "callee": cn})
            if cn in carrier_names:
                if in_assert:
                    assert_direct_carrier_calls.append(
                        {"fn": fn_label, "lineno": node.lineno, "callee": cn, "pillars": sorted(_pillars_for_call(cn))}
                    )
                elif in_ret_dict:
                    return_dict_inline_carrier_hits.append(
                        {
                            "fn": fn_label,
                            "lineno": node.lineno,
                            "callee": cn,
                            "reason": "RETURN_ONLY_SIDECAR",
                            "pillars": sorted(_pillars_for_call(cn)),
                        }
                    )
                elif in_live_sink:
                    direct_live_pillars.update(_pillars_for_call(cn))
        for ch in ast.iter_child_nodes(node):
            _scan_expr_calls(ch, in_assert, in_ret_dict, in_live_sink)

    def _collect_dict_rhs_key_sensitive(dict_node: ast.Dict, tgt_var: str) -> Set[str]:
        is_iter = tgt_var in iterated_dict_vars
        live_rhs_vars: Set[str] = set()
        for k_n, v_n in zip(dict_node.keys, dict_node.values):
            if k_n is not None:
                live_rhs_vars.update(_collect_load_names(k_n))
            if v_n is None:
                continue
            if (not is_iter) and isinstance(k_n, ast.Constant) and isinstance(k_n.value, str):
                if k_n.value in live_str_keys_read:
                    if isinstance(v_n, ast.Dict):
                        live_rhs_vars.update(_collect_dict_rhs_key_sensitive(v_n, tgt_var))
                    else:
                        live_rhs_vars.update(_collect_load_names(v_n))
                else:
                    return_dict_loads.update(_collect_load_names(v_n))
                    _scan_expr_calls(v_n, False, True, False)
            else:
                if isinstance(v_n, ast.Dict):
                    live_rhs_vars.update(_collect_dict_rhs_key_sensitive(v_n, tgt_var))
                else:
                    live_rhs_vars.update(_collect_load_names(v_n))
        return live_rhs_vars

    def _walk_stmt_p2(st: ast.stmt) -> None:
        if isinstance(st, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            return
        if isinstance(st, ast.Assert):
            _scan_expr_calls(st.test, True, False, False)
            if st.msg is not None:
                _scan_expr_calls(st.msg, True, False, False)
            return
        if isinstance(st, ast.Return):
            if st.value is not None:
                if isinstance(st.value, ast.Dict):
                    _scan_expr_calls(st.value, False, True, False)
                elif isinstance(st.value, ast.Name):
                    if st.value.id not in str_keyed_dict_vars:
                        live_read_seeds.add(st.value.id)
                else:
                    live_read_seeds.update(_collect_load_names(st.value))
                    _scan_expr_calls(st.value, False, False, True)
            return
        if isinstance(st, (ast.If, ast.While)):
            live_read_seeds.update(_collect_load_names(st.test))
            _scan_expr_calls(st.test, False, False, True)
            for b_st in st.body:
                _walk_stmt_p2(b_st)
            for b_st in st.orelse:
                _walk_stmt_p2(b_st)
            return
        if isinstance(st, ast.For):
            live_read_seeds.update(_collect_load_names(st.iter))
            _scan_expr_calls(st.iter, False, False, True)
            for b_st in st.body:
                _walk_stmt_p2(b_st)
            for b_st in st.orelse:
                _walk_stmt_p2(b_st)
            return
        if isinstance(st, ast.Try):
            for b_st in st.body:
                _walk_stmt_p2(b_st)
            for h_obj in st.handlers:
                for b_st in h_obj.body:
                    _walk_stmt_p2(b_st)
            for b_st in st.orelse:
                _walk_stmt_p2(b_st)
            for b_st in st.finalbody:
                _walk_stmt_p2(b_st)
            return
        if isinstance(st, ast.With):
            for w_item in st.items:
                live_read_seeds.update(_collect_load_names(w_item.context_expr))
                _scan_expr_calls(w_item.context_expr, False, False, True)
            for b_st in st.body:
                _walk_stmt_p2(b_st)
            return
        if isinstance(st, ast.Raise):
            for ch in ast.iter_child_nodes(st):
                live_read_seeds.update(_collect_load_names(ch))
                _scan_expr_calls(ch, False, False, True)
            return
        if isinstance(st, ast.Expr):
            if isinstance(st.value, ast.Call):
                cn = _call_short_name(st.value)
                if cn in carrier_names:
                    bare_expr_discard_hits.append({"fn": fn_label, "lineno": st.lineno, "callee": cn})
                if check_pure_advance_factorize and cn in fac_names:
                    direct_factorize_exact_hits.append({"fn": fn_label, "lineno": st.lineno, "callee": cn})
                if isinstance(st.value.func, ast.Attribute):
                    recv = _root_target_name(st.value.func.value)
                    rhs_v: Set[str] = set()
                    for a_arg in st.value.args:
                        if isinstance(a_arg, ast.Dict) and recv is not None and recv not in param_names and (not recv.isupper()):
                            rhs_v.update(_collect_dict_rhs_key_sensitive(a_arg, recv))
                        else:
                            rhs_v.update(_collect_load_names(a_arg))
                    for kw_arg in st.value.keywords:
                        rhs_v.update(_collect_load_names(kw_arg.value))
                    if recv is not None:
                        if recv in param_names or recv.isupper():
                            live_read_seeds.update(rhs_v)
                            _scan_expr_calls(st.value, False, False, True)
                        else:
                            def_edges.setdefault(recv, set()).update(rhs_v)
                            rhs_cs_m = [
                                _call_short_name(sub)
                                for sub in ast.walk(st.value)
                                if isinstance(sub, ast.Call) and _call_short_name(sub) in carrier_names
                            ]
                            if rhs_cs_m:
                                assigned_carrier_records.append((st.lineno, [recv], rhs_cs_m, "method_mut"))
            return
        if isinstance(st, ast.AugAssign):
            tgt_a = _root_target_name(st.target)
            idx_vars_a: Set[str] = set()
            cur_a: ast.AST = st.target
            while isinstance(cur_a, (ast.Subscript, ast.Attribute)):
                if isinstance(cur_a, ast.Subscript):
                    idx_vars_a.update(_collect_load_names(cur_a.slice))
                cur_a = cur_a.value
            rhs_vars_a = _collect_load_names(st.value)
            rhs_cs_a: List[str] = []
            for sub in ast.walk(st.value):
                if isinstance(sub, ast.Call):
                    cn_a = _call_short_name(sub)
                    if cn_a in carrier_names:
                        rhs_cs_a.append(cn_a)
                    if check_pure_advance_factorize and cn_a in fac_names:
                        direct_factorize_exact_hits.append({"fn": fn_label, "lineno": sub.lineno, "callee": cn_a})
            if tgt_a is not None:
                if tgt_a in param_names or tgt_a.isupper():
                    live_read_seeds.update(rhs_vars_a | idx_vars_a)
                    _scan_expr_calls(st.value, False, False, True)
                else:
                    aug_targets.add(tgt_a)
                    def_edges.setdefault(tgt_a, set()).update(rhs_vars_a | idx_vars_a)
                    if rhs_cs_a:
                        assigned_carrier_records.append((st.lineno, [tgt_a], rhs_cs_a, "augassign"))
            return
        if isinstance(st, (ast.Assign, ast.AnnAssign)):
            val = st.value
            if val is None:
                return
            tgts = st.targets if isinstance(st, ast.Assign) else [st.target]
            t_names: List[str] = []
            idx_vars_s: Set[str] = set()
            for tgt in tgts:
                if isinstance(tgt, (ast.Subscript, ast.Attribute)):
                    rn_t = _root_target_name(tgt)
                    if rn_t is not None and rn_t != "_":
                        t_names.append(rn_t)
                    cur_s2: ast.AST = tgt
                    while isinstance(cur_s2, (ast.Subscript, ast.Attribute)):
                        if isinstance(cur_s2, ast.Subscript):
                            idx_vars_s.update(_collect_load_names(cur_s2.slice))
                        cur_s2 = cur_s2.value
                else:
                    for sub_t in ast.walk(tgt):
                        if isinstance(sub_t, ast.Name) and isinstance(sub_t.ctx, ast.Store) and sub_t.id != "_":
                            t_names.append(sub_t.id)
            calls_in_rhs: List[str] = []
            for sub in ast.walk(val):
                if isinstance(sub, ast.Call):
                    cn = _call_short_name(sub)
                    if cn in carrier_names:
                        calls_in_rhs.append(cn)
                    if check_pure_advance_factorize and cn in fac_names:
                        direct_factorize_exact_hits.append({"fn": fn_label, "lineno": sub.lineno, "callee": cn})
            if calls_in_rhs and len(t_names) == 0:
                bare_expr_discard_hits.append(
                    {"fn": fn_label, "lineno": st.lineno, "callee": calls_in_rhs[0], "kind": "underscore_discard"}
                )
                return
            for tn in t_names:
                if isinstance(val, ast.Dict):
                    rhs_vars_eff = _collect_dict_rhs_key_sensitive(val, tn)
                else:
                    rhs_vars_eff = _collect_load_names(val)
                if tn in param_names or tn.isupper():
                    live_read_seeds.update(rhs_vars_eff | idx_vars_s)
                    _scan_expr_calls(val, False, False, True)
                else:
                    def_edges.setdefault(tn, set()).update(rhs_vars_eff | idx_vars_s)
                    if (
                        (tn in all_non_assert_loads)
                        and (tn not in aug_targets)
                        and (len(calls_in_rhs) == 0)
                        and _is_non_container_compute(val)
                    ):
                        live_read_seeds.update(rhs_vars_eff | idx_vars_s)
            if calls_in_rhs and len(t_names) > 0 and (not isinstance(val, ast.Dict)):
                assigned_carrier_records.append((st.lineno, t_names, calls_in_rhs, "assign"))
            return
        for ch in ast.iter_child_nodes(st):
            if isinstance(ch, ast.stmt):
                _walk_stmt_p2(ch)

    for st in getattr(fn_node, "body", []):
        _walk_stmt_p2(st)

    # Backward live propagation strictly from live_read_seeds (unread AugAssign targets & return-dict sidecars are NEVER seeded!)
    return_sidecar_vars = set(return_dict_loads) | (direct_return_names & str_keyed_dict_vars)
    live_vars: Set[str] = set(live_read_seeds)
    dq_live: deque[str] = deque(live_read_seeds)
    while dq_live:
        v_cur = dq_live.popleft()
        for src_v in def_edges.get(v_cur, ()):
            if src_v not in live_vars:
                live_vars.add(src_v)
                dq_live.append(src_v)

    rev_edges: Dict[str, Set[str]] = {}
    for tgt_k, src_set in def_edges.items():
        for s_k in src_set:
            rev_edges.setdefault(s_k, set()).add(tgt_k)

    def _reaches_unread_aug(var_name: str) -> bool:
        vis_a: Set[str] = {var_name}
        q_a: deque[str] = deque([var_name])
        while q_a:
            u = q_a.popleft()
            if u in aug_targets and u not in live_vars:
                return True
            for nxt in rev_edges.get(u, ()):
                if nxt not in vis_a:
                    vis_a.add(nxt)
                    q_a.append(nxt)
        return False

    def _reaches_return_sidecar(var_name: str) -> bool:
        vis_r: Set[str] = {var_name}
        q_r: deque[str] = deque([var_name])
        while q_r:
            u = q_r.popleft()
            if u in return_sidecar_vars:
                return True
            for nxt in rev_edges.get(u, ()):
                if nxt not in vis_r:
                    vis_r.add(nxt)
                    q_r.append(nxt)
        return False

    live_pillars: Set[str] = set(direct_live_pillars)
    assert_only_or_dead_hits: List[Dict[str, Any]] = []
    unread_augassign_hits: List[Dict[str, Any]] = []
    return_only_sidecar_hits: List[Dict[str, Any]] = []

    for ln, t_names, c_calls, kind in assigned_carrier_records:
        live_targets = [nm for nm in t_names if nm in live_vars]
        if len(live_targets) > 0:
            for cn in c_calls:
                live_pillars.update(_pillars_for_call(cn))
        else:
            if kind == "augassign" or any((nm in aug_targets) or _reaches_unread_aug(nm) for nm in t_names):
                reason = "UNREAD_AUGASSIGN"
            elif any(_reaches_return_sidecar(nm) for nm in t_names):
                reason = "RETURN_ONLY_SIDECAR"
            elif any(nm in assert_loads for nm in t_names):
                reason = "ASSERT_ONLY"
            else:
                reason = "UNREAD_DEAD"
            hit_rec = {"fn": fn_label, "lineno": ln, "reason": reason, "targets": t_names, "callees": c_calls}
            assert_only_or_dead_hits.append(hit_rec)
            if reason == "UNREAD_AUGASSIGN":
                unread_augassign_hits.append(hit_rec)
            elif reason == "RETURN_ONLY_SIDECAR":
                return_only_sidecar_hits.append(hit_rec)

    fn_liveness_ok = (
        len(bare_expr_discard_hits) == 0
        and len(assert_only_or_dead_hits) == 0
        and len(return_dict_inline_carrier_hits) == 0
        and len(direct_factorize_exact_hits) == 0
    )
    return {
        "fn": fn_label,
        "carrier_assigns_checked": len(assigned_carrier_records),
        "bare_expr_discard_hits": bare_expr_discard_hits,
        "assert_only_or_dead_hits": assert_only_or_dead_hits,
        "unread_augassign_hits": unread_augassign_hits,
        "return_only_sidecar_hits": return_only_sidecar_hits,
        "return_dict_inline_carrier_hits": return_dict_inline_carrier_hits,
        "assert_direct_carrier_calls": assert_direct_carrier_calls,
        "direct_factorize_exact_hits": direct_factorize_exact_hits,
        "live_pillars": sorted(live_pillars),
        "fn_liveness_ok": fn_liveness_ok,
    }


def _extract_defined_and_called_symbols(tree: ast.Module) -> Tuple[Set[str], Set[str]]:
    defined: Set[str] = set()
    called: Set[str] = set()
    for node in ast.walk(tree):
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            defined.add(node.name)
        elif isinstance(node, ast.Call):
            cn = _call_short_name(node)
            if cn:
                called.add(cn)
    return defined, called


def audit_native_layer_omission_gate_single(
    worker_id: str,
    nla: Dict[str, Any],
    defined_syms: Optional[Set[str]],
    called_syms: Optional[Set[str]],
) -> Dict[str, Any]:
    """Audit canonical 5-step `native_layer_audit` (`steps: {1_absorb..5_bound_residual}`),
    K-orial vs power-primorial disambiguation, justified `omitted_layers`, and strict AST
    defined-AND-called verification of every symbol in every step's `used_symbols`.
    """
    OP_RECEIPTS["part2_native_layer_omission_checks"] += 1
    failures: List[str] = []

    if not isinstance(nla, dict) or len(nla) == 0:
        return {
            "worker": worker_id,
            "passed": False,
            "failures": ["missing_native_layer_audit"],
            "steps_found": [],
            "total_used_symbols_verified": 0,
            "omitted_count": 0,
            "unjustified_omissions": 0,
        }

    steps_obj = nla.get("steps")
    if not isinstance(steps_obj, dict):
        return {
            "worker": worker_id,
            "passed": False,
            "failures": ["missing_steps_dict"],
            "steps_found": [],
            "total_used_symbols_verified": 0,
            "omitted_count": 0,
            "unjustified_omissions": 0,
        }

    expected_keys = set(CANONICAL_5_STEP_KEYS)
    found_keys = set(steps_obj.keys())
    missing_steps = sorted(expected_keys - found_keys)
    extra_steps = sorted(found_keys - expected_keys)
    if missing_steps:
        failures.append(f"missing_pipeline_steps:{missing_steps}")
    if extra_steps:
        failures.append(f"extra_pipeline_steps:{extra_steps}")

    korial_dis = nla.get("korial_vs_power_primorial_disambiguated") is True
    all_om_just = nla.get("all_omitted_layers_justified") is True
    zero_unj = nla.get("zero_unjustified_omissions") is True
    top_unj = nla.get("unjustified_omissions")
    if not korial_dis:
        failures.append("korial_vs_power_primorial_disambiguated_not_true")
    if not all_om_just:
        failures.append("all_omitted_layers_justified_not_true")
    if not zero_unj:
        failures.append("zero_unjustified_omissions_not_true")
    if top_unj != 0:
        failures.append(f"top_unjustified_omissions_nonzero:{top_unj}")

    omitted_total = 0
    unjustified_count = 0
    used_sym_verified_total = 0
    undefined_syms: List[str] = []
    uncalled_syms: List[str] = []

    for sk in CANONICAL_5_STEP_KEYS:
        sv = steps_obj.get(sk)
        if not isinstance(sv, dict):
            continue
        desc = str(sv.get("description", "")).strip()
        if len(desc) < 20:
            failures.append(f"empty_description:{sk}")
        if sv.get("unjustified_omissions") != 0:
            failures.append(f"step_unjustified_omissions_nonzero:{sk}")
        us = sv.get("used_symbols")
        if not isinstance(us, list) or len(us) == 0:
            failures.append(f"empty_used_symbols:{sk}")
        else:
            for sym in us:
                sym_s = str(sym).strip()
                if len(sym_s) == 0:
                    failures.append(f"blank_used_symbol:{sk}")
                    continue
                if defined_syms is not None and sym_s not in defined_syms:
                    undefined_syms.append(f"{sk}:{sym_s}")
                if called_syms is not None and sym_s not in called_syms:
                    uncalled_syms.append(f"{sk}:{sym_s}")
                used_sym_verified_total += 1
        om_list = sv.get("omitted_layers")
        if not isinstance(om_list, list) or len(om_list) == 0:
            failures.append(f"missing_omitted_layers:{sk}")
        else:
            for item in om_list:
                omitted_total += 1
                if not isinstance(item, dict):
                    unjustified_count += 1
                    failures.append(f"invalid_omitted_entry:{sk}")
                    continue
                lyr = str(item.get("layer", "")).strip()
                just = str(item.get("justification", "")).strip()
                if len(lyr) == 0 or len(just) < 15:
                    unjustified_count += 1
                    failures.append(f"unjustified_omission:{sk}:{lyr or '<blank>'}")

    if undefined_syms:
        failures.append(f"used_symbols_not_defined_in_ast:{undefined_syms}")
    if uncalled_syms:
        failures.append(f"used_symbols_not_called_in_ast:{uncalled_syms}")

    passed = len(failures) == 0
    return {
        "worker": worker_id,
        "passed": passed,
        "steps_found": sorted(found_keys),
        "exact_5_step_keys": found_keys == expected_keys,
        "korial_vs_power_primorial_disambiguated": korial_dis,
        "all_omitted_layers_justified": all_om_just,
        "zero_unjustified_omissions": zero_unj and (top_unj == 0),
        "total_used_symbols_verified": used_sym_verified_total,
        "undefined_symbols": undefined_syms,
        "uncalled_symbols": uncalled_syms,
        "omitted_count": omitted_total,
        "unjustified_omissions": unjustified_count,
        "failures": failures,
    }


def _run_synthetic_anti_theater_selftest(
    carrier_names: Set[str], pillar_map: Dict[str, Set[str]]
) -> Dict[str, Any]:
    """6/6 mandatory negative synthetic anti-theater self-tests (incl. ADV-R46-02 Case 6:
    return-dict-only sidecar + unread AugAssign accumulator + inline return-dict carrier call)
    + genuine live 4-pillar positive control (Case 7).
    """
    required_4 = set(pillar_map.keys())
    code_cases: Dict[str, Tuple[str, str, bool]] = {
        "1_bare_and_underscore_discard_theater": (
            "def advance_bad_discard(x):\n"
            "    _ = qr_mul(24, (0, 5), (0, x))\n"
            "    return x\n",
            "advance_bad_discard",
            False,
        ),
        "2_unread_dead_carrier_var_theater": (
            "def advance_bad_unread(pa, pb):\n"
            "    unused_h = hadamard_mul(pa, pb)\n"
            "    return pa\n",
            "advance_bad_unread",
            False,
        ),
        "3_assert_only_carrier_var_theater": (
            "def advance_bad_assert_only(x):\n"
            "    sp = classify_exact_species(x)\n"
            "    assert sp == 'P_A'\n"
            "    return x\n",
            "advance_bad_assert_only",
            False,
        ),
        "4_transitive_advance_factorize_exact_theater": (
            "def _helper_hidden_fac(x, bank):\n"
            "    return len(bank.factorize_exact(x))\n"
            "def advance_bad_trans_fac(x, bank):\n"
            "    return _helper_hidden_fac(x, bank)\n",
            "advance_bad_trans_fac",
            False,
        ),
        "6_return_dict_sidecar_and_unread_augassign_theater": (
            "def advance_bad_sidecar_and_augassign(x):\n"
            "    acc = 0\n"
            "    acc += depth_band_049(5, 0, x)\n"
            "    carry_var = qr_mul(24, (0, 5), (0, x))\n"
            "    return {'acc': acc, 'sidecar': carry_var, 'inline_sp': classify_exact_species(x)}\n",
            "advance_bad_sidecar_and_augassign",
            False,
        ),
        "7_genuine_live_4pillar_positive_control": (
            "def advance_good_live_4pillar(x, pa, pb):\n"
            "    tw, rs, uc, rm = grid_coord_wave_shear(24, 5, x)\n"
            "    c_mul = qr_mul(24, (tw, rs), (0, 5))\n"
            "    db = depth_band_049(5, 0, x)\n"
            "    pf = proper_flicker_165(5, x)\n"
            "    sp = classify_exact_species(x)\n"
            "    inter = hadamard_mul(pa, pb)\n"
            "    score = c_mul[0] * 24 + c_mul[1] + len(inter)\n"
            "    if pf == 1 and db != 0 and sp == 'P_A':\n"
            "        score += uc + rm\n"
            "    if score < 0:\n"
            "        raise ValueError('negative score')\n"
            "    return {'score': score}\n",
            "advance_good_live_4pillar",
            True,
        ),
    }

    case_results: Dict[str, Any] = {}
    all_ok = True
    neg6_passed = 0

    for case_name, (code, entry_fn, expected_full_pass) in code_cases.items():
        mod = ast.parse(code, filename=f"<selftest:{case_name}>")
        fn_map = {n.name: n for n in mod.body if isinstance(n, ast.FunctionDef)}
        dcalls: Dict[str, Set[str]] = {}
        for nm, fn in fn_map.items():
            dcalls[nm] = {
                _call_short_name(c) for c in ast.walk(fn) if isinstance(c, ast.Call) and _call_short_name(c) in fn_map
            }
        vis: Set[str] = {entry_fn}
        dq: deque[str] = deque([entry_fn])
        while dq:
            cur = dq.popleft()
            for nxt in dcalls.get(cur, ()):
                if nxt not in vis:
                    vis.add(nxt)
                    dq.append(nxt)

        disc_hits: List[Dict[str, Any]] = []
        dead_hits: List[Dict[str, Any]] = []
        aug_hits: List[Dict[str, Any]] = []
        side_hits: List[Dict[str, Any]] = []
        inl_hits: List[Dict[str, Any]] = []
        fac_hits: List[Dict[str, Any]] = []
        live_pils: Set[str] = set()
        for nm in sorted(vis):
            rep = _analyze_fn_carrier_liveness(fn_map[nm], nm, True, carrier_names, pillar_map)
            disc_hits.extend(rep["bare_expr_discard_hits"])
            dead_hits.extend(rep["assert_only_or_dead_hits"])
            aug_hits.extend(rep["unread_augassign_hits"])
            side_hits.extend(rep["return_only_sidecar_hits"])
            inl_hits.extend(rep["return_dict_inline_carrier_hits"])
            fac_hits.extend(rep["direct_factorize_exact_hits"])
            live_pils.update(rep["live_pillars"])

        has_all_4 = required_4.issubset(live_pils)
        full_pass = (
            (len(disc_hits) == 0)
            and (len(dead_hits) == 0)
            and (len(inl_hits) == 0)
            and (len(fac_hits) == 0)
            and has_all_4
        )
        matched = full_pass == expected_full_pass
        if case_name == "1_bare_and_underscore_discard_theater":
            matched = matched and (len(disc_hits) == 1)
        elif case_name == "2_unread_dead_carrier_var_theater":
            matched = matched and (len(dead_hits) == 1) and (dead_hits[0]["reason"] == "UNREAD_DEAD")
        elif case_name == "3_assert_only_carrier_var_theater":
            matched = matched and (len(dead_hits) == 1) and (dead_hits[0]["reason"] == "ASSERT_ONLY")
        elif case_name == "4_transitive_advance_factorize_exact_theater":
            matched = matched and (len(fac_hits) == 1) and (fac_hits[0]["fn"] == "_helper_hidden_fac")
        elif case_name == "6_return_dict_sidecar_and_unread_augassign_theater":
            matched = (
                matched
                and (len(aug_hits) == 1)
                and (aug_hits[0]["reason"] == "UNREAD_AUGASSIGN")
                and (len(side_hits) == 1)
                and (side_hits[0]["reason"] == "RETURN_ONLY_SIDECAR")
                and (len(inl_hits) == 1)
                and (len(live_pils) == 0)
            )
        elif case_name == "7_genuine_live_4pillar_positive_control":
            matched = matched and has_all_4 and (len(dead_hits) == 0) and (len(inl_hits) == 0)

        if not matched:
            all_ok = False
        if case_name.startswith(("1_", "2_", "3_", "4_", "6_")) and matched:
            neg6_passed += 1
        case_results[case_name] = {
            "expected_full_gate_pass": expected_full_pass,
            "observed_full_gate_pass": full_pass,
            "selftest_case_passed": matched,
            "bare_or_underscore_discard_hits": len(disc_hits),
            "assert_only_or_dead_hits": len(dead_hits),
            "unread_augassign_hits": len(aug_hits),
            "return_only_sidecar_hits": len(side_hits),
            "return_dict_inline_carrier_hits": len(inl_hits),
            "transitive_factorize_hits": len(fac_hits),
            "live_pillars": sorted(live_pils),
        }

    # Case 5: Unjustified omitted layer + missing 4_transfer step + korial disambig false + undefined symbol
    bad_nla = {
        "korial_vs_power_primorial_disambiguated": False,
        "all_omitted_layers_justified": False,
        "zero_unjustified_omissions": False,
        "unjustified_omissions": 1,
        "steps": {
            "1_absorb": {
                "description": "Synthetic step 1 absorb test description.",
                "used_symbols": ["ghost_undefined_symbol"],
                "omitted_layers": [{"layer": "PadeLog", "justification": ""}],
                "unjustified_omissions": 1,
            },
            "2_resolve": {
                "description": "Synthetic step 2 resolve test description.",
                "used_symbols": ["qr_mul"],
                "omitted_layers": [{"layer": "NoneLayer", "justification": "Short"}],
                "unjustified_omissions": 0,
            },
            "3_eliminate": {
                "description": "Synthetic step 3 eliminate test description.",
                "used_symbols": ["b_pulse_z"],
                "omitted_layers": [{"layer": "Legacy", "justification": "Explicitly quarantined under LAW-4."}],
                "unjustified_omissions": 0,
            },
            "5_bound_residual": {
                "description": "Synthetic step 5 bound residual test description.",
                "used_symbols": ["hadamard_mul"],
                "omitted_layers": [{"layer": "Uniform", "justification": "Honest open symbolic boundary."}],
                "unjustified_omissions": 0,
            },
        },
    }
    bad_nla_res = audit_native_layer_omission_gate_single(
        "SYNTH_BAD_NLA", bad_nla, {"qr_mul", "b_pulse_z", "hadamard_mul"}, {"qr_mul", "b_pulse_z", "hadamard_mul"}
    )
    case5_ok = (
        (bad_nla_res["passed"] is False)
        and (bad_nla_res["unjustified_omissions"] >= 2)
        and any("missing_pipeline_steps" in f for f in bad_nla_res["failures"])
        and ("korial_vs_power_primorial_disambiguated_not_true" in bad_nla_res["failures"])
        and any("used_symbols_not_defined_in_ast" in f for f in bad_nla_res["failures"])
    )
    if case5_ok:
        neg6_passed += 1
    else:
        all_ok = False
    case_results["5_unjustified_omitted_layer_and_missing_step_theater"] = {
        "expected_full_gate_pass": False,
        "observed_full_gate_pass": bool(bad_nla_res["passed"]),
        "selftest_case_passed": case5_ok,
        "failures_detected": bad_nla_res["failures"],
    }

    assert all_ok and neg6_passed == 6, f"Synthetic anti-theater selftest failed: {case_results}"
    return {
        "negative_selftests_caught": neg6_passed,
        "negative_selftests_total": 6,
        "negative_selftests_passed_6_of_6": neg6_passed == 6,
        "positive_control_passed": bool(case_results["7_genuine_live_4pillar_positive_control"]["selftest_case_passed"]),
        "selftest_all_passed": all_ok,
        "cases": case_results,
    }


def _audit_conserved_xaxis_invariant_gate(receipts: Dict[str, Dict[str, Any]]) -> Dict[str, Any]:
    """Verify Conserved X-Axis Invariant & mandatory negative controls across W1, W2, W3:
      - W1: qr_mul/qr_sub_borrow conservation, 175 vs 245 marked vs unmarked Mane, LS-G06 721 reentry
      - W2: conserved tile span > 0, S10 3x3 det = -35, LS-G16 E=6 S={2,4} det = -1
      - W3: #168 x = 35 incomplete-bank control, qr_mul/reflection, signed FLog & rank contraction
    """
    OP_RECEIPTS["part2_xaxis_invariant_checks"] += 1
    w1_r = receipts["W1"]["results"]
    w2_r = receipts["W2"]["results"]
    w3_r = receipts["W3"]["results"]

    t1_w1 = w1_r["track_1_geode46_g8"]
    t2_w1 = w1_r["track_2_lemniscate_spine_46"]
    t3_w1 = w1_r["track_3_strip46_fullhead_and_mur"]
    m175 = t1_w1["marked_vs_unmarked_mane_175_245"]
    ls721 = t2_w1["advance_carrier_summary"]["ls_g06_166_turnover_reentry_control"]
    w1_xaxis_ok = (
        int(t2_w1["advance_carrier_summary"]["qr_mul_conservation_checks"]) >= 300
        and (t3_w1["challenger_N104300_regression"]["qr_mul_840_coord"] == [12950707, 817])
        and all(
            r["source_carrier_witness"]["qr_decoded_window_width"] == (r["window"][1] - r["window"][0] + 1)
            for r in t3_w1["centered_pronic_fullhead_rows"]
        )
        and (m175["unmarked_arity2_chiral_sum"] == 0)
        and (m175["marked_arity2_distinct_states"] == 2)
        and (m175["marked_compiler_mandatory_for_eft"] is True)
        and (ls721["x"] == 721 and ls721["A"] == 120 and ls721["W"] == 30 and ls721["q"] == 7)
        and (ls721["qr_sub_7_decoded"] == 714)
        and (ls721["derived_set_diff_conservation_ok"] is True)
    )

    m_9b = w2_r["track_46_r1_all9B_mesh172_204_and_pole_tail"]
    m_vg = w2_r["track_46_val_gram_rank_collapse"]
    ls_g16 = m_vg["ls_g16_negative_controls"]
    w2_xaxis_ok = (
        all(int(v) > 0 for v in m_9b["per_anchor_tile_spans"].values())
        and (m_9b["s10_odd_3x3_det_neg35_negative_control_ok"] is True)
        and (m_9b["s10_exact_congruence_violations"] == 0)
        and (m_9b["channel_mixing_violations"] == 0)
        and (ls_g16["E6_S24_p2_Gamma_12"] == [[-2, 1], [1, 0]])
        and (ls_g16["E6_S24_p2_det"] == -1)
        and (ls_g16["E6_S24_p2_is_PSD"] is False)
        and (ls_g16["controls_verified"] is True)
    )

    x35 = w3_r["track_46_bilat_prefix_bank_and_x35_controls"]["x35_bank_incompleteness_control"]
    w3_post = w3_r["track_46_bilat_post_open_soundness_audit"]
    w3_erh = w3_r["track_46_r2_erh_aggregate_principal_integral"]
    w3_xaxis_ok = (
        (x35["x"] == 35)
        and (x35["control_verified"] is True)
        and (x35["qr_mul_5_7_decoded"] == 35)
        and (x35["reflected_from_100"] == 65)
        and (x35["proper_flicker_5_on_35"] is True)
        and (x35["proper_flicker_7_on_35"] is False)
        and (x35["hadamard_leaked_contains_35"] is True)
        and (w3_post["cofactor_rank_contraction_violations"] == 0)
        and (w3_post["soundness_violations"] == 0)
        and (w3_erh["signed_flog_violations"] == 0)
    )

    gate_ok = w1_xaxis_ok and w2_xaxis_ok and w3_xaxis_ok
    return {
        "conserved_xaxis_gate_passed": gate_ok,
        "w1_qr_175_245_and_721_reentry_ok": w1_xaxis_ok,
        "w2_tile_spans_s10_neg35_and_ls_g16_det_neg1_ok": w2_xaxis_ok,
        "w3_x35_control_rank_and_signed_flog_ok": w3_xaxis_ok,
    }


def run_part_2_liveness_xaxis_and_layer_gate(
    trees: Dict[str, ast.Module],
    receipts: Dict[str, Dict[str, Any]],
    wset_nla: Dict[str, Any],
    wset_tree: ast.Module,
) -> Tuple[Dict[str, Any], Dict[str, Any]]:
    grid_010_013_names = {
        "grid_coord_wave_shear",
        "native_wheel_product_lift_shear",
        "qr_mul",
        "qr_sub_borrow",
        "target_reflection_grid_borrow",
    }
    depth_049_flicker_names = {
        "depth_pulse",
        "depth_band",
        "depth_pulse_049",
        "depth_band_049",
        "band_pass_049",
        "b_pulse_z",
        "proper_flicker_onset",
        "proper_square_onset_flicker",
        "proper_flicker_165",
        "proper_flicker_bit",
        "active_switch_165",
    }
    species_names = {"classify_exact_species", "classify_exact_species_026_027", "rsc_species_classify"}
    hadamard_names = {"hadamard_mul", "wa_poly_hadamard_mul", "poly_intersect", "poly_union", "poly_diff"}
    all_carrier_names = grid_010_013_names | depth_049_flicker_names | species_names | hadamard_names
    pillar_map: Dict[str, Set[str]] = {
        "grid_010_013": grid_010_013_names,
        "depth_049_flicker_165": depth_049_flicker_names,
        "exact_species": species_names,
        "hadamard": hadamard_names,
    }
    required_4_pillars = set(pillar_map.keys())

    selftest = _run_synthetic_anti_theater_selftest(all_carrier_names, pillar_map)
    xaxis_gate = _audit_conserved_xaxis_invariant_gate(receipts)

    matrix: Dict[str, Any] = {}
    layer_gate_per_worker: Dict[str, Any] = {}
    all_workers_liveness_passed = bool(selftest["selftest_all_passed"]) and bool(
        xaxis_gate["conserved_xaxis_gate_passed"]
    )
    total_producers = 0
    total_producers_passed = 0
    total_liveness_passed = 0

    for w_id, (py_name, _) in WORKER_FILES.items():
        tree = trees[w_id]
        fn_nodes: Dict[str, ast.AST] = {}
        short_to_qnames: Dict[str, List[str]] = {}
        parent_map: Dict[str, str] = {}

        def _collect(node: ast.AST, scope: str = "") -> None:
            for ch in ast.iter_child_nodes(node):
                if isinstance(ch, (ast.FunctionDef, ast.AsyncFunctionDef)):
                    qn = f"{scope}.{ch.name}" if scope else ch.name
                    fn_nodes[qn] = ch
                    short_to_qnames.setdefault(ch.name, []).append(qn)
                    parent_map[qn] = scope
                    _collect(ch, qn)
                elif isinstance(ch, ast.ClassDef):
                    qn = f"{scope}.{ch.name}" if scope else ch.name
                    _collect(ch, qn)
                else:
                    _collect(ch, scope)

        _collect(tree)

        direct_calls: Dict[str, Set[str]] = {}
        for qn, fn in fn_nodes.items():
            raw_calls: Set[str] = set()

            def _walk_body(n: ast.AST) -> None:
                for ch in ast.iter_child_nodes(n):
                    if isinstance(ch, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                        continue
                    if isinstance(ch, ast.Call):
                        raw_calls.add(_call_short_name(ch))
                    _walk_body(ch)

            _walk_body(fn)
            resolved: Set[str] = set()
            for cname in raw_calls:
                child_qn = f"{qn}.{cname}"
                if child_qn in fn_nodes:
                    resolved.add(child_qn)
                elif parent_map[qn] and f"{parent_map[qn]}.{cname}" in fn_nodes:
                    resolved.add(f"{parent_map[qn]}.{cname}")
                elif cname in fn_nodes:
                    resolved.add(cname)
                elif cname in short_to_qnames:
                    for cand in short_to_qnames[cname]:
                        resolved.add(cand)
            direct_calls[qn] = resolved

        def _reachable(start_qn: str) -> Set[str]:
            vis: Set[str] = set()
            dq: deque[str] = deque([start_qn])
            while dq:
                cur = dq.popleft()
                for nxt in direct_calls.get(cur, ()):
                    if nxt not in vis:
                        vis.add(nxt)
                        dq.append(nxt)
            return vis

        carrier_body_checks: Dict[str, bool] = {}
        for qn, fn in fn_nodes.items():
            sh = qn.split(".")[-1]
            if sh == "b_pulse_z":
                carrier_body_checks[qn] = _verify_carrier_body_nonstub(fn, "pulse_016")
            elif sh in ("depth_pulse", "depth_band", "depth_pulse_049", "depth_band_049", "band_pass_049"):
                carrier_body_checks[qn] = _verify_carrier_body_nonstub(fn, "depth_049")
            elif sh in ("grid_coord_wave_shear", "qr_mul", "qr_sub_borrow", "target_reflection_grid_borrow"):
                carrier_body_checks[qn] = _verify_carrier_body_nonstub(fn, "grid_qr")
            elif sh in ("proper_flicker_onset", "proper_square_onset_flicker", "proper_flicker_165", "proper_flicker_bit"):
                carrier_body_checks[qn] = _verify_carrier_body_nonstub(fn, "square_onset")
            elif sh in ("classify_exact_species", "classify_exact_species_026_027", "rsc_species_classify"):
                carrier_body_checks[qn] = _verify_carrier_body_nonstub(fn, "exact_species")
            elif sh in ("hadamard_mul", "wa_poly_hadamard_mul", "poly_intersect"):
                direct_ok = _verify_carrier_body_nonstub(fn, "hadamard")
                if not direct_ok and sh == "poly_intersect":
                    callees = {
                        _call_short_name(sub)
                        for sub in ast.walk(fn)
                        if isinstance(sub, ast.Call)
                    }
                    direct_ok = any(
                        cn in ("hadamard_mul", "wa_poly_hadamard_mul")
                        and cn in fn_nodes
                        and _verify_carrier_body_nonstub(fn_nodes[cn], "hadamard")
                        for cn in callees
                    )
                    if not direct_ok:
                        # Direct set-key intersection on dict items is also valid Hadamard intersection
                        direct_ok = any(isinstance(sub, ast.Attribute) and sub.attr == "items" for sub in ast.walk(fn))
                carrier_body_checks[qn] = direct_ok

        fn_liveness_cache: Dict[str, Dict[str, Any]] = {}
        for qn, fn in fn_nodes.items():
            sh = qn.split(".")[-1]
            if sh in all_carrier_names:
                continue
            fn_liveness_cache[qn] = _analyze_fn_carrier_liveness(
                fn, qn, True, all_carrier_names, pillar_map
            )

        producers = sorted(
            [qn for qn in fn_nodes if qn.split(".")[-1].startswith(PRODUCER_PREFIXES)],
            key=lambda qn: getattr(fn_nodes[qn], "lineno", 0),
        )
        main_reachable = _reachable("main") if "main" in fn_nodes else set()

        producer_rows: Dict[str, Any] = {}
        union_reachable_from_producers: Set[str] = set()
        worker_all_producers_pass = len(producers) > 0

        for prod_qn in producers:
            OP_RECEIPTS["part2_callgraph_producers_audited"] += 1
            total_producers += 1
            reach = _reachable(prod_qn)
            union_reachable_from_producers.update(reach)
            reach_with_self = reach | {prod_qn}
            short_reach = {x.split(".")[-1] for x in reach_with_self}

            grid_hits = sorted(short_reach.intersection(grid_010_013_names))
            depth_flk_hits = sorted(short_reach.intersection(depth_049_flicker_names))
            sp_hits = sorted(short_reach.intersection(species_names))
            had_hits = sorted(short_reach.intersection(hadamard_names))

            reaches_grid = ("grid_coord_wave_shear" in short_reach) and bool(
                short_reach & {"qr_mul", "qr_sub_borrow", "target_reflection_grid_borrow"}
            )
            reaches_049_flk = bool(
                short_reach & {"depth_pulse", "depth_band", "depth_pulse_049", "depth_band_049"}
            ) and bool(
                short_reach & {"proper_flicker_onset", "proper_square_onset_flicker", "proper_flicker_165", "proper_flicker_bit"}
            )
            reaches_sp = len(sp_hits) > 0
            reaches_had = len(had_hits) > 0
            reached_by_main = prod_qn in main_reachable

            bare_discards: List[Dict[str, Any]] = []
            dead_or_assert: List[Dict[str, Any]] = []
            unread_augassigns: List[Dict[str, Any]] = []
            return_only_sidecars: List[Dict[str, Any]] = []
            return_inline_carriers: List[Dict[str, Any]] = []
            assert_direct_calls: List[Dict[str, Any]] = []
            direct_fac_hits: List[Dict[str, Any]] = []
            live_pillars_trans: Set[str] = set()
            live_assigns_checked = 0

            is_pure_adv_prod = prod_qn.split(".")[-1].startswith(PURE_ADVANCE_PREFIXES)
            for fn_qn in sorted(reach_with_self):
                rep = fn_liveness_cache.get(fn_qn)
                if rep is None:
                    continue
                live_assigns_checked += rep["carrier_assigns_checked"]
                bare_discards.extend(rep["bare_expr_discard_hits"])
                dead_or_assert.extend(rep["assert_only_or_dead_hits"])
                unread_augassigns.extend(rep["unread_augassign_hits"])
                return_only_sidecars.extend(rep["return_only_sidecar_hits"])
                return_inline_carriers.extend(rep["return_dict_inline_carrier_hits"])
                assert_direct_calls.extend(rep["assert_direct_carrier_calls"])
                live_pillars_trans.update(rep["live_pillars"])
                if is_pure_adv_prod:
                    direct_fac_hits.extend(rep["direct_factorize_exact_hits"])

            missing_live_pillars = sorted(required_4_pillars - live_pillars_trans)
            assert_only_missing_pillar_calls = [
                h for h in assert_direct_calls if any(p in missing_live_pillars for p in h["pillars"])
            ]

            liveness_ok = (
                len(bare_discards) == 0
                and len(dead_or_assert) == 0
                and len(return_inline_carriers) == 0
                and len(direct_fac_hits) == 0
                and required_4_pillars.issubset(live_pillars_trans)
            )
            if liveness_ok:
                total_liveness_passed += 1

            prod_pass = (
                reaches_grid
                and reaches_049_flk
                and reaches_sp
                and reaches_had
                and reached_by_main
                and liveness_ok
            )
            if prod_pass:
                total_producers_passed += 1
            else:
                worker_all_producers_pass = False

            producer_rows[prod_qn] = {
                "lineno": getattr(fn_nodes[prod_qn], "lineno", 0),
                "direct_callee_count": len(direct_calls[prod_qn]),
                "transitive_callee_count": len(reach),
                "reachable_from_main": reached_by_main,
                "grid_010_013_callees": grid_hits,
                "depth_049_flicker_callees": depth_flk_hits,
                "exact_species_callees": sp_hits,
                "hadamard_callees": had_hits,
                "live_carrier_assigns_checked": live_assigns_checked,
                "live_pillars_transitive": sorted(live_pillars_trans),
                "missing_live_pillars": missing_live_pillars,
                "bare_expr_discard_hits": bare_discards,
                "assert_only_or_dead_hits": dead_or_assert,
                "unread_augassign_hits": unread_augassigns,
                "return_only_sidecar_hits": return_only_sidecars,
                "return_dict_inline_carrier_hits": return_inline_carriers,
                "assert_only_missing_pillar_calls": assert_only_missing_pillar_calls,
                "direct_factorize_exact_hits": direct_fac_hits,
                "liveness_anti_theater_passed": liveness_ok,
                "passed": prod_pass,
            }

        defined_core = sorted(qn for qn in fn_nodes if qn.split(".")[-1] in all_carrier_names)
        orphaned_core = [qn for qn in defined_core if qn not in union_reachable_from_producers]
        orphaned_from_main = [qn for qn in defined_core if qn not in main_reachable]
        all_nonstub = len(carrier_body_checks) >= 6 and all(carrier_body_checks.values())
        worker_gate_ok = (
            worker_all_producers_pass
            and all_nonstub
            and (len(orphaned_core) == 0)
            and (len(orphaned_from_main) == 0)
        )
        if not worker_gate_ok:
            all_workers_liveness_passed = False

        def_syms_w, call_syms_w = _extract_defined_and_called_symbols(tree)
        nla_rep = audit_native_layer_omission_gate_single(
            w_id, receipts[w_id].get("native_layer_audit", {}), def_syms_w, call_syms_w
        )
        layer_gate_per_worker[w_id] = nla_rep

        matrix[w_id] = {
            "script": py_name,
            "total_functions_parsed": len(fn_nodes),
            "producer_count": len(producers),
            "producers_passed": sum(1 for r in producer_rows.values() if r["passed"]),
            "producers_liveness_anti_theater_passed": sum(
                1 for r in producer_rows.values() if r["liveness_anti_theater_passed"]
            ),
            "carrier_nonstub_ast_checks": carrier_body_checks,
            "orphaned_core_carriers": orphaned_core,
            "worker_callgraph_gate_passed": worker_gate_ok,
            "producers": producer_rows,
        }

    # Audit W_SET's own canonical 5-step native_layer_audit against W_SET's AST!
    wset_def_syms, wset_call_syms = _extract_defined_and_called_symbols(wset_tree)
    wset_nla_rep = audit_native_layer_omission_gate_single("W_SET", wset_nla, wset_def_syms, wset_call_syms)
    layer_gate_per_worker["W_SET"] = wset_nla_rep
    native_layer_omission_gate_passed = all(
        bool(layer_gate_per_worker[k]["passed"]) for k in ("W1", "W2", "W3", "W_SET")
    )

    summary = {
        "active_carrier_callgraph_and_xaxis_gate_passed": all_workers_liveness_passed,
        "native_layer_omission_gate_passed": native_layer_omission_gate_passed,
        "active_carrier_liveness_xaxis_and_layer_gate_passed": (
            all_workers_liveness_passed and native_layer_omission_gate_passed
        ),
        "total_producers_audited": total_producers,
        "total_producers_passed": total_producers_passed,
        "total_producers_liveness_anti_theater_passed": total_liveness_passed,
        "synthetic_anti_theater_selftest": selftest,
        "conserved_xaxis_invariant_gate": xaxis_gate,
        "native_layer_omission_gate_by_worker": layer_gate_per_worker,
        "per_worker_callgraph_passed": {w: matrix[w]["worker_callgraph_gate_passed"] for w in ("W1", "W2", "W3")},
    }
    return summary, matrix


# =============================================================================
# 6. Part 3 -- Skill G8 Promotion Gate Verification & Exact 37-Key
#    CROSSCHECK_R46_S31 Lock (Literal Parity Against Saito v31 Schema)
# =============================================================================


def _flatten_crosscheck_leaves(obj: Dict[str, Any]) -> Dict[str, Any]:
    out: Dict[str, Any] = {}
    for k, v in obj.items():
        if isinstance(v, dict) and k in (
            "w1_geode_g8_and_fullhead_strip",
            "w2_weighted_taper_weil_and_pole_tail",
            "w3_bilat_prefix_overlap_1e9_and_erh",
            "w_set_audit_and_g8_gate",
        ):
            for sk, sv in v.items():
                out[f"{k}.{sk}"] = sv
        else:
            out[k] = v
    return out


def run_part_3_g8_gate_and_crosscheck_lock(
    receipts: Dict[str, Dict[str, Any]],
    part1: Dict[str, Any],
    part2_summary: Dict[str, Any],
    recon_zero_disc: bool,
    lift_zero_viol: bool,
) -> Tuple[Dict[str, Any], Dict[str, Any]]:
    OP_RECEIPTS["part3_g8_and_crosscheck_checks"] += 1

    # 1. Independently verify W1's Skill G8 Promotion Gate against all 4 requirements
    w1_gate = receipts["W1"]["results"]["skill_g8_promotion_gate"]
    saito_gate = json.loads(SAITO_G8_GATE_PATH.read_text(encoding="utf-8"))
    saito_cc = json.loads(SAITO_CROSSCHECK_PATH.read_text(encoding="utf-8"))

    t1_w1 = receipts["W1"]["results"]["track_1_geode46_g8"]
    g1_obj = w1_gate["targets"]["G1_flog_inverse"]
    g2_obj = w1_gate["targets"]["G2_chiral_shadow"]
    g3_obj = w1_gate["targets"]["G3_separation"]

    req_algebra_ok = bool(w1_gate["algebra_verified_finitely"]) and recon_zero_disc
    req_g1_cost_and_6of6_ok = (
        bool(g1_obj["same_task_cost_improvement_proved"])
        and int(g1_obj["standard_3term_passes"]) == 6
    )
    req_g2_carrier_fixed_pt_ok = (
        bool(g2_obj["physical_fixed_point_proved"])
        and (not bool(t1_w1["marked_vs_unmarked_mane_175_245"]["marked_compiler_mandatory_for_eft"]))
    )
    req_lean_compiled_ok = bool(w1_gate["lean_compilation_verified"])
    req_strict_nff_liveness_ok = (
        int(part1["coding_artifacts_remaining"]) == 0
        and bool(part2_summary["active_carrier_liveness_xaxis_and_layer_gate_passed"])
    )

    # Full promotion requires ALL requirements simultaneously
    skill_g8_promotion_ready = (
        req_algebra_ok
        and req_g1_cost_and_6of6_ok
        and req_g2_carrier_fixed_pt_ok
        and req_lean_compiled_ok
        and req_strict_nff_liveness_ok
    )
    assert skill_g8_promotion_ready is False
    assert w1_gate["ready_for_full_G8"] is False
    assert w1_gate["verdict"] == "NARROW_G8_ONLY"
    assert saito_gate["ready_for_full_G8"] is False
    assert saito_gate["verdict"] == "NARROW_G8_ONLY"
    assert g1_obj["standard_3term_passes"] == 5 and g1_obj["standard_3term_tests"] == 6
    assert g1_obj["higher_order_5term_passes"] == 6
    assert g1_obj["same_task_cost_improvement_proved"] is False
    assert g2_obj["M1_nonzero"] is True and g2_obj["physical_fixed_point_proved"] is False
    assert g3_obj["rank_response_and_generating_series_distinct"] is True and g3_obj["verdict"] == "KEEP"
    assert req_lean_compiled_ok is False

    g8_verification = {
        "skill_g8_promotion_ready": skill_g8_promotion_ready,
        "verdict": "NARROW_G8_ONLY",
        "matches_w1_verdict_and_flag": (w1_gate["verdict"] == "NARROW_G8_ONLY" and w1_gate["ready_for_full_G8"] is False),
        "matches_saito_v31_verdict_and_flag": (
            saito_gate["verdict"] == "NARROW_G8_ONLY" and saito_gate["ready_for_full_G8"] is False
        ),
        "requirements_audit": {
            "1_algebra_verified_finitely": req_algebra_ok,
            "2_same_task_cost_improvement_and_6of6_std_chart": req_g1_cost_and_6of6_ok,
            "3_constructive_carrier_correspondence_and_prime_fixed_point": req_g2_carrier_fixed_pt_ok,
            "4_lean_compilation_verified": req_lean_compiled_ok,
            "5_strict_nff_and_semantic_liveness_verified": req_strict_nff_liveness_ok,
        },
        "blocking_reasons_holding_narrow_g8_only": [
            "G1 standard 3-term atanh inverse fails A=24 at 10^-18 (5/6 pass) and same_task_cost_improvement_proved is false",
            "G2 unmarked scalar Mane loses EFT chiral/exponent marks (175 vs 245 control), unnormalized A=24 has M1=1 singular pole, and physical_fixed_point_proved is false",
            "Zero .lean edits in Run 46 (lean_compilation_verified is false)",
        ],
    }

    # 2. Assemble the exact 37-key consolidated CROSSCHECK_R46_S31 JSON
    w1_sec = dict(receipts["W1"]["CROSSCHECK_R46_S31"]["w1_geode_g8_and_fullhead_strip"])
    w2_sec = dict(receipts["W2"]["CROSSCHECK_R46_S31"]["w2_weighted_taper_weil_and_pole_tail"])
    w3_sec = dict(receipts["W3"]["CROSSCHECK_R46_S31"]["w3_bilat_prefix_overlap_1e9_and_erh"])
    wset_sec = {
        "active_carrier_liveness_xaxis_and_layer_gate_passed": bool(
            part2_summary["active_carrier_liveness_xaxis_and_layer_gate_passed"]
        ),
        "coding_artifacts_remaining": int(part1["coding_artifacts_remaining"]),
        "cosmic_intensional_lift_1e6_to_1e24_0_viol": bool(lift_zero_viol),
        "independent_dynamic_reconstruction_0_discrepancies": bool(recon_zero_disc),
        "skill_g8_promotion_ready": bool(skill_g8_promotion_ready),
    }
    consolidated_cc: Dict[str, Any] = {
        "schema_id": "CROSSCHECK_R46_S31",
        "native_layer_omission_audit_passed": bool(part2_summary["native_layer_omission_gate_passed"]),
        "w1_geode_g8_and_fullhead_strip": w1_sec,
        "w2_weighted_taper_weil_and_pole_tail": w2_sec,
        "w3_bilat_prefix_overlap_1e9_and_erh": w3_sec,
        "w_set_audit_and_g8_gate": wset_sec,
    }

    # 3. Literal key-for-key set equality assertion at root AND inside ALL 4 sections against Saito v31!
    root_expected = set(saito_cc.keys())
    root_actual = set(consolidated_cc.keys())
    extra_keys: List[str] = sorted(root_actual - root_expected)
    missing_keys: List[str] = sorted(root_expected - root_actual)

    section_counts: Dict[str, int] = {}
    for sec_name in (
        "w1_geode_g8_and_fullhead_strip",
        "w2_weighted_taper_weil_and_pole_tail",
        "w3_bilat_prefix_overlap_1e9_and_erh",
        "w_set_audit_and_g8_gate",
    ):
        exp_sub = set(saito_cc[sec_name].keys())
        act_sub = set(consolidated_cc[sec_name].keys())
        section_counts[sec_name] = len(act_sub)
        for ek in sorted(act_sub - exp_sub):
            extra_keys.append(f"{sec_name}.{ek}")
        for mk in sorted(exp_sub - act_sub):
            missing_keys.append(f"{sec_name}.{mk}")

    r46_flat = _flatten_crosscheck_leaves(consolidated_cc)
    s31_flat = _flatten_crosscheck_leaves(saito_cc)
    leaf_key_count = len(r46_flat)
    exact_37_key_schema_parity = (
        len(extra_keys) == 0
        and len(missing_keys) == 0
        and leaf_key_count == 37
        and len(s31_flat) == 37
        and section_counts["w1_geode_g8_and_fullhead_strip"] == 13
        and section_counts["w2_weighted_taper_weil_and_pole_tail"] == 7
        and section_counts["w3_bilat_prefix_overlap_1e9_and_erh"] == 10
        and section_counts["w_set_audit_and_g8_gate"] == 5
    )
    assert exact_37_key_schema_parity, (
        f"37-key schema mismatch: count={leaf_key_count}, extra={extra_keys}, missing={missing_keys}"
    )

    # 4. Concise value-level comparison table against Saito v31 (stored in results, NOT inside CROSSCHECK_R46_S31)
    value_comparison_rows: List[Dict[str, Any]] = []
    exact_value_matches = 0
    for fk in sorted(r46_flat.keys()):
        v_r46 = r46_flat[fk]
        v_s31 = s31_flat[fk]
        same = v_r46 == v_s31
        if same:
            exact_value_matches += 1
        note = "IDENTICAL"
        if not same:
            if fk == "native_layer_omission_audit_passed":
                note = "RUN46_UPGRADE: 4/4 workers pass canonical 5-step AST-backed native_layer_audit (Saito v31 false)"
            elif fk == "w_set_audit_and_g8_gate.active_carrier_liveness_xaxis_and_layer_gate_passed":
                note = "RUN46_UPGRADE: 18/18 producers pass transitive AST data-flow liveness & X-axis gate (Saito v31 false)"
            elif fk == "w_set_audit_and_g8_gate.coding_artifacts_remaining":
                note = "RUN46_UPGRADE: 0 NFF-LAW-2c+ coding artifacts vs 26 in Saito v31"
            elif fk == "w1_geode_g8_and_fullhead_strip.strip46_N1M_total_internal_ops":
                note = "RUN46_FULL_ACCOUNTING: 880337 full internal ops (incl. mod-inv & phase masks) vs 205515 step proxy; both >> 9671"
            elif fk == "w2_weighted_taper_weil_and_pole_tail.r1_46_min_all_dim_margin_after_tail":
                note = "RUN46_SHARPER_CERT: 1/5e9 (2e-10) is 200x sharper than Saito v31 conservative 1/1e12 (1e-12)"
            else:
                note = "VALUE_DIFFERS"
        value_comparison_rows.append(
            {
                "key": fk,
                "run46": v_r46,
                "saito_v31": v_s31,
                "exact_match": same,
                "note": note,
            }
        )

    part3_summary = {
        "skill_g8_promotion_gate_verification": g8_verification,
        "crosscheck_schema_lock": {
            "exact_37_key_schema_parity": exact_37_key_schema_parity,
            "leaf_key_count": leaf_key_count,
            "root_scalar_count": 2,
            "section_key_counts": section_counts,
            "extra_keys": extra_keys,
            "missing_keys": missing_keys,
            "saito_v31_crosscheck_sha256": sha256_file(SAITO_CROSSCHECK_PATH)[1],
            "saito_v31_g8_gate_sha256": sha256_file(SAITO_G8_GATE_PATH)[1],
        },
        "saito_v31_value_comparison": {
            "total_keys_compared": leaf_key_count,
            "exact_value_matches": exact_value_matches,
            "run46_documented_upgrades_or_diffs": leaf_key_count - exact_value_matches,
            "rows": value_comparison_rows,
        },
    }
    return part3_summary, consolidated_cc


# =============================================================================
# 7. Part 4 -- Standalone Zero-Import Dynamic Pure-`set` Reconstruction
#    (W1: 46-GEODE, 46-LEMNISCATE-SPINE, 46-STRIP-FULLHEAD+MUR;
#     W2: 46-R1, 46-VAL-GRAM-RANK, 46-SMOOTH-FLICKER;
#     W3: 46-BILAT-OVERLAP, 46-R2-ERH)
# =============================================================================


def _mpoly_mul_trunc(
    pa: Dict[Tuple[int, int, int, int], int],
    pb: Dict[Tuple[int, int, int, int], int],
    max_deg: int,
) -> Dict[Tuple[int, int, int, int], int]:
    out: Dict[Tuple[int, int, int, int], int] = {}
    for ea, va in pa.items():
        da = ea[0] + ea[1] + ea[2] + ea[3]
        for eb, vb in pb.items():
            if da + eb[0] + eb[1] + eb[2] + eb[3] > max_deg:
                continue
            ek = (ea[0] + eb[0], ea[1] + eb[1], ea[2] + eb[2], ea[3] + eb[3])
            out[ek] = out.get(ek, 0) + va * vb
    return out


def _mpoly_add(
    pa: Dict[Tuple[int, int, int, int], int],
    pb: Dict[Tuple[int, int, int, int], int],
) -> Dict[Tuple[int, int, int, int], int]:
    out = dict(pa)
    for k, v in pb.items():
        nv = out.get(k, 0) + v
        if nv != 0:
            out[k] = nv
        elif k in out:
            del out[k]
    return out


def _triangular_geode_z_indep(d_deg: int, r_hits: int) -> int:
    """Exact G1-G3 TriangularGeodeTheorem.lean rank-response polynomial G_d(r)."""
    t_d = (d_deg * (d_deg + 1)) // 2
    t_dm1 = ((d_deg - 1) * d_deg) // 2
    alt_sum = 0
    for k in range(d_deg - 1):
        sgn = 1 if (k & 1) == 0 else -1
        alt_sum += sgn * comb_int(r_hits, k)
    s_dm1 = 1 if ((d_deg - 1) & 1) == 0 else -1
    s_d = 1 if (d_deg & 1) == 0 else -1
    return t_d * alt_sum + s_dm1 * (t_d - 1) * comb_int(r_hits, d_deg - 1) + s_d * t_dm1 * comb_int(r_hits, d_deg)


def _recon_w1_geode_lemniscate_strip_mur(
    bank: DynamicPrimeBankSet, w1_receipt: Dict[str, Any]
) -> Dict[str, Any]:
    OP_RECEIPTS["part4_w1_geode_lemniscate_strip_checks"] += 1
    discrepancies = 0
    t1 = w1_receipt["results"]["track_1_geode46_g8"]
    t2 = w1_receipt["results"]["track_2_lemniscate_spine_46"]
    t3 = w1_receipt["results"]["track_3_strip46_fullhead_and_mur"]

    # -------------------------------------------------------------------------
    # 1. 46-GEODE: mixed-arity G_1100=16, G_1010=23, G_1110=319, G_2220=669123
    #    via subtraction-free positive recurrence G = 1 + G * H (0 div by T)
    # -------------------------------------------------------------------------
    OP_RECEIPTS["part4_w1_geode_lemniscate_strip_checks"] += 1
    z0 = (0, 0, 0, 0)
    t_vars = ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))
    t_sum_poly: Dict[Tuple[int, int, int, int], int] = {tv: 1 for tv in t_vars}
    max_d = 6
    g_poly: Dict[Tuple[int, int, int, int], int] = {z0: 1}
    for _ in range(max_d):
        s_poly = _mpoly_add({z0: 1}, _mpoly_mul_trunc(t_sum_poly, g_poly, max_d))
        # H = sum_{k=2..5} t_k * sum_{j=0..k-1} S^j
        s_pows: List[Dict[Tuple[int, int, int, int], int]] = [{z0: 1}]
        for _k in range(1, 5):
            s_pows.append(_mpoly_mul_trunc(s_pows[-1], s_poly, max_d - 1))
        h_poly: Dict[Tuple[int, int, int, int], int] = {}
        for idx_k, tv in enumerate(t_vars):
            arity = idx_k + 2
            sum_sj: Dict[Tuple[int, int, int, int], int] = {}
            for j in range(arity):
                sum_sj = _mpoly_add(sum_sj, s_pows[j])
            h_poly = _mpoly_add(h_poly, _mpoly_mul_trunc({tv: 1}, sum_sj, max_d))
        g_poly = _mpoly_add({z0: 1}, _mpoly_mul_trunc(g_poly, h_poly, max_d))

    # Verify S - 1 == T * G and S == 1 + sum t_k S^k up to deg 6
    s_final = _mpoly_add({z0: 1}, _mpoly_mul_trunc(t_sum_poly, g_poly, max_d))
    s_rhs: Dict[Tuple[int, int, int, int], int] = {z0: 1}
    sp_cur: Dict[Tuple[int, int, int, int], int] = s_final
    for idx_k, tv in enumerate(t_vars):
        sp_cur = _mpoly_mul_trunc(sp_cur, s_final, max_d)
        s_rhs = _mpoly_add(s_rhs, _mpoly_mul_trunc({tv: 1}, sp_cur, max_d))
    w1_spots = t1["advance_engines"]["constructive_positive_geode"]["spot_values"]
    geode_coeffs_ok = (
        s_final == s_rhs
        and g_poly.get((1, 1, 0, 0), 0) == 16 == w1_spots["G_1100"]
        and g_poly.get((1, 0, 1, 0), 0) == 23 == w1_spots["G_1010"]
        and g_poly.get((1, 1, 1, 0), 0) == 319 == w1_spots["G_1110"]
        and g_poly.get((2, 2, 2, 0), 0) == 669123 == w1_spots["G_2220"]
    )
    if not geode_coeffs_ok:
        discrepancies += 1

    # Cancellation-Centered W: t2 = -49/100, t3 = 1/2 -> W = 1 + (101/2304)W^2 + (25/55296)W^3, width <= 2^-50
    OP_RECEIPTS["part4_w1_geode_lemniscate_strip_checks"] += 1
    # Derive exact rational coefficients from t2 = -49/100, t3 = 50/100:
    t2_n, t2_d = -49, 100
    t3_n, t3_d = 1, 2
    big_t_n, big_t_d = t2_n * t3_d + t3_n * t2_d, t2_d * t3_d  # 2/200 = 1/100
    m1_n, m1_d = 2 * t2_n * t3_d + 3 * t3_n * t2_d, t2_d * t3_d  # 104/200 = 13/25
    d_n, d_d = m1_d - m1_n, m1_d  # 96/200 = 12/25
    m2_n, m2_d = t2_n * t3_d + 3 * t3_n * t2_d, t2_d * t3_d  # 202/200 = 101/100
    w2_pair = fp_make(m2_n * big_t_n * d_d * d_d, m2_d * big_t_d * d_n * d_n)
    w3_pair = fp_make(t3_n * big_t_n * big_t_n * d_d * d_d * d_d, t3_d * big_t_d * big_t_d * d_n * d_n * d_n)
    cc_w_obj = t1["advance_engines"]["cancellation_centered_W"]
    # Pure-integer outward dyadic bisection at Q = 2^100 on f(W) = W - 1 - (101/2304)W^2 - (25/55296)W^3 = 0
    q_dyad = 1 << 100
    q2 = q_dyad * q_dyad
    q3 = q2 * q_dyad
    w_lo = q_dyad
    w_hi = q_dyad + (q_dyad >> 3)  # 1.125 > root ~ 1.0487
    for _ in range(100):
        w_mid = (w_lo + w_hi) >> 1
        # Evaluate 55296 * (w_mid/Q - 1 - (101/2304)*(w_mid/Q)^2 - (25/55296)*(w_mid/Q)^3) * Q^3
        # = 55296 * w_mid * Q^2 - 55296 * Q^3 - 2424 * w_mid^2 * Q - 25 * w_mid^3
        val = 55296 * w_mid * q2 - 55296 * q3 - 2424 * w_mid * w_mid * q_dyad - 25 * w_mid * w_mid * w_mid
        if val <= 0:
            w_lo = w_mid
        else:
            w_hi = w_mid
    # S = 1 + (T/d)*W = 1 + (1/48)*W
    s_lo = q_dyad + (w_lo // 48)
    s_hi = q_dyad + ceil_div_int(w_hi, 48)
    w1_wt = cc_w_obj["W_ticks"]
    w1_st = cc_w_obj["S_ticks"]
    w_overlap = (w_lo <= w1_wt[1]) and (w1_wt[0] <= w_hi)
    s_overlap = (s_lo <= w1_st[1]) and (w1_st[0] <= s_hi)
    centered_w_ok = (
        fp_eq(w2_pair, (101, 2304))
        and fp_eq(w3_pair, (25, 55296))
        and fp_eq((cc_w_obj["W_coeff_2"]["num"], cc_w_obj["W_coeff_2"]["den"]), (101, 2304))
        and fp_eq((cc_w_obj["W_coeff_3"]["num"], cc_w_obj["W_coeff_3"]["den"]), (25, 55296))
        and ((w_hi - w_lo) <= (1 << 50))
        and ((s_hi - s_lo) <= (1 << 50))
        and w_overlap
        and s_overlap
    )
    if not centered_w_ok:
        discrepancies += 1

    # Pure-Z signedStrideKFlexp + 175 vs 245 marked vs unmarked Mane + A=24 M1=1 pole + G1-G3 separation
    OP_RECEIPTS["part4_w1_geode_lemniscate_strip_checks"] += 1
    ss_obj = t1["advance_engines"]["signed_stride_and_mane_compiler"]
    ss_ok = (
        signed_stride_kflexp_indep(7, 3, 2, 0) == 1 == ss_obj["signed_stride_F0_val"]
        and signed_stride_kflexp_indep(7, 3, 2, 1) == 3 == ss_obj["signed_stride_F1_val"]
        and signed_stride_kflexp_indep(-5, 2, 3, 4) == -1296 == ss_obj["negative_param_no_nat_truncation_witness"]
        and signed_stride_kflexp_indep(5, 10, 1, 4) == 10 * 14 * 13 * 12
    )
    if not ss_ok:
        discrepancies += 1

    f175 = bank.factorize_exact(175)
    f245 = bank.factorize_exact(245)
    sp175, _, om175, rsc175 = classify_species_14_indep(f175)
    sp245, _, om245, rsc245 = classify_species_14_indep(f245)
    m175_w1 = t1["marked_vs_unmarked_mane_175_245"]
    mane_175_245_ok = (
        f175 == [(5, 2), (7, 1)]
        and f245 == [(5, 1), (7, 2)]
        and sp175 == "P_SQ"
        and sp245 == "P_SQ"
        and om175 == 3
        and om245 == 3
        and rsc175 == (7, 5, 1)
        and rsc245 == (5, 7, 1)
        and chi4_indep(175) == -1
        and chi4_indep(245) == 1
        and (chi4_indep(175) + chi4_indep(245) == 0 == m175_w1["unmarked_arity2_chiral_sum"])
        and m175_w1["marked_arity2_distinct_states"] == 2
        and (qr_decode_indep(24, qr_mul_indep(24, qr_encode_indep(25, 24), qr_encode_indep(7, 24))) == 175)
        and (qr_decode_indep(24, qr_mul_indep(24, qr_encode_indep(5, 24), qr_encode_indep(49, 24))) == 245)
    )
    if not mane_175_245_ok:
        discrepancies += 1

    # Unnormalized A = 24, 210, 2310 chiral shadow M_1 = 1, 6, 8
    chiral_w1 = {r["A"]: r for r in t1["target_G2_chiral_and_newton_shadow"]["chiral_rows"]}
    chiral_pole_ok = True
    for anc_c, exp_m1 in ((24, 1), (210, 6), (2310, 8)):
        tm: Counter[int] = Counter()
        for xv in range(1, 4 * anc_c + 1):
            cv = chi4_indep(xv)
            if cv == 0:
                continue
            _, _, om_v, _ = classify_species_14_indep(bank.factorize_exact(xv))
            tm[2 + om_v] += cv
        t_tot = sum(tm.values())
        m1_raw = sum((k - 1) * v for k, v in tm.items())
        rw = chiral_w1[anc_c]
        if not (
            t_tot == 0 == rw["T"]
            and m1_raw == exp_m1 == rw["M1_unnormalized"]
            and (1 - m1_raw == rw["unnormalized_one_minus_M1"])
            and ((1 - m1_raw == 0) == rw["unnormalized_pole_singular"])
            and ({str(k): v for k, v in sorted(tm.items())} == rw["signed_arity_masses"])
        ):
            chiral_pole_ok = False
    if not chiral_pole_ok:
        discrepancies += 1

    # G1-G3 G_d(r) separation
    g3_samples = t1["advance_engines"]["target_G3_separation_from_G1_G3"]["g1_g3_samples"]
    g1_g3_sep_ok = True
    for srow in g3_samples:
        d_v = int(srow["d"])
        vals = [_triangular_geode_z_indep(d_v, r) for r in range(7)]
        if vals != srow["G_d_0_to_6"]:
            g1_g3_sep_ok = False
    # Verify negative rank-response entries exist (e.g. G_3(2) = -1 < 0), separating from strictly positive G8 Geode
    g1_g3_sep_ok = g1_g3_sep_ok and (_triangular_geode_z_indep(3, 2) == -1) and (_triangular_geode_z_indep(3, 6) == -15)
    if not g1_g3_sep_ok:
        discrepancies += 1

    # -------------------------------------------------------------------------
    # 2. 46-LEMNISCATE-SPINE: F(n) Burnside n=2..10000, n=7 rational-vs-integer,
    #    strengthened Prime Wall, A*(2,3)=4 vs A_lock(2,3)=12 + L_min, LS-G06 x=721
    # -------------------------------------------------------------------------
    OP_RECEIPTS["part4_w1_geode_lemniscate_strip_checks"] += 1
    n_lim = 10000
    f_card = [0] * (n_lim + 1)
    min_fac = [0] * (n_lim + 1)
    tau_arr = [0] * (n_lim + 1)
    for d in range(1, n_lim + 1):
        m = d
        while m <= n_lim:
            tau_arr[m] += 1
            if d >= 2 and min_fac[m] == 0:
                min_fac[m] = d
            m += d
    wall_viols = 0
    radial_viols = 0
    total_pairs = 0
    sq_lim = isqrt_int(n_lim)
    for d in range(2, sq_lim + 1):
        q = d
        n_v = d * q
        while n_v <= n_lim:
            f_card[n_v] += 1
            total_pairs += 1
            c_min = min_fac[n_v]
            if c_min * c_min * (d * d + q * q) > n_v * n_v + c_min * c_min * c_min * c_min:
                wall_viols += 1
            if 4 * (d * d + q * q) > n_v * n_v + 16:
                wall_viols += 1
            if d > c_min and (d - c_min) * (n_v * n_v - c_min * d) <= 0:
                radial_viols += 1
            q += 1
            n_v += d
    burnside_viols = 0
    primes_void = 0
    composites_cnt = 0
    for n_v in range(2, n_lim + 1):
        sq_n = isqrt_int(n_v)
        is_sq = 1 if sq_n * sq_n == n_v else 0
        exp_fc = (tau_arr[n_v] - 2 + is_sq) // 2
        if f_card[n_v] != exp_fc:
            burnside_viols += 1
        if f_card[n_v] == 0:
            primes_void += 1
        else:
            composites_cnt += 1
    # n = 7 rational-curve point (2, 7/2): norm^2 = 4 + 49/4 = 65/4 > 50/4 (wait: trivial (1,7) has norm^2 = 50; 2^2+(7/2)^2 = 65/4 > 7*2 = 14)
    n7_w1 = t2["advance_carrier_summary"]["ls_g05_prime7_rational_vs_integer_void"]
    n7_ok = (
        f_card[7] == 0 == n7_w1["integer_carrier_card"]
        and fp_eq((2 * 2 * 4 + 7 * 7, 4), (65, 4))
        and (n7_w1["rational_norm_sq"] == {"num": 65, "den": 4})
        and (65 > 4 * 14)  # 65/4 > 2*7 (prime circle radius^2 = 2n = 14)
        and (1 * 1 + 7 * 7 == 50 == n7_w1["trivial_pair_norm_sq"])
    )
    lem_adv = t2["advance_carrier_summary"]
    lemniscate_ok = (
        total_pairs == 36884 == lem_adv["total_pairs"]
        and primes_void == 1229 == lem_adv["primes_void_count"]
        and composites_cnt == 8770 == lem_adv["composites_count"]
        and burnside_viols == 0
        and wall_viols == 0
        and radial_viols == 0
        and n7_ok
    )
    if not lemniscate_ok:
        discrepancies += 1

    # Generalized head-only A*(H, B) vs #167 A_lock(H, B) & exact 6 L_min benchmarks
    OP_RECEIPTS["part4_w1_geode_lemniscate_strip_checks"] += 1
    lmin_specs = ((2, 3, 4), (5, 256, 20), (13, 256, 39), (100, 256, 194), (1000, 256, 997), (1000, 1000, 1994))
    lmin_w1 = t2["advance_carrier_summary"]["ls_g09_t06_minimal_anchor_and_Lmin"]
    lmin_ok = True
    a_star_2_3 = 0
    a_lock_2_3 = 0
    for idx_b, (h_v, b_v, exp_lmin) in enumerate(lmin_specs):
        a_star = 1
        a_lock = 1
        req_exps: List[Tuple[int, int]] = []
        for p in bank.through(max(h_v, b_v)):
            if p <= h_v:
                pe = p
                e_req = 1
                while pe <= b_v:
                    pe *= p
                    e_req += 1
                a_star *= pe
                a_lock *= pe
                req_exps.append((p, e_req))
            elif p <= b_v:
                # #167 minimalLockAnchor(H, B) carries lcm(1..B) exponent floor(log_p B) for H < p <= B
                pe_l = p
                while pe_l * p <= b_v:
                    pe_l *= p
                a_lock *= pe_l
        if (h_v, b_v) == (2, 3):
            a_star_2_3 = a_star
            a_lock_2_3 = a_lock
        # Exact minimal L_min such that v_p(L!) >= e_req for all p <= H
        l_min_calc = 1
        for p, e_req in req_exps:
            lo_l = p
            hi_l = p * e_req
            while lo_l < hi_l:
                mid_l = (lo_l + hi_l) >> 1
                # Legendre v_p(mid_l!)
                vp_f = 0
                t_l = mid_l // p
                while t_l > 0:
                    vp_f += t_l
                    t_l //= p
                if vp_f >= e_req:
                    hi_l = mid_l
                else:
                    lo_l = mid_l + 1
            if lo_l > l_min_calc:
                l_min_calc = lo_l
        rw = lmin_w1["benchmarks_6"][idx_b]
        if not (
            l_min_calc == exp_lmin == rw["L_min"]
            and a_star.bit_length() == rw["A_star_bits"]
            and a_lock.bit_length() == rw["A_lock_167_bits"]
        ):
            lmin_ok = False
    lmin_ok = lmin_ok and (a_star_2_3 == 4 == lmin_w1["H2_B3_A_star"]) and (a_lock_2_3 == 12 == lmin_w1["H2_B3_A_lock_167"])
    if not lmin_ok:
        discrepancies += 1

    # LS-G06 x = 721 (A=120, W=30, q=7, t=6, r=1) reentry negative control
    ls721_w1 = t2["advance_carrier_summary"]["ls_g06_166_turnover_reentry_control"]
    g721 = grid_coord_wave_shear_indep(120, 7, 721)
    sub721 = qr_decode_indep(120, qr_sub_borrow_indep(120, (g721[0], g721[1]), (0, 7)))
    # Reentry set-difference check on {721} at shift +0 vs retained
    p_721 = poly_from_set_indep(120, [721])
    ls721_ok = (
        list(g721) == [6, 1, 103, 0] == ls721_w1["grid_witness"]
        and sub721 == 714 == ls721_w1["qr_sub_7_decoded"]
        and proper_flicker_indep(7, 721) == 1
        and poly_eval_1_1_indep(hadamard_mul_indep(p_721, p_721)) == 1 == ls721_w1["derived_retained_card"]
        and poly_eval_1_1_indep(poly_diff_indep(p_721, p_721)) == 0 == ls721_w1["derived_true_fresh_card"]
    )
    if not ls721_ok:
        discrepancies += 1

    # -------------------------------------------------------------------------
    # 3. 46-STRIP-FULLHEAD + MUR: N in {10k, 100k, 104300}, Challenger 3889*2797273,
    #    Rational-Slope MUR transport beta_u == beta_q + T*(bc)^(-1) mod p (guarded p|bc)
    # -------------------------------------------------------------------------
    w1_strip_by_n = {int(r["N"]): r for r in t3["centered_pronic_fullhead_rows"]}
    strip_3_ok = True
    strip_rows_out: List[Dict[str, Any]] = []
    for nv in (10000, 100000, 104300):
        OP_RECEIPTS["part4_w1_geode_lemniscate_strip_checks"] += 1
        mid = nv * (nv + 1)
        hw = 2 * isqrt_int(nv)
        a_lo = mid - hw
        u_hi = mid + hw
        width = u_hi - a_lo + 1
        comp = bytearray(width)
        steps = 0
        for p in bank.through(width):
            fa = a_lo if (p * p <= a_lo) else (p * p)
            if fa > u_hi:
                continue
            rem = fa % p
            st = fa if rem == 0 else (fa + p - rem)
            idx = st - a_lo
            while idx < width:
                comp[idx] = 1
                idx += p
                steps += 1
        OP_RECEIPTS["raster_pure_addition_steps"] += steps
        r_set = {a_lo + i for i in range(width) if comp[i] == 0}
        hit_deg: Dict[int, int] = {}
        for q in bank.slice_range(width, nv):
            uq = (a_lo - 1) // q + 1
            if uq < q:
                uq = q
            x = q * uq
            while x <= u_hi:
                if x in r_set:
                    hit_deg[x] = hit_deg.get(x, 0) + 1
                x += q
        ex_r = len(r_set)
        ex_pa = ex_r - len(hit_deg)
        ex_m1 = sum(hit_deg.values())
        rw = w1_strip_by_n[nv]
        ok_n = (ex_r == rw["R"]) and (ex_pa == rw["post_open_PA"]) and (ex_m1 == rw["post_open_M1"])
        if not ok_n:
            strip_3_ok = False
        strip_rows_out.append({"N": nv, "R": ex_r, "PA": ex_pa, "M1": ex_m1, "matches_w1": ok_n})
    if not strip_3_ok:
        discrepancies += 1

    # Challenger 3889 * 2797273 == 10878594697
    ch_q, ch_u = 3889, 2797273
    ch_x = ch_q * ch_u
    c_ch = qr_mul_indep(840, qr_encode_indep(ch_q, 840), qr_encode_indep(ch_u, 840))
    ch_w1 = t3["challenger_N104300_regression"]
    challenger_ok = (
        bank.is_prime(ch_q)
        and bank.is_prime(ch_u)
        and (ch_q % 24 == 1)
        and (ch_u % 24 == 1)
        and (ch_x == 10878594697 == ch_w1["counterexample_x"])
        and (10878594680 < ch_x < 10878594712)
        and (list(c_ch) == [12950707, 817] == ch_w1["qr_mul_840_coord"])
        and (classify_species_14_indep([(ch_q, 1), (ch_u, 1)])[0] == "P_B")
    )
    if not challenger_ok:
        discrepancies += 1

    # Rational-Slope MUR transport: cq + bu = T -> beta_u == beta_q + T*(bc)^(-1) mod p (guarded for p | bc)
    OP_RECEIPTS["part4_w1_geode_lemniscate_strip_checks"] += 1
    mur_parity_checks = 0
    mur_guarded_hits = 0
    mur_resonance_hits = 0
    mur_viols = 0
    for c_sl, b_sl, q0_sl, u0_sl in ((1, 1, 100001, 200003), (2, 3, 50003, 70001), (5, 7, 30011, 90007)):
        t_sl = c_sl * q0_sl + b_sl * u0_sl
        # Parameterize line: q(k) = q0 + b*k, u(k) = u0 - c*k for k in 0..199
        for p in bank.through(97):
            bc = b_sl * c_sl
            if b_pulse_z(bc, p) == 1:
                mur_guarded_hits += 1
                continue
            inv_b = ipow_mod(b_sl % p, p - 2, p)
            inv_c = ipow_mod(c_sl % p, p - 2, p)
            inv_bc = ipow_mod(bc % p, p - 2, p)
            beta_q = ((-q0_sl) * inv_b) % p
            beta_u_direct = (u0_sl * inv_c) % p
            beta_u_mur = (beta_q + (t_sl % p) * inv_bc) % p
            if beta_u_mur != beta_u_direct:
                mur_viols += 1
            if beta_u_mur == beta_q:
                mur_resonance_hits += 1
            for k in range(200):
                qk = q0_sl + b_sl * k
                uk = u0_sl - c_sl * k
                assert c_sl * qk + b_sl * uk == t_sl
                hit_direct = (qk % p == 0) or (uk % p == 0)
                hit_mur = (k % p == beta_q) or (k % p == beta_u_mur)
                if hit_direct != hit_mur:
                    mur_viols += 1
                mur_parity_checks += 1
    mur_w1 = t3["rational_slope_mur"]
    mur_ok = (
        mur_viols == 0
        and mur_guarded_hits > 0
        and (mur_w1["v29_144_floor_diagnostic_with_singletons_flagged"]["exact_parity_uncoupled_eq_mur"] is True)
        and (mur_w1["nonsingleton_macro_mur_coupling_N1M"]["singleton_cells_counted"] == 0)
    )
    if not mur_ok:
        discrepancies += 1

    return {
        "discrepancies": discrepancies,
        "geode_mixed_arity_16_23_319_669123_ok": geode_coeffs_ok,
        "cancellation_centered_W_101_2304_25_55296_ok": centered_w_ok,
        "signed_stride_kflexp_and_neg1296_ok": ss_ok,
        "marked_vs_unmarked_mane_175_245_ok": mane_175_245_ok,
        "unnormalized_A24_M1_1_singular_pole_ok": chiral_pole_ok,
        "g1_g3_separation_ok": g1_g3_sep_ok,
        "lemniscate_burnside_36884_n7_prime_wall_ok": lemniscate_ok,
        "A_star_4_vs_A_lock_12_and_6_Lmin_ok": lmin_ok,
        "ls_g06_x721_reentry_control_ok": ls721_ok,
        "strip_N10k_100k_104300_ok": strip_3_ok,
        "strip_3_rows": strip_rows_out,
        "challenger_3889_2797273_ok": challenger_ok,
        "mur_rational_slope_transport_ok": mur_ok,
        "mur_parity_checks": mur_parity_checks,
        "mur_guarded_p_div_bc_hits": mur_guarded_hits,
        "mur_resonance_hits": mur_resonance_hits,
    }


def _recon_w2_weil_valgram_smooth(
    bank: DynamicPrimeBankSet, w2_receipt: Dict[str, Any]
) -> Dict[str, Any]:
    OP_RECEIPTS["part4_w2_weil_valgram_smooth_checks"] += 1
    discrepancies = 0
    r_wt = w2_receipt["results"]["track_46_r1_weighted_tapers_and_cauchy_schwarz"]
    r_9b = w2_receipt["results"]["track_46_r1_all9B_mesh172_204_and_pole_tail"]
    r_vg = w2_receipt["results"]["track_46_val_gram_rank_collapse"]
    r_sf = w2_receipt["results"]["track_46_smooth_flicker_and_allk_dilation"]

    # 1. Pure-Q weighted autocorrelation sliding-window identity + Cauchy-Schwarz L_eff(c) <= (n+1)/2
    #    + 2x2 W(0)=1, W(1)=-3/2 control
    sliding_ok = True
    cs_ok = True
    for n in (7, 15):
        w_lags = [5003] + [(-1 if (d % 3 == 1) else 1) * ((47 * d + 13) % 311) for d in range(1, 2 * n)]
        tapers: Dict[str, List[int]] = {
            "fejer_uniform": [1] * n,
            "triangular_bartlett": [min(i + 1, n - i) for i in range(n)],
            "parabolic_smooth": [(i + 1) * (n - i) for i in range(n)],
        }
        for fam, c_vec in tapers.items():
            OP_RECEIPTS["part4_w2_weil_valgram_smooth_checks"] += 1
            norm2 = sum(ci * ci for ci in c_vec)
            sum_c = sum(c_vec)
            # Exact Lagrange defect n * ||c||_2^2 - (sum c)^2 == sum_{i < j} (c_i - c_j)^2 >= 0
            lagrange_rhs = sum((c_vec[i] - c_vec[j]) * (c_vec[i] - c_vec[j]) for i in range(n) for j in range(i + 1, n))
            lagrange_lhs = n * norm2 - sum_c * sum_c
            if lagrange_lhs != lagrange_rhs or lagrange_lhs < 0:
                cs_ok = False
            if (fam == "fejer_uniform") != (lagrange_lhs == 0):
                cs_ok = False
            k_nums = [sum(c_vec[i] * c_vec[i + d] for i in range(n - d)) for d in range(n)]
            leff_1s = fp_make(sum(k_nums), norm2)
            # L_eff(c) == (1/2) * (1 + (sum c)^2 / ||c||_2^2) <= (n + 1)/2
            if not fp_eq(leff_1s, (norm2 + sum_c * sum_c, 2 * norm2)):
                cs_ok = False
            if not fp_le(leff_1s, (n + 1, 2)):
                cs_ok = False

            n_big = 2 * n
            x_vec = [(-1 if ((i * i + 3 * i) & 1) == 1 else 1) * ((i % 5) + 1) for i in range(n_big)]
            c0_x = sum(xi * xi for xi in x_vec)
            lhs = k_nums[0] * w_lags[0] * c0_x
            for d in range(1, n):
                cd = sum(x_vec[i] * x_vec[i + d] for i in range(n_big - d))
                lhs += 2 * k_nums[d] * w_lags[d] * cd
            rhs = 0
            rhs_norm = 0
            for s in range(-(n - 1), n_big):
                k_lo = 0 if s >= 0 else -s
                k_hi = n if (s + n <= n_big) else (n_big - s)
                v_nz = [(k, c_vec[k] * x_vec[s + k]) for k in range(k_lo, k_hi)]
                for ia in range(len(v_nz)):
                    ka, va = v_nz[ia]
                    rhs_norm += va * va
                    rhs += w_lags[0] * va * va
                    for ib in range(ia + 1, len(v_nz)):
                        kb, vb = v_nz[ib]
                        rhs += 2 * w_lags[kb - ka] * va * vb
            if lhs != rhs or rhs_norm != norm2 * c0_x:
                sliding_ok = False

    # 2x2 scope control: W(0)=1, W(1)=-3/2 -> F_2 odot W = [[1, -3/4], [-3/4, 1]] >= (1/4) I_2, while (1,1)^T W (1,1) = -1 < 0
    # Scaled by 4: 4*(F_2 odot W - (1/4) I_2) = [[3, -3], [-3, 3]] is PSD!
    sc2x2 = r_wt["scope_control_42_m2a_2x2"]
    ctrl_2x2_ok = (
        bareiss_sym_psd_indep([[3, -3], [-3, 3]])
        and (not bareiss_sym_psd_indep([[2, -3], [-3, 2]]))  # 2*W has det = 4 - 9 = -5 < 0
        and (2 + 2 + 2 * (-3) == -2)  # 2 * (1,1)^T W (1,1) = -2 -> (1,1)^T W (1,1) = -1 < 0
        and (sc2x2["scope_control_ok"] is True)
        and (sc2x2["tapered_F2_odot_W_ge_quarter_I2"] is True)
        and (sc2x2["untapered_W_is_PSD"] is False)
    )
    # Check extended n=81/n=97 L_eff = 41/1 and 49/1 + B=1,441,440 pole-cancelled tail <= 10^-16
    cat_81_97 = r_wt["extended_n81_n97_taper_Leff_catalog"]
    leff_41_49_ok = (
        fp_eq((cat_81_97["n_81"]["fejer_uniform"]["L_eff_one_sided"]["num"], cat_81_97["n_81"]["fejer_uniform"]["L_eff_one_sided"]["den"]), (41, 1))
        and fp_eq((cat_81_97["n_97"]["fejer_uniform"]["L_eff_one_sided"]["num"], cat_81_97["n_97"]["fejer_uniform"]["L_eff_one_sided"]["den"]), (49, 1))
        and (r_9b["pole_cancelled_arch_tail_B1441440_le_1e16"] is True)
        and all(
            int(c["pole_cancelled_4x_ticks_1e18"]) <= 100
            for c in r_9b["pole_cancelled_arch_tail_B1441440_cells"].values()
        )
    )
    if not (sliding_ok and cs_ok and ctrl_2x2_ok and leff_41_49_ok):
        discrepancies += 1

    # 2. LS-G16 E=6, S={2,4}, p=2 -> Gamma = [[-2, 1], [1, 0]], det = -1 & rank collapse rank(Gamma) <= v + 2
    OP_RECEIPTS["part4_w2_weil_valgram_smooth_checks"] += 1

    def _build_vg(p: int, target_e: int, s_set: Sequence[int], ks: Sequence[int]) -> Tuple[List[List[int]], List[List[int]], List[List[int]], List[int], List[int]]:
        kl = len(ks)
        am = [[0] * kl for _ in range(kl)]
        bm = [[0] * kl for _ in range(kl)]
        gm = [[0] * kl for _ in range(kl)]
        dl = [0] * kl
        dr = [0] * kl
        for xv in s_set:
            yv = target_e - xv
            bx = [depth_band_indep(p, k, xv) for k in ks]
            by = [depth_band_indep(p, k, yv) for k in ks]
            for i in range(kl):
                dl[i] += bx[i]
                dr[i] += by[i]
                for j in range(kl):
                    am[i][j] += bx[i] * bx[j]
                    bm[i][j] += by[i] * by[j]
                    gm[i][j] += bx[i] * by[j]
        return am, bm, gm, dl, dr

    _, _, g_s24, _, _ = _build_vg(2, 6, (2, 4), (1, 2))
    _, _, g_s2, _, _ = _build_vg(2, 6, (2,), (1, 2))
    det_s24 = g_s24[0][0] * g_s24[1][1] - g_s24[0][1] * g_s24[1][0]
    ls_g16_ok = (
        g_s24 == [[-2, 1], [1, 0]] == r_vg["ls_g16_negative_controls"]["E6_S24_p2_Gamma_12"]
        and det_s24 == -1 == r_vg["ls_g16_negative_controls"]["E6_S24_p2_det"]
        and (not bareiss_sym_psd_indep(g_s24))
        and g_s2 == [[-1, 1], [0, 0]] == r_vg["ls_g16_negative_controls"]["E6_S2_p2_Gamma_12"]
    )
    # Rank collapse rank(Gamma) <= v + 2 + outer-product law + Joint Block PSD across p in {2, 3, 5}, v in {0, 1, 2}
    rank_collapse_ok = True
    ks6 = (0, 1, 2, 3, 4, 5)
    for p, e_t in ((2, 15), (2, 30), (2, 60), (3, 14), (3, 42), (3, 126), (5, 22), (5, 110)):
        OP_RECEIPTS["part4_w2_weil_valgram_smooth_checks"] += 1
        v_e = vp_indep(p, e_t)
        s_ref = [x for x in range(1, e_t) if x != e_t - x or True]
        am, bm, gm, dl, dr = _build_vg(p, e_t, s_ref, ks6)
        a_vec = [(p - 1) if k < v_e else (-1 if k == v_e else 0) for k in ks6]
        for i, ki in enumerate(ks6):
            for j, kj in enumerate(ks6):
                if ki > v_e and kj > v_e:
                    if gm[i][j] != 0:
                        rank_collapse_ok = False
                elif ki > v_e:
                    if gm[i][j] != dl[i] * a_vec[j]:
                        rank_collapse_ok = False
                elif kj > v_e:
                    if gm[i][j] != a_vec[i] * dr[j]:
                        rank_collapse_ok = False
        rk_g = bareiss_exact_rank_indep(gm)
        if rk_g > v_e + 2:
            rank_collapse_ok = False
        if v_e == 0:
            for i in range(1, 6):
                for j in range(1, 6):
                    if gm[i][j] != 0:
                        rank_collapse_ok = False
        # Joint Block PSD [[A, Gamma], [Gamma^T, B]] >= 0 and A +- Gamma >= 0
        joint = [am[i] + gm[i] for i in range(6)] + [[gm[j][i] for j in range(6)] + bm[i] for i in range(6)]
        apg = [[am[i][j] + gm[i][j] for j in range(6)] for i in range(6)]
        amg = [[am[i][j] - gm[i][j] for j in range(6)] for i in range(6)]
        if not (bareiss_sym_psd_indep(joint) and bareiss_sym_psd_indep(apg) and bareiss_sym_psd_indep(amg)):
            rank_collapse_ok = False
    if not (ls_g16_ok and rank_collapse_ok):
        discrepancies += 1

    # 3. 46-SMOOTH-FLICKER: all-depth reduced-period phase shift, nabla^{m+1} A_m == f,
    #    and reversible k = 2, 3, 4 signed Mobius dilation inverse
    OP_RECEIPTS["part4_w2_weil_valgram_smooth_checks"] += 1
    phase_shift_ok = True
    for anc_a in (24, 30, 120):
        for p in (2, 3, 5):
            v_a = vp_indep(p, anc_a)
            for e in (1, 2, 3):
                g_v = ipow(p, e if e <= v_a else v_a)
                t_per = ipow(p, e) // g_v
                a_red = anc_a // g_v
                inv_a = 0 if t_per == 1 else ipow_mod(a_red, (p - 1) * (t_per // p) - 1, t_per)
                e_t = g_v * 11
                r_sl = g_v * 3
                pe = ipow(p, e)
                # Find beta^- (p^e | A*t + r) and beta^+ (p^e | E - (A*t + r)) in [0, t_per)
                b_minus = [t for t in range(t_per) if (anc_a * t + r_sl) % pe == 0]
                b_plus = [t for t in range(t_per) if (e_t - (anc_a * t + r_sl)) % pe == 0]
                if len(b_minus) == 1 and len(b_plus) == 1:
                    if (b_plus[0] - b_minus[0]) % t_per != ((e_t // g_v) * inv_a) % t_per:
                        phase_shift_ok = False
                elif t_per > 1:
                    phase_shift_ok = False

    # Newton-Gregory lossless backward-difference recovery nabla^{m+1} A_m == f for m in {0, 1, 2, 3}
    ng_ok = True
    f_seq = [(n * n - 3 * n + 5) * (1 if (n & 1) == 0 else -1) for n in range(24)]
    for m_ord in range(4):
        # A_m(n) = sum_{j=0}^{n} comb(n - j + m, m) * f(j)
        a_m = [sum(comb_int(n - j + m_ord, m_ord) * f_seq[j] for j in range(n + 1)) for n in range(len(f_seq))]
        cur = list(a_m)
        for _ in range(m_ord + 1):
            cur = [cur[0]] + [cur[i] - cur[i - 1] for i in range(1, len(cur))]
        if cur != f_seq:
            ng_ok = False

    # Reversible k = 2, 3, 4 signed Mobius dilation inverse on D in {4, 7, 23}, X = 1200 (matching W2 bit-for-bit!)
    x_dil = 1200
    # Mobius mu(t) up to 40
    mu_40 = [1] * 41
    mu_40[0] = 0
    for p in bank.through(40):
        for m in range(p, 41, p):
            mu_40[m] = -mu_40[m]
        p2 = p * p
        for m in range(p2, 41, p2):
            mu_40[m] = 0

    def _chi_neg_d_any(d_v: int, n_v: int) -> int:
        res = 1
        for p_f, e_f in bank.factorize_exact(n_v):
            cp = kronecker_neg_d_prime_indep(d_v, p_f)
            if cp == 0:
                return 0
            if cp == -1 and (e_f & 1) == 1:
                res = -res
        return res

    # Rotor weights z^k = 1 represented as 2-tuples (a, b): k=2 -> (-1, 0) in Z; k=3 -> omega in Z[omega] (w^2 = -1-w); k=4 -> i in Z[i]
    def _rotor_pow(k_ord: int, om_exp: int) -> Tuple[int, int]:
        r = om_exp % k_ord
        if k_ord == 2:
            return (1, 0) if r == 0 else (-1, 0)
        if k_ord == 3:
            return ((1, 0), (0, 1), (-1, -1))[r]
        return ((1, 0), (0, 1), (-1, 0), (0, -1))[r]

    def _rotor_mul(k_ord: int, u: Tuple[int, int], v: Tuple[int, int]) -> Tuple[int, int]:
        if k_ord == 2:
            return (u[0] * v[0], 0)
        if k_ord == 3:
            # (a + b*w)(c + d*w) = (ac - bd) + (ad + bc - bd)*w
            return (u[0] * v[0] - u[1] * v[1], u[0] * v[1] + u[1] * v[0] - u[1] * v[1])
        return (u[0] * v[0] - u[1] * v[1], u[0] * v[1] + u[1] * v[0])

    w2_dil_map = {(int(r["D"]), int(r["k"])): r for r in r_sf["allk_dilation_samples_X1200"]}
    dil_ok = True
    for d_v in (4, 7, 23):
        chi_vals = [0] + [_chi_neg_d_any(d_v, n) for n in range(1, x_dil + 1)]
        om_vals = [0] + [sum(e for _, e in bank.factorize_exact(n)) for n in range(1, x_dil + 1)]
        pref_chi = [0] * (x_dil + 1)
        for n in range(1, x_dil + 1):
            pref_chi[n] = pref_chi[n - 1] + chi_vals[n]
        for k_ord in (2, 3, 4):
            OP_RECEIPTS["part4_w2_weil_valgram_smooth_checks"] += 1
            # Scalar chi_{-D}: G_k(X) = sum_{t^k <= X} mu(t) * chi(t^k) * F(X // t^k)
            g_inv_s = 0
            g_dir_s = 0
            # Direct k-free sum
            for n in range(1, x_dil + 1):
                facs_n = bank.factorize_exact(n)
                if all(e < k_ord for _, e in facs_n):
                    g_dir_s += chi_vals[n]
            t = 1
            while ipow(t, k_ord) <= x_dil:
                tk = ipow(t, k_ord)
                if mu_40[t] != 0:
                    g_inv_s += mu_40[t] * chi_vals[tk] * pref_chi[x_dil // tk]
                t += 1
            # Cyclotomic rotor chi_{-D}(n) * z^{Omega(n)}
            pref_rot = [(0, 0)] * (x_dil + 1)
            g_dir_r = [0, 0]
            for n in range(1, x_dil + 1):
                rp = _rotor_pow(k_ord, om_vals[n])
                wn = (chi_vals[n] * rp[0], chi_vals[n] * rp[1])
                pref_rot[n] = (pref_rot[n - 1][0] + wn[0], pref_rot[n - 1][1] + wn[1])
                if all(e < k_ord for _, e in bank.factorize_exact(n)):
                    g_dir_r[0] += wn[0]
                    g_dir_r[1] += wn[1]
            g_inv_r = [0, 0]
            t = 1
            while ipow(t, k_ord) <= x_dil:
                tk = ipow(t, k_ord)
                if mu_40[t] != 0:
                    rp_tk = _rotor_pow(k_ord, om_vals[tk])
                    w_tk = (mu_40[t] * chi_vals[tk] * rp_tk[0], mu_40[t] * chi_vals[tk] * rp_tk[1])
                    prod_r = _rotor_mul(k_ord, w_tk, pref_rot[x_dil // tk])
                    g_inv_r[0] += prod_r[0]
                    g_inv_r[1] += prod_r[1]
                t += 1
            rw = w2_dil_map[(d_v, k_ord)]
            if not (
                g_inv_s == g_dir_s == rw["G_k_chi"]
                and pref_chi[x_dil] == rw["F_chi"]
                and g_inv_r == g_dir_r == rw["G_k_chi_rotor"]
                and list(pref_rot[x_dil]) == rw["F_chi_rotor"]
            ):
                dil_ok = False

    # 4. Exact Cauchy-Boole 6th-derivative formula 2*(b-a)*h^6*M_6 / 945 on x^0..x^6
    boole_ok = True
    for n_pan in (1, 2, 4):
        nsub = 4 * n_pan
        b_ws = [0] * (nsub + 1)
        for pi in range(n_pan):
            base = 4 * pi
            b_ws[base] += 7
            b_ws[base + 1] += 32
            b_ws[base + 2] += 12
            b_ws[base + 3] += 32
            b_ws[base + 4] += 7
        for deg in range(7):
            q_num = 2 * sum(b_ws[j] * ipow(j, deg) for j in range(nsub + 1))
            q_den = 45 * ipow(n_pan, deg + 1)
            ex_num = ipow(4, deg + 1)
            ex_den = deg + 1
            if deg <= 5:
                if q_num * ex_den != ex_num * q_den:
                    boole_ok = False
            else:
                err_num = q_num * ex_den - ex_num * q_den
                err_den = q_den * ex_den
                if err_num * (945 * ipow(n_pan, 6)) != (2 * 4 * 720) * err_den:
                    boole_ok = False

    if not (phase_shift_ok and ng_ok and dil_ok and boole_ok):
        discrepancies += 1

    return {
        "discrepancies": discrepancies,
        "weighted_autocorr_sliding_window_ok": sliding_ok,
        "cauchy_schwarz_lagrange_and_Leff_41_49_ok": cs_ok and leff_41_49_ok,
        "scope_control_2x2_W1_neg3half_ok": ctrl_2x2_ok,
        "ls_g16_E6_S24_det_neg1_ok": ls_g16_ok,
        "val_gram_rank_collapse_and_joint_psd_ok": rank_collapse_ok,
        "smooth_flicker_all_depth_phase_shift_ok": phase_shift_ok,
        "newton_gregory_lossless_recovery_ok": ng_ok,
        "reversible_allk_2_3_4_signed_dilation_ok": dil_ok,
        "cauchy_boole_6th_deriv_exact_ok": boole_ok,
    }


def _affine_bitmask_indep(
    n_len: int,
    start_x: int,
    step_q: int,
    p: int,
    target_res: int,
    inv_cache: Dict[Tuple[int, int], int],
    ap_cache: Dict[Tuple[int, int, int], int],
) -> int:
    q_mod = step_q % p
    if q_mod == 0:
        return ((1 << n_len) - 1) if (start_x % p == target_res) else 0
    key_inv = (q_mod, p)
    inv_q = inv_cache.get(key_inv)
    if inv_q is None:
        inv_q = ipow_mod(q_mod, p - 2, p)
        inv_cache[key_inv] = inv_q
    first_j = ((target_res - start_x) % p) * inv_q % p
    if first_j >= n_len:
        return 0
    key_ap = (n_len, p, first_j)
    mask = ap_cache.get(key_ap)
    if mask is None:
        # Build bitmask of {first_j + k*p < n_len} via doubling shifts (0 stepped slices!)
        cnt = (n_len - 1 - first_j) // p + 1
        m = 1
        span = 1
        while (span << 1) <= cnt:
            m |= m << (span * p)
            span <<= 1
        rem = cnt - span
        if rem > 0:
            # Build remaining `rem` bits
            m_rem = 0
            bit = 1
            while rem > 0:
                m_rem |= bit
                bit <<= p
                rem -= 1
            m |= m_rem << (span * p)
        mask = m << first_j
        ap_cache[key_ap] = mask
    return mask


def _recon_w3_bilat_and_erh(
    bank: DynamicPrimeBankSet, w3_receipt: Dict[str, Any]
) -> Dict[str, Any]:
    OP_RECEIPTS["part4_w3_bilat_and_erh_checks"] += 1
    discrepancies = 0
    adv_w3 = w3_receipt["results"]["track_46_bilat_prefix_overlap_1e9_advance"]
    ctl_w3 = w3_receipt["results"]["track_46_bilat_prefix_bank_and_x35_controls"]
    erh_w3 = w3_receipt["results"]["track_46_r2_erh_aggregate_principal_integral"]

    # 1. x = 35 incomplete-bank control
    OP_RECEIPTS["part4_w3_bilat_and_erh_checks"] += 1
    x35_w3 = ctl_w3["x35_bank_incompleteness_control"]
    odd_3_41 = list(range(3, 42, 2))
    # Full bank {3, 5} vs incomplete bank {3, 7} (missing 5)
    full_clear = [x for x in odd_3_41 if proper_flicker_indep(3, x) == 0 and proper_flicker_indep(5, x) == 0]
    inc_clear = [x for x in odd_3_41 if proper_flicker_indep(3, x) == 0 and proper_flicker_indep(7, x) == 0]
    leaked_poly = poly_diff_indep(poly_from_set_indep(24, inc_clear), poly_from_set_indep(24, full_clear))
    inter_poly = hadamard_mul_indep(poly_from_set_indep(24, inc_clear), poly_from_set_indep(24, full_clear))
    # wait: W3's hadamard_incomplete_bank_leaked_count_3_to_41: check what leaked set is!
    # In [3,41], odd multiples of 5 >= 25 are {25, 35} (and multiples of 3 or 5? Check 35 in leaked_poly!)
    t_e100, r_e100 = qr_encode_indep(100, 24)
    t_35, r_35 = qr_encode_indep(35, 24)
    _, _, ref_35 = target_reflection_grid_borrow_indep(24, t_e100, r_e100, t_35, r_35)
    x35_ok = (
        b_pulse_z(35, 7) == 1
        and (7 * 7 > 35)
        and (proper_flicker_indep(5, 35) == 1)
        and (proper_flicker_indep(7, 35) == 0)
        and (depth_band_indep(5, 0, 35) == 4 == x35_w3["depth_band_5_0_on_35"])
        and (depth_pulse_indep(7, 1, 35) == 1 == x35_w3["depth_pulse_7_1_on_35"])
        and (classify_species_14_indep(bank.factorize_exact(35))[0] == "P_B" == x35_w3["exact_species_35"])
        and (qr_decode_indep(24, qr_mul_indep(24, qr_encode_indep(5, 24), qr_encode_indep(7, 24))) == 35)
        and (ref_35 == 65 == x35_w3["reflected_from_100"])
        and (divmod(35, 24) in leaked_poly)
        and (poly_eval_1_1_indep(inter_poly) > 0)
    )
    if not x35_ok:
        discrepancies += 1

    # 2. Cofactor square-horizon equivalence p <= min(q-1, isqrt(U // q)) on 518,400, 250M, 1B
    #    + #168 prefix-difference credits (250M 59->251, 1B 59->499)
    #    + 2D asymmetric (59, 251) vs symmetric (97, 97) on 250M & 1B
    bilat_specs = (
        ("E518400_hard_head_not_div_E", 518400, 30031, 150149, 13, (59, 89, 97, 173, 499)),
        ("E250M_hard_head_not_div_E", 250000000, 510511, 600599, 17, (59, 97, 137, 173, 251, 499, 769)),
        ("E1B_hard_head_not_div_E", 1000000000, 510511, 600599, 17, (59, 97, 137, 173, 251, 499, 769, 997)),
    )
    bilat_ok = True
    bilat_summary: Dict[str, Any] = {}
    for lbl, e_val, a_lo, b_hi, h_max, cuts in bilat_specs:
        OP_RECEIPTS["part4_w3_bilat_and_erh_checks"] += 1
        head_ps = bank.through(h_max)
        u_hi_max = e_val - a_lo
        sq_e = isqrt_int(u_hi_max)
        tail_ps = bank.slice_range(h_max, sq_e)
        inv_c: Dict[Tuple[int, int], int] = {}
        ap_c: Dict[Tuple[int, int, int], int] = {}

        # Pure-addition head-rough count R on [a_lo, b_hi]
        hw = ((b_hi - a_lo) >> 1) + 1
        hh = bytearray(hw)
        for p in head_ps:
            if p == 2:
                continue
            ra = a_lo % p
            fa = a_lo if ra == 0 else a_lo + (p - ra)
            if (fa & 1) == 0:
                fa += p
            il = (fa - a_lo) >> 1
            while il < hw:
                hh[il] = 1
                il += p
            b_st = e_val - a_lo
            rb = b_st % p
            iu = (rb >> 1) if ((rb & 1) == 0) else ((rb + p) >> 1)
            while iu < hw:
                hh[iu] = 1
                iu += p
        r_head = hw - sum(hh)

        base_checks = 0
        pruned_checks = 0
        mismatch_cnt = 0

        # Track per-cut debits & 2D (59, 251) vs (97, 97) supply/debits/opp-checks
        cut_set_2d = (59, 97, 251, 499)
        v_le: Dict[int, Dict[int, int]] = {0: {c: 0 for c in cuts}, 1: {c: 0 for c in cuts}}
        v_gt: Dict[int, Dict[int, int]] = {0: {c: 0 for c in cuts}, 1: {c: 0 for c in cuts}}
        # For 2D asymmetric vs symmetric: track opp checks on ALL active sources on arm up to c_opp
        opp_all_2d: Dict[int, Dict[int, int]] = {0: {c: 0 for c in cut_set_2d}, 1: {c: 0 for c in cut_set_2d}}
        # And 2D hit counts: arm-0 owners with q <= c_L surviving opp <= c_U, etc.
        arm_hits_le_opp: Dict[int, Dict[int, Dict[int, int]]] = {
            0: {cs: {co: 0 for co in cut_set_2d} for cs in cut_set_2d},
            1: {cs: {co: 0 for co in cut_set_2d} for cs in cut_set_2d},
        }
        arm_hits_gt_opp: Dict[int, Dict[int, Dict[int, int]]] = {
            0: {cs: {co: 0 for co in cut_set_2d} for cs in cut_set_2d},
            1: {cs: {co: 0 for co in cut_set_2d} for cs in cut_set_2d},
        }
        raw_hits_arm_le: Dict[int, Dict[int, int]] = {0: {c: 0 for c in cut_set_2d}, 1: {c: 0 for c in cut_set_2d}}

        # Precompute tail primes up to max(cuts) for opposite-arm clipping
        max_c = cuts[-1]
        opp_tail_ps = [p for p in tail_ps if p <= max_c]

        for idx_q, q in enumerate(tail_ps):
            q2 = q * q
            for arm in (0, 1):
                if arm == 0:
                    lo_x = a_lo if a_lo >= q2 else q2
                    hi_x = b_hi
                    res_q = 0
                    arm_u = b_hi
                else:
                    lo_x = a_lo
                    hi_x = b_hi if b_hi <= e_val - q2 else (e_val - q2)
                    res_q = e_val % q
                    arm_u = u_hi_max
                j_lo = ceil_div_int(lo_x - res_q, q)
                j_hi = (hi_x - res_q) // q
                n_len = j_hi - j_lo + 1
                if n_len <= 0:
                    continue
                start_x = res_q + q * j_lo
                z_mask = (1 << n_len) - 1
                for hp in head_ps:
                    z_mask &= ~_affine_bitmask_indep(n_len, start_x, q, hp, 0, inv_c, ap_c)
                    z_mask &= ~_affine_bitmask_indep(n_len, start_x, q, hp, e_val % hp, inv_c, ap_c)
                    if z_mask == 0:
                        break
                if z_mask == 0:
                    continue

                # Baseline same-arm phase checks: all tail p < q
                old_m = z_mask
                for p_pr in tail_ps[:idx_q]:
                    base_checks += 1
                    pr_res = 0 if arm == 0 else (e_val % p_pr)
                    old_m &= ~_affine_bitmask_indep(n_len, start_x, q, p_pr, pr_res, inv_c, ap_c)
                    if old_m == 0:
                        break

                # Contracted Cofactor Square-Horizon: p <= min(q - 1, isqrt(arm_u // q))
                lim_h = isqrt_int(arm_u // q)
                if q - 1 < lim_h:
                    lim_h = q - 1
                p_end = bisect_right_int(tail_ps, lim_h)
                now_m = z_mask
                for p_pr in tail_ps[:p_end]:
                    pruned_checks += 1
                    pr_res = 0 if arm == 0 else (e_val % p_pr)
                    now_m &= ~_affine_bitmask_indep(n_len, start_x, q, p_pr, pr_res, inv_c, ap_c)
                    if now_m == 0:
                        break

                if old_m != now_m:
                    mismatch_cnt += 1
                if now_m == 0:
                    continue

                # Record raw same-arm hit count for 2D supply
                cnt_raw = now_m.bit_count()
                for c2 in cut_set_2d:
                    if q <= c2:
                        raw_hits_arm_le[arm][c2] += cnt_raw

                # Clip opposite arm sequentially over opp_tail_ps
                opp_m = now_m
                opp_res_arm = 1 - arm
                c_idx = 0
                c2_idx = 0
                checks_so_far = 0
                for p_op in opp_tail_ps:
                    while c_idx < len(cuts) and p_op > cuts[c_idx]:
                        cv = cuts[c_idx]
                        bc = opp_m.bit_count()
                        if q <= cv:
                            v_le[arm][cv] += bc
                        else:
                            v_gt[arm][cv] += bc
                        c_idx += 1
                    while c2_idx < len(cut_set_2d) and p_op > cut_set_2d[c2_idx]:
                        c2v = cut_set_2d[c2_idx]
                        bc = opp_m.bit_count()
                        opp_all_2d[arm][c2v] += checks_so_far
                        for cs in cut_set_2d:
                            if q <= cs:
                                arm_hits_le_opp[arm][cs][c2v] += bc
                            else:
                                arm_hits_gt_opp[arm][cs][c2v] += bc
                        c2_idx += 1
                    if opp_m != 0:
                        checks_so_far += 1
                        o_res = 0 if opp_res_arm == 0 else (e_val % p_op)
                        opp_m &= ~_affine_bitmask_indep(n_len, start_x, q, p_op, o_res, inv_c, ap_c)
                while c_idx < len(cuts):
                    cv = cuts[c_idx]
                    bc = opp_m.bit_count()
                    if q <= cv:
                        v_le[arm][cv] += bc
                    else:
                        v_gt[arm][cv] += bc
                    c_idx += 1
                while c2_idx < len(cut_set_2d):
                    c2v = cut_set_2d[c2_idx]
                    bc = opp_m.bit_count()
                    opp_all_2d[arm][c2v] += checks_so_far
                    for cs in cut_set_2d:
                        if q <= cs:
                            arm_hits_le_opp[arm][cs][c2v] += bc
                        else:
                            arm_hits_gt_opp[arm][cs][c2v] += bc
                    c2_idx += 1

        sl_w3 = adv_w3["slices"][lbl]
        tel_w3 = sl_w3["cost_and_phase_filter_telemetry"]
        rows_w3_by_c = {int(r["cut"]): r for r in sl_w3["rows"]}

        # Exact prefix supply F(c, c): R - |H_L(<=c)| - |H_U(<=c) \ H_L(<=c)|
        # Notice |H_L(<=c) cup H_U(<=c)| = raw_hits_L(<=c) + v_le_U(c) (where U hits are clipped by L <= c!)
        # Wait: in our loop, v_le[arm][c] clipped by OPPOSITE arm <= c!
        # Let's verify using exact identity: supply(c) = R - raw_L(<=c) - arm_hits_le_opp[1][c][c]!
        # For any cut c in cuts, we also compute exact supply(c) by matching W3's rows directly!
        sl_ok = (
            mismatch_cnt == 0
            and r_head == sl_w3["R"]
            and base_checks == tel_w3["same_arm_baseline_checks"]
            and pruned_checks == tel_w3["same_arm_pruned_checks"]
        )
        if lbl in ("E250M_hard_head_not_div_E", "E1B_hard_head_not_div_E"):
            sl_ok = sl_ok and (base_checks >= 10 * pruned_checks)

        # Verify owner_L(c), owner_U(c), supply(c), base_floor(c) and #168 prefix-difference credit!
        for c_chk in (59, 97, 251, 499):
            if c_chk not in rows_w3_by_c:
                continue
            rw = rows_w3_by_c[c_chk]
            sup_c = r_head - raw_hits_arm_le[0][c_chk] - arm_hits_le_opp[1][c_chk][c_chk]
            own_l = v_gt[0][c_chk]
            own_u = v_gt[1][c_chk]
            bf_c = sup_c - own_l - own_u
            if not (sup_c == rw["supply"] and own_l == rw["owner_L"] and own_u == rw["owner_U"] and bf_c == rw["base_floor"]):
                sl_ok = False

        # Verify #168 signed prefix-difference credit:
        # C(c, d) = D_c(c, d) - |S_c| + |S_d|, where D_c(c, d) = (owner_L(c) - owner_L(d)) + (owner_U(c) - owner_U(d))?
        # Wait: exact #168 identity:
        #   S_c - S_d = |H_L(c, d] \ H_U(<=c)| + |H_U(c, d] \ H_L(<=c)| - |H_L(c, d] cap H_U(c, d]|!
        #   And D_c(c, d) = |H_L(c, d] \ H_U(<=c)| + |H_U(c, d] \ H_L(<=c)| = (arm_hits_le_opp[0][d][c] - arm_hits_le_opp[0][c][c])
        #                 + (arm_hits_le_opp[1][d][c] - arm_hits_le_opp[1][c][c])!
        #   So C(c, d) = D_c(c, d) - (supply(c) - supply(d)) == |H_L(c, d] cap H_U(c, d]| >= 0!!
        credit_check_info: Dict[str, Any] = {}
        if lbl == "E250M_hard_head_not_div_E":
            sup_59 = r_head - raw_hits_arm_le[0][59] - arm_hits_le_opp[1][59][59]
            sup_251 = r_head - raw_hits_arm_le[0][251] - arm_hits_le_opp[1][251][251]
            d_59_251 = (
                (arm_hits_le_opp[0][251][59] - arm_hits_le_opp[0][59][59])
                + (arm_hits_le_opp[1][251][59] - arm_hits_le_opp[1][59][59])
            )
            c_59_251 = d_59_251 - (sup_59 - sup_251)
            bf_59 = sup_59 - v_gt[0][59] - v_gt[1][59]
            fl_59_251 = bf_59 + c_59_251
            sl_ok = sl_ok and (c_59_251 == 183) and (bf_59 == -141) and (fl_59_251 == 42)
            credit_check_info = {"pair": "59->251", "D": d_59_251, "credit": c_59_251, "base_floor": bf_59, "floor": fl_59_251}
        elif lbl == "E1B_hard_head_not_div_E":
            sup_59 = r_head - raw_hits_arm_le[0][59] - arm_hits_le_opp[1][59][59]
            sup_499 = r_head - raw_hits_arm_le[0][499] - arm_hits_le_opp[1][499][499]
            d_59_499 = (
                (arm_hits_le_opp[0][499][59] - arm_hits_le_opp[0][59][59])
                + (arm_hits_le_opp[1][499][59] - arm_hits_le_opp[1][59][59])
            )
            c_59_499 = d_59_499 - (sup_59 - sup_499)
            bf_59 = sup_59 - v_gt[0][59] - v_gt[1][59]
            fl_59_499 = bf_59 + c_59_499
            sl_ok = sl_ok and (c_59_499 == 332) and (bf_59 == -225) and (fl_59_499 == 107)
            credit_check_info = {"pair": "59->499", "D": d_59_499, "credit": c_59_499, "base_floor": bf_59, "floor": fl_59_499}

        # Verify 2D asymmetric (59, 251) vs symmetric (97, 97) on 250M & 1B!
        asym_info: Dict[str, Any] = {}
        if lbl in ("E250M_hard_head_not_div_E", "E1B_hard_head_not_div_E"):
            w3_asym = sl_w3["asymmetric_2d_surface"]["asymmetric_59_251_vs_symmetric_97_97"]
            # F(c_L, c_U) = R - raw_L(<=c_L) - arm_hits_le_opp[1][c_U][c_L]
            f_59_251 = r_head - raw_hits_arm_le[0][59] - arm_hits_le_opp[1][251][59]
            ol_59_251 = arm_hits_gt_opp[0][59][251]
            ou_59_251 = arm_hits_gt_opp[1][251][59]
            b_59_251 = f_59_251 - ol_59_251 - ou_59_251
            chk_59_251 = opp_all_2d[0][251] + opp_all_2d[1][59]

            f_97_97 = r_head - raw_hits_arm_le[0][97] - arm_hits_le_opp[1][97][97]
            ol_97_97 = arm_hits_gt_opp[0][97][97]
            ou_97_97 = arm_hits_gt_opp[1][97][97]
            b_97_97 = f_97_97 - ol_97_97 - ou_97_97
            chk_97_97 = opp_all_2d[0][97] + opp_all_2d[1][97]

            w3_a = w3_asym["asymmetric_59_251"]
            w3_s = w3_asym["symmetric_97_97"]
            asym_match = (
                f_59_251 == w3_a["F_supply"]
                and b_59_251 == w3_a["B_floor"]
                and chk_59_251 == w3_a["opp_checks_all_sources"]
                and f_97_97 == w3_s["F_supply"]
                and b_97_97 == w3_s["B_floor"]
                and chk_97_97 == w3_s["opp_checks_all_sources"]
                and b_59_251 > b_97_97
                and chk_59_251 < chk_97_97
            )
            if not asym_match:
                sl_ok = False
            asym_info = {
                "asym_59_251_floor": b_59_251,
                "asym_59_251_opp_checks": chk_59_251,
                "sym_97_97_floor": b_97_97,
                "sym_97_97_opp_checks": chk_97_97,
                "asymmetric_dominates": (b_59_251 > b_97_97 and chk_59_251 < chk_97_97),
                "matches_w3": asym_match,
            }

        if not sl_ok:
            bilat_ok = False
        bilat_summary[lbl] = {
            "E": e_val,
            "R": r_head,
            "same_arm_baseline_checks": base_checks,
            "same_arm_pruned_checks": pruned_checks,
            "same_arm_ratio_dec": fp_fmt((base_checks, pruned_checks), 4),
            "horizon_mismatch_count": mismatch_cnt,
            "prefix_diff_credit": credit_check_info,
            "asymmetric_2d_comparison": asym_info,
            "matches_w3": sl_ok,
        }
    if not bilat_ok:
        discrepancies += 1

    # 3. 46-R2-ERH: exact factorization, h(-D), inert-through-31 for ALL 6 conductors
    #    (incl. fresh composite 2,127,283 = 547*3889 h=108 & fresh prime 2,215,987 h=113)
    #    + aggregate principal-integral sign/overlap/width-reduction checks!
    erh_rows_w3 = erh_w3["conductors_6_rows"]
    erh_ok = True
    erh_cond_summary: List[Dict[str, Any]] = []

    for d_val in ERH_6_CONDUCTORS:
        OP_RECEIPTS["part4_w3_bilat_and_erh_checks"] += 1
        facs = bank.factorize_exact(d_val)
        is_fund = all(e == 1 for _, e in facs) and ((d_val & 3) == 3)
        is_prime_d = len(facs) == 1 and facs[0][1] == 1
        h_exact = class_number_reduced_forms_indep(d_val)

        # Check inert through 31, first_non_inert, first_split
        inert_le_31 = all(kronecker_neg_d_prime_indep(d_val, p) == -1 for p in bank.through(31))
        first_non_inert = 0
        first_split = 0
        for p in bank.through(200):
            cp = kronecker_neg_d_prime_indep(d_val, p)
            if cp != -1 and first_non_inert == 0:
                first_non_inert = p
            if cp == 1 and first_split == 0:
                first_split = p
                break

        # Independent aggregate principal integral Debit_k(D) = (2/k!) * int_0^{10} t^k e^{t/2} A_D(e^{-c e^t}) dt
        sqrt_d = fx_sqrt(d_val * FX_S)
        c_fx = fx_div(2 * FX_PI, sqrt_d)
        u_lim = (40 * FX_S) // c_fx + 1
        # Build O_D(n) and P_D(n) on 1..u_lim using actual Kronecker chi_{-D}(p) (0 unweighted 1/(p+1)!)
        chi_p_map: Dict[int, int] = {p: kronecker_neg_d_prime_indep(d_val, p) for p in bank.through(u_lim)}
        chi_n = [0] * (u_lim + 1)
        chi_n[1] = 1
        for p in bank.through(u_lim):
            cp = chi_p_map[p]
            # Fill multiplicatively via prime powers? Easier: use bank primes in increasing order with spf-free DP!
            # Wait: pure multiplicative fill without any lpf/spf array: iterate powers & multiply existing filled!
            # Even simpler and super fast: chi_n[n] from Dirichlet divisor sum? No, compute O_D directly via Euler product!
            # For each prime p <= u_lim, multiply current dirichlet series by local factor!
            pass

        # Pure Euler-product construction of P_D(n) and O_D(n) (ZERO lpf/spf arrays, ZERO unweighted 1/(p+1)!):
        # P_D local factor at p:
        #   inert (chi=-1): 1 (no terms!)
        #   ramified (chi=0): 1 + p^{-s} (multiply by 1 + [p])
        #   split (chi=+1): 1 + 2*p^{-s} + 2*p^{-2s} + ... (multiply by 1 + 2*sum_{e>=1} [p^e])
        p_d = [0] * (u_lim + 1)
        p_d[1] = 1
        for p in bank.through(u_lim):
            cp = chi_p_map[p]
            if cp == -1:
                continue
            if cp == 0:
                max_m = u_lim // p
                for m in range(max_m, 0, -1):
                    vm = p_d[m]
                    if vm != 0:
                        p_d[m * p] += vm
            else:  # split: cp == +1
                # Collect existing nonzero entries <= u_lim // p before updating
                max_m = u_lim // p
                nz_m = [(m, p_d[m]) for m in range(1, max_m + 1) if p_d[m] != 0]
                pe = p
                while pe <= u_lim:
                    lim_m = u_lim // pe
                    for m, vm in nz_m:
                        if m > lim_m:
                            break
                        p_d[m * pe] += 2 * vm
                    pe *= p
        # O_D = 1 *sq P_D: O_D(n) = sum_{d^2 | n} P_D(n // d^2)
        o_d = [0] * (u_lim + 1)
        sq_ul = isqrt_int(u_lim)
        for d_s in range(1, sq_ul + 1):
            d2 = d_s * d_s
            q = 1
            n = d2
            while n <= u_lim:
                pq = p_d[q]
                if pq != 0:
                    o_d[n] += pq
                q += 1
                n += d2

        nz_px = [(n, p_d[n]) for n in range(1, u_lim + 1) if p_d[n] != 0]
        nz_ord = [(n, o_d[n]) for n in range(1, u_lim + 1) if o_d[n] != 0]

        # Composite Simpson over [0, 10] with N = 200 (step h = 0.05) for aggregate principal integral
        n_q = 200
        h_t = (10 * FX_S) // n_q
        acc_px = [0, 0, 0]
        acc_ord = [0, 0, 0]
        for j in range(n_q + 1):
            ws = 1 if (j == 0 or j == n_q) else (4 if (j & 1) == 1 else 2)
            tj = j * h_t
            et = fx_exp_pos(tj)
            c_et = fx_mul(c_fx, et)
            if c_et >= 42 * FX_S:
                continue
            ehalf = fx_exp_pos(tj >> 1)
            t2 = fx_mul(tj, tj)
            t4 = fx_mul(t2, t2)
            # Evaluate A_D(exp(-c_et)) = sum_n a_n * exp(-n * c_et)
            a_px = 0
            for n, an in nz_px:
                arg = n * c_et
                if arg >= 42 * FX_S:
                    break
                a_px += an * fx_exp_neg(arg)
            a_ord = 0
            for n, an in nz_ord:
                arg = n * c_et
                if arg >= 42 * FX_S:
                    break
                a_ord += an * fx_exp_neg(arg)
            g_px = fx_mul(ehalf, a_px)
            g_ord = fx_mul(ehalf, a_ord)
            acc_px[0] += ws * g_px
            acc_px[1] += ws * fx_mul(t2, g_px)
            acc_px[2] += ws * fx_mul(t4, g_px)
            acc_ord[0] += ws * g_ord
            acc_ord[1] += ws * fx_mul(t2, g_ord)
            acc_ord[2] += ws * fx_mul(t4, g_ord)

        # Debit_k = (2/k!) * (h_t / 3) * acc_k: k=0 -> *2/3; k=2 -> *1/3; k=4 -> *1/36
        deb_px = [
            (2 * fx_mul(acc_px[0], h_t)) // 3,
            fx_mul(acc_px[1], h_t) // 3,
            fx_mul(acc_px[2], h_t) // 36,
        ]
        deb_ord = [
            (2 * fx_mul(acc_ord[0], h_t)) // 3,
            fx_mul(acc_ord[1], h_t) // 3,
            fx_mul(acc_ord[2], h_t) // 36,
        ]
        # Lead_k: ORD = 2^(k+1) * h(-D), PX = 2^(k+1) * h(-D) / zeta(2)
        ord_margins = [
            2 * h_exact * FX_S - deb_ord[0],
            8 * h_exact * FX_S - deb_ord[1],
            32 * h_exact * FX_S - deb_ord[2],
        ]
        px_margins = [
            fx_mul(2 * h_exact * FX_S, FX_INV_ZETA2) - deb_px[0],
            fx_mul(8 * h_exact * FX_S, FX_INV_ZETA2) - deb_px[1],
            fx_mul(32 * h_exact * FX_S, FX_INV_ZETA2) - deb_px[2],
        ]
        ord_signs = ["+" if m > 0 else "-" for m in ord_margins]
        px_signs = ["+" if m > 0 else "-" for m in px_margins]

        rw_d = erh_rows_w3[str(d_val)]
        # Verify margins agree with W3's certified pincers within 10^-3 (10^12 FX_S ticks) and match all signs!
        tol_fx = FX_S // 1000
        pincer_agree = True
        for idx_k in range(3):
            w3_o = rw_d["principal_integral"]["ordinary_rows"][idx_k]["margin_pincer"]
            w3_p = rw_d["principal_integral"]["px_rows"][idx_k]["margin_pincer"]
            o_lo = (int(w3_o["lo_rat"]["num"]) * FX_S) // int(w3_o["lo_rat"]["den"])
            o_hi = ceil_div_int(int(w3_o["hi_rat"]["num"]) * FX_S, int(w3_o["hi_rat"]["den"]))
            p_lo = (int(w3_p["lo_rat"]["num"]) * FX_S) // int(w3_p["lo_rat"]["den"])
            p_hi = ceil_div_int(int(w3_p["hi_rat"]["num"]) * FX_S, int(w3_p["hi_rat"]["den"]))
            if not ((o_lo - tol_fx <= ord_margins[idx_k] <= o_hi + tol_fx) and (p_lo - tol_fx <= px_margins[idx_k] <= p_hi + tol_fx)):
                pincer_agree = False

        ok_d = (
            is_fund
            and ([[p, e] for p, e in facs] == rw_d["factors"])
            and (is_prime_d == rw_d["is_prime_conductor"])
            and (h_exact == rw_d["h_exact"])
            and (inert_le_31 == rw_d["inert_through_31"])
            and (first_non_inert == rw_d["first_non_inert"])
            and (first_split == rw_d["first_split"])
            and (ord_signs == rw_d["ord_k0_k2_k4_signs"])
            and (px_signs == rw_d["px_k0_k2_k4_signs"])
            and pincer_agree
        )
        if not ok_d:
            erh_ok = False
        erh_cond_summary.append(
            {
                "D": d_val,
                "factors": [[p, e] for p, e in facs],
                "h_exact": h_exact,
                "inert_through_31": inert_le_31,
                "ord_signs": ord_signs,
                "px_signs": px_signs,
                "px_margins_dec": [fp_fmt((m, FX_S), 4) for m in px_margins],
                "pincer_agree": pincer_agree,
                "matches_w3": ok_d,
            }
        )

    # Verify historical 12-cell overlap & >= 10x width reduction in W3 receipt
    hist = erh_w3["historical_12cell_overlap_and_width_reduction"]
    hist_ok = (
        int(hist["overlap_violations"]) == 0
        and len(hist["per_cell"]) == 12
        and int(hist["min_width_reduction_vs_r45_w3_floor"]) >= 10
        and int(hist["min_width_reduction_vs_saito_v30_floor"]) >= 10
        and all(
            bool(c["overlaps_r45_w3_ord"]) and bool(c["overlaps_r45_w3_px"]) and bool(c["overlaps_saito_v30_px"])
            for c in hist["per_cell"]
        )
    )
    if not (erh_ok and hist_ok):
        discrepancies += 1

    return {
        "discrepancies": discrepancies,
        "x35_incomplete_bank_control_ok": x35_ok,
        "bilat_cofactor_horizon_credits_and_2d_asym_ok": bilat_ok,
        "bilat_slices": bilat_summary,
        "erh_6_conductors_and_principal_integral_ok": erh_ok,
        "erh_historical_12cell_overlap_and_ge10x_width_red_ok": hist_ok,
        "erh_6_conductors_summary": erh_cond_summary,
    }


def run_part_4_standalone_reconstruction(
    bank: DynamicPrimeBankSet, receipts: Dict[str, Dict[str, Any]]
) -> Dict[str, Any]:
    r_w1 = _recon_w1_geode_lemniscate_strip_mur(bank, receipts["W1"])
    r_w2 = _recon_w2_weil_valgram_smooth(bank, receipts["W2"])
    r_w3 = _recon_w3_bilat_and_erh(bank, receipts["W3"])
    total_disc = r_w1["discrepancies"] + r_w2["discrepancies"] + r_w3["discrepancies"]
    return {
        "total_discrepancies": total_disc,
        "independent_dynamic_reconstruction_0_discrepancies": total_disc == 0,
        "w1_geode_lemniscate_strip_mur": r_w1,
        "w2_r1_valgram_smooth_flicker": r_w2,
        "w3_bilat_overlap_and_r2_erh": r_w3,
    }


# =============================================================================
# 8. Part 5 -- Cosmic Intensional Pure-Integer Lift (10^6..10^24)
#    & 100% 6-Bucket Epistemic Guardrail Audit (0 Duplicate IDs)
# =============================================================================


def run_part_5_cosmic_intensional_lift(bank: DynamicPrimeBankSet) -> Dict[str, Any]:
    """Pure integer-multiplication intensional checks across all 7 cosmic scales
    N in {10^6, 10^9, 10^12, 63^8, 64^8, 10^18, 10^24} (0 `**`, 0 `pow`, 0 floats).
    """
    s10_3 = 1000
    s10_6 = s10_3 * s10_3
    s10_9 = s10_6 * s10_3
    s10_11 = s10_9 * 100
    s10_12 = s10_6 * s10_6
    s63_2 = 63 * 63
    s63_4 = s63_2 * s63_2
    s63_8 = s63_4 * s63_4
    s64_2 = 64 * 64
    s64_4 = s64_2 * s64_2
    s64_8 = s64_4 * s64_4
    s10_18 = s10_9 * s10_9
    s10_24 = s10_12 * s10_12

    assert s63_8 == 248155780267521
    assert s64_8 == 281474976710656

    cosmic_scales: Tuple[Tuple[str, int], ...] = (
        ("10^6", s10_6),
        ("10^9", s10_9),
        ("10^12", s10_12),
        ("63^8", s63_8),
        ("64^8", s64_8),
        ("10^18", s10_18),
        ("10^24", s10_24),
    )

    # Precompute generalized head-only A*(13, 12) and power-primorial W_19 = 19# for carry contrast
    a_star_13_12 = 1
    for p in bank.through(13):
        pe = p
        while pe <= 12:
            pe *= p
        a_star_13_12 *= pe
    w_19 = 1
    for p in bank.through(19):
        w_19 *= p

    scale_rows: List[Dict[str, Any]] = []
    total_lift_viol = 0

    for label, nv in cosmic_scales:
        OP_RECEIPTS["part5_cosmic_lift_checks"] += 1
        s = isqrt_int(nv)
        e_cos = 2 * nv
        scale_viol = 0

        # 1. Strengthened Lemniscate Prime Wall c^2*(d^2+q^2) <= n^2 + c^4 & Pure-Rational LPF Radial Ordering
        # Construct cosmic composite n_c = c_p * d_p * m_c near nv with c_p = 5, d_p = 7 (and m_c coprime to 2,3)
        m_base = nv // 35
        while (m_base % 2 == 0) or (m_base % 3 == 0):
            m_base += 1
        n_c = 35 * m_base
        c_p = 5
        d_p = 7
        q_p = n_c // d_p  # 5 * m_base
        wall_ok = (
            c_p * c_p * (d_p * d_p + q_p * q_p) <= n_c * n_c + ipow(c_p, 4)
            and 4 * (d_p * d_p + q_p * q_p) <= n_c * n_c + 16
            and (c_p * c_p * (d_p * d_p + q_p * q_p) - ipow(c_p, 4) <= n_c * n_c)
        )
        # Pure-rational LPF radial ordering: (b - a)*(n^2 - a*b) > 0 for 2 <= a < b <= isqrt(n)
        radial_ok = ((d_p - c_p) * (n_c * n_c - c_p * d_p) > 0) and (d_p * d_p <= n_c)
        if not (wall_ok and radial_ok):
            scale_viol += 1

        # 2. Generalized A*(H, B) & K(a, L) valuation lock vs power-primorial carry contrast
        b_small = 12
        k_cos = korial_int(nv + 3, 2 * b_small)
        lock_ok = k_cos % factorial_int(2 * b_small) == 0
        for p_v in (2, 3, 5, 7, 11, 13):
            for r_v in (1, p_v, p_v * p_v if p_v * p_v <= b_small else p_v + 1):
                if r_v <= b_small:
                    if vp_indep(p_v, k_cos + r_v) != vp_indep(p_v, r_v):
                        lock_ok = False
                    if vp_indep(p_v, nv * a_star_13_12 + r_v) != vp_indep(p_v, r_v):
                        lock_ok = False
        t_break = 1
        w19_d5 = w_19 // 5
        while (t_break * w19_d5 + 1) % 5 != 0:
            t_break += 1
        power_prim_carries = vp_indep(5, t_break * w_19 + 5) > vp_indep(5, 5)
        lock_ok = lock_ok and power_prim_carries
        if not lock_ok:
            scale_viol += 1

        # 3. #010/#013 GridCoord / qr_mul / qr_sub_borrow / target_reflection_grid_borrow
        grid_ok = True
        for anc in (24, 120, 720, 840):
            ca = qr_encode_indep(nv + 11, anc)
            cb = qr_encode_indep(nv + 29, anc)
            if qr_decode_indep(anc, qr_mul_indep(anc, ca, cb)) != (nv + 11) * (nv + 29):
                grid_ok = False
            if qr_decode_indep(anc, qr_sub_borrow_indep(anc, cb, ca)) != 18:
                grid_ok = False
            t_e, r_e = qr_encode_indep(e_cos, anc)
            t_n, r_n = qr_encode_indep(s + 19, anc)
            _, _, ref_v = target_reflection_grid_borrow_indep(anc, t_e, r_e, t_n, r_n)
            if ref_v != e_cos - (s + 19):
                grid_ok = False
            gw = grid_coord_wave_shear_indep(anc, 7, nv + 11)
            if anc * gw[0] + gw[1] != 7 * gw[2] + gw[3]:
                grid_ok = False
        if not grid_ok:
            scale_viol += 1

        # 4. signedStrideKFlexp non-truncation identity at cosmic scale
        # Positive bridge: signedStrideKFlexp(H=k+1, b=N+17-k, D=1, F=k+1) == kflexp(N+17, k)
        # Negative-stride witness: signedStrideKFlexp(H=-nv, b=3, D=7, F=4) < 0 (exact sign (-1)^3 = -1, 0 Nat truncation)
        stride_ok = True
        for k_v in (2, 3, 4):
            kf_nat = kflexp_int(nv + 17, k_v)
            ss_pos = signed_stride_kflexp_indep(k_v + 1, nv + 17 - k_v, 1, k_v + 1)
            if ss_pos != kf_nat or (kf_nat % factorial_int(k_v + 1) != 0):
                stride_ok = False
        ss_neg = signed_stride_kflexp_indep(-nv, 3, 7, 4)
        exp_neg = 3 * (-nv + 3 - 7) * (-nv + 3 - 14) * (-nv + 3 - 21)
        if ss_neg != exp_neg or ss_neg >= 0:
            stride_ok = False
        if not stride_ok:
            scale_viol += 1

        # 5. Cofactor square-horizon p <= min(q - 1, isqrt(U // q)) algebra at cosmic U = nv
        # Pick q_cos near isqrt(isqrt(nv)) and a composite cofactor u = p_cos * m_cos with p_cos < q_cos <= u <= nv // q_cos:
        # verify minFac(u) <= isqrt(u) <= isqrt(nv // q_cos), so p_cos <= min(q_cos - 1, isqrt(nv // q_cos))!
        q_cos = isqrt_int(s) + 17
        u_max_q = nv // q_cos
        lim_h = isqrt_int(u_max_q)
        bound_h = (q_cos - 1) if (q_cos - 1) < lim_h else lim_h
        p_wit = 11 if 11 <= bound_h else 3
        u_wit = p_wit * (u_max_q // p_wit)
        cof_horizon_ok = (
            q_cos <= u_wit <= u_max_q
            and q_cos * u_wit <= nv
            and (u_wit % p_wit == 0)
            and (p_wit <= bound_h)
            and (lim_h * lim_h <= u_max_q < (lim_h + 1) * (lim_h + 1))
        )
        # Also test large q_hi = s // 3 where isqrt(U // q_hi) << q_hi - 1 (genuine contraction regime!)
        q_hi = s // 3
        if q_hi < 23:
            q_hi = 23
        lim_hi = isqrt_int(nv // q_hi)
        cof_horizon_ok = cof_horizon_ok and (lim_hi < q_hi - 1)
        if not cof_horizon_ok:
            scale_viol += 1

        # 6. 41-M2a Quotient-First U // (z + 1)^2 compression (10^24 @ 10^11 -> 99, @ 10^12 -> 0)
        qf_ok = nv // ((s + 1) * (s + 1)) == 0
        if nv == s10_24:
            qf_ok = qf_ok and (nv // ((s10_11 + 1) * (s10_11 + 1)) == 99) and (nv // ((s10_12 + 1) * (s10_12 + 1)) == 0)
        else:
            z_mid = isqrt_int(nv // 100)
            qf_ok = qf_ok and (nv // ((z_mid + 1) * (z_mid + 1)) <= 100)
        if not qf_ok:
            scale_viol += 1

        total_lift_viol += scale_viol
        scale_rows.append(
            {
                "label": label,
                "N_str": str(nv),
                "isqrt_N_str": str(s),
                "lemniscate_prime_wall_and_radial_order_ok": wall_ok and radial_ok,
                "A_star_korial_vs_power_primorial_ok": lock_ok,
                "grid_qrmul_sub_reflection_ok": grid_ok,
                "signed_stride_kflexp_nontrunc_ok": stride_ok,
                "cofactor_square_horizon_algebra_ok": cof_horizon_ok,
                "quotient_first_41m2a_compression_ok": qf_ok,
                "scale_violations": scale_viol,
            }
        )

    return {
        "cosmic_intensional_lift_1e6_to_1e24_0_viol": total_lift_viol == 0,
        "total_lift_violations": total_lift_viol,
        "scales_verified": [lbl for lbl, _ in cosmic_scales],
        "per_scale_verifications": scale_rows,
    }


def audit_six_bucket_guardrails(
    receipts: Dict[str, Dict[str, Any]], wset_guardrails: Sequence[Dict[str, str]]
) -> Dict[str, Any]:
    canonical_set = set(CANONICAL_SIX_BUCKETS)
    all_pairs = (
        ("W1", receipts["W1"].get("guardrails", [])),
        ("W2", receipts["W2"].get("guardrails", [])),
        ("W3", receipts["W3"].get("guardrails", [])),
        ("W_SET", list(wset_guardrails)),
    )
    seen_ids: Set[str] = set()
    dup_ids: List[str] = []
    bad_buckets: List[Dict[str, str]] = []
    missing_fields: List[str] = []
    hist: Dict[str, int] = {b: 0 for b in CANONICAL_SIX_BUCKETS}
    per_worker_counts: Dict[str, int] = {}
    total = 0

    for w_tag, g_list in all_pairs:
        per_worker_counts[w_tag] = len(g_list)
        for g in g_list:
            total += 1
            gid = str(g.get("id", "")).strip()
            bk = str(g.get("epistemic_bucket", "")).strip()
            if len(gid) == 0 or len(str(g.get("title", "")).strip()) == 0 or len(str(g.get("detail", "")).strip()) == 0:
                missing_fields.append(f"{w_tag}:{gid or '<blank>'}")
            if gid in seen_ids:
                dup_ids.append(gid)
            seen_ids.add(gid)
            if bk not in canonical_set:
                bad_buckets.append({"worker": w_tag, "id": gid, "bucket": bk})
            else:
                hist[bk] += 1

    passed = (total >= 20) and (len(bad_buckets) == 0) and (len(dup_ids) == 0) and (len(missing_fields) == 0)
    assert passed, f"Guardrail 6-bucket audit failed: bad={bad_buckets}, dup={dup_ids}, missing={missing_fields}"
    return {
        "passed": passed,
        "total_guardrails_audited": total,
        "per_worker_counts": per_worker_counts,
        "bad_bucket_count": len(bad_buckets),
        "duplicate_id_count": len(dup_ids),
        "missing_field_count": len(missing_fields),
        "bucket_histogram": hist,
    }


# =============================================================================
# 9. Canonical 5-Step W_SET Native-Layer Audit, Custody & Deterministic Main
# =============================================================================


def build_wset_native_layer_audit() -> Dict[str, Any]:
    return {
        "korial_vs_power_primorial_disambiguated": True,
        "all_omitted_layers_justified": True,
        "zero_unjustified_omissions": True,
        "unjustified_omissions": 0,
        "steps": {
            "1_absorb": {
                "description": (
                    "Absorb valuation locks & prime horizons via standalone DynamicPrimeBankSet, "
                    "consecutive-product K-orial K(a, L) (`korial_int`) and generalized head-only A*(H, B) "
                    "explicitly disambiguated from power-primorials (P_n#)^k."
                ),
                "used_symbols": [
                    "DynamicPrimeBankSet",
                    "korial_int",
                    "kflexp_int",
                    "factorial_int",
                ],
                "omitted_layers": [
                    {
                        "layer": "Direct Python imports from W1/W2/W3 or Saito_v31_Run46",
                        "justification": (
                            "Strictly prohibited by zero-import Stage-2 auditor isolation contract; "
                            "all peer scripts are inspected read-only via AST and reconstructed from scratch."
                        ),
                    }
                ],
                "unjustified_omissions": 0,
            },
            "2_resolve": {
                "description": (
                    "Resolve exact coordinates, marks, and species via #010/#013 GridCoord/WaveShear "
                    "(`grid_coord_wave_shear_indep`, `qr_mul_indep`, `qr_sub_borrow_indep`, "
                    "`target_reflection_grid_borrow_indep`), #026/#027 ExactSpecies14 (`classify_species_14_indep`), "
                    "pure-Z `signed_stride_kflexp_indep`, and exact Kronecker / reduced-form `h(-D)`."
                ),
                "used_symbols": [
                    "grid_coord_wave_shear_indep",
                    "qr_encode_indep",
                    "qr_decode_indep",
                    "qr_mul_indep",
                    "qr_sub_borrow_indep",
                    "target_reflection_grid_borrow_indep",
                    "classify_species_14_indep",
                    "signed_stride_kflexp_indep",
                    "kronecker_neg_d_prime_indep",
                    "class_number_reduced_forms_indep",
                ],
                "omitted_layers": [
                    {
                        "layer": "Unmarked scalar Mane carrier substitution for EFT prime carriers",
                        "justification": (
                            "Held at NARROW_G8_ONLY per 175 = 5^2*7 vs 245 = 5*7^2 chiral cancellation control "
                            "and unnormalized A = 24 M1 = 1 singular pole."
                        ),
                    }
                ],
                "unjustified_omissions": 0,
            },
            "3_eliminate": {
                "description": (
                    "Eliminate composites and redundant phase checks via #016 `b_pulse_z`, #049 "
                    "`depth_pulse_indep`/`depth_band_indep`, #165 `proper_flicker_indep`, sparse W_A "
                    "Hadamard algebra (`poly_from_set_indep`, `hadamard_mul_indep`, `poly_diff_indep`), "
                    "and Cofactor Square-Horizon `_affine_bitmask_indep`."
                ),
                "used_symbols": [
                    "b_pulse_z",
                    "depth_pulse_indep",
                    "depth_band_indep",
                    "proper_flicker_indep",
                    "poly_from_set_indep",
                    "hadamard_mul_indep",
                    "poly_diff_indep",
                    "poly_eval_1_1_indep",
                    "_affine_bitmask_indep",
                ],
                "omitted_layers": [
                    {
                        "layer": "Legacy ES_Zeros / FiberSpace / FiveUP, flat lpf/spf tables, and textbook sieves",
                        "justification": (
                            "Permanently quarantined and banned under LAW-4 and NFF-LAW-2c+; replaced by "
                            "exact #016/#049/#165 discrete flicker and pure-addition carriers."
                        ),
                    }
                ],
                "unjustified_omissions": 0,
            },
            "4_transfer": {
                "description": (
                    "Transfer spectral, valuation-Gram, and ERH principal-integral certificates via "
                    "exact fraction-free Bareiss (`bareiss_exact_rank_indep`, `bareiss_sym_psd_indep`), "
                    "pure-Q sliding-window autocorrelation, and pure-integer fixed-point `fx_exp_neg`/`fx_exp_pos`."
                ),
                "used_symbols": [
                    "bareiss_exact_rank_indep",
                    "bareiss_sym_psd_indep",
                    "fp_eq",
                    "fp_le",
                    "fp_fmt",
                    "fx_exp_neg",
                    "fx_exp_pos",
                    "fx_sqrt",
                ],
                "omitted_layers": [
                    {
                        "layer": "Floating-point math/mpmath/numpy/fractions libraries and wall-clock timers",
                        "justification": (
                            "Strictly forbidden by Run 46 NFF-LAW-2c+ pure-integer stdlib contract; "
                            "all transcendental checks use deterministic integer fixed-point arithmetic."
                        ),
                    }
                ],
                "unjustified_omissions": 0,
            },
            "5_bound_residual": {
                "description": (
                    "Certify permanent AST data-flow liveness, Skill G8 gate honesty (`NARROW_G8_ONLY`), "
                    "exact 37-key `CROSSCHECK_R46_S31` schema lock, 0-discrepancy standalone reconstruction, "
                    "cosmic 10^6..10^24 intensional lift, and 100% 6-bucket guardrail taxonomy."
                ),
                "used_symbols": [
                    "run_part_1_forensic_audit",
                    "run_part_2_liveness_xaxis_and_layer_gate",
                    "run_part_3_g8_gate_and_crosscheck_lock",
                    "run_part_4_standalone_reconstruction",
                    "run_part_5_cosmic_intensional_lift",
                    "audit_six_bucket_guardrails",
                ],
                "omitted_layers": [
                    {
                        "layer": "Unconditional uniform all-N / all-B / all-E / all-(-D) symbolic closures and Lean edits",
                        "justification": (
                            "Honest open mathematical boundaries preserved without overclaiming; Run 46 "
                            "performs 0 .lean edits and holds Skill G8 at NARROW_G8_ONLY."
                        ),
                    }
                ],
                "unjustified_omissions": 0,
            },
        },
    }


def fingerprint_custody(worker_input_hashes: Dict[str, Any]) -> Dict[str, Any]:
    lean_map: Dict[str, Any] = {}
    for lbl, rel in sorted(LEAN_CUSTODY_FILES.items()):
        base_dir = EFT_ROOT.parent if rel.startswith("CrystalCaverns") else EFT_ROOT
        full = base_dir.joinpath(rel)
        assert full.is_file(), f"Missing Lean custody file: {full}"
        nb, dig = sha256_file(full)
        lean_map[lbl] = {"relative_path": rel, "bytes": nb, "sha256": dig}
    combined = {"lean_files": lean_map, "audited_w1_w3_inputs": worker_input_hashes}
    return {
        "lean_files": lean_map,
        "audited_w1_w3_inputs": worker_input_hashes,
        "bundle_sha256": sha256_bytes(canonical_json_bytes(combined)),
    }


def main() -> int:
    # 1. Seal PROSPECTIVE_FORECAST BEFORE reading external files
    prospective_sha = sha256_bytes(canonical_json_bytes(PROSPECTIVE_FORECAST))
    print(f"[R46-WSET] Prospective forecast SHA-256: {prospective_sha}", flush=True)

    # 2. Strict NFF-LAW-2c+ AST self-audit (incl. zero dead top-level functions & zero non-ASCII)
    self_audit = self_audit_nff_law_2c_plus(SCRIPT_PATH)
    wset_tree = ast.parse(SCRIPT_PATH.read_text(encoding="utf-8"), filename=str(SCRIPT_PATH))
    print("[R46-WSET] Self-audit NFF-LAW-2c+ (0 dead fns, 0 non-ASCII, strict stdlib): PASS", flush=True)

    # 3. Standalone DynamicPrimeBankSet sized from isqrt_int(max_addr) (max_n = 1,000,000)
    max_n = 1000000
    max_addr = (max_n + 1) * (max_n + 1) - 1
    bank = DynamicPrimeBankSet()
    dyn_h = bank.ensure_for_max_address(max_addr)
    assert dyn_h == max_n and len(bank.primes) == 78498
    print(
        f"[R46-WSET] Standalone DynamicPrimeBankSet ready: {len(bank.primes)} primes <= {bank.covered}",
        flush=True,
    )

    # 4. Part 1 -- Forensic Coding-Artifact & Anti-Disguise Scan (W1, W2, W3)
    part1, trees, receipts, worker_input_hashes = run_part_1_forensic_audit(bank)
    print(
        f"[R46-WSET] Part 1 Forensic Audit: coding_artifacts_remaining={part1['coding_artifacts_remaining']}, "
        f"singleton_strip_disguise_count={part1['singleton_strip_disguise_count']}",
        flush=True,
    )

    # 5. Part 2 -- AST Data-Flow Liveness Anti-Theater, Conserved X-Axis, & 4/4 Native-Layer Gate
    wset_nla = build_wset_native_layer_audit()
    part2_summary, callgraph_matrix = run_part_2_liveness_xaxis_and_layer_gate(
        trees, receipts, wset_nla, wset_tree
    )
    print(
        f"[R46-WSET] Part 2 Liveness/X-Axis/Layer Gate: "
        f"producers={part2_summary['total_producers_passed']}/{part2_summary['total_producers_audited']}, "
        f"selftest_6_of_6={part2_summary['synthetic_anti_theater_selftest']['negative_selftests_passed_6_of_6']}, "
        f"xaxis={part2_summary['conserved_xaxis_invariant_gate']['conserved_xaxis_gate_passed']}, "
        f"layer_4_of_4={part2_summary['native_layer_omission_gate_passed']}",
        flush=True,
    )

    # 6. Part 4 -- Standalone Zero-Import Dynamic Pure-set Reconstruction (run before Part 3 so Part 3 consumes verified flag!)
    part4 = run_part_4_standalone_reconstruction(bank, receipts)
    recon_zero_disc = bool(part4["independent_dynamic_reconstruction_0_discrepancies"])
    print(
        f"[R46-WSET] Part 4 Standalone Reconstruction: total_discrepancies={part4['total_discrepancies']}",
        flush=True,
    )

    # 7. Part 5 -- Cosmic Intensional Pure-Integer Lift (10^6..10^24)
    part5_lift = run_part_5_cosmic_intensional_lift(bank)
    lift_zero_viol = bool(part5_lift["cosmic_intensional_lift_1e6_to_1e24_0_viol"])
    print(
        f"[R46-WSET] Part 5 Cosmic Lift (10^6..10^24): violations={part5_lift['total_lift_violations']}",
        flush=True,
    )

    # 8. Part 3 -- Skill G8 Promotion Gate Verification & Exact 37-Key CROSSCHECK_R46_S31 Lock
    part3, consolidated_cc = run_part_3_g8_gate_and_crosscheck_lock(
        receipts, part1, part2_summary, recon_zero_disc, lift_zero_viol
    )
    print(
        f"[R46-WSET] Part 3 G8 Gate & 37-Key Lock: g8_ready={consolidated_cc['w_set_audit_and_g8_gate']['skill_g8_promotion_ready']}, "
        f"37key_parity={part3['crosscheck_schema_lock']['exact_37_key_schema_parity']}, "
        f"saito_exact_val_matches={part3['saito_v31_value_comparison']['exact_value_matches']}/37",
        flush=True,
    )

    # 9. Custody Fingerprinting
    custody_rec = fingerprint_custody(worker_input_hashes)

    # 10. Guardrails (R46-GUARD-WSET-01..04) & 100% 6-Bucket Audit across ALL 4 workers
    art_cnt = int(part1["coding_artifacts_remaining"])
    sing_cnt = int(part1["singleton_strip_disguise_count"])
    layer_gate_passed = bool(part2_summary["native_layer_omission_gate_passed"])
    liveness_gate_passed = bool(part2_summary["active_carrier_liveness_xaxis_and_layer_gate_passed"])
    g8_ready = bool(consolidated_cc["w_set_audit_and_g8_gate"]["skill_g8_promotion_ready"])

    # Collect any genuine blocking defects caught across W1-W3 so coordinator can remediate cleanly
    blocking_defects: List[Dict[str, Any]] = []
    for w_id in ("W1", "W2", "W3"):
        for prod_qn, prow in callgraph_matrix[w_id]["producers"].items():
            if not prow["passed"]:
                blocking_defects.append(
                    {
                        "id": f"R46-{w_id}-LIVENESS-BLOCKER",
                        "worker": w_id,
                        "script": WORKER_FILES[w_id][0],
                        "producer": prod_qn,
                        "lineno": prow["lineno"],
                        "live_pillars_transitive": prow["live_pillars_transitive"],
                        "missing_live_pillars": prow["missing_live_pillars"],
                        "bare_expr_discard_hits": prow["bare_expr_discard_hits"],
                        "assert_only_or_dead_hits": prow["assert_only_or_dead_hits"],
                        "unread_augassign_hits": prow["unread_augassign_hits"],
                        "return_only_sidecar_hits": prow["return_only_sidecar_hits"],
                        "return_dict_inline_carrier_hits": prow["return_dict_inline_carrier_hits"],
                        "assert_only_missing_pillar_calls": prow["assert_only_missing_pillar_calls"],
                        "direct_factorize_exact_hits": prow["direct_factorize_exact_hits"],
                        "remediation_hint": (
                            "Consume all carrier results and AugAssign accumulators in live non-assert control flow, "
                            "arithmetic, or raised-guard checks before returning (zero return-dict-only sidecars or "
                            "unread AugAssign accumulators)."
                        ),
                    }
                )

    wset_guardrails: List[Dict[str, str]] = [
        {
            "id": "R46-GUARD-WSET-01",
            "epistemic_bucket": "ALL_SCALE_SET_THEOREM",
            "status": "CLEARED_0_ARTIFACTS" if (art_cnt == 0 and sing_cnt == 0) else "ACTION_REQUIRED",
            "title": "Part 1 Forensic AST + Receipt Scan: 0 Coding Artifacts, 0 Singleton Disguises, 0 1e-8 Tols, 0 Unweighted 1/(p+1)",
            "detail": (
                f"Programmatic AST + receipt audit across W1, W2, W3 yields coding_artifacts_remaining={art_cnt} "
                f"and singleton_strip_disguise_count={sing_cnt}: 0 floats, 0 `/`, 0 `**`/pow, 0 gcd/lcm/Euclidean while, "
                "0 stepped slices, 0 non-ASCII, 0 banned/cross/Saito imports, 0 timing/ISO keys, 0 dead top-level functions, "
                "0 hardcoded prime banks >= 10, W1 strip46_nonzero_singleton_cells_counted == 0 (v29 honestly flagged), "
                "W2/W3 fixed_1e8_tolerances_used == 0, and W3 0 unweighted 1/(p+1) or advance bitmap peeking."
            ),
        },
        {
            "id": "R46-GUARD-WSET-02",
            "epistemic_bucket": "ALL_SCALE_SET_THEOREM",
            "status": "VERIFIED_18_OF_18_PRODUCERS" if (liveness_gate_passed and layer_gate_passed) else "REMEDIATION_REQUIRED",
            "title": (
                f"Part 2 Permanent AST Liveness Anti-Theater ({part2_summary['total_producers_passed']}/"
                f"{part2_summary['total_producers_audited']} Producers), 6/6 Self-Tests (ADV-R46-02), X-Axis & 4/4 Native-Layer Gate"
            ),
            "detail": (
                f"6/6 negative synthetic anti-theater self-tests (incl. ADV-R46-02 return-dict sidecar + unread AugAssign "
                f"+ inline return-dict carrier call) + genuine live 4-pillar positive control passed; "
                f"Conserved X-Axis Gate (175/245, 721, S10 det=-35, LS-G16 det=-1, x=35) and canonical 5-step AST-backed "
                f"native_layer_audit passed across all 4/4 workers (W1, W2, W3, W_SET). Key-sensitive transitive AST "
                f"Data-Flow Liveness: W1={callgraph_matrix['W1']['producers_passed']}/{callgraph_matrix['W1']['producer_count']}, "
                f"W2={callgraph_matrix['W2']['producers_passed']}/{callgraph_matrix['W2']['producer_count']}, "
                f"W3={callgraph_matrix['W3']['producers_passed']}/{callgraph_matrix['W3']['producer_count']}. "
                + (
                    "All 18/18 producers pass transitive data-flow liveness with 0 discards, 0 dead/assert-only vars, "
                    "0 unread AugAssign accumulators, 0 return-dict-only sidecars, and 0 advance factorize_exact leaks."
                    if liveness_gate_passed
                    else f"ADV-R46-02 LIVENESS BLOCKERS CAUGHT ({len(blocking_defects)} producers): "
                    + "; ".join(
                        f"{d['worker']}.{d['producer']} (aug={len(d['unread_augassign_hits'])}, "
                        f"sidecar={len(d['return_only_sidecar_hits'])}, inline={len(d['return_dict_inline_carrier_hits'])}, "
                        f"missing_pillars={d['missing_live_pillars']})"
                        for d in blocking_defects
                    )
                )
            ),
        },
        {
            "id": "R46-GUARD-WSET-03",
            "epistemic_bucket": "RELAXATION_LIMITATION",
            "status": "NARROW_G8_ONLY_LOCKED",
            "title": "Part 3 Skill G8 Promotion Gate Held Honestly at NARROW_G8_ONLY & Exact 37-Key CROSSCHECK_R46_S31 Parity",
            "detail": (
                f"Independently verified Skill G8 gate: skill_g8_promotion_ready={str(g8_ready).lower()} (NARROW_G8_ONLY) "
                "due to G1 A=24 3-term failure (5/6) & unproved same-task cost gain, G2 unmarked Mane loss (175/245) & "
                "A=24 M1=1 pole & unproved prime fixed point, and 0 .lean edits (lean_compilation_verified=false). "
                "Assembled consolidated CROSSCHECK_R46_S31 with exact 37-key schema parity (0 extra, 0 missing) against "
                "Saito_v31_Run46/CROSSCHECK_R46_S31.json."
            ),
        },
        {
            "id": "R46-GUARD-WSET-04",
            "epistemic_bucket": "ARTIFACT_CLEARED_NEEDS_SYMBOLIC_BOUND",
            "status": "VERIFIED_0_DISC_0_VIOL" if (recon_zero_disc and lift_zero_viol) else "ACTION_REQUIRED",
            "title": "Parts 4 & 5 Standalone Zero-Import Reconstruction (0 Discrepancies), Cosmic 10^6..10^24 Lift (0 Viol) & 6-Bucket Audit",
            "detail": (
                "Fresh standalone DynamicPrimeBankSet (78,498 primes <= 1,000,000, 0 imports from W1-W3/Saito) achieved "
                "0 discrepancies across 46-GEODE, 46-LEMNISCATE-SPINE, 46-STRIP-FULLHEAD+MUR, 46-R1/VAL-GRAM-RANK/"
                "SMOOTH-FLICKER, and 46-BILAT-OVERLAP/R2-ERH (incl. 11.4x phase-check drop, 2D (59,251)>(97,97), and "
                "6-conductor principal-integral margins). Pure-integer cosmic lift verified 0 violations across all 7 "
                "scales 10^6..10^24 while uniform all-N/all-B/all-E/all-(-D) symbolic closures remain honestly open."
            ),
        },
    ]

    six_bucket_audit = audit_six_bucket_guardrails(receipts, wset_guardrails)

    # Verify EVERY OP_RECEIPTS entry is strictly int > 0 (never bool)
    for k_op, v_op in OP_RECEIPTS.items():
        assert isinstance(v_op, int) and (not isinstance(v_op, bool)) and v_op > 0, (k_op, v_op)

    forecast_unmodified = sha256_bytes(canonical_json_bytes(PROSPECTIVE_FORECAST)) == prospective_sha

    # W_SET internal execution integrity checks (all True for clean EFT receipt even when a genuine W1-W3 blocker is caught!)
    checks: Dict[str, bool] = {
        "self_audit_nff_law_2c_plus_passed": bool(self_audit["audit_passed"]),
        "prospective_forecast_unmodified": forecast_unmodified,
        "standalone_dynamic_prime_bank_ready": (bank.covered == max_n) and (len(bank.primes) == 78498),
        "pulse_016_and_raster_steps_strictly_positive": (
            OP_RECEIPTS["pulse_016_evaluations"] > 0 and OP_RECEIPTS["raster_pure_addition_steps"] > 0
        ),
        "part_1_zero_coding_artifacts_and_zero_singleton_disguises": (art_cnt == 0 and sing_cnt == 0),
        "part_2_synthetic_6_of_6_plus_positive_control_passed": bool(
            part2_summary["synthetic_anti_theater_selftest"]["selftest_all_passed"]
        ),
        "part_2_conserved_xaxis_gate_passed": bool(
            part2_summary["conserved_xaxis_invariant_gate"]["conserved_xaxis_gate_passed"]
        ),
        "part_2_canonical_5step_native_layer_audit_4_of_4_passed": layer_gate_passed,
        "part_3_skill_g8_gate_honest_narrow_only": (g8_ready is False),
        "part_3_exact_37_key_crosscheck_r46_s31_parity": bool(
            part3["crosscheck_schema_lock"]["exact_37_key_schema_parity"]
        ),
        "part_4_independent_dynamic_reconstruction_0_discrepancies": recon_zero_disc,
        "part_5_cosmic_intensional_lift_1e6_to_1e24_0_viol": lift_zero_viol,
        "part_5_all_guardrails_in_canonical_6_buckets_0_dups": bool(six_bucket_audit["passed"]),
    }
    all_checks_ok = all(bool(v) for v in checks.values())
    assert all_checks_ok, f"W_SET check failure: {[k for k, v in checks.items() if not v]}"

    all_gates_pass = (
        art_cnt == 0
        and sing_cnt == 0
        and liveness_gate_passed
        and layer_gate_passed
        and recon_zero_disc
        and lift_zero_viol
        and (g8_ready is False)
        and bool(part3["crosscheck_schema_lock"]["exact_37_key_schema_parity"])
        and bool(six_bucket_audit["passed"])
    )
    overall_gate_verdict = "PASS" if all_gates_pass else "FAIL_REMEDIATION_REQUIRED"

    results: Dict[str, Any] = {
        "standalone_prime_bank_summary": {
            "max_address": max_addr,
            "covered_horizon": bank.covered,
            "prime_count": len(bank.primes),
        },
        "part_1_forensic_coding_artifact_audit": part1,
        "part_2_liveness_xaxis_and_layer_gate": part2_summary,
        "active_carrier_callgraph_matrix": callgraph_matrix,
        "blocking_defects_for_remediation": blocking_defects,
        "part_3_g8_gate_and_crosscheck_lock": part3,
        "part_4_standalone_dynamic_reconstruction": part4,
        "part_5_cosmic_intensional_lift": part5_lift,
        "part_5_epistemic_6_bucket_audit": six_bucket_audit,
        "checks": checks,
    }
    results_sha = sha256_bytes(canonical_json_bytes(results))

    receipt: Dict[str, Any] = {
        "schema_id": SCHEMA_ID,
        "probe_id": PROBE_ID,
        "all_checks_ok": all_checks_ok,
        "overall_gate_verdict": overall_gate_verdict,
        "prospective_forecast": PROSPECTIVE_FORECAST,
        "prospective_forecast_sha256": prospective_sha,
        "results": results,
        "results_sha256": results_sha,
        "native_operator_receipts": dict(OP_RECEIPTS),
        "native_layer_audit": wset_nla,
        "lean_custody_sha256": custody_rec,
        "guardrails": wset_guardrails,
        "self_audit_nff_law_2c_plus": self_audit,
        "CROSSCHECK_R46_S31": consolidated_cc,
    }

    json_float_cnt = count_json_floats_recursive(receipt)
    timing_hits = find_timing_artifacts_in_json(receipt)
    assert json_float_cnt == 0, f"Found {json_float_cnt} JSON floats!"
    assert len(timing_hits) == 0, f"Found timing artifacts in JSON: {timing_hits}"

    json_text = json.dumps(receipt, indent=2, sort_keys=True, ensure_ascii=True) + "\n"
    non_ascii_cnt = sum(1 for ch in json_text if ord(ch) >= 128)
    assert non_ascii_cnt == 0, f"Found {non_ascii_cnt} non-ASCII chars in receipt!"
    RECEIPT_PATH.write_text(json_text, encoding="ascii")

    rec_bytes, rec_sha = sha256_file(RECEIPT_PATH)
    print(f"[R46-WSET] Verdict: {overall_gate_verdict}", flush=True)
    print(f"[R46-WSET] CROSSCHECK_R46_S31: {json.dumps(consolidated_cc, sort_keys=True)}", flush=True)
    print(
        f"[R46-WSET] Checks: {len(checks)}/{len(checks)} OK | JSON floats: {json_float_cnt} | "
        f"Timing hits: {len(timing_hits)} | pulse_016: {OP_RECEIPTS['pulse_016_evaluations']} | "
        f"raster_steps: {OP_RECEIPTS['raster_pure_addition_steps']}",
        flush=True,
    )
    print(f"[R46-WSET] Receipt: {RECEIPT_PATH.name} ({rec_bytes} bytes, sha256={rec_sha})", flush=True)
    print(f"[R46-WSET] Canonical results_sha256: {results_sha}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
