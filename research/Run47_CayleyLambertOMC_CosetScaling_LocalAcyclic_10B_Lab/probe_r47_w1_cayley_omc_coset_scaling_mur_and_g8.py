#!/usr/bin/env python3
"""Run 47 Worker W1 (`47-CAYLEY-OMC`, `47-TYPED-CHIRAL-POWERQR`, `47-COSET-SCALING`,
`47-G8-FLOG`, and `47-LEG-QUAD` Correlated MUR Non-Singleton Macro-Blocks).

Deliverables (strictly 2 files inside this lab directory; ZERO edits outside it):
  1. probe_r47_w1_cayley_omc_coset_scaling_mur_and_g8.py
  2. r47_w1_cayley_omc_coset_scaling_mur_and_g8_receipt.json

Tracks:
  1. `47-CAYLEY-OMC` (Base, 0 runtime common-divisor loops):
       - 4-way exact cleared-denominator rational identity for y = s*p/(s+p)^2 and exact
         lower-arm fraction u = s/(s+p) = (1-t)/2 = x/(1+x) = lam/(2*(1+lam)),
         u*(1-u) = y = (1-t^2)/4 = x/(1+x)^2 = lam*(lam+2)/(4*(1+lam)^2) = mu/(2*(1+mu));
       - Lambert quadratic 1 - z + y*z^2 = 0 with roots z1 = E/p = 1+x, z2 = E/s,
         Lambert branch x = 1/(k-1) for k = 2..5, and midpoint double root s = p (y = 1/4, z = 2);
       - Shared square absorber & omc_product_valuation_split strictly via #049 valuation registers;
       - Composite-modulus negative control s=5, p=15, E=20, W=75, Z=10 mod 25 (spurious root);
       - Directional Fuss-Catalan recurrence N_{k+2}^+- = E*N_{k+1}^+- - W*N_k^+- with
         N_3^+ + N_3^- = E*W and N_3^+ - N_3^- = 2*r*W;
       - Unified Legendre discriminant Z^2 - T*Z + b*c*n = 0 (Delta = (c*q - b*u)^2) and explicit
         p | b*c, p nmid n branch guards across all 3 divisibility subcases.
  2. `47-TYPED-CHIRAL-POWERQR` (Round 1 independent strict NFF-LAW-2c+ replay):
       - All 18,432 affine intersection cases via zero-Euclidean prime-power CRT
         (untyped wrong 6,765, naive halving wrong 3,553, unequal chiral 3,168, 14,077 QR checks),
         mod-30 chi4-flip (11 == 41 mod 30) vs mod-24 chi4 lock;
       - Guarded Power-QR Carry (2,138 checks, 1,076 square-guard locked with 0 exceptions,
         444 unmodified exchange failures among 1,062 outside), negative control n=63, d=8,
         2,520 cosmic 10^24 + 1 power-grid transport checks, and 1,920 mod-24 square quotient checks.
  3. `47-COSET-SCALING` (Round 2 Factorial-Primorial Coset Scaling Spine):
       - A_N = Gamma_N * W_N and disjoint unit-coset lift U_{A_N} = union_{j=0}^{Gamma_N-1}(j*W_N + U_{W_N});
       - Sharp maximal square-invariant lift (a + j*W_N)^2 == a^2 (mod 4*W_N) across N = 2..11 plus
         exact sharpness counterexamples mod 8*W_N and mod p*W_N for every odd prime p | Gamma_N;
       - Unified anchor divisibility chain W_N | 4*W_N | A*(N, B) | N! for N >= 2*B, B >= 4 plus
         sharpness control A*(4, 4) = 72 nmid 24 = 4!;
       - Multi-offset overlap K_W(H) and K_A(H) = Gamma_N * K_W(H) for |H| = 2..5 (incl. colliding
         and obstructing phases), intervening-composite bridge Gamma_q = Gamma_p * prod_{p<k<q} k,
         prime-power lock (30+4=34 vs 120+4=124), affine P_{n+1} clock t(c) = Gamma^-1*(-a*W^-1 - c) mod q
         (verifying (120, 7, 1) -> {721, 511, 301, 91}), and 30+1=31 vs 120+1=121=11^2 guard.
  4. `47-G8-FLOG` (Full Skill G8 Gate) & `47-LEG-QUAD` (Correlated MUR Non-Singleton Macro-Blocks):
       - 1-step Quartic Geode fLog inverse chart closing ALL 6/6 anchors A in {24..9699690} (incl. A=24)
         to certified width <= 10^-18, with honest apples-to-apples primitive int op-count comparison
         against 16-term directed atanh bisection, adaptive atanh bisection, and Newton-atanh;
       - Honest live prime-carrier fixed-point test preserving 175/245 marked Mane & A=24 M1=1 pole;
       - Correlated MUR + 4*W_N + Z^2 - T*Z + b*c*n = 0 strictly non-singleton macro-blocks on N = 10^6
         (q_curv = 15,811 split, singleton_cells_counted == 0 asserted everywhere, full transparent
         internal op accounting), plus preserved Zone-3 N=100k (+126 floor) and Challenger N=104,300 controls.

Strict NFF-LAW-2c+ & ADV-R46-02 Contract:
  - Pure Python-3 stdlib ONLY (`ast`, `collections`, `hashlib`, `json`, `os`, `pathlib`, `sys`, `typing`).
  - Run strictly with `python3 -B` (0 __pycache__).
  - ZERO inexact real numbers, ZERO `/`, ZERO `**`, ZERO `pow`, ZERO Euclidean `while`,
    ZERO stepped slices, ZERO non-ASCII bytes, ZERO timing/date/ISO fields, ZERO dead functions,
    4-pillar live-sink carrier usage on EVERY `advance_*` and `run_track_*`.
"""
from __future__ import annotations

import ast
from collections import Counter, deque
import hashlib
import json
import os
from pathlib import Path
import sys
from typing import Any, Dict, Iterable, List, Optional, Sequence, Set, Tuple

if not sys.dont_write_bytecode:
    raise RuntimeError("NFF-LAW-2c+ violation: run strictly with `python3 -B` (zero __pycache__).")


# =============================================================================
# 0. Paths, Constants, Lean Custody Registry & Sealed Prospective Forecast
# =============================================================================

SCRIPT_PATH = Path(__file__).resolve()
LAB_DIR = SCRIPT_PATH.parent
EFT_ROOT = LAB_DIR.parent.parent
RECEIPT_PATH = Path(os.path.join(str(LAB_DIR), "r47_w1_cayley_omc_coset_scaling_mur_and_g8_receipt.json"))

SCHEMA_ID = "run47_w1_cayley_omc_coset_scaling_mur_and_g8_v1"
PROBE_ID = "R47-W1"

CHALLENGER_N: int = 104300
CHALLENGER_TARGET_X: int = 10878594697
CHALLENGER_TARGET_Q: int = 3889
CHALLENGER_TARGET_U: int = 2797273
CHALLENGER_TARGET_TILE_LO: int = 10878594680

DYADIC_BITS: int = 100
DYADIC_Q: int = 1 << DYADIC_BITS
CHUNK_BITS: int = 131072
CHUNK_MASK: int = (1 << CHUNK_BITS) - 1

CANONICAL_EPISTEMIC_BUCKETS: Tuple[str, ...] = (
    "ALL_SCALE_SET_THEOREM",
    "ADVANCE_ZERO_ENUM_BOUND",
    "ADVANCE_PARTIALLY_ENUMERATED_BOUND",
    "RELAXATION_LIMITATION",
    "ARTIFACT_CLEARED_NEEDS_SYMBOLIC_BOUND",
    "GENUINE_OBSTRUCTION_CONFIRMED",
)

CUSTODY_FILES: Dict[str, str] = {
    "010_coord_grid": os.path.join("Topologies", "CoordinateGridTopology.lean"),
    "013_wave_shear_guard": os.path.join("Topologies", "FiveUP_WaveShear_Quotient_CRT_BridgeGuard.lean"),
    "026_indexed_rsc": os.path.join("ExactSpecies", "RSC_canonicalDefinitions.lean"),
    "027_exact_species_14": os.path.join("ExactSpecies", "ExactSpecies_canonicalDefinitions.lean"),
    "049_burau_gap_rep": os.path.join("FTDM_Orthogonal_WaveModulator", "BurauGapRepresentation.lean"),
    "067_omc5iber": os.path.join("Operations", "OMC", "OMC5iBER_Definition.lean"),
    "068_omc_pairwise": os.path.join("Operations", "OMC", "OMCPairwiseOperations.lean"),
    "reciprocity_rules": os.path.join("Operations", "ReciprocityRules", "ReciprocityRules.lean"),
    "cayley_triangles_pyelotomy": os.path.join("Goldbach", "CayleyTrianglesPyelotomy.lean"),
    "complex_omc_3d_inv": os.path.join(
        "Goldbach", "Research", "PairedContinuation", "ComplexOMCAndRational3DInversionBridge.lean"
    ),
    "43_m1a_geode_mane_lemniscate": os.path.join(
        "Goldbach", "Research", "PairedContinuation", "CancellationCenteredGeodeMarkedManeAndLemniscateSpineBridge.lean"
    ),
    "factorial_primorial_gen": os.path.join("PrimePulseGenerator", "FactorialPrimorialGeneratorSource.lean"),
    "factorial_primorial_lighthouse": os.path.join("FlickerWaveform", "FactorialPrimorial_Anchor_Lighthouse.lean"),
    "prefix_coset_def": os.path.join("FlickerWaveform", "PrefixCoset_Definition.lean"),
    "pn_plus_one_evolution": os.path.join("FlickerWaveform", "Evolution", "PnPlusOneFlickerEvolution.lean"),
    "165_physical_support": os.path.join("LimitsAndBounds", "PrimeGaps", "PhysicalSupportAndPointwiseFlicker.lean"),
    "167_minimal_lock_gram": os.path.join(
        "LimitsAndBounds", "PrimeGaps", "MinimalAnchorValuationLockAndMirroredGramBridge.lean"
    ),
    "169_mirrored_gram_prefix_surface": os.path.join(
        "LimitsAndBounds", "PrimeGaps", "MirroredGramRankCollapseCofactorHorizonAndPrefixSurfaceBridge.lean"
    ),
}

PROSPECTIVE_FORECAST: Dict[str, Any] = {
    "probe_id": PROBE_ID,
    "schema_id": SCHEMA_ID,
    "worker": "worker_r47_w1",
    "run": "Run47",
    "tracks": [
        "47-CAYLEY-OMC",
        "47-TYPED-CHIRAL-POWERQR",
        "47-COSET-SCALING",
        "47-G8-FLOG",
        "47-LEG-QUAD",
    ],
    "contract": {
        "nff_law_2c_plus": True,
        "pure_stdlib_whitelist_only": True,
        "zero_inexact_reals_code_and_json": True,
        "zero_truediv_pow_euc_while_stepped_slice": True,
        "zero_non_ascii_code_and_json": True,
        "zero_clock_or_iso_fields_in_json": True,
        "adv_r46_02_key_sensitive_4pillar_liveness_enforced": True,
        "zero_transitive_factorize_in_advance": True,
        "zero_dead_functions": True,
        "dynamic_prime_bank_from_isqrt": True,
    },
    "track_1_cayley_omc_plan": {
        "identities": [
            "4-way exact rational ratio y = s*p/(s+p)^2 and lower-arm u = s/(s+p) = lam/(2*(1+lam))",
            "Lambert quadratic 1 - z + y*z^2 = 0 (z1 = E/p, z2 = E/s), k=2..5 branch, midpoint double root",
            "shared square absorber and omc_product_valuation_split via #049 valuation registers (0 common-divisor loops)",
            "composite mod-25 negative control (s=5, p=15, E=20, W=75, Z=10)",
            "directional Fuss-Catalan recurrence N_{k+2}^+- = E*N_{k+1}^+- - W*N_k^+-",
            "unified Legendre discriminant Z^2 - T*Z + b*c*n = 0 and p | b*c, p nmid n guards",
        ],
    },
    "track_2_typed_chiral_powerqr_plan": {
        "affine_cases": 18432,
        "expected_untyped_wrong": 6765,
        "expected_halve_wrong": 3553,
        "expected_unequal_chiral": 3168,
        "expected_qr_checks": 14077,
        "power_qr_exchange_checks": 2138,
        "power_grid_transport_checks": 2520,
        "mod24_square_quotient_checks": 1920,
    },
    "track_3_coset_scaling_plan": {
        "n_range_square_inv": [2, 11],
        "sharpness_controls": ["8*W_N failure", "p*W_N odd prime p | Gamma_N failure", "A*(4,4)=72 nmid 24=4!"],
        "multi_offset_sizes": [2, 3, 4, 5],
        "affine_pn1_clock_spot": {"A": 120, "W": 30, "Gamma": 4, "q": 7, "a": 1, "expected_hits": [721, 511, 301, 91]},
        "void_vs_prime_control": {"prime": 31, "composite_sq": 121},
    },
    "track_4_g8_flog_and_leg_quad_plan": {
        "g8_flog_anchors": [24, 210, 2310, 30030, 510510, 9699690],
        "g8_expected_flog_all6_le_1e18": True,
        "g8_expected_beats_atanh_same_task_ops": True,
        "g8_expected_live_carrier_fixed_point_law": False,
        "leg_quad_N1M_honest_expectation": (
            "Strict pre-widening non-singleton correlated MUR (admitting ONLY blocks where every active "
            "hyperbola arc has natural n_st >= 2 or empty hyperbola, with strict_mur_widened_1to2_cells == 0 "
            "and sound marginal block fallback cap_b on all blocks containing any n_st == 1 arc) replaces "
            "strict-eligible blocks above q_curv = 15,811 with 0 block violations and live singleton_cells_counted == 0; "
            "both the below-q_curv curvature wall (1,294 marginal cap > R = 278) and above-wall rational-slope "
            "mismatch keep N=1M honestly saturated at cap/R = 278/278, floor = 0, breaks_saturation = False "
            "(RELAXATION_LIMITATION)."
        ),
        "preserved_controls": ["Zone-3 N=100k floor >= +126 (0 singletons)", "Challenger N=104,300 tile 0 viol"],
    },
}


# =============================================================================
# 1. Native Operator Receipt Counters & Pure-Integer Exact Arithmetic Core
# =============================================================================

OP_RECEIPTS: Dict[str, int] = {
    "isqrt_int_calls": 0,
    "ipow_calls": 0,
    "ipow_mod_calls": 0,
    "pulse_016_evaluations": 0,
    "fraction_pair_ops": 0,
    "raster_pure_addition_steps": 0,
    "qr_grid_010_013_evals": 0,
    "qr_arith_ops": 0,
    "wheel_product_lift_checks": 0,
    "depth_pulse_049_evals": 0,
    "depth_band_049_evals": 0,
    "band_pass_049_evals": 0,
    "proper_flicker_165_evals": 0,
    "active_switch_165_evals": 0,
    "exact_species_14_classifications": 0,
    "hadamard_intersections": 0,
    "hadamard_poly_ops": 0,
    "cayley_lambert_checks": 0,
    "typed_chiral_crt_checks": 0,
    "power_qr_carry_checks": 0,
    "coset_scaling_checks": 0,
    "g8_flog_geode_ops": 0,
    "lattice_floor_sum_steps": 0,
    "fullhead_phase_mask_ops": 0,
    "mur_transport_rail_ops": 0,
    "self_audit_checks": 0,
}

PosPoly = Dict[Tuple[int, int], int]
RatPair = Tuple[int, int]
DyadicIv = Tuple[int, int]


def canonical_json_bytes(obj: Any) -> bytes:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("ascii")


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> Tuple[int, str]:
    raw = path.read_bytes()
    return len(raw), sha256_bytes(raw)


def bisect_left_int(arr: Sequence[int], x: int) -> int:
    lo = 0
    hi = len(arr)
    while lo < hi:
        mid = (lo + hi) >> 1
        if arr[mid] < x:
            lo = mid + 1
        else:
            hi = mid
    return lo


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
    """Exact pure-integer floor(sqrt(n)) via Newton iteration (0 math, 0 inexact reals)."""
    OP_RECEIPTS["isqrt_int_calls"] += 1
    assert isinstance(n, int) and (not isinstance(n, bool)) and n >= 0
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            return x
        x = y


def ceil_isqrt_int(n: int) -> int:
    if n <= 0:
        return 0
    r = isqrt_int(n)
    return r if r * r == n else (r + 1)


def ceil_div_int(a: int, b: int) -> int:
    assert b > 0
    return -((-a) // b)


def ipow(base: int, exp: int) -> int:
    """Exact integer exponentiation via repeated squaring (0 `**`, 0 `pow`)."""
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
    """Exact modular exponentiation strictly via `*` and `%` (0 `pow`, 0 `**`)."""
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


def floor_root_k(n: int, k: int) -> int:
    assert n >= 0 and k >= 1
    if n < 2 or k == 1:
        return n
    if k == 2:
        return isqrt_int(n)
    if k == 4:
        return isqrt_int(isqrt_int(n))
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


def b_pulse_z(n: int, divisor: int) -> int:
    """#016 exact integer-division divisibility pulse: 1 iff divisor | n, else 0.
    Strictly the ONLY site incrementing OP_RECEIPTS['pulse_016_evaluations'].
    """
    OP_RECEIPTS["pulse_016_evaluations"] += 1
    assert divisor >= 1
    return n // divisor - (n - 1) // divisor


def fp_make(num: int, den: int) -> RatPair:
    OP_RECEIPTS["fraction_pair_ops"] += 1
    assert isinstance(num, int) and (not isinstance(num, bool))
    assert isinstance(den, int) and (not isinstance(den, bool)) and den > 0
    return (num, den)


def fp_dict(num: int, den: int) -> Dict[str, int]:
    rp = fp_make(num, den)
    return {"num": rp[0], "den": rp[1]}


def fp_eq(a: RatPair, b: RatPair) -> bool:
    OP_RECEIPTS["fraction_pair_ops"] += 1
    return a[0] * b[1] == b[0] * a[1]


def fp_fmt(a: RatPair, digits: int = 4) -> str:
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


def iv_rat(num: int, den: int = 1) -> DyadicIv:
    assert den > 0
    return ((num * DYADIC_Q) // den, ceil_div_int(num * DYADIC_Q, den))


def iv_pos_add(a: DyadicIv, b: DyadicIv, ops: List[int]) -> DyadicIv:
    ops[2] += 2
    return (a[0] + b[0], a[1] + b[1])


def iv_sub_gen(a: DyadicIv, b: DyadicIv, ops: List[int]) -> DyadicIv:
    ops[2] += 2
    return (a[0] - b[1], a[1] - b[0])


def iv_pos_mul(a: DyadicIv, b: DyadicIv, ops: List[int]) -> DyadicIv:
    ops[0] += 2
    ops[1] += 2
    return ((a[0] * b[0]) // DYADIC_Q, ceil_div_int(a[1] * b[1], DYADIC_Q))


def iv_pos_div_int(a: DyadicIv, d_int: int, ops: List[int]) -> DyadicIv:
    assert d_int > 0
    ops[1] += 2
    return (a[0] // d_int, ceil_div_int(a[1], d_int))


def iv_pos_div(a: DyadicIv, b: DyadicIv, ops: List[int]) -> DyadicIv:
    assert b[0] > 0
    ops[0] += 2
    ops[1] += 2
    return ((a[0] * DYADIC_Q) // b[1], ceil_div_int(a[1] * DYADIC_Q, b[0]))


def build_prime_bank_pure_addition(limit: int) -> List[int]:
    """Native pure-addition RASTER prime generator up to `limit` (0 fixed caps, 0 stepped slices)."""
    if limit < 2:
        return []
    comp_flags = bytearray(limit + 1)
    comp_flags[0] = 1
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


class DynamicPrimeBank:
    """Dynamically grown EFT prime bank sized strictly from `isqrt_int(max_address)`."""

    def __init__(self) -> None:
        self.primes: List[int] = []
        self.prime_set: Set[int] = set()
        self.covered: int = 1
        self.small_limit: int = 0
        self.small_primes: List[int] = []

    def ensure_for_max_address(self, max_address: int) -> int:
        assert max_address >= 2
        req = isqrt_int(max_address)
        self.ensure_horizon(req)
        return req

    def ensure_horizon(self, horizon: int) -> None:
        if horizon <= self.covered:
            return
        self.primes = build_prime_bank_pure_addition(horizon)
        self.prime_set = set(self.primes)
        self.covered = horizon
        sq_h = isqrt_int(horizon)
        self.small_limit = sq_h
        self.small_primes = self.primes[: bisect_right_int(self.primes, sq_h)]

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

    def next_prime_after(self, bound: int) -> int:
        if bound < 2:
            return 2
        while True:
            idx = bisect_right_int(self.primes, bound)
            if idx < len(self.primes):
                return self.primes[idx]
            self.ensure_horizon(max(bound + 64, self.covered * 2))

    def factorize_exact(self, n: int) -> List[Tuple[int, int]]:
        """Post-open exact factorization (strictly FORBIDDEN inside advance_*!)."""
        assert n >= 1
        if n == 1:
            return []
        sq = isqrt_int(n)
        if sq > self.covered:
            self.ensure_horizon(sq)
        out: List[Tuple[int, int]] = []
        tmp = n
        scan = self.small_primes if sq <= self.small_limit else self.primes
        for p in scan:
            if p * p > tmp:
                break
            if tmp % p == 0:
                exp = 0
                while tmp % p == 0:
                    tmp //= p
                    exp += 1
                out.append((p, exp))
        if tmp > 1:
            out.append((tmp, 1))
        return out

    def are_coprime_prime_scan(self, a: int, b: int) -> bool:
        """Zero-Euclidean coprimality check by prime-factor scan of min(a, b)."""
        assert a >= 0 and b >= 0
        m = b if b <= a else a
        other = a if b <= a else b
        if m == 0:
            return other == 1
        if m == 1:
            return True
        sq_m = isqrt_int(m)
        if sq_m > self.covered:
            self.ensure_horizon(sq_m)
        tmp = m
        scan = self.small_primes if sq_m <= self.small_limit else self.primes
        for p in scan:
            if p * p > tmp:
                break
            if tmp % p == 0:
                if other % p == 0:
                    return False
                while tmp % p == 0:
                    tmp //= p
        if tmp > 1:
            if other % tmp == 0:
                return False
        return True


# =============================================================================
# 2. All 4 Core Native EFT Carrier Pillars & Shared Math Primitives
# =============================================================================

# --- Pillar 1: #010/#013 GridCoord / QRCoordinate / WaveShear ---


def qr_encode(n: int, anchor_a: int) -> Tuple[int, int]:
    OP_RECEIPTS["qr_arith_ops"] += 1
    assert n >= 0 and anchor_a >= 1
    return divmod(n, anchor_a)


def qr_decode(anchor_a: int, coord: Tuple[int, int]) -> int:
    OP_RECEIPTS["qr_arith_ops"] += 1
    assert anchor_a >= 1
    return coord[0] * anchor_a + coord[1]


def qr_mul(anchor_a: int, a: Tuple[int, int], b: Tuple[int, int]) -> Tuple[int, int]:
    OP_RECEIPTS["qr_arith_ops"] += 1
    assert anchor_a >= 1
    q_c, r_c = divmod(a[1] * b[1], anchor_a)
    return (a[0] * b[0] * anchor_a + a[0] * b[1] + b[0] * a[1] + q_c, r_c)


def qr_sub_borrow(anchor_a: int, a: Tuple[int, int], b: Tuple[int, int]) -> Tuple[int, int]:
    OP_RECEIPTS["qr_arith_ops"] += 1
    assert anchor_a >= 1 and qr_decode(anchor_a, b) <= qr_decode(anchor_a, a)
    if b[1] <= a[1]:
        return (a[0] - b[0], a[1] - b[1])
    return (a[0] - b[0] - 1, a[1] + anchor_a - b[1])


def qr_grid(anchor_a: int, divisor_d: int, n: int) -> Tuple[int, int, int, int]:
    """#010/#013 coordinate-complete WaveShearQuotientWitness (t_wave, r_slot, u_cof, rem)."""
    assert anchor_a >= 1 and divisor_d >= 1 and n >= 0
    t_wave, r_slot = divmod(n, anchor_a)
    u_cof, rem = divmod(n, divisor_d)
    assert anchor_a * t_wave + r_slot == n
    assert divisor_d * u_cof + rem == n
    if (anchor_a & 3) == 0:
        assert (n & 3) == (r_slot & 3)
    if n >= 1:
        assert b_pulse_z(n, divisor_d) == (1 if rem == 0 else 0)
    OP_RECEIPTS["qr_grid_010_013_evals"] += 1
    return t_wave, r_slot, u_cof, rem


def native_wheel_product_lift_shear(m: int, p: int, d: int) -> Tuple[int, int, bool]:
    """Exact product-lift shear witness on modulus p * d."""
    assert m >= 0 and p >= 1 and d >= 1
    q_d, r_d = divmod(m, d)
    q_pd, q_rem_p = divmod(q_d, p)
    r_pd = r_d + d * q_rem_p
    assert (p * d) * q_pd + r_pd == m
    divides = (r_d == 0) and (q_rem_p == 0)
    if m >= 1:
        assert b_pulse_z(m, p * d) == (1 if divides else 0)
    OP_RECEIPTS["wheel_product_lift_checks"] += 1
    return q_pd, r_pd, divides


# --- Pillar 2: #049/#165/#166 Flicker / Valuation ---


def depth_pulse_049(p: int, k: int, x: int) -> int:
    """#049 BurauGapRepresentation.depthPulse: 1 iff p^k | x, wired to #016 b_pulse_z."""
    OP_RECEIPTS["depth_pulse_049_evals"] += 1
    assert p >= 2 and k >= 0
    if k == 0 or x == 0:
        return 1
    pk = ipow(p, k)
    ax = -x if x < 0 else x
    return b_pulse_z(ax, pk)


def depth_band(p: int, k: int, x: int) -> int:
    """#049 BurauGapRepresentation.depthBand: B_{p,k}(x) = p * D_{p,k+1}(x) - D_{p,k}(x)."""
    OP_RECEIPTS["depth_band_049_evals"] += 1
    return p * depth_pulse_049(p, k + 1, x) - depth_pulse_049(p, k, x)


def band_pass_049(p: int, k: int, x: int) -> int:
    """#049 exact valuation shell indicator: 1 iff v_p(x) == k."""
    OP_RECEIPTS["band_pass_049_evals"] += 1
    return depth_pulse_049(p, k, x) - depth_pulse_049(p, k + 1, x)


def active_switch_165(u_val: int, b_val: int) -> int:
    """#165 binary onset switch: 1 iff b_val <= u_val, else 0."""
    OP_RECEIPTS["active_switch_165_evals"] += 1
    return 1 if u_val >= b_val else 0


def proper_flicker(q: int, x: int) -> int:
    """#165 ProperFlicker bit: 1 iff q >= 2, q*q <= x, and #016 b_pulse_z(x, q) == 1."""
    OP_RECEIPTS["proper_flicker_165_evals"] += 1
    if q < 2 or active_switch_165(x, q * q) == 0:
        return 0
    return 1 if b_pulse_z(x, q) == 1 else 0


def vp_nat(p: int, x: int) -> int:
    """#166 vpNat: exact p-adic valuation of positive integer x for p >= 2."""
    assert p >= 2 and x >= 1
    e = 0
    tmp = x
    while tmp % p == 0:
        tmp //= p
        e += 1
    return e


def chi4_int(x: int) -> int:
    """Mod-4 Catalan chiral character: +1 for 1 mod 4, -1 for 3 mod 4, 0 for even."""
    r = x & 3
    if r == 1:
        return 1
    if r == 3:
        return -1
    return 0


# --- Pillar 3: Exact Species / RSC (#026/#027, Zero Direct Factoring Inside Classifier!) ---


def rsc_profile(n: int, factors: Sequence[Tuple[int, int]]) -> Tuple[int, int, int, int, int, int, int, int, int]:
    """Canonical #026 IndexedRSC decomposition from explicit (p, e) factors."""
    assert n >= 1
    r_part = 1
    s_part = 1
    c_part = 1
    k_cnt = 0
    j_cnt = 0
    ell_cnt = 0
    s_shared = 0
    b_depth = 0
    big_omega = 0
    for p, e in factors:
        assert p >= 2 and e >= 1
        e_mod2 = e & 1
        e_div2 = e >> 1
        cb = e_mod2 if e_mod2 <= e_div2 else e_div2
        lin = e_mod2 - cb
        sqe = e_div2 - cb
        sqi = 1 if sqe > 0 else 0
        sh = sqi * cb
        assert lin + 2 * sqe + 3 * cb == e
        if lin == 1:
            r_part *= p
        if sqe > 0:
            s_part *= ipow(p, sqe)
        if cb == 1:
            c_part *= p
        k_cnt += lin
        j_cnt += sqi
        ell_cnt += cb
        s_shared += sh
        b_depth += sqe
        big_omega += e
    assert r_part * s_part * s_part * c_part * c_part * c_part == n
    return r_part, s_part, c_part, k_cnt, j_cnt, ell_cnt, s_shared, b_depth, big_omega


def classify_species_14(n: int, factors: Sequence[Tuple[int, int]]) -> Dict[str, Any]:
    """Canonical #026/#027 14-species classifier from explicit (p, e) factors.
    ZERO call to `factorize_exact`: inside `advance_*`, invoked strictly on source primes
    `classify_species_14(q_src, [(q_src, 1)])`; in post-open `run_track_*`, with full factors.
    """
    r_part, s_part, c_part, k_cnt, j_cnt, ell_cnt, s_shared, b_depth, big_omega = rsc_profile(n, factors)
    j0_cnt = j_cnt - s_shared
    a_sq = r_part * c_part
    t_core = s_part * c_part
    assert a_sq * t_core * t_core == n

    if k_cnt == 0 and j_cnt == 0 and ell_cnt == 0:
        sp = "UNIT"
    elif j_cnt == 0 and ell_cnt == 0:
        sp = "P_A" if k_cnt == 1 else "P_B"
    elif k_cnt == 0 and ell_cnt == 0:
        if j_cnt == 1:
            sp = "SQ_A" if b_depth == 1 else "SQ_B"
        else:
            sp = "SQ_SQ"
    elif k_cnt == 0 and j0_cnt == 0:
        if ell_cnt == 1:
            if s_shared == 0:
                sp = "C_A"
            elif b_depth == 1:
                sp = "SQ_A_C_A"
            else:
                sp = "SQ_B_C_A"
        else:
            sp = "C_C"
    elif ell_cnt == 0:
        sp = "P_SQ"
    elif j0_cnt == 0:
        sp = "P_C"
    elif k_cnt == 0:
        sp = "SQ_C"
    else:
        sp = "P_SQ_C"

    OP_RECEIPTS["exact_species_14_classifications"] += 1
    return {
        "species": sp,
        "RSC": (r_part, s_part, c_part),
        "pseudo_RSC": (a_sq, t_core),
        "indexed": (k_cnt, j_cnt, j0_cnt, ell_cnt, ell_cnt - s_shared, s_shared, b_depth),
        "omega": len(factors),
        "Omega": big_omega,
    }


# --- Pillar 4: Sparse W_A Positional Polynomial Hadamard Algebra ---


def pos_poly_from_positions(anchor_a: int, elems: Iterable[int]) -> PosPoly:
    assert anchor_a >= 1
    poly: PosPoly = {}
    for n in elems:
        key = divmod(n, anchor_a)
        poly[key] = poly.get(key, 0) + 1
    OP_RECEIPTS["hadamard_poly_ops"] += 1
    return poly


def pos_poly_to_set(anchor_a: int, poly: PosPoly) -> Set[int]:
    OP_RECEIPTS["hadamard_poly_ops"] += 1
    return {anchor_a * t + r for (t, r), c in poly.items() if c != 0}


def pos_poly_hadamard(p_poly: PosPoly, q_poly: PosPoly) -> PosPoly:
    """Sparse W_A positional Hadamard product (odot) on indicator polynomials."""
    OP_RECEIPTS["hadamard_intersections"] += 1
    OP_RECEIPTS["hadamard_poly_ops"] += 1
    if len(p_poly) <= len(q_poly):
        small, big = p_poly, q_poly
    else:
        small, big = q_poly, p_poly
    out: PosPoly = {}
    for k, v in small.items():
        if k in big:
            prod = v * big[k]
            if prod != 0:
                out[k] = prod
    return out


def pos_poly_diff(p_poly: PosPoly, q_poly: PosPoly) -> PosPoly:
    OP_RECEIPTS["hadamard_poly_ops"] += 1
    out: PosPoly = {}
    for k, v in p_poly.items():
        nv = v - v * q_poly.get(k, 0)
        if nv != 0:
            out[k] = nv
    return out


def pos_poly_eval_1_1(poly: PosPoly) -> int:
    OP_RECEIPTS["hadamard_poly_ops"] += 1
    return sum(poly.values())


# --- Shared Anchor, K-orial & Reciprocity Helpers ---


def korial_prod(a_start: int, length: int) -> int:
    """#125/#167 consecutive-product K-orial K(a, L) = prod_{j=0}^{L-1} (a + j)."""
    acc = 1
    for j in range(length):
        acc *= a_start + j
    return acc


def factorial_int(n: int) -> int:
    return korial_prod(1, n)


def primorial_prod(h_bound: int, bank: DynamicPrimeBank) -> int:
    """#167 primorialProd(H) = prod_{p <= H} p."""
    acc = 1
    for p in bank.through(h_bound):
        acc *= p
    return acc


def totient_primorial(h_bound: int, bank: DynamicPrimeBank) -> int:
    """Exact phi(W_H) = prod_{p <= H} (p - 1)."""
    acc = 1
    for p in bank.through(h_bound):
        acc *= p - 1
    return acc


def head_only_minimal_anchor(h_bound: int, b_bound: int, bank: DynamicPrimeBank) -> int:
    """#169 headOnlyMinAnchor A*(H, B) = prod_{p <= H} p^{1 + maxValInRange(p, B)}."""
    assert h_bound >= 1 and b_bound >= 1
    acc = 1
    for p in bank.through(h_bound):
        exp = 1
        pk = p
        while pk <= b_bound:
            exp += 1
            pk *= p
        acc *= ipow(p, exp)
    return acc


def reciprocity_carry(anchor_a: int, u_d: int, u_q: int) -> int:
    """Operations.ReciprocityRules.reciprocityCarry A u_d u_Q = (u_d * u_Q) // A."""
    assert anchor_a >= 1
    return (u_d * u_q) // anchor_a


def zero_fiber_wave_index(anchor_a: int, t_d: int, u_d: int, t_u: int, u_q: int) -> int:
    """Operations.ReciprocityRules.zeroFiberWaveIndex symmetric under (t_d, u_d) <-> (t_u, u_q)."""
    c_val = reciprocity_carry(anchor_a, u_d, u_q)
    return anchor_a * t_d * t_u + t_d * u_q + u_d * t_u + c_val


def prime_power_register(n_val: int, prime_basis: Sequence[int]) -> List[Tuple[int, int]]:
    """Extract [(p, v_p(n_val))] strictly over an explicit source prime basis (0 factorize_exact)."""
    assert n_val >= 1
    out: List[Tuple[int, int]] = []
    rem = n_val
    for p in prime_basis:
        if p * p > rem and rem not in prime_basis:
            break
        if rem % p == 0:
            e = vp_nat(p, rem)
            rem //= ipow(p, e)
            out.append((p, e))
        if rem == 1:
            break
    if rem > 1:
        out.append((rem, 1))
    return out


# =============================================================================
# 3. Track 1 (`47-CAYLEY-OMC` -- 4-Way Identity, Lambert, Absorber, Fuss, Legendre)
# =============================================================================


def advance_cayley_lambert_omc_47(bank: DynamicPrimeBank) -> Dict[str, Any]:
    """Pure-advance verification of Track 1 (`47-CAYLEY-OMC`, 0 runtime common-divisor loops,
    0 `factorize_exact`, live 4-pillar EFT carrier consumption).
    """
    anchor_a = 120
    basis_primes = bank.through(200)
    viol_four_way = 0
    viol_absorber = 0
    viol_legendre = 0
    viol_fuss_mod25 = 0

    # 1.1 4-way exact rational identity & Lambert quadratic 1 - z + y*z^2 = 0
    four_way_checks = 0
    lambert_root_checks = 0
    sample_pairs: List[Tuple[int, int]] = []
    for s_v in range(1, 41):
        for p_v in range(s_v, 61):
            sample_pairs.append((s_v, p_v))
    for extra_pair in ((5, 15), (7, 29), (11, 37), (13, 47), (25, 75), (27, 54), (49, 98), (101, 101)):
        if extra_pair not in sample_pairs:
            sample_pairs.append(extra_pair)

    for s_v, p_v in sample_pairs:
        e_v = s_v + p_v
        d_diff = p_v - s_v
        w_v = s_v * p_v
        # y = s*p / (s+p)^2
        y_pair = fp_make(w_v, e_v * e_v)
        # (1 - t^2)/4 with t = (p - s)/(s + p)
        y_t = fp_make(e_v * e_v - d_diff * d_diff, 4 * e_v * e_v)
        # x / (1 + x)^2 with x = s / p
        y_x = fp_make(s_v * p_v, (p_v + s_v) * (p_v + s_v))
        # mu / (2*(1 + mu)) with mu = 2*s*p / (s^2 + p^2)
        s2_p2 = s_v * s_v + p_v * p_v
        y_mu = fp_make(2 * w_v, 2 * (s2_p2 + 2 * w_v))
        if not (fp_eq(y_pair, y_t) and fp_eq(y_pair, y_x) and fp_eq(y_pair, y_mu)):
            viol_four_way += 1
        # When s < p: lam = 2*s / (p - s)
        # Exact lower-arm 4-way identity: u = s/(s+p) = (1-t)/2 = x/(1+x) = lam/(2*(1+lam))
        # Exact quadratic 4-way identity in lam: y = u*(1-u) = lam*(lam+2)/(4*(1+lam)^2)
        if s_v < p_v:
            u_direct = fp_make(s_v, e_v)
            u_t = fp_make(e_v - d_diff, 2 * e_v)
            u_x = fp_make(s_v, p_v + s_v)
            # lam = 2*s / d_diff -> 1 + lam = (d_diff + 2*s)/d_diff = e_v / d_diff
            u_lam = fp_make(2 * s_v, 2 * (d_diff + 2 * s_v))
            y_lam = fp_make(2 * s_v * (2 * s_v + 2 * d_diff), 4 * (d_diff + 2 * s_v) * (d_diff + 2 * s_v))
            if not (
                fp_eq(u_direct, u_t)
                and fp_eq(u_direct, u_x)
                and fp_eq(u_direct, u_lam)
                and fp_eq(y_pair, y_lam)
            ):
                viol_four_way += 1
        # Lambert quadratic 1 - z + y*z^2 = 0 cleared for z1 = E/p = 1 + x and z2 = E/s:
        # 1 - E/p + (W/E^2)*(E^2/p^2) = (p - E + s)/p = 0; cleared: p^2*E^2 - p*E^3 + W*E^2 == 0
        lhs_z1 = p_v * p_v * e_v * e_v - p_v * e_v * e_v * e_v + w_v * e_v * e_v
        lhs_z2 = s_v * s_v * e_v * e_v - s_v * e_v * e_v * e_v + w_v * e_v * e_v
        # Vieta: z1 + z2 = 1/y = E^2/W and z1*z2 = E^2/W, plus discriminant 1 - 4*y = t^2
        vieta_sum_ok = (e_v * s_v + e_v * p_v) == e_v * e_v
        vieta_prod_ok = (e_v * e_v) * w_v == (s_v * p_v) * (e_v * e_v)
        disc_ok = (e_v * e_v - 4 * w_v) == (d_diff * d_diff)
        if lhs_z1 != 0 or lhs_z2 != 0 or (not vieta_sum_ok) or (not vieta_prod_ok) or (not disc_ok):
            viol_four_way += 1
        four_way_checks += 1
        lambert_root_checks += 2

    # Explicit lambda-formula distinction spot witness (s=5, p=15 -> u = 1/4, y = 3/16 != 1/4)
    spot_u_lam = fp_make(2 * 5, 2 * (10 + 10))
    spot_y_lam = fp_make(2 * 5 * (10 + 20), 4 * 20 * 20)
    if (not fp_eq(spot_u_lam, fp_make(1, 4))) or (not fp_eq(spot_y_lam, fp_make(3, 16))):
        viol_four_way += 1

    # Lambert branch x = 1/(k - 1) for k = 2..5 and midpoint double root s = p (k = 2)
    lambert_branch_rows: List[Dict[str, Any]] = []
    for k_br in (2, 3, 4, 5):
        s_b = 1
        p_b = k_br - 1
        e_b = s_b + p_b
        w_b = s_b * p_b
        y_num = k_br - 1
        y_den = k_br * k_br
        # z1 = k / (k - 1), z2 = k
        eq_z1 = (k_br - 1) * (k_br - 1) * y_den - k_br * (k_br - 1) * y_den + y_num * k_br * k_br
        eq_z2 = y_den - k_br * y_den + y_num * k_br * k_br
        disc_num = y_den - 4 * y_num
        is_double = (disc_num == 0) and (k_br == 2)
        if eq_z1 != 0 or eq_z2 != 0 or (w_b * y_den != y_num * e_b * e_b):
            viol_four_way += 1
        if k_br == 2 and (not is_double or (k_br // (k_br - 1) != 2)):
            viol_four_way += 1
        lambert_branch_rows.append(
            {
                "k": k_br,
                "x": fp_dict(1, k_br - 1),
                "y": fp_dict(y_num, y_den),
                "z1": fp_dict(k_br, k_br - 1),
                "z2": fp_dict(k_br, 1),
                "disc_1_minus_4y": fp_dict(disc_num, y_den),
                "midpoint_double_root_z_eq_2": is_double,
            }
        )

    # 1.2 Shared Square Absorber & omc_product_valuation_split (strictly via #049 valuation registers, 0 common-divisor loops)
    val_split_checks = 0
    strict_even_trigger_checks = 0
    absorber_witnesses: List[Dict[str, Any]] = []
    val_pairs = [(s_v, p_v) for s_v in range(1, 41) for p_v in range(s_v, 41)]
    for extra_vp in ((5, 15), (12, 18), (25, 75), (27, 54), (49, 98), (72, 108)):
        if extra_vp not in val_pairs:
            val_pairs.append(extra_vp)
    for s_v, p_v in val_pairs:
        e_v = s_v + p_v
        w_v = s_v * p_v
        # Compute shared square absorber g strictly from prime valuations of (E, W) over basis_primes
        g_abs = 1
        for q_p in basis_primes:
            if q_p > e_v and q_p > w_v:
                break
            vs = vp_nat(q_p, s_v)
            vp_val = vp_nat(q_p, p_v)
            ve = vp_nat(q_p, e_v)
            vw = vp_nat(q_p, w_v)
            if vs + vp_val != vw:
                viol_absorber += 1
            min_sp = vs if vs <= vp_val else vp_val
            min_ew = ve if ve <= (vw >> 1) else (vw >> 1)
            if min_sp != min_ew:
                viol_absorber += 1
            if vw < 2 * ve:
                strict_even_trigger_checks += 1
                if ((vw & 1) != 0) or (vs != (vw >> 1)) or (vp_val != (vw >> 1)):
                    viol_absorber += 1
            if min_ew > 0:
                g_abs *= ipow(q_p, min_ew)
            val_split_checks += 1
        if (e_v % g_abs != 0) or (w_v % (g_abs * g_abs) != 0) or (s_v % g_abs != 0) or (p_v % g_abs != 0):
            viol_absorber += 1
        if (s_v, p_v) in ((5, 15), (12, 18), (25, 75), (27, 54), (49, 98)):
            absorber_witnesses.append(
                {
                    "s": s_v,
                    "p": p_v,
                    "E": e_v,
                    "W": w_v,
                    "shared_square_absorber_g": g_abs,
                    "reduced_s": s_v // g_abs,
                    "reduced_p": p_v // g_abs,
                }
            )

    # 1.3 Composite-Modulus Negative Control: s=5, p=15, E=20, W=75, Z=10 mod 25
    mod25_roots = [z for z in range(25) if (z * z - 20 * z + 75) % 25 == 0]
    spurious_z10_val = 10 * 10 - 20 * 10 + 75
    if (
        spurious_z10_val != -25
        or (spurious_z10_val % 25 != 0)
        or (10 in (5, 15))
        or mod25_roots != [0, 5, 10, 15, 20]
    ):
        viol_fuss_mod25 += 1
    # Reduced mod-5 equation after dividing out shared square absorber g = 5: Z'^2 - 4*Z' + 3 == 0 mod 5
    reduced_mod5_roots = [z for z in range(5) if (z * z - 4 * z + 3) % 5 == 0]
    if reduced_mod5_roots != [1, 3]:
        viol_fuss_mod25 += 1

    # 1.4 Directional Fuss-Catalan Recurrence: N_{k+2}^+- = E*N_{k+1}^+- - W*N_k^+-
    # N_1^+ = s, N_2^+ = W = s*p -> N_k^+ = s * p^{k-1}; N_1^- = p, N_2^- = W -> N_k^- = p * s^{k-1}
    fuss_recurrence_checks = 0
    for s_v, p_v in sample_pairs[:250]:
        if ((p_v - s_v) & 1) != 0:
            continue
        e_v = s_v + p_v
        w_v = s_v * p_v
        r_v = (p_v - s_v) >> 1
        np_seq = [s_v, w_v]
        nm_seq = [p_v, w_v]
        for k_idx in range(3, 10):
            np_nxt = e_v * np_seq[-1] - w_v * np_seq[-2]
            nm_nxt = e_v * nm_seq[-1] - w_v * nm_seq[-2]
            if np_nxt != s_v * ipow(p_v, k_idx - 1) or nm_nxt != p_v * ipow(s_v, k_idx - 1):
                viol_fuss_mod25 += 1
            np_seq.append(np_nxt)
            nm_seq.append(nm_nxt)
            fuss_recurrence_checks += 1
        # Exact N_3^+ + N_3^- == E * W and N_3^+ - N_3^- == 2 * r * W
        if (np_seq[2] + nm_seq[2] != e_v * w_v) or (np_seq[2] - nm_seq[2] != 2 * r_v * w_v):
            viol_fuss_mod25 += 1

    # 1.5 Unified Legendre Discriminant Z^2 - T*Z + b*c*n = 0 & p | b*c, p nmid n guards
    legendre_checks = 0
    bc_guard_witnesses: List[Dict[str, Any]] = []
    for b_v in (1, 2, 3, 4, 6, 8, 12):
        for c_v in (1, 3, 5, 7, 11, 15):
            for q_v in (5, 7, 11, 13, 17):
                for u_v in (q_v, q_v + 6, q_v + 12):
                    n_v = q_v * u_v
                    z1 = c_v * q_v
                    z2 = b_v * u_v
                    t_v = z1 + z2
                    eq1 = z1 * z1 - t_v * z1 + b_v * c_v * n_v
                    eq2 = z2 * z2 - t_v * z2 + b_v * c_v * n_v
                    disc = t_v * t_v - 4 * b_v * c_v * n_v
                    diff_z = z1 - z2
                    if eq1 != 0 or eq2 != 0 or disc != diff_z * diff_z:
                        viol_legendre += 1
                    legendre_checks += 1

    # Explicit 3-subcase p | b*c, p nmid n guards
    guard_cases = (
        ("p_div_c_only", 2, 15, 7, 11, 5),
        ("p_div_b_only", 6, 5, 7, 11, 3),
        ("p_div_both_b_and_c_forces_p_div_T", 6, 15, 7, 11, 3),
    )
    for label_g, b_g, c_g, q_g, u_g, p_g in guard_cases:
        n_g = q_g * u_g
        z1_g = c_g * q_g
        z2_g = b_g * u_g
        t_g = z1_g + z2_g
        p_div_bc = (b_g * c_g) % p_g == 0
        p_nmid_n = (n_g % p_g) != 0
        p_div_t = (t_g % p_g) == 0
        if (not p_div_bc) or (not p_nmid_n):
            viol_legendre += 1
        if label_g == "p_div_c_only":
            if (z1_g % p_g != 0) or (z2_g % p_g == 0) or p_div_t:
                viol_legendre += 1
        elif label_g == "p_div_b_only":
            if (z2_g % p_g != 0) or (z1_g % p_g == 0) or p_div_t:
                viol_legendre += 1
        else:
            if (z1_g % p_g != 0) or (z2_g % p_g != 0) or (not p_div_t):
                viol_legendre += 1
        bc_guard_witnesses.append(
            {
                "case": label_g,
                "b": b_g,
                "c": c_g,
                "q": q_g,
                "u": u_g,
                "n": n_g,
                "p": p_g,
                "T": t_g,
                "Z1_cq": z1_g,
                "Z2_bu": z2_g,
                "disc": t_g * t_g - 4 * b_g * c_g * n_g,
                "p_div_T": p_div_t,
            }
        )

    # Live 4-pillar EFT carrier integration on source primes <= 37 and W = s*p transport (0 factorize_exact)
    src_primes = bank.through(37)
    verified_src: List[int] = []
    mod4_1_src: List[int] = []
    for p_s in src_primes:
        sp_s = classify_species_14(p_s, [(p_s, 1)])
        pf_s = proper_flicker(p_s, p_s * p_s)
        db_s = depth_band(p_s, 0, p_s)
        bp_s = band_pass_049(p_s, 1, p_s)
        c_p = qr_encode(p_s, anchor_a)
        c_sq = qr_mul(anchor_a, c_p, c_p)
        tw_p, rs_p, uc_p, rm_p = qr_grid(anchor_a, p_s, p_s * p_s)
        c_diff = qr_sub_borrow(anchor_a, c_sq, (tw_p, rs_p))
        diff_dec = qr_decode(anchor_a, c_diff)
        if (
            sp_s["species"] == "P_A"
            and pf_s == 1
            and db_s == p_s - 1
            and bp_s == 1
            and uc_p == p_s
            and rm_p == 0
            and diff_dec == 0
        ):
            verified_src.append(p_s)
            if (c_p[1] & 3) == 1:
                mod4_1_src.append(p_s)
        else:
            viol_absorber += 1
    poly_all = pos_poly_from_positions(anchor_a, verified_src)
    poly_m1 = pos_poly_from_positions(anchor_a, mod4_1_src)
    had_inter = pos_poly_eval_1_1(pos_poly_hadamard(poly_all, poly_m1))
    had_diff = pos_poly_eval_1_1(pos_poly_diff(poly_all, poly_m1))
    if had_inter != len(mod4_1_src) or (had_inter + had_diff) != len(verified_src):
        viol_absorber += 1

    OP_RECEIPTS["cayley_lambert_checks"] += four_way_checks + val_split_checks + fuss_recurrence_checks + legendre_checks
    if viol_four_way != 0 or viol_absorber != 0 or viol_legendre != 0 or viol_fuss_mod25 != 0:
        raise ValueError(
            f"Track 1 advance failed: fw={viol_four_way}, abs={viol_absorber}, leg={viol_legendre}, fm={viol_fuss_mod25}"
        )

    return {
        "four_way_and_lambert": {
            "pairs_checked": four_way_checks,
            "lambert_root_checks": lambert_root_checks,
            "lambert_branch_k2_to_5": lambert_branch_rows,
            "lambda_distinction_note": (
                "For lam = 2*s/(p-s), lam/(2*(1+lam)) equals lower-arm ratio u = s/(s+p) = (1-t)/2 = x/(1+x), "
                "whereas y = u*(1-u) = s*p/(s+p)^2 = (1-t^2)/4 = x/(1+x)^2 = lam*(lam+2)/(4*(1+lam)^2) = mu/(2*(1+mu)) "
                "with mu = 2*s*p/(s^2+p^2). Spot (5,15): u = 1/4, y = 3/16."
            ),
            "violations": viol_four_way,
        },
        "shared_square_absorber_and_val_split": {
            "valuation_split_checks": val_split_checks,
            "strict_vw_lt_2ve_even_triggers": strict_even_trigger_checks,
            "absorber_witnesses": absorber_witnesses,
            "violations": viol_absorber,
        },
        "directional_fuss_and_mod25_guard": {
            "fuss_recurrence_checks": fuss_recurrence_checks,
            "mod25_negative_control": {
                "s": 5,
                "p": 15,
                "E": 20,
                "W": 75,
                "spurious_Z": 10,
                "eval_Z2_minus_EZ_plus_W": spurious_z10_val,
                "all_roots_mod25": mod25_roots,
                "reduced_roots_mod5_after_absorber_g5": reduced_mod5_roots,
            },
            "violations": viol_fuss_mod25,
        },
        "unified_legendre_discriminant_and_bc_guard": {
            "quad_checks": legendre_checks,
            "bc_guard_witnesses": bc_guard_witnesses,
            "violations": viol_legendre,
        },
        "carrier_liveness_summary": {
            "verified_source_primes_le37": len(verified_src),
            "hadamard_1mod4_count": had_inter,
            "hadamard_non_1mod4_count": had_diff,
        },
    }


def run_track_cayley_omc_47(bank: DynamicPrimeBank) -> Dict[str, Any]:
    """Track 1 orchestrator: runs `advance_cayley_lambert_omc_47` plus post-open factorization
    cross-checks of shared square absorbers & exact species/RSC + live 4-pillar verification.
    """
    adv = advance_cayley_lambert_omc_47(bank)
    anchor_a = 120
    post_viol = 0
    post_checked = 0
    checked_w_vals: List[int] = []
    even_w_vals: List[int] = []

    for wit in adv["shared_square_absorber_and_val_split"]["absorber_witnesses"]:
        s_v = int(wit["s"])
        p_v = int(wit["p"])
        w_v = int(wit["W"])
        g_abs = int(wit["shared_square_absorber_g"])
        fac_w = bank.factorize_exact(w_v)
        sp_w = classify_species_14(w_v, fac_w)
        tw_w, rs_w, uc_w, rm_w = qr_grid(anchor_a, g_abs * g_abs, w_v)
        c_prod = qr_mul(anchor_a, qr_encode(s_v, anchor_a), qr_encode(p_v, anchor_a))
        c_sub = qr_sub_borrow(anchor_a, c_prod, (tw_w, rs_w))
        zero_dec = qr_decode(anchor_a, c_sub)
        pf_min = proper_flicker(fac_w[0][0], w_v)
        bp_min = band_pass_049(fac_w[0][0], fac_w[0][1], w_v)
        red_coprime = bank.are_coprime_prime_scan(s_v // g_abs, p_v // g_abs)
        if (
            rm_w != 0
            or uc_w != (s_v // g_abs) * (p_v // g_abs)
            or zero_dec != 0
            or pf_min != 1
            or bp_min != 1
            or (not red_coprime)
            or sp_w["Omega"] < 2
        ):
            post_viol += 1
        else:
            checked_w_vals.append(w_v)
            if (w_v & 1) == 0:
                even_w_vals.append(w_v)
        post_checked += 1

    p_all = pos_poly_from_positions(anchor_a, checked_w_vals)
    p_ev = pos_poly_from_positions(anchor_a, even_w_vals)
    ev_cnt = pos_poly_eval_1_1(pos_poly_hadamard(p_all, p_ev))
    odd_cnt = pos_poly_eval_1_1(pos_poly_diff(p_all, p_ev))
    if ev_cnt != len(even_w_vals) or (ev_cnt + odd_cnt) != post_checked or post_viol != 0:
        raise ValueError(f"Track 1 post-open verification failed: viol={post_viol}")

    return {
        "advance": adv,
        "post_open_absorber_parity": {
            "witnesses_checked": post_checked,
            "hadamard_even_W_count": ev_cnt,
            "hadamard_odd_W_count": odd_cnt,
            "violations": post_viol,
        },
        "flags": {
            "cayley47_four_way_ratio_and_lambert_eq_0_viol": (adv["four_way_and_lambert"]["violations"] == 0),
            "cayley47_shared_square_absorber_and_val_split_0_viol": (
                adv["shared_square_absorber_and_val_split"]["violations"] == 0 and post_viol == 0
            ),
            "cayley47_unified_legendre_discriminant_and_bc_guard_0_viol": (
                adv["unified_legendre_discriminant_and_bc_guard"]["violations"] == 0
            ),
            "cayley47_directional_fuss_recurrence_and_mod25_guard_0_viol": (
                adv["directional_fuss_and_mod25_guard"]["violations"] == 0
            ),
        },
    }


# =============================================================================
# 4. Track 2 (`47-TYPED-CHIRAL-POWERQR` -- Zero-Euclidean CRT & Power-QR Carry)
# =============================================================================


def _rail_count_int(a_lo: int, b_hi: int, r_res: int, m_mod: int) -> int:
    if a_lo > b_hi:
        return 0
    val = (b_hi - r_res) // m_mod - (a_lo - 1 - r_res) // m_mod
    return val if val > 0 else 0


def _prime_power_crt_merge(
    congruences: Sequence[Tuple[int, int]],
    reg_cache: Dict[int, List[Tuple[int, int]]],
    prime_basis: Sequence[int],
) -> Optional[Tuple[int, int]]:
    """Zero-Euclidean prime-power CRT merge using #049 valuation registers + Euler ipow_mod."""
    by_prime: Dict[int, List[Tuple[int, int, int]]] = {}
    for res, mod in congruences:
        if mod == 1:
            continue
        facs = reg_cache.get(mod)
        if facs is None:
            facs = prime_power_register(mod, prime_basis)
            reg_cache[mod] = facs
        for p, e in facs:
            pe = ipow(p, e)
            by_prime.setdefault(p, []).append((e, pe, res % pe))

    if not by_prime:
        return (0, 1)

    coprime_constraints: List[Tuple[int, int, int, int]] = []
    prod_m = 1
    for p, lst in by_prime.items():
        best_e = -1
        best_pe = 1
        best_r = 0
        for e, pe, r_pe in lst:
            if e > best_e:
                best_e = e
                best_pe = pe
                best_r = r_pe
        for _, pe, r_pe in lst:
            if (best_r - r_pe) % pe != 0:
                return None
        coprime_constraints.append((p, best_e, best_pe, best_r))
        prod_m *= best_pe

    if len(coprime_constraints) == 1:
        _, _, pe0, r0 = coprime_constraints[0]
        return (r0 % pe0, pe0)

    total_r = 0
    for p, e, pe, r_pe in coprime_constraints:
        m_other = prod_m // pe
        phi_pe = (pe // p) * (p - 1)
        inv_o = ipow_mod(m_other % pe, phi_pe - 1, pe)
        total_r = (total_r + r_pe * m_other * inv_o) % prod_m
    return (total_r, prod_m)


def _affine_phase_no_euc(
    origin: int,
    stride: int,
    r_res: int,
    m_mod: int,
    reg_cache: Dict[int, List[Tuple[int, int]]],
    prime_basis: Sequence[int],
) -> Optional[Tuple[int, int]]:
    """Solve origin + stride * j == r_res (mod m_mod) with ZERO Euclidean while loops."""
    if m_mod == 1:
        return (0, 1)
    facs = reg_cache.get(m_mod)
    if facs is None:
        facs = prime_power_register(m_mod, prime_basis)
        reg_cache[m_mod] = facs
    j_congs: List[Tuple[int, int]] = []
    for p, e in facs:
        v_str = vp_nat(p, stride)
        g_e = v_str if v_str <= e else e
        g_pow = ipow(p, g_e)
        diff = r_res - origin
        if diff % g_pow != 0:
            return None
        rem_e = e - g_e
        if rem_e == 0:
            continue
        q_red = ipow(p, rem_e)
        s_red = stride // g_pow
        phi_red = (q_red // p) * (p - 1)
        inv_s = ipow_mod(s_red % q_red, phi_red - 1, q_red)
        j_r = ((diff // g_pow) * inv_s) % q_red
        j_congs.append((j_r, q_red))
    return _prime_power_crt_merge(j_congs, reg_cache, prime_basis)


def _typed_coset_count_no_euc(
    lo_v: int,
    hi_v: int,
    rails: Sequence[Tuple[int, int]],
    reg_cache: Dict[int, List[Tuple[int, int]]],
    prime_basis: Sequence[int],
    origin: int = 1,
    stride: int = 2,
    extra: Optional[Tuple[int, int]] = None,
) -> int:
    j0 = ceil_div_int(lo_v - origin, stride)
    j1 = (hi_v - origin) // stride
    if j0 > j1:
        return 0
    j_congs: List[Tuple[int, int]] = []
    all_rails = list(rails)
    if extra is not None:
        all_rails.append(extra)
    for r_v, m_v in all_rails:
        ph = _affine_phase_no_euc(origin, stride, r_v, m_v, reg_cache, prime_basis)
        if ph is None:
            return 0
        j_congs.append(ph)
    merged = _prime_power_crt_merge(j_congs, reg_cache, prime_basis)
    if merged is None:
        return 0
    return _rail_count_int(j0, j1, merged[0], merged[1])


def advance_typed_chiral_and_power_qr_47(bank: DynamicPrimeBank) -> Dict[str, Any]:
    """Pure-advance Round 1 verification: 18,432 typed clipped odd/chiral affine cosets
    (ZERO Euclidean while loops, ZERO factorize_exact) + 2,138 Guarded Power-QR Carry checks +
    2,520 cosmic 10^24 + 1 power-grid transport checks + 1,920 mod-24 square quotient checks.
    """
    small_basis = bank.through(47)
    reg_cache: Dict[int, List[Tuple[int, int]]] = {}
    for m_pre in (1, 2, 3, 4, 5, 7, 9, 12, 16, 24, 25, 27):
        reg_cache[m_pre] = prime_power_register(m_pre, small_basis)

    # Pre-cache flat merges & affine phases for the 8 small moduli to run all 18,432 cases in < 0.3 s
    mod_list = (3, 5, 7, 9, 12, 16, 25, 27)
    flat_cache: Dict[Tuple[int, int, int, int], Optional[Tuple[int, int]]] = {}
    typed_cache: Dict[Tuple[int, int, int, int, int], Optional[Tuple[int, int]]] = {}

    def _get_flat(r_v: int, m_v: int, s_v: int, k_v: int) -> Optional[Tuple[int, int]]:
        key = (r_v, m_v, s_v, k_v)
        if key not in flat_cache:
            flat_cache[key] = _prime_power_crt_merge(((r_v, m_v), (s_v, k_v)), reg_cache, small_basis)
        return flat_cache[key]

    def _get_typed_rail(r_v: int, m_v: int, s_v: int, k_v: int, extra_mod4: int) -> Optional[Tuple[int, int]]:
        key = (r_v, m_v, s_v, k_v, extra_mod4)
        if key not in typed_cache:
            rails_in: List[Tuple[int, int]] = [(r_v, m_v), (s_v, k_v)]
            if extra_mod4 != 0:
                rails_in.append((extra_mod4, 4))
            j_congs: List[Tuple[int, int]] = []
            ok_ph = True
            for rv_i, mv_i in rails_in:
                ph = _affine_phase_no_euc(1, 2, rv_i, mv_i, reg_cache, small_basis)
                if ph is None:
                    ok_ph = False
                    break
                j_congs.append(ph)
            typed_cache[key] = _prime_power_crt_merge(j_congs, reg_cache, small_basis) if ok_ph else None
        return typed_cache[key]

    cases_n = 0
    untyped_wrong = 0
    halve_wrong = 0
    unequal_chiral = 0
    qr_comp_checks = 0
    viol = 0
    examples: List[List[int]] = []

    e_targets = (60, 62, 100, 1048, 2012, 2014, 518400, 250000000, 1000000000)
    for e_val in e_targets:
        a_list = (3, 11, 25, max(3, (e_val >> 2) - 41))
        for a_lo in a_list:
            b_list = (min(e_val >> 1, a_lo + 21), min(e_val >> 1, a_lo + 120))
            for b_hi in b_list:
                if b_hi < a_lo:
                    continue
                j0 = ceil_div_int(a_lo - 1, 2)
                j1 = (b_hi - 1) // 2
                odd_xs = [x for x in range(a_lo, b_hi + 1) if (x & 1) == 1]
                for m_v in mod_list:
                    em = e_val % m_v
                    for k_v in mod_list:
                        ek = e_val % k_v
                        for l_bit in (0, 1):
                            r_v = 0 if l_bit == 0 else em
                            for u_bit in (0, 1):
                                s_v = 0 if u_bit == 0 else ek
                                ref_cnt = 0
                                ref_pos = 0
                                ref_neg = 0
                                for x in odd_xs:
                                    if (x % m_v) == r_v and (x % k_v) == s_v:
                                        ref_cnt += 1
                                        if (x & 3) == 1:
                                            ref_pos += 1
                                        else:
                                            ref_neg += 1
                                tr = _get_typed_rail(r_v, m_v, s_v, k_v, 0)
                                cnt = 0 if tr is None else _rail_count_int(j0, j1, tr[0], tr[1])
                                if cnt != ref_cnt:
                                    viol += 1
                                # Direct spot check of uncached _typed_coset_count_no_euc
                                if cases_n < 16:
                                    direct_c = _typed_coset_count_no_euc(
                                        a_lo, b_hi, ((r_v, m_v), (s_v, k_v)), reg_cache, small_basis
                                    )
                                    if direct_c != ref_cnt:
                                        viol += 1
                                fl = _get_flat(r_v, m_v, s_v, k_v)
                                flat_c = 0 if fl is None else _rail_count_int(a_lo, b_hi, fl[0], fl[1])
                                if flat_c != cnt:
                                    untyped_wrong += 1
                                if (flat_c >> 1) != cnt:
                                    halve_wrong += 1
                                tr_p = _get_typed_rail(r_v, m_v, s_v, k_v, 1)
                                tr_n = _get_typed_rail(r_v, m_v, s_v, k_v, 3)
                                pos_c = 0 if tr_p is None else _rail_count_int(j0, j1, tr_p[0], tr_p[1])
                                neg_c = 0 if tr_n is None else _rail_count_int(j0, j1, tr_n[0], tr_n[1])
                                if pos_c != ref_pos or neg_c != ref_neg:
                                    viol += 1
                                if pos_c != neg_c:
                                    unequal_chiral += 1
                                if flat_c != cnt and (flat_c >> 1) != cnt and len(examples) < 5:
                                    examples.append([e_val, a_lo, b_hi, m_v, k_v, l_bit, u_bit, flat_c, cnt, pos_c, neg_c])
                                cases_n += 1

                for x_v in range(a_lo, b_hi + 1, 2):
                    for anchor_q in (6, 12, 24, 30, 120, 210, 2310):
                        c_e = qr_encode(e_val, anchor_q)
                        c_x = qr_encode(x_v, anchor_q)
                        c_ref = qr_sub_borrow(anchor_q, c_e, c_x)
                        if qr_decode(anchor_q, c_ref) != (e_val - x_v):
                            viol += 1
                        if ((c_x[1] & 1) != (x_v & 1)) or ((c_ref[1] & 1) != ((e_val - x_v) & 1)):
                            viol += 1
                        qr_comp_checks += 1

    # Explicit mod-30 chi4-flip control vs mod-24 chi4 lock
    mod30_flip_ok = (11 % 30 == 41 % 30) and (chi4_int(11) == -1) and (chi4_int(41) == 1)
    mod24_lock_ok = all(chi4_int(24 * t_w + r_u) == chi4_int(r_u) for t_w in range(5) for r_u in (1, 5, 7, 11, 13, 17, 19, 23))
    parity_drop_control_ok = (15 % 15 == 30 % 15) and ((15 & 1) != (30 & 1))
    if (not mod30_flip_ok) or (not mod24_lock_ok) or (not parity_drop_control_ok):
        viol += 1
    if (
        cases_n != 18432
        or untyped_wrong != 6765
        or halve_wrong != 3553
        or unequal_chiral != 3168
        or qr_comp_checks != 14077
    ):
        viol += 1

    # 2.2 Guarded Power-QR Carry (2,138 exchange checks + 2,520 cosmic power-grid transport checks)
    ten12 = ipow(10, 12)
    ten24 = ipow(10, 24)
    pqr_tests = 0
    pqr_locked = 0
    pqr_outside = 0
    pqr_nonexchange = 0
    pqr_transport = 0
    for p_v in small_basis:
        for e_v in range(1, 7):
            d_v = ipow(p_v, e_v)
            q_cands = sorted({1, max(1, d_v >> 1), d_v - 1, d_v, d_v + 1, 2 * d_v, ten12})
            for q_v in q_cands:
                rem_cands = sorted({rv for rv in (0, 1, d_v - 1, q_v - 1, q_v) if 0 <= rv < d_v})
                for rem_v in rem_cands:
                    n_v = d_v * q_v + rem_v
                    if divmod(n_v, d_v) != (q_v, rem_v):
                        viol += 1
                    qr_rec = divmod(n_v, q_v)
                    if qr_rec != (d_v + rem_v // q_v, rem_v % q_v):
                        viol += 1
                    direct_ex = qr_rec == (d_v, rem_v)
                    if direct_ex != (rem_v < q_v):
                        viol += 1
                    pqr_tests += 1
                    if d_v * d_v <= n_v:
                        if rem_v >= q_v:
                            viol += 1
                        pqr_locked += 1
                    else:
                        pqr_outside += 1
                        if rem_v >= q_v:
                            pqr_nonexchange += 1
            for anchor_p in (6, 24, 30, 120, 210, 2310, ten12 + 39):
                cd = qr_encode(d_v, anchor_p)
                for u_v in (1, p_v, 24, ten24 + 1):
                    cu = qr_encode(u_v, anchor_p)
                    cm = qr_mul(anchor_p, cd, cu)
                    if cm != qr_encode(d_v * u_v, anchor_p):
                        viol += 1
                    pqr_transport += 1

    # Negative control: n = 63, d = 8 -> QR_8(63) = (7, 7), QR_7(63) = (9, 0)
    neg63_fwd = divmod(63, 8)
    neg63_rec = divmod(63, 7)
    if neg63_fwd != (7, 7) or neg63_rec != (9, 0):
        viol += 1
    if pqr_tests != 2138 or pqr_locked != 1076 or pqr_outside != 1062 or pqr_nonexchange != 444 or pqr_transport != 2520:
        viol += 1

    # 2.3 Mod-24 Square Quotient Transport (1,920 checks across p >= 5 prime <= 300)
    mod24_sq_checks = 0
    u24_rails = (1, 5, 7, 11, 13, 17, 19, 23)
    for p_v in bank.slice_range(3, 300):
        p2 = p_v * p_v
        for r_v in u24_rails:
            for t_v in (0, 1, 10, ten12):
                x_v = 24 * t_v + r_v
                y_v = x_v * p2
                if (y_v % 24 != r_v) or (y_v // 24 != (p2 * t_v + ((p2 - 1) * r_v) // 24)):
                    viol += 1
                mod24_sq_checks += 1
    if mod24_sq_checks != 1920:
        viol += 1

    # Live 4-pillar EFT carrier integration on source primes <= 47 and cosmic 24-grid transport (0 factorize_exact)
    verified_p47: List[int] = []
    mod4_3_p47: List[int] = []
    for p_s in small_basis:
        sp_s = classify_species_14(p_s, [(p_s, 1)])
        pf_s = proper_flicker(p_s, p_s * p_s)
        db_s = depth_band(p_s, 0, p_s)
        tw_s, rs_s, uc_s, rm_s = qr_grid(24, p_s, p_s * p_s)
        if sp_s["species"] == "P_A" and pf_s == 1 and db_s == p_s - 1 and uc_s == p_s and rm_s == 0 and (24 * tw_s + rs_s == p_s * p_s):
            verified_p47.append(p_s)
            if chi4_int(p_s) == -1:
                mod4_3_p47.append(p_s)
        else:
            viol += 1
    poly_p47 = pos_poly_from_positions(24, verified_p47)
    poly_m3 = pos_poly_from_positions(24, mod4_3_p47)
    had_m3_cnt = pos_poly_eval_1_1(pos_poly_hadamard(poly_p47, poly_m3))
    had_non_m3 = pos_poly_eval_1_1(pos_poly_diff(poly_p47, poly_m3))
    if had_m3_cnt != len(mod4_3_p47) or (had_m3_cnt + had_non_m3) != len(verified_p47):
        viol += 1

    OP_RECEIPTS["typed_chiral_crt_checks"] += cases_n + qr_comp_checks
    OP_RECEIPTS["power_qr_carry_checks"] += pqr_tests + pqr_transport + mod24_sq_checks
    if viol != 0:
        raise ValueError(f"Track 2 advance failed with {viol} violations")

    return {
        "typed_chiral_affine_cosets": {
            "cases": cases_n,
            "untyped_wrong": untyped_wrong,
            "halve_wrong": halve_wrong,
            "unequal_chiral_populations": unequal_chiral,
            "complementary_qr_checks": qr_comp_checks,
            "mod30_chi4_flip_control_ok": mod30_flip_ok,
            "mod24_chi4_lock_ok": mod24_lock_ok,
            "parity_drop_15_30_control_ok": parity_drop_control_ok,
            "examples": examples,
        },
        "guarded_power_qr_carry": {
            "exchange_tests": pqr_tests,
            "square_guard_locked": pqr_locked,
            "outside_square_guard": pqr_outside,
            "unmodified_exchange_failures_outside_guard": pqr_nonexchange,
            "power_grid_transport_checks": pqr_transport,
            "mod24_square_quotient_transport_checks": mod24_sq_checks,
            "negative_control_63_d8": {"n": 63, "d": 8, "forward_QR": list(neg63_fwd), "reciprocal_QR": list(neg63_rec)},
        },
        "carrier_liveness_summary": {
            "verified_source_primes_le47": len(verified_p47),
            "hadamard_3mod4_count": had_m3_cnt,
            "hadamard_non_3mod4_count": had_non_m3,
        },
        "violations": viol,
    }


def run_track_typed_chiral_power_qr_47(bank: DynamicPrimeBank) -> Dict[str, Any]:
    """Track 2 orchestrator: runs `advance_typed_chiral_and_power_qr_47` plus post-open species/RSC
    and 4-pillar verification on negative control `n = 63 = 3^2 * 7` and mod-24 square transports.
    """
    adv = advance_typed_chiral_and_power_qr_47(bank)
    post_viol = 0
    sample_vals = (63, 15, 30, 11, 41, 25 * 7, 49 * 5)
    comp_vals: List[int] = []
    for x_v in sample_vals:
        facs = bank.factorize_exact(x_v)
        sp_x = classify_species_14(x_v, facs)
        p0 = facs[0][0]
        tw_x, rs_x, uc_x, rm_x = qr_grid(24, p0, x_v)
        c_chk = qr_mul(24, qr_encode(p0, 24), qr_encode(uc_x, 24))
        c_diff = qr_sub_borrow(24, c_chk, (tw_x, rs_x))
        pf_x = proper_flicker(p0, x_v)
        db_x = depth_band(p0, 0, x_v)
        if qr_decode(24, c_diff) != 0 or rm_x != 0 or db_x != (p0 - 1):
            post_viol += 1
        if sp_x["species"] != "P_A":
            if pf_x != 1:
                post_viol += 1
            comp_vals.append(x_v)
        else:
            if pf_x != 0:
                post_viol += 1
    p_all = pos_poly_from_positions(24, sample_vals)
    p_cmp = pos_poly_from_positions(24, comp_vals)
    cmp_cnt = pos_poly_eval_1_1(pos_poly_hadamard(p_all, p_cmp))
    pr_cnt = pos_poly_eval_1_1(pos_poly_diff(p_all, p_cmp))
    if cmp_cnt != len(comp_vals) or (cmp_cnt + pr_cnt) != len(sample_vals) or post_viol != 0:
        raise ValueError(f"Track 2 post-open failed: viol={post_viol}")

    return {
        "advance": adv,
        "post_open_controls": {
            "hadamard_composite_samples": cmp_cnt,
            "hadamard_prime_samples": pr_cnt,
            "violations": post_viol,
        },
        "hist47_typed_chiral_coset_and_power_qr_carry_0_viol": (adv["violations"] == 0 and post_viol == 0),
    }


# =============================================================================
# 5. Track 3 (`47-COSET-SCALING` -- Factorial-Primorial Coset Scaling Spine)
# =============================================================================


def advance_coset_scaling_spine_47(bank: DynamicPrimeBank) -> Dict[str, Any]:
    """Pure-advance verification of Track 3 (`47-COSET-SCALING`, 0 runtime common-divisor loops,
    0 `factorize_exact`, live 4-pillar EFT carrier consumption).
    """
    viol_sq_div = 0
    viol_offset_clock = 0
    checks_total = 0

    # 3.1 A_N = Gamma_N * W_N, disjoint unit-coset lift U_{A_N} = union (j*W_N + U_{W_N}),
    #     and sharp maximal square-invariant lift mod 4*W_N across N = 2..11 + sharpness counterexamples
    n_scaling_rows: List[Dict[str, Any]] = []
    for n_v in range(2, 12):
        a_n = factorial_int(n_v)
        w_n = primorial_prod(n_v, bank)
        if a_n % w_n != 0:
            viol_sq_div += 1
        gamma_n = a_n // w_n
        phi_w = totient_primorial(n_v, bank)
        p_le_n = bank.through(n_v)
        u_w = [r for r in range(1, w_n) if all(r % p != 0 for p in p_le_n)]
        if len(u_w) != phi_w:
            viol_sq_div += 1

        # Exact disjoint lift verification via sparse Hadamard pos_poly_diff == 0 for N <= 7 (A_7 = 5040)
        lift_exact_checked = False
        if n_v <= 7:
            u_a_direct = [r for r in range(1, a_n) if all(r % p != 0 for p in p_le_n)]
            u_a_lifted: List[int] = []
            for j_w in range(gamma_n):
                base_j = j_w * w_n
                for a_u in u_w:
                    u_a_lifted.append(base_j + a_u)
            if len(u_a_lifted) != len(set(u_a_lifted)) or len(u_a_direct) != gamma_n * phi_w:
                viol_sq_div += 1
            pa_dir = pos_poly_from_positions(w_n, u_a_direct)
            pa_lft = pos_poly_from_positions(w_n, u_a_lifted)
            sd_lift = pos_poly_eval_1_1(pos_poly_diff(pa_dir, pa_lft)) + pos_poly_eval_1_1(
                pos_poly_diff(pa_lft, pa_dir)
            )
            if sd_lift != 0 or pos_poly_eval_1_1(pos_poly_hadamard(pa_dir, pa_lft)) != gamma_n * phi_w:
                viol_sq_div += 1
            lift_exact_checked = True
            checks_total += len(u_a_direct)

        # Sharp maximal square-invariant lift: (a + j*W_N)^2 == a^2 (mod 4*W_N) for all a in U_{W_N}
        mod_4w = 4 * w_n
        mod_8w = 8 * w_n
        j_samples = range(min(gamma_n, 16))
        sq_inv_cnt = 0
        for a_u in u_w:
            a2_mod = (a_u * a_u) % mod_4w
            for j_w in j_samples:
                val = a_u + j_w * w_n
                if (val * val) % mod_4w != a2_mod:
                    viol_sq_div += 1
                sq_inv_cnt += 1
        checks_total += sq_inv_cnt

        # Sharpness counterexample 1: fails mod 8*W_N universally at a = 1, j = 2 (since (1+2W)^2 - 1 = 4W(1+W) == 4W mod 8W)
        rem_8w_j2 = ((1 + 2 * w_n) * (1 + 2 * w_n) - 1) % mod_8w
        if rem_8w_j2 != 4 * w_n or rem_8w_j2 == 0:
            viol_sq_div += 1
        # Also find an odd j = 1 counterexample whenever one exists (exists for all N != 3, 4; at N=3,4 j=1 passes mod 48)
        odd_j1_a: Optional[int] = None
        for a_cand in u_w:
            if (((a_cand + w_n) * (a_cand + w_n) - a_cand * a_cand) % mod_8w) != 0:
                odd_j1_a = a_cand
                break

        # Sharpness counterexample 2: fails mod p*W_N for EVERY odd prime p | Gamma_N at a = 1, j = 1
        odd_primes_div_gamma = [p for p in p_le_n if p >= 3 and gamma_n % p == 0]
        odd_p_counterexamples: List[Dict[str, int]] = []
        for p_g in odd_primes_div_gamma:
            mod_pw = p_g * w_n
            rem_pw = ((1 + w_n) * (1 + w_n) - 1) % mod_pw
            if rem_pw == 0:
                viol_sq_div += 1
            odd_p_counterexamples.append({"p": p_g, "p_times_WN": mod_pw, "rem_at_a1_j1": rem_pw})

        n_scaling_rows.append(
            {
                "N": n_v,
                "A_N": a_n,
                "W_N": w_n,
                "Gamma_N": gamma_n,
                "phi_W_N": phi_w,
                "card_U_A_N": gamma_n * phi_w,
                "lift_hadamard_exact_checked": lift_exact_checked,
                "sq_inv_4WN_checks": sq_inv_cnt,
                "sharp_8WN_rem_at_a1_j2": rem_8w_j2,
                "sharp_8WN_odd_j1_witness_a": odd_j1_a,
                "sharp_pWN_odd_prime_counterexamples": odd_p_counterexamples,
            }
        )

    # 3.2 Unified Anchor Divisibility Chain: W_N | 4*W_N | A*(N, B) | N! for N >= 2*B, B >= 4
    #     PLUS exact sharpness controls A*(4, 4) = 72 nmid 24 = 4! and B = 3 (4*W_6 = 120 nmid 60 = A*(6, 3))
    div_chain_checks = 0
    for b_v in range(4, 13):
        for n_v in range(2 * b_v, 26):
            w_n = primorial_prod(n_v, bank)
            four_w = 4 * w_n
            a_star = head_only_minimal_anchor(n_v, b_v, bank)
            n_fac = factorial_int(n_v)
            if (four_w % w_n != 0) or (a_star % four_w != 0) or (n_fac % a_star != 0):
                viol_sq_div += 1
            div_chain_checks += 1
    a_star_4_4 = head_only_minimal_anchor(4, 4, bank)
    fac_4 = factorial_int(4)
    if a_star_4_4 != 72 or fac_4 != 24 or (fac_4 % a_star_4_4 == 0):
        viol_sq_div += 1
    a_star_6_3 = head_only_minimal_anchor(6, 3, bank)
    if a_star_6_3 != 180 or (a_star_6_3 % (4 * primorial_prod(6, bank)) == 0):
        viol_sq_div += 1
    checks_total += div_chain_checks

    # 3.3 Multi-Offset Overlap K_W(H) = prod_{p <= N}(p - nu_p(H)) & K_A(H) = Gamma_N * K_W(H) for |H| = 2..5
    offset_tuples: Tuple[Tuple[str, Tuple[int, ...]], ...] = (
        ("twin_2", (0, 2)),
        ("cousin_2", (0, 4)),
        ("sexy_colliding_mod3_2", (0, 6)),
        ("prime_triple_3", (0, 2, 6)),
        ("obstructing_mod3_3", (0, 2, 4)),
        ("quadruple_4", (0, 2, 6, 8)),
        ("colliding_mod3_mod5_4", (0, 6, 12, 30)),
        ("quintuple_5", (0, 2, 6, 8, 12)),
        ("colliding_quintuple_5", (0, 4, 6, 10, 12)),
        ("obstructing_mod5_5", (0, 2, 4, 6, 8)),
    )
    multi_offset_rows: List[Dict[str, Any]] = []
    for n_m in (3, 4, 5, 6):
        w_m = primorial_prod(n_m, bank)
        a_m = factorial_int(n_m)
        g_m = a_m // w_m
        p_m = bank.through(n_m)
        for name_h, h_tup in offset_tuples:
            kw_formula = 1
            nu_map: Dict[str, int] = {}
            for p_i in p_m:
                nu_p = len({h_v % p_i for h_v in h_tup})
                nu_map[str(p_i)] = nu_p
                kw_formula *= p_i - nu_p
            ka_formula = g_m * kw_formula
            kw_enum = sum(
                1 for r in range(w_m) if all(((r + h_v) % p_i != 0) for h_v in h_tup for p_i in p_m)
            )
            ka_enum = sum(
                1 for r in range(a_m) if all(((r + h_v) % p_i != 0) for h_v in h_tup for p_i in p_m)
            )
            if kw_enum != kw_formula or ka_enum != ka_formula:
                viol_offset_clock += 1
            checks_total += 1
            if n_m == 5:
                multi_offset_rows.append(
                    {
                        "N": n_m,
                        "tuple_name": name_h,
                        "H": list(h_tup),
                        "size_H": len(h_tup),
                        "nu_p": nu_map,
                        "K_W": kw_enum,
                        "K_A": ka_enum,
                        "Gamma_N": g_m,
                    }
                )

    # 3.4 Intervening-Composite Bridge: Gamma_q = Gamma_p * prod_{p < k < q} k
    primes_30 = bank.through(30)
    bridge_rows: List[Dict[str, Any]] = []
    for idx_b in range(len(primes_30) - 1):
        p_lo = primes_30[idx_b]
        q_hi = primes_30[idx_b + 1]
        gp = factorial_int(p_lo) // primorial_prod(p_lo, bank)
        gq = factorial_int(q_hi) // primorial_prod(q_hi, bank)
        inter_prod = 1
        for k_c in range(p_lo + 1, q_hi):
            inter_prod *= k_c
        if gq != gp * inter_prod:
            viol_offset_clock += 1
        checks_total += 1
        bridge_rows.append(
            {
                "p": p_lo,
                "q": q_hi,
                "Gamma_p": gp,
                "intervening_composite_prod": inter_prod,
                "Gamma_q": gq,
            }
        )

    # 3.5 Prime-Power Lock v_p(j*A + h) = v_p(h): 30 + 4 = 34 (fails) vs 120 + 4 = 124 (locks)
    v2_4 = vp_nat(2, 4)
    v2_34 = vp_nat(2, 30 + 4)
    v2_124 = vp_nat(2, 120 + 4)
    if v2_4 != 2 or v2_34 != 1 or v2_124 != 2:
        viol_offset_clock += 1
    pp_lock_checks = 0
    for j_l in range(25):
        if vp_nat(2, j_l * 120 + 4) != 2:
            viol_offset_clock += 1
        pp_lock_checks += 1
    a_star_7_12 = head_only_minimal_anchor(7, 12, bank)
    for p_l in bank.through(7):
        for h_l in range(1, 13):
            vh = vp_nat(p_l, h_l)
            for j_l in (1, 2, 5, 11):
                if vp_nat(p_l, j_l * a_star_7_12 + h_l) != vh:
                    viol_offset_clock += 1
                pp_lock_checks += 1
    checks_total += pp_lock_checks

    # 3.6 Affine P_{n+1} Clock: t(c) = Gamma^-1 * (-a * W^-1 - c) mod q (0 common-divisor loops via Fermat ipow_mod)
    clock_checks = 0
    spot_120_7_1_hits: List[int] = []
    spot_120_7_1_ts: List[int] = []
    for n_cl, q_cl in ((5, 7), (6, 7), (7, 11)):
        a_cl = factorial_int(n_cl)
        w_cl = primorial_prod(n_cl, bank)
        g_cl = a_cl // w_cl
        inv_w = ipow_mod(w_cl % q_cl, q_cl - 2, q_cl)
        inv_g = ipow_mod(g_cl % q_cl, q_cl - 2, q_cl)
        if (w_cl * inv_w) % q_cl != 1 or (g_cl * inv_g) % q_cl != 1:
            viol_offset_clock += 1
        p_le = bank.through(n_cl)
        u_w_cl = [a_u for a_u in range(1, w_cl) if all(a_u % p_i != 0 for p_i in p_le)]
        for a_u in u_w_cl:
            for c_sub in range(g_cl):
                t_pred = (inv_g * ((-a_u * inv_w - c_sub) % q_cl)) % q_cl
                x_hit = t_pred * a_cl + c_sub * w_cl + a_u
                if b_pulse_z(x_hit, q_cl) != 1:
                    viol_offset_clock += 1
                # Verify uniqueness among t in [0, q_cl)
                other_hits = sum(1 for t_o in range(q_cl) if t_o != t_pred and ((t_o * a_cl + c_sub * w_cl + a_u) % q_cl == 0))
                if other_hits != 0:
                    viol_offset_clock += 1
                if n_cl == 5 and q_cl == 7 and a_u == 1:
                    spot_120_7_1_ts.append(t_pred)
                    spot_120_7_1_hits.append(x_hit)
                clock_checks += 1
    if spot_120_7_1_ts != [6, 4, 2, 0] or spot_120_7_1_hits != [721, 511, 301, 91]:
        viol_offset_clock += 1
    checks_total += clock_checks

    # 3.7 Void-vs-Prime Guard: 30 + 1 = 31 (prime, < 7^2) vs 120 + 1 = 121 = 11^2 (composite, proper_flicker(11, 121) == 1)
    pf_31_by_7 = proper_flicker(7, 31)
    pf_121_by_11 = proper_flicker(11, 121)
    db_121_by_11 = depth_band(11, 1, 121)
    bp_121_by_11 = band_pass_049(11, 2, 121)
    sp_q11_src = classify_species_14(11, [(11, 1)])
    tw_121, rs_121, uc_121, rm_121 = qr_grid(120, 11, 121)
    c_11 = qr_encode(11, 120)
    c_121_mul = qr_mul(120, c_11, c_11)
    c_121_sub = qr_sub_borrow(120, c_121_mul, (tw_121, rs_121))
    if (
        pf_31_by_7 != 0
        or pf_121_by_11 != 1
        or db_121_by_11 != 10
        or bp_121_by_11 != 1
        or sp_q11_src["species"] != "P_A"
        or tw_121 != 1
        or rs_121 != 1
        or uc_121 != 11
        or rm_121 != 0
        or qr_decode(120, c_121_sub) != 0
    ):
        viol_offset_clock += 1

    OP_RECEIPTS["coset_scaling_checks"] += checks_total
    if viol_sq_div != 0 or viol_offset_clock != 0:
        raise ValueError(f"Track 3 advance failed: sq_div={viol_sq_div}, offset_clock={viol_offset_clock}")

    return {
        "factorial_primorial_scaling_N2_to_11": n_scaling_rows,
        "unified_divisibility_chain": {
            "pairs_N_ge_2B_B_ge_4_checked": div_chain_checks,
            "sharp_control_Astar_4_4": a_star_4_4,
            "sharp_control_4_factorial": fac_4,
            "sharp_control_72_nmid_24": (fac_4 % a_star_4_4 != 0),
            "sharp_control_B3_Astar_6_3": a_star_6_3,
            "sharp_control_120_nmid_180": (a_star_6_3 % 120 != 0),
        },
        "multi_offset_overlap_N5_summary": multi_offset_rows,
        "intervening_composite_bridge": bridge_rows,
        "prime_power_lock": {
            "v2_of_4": v2_4,
            "v2_of_30_plus_4": v2_34,
            "v2_of_120_plus_4": v2_124,
            "general_lock_checks": pp_lock_checks,
        },
        "affine_pn1_clock": {
            "total_slot_checks_N5_N6_N7": clock_checks,
            "spot_A120_W30_Gamma4_q7_a1": {
                "c_values": [0, 1, 2, 3],
                "t_values": spot_120_7_1_ts,
                "hit_addresses": spot_120_7_1_hits,
            },
        },
        "void_vs_prime_guard_31_vs_121": {
            "x_31_proper_flicker_7": pf_31_by_7,
            "x_121_proper_flicker_11": pf_121_by_11,
            "x_121_band_pass_11_pow2": bp_121_by_11,
            "x_121_grid_120": [tw_121, rs_121, uc_121, rm_121],
        },
        "violations_sq_div": viol_sq_div,
        "violations_offset_clock": viol_offset_clock,
    }


def run_track_coset_scaling_47(bank: DynamicPrimeBank) -> Dict[str, Any]:
    """Track 3 orchestrator: runs `advance_coset_scaling_spine_47` plus post-open factorization
    verification of `31` (P_A) vs `121 = 11^2` (SQ_A), `A*(4, 4) = 72`, and `{721, 511, 301, 91}` first-owner = 7.
    """
    adv = advance_coset_scaling_spine_47(bank)
    post_viol = 0
    fac31 = bank.factorize_exact(31)
    sp31 = classify_species_14(31, fac31)
    fac121 = bank.factorize_exact(121)
    sp121 = classify_species_14(121, fac121)
    fac72 = bank.factorize_exact(72)
    sp72 = classify_species_14(72, fac72)
    if sp31["species"] != "P_A" or sp121["species"] != "SQ_A" or sp72["species"] != "SQ_C":
        post_viol += 1

    hits_120_7 = adv["affine_pn1_clock"]["spot_A120_W30_Gamma4_q7_a1"]["hit_addresses"]
    verified_hits: List[int] = []
    for x_h in hits_120_7:
        fac_h = bank.factorize_exact(x_h)
        sp_h = classify_species_14(x_h, fac_h)
        tw_h, rs_h, uc_h, rm_h = qr_grid(120, 7, x_h)
        c_m = qr_mul(120, qr_encode(7, 120), qr_encode(uc_h, 120))
        c_d = qr_sub_borrow(120, c_m, (tw_h, rs_h))
        pf_h = proper_flicker(7, x_h)
        db_h = depth_band(7, 0, x_h)
        if (
            fac_h[0][0] != 7
            or sp_h["species"] != "P_B"
            or rm_h != 0
            or qr_decode(120, c_d) != 0
            or pf_h != 1
            or db_h != 6
        ):
            post_viol += 1
        else:
            verified_hits.append(x_h)

    p_exp = pos_poly_from_positions(120, hits_120_7)
    p_ver = pos_poly_from_positions(120, verified_hits)
    h_match = pos_poly_eval_1_1(pos_poly_hadamard(p_exp, p_ver))
    h_diff = pos_poly_eval_1_1(pos_poly_diff(p_exp, p_ver))
    if h_match != 4 or h_diff != 0 or post_viol != 0:
        raise ValueError(f"Track 3 post-open failed: viol={post_viol}")

    return {
        "advance": adv,
        "post_open_controls": {
            "x_31_species": sp31["species"],
            "x_121_species": sp121["species"],
            "Astar_4_4_72_species": sp72["species"],
            "clock_hits_first_owner_7_verified": h_match,
            "violations": post_viol,
        },
        "flags": {
            "coset47_sharp_4WN_square_inv_and_div_chain_0_viol": (adv["violations_sq_div"] == 0 and post_viol == 0),
            "coset47_multi_offset_KW_KA_and_affine_pn1_clock_0_viol": (
                adv["violations_offset_clock"] == 0 and post_viol == 0
            ),
        },
    }


# =============================================================================
# 6. Track 4A (`47-G8-FLOG` -- Full Skill G8 Gate & Same-Task Op Benchmark)
# =============================================================================


def _atanh_cert_iv(z_iv: DyadicIv, n_terms: int, ops: List[int]) -> DyadicIv:
    """Directed pure-integer dyadic enclosure for atanh(z) = sum_{j=0}^{n-1} z^{2j+1}/(2j+1) + tail.
    Exact primitive integer op counter `ops = [muls, divs, adds]`.
    """
    zz = iv_pos_mul(z_iv, z_iv, ops)
    v = z_iv
    res: DyadicIv = (0, 0)
    for j in range(n_terms):
        term = iv_pos_div_int(v, 2 * j + 1, ops)
        res = iv_pos_add(res, term, ops)
        v = iv_pos_mul(v, zz, ops)
    denom = iv_sub_gen((DYADIC_Q, DYADIC_Q), zz, ops)
    assert denom[0] > 0
    tail_hi = ceil_div_int(v[1] * DYADIC_Q, (2 * n_terms + 1) * denom[0])
    ops[0] += 2
    ops[1] += 1
    ops[2] += 1
    return (res[0], res[1] + tail_hi)


def advance_g8_flog_inverse_47(bank: DynamicPrimeBank) -> Dict[str, Any]:
    """Pure-advance Skill G8 Target G-1: 1-step Quartic Geode (`Skill G7/G8`) inverse chart for
    atanh(z) = s = 1/(2*A) across ALL 6 anchors A in {24, 210, 2310, 30030, 510510, 9699690}
    (explicitly closing A = 24 to <= 10^-18 while guarding c_1 = 1 - M_1 = 1/(1 - s^2) != 0),
    plus exact same-task primitive int op-count comparison vs 16-term directed atanh bisection,
    adaptive-term directed atanh bisection, and adaptive-term Newton-atanh.
    ZERO `factorize_exact`; live 4-pillar EFT carrier consumption.
    """
    ten18 = ipow(10, 18)
    ten20 = ipow(10, 20)
    flog_anchors = (24, 210, 2310, 30030, 510510, 9699690)
    flog_rows: List[Dict[str, Any]] = []
    geode_passes = 0
    beats_bis16_all6 = True
    beats_bis_adapt_all6 = True
    tot_ops_geode = 0
    tot_ops_bis16 = 0
    tot_ops_bis_adapt = 0
    tot_ops_newton = 0
    viol = 0

    for anchor_f in flog_anchors:
        s_iv = iv_rat(1, 2 * anchor_f)
        # Minimal n_terms so forward atanh tail <= 10^-20
        n_min = 1
        while True:
            tmp_ops = [0, 0, 0]
            zz_t = iv_pos_mul(s_iv, s_iv, tmp_ops)
            v_t = s_iv
            for _ in range(n_min):
                v_t = iv_pos_mul(v_t, zz_t, tmp_ops)
            th_t = ceil_div_int(v_t[1] * DYADIC_Q, (2 * n_min + 1) * (DYADIC_Q - zz_t[1]))
            if th_t * ten20 <= DYADIC_Q:
                break
            n_min += 1

        # (A) 1-Step Quartic Geode Inverse Chart (Skill G7/G8) from z_0 = s
        #     F(z) = atanh(z) - s = 0; c_1 = F'(s) = 1/(1-s^2) >= 1 (explicit 1 - M_1 != 0 guard!)
        ops_g = [0, 0, 0]
        s_pt = s_iv[0]
        u_pt = (s_pt * s_pt) // DYADIC_Q
        ops_g[0] += 1
        ops_g[1] += 1
        q_pt = DYADIC_Q - u_pt
        ops_g[2] += 1
        if q_pt <= 0:
            viol += 1
        acc = 0
        for j in range(n_min - 1, 0, -1):
            acc = (acc * u_pt) // DYADIC_Q + (DYADIC_Q // (2 * j + 1))
            ops_g[0] += 1
            ops_g[1] += 2
            ops_g[2] += 1
        s3_pt = (s_pt * u_pt) // DYADIC_Q
        c0_pt = -((s3_pt * acc) // DYADIC_Q)
        h0_pt = (c0_pt * q_pt) // DYADIC_Q
        t2_pt = (h0_pt * s_pt) // q_pt
        h0_sq = (h0_pt * h0_pt) // DYADIC_Q
        q_sq = (q_pt * q_pt) // DYADIC_Q
        t3_pt = (h0_sq * (DYADIC_Q + 3 * u_pt)) // (3 * q_sq)
        corr = DYADIC_Q - (t2_pt * (DYADIC_Q - 2 * t2_pt)) // DYADIC_Q - t3_pt
        z_hat = s_pt + (h0_pt * corr) // DYADIC_Q
        ops_g[0] += 12
        ops_g[1] += 9
        ops_g[2] += 6
        # Rigorous forward atanh certification on z_hat (since atanh'(u) >= 1 -> |z - z*| <= |atanh(z) - s|)
        val_iv = _atanh_cert_iv((z_hat, z_hat), n_min, ops_g)
        res_iv = iv_sub_gen(val_iv, s_iv, ops_g)
        err_g = max(abs(res_iv[0]), abs(res_iv[1]))
        zb_g = (max(0, z_hat - err_g), min(s_iv[1], z_hat + err_g))
        ops_g[2] += 2
        r_g = iv_pos_div(
            iv_pos_add((DYADIC_Q, DYADIC_Q), zb_g, ops_g),
            iv_sub_gen((DYADIC_Q, DYADIC_Q), zb_g, ops_g),
            ops_g,
        )
        meets_g = (r_g[1] - r_g[0]) * ten18 <= DYADIC_Q
        if meets_g:
            geode_passes += 1
        else:
            viol += 1

        # Independent forward-atanh containment check at endpoints of certified ratio interval r_g
        chk_ops = [0, 0, 0]
        z_lo_chk = iv_pos_div(
            iv_sub_gen((r_g[0], r_g[0]), (DYADIC_Q, DYADIC_Q), chk_ops),
            iv_pos_add((r_g[0], r_g[0]), (DYADIC_Q, DYADIC_Q), chk_ops),
            chk_ops,
        )
        z_hi_chk = iv_pos_div(
            iv_sub_gen((r_g[1], r_g[1]), (DYADIC_Q, DYADIC_Q), chk_ops),
            iv_pos_add((r_g[1], r_g[1]), (DYADIC_Q, DYADIC_Q), chk_ops),
            chk_ops,
        )
        fwd_lo = _atanh_cert_iv(z_lo_chk, 16, chk_ops)
        fwd_hi = _atanh_cert_iv(z_hi_chk, 16, chk_ops)
        if fwd_lo[0] > s_iv[1] or fwd_hi[1] < s_iv[0]:
            viol += 1

        # (B) Comparator 1: Adaptive-term directed atanh bisection (same task, hoisted r = (1+z)/(1-z))
        #     On [0, s_hi], r'(z) = 2/(1-z)^2 <= 2/(1-s_hi)^2, so r(hi)-r(lo) <= 2*(hi-lo)/(1-s_hi)^2.
        #     We hoist the r-width threshold outside the bisection loop and evaluate r = (1+z)/(1-z) ONCE on exit!
        ops_ba = [0, 0, 0]
        q_ba = DYADIC_Q - s_iv[1]
        q_ba_sq = (q_ba * q_ba) // DYADIC_Q
        z_tol_ba = q_ba_sq - 16 * ten18
        ops_ba[0] += 1
        ops_ba[1] += 1
        ops_ba[2] += 1
        lo_ba = 0
        hi_ba = s_iv[1]
        it_ba = 0
        while True:
            if 2 * (hi_ba - lo_ba) * ten18 <= z_tol_ba or (hi_ba - lo_ba) <= 1:
                break
            mid_ba = (lo_ba + hi_ba) >> 1
            ops_ba[2] += 1
            vm_ba = _atanh_cert_iv((mid_ba, mid_ba), n_min, ops_ba)
            it_ba += 1
            if vm_ba[1] < s_iv[0]:
                lo_ba = mid_ba
            elif vm_ba[0] > s_iv[1]:
                hi_ba = mid_ba
            else:
                e_ba = max(abs(vm_ba[0] - s_iv[1]), abs(vm_ba[1] - s_iv[0]))
                lo_ba = max(lo_ba, mid_ba - e_ba)
                hi_ba = min(hi_ba, mid_ba + e_ba)
                ops_ba[2] += 2
                break
        rb_ba = iv_pos_div(
            iv_pos_add((DYADIC_Q, DYADIC_Q), (lo_ba, hi_ba), ops_ba),
            iv_sub_gen((DYADIC_Q, DYADIC_Q), (lo_ba, hi_ba), ops_ba),
            ops_ba,
        )
        if (rb_ba[1] - rb_ba[0]) * ten18 > DYADIC_Q:
            viol += 1

        # (C) Comparator 2: 16-term directed atanh bisection (same task, hoisted r = (1+z)/(1-z))
        ops_b16 = [0, 0, 0]
        q_16 = DYADIC_Q - s_iv[1]
        q_16_sq = (q_16 * q_16) // DYADIC_Q
        z_tol_16 = q_16_sq - 16 * ten18
        ops_b16[0] += 1
        ops_b16[1] += 1
        ops_b16[2] += 1
        lo_b16 = 0
        hi_b16 = s_iv[1]
        it_b16 = 0
        while True:
            if 2 * (hi_b16 - lo_b16) * ten18 <= z_tol_16 or (hi_b16 - lo_b16) <= 1:
                break
            mid_16 = (lo_b16 + hi_b16) >> 1
            ops_b16[2] += 1
            vm_16 = _atanh_cert_iv((mid_16, mid_16), 16, ops_b16)
            it_b16 += 1
            if vm_16[1] < s_iv[0]:
                lo_b16 = mid_16
            elif vm_16[0] > s_iv[1]:
                hi_b16 = mid_16
            else:
                e_16 = max(abs(vm_16[0] - s_iv[1]), abs(vm_16[1] - s_iv[0]))
                lo_b16 = max(lo_b16, mid_16 - e_16)
                hi_b16 = min(hi_b16, mid_16 + e_16)
                ops_b16[2] += 2
                break
        rb_16 = iv_pos_div(
            iv_pos_add((DYADIC_Q, DYADIC_Q), (lo_b16, hi_b16), ops_b16),
            iv_sub_gen((DYADIC_Q, DYADIC_Q), (lo_b16, hi_b16), ops_b16),
            ops_b16,
        )
        if (rb_16[1] - rb_16[0]) * ten18 > DYADIC_Q:
            viol += 1

        # (D) Comparator 3: Adaptive-term Newton-atanh (same task)
        ops_nw = [0, 0, 0]
        z_nw = s_pt
        it_nw = 0
        while True:
            it_nw += 1
            u_nw = (z_nw * z_nw) // DYADIC_Q
            ops_nw[0] += 1
            ops_nw[1] += 1
            val_nw = _atanh_cert_iv((z_nw, z_nw), n_min, ops_nw)
            res_nw = iv_sub_gen(val_nw, s_iv, ops_nw)
            err_nw = max(abs(res_nw[0]), abs(res_nw[1]))
            zb_nw = (max(0, z_nw - err_nw), min(s_iv[1], z_nw + err_nw))
            ops_nw[2] += 2
            r_nw = iv_pos_div(
                iv_pos_add((DYADIC_Q, DYADIC_Q), zb_nw, ops_nw),
                iv_sub_gen((DYADIC_Q, DYADIC_Q), zb_nw, ops_nw),
                ops_nw,
            )
            if (r_nw[1] - r_nw[0]) * ten18 <= DYADIC_Q:
                break
            diff_nw = ((val_nw[0] + val_nw[1]) >> 1) - s_pt
            z_nw = z_nw - ((DYADIC_Q - u_nw) * diff_nw) // DYADIC_Q
            ops_nw[0] += 1
            ops_nw[1] += 1
            ops_nw[2] += 4

        sg = sum(ops_g)
        sba = sum(ops_ba)
        sb16 = sum(ops_b16)
        snw = sum(ops_nw)
        tot_ops_geode += sg
        tot_ops_bis_adapt += sba
        tot_ops_bis16 += sb16
        tot_ops_newton += snw
        if sg >= sb16:
            beats_bis16_all6 = False
        if sg >= sba:
            beats_bis_adapt_all6 = False

        flog_rows.append(
            {
                "A": anchor_f,
                "min_terms_1e20_tail": n_min,
                "geode_1step_meets_1e18": meets_g,
                "geode_1step_width_ticks": r_g[1] - r_g[0],
                "geode_1step_ratio_ticks": [r_g[0], r_g[1]],
                "geode_1step_ops_total": sg,
                "geode_1step_ops_mul_div_add": ops_g,
                "bisection_r_hoisted_outside_loop": True,
                "adaptive_atanh_bisection_iters": it_ba,
                "adaptive_atanh_bisection_ops_total": sba,
                "bisection_16term_iters": it_b16,
                "bisection_16term_ops_total": sb16,
                "newton_atanh_iters": it_nw,
                "newton_atanh_ops_total": snw,
                "geode_beats_newton_this_anchor": (sg < snw),
                "speedup_vs_16term_bisection": fp_fmt(fp_make(sb16, sg), 2),
                "speedup_vs_adaptive_bisection": fp_fmt(fp_make(sba, sg), 2),
                "speedup_vs_newton": fp_fmt(fp_make(snw, sg), 2),
            }
        )

    # Live 4-pillar EFT carrier integration on source primes <= 19 dividing the 6 primorial anchors (0 factorize_exact)
    anchor_primes = bank.through(19)
    verified_ap: List[int] = []
    mod4_1_ap: List[int] = []
    for p_a in anchor_primes:
        sp_a = classify_species_14(p_a, [(p_a, 1)])
        pf_a = proper_flicker(p_a, p_a * p_a)
        db_a = depth_band(p_a, 0, p_a)
        tw_a, rs_a, uc_a, rm_a = qr_grid(24, p_a, p_a * p_a)
        c_p = qr_encode(p_a, 24)
        c_sub = qr_sub_borrow(24, qr_mul(24, c_p, c_p), (tw_a, rs_a))
        if sp_a["species"] == "P_A" and pf_a == 1 and db_a == p_a - 1 and uc_a == p_a and rm_a == 0 and qr_decode(24, c_sub) == 0:
            verified_ap.append(p_a)
            if (p_a & 3) == 1:
                mod4_1_ap.append(p_a)
        else:
            viol += 1
    pa_all = pos_poly_from_positions(24, verified_ap)
    pa_m1 = pos_poly_from_positions(24, mod4_1_ap)
    cnt_m1 = pos_poly_eval_1_1(pos_poly_hadamard(pa_all, pa_m1))
    cnt_non_m1 = pos_poly_eval_1_1(pos_poly_diff(pa_all, pa_m1))
    if cnt_m1 != len(mod4_1_ap) or (cnt_m1 + cnt_non_m1) != len(verified_ap) or viol != 0:
        raise ValueError(f"Track 4A advance failed: viol={viol}")

    OP_RECEIPTS["g8_flog_geode_ops"] += tot_ops_geode
    all6_ok = geode_passes == 6
    beats_all = beats_bis16_all6 and beats_bis_adapt_all6 and (tot_ops_geode < tot_ops_newton)
    geode_wins_newton_anchors = [int(r["A"]) for r in flog_rows if r["geode_beats_newton_this_anchor"]]
    newton_wins_geode_anchors = [
        {"A": int(r["A"]), "newton_ops": int(r["newton_atanh_ops_total"]), "geode_ops": int(r["geode_1step_ops_total"])}
        for r in flog_rows
        if not r["geode_beats_newton_this_anchor"]
    ]
    return {
        "anchors_passed_le_1e18": geode_passes,
        "anchors_total": len(flog_anchors),
        "all6_anchors_le_1e18_incl_A24": all6_ok,
        "bisection_r_hoisted_outside_loop": True,
        "total_ops_geode_1step": tot_ops_geode,
        "total_ops_adaptive_atanh_bisection": tot_ops_bis_adapt,
        "total_ops_16term_atanh_bisection": tot_ops_bis16,
        "total_ops_newton_atanh": tot_ops_newton,
        "overall_speedup_vs_16term_bisection": fp_fmt(fp_make(tot_ops_bis16, tot_ops_geode), 2),
        "overall_speedup_vs_adaptive_bisection": fp_fmt(fp_make(tot_ops_bis_adapt, tot_ops_geode), 2),
        "overall_speedup_vs_newton": fp_fmt(fp_make(tot_ops_newton, tot_ops_geode), 2),
        "geode_beats_newton_anchors": geode_wins_newton_anchors,
        "newton_beats_geode_large_anchors_1iter_s0": newton_wins_geode_anchors,
        "beats_atanh_same_task_ops": beats_all,
        "flog_rows": flog_rows,
        "carrier_liveness_summary": {
            "anchor_primes_verified": len(verified_ap),
            "hadamard_1mod4_anchor_primes": cnt_m1,
            "hadamard_non_1mod4_anchor_primes": cnt_non_m1,
        },
        "violations": viol,
    }


def run_track_g8_flog_and_carrier_gate_47(bank: DynamicPrimeBank) -> Dict[str, Any]:
    """Track 4A orchestrator: runs `advance_g8_flog_inverse_47`, preserves the 175/245 marked Mane
    control and A = 24 unnormalized M_1 = 1 singular pole control, and honestly tests whether a
    non-circular live physical prime-carrier fixed-point law S = 1 + sum t_k S^k exists.
    """
    adv = advance_g8_flog_inverse_47(bank)
    post_viol = 0

    # Preserved 175 = 5^2*7 vs 245 = 5*7^2 marked-Mane control
    fac_175 = bank.factorize_exact(175)
    fac_245 = bank.factorize_exact(245)
    sp_175 = classify_species_14(175, fac_175)
    sp_245 = classify_species_14(245, fac_245)
    tw_175, rs_175, uc_175, rm_175 = qr_grid(24, 5, 175)
    c_175 = qr_sub_borrow(24, qr_mul(24, qr_encode(5, 24), qr_encode(uc_175, 24)), (tw_175, rs_175))
    pf_175 = proper_flicker(5, 175)
    bp_175 = band_pass_049(5, 2, 175)
    if (
        sp_175["species"] != "P_SQ"
        or sp_245["species"] != "P_SQ"
        or chi4_int(175) != -1
        or chi4_int(245) != 1
        or (chi4_int(175) + chi4_int(245) != 0)
        or rm_175 != 0
        or qr_decode(24, c_175) != 0
        or pf_175 != 1
        or bp_175 != 1
    ):
        post_viol += 1

    # Chiral W^+ - W^- test on A in {24, 210, 2310} + honest non-circular prime-carrier fixed-point probe
    chiral_rows: List[Dict[str, Any]] = []
    any_noncircular_fixed_point_match = False
    for anchor_c in (24, 210, 2310):
        t_signed: Counter[int] = Counter()
        pos_xs: List[int] = []
        neg_xs: List[int] = []
        prime_cnt = 0
        odd_cnt = 0
        omega_hist: Counter[int] = Counter()
        for x_v in range(1, 4 * anchor_c + 1):
            ch_v = chi4_int(x_v)
            if ch_v == 0:
                continue
            odd_cnt += 1
            facs_v = bank.factorize_exact(x_v)
            sp_v = classify_species_14(x_v, facs_v)
            om_v = sp_v["Omega"]
            t_signed[2 + om_v] += ch_v
            if sp_v["species"] == "P_A":
                prime_cnt += 1
            if om_v >= 2:
                omega_hist[om_v] += 1
            if ch_v == 1:
                pos_xs.append(x_v)
            else:
                neg_xs.append(x_v)
        p_pos = pos_poly_from_positions(anchor_c, pos_xs)
        p_neg = pos_poly_from_positions(anchor_c, neg_xs)
        ov_pn = pos_poly_eval_1_1(pos_poly_hadamard(p_pos, p_neg))
        diff_pn = pos_poly_eval_1_1(pos_poly_diff(p_pos, p_neg))
        if ov_pn != 0 or diff_pn != len(pos_xs) or len(pos_xs) != len(neg_xs):
            post_viol += 1
        t_tot = sum(t_signed.values())
        m1_raw = sum(k_g * v_g for k_g, v_g in t_signed.items())
        if t_tot != 0:
            post_viol += 1
        # Empirical test of candidate positive fixed-point residual on S_emp = odd_cnt / prime_cnt
        # Check whether S_emp = 1 + sum_{k>=2} (omega_hist[k] / odd_cnt) * S_emp^k holds (it does NOT!)
        # Cleared check for k = 2..4: compare lhs = (odd_cnt - prime_cnt) * prime_cnt^3 vs rhs
        lhs_fp = (odd_cnt - prime_cnt) * ipow(prime_cnt, 3)
        rhs_fp = 0
        for k_om in (2, 3, 4):
            rhs_fp += omega_hist[k_om] * ipow(odd_cnt, k_om - 1) * ipow(prime_cnt, 4 - k_om)
        if lhs_fp == rhs_fp:
            any_noncircular_fixed_point_match = True
        chiral_rows.append(
            {
                "A": anchor_c,
                "odd_count_in_4A": odd_cnt,
                "prime_count_in_4A": prime_cnt,
                "signed_T": t_tot,
                "M1_unnormalized": m1_raw,
                "unnormalized_one_minus_M1": 1 - m1_raw,
                "unnormalized_pole_singular": (1 - m1_raw == 0),
                "candidate_fixed_point_residual_nonzero": (lhs_fp != rhs_fp),
            }
        )

    if [r["M1_unnormalized"] for r in chiral_rows] != [1, 6, 8] or (not chiral_rows[0]["unnormalized_pole_singular"]):
        post_viol += 1
    if post_viol != 0:
        raise ValueError(f"Track 4A post-open failed: viol={post_viol}")

    live_fp_found = any_noncircular_fixed_point_match
    g8_gate: Dict[str, Any] = {
        "verdict": "NARROW_G8_ONLY",
        "ready_for_full_G8": False,
        "target_G1_flog_inverse": {
            "status": "CLOSED_ALL6_INCL_A24_BEATS_ATANH_SAME_TASK_OPS",
            "anchors_passed": adv["anchors_passed_le_1e18"],
            "total_ops_geode": adv["total_ops_geode_1step"],
            "total_ops_16term_bisection": adv["total_ops_16term_atanh_bisection"],
            "total_ops_adaptive_bisection": adv["total_ops_adaptive_atanh_bisection"],
            "total_ops_newton": adv["total_ops_newton_atanh"],
        },
        "target_G2_live_carrier_fixed_point": {
            "status": "OPEN_NO_NONCIRCULAR_LAW",
            "live_carrier_fixed_point_law_found": live_fp_found,
            "marked_mane_175_245_control_preserved": True,
            "unnormalized_A24_M1_eq_1_pole_preserved": True,
        },
    }

    return {
        "advance_flog": adv,
        "post_open_chiral_and_fixed_point_probe": {
            "marked_175_245_unmarked_sum": chi4_int(175) + chi4_int(245),
            "chiral_rows": chiral_rows,
            "live_carrier_fixed_point_law_found": live_fp_found,
            "violations": post_viol,
        },
        "skill_g8_promotion_gate": g8_gate,
        "flags": {
            "g8_47_flog_all6_anchors_le_1e18_incl_A24": bool(adv["all6_anchors_le_1e18_incl_A24"]),
            "g8_47_flog_beats_atanh_same_task_ops": bool(adv["beats_atanh_same_task_ops"]),
            "g8_47_live_carrier_fixed_point_law_found": bool(live_fp_found),
        },
    }


# =============================================================================
# 7. Track 4B (`47-LEG-QUAD` -- Correlated MUR Non-Singleton Macro-Blocks & Controls)
# =============================================================================


def make_pronic_segment(n_val: int) -> Tuple[int, int, int]:
    """Centered narrow pronic segment S(N) = [a, U] around N*(N+1), half-width 2*isqrt(N)."""
    shell_lo = n_val * n_val + 1
    shell_hi = (n_val + 1) * (n_val + 1) - 1
    mid = n_val * (n_val + 1)
    hw = 2 * isqrt_int(n_val)
    a_lo = mid - hw
    if a_lo < shell_lo:
        a_lo = shell_lo
    u_hi = mid + hw
    if u_hi > shell_hi:
        u_hi = shell_hi
    return a_lo, u_hi, u_hi - a_lo + 1


def build_head_rough_carrier(a_lo: int, u_hi: int, head_cut: int, bank: DynamicPrimeBank) -> Set[int]:
    """Physical head-rough live carrier R = [a_lo, u_hi] \\ union_{p <= head_cut} F_p (square-onset p^2 <= x)."""
    assert 2 <= a_lo <= u_hi
    width = u_hi - a_lo + 1
    head_primes = bank.through(head_cut)
    comp = bytearray(width)
    steps = 0
    for p in head_primes:
        first_addr = a_lo
        p2 = p * p
        if p2 > first_addr:
            first_addr = p2
        if first_addr > u_hi:
            continue
        rem = first_addr % p
        start_addr = first_addr if rem == 0 else (first_addr + (p - rem))
        idx = start_addr - a_lo
        while idx < width:
            comp[idx] = 1
            idx += p
            steps += 1
    OP_RECEIPTS["raster_pure_addition_steps"] += steps
    return {a_lo + i for i in range(width) if comp[i] == 0}


def lattice_floor_sum_rec(n_val: int, m_mod: int, a_slope: int, b_int: int) -> Tuple[int, int]:
    """Exact pure-integer lattice-point sum via recursive axis-transpose reciprocity (0 Euclidean while)."""
    assert n_val >= 0 and m_mod > 0
    OP_RECEIPTS["lattice_floor_sum_steps"] += 1
    if n_val == 0:
        return 0, 1
    qa, ra = divmod(a_slope, m_mod)
    qb, rb = divmod(b_int, m_mod)
    acc = (qa * n_val * (n_val - 1)) // 2 + qb * n_val
    y_max = ra * n_val + rb
    if y_max < m_mod:
        return acc, 1
    qy, ry = divmod(y_max, m_mod)
    sub_s, sub_steps = lattice_floor_sum_rec(qy, ra, m_mod, ry)
    return acc + sub_s, 1 + sub_steps


def _ap_period_mask(span_bits: int, p: int) -> Tuple[int, int]:
    k = (span_bits - 1) // p + 1
    pat = 1
    span = p
    v = 0
    shift = 0
    ops = 0
    while k > 0:
        if (k & 1) == 1:
            v |= pat << shift
            shift += span
            ops += 2
        k >>= 1
        if k > 0:
            pat |= pat << span
            span <<= 1
            ops += 2
    return v, ops + 1


def _ap_bits_small(n_len: int, first: int, step: int) -> int:
    if first >= n_len:
        return 0
    cnt = 1 + (n_len - 1 - first) // step
    if cnt == 1:
        return 1 << first
    return (((1 << (step * cnt)) - 1) // ((1 << step) - 1)) << first


def _phases_chunked(
    lo_v: int,
    hi_v: int,
    head_primes: Sequence[int],
    step: int,
    res: int,
    inv_cache: Dict[Tuple[int, int], int],
) -> Tuple[Tuple[int, int, List[int], List[int]], int, int]:
    st = lo_v + ((res - lo_v) % step)
    n = 0 if hi_v < st else ((hi_v - st) // step + 1)
    if n == 0:
        return (st, 0, [], [0]), 0, 0
    n_chunks = (n + CHUNK_BITS - 1) // CHUNK_BITS
    rem_last = n - (n_chunks - 1) * CHUNK_BITS
    chunks = [CHUNK_MASK] * (n_chunks - 1) + [(1 << rem_last) - 1]
    ops = 0
    inv_ops = 0
    for p in head_primes:
        if step % p == 0:
            if st % p == 0:
                chunks = [0] * n_chunks
            ops += 1
            continue
        sm = step % p
        key = (sm, p)
        iv = inv_cache.get(key)
        if iv is None:
            iv = ipow_mod(sm, p - 2, p)
            inv_cache[key] = iv
            inv_ops += p.bit_length()
            ops += p.bit_length()
        off = ((-st) * iv) % p
        if off >= n:
            ops += 2
            continue
        if p >= (CHUNK_BITS >> 2):
            idx = off
            while idx < n:
                c_i, b_i = divmod(idx, CHUNK_BITS)
                chunks[c_i] &= ~(1 << b_i)
                idx += p
                ops += 2
        else:
            pmask, p_ops = _ap_period_mask(CHUNK_BITS + p, p)
            ops += p_ops + 3
            shift_step = CHUNK_BITS % p
            cur_off = off
            for c_i in range(n_chunks):
                if chunks[c_i] != 0:
                    chunks[c_i] &= ~((pmask << cur_off) & CHUNK_MASK)
                    ops += 2
                cur_off = (cur_off - shift_step) % p
    prefix = [0] * (n_chunks + 1)
    acc = 0
    for idx_c, word_c in enumerate(chunks):
        acc += word_c.bit_count()
        prefix[idx_c + 1] = acc
    OP_RECEIPTS["fullhead_phase_mask_ops"] += ops
    return (st, n, chunks, prefix), ops, inv_ops


def _cnt_chunked(rec: Tuple[int, int, List[int], List[int]], lo_v: int, hi_v: int, step: int) -> int:
    st, n, chunks, prefix = rec
    l_idx = ceil_div_int(lo_v - st, step)
    if l_idx < 0:
        l_idx = 0
    h_idx = (hi_v - st) // step
    if h_idx >= n:
        h_idx = n - 1
    if l_idx > h_idx:
        return 0
    c_l, b_l = divmod(l_idx, CHUNK_BITS)
    c_h, b_h = divmod(h_idx, CHUNK_BITS)
    if c_l == c_h:
        return ((chunks[c_l] >> b_l) & ((1 << (b_h - b_l + 1)) - 1)).bit_count()
    tot = (chunks[c_l] >> b_l).bit_count()
    tot += prefix[c_h] - prefix[c_l + 1]
    tot += (chunks[c_h] & ((1 << (b_h + 1)) - 1)).bit_count()
    return tot


def _secant_tangent_envelope(
    a_lo: int, u_hi: int, l_q: int, h_q: int, step: int, r_cls: int, s_cls: int
) -> Tuple[int, int]:
    first = l_q + ((r_cls - l_q) % step)
    n_pts = 0 if h_q < first else ((h_q - first) // step + 1)
    if n_pts == 0:
        return 0, 0
    assert n_pts >= 2
    mid_q = (l_q + h_q) >> 1
    du = l_q * h_q
    dl = mid_q * mid_q
    upper, o_up = lattice_floor_sum_rec(n_pts, du * step, -u_hi * step, u_hi * (l_q + h_q - first) - s_cls * du)
    lower, o_lo = lattice_floor_sum_rec(n_pts, dl * step, -a_lo * step, a_lo * (2 * mid_q - first) - s_cls * dl - 1)
    assert upper >= lower
    return upper - lower, o_up + o_lo


def _mur_choose_slope(a_lo: int, u_hi: int, l_q: int, h_q: int) -> Tuple[int, int]:
    mid_m = (a_lo + u_hi) >> 1
    q_m = (l_q + h_q) >> 1
    qm2 = q_m * q_m
    w_blk = h_q - l_q + 1
    denom = w_blk if w_blk >= 2 else 2
    best: Optional[Tuple[int, int, int]] = None
    for b_v in (1, 2, 3, 4, 6, 8, 12):
        c_v = (b_v * mid_m + (qm2 >> 1)) // qm2
        if c_v < 1:
            c_v = 1
        err = c_v * qm2 - b_v * mid_m
        if err < 0:
            err = -err
        cost = err + (b_v * qm2) // denom
        if best is None or cost < best[0]:
            best = (cost, b_v, c_v)
    assert best is not None
    return best[1], best[2]


def _mur_legendre_arcs(a_lo: int, u_hi: int, l_q: int, h_q: int, b_v: int, c_v: int) -> List[Tuple[int, int, int]]:
    """Solve Z^2 - T*Z + b*c*n = 0 (Z_1 = c*q, Z_2 = b*u) over [a_lo, u_hi] x [l_q, h_q]."""
    if c_v * h_q * h_q <= b_v * a_lo:
        t0 = ceil_div_int(b_v * a_lo + c_v * h_q * h_q, h_q)
    elif c_v * l_q * l_q >= b_v * a_lo:
        t0 = ceil_div_int(b_v * a_lo + c_v * l_q * l_q, l_q)
    else:
        t0 = ceil_isqrt_int(4 * b_v * c_v * a_lo)
    t1_l = (b_v * u_hi + c_v * l_q * l_q) // l_q
    t1_h = (b_v * u_hi + c_v * h_q * h_q) // h_q
    t1 = t1_l if t1_l >= t1_h else t1_h
    out: List[Tuple[int, int, int]] = []
    for t_val in range(t0, t1 + 1):
        dh = t_val * t_val - 4 * b_v * c_v * a_lo
        if dh < 0:
            continue
        z_d = isqrt_int(dh)
        lo_c = ceil_div_int(t_val - z_d, 2 * c_v)
        lo = l_q if l_q >= lo_c else lo_c
        hi = min(h_q, (t_val + z_d) // (2 * c_v), t_val // (b_v + c_v))
        if lo > hi:
            continue
        dl = t_val * t_val - 4 * b_v * c_v * u_hi
        if dl <= 0:
            md = t_val // (2 * c_v)
            hi1 = hi if hi <= md else md
            if lo <= hi1:
                out.append((t_val, lo, hi1))
            lo2 = lo if lo >= (md + 1) else (md + 1)
            if lo2 <= hi:
                out.append((t_val, lo2, hi))
        else:
            z2 = ceil_isqrt_int(dl)
            hi1 = (t_val - z2) // (2 * c_v)
            if hi < hi1:
                hi1 = hi
            if lo <= hi1:
                out.append((t_val, lo, hi1))
            lo2 = ceil_div_int(t_val + z2, 2 * c_v)
            if lo > lo2:
                lo2 = lo
            if lo2 <= hi:
                out.append((t_val, lo2, hi))
    return out


def advance_fullhead_and_correlated_mur_47(
    n_val: int,
    a_lo: int,
    u_hi: int,
    q_0: int,
    head_cut: int,
    poly_r: PosPoly,
    apply_mur_above_curv: bool,
    bank: DynamicPrimeBank,
    inv_cache: Dict[Tuple[int, int], int],
) -> Dict[str, Any]:
    """Pure-advance `47-LEG-QUAD`: strict pre-widening non-singleton (`blk_w >= 48`, `n_pts >= 2`,
    `n_st >= 2`, `singleton_cells_counted == 0` asserted everywhere!) full-head macro-blocks +
    `4*W_3 = 24` product-class conservation + Correlated MUR (`cq + bu = T`, `Z^2 - T*Z + bc*n = 0`)
    pushed all the way down to the exact curvature wall `q_curv = floor((N^3)^{1/4}) // 2`.
    Full transparent internal op accounting; ZERO `factorize_exact`; live 4-pillar EFT carrier use.
    """
    anchor_a = 840
    r_card = pos_poly_eval_1_1(pos_poly_hadamard(poly_r, poly_r))
    head_primes = bank.through(head_cut)

    # 4-pillar live carrier gating on window endpoints, coprime-to-6 rails, and first tail prime q_src
    tw_a, rs_a, uc_a6, rm_a6 = qr_grid(anchor_a, 6, a_lo)
    tw_u, rs_u, uc_u6, rm_u6 = qr_grid(anchor_a, 6, u_hi)
    span_qr = qr_sub_borrow(anchor_a, (tw_u, rs_u), (tw_a, rs_a))
    span_len = qr_decode(anchor_a, span_qr) + 1
    if (
        q_0 <= span_len
        or span_len != (u_hi - a_lo + 1)
        or uc_u6 < uc_a6
        or rm_a6 < 0
        or rm_u6 < 0
        or n_val * n_val >= a_lo
        or u_hi >= (n_val + 1) * (n_val + 1)
    ):
        raise ValueError("Window span / GridCoord boundary precondition violated")

    step = 6
    rs_pair = tuple(
        r_c for r_c in range(step) if depth_pulse_049(2, 1, r_c) == 0 and depth_pulse_049(3, 1, r_c) == 0
    )
    q_src = bank.next_prime_after(head_cut)
    src_sp = classify_species_14(q_src, [(q_src, 1)])
    src_pf = proper_flicker(q_src, q_src * q_src)
    src_db = depth_band(2, 0, q_src)
    src_sq_qr = qr_mul(anchor_a, qr_encode(q_src, anchor_a), qr_encode(q_src, anchor_a))
    src_sq_val = qr_decode(anchor_a, src_sq_qr)
    if (
        src_sp["species"] != "P_A"
        or src_pf != 1
        or src_db != -1
        or src_sq_val > u_hi
        or (q_src % step) not in rs_pair
    ):
        raise ValueError(f"Invalid first tail source prime q_src={q_src}")

    # Verify 4*W_3 = 24 unit-rail conservation on poly_r via qr_mul(24, ...)
    occ_mod24: Set[int] = {r_s % 24 for (_, r_s), coeff in poly_r.items() if coeff != 0}
    u24_valid = True
    for r_occ in occ_mod24:
        c_sq24 = qr_mul(24, (0, r_occ), (0, r_occ))
        if c_sq24[1] != 1:
            u24_valid = False
    if not u24_valid:
        raise ValueError("Head-rough carrier R violates 4*W_3 = 24 square invariance")

    u_lo = ceil_div_int(a_lo, n_val)
    u_hi_q = u_hi // q_0
    qrecs: Dict[int, Tuple[int, int, List[int], List[int]]] = {}
    urecs: Dict[int, Tuple[int, int, List[int], List[int]]] = {}
    phase_ops = 0
    mod_inv_ops = 0
    for r_c in rs_pair:
        qrecs[r_c], o_q, iv_q = _phases_chunked(q_0, n_val, head_primes, step, r_c, inv_cache)
        phase_ops += o_q
        mod_inv_ops += iv_q
        urecs[r_c], o_u, iv_u = _phases_chunked(u_lo, u_hi_q, head_primes, step, r_c, inv_cache)
        phase_ops += o_u
        mod_inv_ops += iv_u

    q_curv = floor_root_k(n_val * n_val * n_val, 4) // 2
    marg_raw_cap = 0
    marginal_ops = 0
    fs_steps = 0
    singleton_cells_counted = 0
    inner_blocks: List[Tuple[int, int, int]] = []
    min_inner_width = n_val - q_0 + 1

    l_cur = q_0
    while l_cur <= n_val:
        outer_w = 24 * isqrt_int(max(1, (l_cur * l_cur * l_cur) // u_hi))
        if outer_w < 288:
            outer_w = 288
        h_cur = l_cur + outer_w - 1
        if h_cur > n_val or (n_val - h_cur) < 144:
            h_cur = n_val
        inner_step = outer_w >> 2
        if inner_step < 72:
            inner_step = 72
        j_cur = l_cur
        while j_cur <= h_cur:
            k_cur = j_cur + inner_step - 1
            if k_cur > h_cur or (h_cur - k_cur) < 48:
                k_cur = h_cur
            blk_w = k_cur - j_cur + 1
            assert blk_w >= 48
            if blk_w < min_inner_width:
                min_inner_width = blk_w
            v_lo = ceil_div_int(a_lo, k_cur)
            v_hi = u_hi // j_cur
            blk_total = 0
            for r_c in rs_pair:
                qc = _cnt_chunked(qrecs[r_c], j_cur, k_cur, step)
                marginal_ops += 5
                pair_cap = 0
                for s_c in rs_pair:
                    uc = _cnt_chunked(urecs[s_c], v_lo, v_hi, step)
                    marginal_ops += 5
                    ec, eo = _secant_tangent_envelope(a_lo, u_hi, j_cur, k_cur, step, r_c, s_c)
                    fs_steps += eo
                    m_cap = ec if ec <= uc else uc
                    if qc < m_cap:
                        m_cap = qc
                    pair_cap += m_cap
                blk_total += pair_cap if pair_cap <= qc else qc
            marg_raw_cap += blk_total
            inner_blocks.append((j_cur, k_cur, blk_total))
            j_cur = k_cur + 1
        l_cur = h_cur + 1

    marg_below = sum(c for _, hi_b, c in inner_blocks if hi_b <= q_curv)
    marg_straddle = sum(c for lo_b, hi_b, c in inner_blocks if lo_b <= q_curv < hi_b)
    marg_above = sum(c for lo_b, _, c in inner_blocks if lo_b > q_curv)
    assert marg_below + marg_straddle + marg_above == marg_raw_cap

    # Strict pre-widening non-singleton correlated MUR + Z^2 - T*Z + b*c*n = 0 above q_curv!
    # HARD GATE (BLK-R47-01): NEVER widen n_st == 1 -> 2 inside strict non-singleton cap.
    # Admit correlated MUR STRICTLY ONLY on blocks where EVERY active hyperbola arc has natural
    # pre-widening n_st >= 2 (or 0 active arcs proving empty hyperbola slice); on every block
    # containing ANY natural n_st == 1 arc, fall back to the sound pre-widening non-singleton
    # marginal block cap cap_b (blk_w >= 48).
    mur_ops = 0
    mur_arc_scan_ops = 0
    mur_inv_ops = 0
    mur_guard_bc_hits = 0
    mur_resonance_hits = 0
    mur_strict_eligible_blocks = 0
    mur_strict_all_ge2_blocks = 0
    mur_strict_empty_hyperbola_blocks = 0
    mur_fallback_mixed_blocks = 0
    mur_fallback_all_eq1_blocks = 0
    mur_strict_ge2_cells_evaluated = 0
    strict_mur_widened_1to2_cells = 0
    mur_strict_replaced_marginal_cap = 0
    mur_strict_replaced_new_cap = 0
    mur_above_cap = 0
    final_blocks: List[Tuple[int, int, int]] = []

    def _inv_p_counted(a_v: int, p: int) -> int:
        nonlocal mur_inv_ops
        am = a_v % p
        key = (am, p)
        got = inv_cache.get(key)
        if got is None:
            got = ipow_mod(am, p - 2, p)
            inv_cache[key] = got
            mur_inv_ops += p.bit_length()
        return got

    if apply_mur_above_curv:
        for j_b, k_b, cap_b in inner_blocks:
            if j_b <= q_curv:
                final_blocks.append((j_b, k_b, cap_b))
                continue
            b_v, c_v = _mur_choose_slope(a_lo, u_hi, j_b, k_b)
            arcs_b = _mur_legendre_arcs(a_lo, u_hi, j_b, k_b, b_v, c_v)
            mur_arc_scan_ops += 1 + len(arcs_b)
            blk_arcs: List[Tuple[int, int, int]] = []
            has_eq1 = False
            has_ge2 = False
            for t_v, ql, qh in arcs_b:
                for j_r in range(b_v):
                    mur_arc_scan_ops += 1
                    if (t_v - c_v * j_r) % b_v != 0:
                        continue
                    qf = ql + ((j_r - ql) % b_v)
                    if qf > qh:
                        continue
                    nat_n_st = 1 + (qh - qf) // b_v
                    blk_arcs.append((t_v, qf, nat_n_st))
                    if nat_n_st < 2:
                        has_eq1 = True
                    else:
                        has_ge2 = True
            if has_eq1:
                if has_ge2:
                    mur_fallback_mixed_blocks += 1
                else:
                    mur_fallback_all_eq1_blocks += 1
                mur_above_cap += cap_b
                final_blocks.append((j_b, k_b, cap_b))
                continue

            mur_strict_eligible_blocks += 1
            mur_strict_replaced_marginal_cap += cap_b
            if not blk_arcs:
                mur_strict_empty_hyperbola_blocks += 1
                blk_mur_cap = 0
            else:
                mur_strict_all_ge2_blocks += 1
                bc = b_v * c_v
                blk_mur_cap = 0
                for t_v, qf, n_st in blk_arcs:
                    # Live non-vacuous singleton guard: any admitted n_st < 2 arc increments singleton_cells_counted
                    if n_st < 2:
                        singleton_cells_counted += 1
                        continue
                    mur_strict_ge2_cells_evaluated += 1
                    uf = (t_v - c_v * qf) // b_v
                    mm = (1 << n_st) - 1
                    for p in head_primes:
                        mur_ops += 1
                        if bc % p == 0:
                            mur_guard_bc_hits += 1
                            sb = b_v % p
                            if sb == 0:
                                if qf % p == 0:
                                    mm = 0
                                    break
                            else:
                                mm &= ~_ap_bits_small(n_st, ((-qf) * _inv_p_counted(sb, p)) % p, p)
                                if mm == 0:
                                    break
                            sc = c_v % p
                            if sc == 0:
                                if uf % p == 0:
                                    mm = 0
                                    break
                            else:
                                mm &= ~_ap_bits_small(n_st, (uf * _inv_p_counted(sc, p)) % p, p)
                                if mm == 0:
                                    break
                        else:
                            bq = ((-qf) * _inv_p_counted(b_v, p)) % p
                            bu = (bq + (t_v % p) * _inv_p_counted(bc, p)) % p
                            mm &= ~_ap_bits_small(n_st, bq, p)
                            if mm == 0:
                                break
                            if bu == bq:
                                mur_resonance_hits += 1
                            else:
                                mm &= ~_ap_bits_small(n_st, bu, p)
                                if mm == 0:
                                    break
                    blk_mur_cap += mm.bit_count()
            use_cap = blk_mur_cap if blk_mur_cap <= cap_b else cap_b
            mur_strict_replaced_new_cap += use_cap
            mur_above_cap += use_cap
            final_blocks.append((j_b, k_b, use_cap))
        OP_RECEIPTS["mur_transport_rail_ops"] += mur_ops
        hybrid_raw_cap = marg_below + marg_straddle + mur_above_cap
    else:
        final_blocks = list(inner_blocks)
        hybrid_raw_cap = marg_raw_cap

    if singleton_cells_counted != 0 or strict_mur_widened_1to2_cells != 0:
        raise ValueError(
            f"Strict non-singleton MUR gate violated: singletons={singleton_cells_counted}, "
            f"widened={strict_mur_widened_1to2_cells}"
        )
    cap_val = hybrid_raw_cap if hybrid_raw_cap <= r_card else r_card
    floor_val = r_card - cap_val
    total_internal_ops = phase_ops + marginal_ops + fs_steps + mur_arc_scan_ops + mur_ops + mur_inv_ops

    return {
        "N": n_val,
        "window": [a_lo, u_hi],
        "head_cut": head_cut,
        "q_0": q_0,
        "q_curv": q_curv,
        "R": r_card,
        "marginal_raw_cap_total": marg_raw_cap,
        "marginal_raw_cap_below_q_curv": marg_below,
        "marginal_raw_cap_straddling_q_curv": marg_straddle,
        "marginal_raw_cap_above_q_curv": marg_above,
        "mur_applied_above_q_curv": apply_mur_above_curv,
        "mur_strict_eligible_blocks": mur_strict_eligible_blocks,
        "mur_strict_all_ge2_blocks": mur_strict_all_ge2_blocks,
        "mur_strict_empty_hyperbola_blocks": mur_strict_empty_hyperbola_blocks,
        "mur_fallback_mixed_blocks": mur_fallback_mixed_blocks,
        "mur_fallback_all_eq1_blocks": mur_fallback_all_eq1_blocks,
        "mur_strict_replaced_marginal_cap": mur_strict_replaced_marginal_cap,
        "mur_strict_replaced_new_cap": mur_strict_replaced_new_cap,
        "strict_nonsingleton_above_q_curv_cap": mur_above_cap,
        "mur_strict_ge2_cells_evaluated": mur_strict_ge2_cells_evaluated,
        "strict_mur_widened_1to2_cells": strict_mur_widened_1to2_cells,
        "mur_guard_p_div_bc_hits": mur_guard_bc_hits,
        "mur_resonance_bu_eq_bq_hits": mur_resonance_hits,
        "hybrid_correlated_raw_cap": hybrid_raw_cap,
        "cap": cap_val,
        "cap_over_R": fp_dict(cap_val, r_card),
        "floor": floor_val,
        "breaks_saturation": (cap_val < r_card),
        "inner_blocks_count": len(final_blocks),
        "min_inner_block_width": min_inner_width,
        "singleton_cells_counted": singleton_cells_counted,
        "phase_mask_ops": phase_ops,
        "mod_inv_ops_included": mod_inv_ops + mur_inv_ops,
        "marginal_ops": marginal_ops,
        "floor_descent_steps": fs_steps,
        "mur_arc_scan_ops": mur_arc_scan_ops,
        "mur_ops": mur_ops,
        "total_internal_ops": total_internal_ops,
        "occ_mod24_classes": sorted(occ_mod24),
        "final_blocks": final_blocks,
    }


def _diag_widened_1to2_mur_not_nonsingleton(
    a_lo: int,
    u_hi: int,
    q_curv: int,
    head_primes: Sequence[int],
    final_blocks: Sequence[Tuple[int, int, int]],
    inv_cache: Dict[Tuple[int, int], int],
) -> Dict[str, Any]:
    """Post-open diagnostic ONLY (strictly EXCLUDED from the non-singleton cap and internal ops):
    quantifies the natural n_st >= 2 vs natural n_st == 1 arc split across all above-q_curv blocks
    and separates survival from natural n_st >= 2 cells vs artificially widened 1 -> 2 cells.
    """
    above_blocks = 0
    nat_ge2_arcs = 0
    nat_eq1_arcs = 0
    max_nat_nst = 0
    surv_from_nat_ge2 = 0
    surv_from_widened_1to2 = 0

    def _inv_diag(a_v: int, p: int) -> int:
        am = a_v % p
        key = (am, p)
        got = inv_cache.get(key)
        if got is None:
            got = ipow_mod(am, p - 2, p)
            inv_cache[key] = got
        return got

    for j_b, k_b, _ in final_blocks:
        if j_b <= q_curv:
            continue
        above_blocks += 1
        b_v, c_v = _mur_choose_slope(a_lo, u_hi, j_b, k_b)
        bc = b_v * c_v
        arcs_b = _mur_legendre_arcs(a_lo, u_hi, j_b, k_b, b_v, c_v)
        for t_v, ql, qh in arcs_b:
            for j_r in range(b_v):
                if (t_v - c_v * j_r) % b_v != 0:
                    continue
                qf = ql + ((j_r - ql) % b_v)
                if qf > qh:
                    continue
                nat_n = 1 + (qh - qf) // b_v
                if nat_n > max_nat_nst:
                    max_nat_nst = nat_n
                was_widened = nat_n < 2
                if was_widened:
                    nat_eq1_arcs += 1
                    n_st = 2
                    if qf + b_v > k_b:
                        qf -= b_v
                else:
                    nat_ge2_arcs += 1
                    n_st = nat_n
                uf = (t_v - c_v * qf) // b_v
                mm = (1 << n_st) - 1
                for p in head_primes:
                    if bc % p == 0:
                        sb = b_v % p
                        if sb == 0:
                            if qf % p == 0:
                                mm = 0
                                break
                        else:
                            mm &= ~_ap_bits_small(n_st, ((-qf) * _inv_diag(sb, p)) % p, p)
                            if mm == 0:
                                break
                        sc = c_v % p
                        if sc == 0:
                            if uf % p == 0:
                                mm = 0
                                break
                        else:
                            mm &= ~_ap_bits_small(n_st, (uf * _inv_diag(sc, p)) % p, p)
                            if mm == 0:
                                break
                    else:
                        bq = ((-qf) * _inv_diag(b_v, p)) % p
                        bu = (bq + (t_v % p) * _inv_diag(bc, p)) % p
                        mm &= ~_ap_bits_small(n_st, bq, p)
                        if mm == 0:
                            break
                        if bu != bq:
                            mm &= ~_ap_bits_small(n_st, bu, p)
                            if mm == 0:
                                break
                bc_m = mm.bit_count()
                if was_widened:
                    surv_from_widened_1to2 += bc_m
                else:
                    surv_from_nat_ge2 += bc_m

    return {
        "used_in_strict_nonsingleton_cap": False,
        "above_q_curv_blocks_scanned": above_blocks,
        "natural_ge2_arcs_total": nat_ge2_arcs,
        "natural_eq1_arcs_total": nat_eq1_arcs,
        "total_arcs_scanned": nat_ge2_arcs + nat_eq1_arcs,
        "max_natural_n_st": max_nat_nst,
        "widened_1to2_diagnostic_above_cap": surv_from_nat_ge2 + surv_from_widened_1to2,
        "diagnostic_survival_from_natural_ge2_arcs": surv_from_nat_ge2,
        "diagnostic_survival_from_widened_1to2_arcs": surv_from_widened_1to2,
    }


# --- Preserved Zone-3 N = 100k Positive Control (+126 Floor, 0 Singletons) ---


def _enum_primitive_g4_on_carrier(a_lo: int, u_hi: int, r_set: Set[int], bank: DynamicPrimeBank) -> Set[int]:
    u_min = isqrt_int(a_lo >> 1)
    u_max = isqrt_int(u_hi)
    out: Set[int] = set()
    v_lo = 1
    v_hi = 0
    for u in range(u_max, u_min - 1, -1):
        u2 = u * u
        rem_lo = a_lo - u2
        rem_hi = u_hi - u2
        if rem_hi < 1:
            continue
        while v_lo * v_lo < rem_lo:
            v_lo += 1
        while (v_hi + 1) * (v_hi + 1) <= rem_hi:
            v_hi += 1
        if v_lo <= v_hi:
            v_cap = v_hi if v_hi < u else (u - 1)
            for v in range(v_lo, v_cap + 1):
                if ((u ^ v) & 1) == 1:
                    val = u2 + v * v
                    if val in r_set and bank.are_coprime_prime_scan(u, v):
                        out.add(val)
    return out


def _enum_primitive_a2_plus_d_b2(
    a_lo: int,
    u_hi: int,
    d_coeff: int,
    r_set: Set[int],
    bank: DynamicPrimeBank,
    require_odd_a: bool = False,
    require_not_div3_a: bool = False,
    require_opp_parity: bool = False,
) -> Set[int]:
    b_max = isqrt_int(u_hi // d_coeff)
    out: Set[int] = set()
    u_lo = isqrt_int(a_lo)
    u_hi_p = isqrt_int(u_hi)
    for b_v in range(1, b_max + 1):
        db2 = d_coeff * b_v * b_v
        rem_lo = a_lo - db2
        rem_hi = u_hi - db2
        if rem_hi < 1:
            break
        while u_hi_p > 0 and u_hi_p * u_hi_p > rem_hi:
            u_hi_p -= 1
        while u_lo > 0 and (u_lo - 1) * (u_lo - 1) >= rem_lo:
            u_lo -= 1
        if u_lo * u_lo < rem_lo:
            u_lo += 1
        start_u = 1 if u_lo < 1 else u_lo
        for a_v in range(start_u, u_hi_p + 1):
            if require_odd_a and (a_v & 1) == 0:
                continue
            if require_opp_parity and ((a_v ^ b_v) & 1) == 0:
                continue
            if require_not_div3_a and (a_v % 3) == 0:
                continue
            val = a_v * a_v + db2
            if val in r_set and bank.are_coprime_prime_scan(a_v, b_v):
                out.add(val)
    return out


def _k1_analytic_bounds_1m24(a_lo: int, u_hi: int, lo_q: int, hi_q: int, m1: int, m2: int) -> Tuple[int, int, int]:
    qa = isqrt_int((m2 * a_lo) // m1)
    k_amgm = ceil_isqrt_int(4 * m1 * m2 * a_lo)
    if (lo_q - 1) <= qa <= (hi_q + 1):
        k_mn = k_amgm
    else:
        ke_lo = m1 * lo_q + m2 * (a_lo // lo_q)
        ke_hi = m1 * hi_q + m2 * (a_lo // hi_q)
        ke_min = ke_lo if ke_lo <= ke_hi else ke_hi
        k_mn = k_amgm if k_amgm >= ke_min else ke_min
    km_lo = m1 * lo_q + m2 * ceil_div_int(u_hi, lo_q)
    km_hi = m1 * hi_q + m2 * ceil_div_int(u_hi, hi_q)
    k_mx = km_lo if km_lo >= km_hi else km_hi
    tr = (m1 + m2) % 24
    fk = k_mn + ((tr - k_mn) % 24)
    na = 0 if fk > k_mx else ((k_mx - fk) // 24 + 1)
    return fk, k_mx, na


def _widen_nonsingleton_mod24(ql: int, qr: int, b_lo: int, b_hi: int) -> Tuple[int, int, int]:
    assert b_hi - b_lo >= 48 and b_lo <= ql <= qr <= b_hi
    ql_w = ql
    qr_w = qr
    if qr_w - ql_w < 24:
        qr_w = ql_w + 24
        if qr_w > b_hi:
            qr_w = b_hi
            ql_w = qr_w - 24
    n_st = 1 + (qr_w - ql_w) // 24
    assert b_lo <= ql_w <= ql and qr <= qr_w <= b_hi and n_st >= 2
    return ql_w, qr_w, n_st


def advance_zone3_nonsingleton_rstar_47(bank: DynamicPrimeBank) -> Dict[str, Any]:
    """Pure-advance preservation of Zone-3 N = 100k strict non-singleton positive control
    (L = 29,985, q_0 = 29,989 -> floor >= +126, singleton_cells_counted == 0, 0 factorize_exact).
    """
    nv_pc = 100000
    anchor_a = 10080
    mid_pc = nv_pc * (nv_pc + 1)
    a_pc = mid_pc - 15000
    u_pc = a_pc + (30000 // 32) * 32
    w_pc = u_pc - a_pc + 1
    assert a_pc == 10000085000 and u_pc == 10000114984 and w_pc == 29985
    r_pc = build_head_rough_carrier(a_pc, u_pc, w_pc, bank)
    poly_r = pos_poly_from_positions(anchor_a, r_pc)
    q0_pc = bank.next_prime_after(w_pc)
    assert q0_pc == 29989

    g4_s = _enum_primitive_g4_on_carrier(a_pc, u_pc, r_pc, bank)
    g3_s = _enum_primitive_a2_plus_d_b2(a_pc, u_pc, 3, r_pc, bank, require_not_div3_a=True, require_opp_parity=True)
    g8_s = _enum_primitive_a2_plus_d_b2(a_pc, u_pc, 2, r_pc, bank, require_odd_a=True)
    poly_r_star = pos_poly_hadamard(
        pos_poly_hadamard(
            pos_poly_hadamard(poly_r, pos_poly_from_positions(anchor_a, g4_s)),
            pos_poly_from_positions(anchor_a, g3_s),
        ),
        pos_poly_from_positions(anchor_a, g8_s),
    )
    poly_nonstar = pos_poly_diff(poly_r, poly_r_star)
    r_card = pos_poly_eval_1_1(poly_r)
    r_star_card = pos_poly_eval_1_1(poly_r_star)
    r_nonstar_card = pos_poly_eval_1_1(poly_nonstar)
    assert r_card == 1601 and r_star_card + r_nonstar_card == r_card

    occupied_x_mod840: Set[int] = {r_s % 840 for (_, r_s), coeff in poly_r_star.items() if coeff != 0}
    r1_classes = [r for r in range(anchor_a) if (r % 24 == 1) and (r % 5 != 0) and (r % 7 != 0)]
    by_anchor_r1: Dict[int, List[int]] = {r: [] for r in r1_classes}
    p1_24: List[int] = []
    for p in bank.slice_range(w_pc, nv_pc):
        if (p % 24) == 1:
            p1_24.append(p)
            rm = p % anchor_a
            if rm in by_anchor_r1:
                by_anchor_r1[rm].append(p)

    mid_m = (a_pc + u_pc) >> 1
    slopes_678 = (1, 2, 3, 4, 6, 7, 8, 12)
    singleton_cells_counted = 0
    pre_exact_singleton_total = 0
    pre_exact_singleton_nonzero = 0
    narrow_subintervals_widened_lt24 = 0
    narrow_subintervals_widened_lt24_all = 0
    cap_r1_comp = 0
    comp_p1 = 0
    uncomp_p1 = 0
    total_ops = 0
    verified_src_bands = 0
    cur_hi = nv_pc

    while cur_hi >= q0_pc:
        max_h = cur_hi - q0_pc
        h_cands: List[int] = []
        h_v = cur_hi // 6
        if h_v > max_h:
            h_v = max_h
        if h_v < 48:
            h_v = 48
        while h_v >= 48:
            h_cands.append(h_v)
            h_v = (h_v * 6) // 8 if h_v > 240 else (h_v - 24)
        for hf in (240, 216, 192, 168, 144, 120, 96, 72, 48):
            if hf <= max_h and hf not in h_cands:
                h_cands.append(hf)
        best: Optional[Tuple[int, int, int, int, int, int, int, int]] = None
        for h_try in h_cands:
            b_lo = q0_pc if (cur_hi - h_try) < q0_pc else (cur_hi - h_try)
            if cur_hi - b_lo < 48:
                continue
            p1b = bisect_right_int(p1_24, cur_hi) - bisect_left_int(p1_24, b_lo)
            if p1b < 4:
                continue
            q_mid = (b_lo + cur_hi) >> 1
            qm2 = q_mid * q_mid
            for m2 in slopes_678:
                m1 = (m2 * mid_m + (qm2 >> 1)) // qm2
                if m1 < m2:
                    m1 = m2
                fk1, kmx1, na1 = _k1_analytic_bounds_1m24(a_pc, u_pc, b_lo, cur_hi, m1, m2)
                if 1 + na1 < p1b:
                    if best is None or (1 + na1) * best[1] < best[0] * p1b:
                        best = (1 + na1, p1b, b_lo, m1, m2, fk1, kmx1, na1)
            if best is not None and best[0] * 4 <= best[1] and h_try >= 480:
                break
        if best is None:
            b_step = q0_pc if (cur_hi - 240) < q0_pc else (cur_hi - 240)
            uncomp_p1 += bisect_right_int(p1_24, cur_hi) - bisect_left_int(p1_24, b_step)
            total_ops += 1
            cur_hi = b_step - 1
            continue
        ops_b, p1b, b_lo, m1, m2, fk1, kmx1, na1 = best
        q_src_b = bank.next_prime_after(b_lo - 1)
        sp_b = classify_species_14(q_src_b, [(q_src_b, 1)])
        if sp_b["species"] == "P_A" and proper_flicker(q_src_b, q_src_b * q_src_b) == 1 and depth_band(2, 0, q_src_b) == -1:
            verified_src_bands += 1
        else:
            uncomp_p1 += p1b
            cur_hi = b_lo - 1
            continue
        comp_p1 += p1b
        total_ops += ops_b
        band_cap = 0
        k_val = fk1
        while k_val <= kmx1:
            rem_a = k_val * k_val - 4 * m1 * m2 * a_pc
            if rem_a >= 0:
                d_hi = isqrt_int(rem_a)
                rem_u = k_val * k_val - 4 * m1 * m2 * u_pc
                d_lo = 0 if rem_u <= 0 else ceil_isqrt_int(rem_u)
                q1l = max(b_lo, ceil_div_int(k_val - d_hi, 2 * m1))
                q1r = min(cur_hi, (k_val - d_lo) // (2 * m1))
                q2l = max(b_lo, ceil_div_int(k_val + d_lo, 2 * m1))
                q2r = min(cur_hi, (k_val + d_hi) // (2 * m1))
                brs = (
                    ((min(q1l, q2l), max(q1r, q2r)),)
                    if (q1l <= q1r and q2l <= q2r and q1r >= q2l)
                    else ((q1l, q1r), (q2l, q2r))
                )
                for ql, qr in brs:
                    if ql > qr:
                        continue
                    pre_p1 = bisect_right_int(p1_24, qr) - bisect_left_int(p1_24, ql)
                    if ql == qr:
                        pre_exact_singleton_total += 1
                        if pre_p1 > 0:
                            pre_exact_singleton_nonzero += 1
                            singleton_cells_counted += 1
                    if qr - ql < 24:
                        narrow_subintervals_widened_lt24_all += 1
                        if pre_p1 > 0:
                            narrow_subintervals_widened_lt24 += 1
                    ql_w, qr_w, n_st = _widen_nonsingleton_mod24(ql, qr, b_lo, cur_hi)
                    if n_st < 2:
                        singleton_cells_counted += 1
                    if bisect_right_int(p1_24, qr_w) - bisect_left_int(p1_24, ql_w) == 0:
                        continue
                    for r_sl in r1_classes:
                        arr = by_anchor_r1[r_sl]
                        cnt = bisect_right_int(arr, qr_w) - bisect_left_int(arr, ql_w)
                        if cnt <= 0:
                            continue
                        poly_m = (m1 * r_sl) % anchor_a
                        diff_s = qr_sub_borrow(anchor_a, (1, k_val % anchor_a), (0, poly_m))
                        m2_u_m = diff_s[1] % anchor_a
                        _, r_24m2, _ = native_wheel_product_lift_shear(m2_u_m, 24, m2)
                        if anchor_a % (24 * m2) == 0 and r_24m2 != m2:
                            continue
                        _, _, u_cof_m2, rem_m2 = qr_grid(anchor_a, m2, m2_u_m)
                        if rem_m2 != 0:
                            continue
                        step_u = (anchor_a // m2) % 840
                        n_lifts = 1 if step_u == 0 else (2 if m2 == 8 else 7)
                        q_r840 = r_sl % 840
                        ok_occ = False
                        for j_l in range(n_lifts):
                            u_r840 = (u_cof_m2 + j_l * step_u) % 840
                            if (u_r840 % 24 != 1) or (depth_pulse_049(5, 1, u_r840) != 0) or (depth_pulse_049(7, 1, u_r840) != 0):
                                continue
                            x_c = qr_mul(840, (0, q_r840), (0, u_r840))
                            if x_c[1] in occupied_x_mod840:
                                ok_occ = True
                                break
                        if ok_occ:
                            band_cap += cnt
            k_val += 24
        cap_r1_comp += min(band_cap, p1b, r_star_card)
        cur_hi = b_lo - 1

    if singleton_cells_counted != 0 or pre_exact_singleton_nonzero != 0:
        raise ValueError(
            f"Zone-3 singleton gate violated: singletons={singleton_cells_counted}, "
            f"pre_exact_singleton_nonzero={pre_exact_singleton_nonzero}"
        )
    k1_sound = cap_r1_comp + uncomp_p1
    cap_pc = r_nonstar_card + (k1_sound if k1_sound <= r_star_card else r_star_card)
    floor_pc = r_card - cap_pc
    assert floor_pc >= 126 and total_ops < len(p1_24)
    return {
        "N": nv_pc,
        "window": [a_pc, u_pc],
        "q_0": q0_pc,
        "R": r_card,
        "R_star": r_star_card,
        "active_1mod24_primes": len(p1_24),
        "compressed_p1_covered": comp_p1,
        "uncompressed_p1": uncomp_p1,
        "total_macro_ops": total_ops,
        "verified_source_bands": verified_src_bands,
        "singleton_cells_counted": singleton_cells_counted,
        "pre_exact_singleton_total": pre_exact_singleton_total,
        "pre_exact_singleton_nonzero": pre_exact_singleton_nonzero,
        "narrow_subintervals_widened_lt24": narrow_subintervals_widened_lt24,
        "narrow_subintervals_widened_lt24_all": narrow_subintervals_widened_lt24_all,
        "cap_over_R": fp_dict(cap_pc, r_card),
        "floor": floor_pc,
        "preserves_zone3_plus126_floor": (floor_pc >= 126),
        "poly_r_star": poly_r_star,
    }


def run_track_leg_quad_mur_47(bank: DynamicPrimeBank) -> Dict[str, Any]:
    """Track 4B orchestrator: runs `advance_fullhead_and_correlated_mur_47` on Challenger
    `N = 104,300` and centered-pronic `N = 10^6` (with correlated MUR pushed down to `q_curv = 15,811`,
    0 singletons), preserves Zone-3 `N = 100k` (+126 floor), and runs full per-block post-open
    soundness checks + live 4-pillar verification.
    """
    anchor_a = 840
    inv_cache: Dict[Tuple[int, int], int] = {}
    total_singletons = 0

    # (1) Challenger N = 104,300 control
    a_ch, u_ch, w_ch = make_pronic_segment(CHALLENGER_N)
    r_ch = build_head_rough_carrier(a_ch, u_ch, w_ch, bank)
    poly_ch = pos_poly_from_positions(anchor_a, r_ch)
    adv_ch = advance_fullhead_and_correlated_mur_47(
        CHALLENGER_N, a_ch, u_ch, w_ch + 1, w_ch, poly_ch, False, bank, inv_cache
    )
    assert adv_ch["singleton_cells_counted"] == 0 and adv_ch["R"] == 97
    total_singletons += adv_ch["singleton_cells_counted"]

    ch_viol = 0
    if not (a_ch <= CHALLENGER_TARGET_X <= u_ch and CHALLENGER_TARGET_X in r_ch):
        ch_viol += 1
    if CHALLENGER_TARGET_Q * CHALLENGER_TARGET_U != CHALLENGER_TARGET_X:
        ch_viol += 1
    fac_ch = bank.factorize_exact(CHALLENGER_TARGET_X)
    sp_ch = classify_species_14(CHALLENGER_TARGET_X, fac_ch)
    cq_ch = qr_encode(CHALLENGER_TARGET_Q, anchor_a)
    cu_ch = qr_encode(CHALLENGER_TARGET_U, anchor_a)
    cx_ch = qr_mul(anchor_a, cq_ch, cu_ch)
    tw_ch, rs_ch, uc_ch, rm_ch = qr_grid(anchor_a, CHALLENGER_TARGET_Q, CHALLENGER_TARGET_X)
    c_sub_ch = qr_sub_borrow(anchor_a, cx_ch, (tw_ch, rs_ch))
    z_idx_ch = zero_fiber_wave_index(anchor_a, cq_ch[0], cq_ch[1], cu_ch[0], cu_ch[1])
    pf_ch = proper_flicker(CHALLENGER_TARGET_Q, CHALLENGER_TARGET_X)
    db_ch = depth_band(CHALLENGER_TARGET_Q, 0, CHALLENGER_TARGET_X)
    if (
        sp_ch["species"] != "P_B"
        or qr_decode(anchor_a, c_sub_ch) != 0
        or cx_ch[0] != z_idx_ch
        or uc_ch != CHALLENGER_TARGET_U
        or rm_ch != 0
        or pf_ch != 1
        or db_ch != (CHALLENGER_TARGET_Q - 1)
        or not (CHALLENGER_TARGET_TILE_LO <= CHALLENGER_TARGET_X <= CHALLENGER_TARGET_TILE_LO + 32)
    ):
        ch_viol += 1
    blk_cov = [
        (jb, kb, cb)
        for jb, kb, cb in adv_ch["final_blocks"]
        if jb <= CHALLENGER_TARGET_Q <= kb and cb > 0
    ]
    if len(blk_cov) != 1:
        ch_viol += 1
    if ch_viol != 0:
        raise ValueError(f"Challenger N=104300 control failed: viol={ch_viol}")

    # (2) Preserved Zone-3 N = 100k positive control (+126 floor, 0 singletons)
    z3_adv = advance_zone3_nonsingleton_rstar_47(bank)
    assert z3_adv["singleton_cells_counted"] == 0 and z3_adv["floor"] >= 126
    total_singletons += z3_adv["singleton_cells_counted"]
    z3_a = z3_adv["window"][0]
    z3_u = z3_adv["window"][1]
    z3_w = z3_u - z3_a + 1
    rs_set_z3 = pos_poly_to_set(10080, z3_adv["poly_r_star"])
    z3_truth_hits = 0
    for q_z in bank.slice_range(z3_w, 100000):
        u_q = (z3_a - 1) // q_z + 1
        x_q = q_z * u_q
        if x_q <= z3_u and u_q >= q_z and (x_q in rs_set_z3):
            z3_truth_hits += 1
    z3_ok = z3_adv["preserves_zone3_plus126_floor"] and (z3_adv["floor"] <= (1601 - z3_truth_hits))
    if not z3_ok:
        raise ValueError("Zone-3 N=100k post-open verification failed")

    # (3) Centered-pronic N = 10^6 with correlated MUR down to q_curv = 15,811 (0 singletons!)
    nv_1m = 1000000
    a_1m, u_1m, w_1m = make_pronic_segment(nv_1m)
    r_1m = build_head_rough_carrier(a_1m, u_1m, w_1m, bank)
    poly_1m = pos_poly_from_positions(anchor_a, r_1m)
    adv_1m = advance_fullhead_and_correlated_mur_47(
        nv_1m, a_1m, u_1m, w_1m + 1, w_1m, poly_1m, True, bank, inv_cache
    )
    assert adv_1m["singleton_cells_counted"] == 0
    assert adv_1m["R"] == 278 and adv_1m["q_curv"] == 15811
    assert adv_1m["marginal_raw_cap_total"] == 77947
    assert adv_1m["marginal_raw_cap_below_q_curv"] == 1294
    assert adv_1m["marginal_raw_cap_straddling_q_curv"] == 5
    assert adv_1m["marginal_raw_cap_above_q_curv"] == 76648
    total_singletons += adv_1m["singleton_cells_counted"]

    # Post-open truth & per-block soundness check across EVERY block of N = 10^6!
    miss_by_owner: Counter[int] = Counter()
    pa_list: List[int] = []
    for x_v in sorted(r_1m):
        facs = bank.factorize_exact(x_v)
        sp_x = classify_species_14(x_v, facs)
        if sp_x["species"] == "P_A":
            pa_list.append(x_v)
        else:
            q_own = facs[0][0]
            if q_own <= w_1m or proper_flicker(q_own, x_v) != 1:
                raise ValueError(f"Invalid N=1M owner q={q_own} for x={x_v}")
            miss_by_owner[q_own] += 1
    p_pa_1m = pos_poly_from_positions(anchor_a, pa_list)
    pa_had = pos_poly_eval_1_1(pos_poly_hadamard(poly_1m, p_pa_1m))
    comp_had = pos_poly_eval_1_1(pos_poly_diff(poly_1m, p_pa_1m))
    if (
        pa_had != 156
        or comp_had != 122
        or (pa_had + comp_had) != adv_1m["R"]
        or sum(miss_by_owner.values()) != comp_had
    ):
        raise ValueError(f"N=1M Hadamard P_A/composite partition mismatch: pa={pa_had}, comp={comp_had}")

    blocks_sound_checked = 0
    block_sound_viol = 0
    for jb, kb, cb in adv_1m["final_blocks"]:
        hits_b = sum(c_h for q_o, c_h in miss_by_owner.items() if jb <= q_o <= kb)
        if hits_b > cb:
            block_sound_viol += 1
        blocks_sound_checked += 1
    if block_sound_viol != 0:
        raise ValueError(f"N=1M per-block soundness failed: {block_sound_viol} violations")

    active_1m24_1m = sum(1 for p in bank.slice_range(w_1m, nv_1m) if (p % 24) == 1)
    assert active_1m24_1m == 9671 and total_singletons == 0 and adv_1m["strict_mur_widened_1to2_cells"] == 0

    diag_widened_1m = _diag_widened_1to2_mur_not_nonsingleton(
        a_1m, u_1m, adv_1m["q_curv"], bank.through(w_1m), adv_1m["final_blocks"], dict(inv_cache)
    )

    adv_1m_clean = {k: v for k, v in adv_1m.items() if k != "final_blocks"}
    adv_1m_clean["active_1mod24_primes"] = active_1m24_1m
    adv_1m_clean["post_open_PA"] = pa_had
    adv_1m_clean["post_open_composites"] = comp_had
    adv_1m_clean["post_open_composites_above_q_curv"] = sum(c for q, c in miss_by_owner.items() if q > 15811)
    adv_1m_clean["post_open_blocks_soundness_checked"] = blocks_sound_checked
    adv_1m_clean["post_open_blocks_soundness_violations"] = block_sound_viol
    adv_1m_clean["widened_1to2_diagnostic_only_not_nonsingleton"] = diag_widened_1m

    z3_clean = {k: v for k, v in z3_adv.items() if k != "poly_r_star"}
    z3_clean["post_open_rstar_hits"] = z3_truth_hits

    return {
        "N1M_correlated_mur_macro_blocks": adv_1m_clean,
        "zone3_N100k_plus126_control": z3_clean,
        "challenger_N104300_control": {
            "N": CHALLENGER_N,
            "counterexample_x": CHALLENGER_TARGET_X,
            "counterexample_q": CHALLENGER_TARGET_Q,
            "counterexample_u": CHALLENGER_TARGET_U,
            "qr_mul_840_coord": [cx_ch[0], cx_ch[1]],
            "zero_fiber_wave_index_840": z_idx_ch,
            "covering_macro_block": list(blk_cov[0]),
            "violations": ch_viol,
        },
        "flags": {
            "strip47_nonzero_singleton_cells_counted": total_singletons,
            "strip47_N1M_correlated_mur_macro_cap_over_R": dict(adv_1m["cap_over_R"]),
            "strip47_N1M_correlated_mur_macro_floor": int(adv_1m["floor"]),
            "strip47_N1M_total_internal_ops": int(adv_1m["total_internal_ops"]),
            "strip47_N1M_breaks_pronic_saturation_nonsingleton": bool(adv_1m["breaks_saturation"]),
            "strip47_N104300_and_N100k_zone3_controls_0_viol": (ch_viol == 0 and z3_ok),
        },
    }


# =============================================================================
# 8. Strict NFF-LAW-2c+ & ADV-R46-02 Key-Sensitive Self-Audit Gate
# =============================================================================


def _call_short_name(node: ast.Call) -> str:
    if isinstance(node.func, ast.Name):
        return node.func.id
    if isinstance(node.func, ast.Attribute):
        return node.func.attr
    return ""


def _root_target_name(node: ast.AST) -> Optional[str]:
    cur: ast.AST = node
    while isinstance(cur, (ast.Subscript, ast.Attribute)):
        cur = cur.value
    return cur.id if isinstance(cur, ast.Name) else None


def _collect_load_names(node: ast.AST) -> Set[str]:
    return {sub.id for sub in ast.walk(node) if isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Load)}


def _is_non_container_compute(node: ast.AST) -> bool:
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


def _expr_contains_mod(node: ast.AST) -> bool:
    for sub in ast.walk(node):
        if isinstance(sub, ast.BinOp) and isinstance(sub.op, ast.Mod):
            return True
    return False


def _expr_var_names(node: ast.AST) -> Set[str]:
    return {sub.id for sub in ast.walk(node) if isinstance(sub, ast.Name)}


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
                        return f"tuple_euc_swap({tgt_a},{src_b})"
                if isinstance(rhs_b, ast.Name) and rhs_b.id in rem_vars:
                    args = rem_vars[rhs_b.id]
                    if tgt_a in args and src_b in args:
                        return f"divmod_euc_swap({tgt_a},{src_b})"
    for r_var, args in rem_vars.items():
        receives_r = {t for (t, s) in simple_assigns if s == r_var}
        for tgt_b in receives_r:
            if tgt_b in args:
                for tgt_a, src in simple_assigns:
                    if src == tgt_b and tgt_a != tgt_b and tgt_a in args:
                        return f"seq_euc_swap({tgt_a},{tgt_b})"
    return None


def _analyze_fn_liveness_adv_r46_02(
    fn_node: ast.FunctionDef,
    fn_name: str,
    check_pure_advance: bool,
    carrier_names: Set[str],
    pillar_map: Dict[str, Set[str]],
) -> Dict[str, Any]:
    """Key-sensitive backward live-sink anti-theater analysis (ADV-R46-02)."""
    param_names: Set[str] = {a.arg for a in fn_node.args.args}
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
            cur_t: ast.AST = node.target
            while isinstance(cur_t, (ast.Subscript, ast.Attribute)):
                if isinstance(cur_t, ast.Subscript):
                    _walk_p1(cur_t.slice, in_assert, in_ret_dict)
                cur_t = cur_t.value
            _walk_p1(node.value, in_assert, in_ret_dict)
            return
        if isinstance(node, (ast.Assign, ast.AnnAssign)):
            tgts = node.targets if isinstance(node, ast.Assign) else [node.target]
            val = node.value
            for tgt in tgts:
                if isinstance(tgt, ast.Name) and val is not None:
                    if isinstance(val, ast.Dict):
                        dict_like_vars.add(tgt.id)
                        if any(
                            (k_n is None) or (not (isinstance(k_n, ast.Constant) and isinstance(k_n.value, str)))
                            for k_n in val.keys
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
            if val is not None:
                _walk_p1(val, in_assert, in_ret_dict)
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

    for st in fn_node.body:
        _walk_p1(st, False, False)

    str_keyed_dict_vars = (dict_like_vars - non_dict_vars) - non_str_keyed_dict_vars
    live_read_seeds: Set[str] = set()
    def_edges: Dict[str, Set[str]] = {}
    aug_targets: Set[str] = set()
    bare_discards: List[str] = []
    assigned_records: List[Tuple[int, List[str], List[str], str]] = []
    ret_inline_hits: List[str] = []
    assert_direct_hits: List[str] = []
    direct_fac_hits: List[str] = []
    direct_live_pillars: Set[str] = set()
    fac_names = {"factorize_exact"}

    def _pils(cn: str) -> Set[str]:
        return {pil for pil, nms in pillar_map.items() if cn in nms}

    def _scan_calls(node: ast.AST, in_assert: bool, in_ret_dict: bool, in_live: bool) -> None:
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            return
        if isinstance(node, ast.Call):
            cn = _call_short_name(node)
            if check_pure_advance and cn in fac_names:
                direct_fac_hits.append(f"{cn}@L{node.lineno}")
            if cn in carrier_names:
                if in_assert:
                    assert_direct_hits.append(f"{cn}@L{node.lineno}")
                elif in_ret_dict:
                    ret_inline_hits.append(f"{cn}@L{node.lineno}")
                elif in_live:
                    direct_live_pillars.update(_pils(cn))
        for ch in ast.iter_child_nodes(node):
            _scan_calls(ch, in_assert, in_ret_dict, in_live)

    def _collect_dict_rhs(dict_node: ast.Dict, tgt_var: str) -> Set[str]:
        is_iter = tgt_var in iterated_dict_vars
        live_rhs: Set[str] = set()
        for k_n, v_n in zip(dict_node.keys, dict_node.values):
            if k_n is not None:
                live_rhs.update(_collect_load_names(k_n))
            if v_n is None:
                continue
            if (not is_iter) and isinstance(k_n, ast.Constant) and isinstance(k_n.value, str):
                if k_n.value in live_str_keys_read:
                    live_rhs.update(_collect_dict_rhs(v_n, tgt_var) if isinstance(v_n, ast.Dict) else _collect_load_names(v_n))
                else:
                    return_dict_loads.update(_collect_load_names(v_n))
                    _scan_calls(v_n, False, True, False)
            else:
                live_rhs.update(_collect_dict_rhs(v_n, tgt_var) if isinstance(v_n, ast.Dict) else _collect_load_names(v_n))
        return live_rhs

    def _walk_p2(st: ast.stmt) -> None:
        if isinstance(st, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            return
        if isinstance(st, ast.Assert):
            _scan_calls(st.test, True, False, False)
            return
        if isinstance(st, ast.Return):
            if st.value is not None:
                if isinstance(st.value, ast.Dict):
                    _scan_calls(st.value, False, True, False)
                elif isinstance(st.value, ast.Name):
                    if st.value.id not in str_keyed_dict_vars:
                        live_read_seeds.add(st.value.id)
                else:
                    live_read_seeds.update(_collect_load_names(st.value))
                    _scan_calls(st.value, False, False, True)
            return
        if isinstance(st, (ast.If, ast.While)):
            live_read_seeds.update(_collect_load_names(st.test))
            _scan_calls(st.test, False, False, True)
            for b_st in st.body + st.orelse:
                _walk_p2(b_st)
            return
        if isinstance(st, ast.For):
            live_read_seeds.update(_collect_load_names(st.iter))
            _scan_calls(st.iter, False, False, True)
            for b_st in st.body + st.orelse:
                _walk_p2(b_st)
            return
        if isinstance(st, ast.Raise):
            for ch in ast.iter_child_nodes(st):
                live_read_seeds.update(_collect_load_names(ch))
                _scan_calls(ch, False, False, True)
            return
        if isinstance(st, ast.Expr) and isinstance(st.value, ast.Call):
            cn = _call_short_name(st.value)
            if cn in carrier_names:
                bare_discards.append(f"{cn}@L{st.lineno}")
            if isinstance(st.value.func, ast.Attribute):
                recv = _root_target_name(st.value.func.value)
                rhs_v: Set[str] = set()
                for a_arg in st.value.args:
                    if isinstance(a_arg, ast.Dict) and recv is not None and recv not in param_names and (not recv.isupper()):
                        rhs_v.update(_collect_dict_rhs(a_arg, recv))
                    else:
                        rhs_v.update(_collect_load_names(a_arg))
                if recv is not None:
                    if recv in param_names or recv.isupper():
                        live_read_seeds.update(rhs_v)
                        _scan_calls(st.value, False, False, True)
                    else:
                        def_edges.setdefault(recv, set()).update(rhs_v)
            return
        if isinstance(st, ast.AugAssign):
            tgt_a = _root_target_name(st.target)
            rhs_vars_a = _collect_load_names(st.value)
            rhs_cs_a = [
                _call_short_name(sub)
                for sub in ast.walk(st.value)
                if isinstance(sub, ast.Call) and _call_short_name(sub) in carrier_names
            ]
            if tgt_a is not None:
                if tgt_a in param_names or tgt_a.isupper():
                    live_read_seeds.update(rhs_vars_a)
                    _scan_calls(st.value, False, False, True)
                else:
                    aug_targets.add(tgt_a)
                    def_edges.setdefault(tgt_a, set()).update(rhs_vars_a)
                    if rhs_cs_a:
                        assigned_records.append((st.lineno, [tgt_a], rhs_cs_a, "augassign"))
            return
        if isinstance(st, (ast.Assign, ast.AnnAssign)) and st.value is not None:
            val = st.value
            tgts = st.targets if isinstance(st, ast.Assign) else [st.target]
            t_names: List[str] = []
            idx_vars: Set[str] = set()
            for tgt in tgts:
                if isinstance(tgt, (ast.Subscript, ast.Attribute)):
                    rn_t = _root_target_name(tgt)
                    if rn_t is not None and rn_t != "_":
                        t_names.append(rn_t)
                    cur_s2: ast.AST = tgt
                    while isinstance(cur_s2, (ast.Subscript, ast.Attribute)):
                        if isinstance(cur_s2, ast.Subscript):
                            idx_vars.update(_collect_load_names(cur_s2.slice))
                        cur_s2 = cur_s2.value
                else:
                    for sub_t in ast.walk(tgt):
                        if isinstance(sub_t, ast.Name) and isinstance(sub_t.ctx, ast.Store) and sub_t.id != "_":
                            t_names.append(sub_t.id)
            calls_rhs = [
                _call_short_name(sub)
                for sub in ast.walk(val)
                if isinstance(sub, ast.Call) and _call_short_name(sub) in carrier_names
            ]
            if check_pure_advance:
                for sub in ast.walk(val):
                    if isinstance(sub, ast.Call) and _call_short_name(sub) in fac_names:
                        direct_fac_hits.append(f"{_call_short_name(sub)}@L{sub.lineno}")
            if calls_rhs and len(t_names) == 0:
                bare_discards.append(f"{calls_rhs[0]}@L{st.lineno}")
                return
            for tn in t_names:
                rhs_eff = _collect_dict_rhs(val, tn) if isinstance(val, ast.Dict) else _collect_load_names(val)
                if tn in param_names or tn.isupper():
                    live_read_seeds.update(rhs_eff | idx_vars)
                    _scan_calls(val, False, False, True)
                else:
                    def_edges.setdefault(tn, set()).update(rhs_eff | idx_vars)
                    if (
                        (tn in all_non_assert_loads)
                        and (tn not in aug_targets)
                        and (len(calls_rhs) == 0)
                        and _is_non_container_compute(val)
                    ):
                        live_read_seeds.update(rhs_eff | idx_vars)
            if calls_rhs and len(t_names) > 0 and (not isinstance(val, ast.Dict)):
                assigned_records.append((st.lineno, t_names, calls_rhs, "assign"))
            return

    for st in fn_node.body:
        _walk_p2(st)

    live_vars: Set[str] = set(live_read_seeds)
    dq_live: deque[str] = deque(live_read_seeds)
    while dq_live:
        v_cur = dq_live.popleft()
        for src_v in def_edges.get(v_cur, ()):
            if src_v not in live_vars:
                live_vars.add(src_v)
                dq_live.append(src_v)

    live_pillars: Set[str] = set(direct_live_pillars)
    dead_or_sidecar_hits: List[str] = []
    for ln, t_names, c_calls, _ in assigned_records:
        if any(nm in live_vars for nm in t_names):
            for cn in c_calls:
                live_pillars.update(_pils(cn))
        else:
            dead_or_sidecar_hits.append(f"{t_names}:{c_calls}@L{ln}")

    ok_fn = (
        len(bare_discards) == 0
        and len(dead_or_sidecar_hits) == 0
        and len(ret_inline_hits) == 0
        and len(assert_direct_hits) == 0
        and len(direct_fac_hits) == 0
    )
    return {
        "fn": fn_name,
        "live_pillars": sorted(live_pillars),
        "bare_discards": bare_discards,
        "dead_or_sidecar_hits": dead_or_sidecar_hits,
        "ret_inline_hits": ret_inline_hits,
        "assert_direct_hits": assert_direct_hits,
        "direct_fac_hits": direct_fac_hits,
        "ok": ok_fn,
    }


def self_audit_nff_law_2c_plus(script_path: Path, nla_used_symbols: Sequence[str]) -> Dict[str, Any]:
    """Full AST NFF-LAW-2c+ & ADV-R46-02 key-sensitive 4-pillar liveness self-audit."""
    OP_RECEIPTS["self_audit_checks"] += 1
    raw_bytes = script_path.read_bytes()
    non_ascii_src = sum(1 for b in raw_bytes if b >= 128)
    src = raw_bytes.decode("ascii")
    tree = ast.parse(src, filename=str(script_path))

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
    banned_frags = ("g" + "cd", "l" + "cm", "si" + "eve", "fl" + "oat")
    banned_exact = {
        "l" + "pf",
        "s" + "pf",
        "lpf_" + "arr",
        "spf_" + "arr",
        "spf_" + "table",
        "build_" + "spf",
        "mobius_" + "table_1d",
        "Akat" + "suka",
        "rosser_" + "iwaniec",
        "selberg_" + "F",
        "buchstab_" + "f",
        "e_" + "gamma",
        "harm_" + "sum",
        "w_" + "42",
        "y_damp_" + "42",
        "Frac" + "tion",
    }

    ast_pow_cnt = 0
    pow_call_cnt = 0
    truediv_cnt = 0
    inexact_lit_cnt = 0
    stepped_slice_cnt = 0
    euc_while_hits: List[str] = []
    banned_hits: List[str] = []
    nodes_walked = 0

    fn_calls: Dict[str, Set[str]] = {}
    fn_nodes: Dict[str, ast.FunctionDef] = {}
    top_level_fns: List[str] = []
    all_called_names: Set[str] = set()

    for st in tree.body:
        if isinstance(st, ast.FunctionDef):
            top_level_fns.append(st.name)

    for node in ast.walk(tree):
        nodes_walked += 1
        if isinstance(node, ast.FunctionDef):
            fn_nodes[node.name] = node
            if any(f in node.name.lower() for f in banned_frags) or node.name in banned_exact:
                banned_hits.append(f"def:{node.name}@L{node.lineno}")
            callees: Set[str] = set()
            for sub in ast.walk(node):
                if isinstance(sub, ast.Call):
                    cn = _call_short_name(sub)
                    if cn:
                        callees.add(cn)
            fn_calls[node.name] = callees
        if isinstance(node, ast.Call):
            cn = _call_short_name(node)
            if cn:
                all_called_names.add(cn)
            if isinstance(node.func, ast.Name) and node.func.id in ("p" + "ow", "fl" + "oat", "com" + "plex"):
                pow_call_cnt += 1
        elif isinstance(node, ast.Pow):
            ast_pow_cnt += 1
        elif isinstance(node, ast.Div):
            truediv_cnt += 1
        elif isinstance(node, ast.Constant):
            if not isinstance(node.value, (int, bool, str, bytes, type(None), type(...))):
                inexact_lit_cnt += 1
        elif isinstance(node, ast.Import):
            for al in node.names:
                if al.name.split(".")[0] in banned_imports:
                    banned_hits.append(f"import:{al.name}@L{node.lineno}")
        elif isinstance(node, ast.ImportFrom):
            if (node.module or "").split(".")[0] in banned_imports:
                banned_hits.append(f"from:{node.module}@L{node.lineno}")
        elif isinstance(node, ast.Name):
            if any(f in node.id.lower() for f in banned_frags) or node.id in banned_exact:
                banned_hits.append(f"name:{node.id}@L{node.lineno}")
        elif isinstance(node, ast.Attribute):
            if any(f in node.attr.lower() for f in banned_frags) or node.attr in banned_exact or node.attr == "to_" + "csv":
                banned_hits.append(f"attr:.{node.attr}@L{node.lineno}")
        elif isinstance(node, ast.Slice):
            if node.step is not None:
                stepped_slice_cnt += 1
        elif isinstance(node, ast.While):
            reason = _detect_euclidean_while(node)
            if reason is not None:
                euc_while_hits.append(f"{reason}@L{node.lineno}")

    dead_functions = [fn for fn in top_level_fns if fn != "main" and fn not in all_called_names]
    top_set = set(top_level_fns)
    missing_nla_syms = [s for s in nla_used_symbols if (s not in top_set) or (s not in all_called_names)]

    def reachable(start: str) -> Set[str]:
        seen: Set[str] = set()
        stack = list(fn_calls.get(start, set()))
        while stack:
            cur = stack.pop()
            if cur in seen:
                continue
            seen.add(cur)
            for nxt in fn_calls.get(cur, set()):
                if nxt not in seen:
                    stack.append(nxt)
        return seen

    pillar_map: Dict[str, Set[str]] = {
        "p1_grid_qr": {"qr_grid", "qr_encode", "qr_decode", "qr_mul", "qr_sub_borrow"},
        "p2_flicker_val": {"b_pulse_z", "depth_pulse_049", "depth_band", "band_pass_049", "proper_flicker", "active_switch_165"},
        "p3_species_rsc": {"classify_species_14", "rsc_profile"},
        "p4_hadamard_poly": {"pos_poly_from_positions", "pos_poly_hadamard", "pos_poly_diff", "pos_poly_eval_1_1"},
    }
    carrier_names: Set[str] = set()
    for pset in pillar_map.values():
        carrier_names.update(pset)

    producer_audit: Dict[str, Any] = {}
    liveness_gate_ok = True
    liveness_violations: List[str] = []
    for fn_name in sorted(top_level_fns):
        if not (fn_name.startswith("advance_") or fn_name.startswith("run_track_")):
            continue
        reach = reachable(fn_name)
        is_adv = fn_name.startswith("advance_")
        trans_fac = is_adv and ("factorize_exact" in reach)
        live_rep = _analyze_fn_liveness_adv_r46_02(fn_nodes[fn_name], fn_name, is_adv, carrier_names, pillar_map)
        # Collect transitive live pillars from direct calls + called advance helpers
        all_pils = set(live_rep["live_pillars"])
        for sub_fn in reach:
            if sub_fn in fn_nodes and (sub_fn.startswith("advance_") or sub_fn.startswith("_")):
                sub_rep = _analyze_fn_liveness_adv_r46_02(fn_nodes[sub_fn], sub_fn, is_adv, carrier_names, pillar_map)
                all_pils.update(sub_rep["live_pillars"])
                if not sub_rep["ok"]:
                    live_rep["ok"] = False
        has_all4 = len(all_pils) == 4 and ("b_pulse_z" in reach)
        ok_prod = has_all4 and (not trans_fac) and live_rep["ok"]
        if not ok_prod:
            liveness_gate_ok = False
            liveness_violations.append(
                f"{fn_name}: pils={sorted(all_pils)}, tfac={trans_fac}, rep={live_rep}"
            )
        producer_audit[fn_name] = {
            "live_pillars": sorted(all_pils),
            "zero_transitive_factorize_in_advance": (not trans_fac),
            "adv_r46_02_liveness_ok": ok_prod,
        }

    passed = (
        non_ascii_src == 0
        and ast_pow_cnt == 0
        and pow_call_cnt == 0
        and truediv_cnt == 0
        and inexact_lit_cnt == 0
        and stepped_slice_cnt == 0
        and len(euc_while_hits) == 0
        and len(banned_hits) == 0
        and len(dead_functions) == 0
        and len(missing_nla_syms) == 0
        and len(producer_audit) >= 10
        and liveness_gate_ok
    )
    assert passed, (
        f"Self-audit failed: dead={dead_functions}, banned={banned_hits}, euc={euc_while_hits}, "
        f"missing_nla={missing_nla_syms}, liveness={liveness_violations}"
    )
    return {
        "audit_passed": passed,
        "nodes_walked": nodes_walked,
        "non_ascii_source_bytes": non_ascii_src,
        "ast_pow_count": ast_pow_cnt,
        "pow_call_count": pow_call_cnt,
        "truediv_count": truediv_cnt,
        "inexact_literal_count": inexact_lit_cnt,
        "stepped_slice_count": stepped_slice_cnt,
        "euclidean_while_hits": euc_while_hits,
        "banned_hits": banned_hits,
        "dead_functions": dead_functions,
        "missing_native_layer_audit_symbols": missing_nla_syms,
        "adv_r46_02_liveness_gate_ok": liveness_gate_ok,
        "producer_liveness_audit": producer_audit,
    }


def count_json_inexact_nums(obj: Any) -> int:
    if obj is None or isinstance(obj, (bool, int, str)):
        return 0
    if isinstance(obj, dict):
        return sum(count_json_inexact_nums(v) for v in obj.values())
    if isinstance(obj, (list, tuple)):
        return sum(count_json_inexact_nums(v) for v in obj)
    return 1


def _has_iso_datetime_str(text: str) -> bool:
    n = len(text)
    for i in range(n - 15):
        if (
            text[i] == "2"
            and text[i + 1] == "0"
            and text[i + 4] == "-"
            and text[i + 7] == "-"
            and text[i + 10] in ("T", " ")
            and text[i + 13] == ":"
            and text[i + 2 : i + 4].isdigit()
            and text[i + 5 : i + 7].isdigit()
            and text[i + 8 : i + 10].isdigit()
            and text[i + 11 : i + 13].isdigit()
            and text[i + 14 : i + 16].isdigit()
        ):
            return True
    return False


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
            if _has_iso_datetime_str(node):
                hits.append(f"iso:{path}")

    _walk(obj, "$")
    return hits


def fingerprint_custody_files() -> Dict[str, Any]:
    out: Dict[str, Any] = {}
    for key, rel_path in sorted(CUSTODY_FILES.items()):
        abs_path = Path(os.path.join(str(EFT_ROOT), rel_path))
        nbytes, digest = sha256_file(abs_path)
        out[key] = {"rel_path": rel_path, "bytes": nbytes, "sha256": digest}
    return out


# =============================================================================
# 9. Main Orchestration & Deterministic Receipt Sealing
# =============================================================================


def main() -> int:
    # 1. Seal prospective forecast BEFORE running computations
    prospective_sha = sha256_bytes(canonical_json_bytes(PROSPECTIVE_FORECAST))

    # 2. Canonical 5-step native_layer_audit citing actual used functions in this script
    native_layer_audit: Dict[str, Any] = {
        "korial_vs_power_primorial_disambiguated": True,
        "zero_unjustified_omissions": True,
        "all_omitted_layers_justified": True,
        "unjustified_omissions": 0,
        "steps": {
            "1_absorb": {
                "used_symbols": [
                    "korial_prod",
                    "factorial_int",
                    "primorial_prod",
                    "totient_primorial",
                    "head_only_minimal_anchor",
                    "prime_power_register",
                ],
                "description": (
                    "Absorb factorial-primorial cosets A_N = Gamma_N * W_N, sharp 4*W_N square-invariant lifts, "
                    "#169 headOnlyMinAnchor A*(N, B), consecutive-product K-orial K(a, L), and #049 shared "
                    "square absorber valuation splits with zero runtime common-divisor loops."
                ),
                "omitted_layers": [
                    {
                        "layer": "Power-primorial korialAnchorOf(k) = (P_n#)^k (#151) inside valuation-lock anchors",
                        "justification": (
                            "Explicitly disambiguated from consecutive-product K-orial K(a, L) (#125/#167/#169); "
                            "power-primorials fail valuation lock whenever v_p(r) >= k and cannot replace A*(N, B)."
                        ),
                    }
                ],
                "unjustified_omissions": 0,
            },
            "2_resolve": {
                "used_symbols": [
                    "qr_grid",
                    "qr_encode",
                    "qr_decode",
                    "qr_mul",
                    "qr_sub_borrow",
                    "rsc_profile",
                    "classify_species_14",
                    "chi4_int",
                    "reciprocity_carry",
                    "zero_fiber_wave_index",
                ],
                "description": (
                    "Resolve exact coordinates, chiral signs, and marks via #010/#013 GridCoord/WaveShear/"
                    "qr_mul/qr_sub_borrow, #026/#027 IndexedRSC + 14-species (source-only in advance_*, full "
                    "post-open in run_track_*), mod-4 chirality chi4_int, and ReciprocityRules carry/wave index."
                ),
                "omitted_layers": [
                    {
                        "layer": "2D Gaussian OMC Z[i] prime-pair enumeration (ComplexOMCAndRational3DInversionBridge)",
                        "justification": (
                            "Read-only custody anchor for Cayley harmonic structure; 1D Cayley-Lambert OMC and "
                            "unified Legendre discriminant Z^2 - T*Z + b*c*n = 0 operate strictly on Z/Q."
                        ),
                    }
                ],
                "unjustified_omissions": 0,
            },
            "3_eliminate": {
                "used_symbols": [
                    "b_pulse_z",
                    "depth_pulse_049",
                    "depth_band",
                    "band_pass_049",
                    "active_switch_165",
                    "proper_flicker",
                    "vp_nat",
                    "build_head_rough_carrier",
                    "native_wheel_product_lift_shear",
                ],
                "description": (
                    "Eliminate composites strictly under square cutoff q^2 <= x via #016 b_pulse_z, "
                    "#049 depthPulse/depthBand/bandPass, #165 ProperFlicker & active switch, #166 vpNat, "
                    "and forward pure-addition head-rough carrier construction (zero CubeShell proxies)."
                ),
                "omitted_layers": [
                    {
                        "layer": "Legacy ES_Zeros / FiberSpace / FiveUP and textbook sieve majorants",
                        "justification": (
                            "Permanently banned under LAW-4 and NFF-LAW-2c+; replaced by exact #016/#049/#165 "
                            "discrete flicker and prime-power valuation registers."
                        ),
                    }
                ],
                "unjustified_omissions": 0,
            },
            "4_transfer": {
                "used_symbols": [
                    "iv_rat",
                    "iv_pos_add",
                    "iv_sub_gen",
                    "iv_pos_mul",
                    "iv_pos_div_int",
                    "iv_pos_div",
                    "advance_g8_flog_inverse_47",
                    "advance_typed_chiral_and_power_qr_47",
                    "advance_coset_scaling_spine_47",
                ],
                "description": (
                    "Transfer rational log/inversion scales via 1-step Quartic Geode fLog inverse chart "
                    "with certified pure-integer dyadic RationalPincer enclosures across all 6 anchors "
                    "A in {24..9699690}, plus zero-Euclidean prime-power CRT and affine P_{n+1} clock transport."
                ),
                "omitted_layers": [
                    {
                        "layer": "Continuous Real.log / Complex contour Mellin bridge (RiemannHypothesis/ComplexBridge/**)",
                        "justification": (
                            "Excluded from pure-discrete W1 tracks by LAW-4 and NFF-LAW-2c+ zero-inexact-real "
                            "quarantine; replaced faithfully by certified pure-integer dyadic atanh/Geode enclosures."
                        ),
                    }
                ],
                "unjustified_omissions": 0,
            },
            "5_bound_residual": {
                "used_symbols": [
                    "pos_poly_from_positions",
                    "pos_poly_to_set",
                    "pos_poly_hadamard",
                    "pos_poly_diff",
                    "pos_poly_eval_1_1",
                    "lattice_floor_sum_rec",
                    "advance_fullhead_and_correlated_mur_47",
                    "advance_zone3_nonsingleton_rstar_47",
                ],
                "description": (
                    "Bound residual tail survival using sparse W_A positional Hadamard set algebra, "
                    "recursive axis-transpose lattice_floor_sum_rec secant/tangent macro-blocks, "
                    "correlated non-singleton MUR above q_curv = 15,811 (singleton_cells_counted == 0), "
                    "and preserved Zone-3 +126 R* positive control."
                ),
                "omitted_layers": [
                    {
                        "layer": "Singleton factor-pair enumeration below q_curv = 15,811 inside non-singleton advance_* caps",
                        "justification": (
                            "Explicitly prohibited in strict non-singleton macro compression (singleton_cells_counted "
                            "== 0 asserted on every block); below q_curv, Delta_q_max(q) = q / q_curv < 1 forbids "
                            "natural n_st >= 2 linear tangent strips."
                        ),
                    }
                ],
                "unjustified_omissions": 0,
            },
        },
    }

    all_nla_syms: List[str] = []
    for step_obj in native_layer_audit["steps"].values():
        all_nla_syms.extend(step_obj["used_symbols"])

    # 3. Run strict NFF-LAW-2c+ + ADV-R46-02 key-sensitive 4-pillar liveness self-audit
    self_audit = self_audit_nff_law_2c_plus(SCRIPT_PATH, all_nla_syms)

    # 4. Fingerprint read-only Lean custody anchors
    custody_rec = fingerprint_custody_files()

    # 5. Dynamically grow pure-addition RASTER prime bank from isqrt_int(max_address)
    max_n = 1000000
    max_address = (max_n + 1) * (max_n + 1) - 1
    bank = DynamicPrimeBank()
    dyn_horizon = bank.ensure_for_max_address(max_address)
    assert dyn_horizon == max_n
    print(
        f"[R47-W1] Dynamic bank: {len(bank.primes)} primes <= {bank.covered} from isqrt({max_address})",
        flush=True,
    )

    # 6. Execute all 4 tracks
    t1_cayley = run_track_cayley_omc_47(bank)
    print(
        f"[R47-W1] Track 1 (47-CAYLEY-OMC): {t1_cayley['advance']['four_way_and_lambert']['pairs_checked']} pairs, "
        f"{t1_cayley['advance']['shared_square_absorber_and_val_split']['valuation_split_checks']} val splits, "
        f"{t1_cayley['advance']['unified_legendre_discriminant_and_bc_guard']['quad_checks']} Legendre quads, 0 viol",
        flush=True,
    )

    t2_hist = run_track_typed_chiral_power_qr_47(bank)
    t2_c = t2_hist["advance"]["typed_chiral_affine_cosets"]
    t2_p = t2_hist["advance"]["guarded_power_qr_carry"]
    print(
        f"[R47-W1] Track 2 (47-TYPED-CHIRAL-POWERQR): {t2_c['cases']} affine cases "
        f"(untyped_err={t2_c['untyped_wrong']}, halve_err={t2_c['halve_wrong']}, unequal_chiral={t2_c['unequal_chiral_populations']}), "
        f"{t2_p['exchange_tests']} power-QR, {t2_p['power_grid_transport_checks']} transport, 0 viol",
        flush=True,
    )

    t3_coset = run_track_coset_scaling_47(bank)
    print(
        f"[R47-W1] Track 3 (47-COSET-SCALING): N=2..11 4*W_N sharp, "
        f"{t3_coset['advance']['unified_divisibility_chain']['pairs_N_ge_2B_B_ge_4_checked']} div-chain pairs, "
        f"{t3_coset['advance']['affine_pn1_clock']['total_slot_checks_N5_N6_N7']} clock slots, 0 viol",
        flush=True,
    )

    t4a_g8 = run_track_g8_flog_and_carrier_gate_47(bank)
    t4a_f = t4a_g8["advance_flog"]
    print(
        f"[R47-W1] Track 4A (47-G8-FLOG): {t4a_f['anchors_passed_le_1e18']}/6 anchors <= 1e-18 (incl A=24), "
        f"ops Geode={t4a_f['total_ops_geode_1step']} vs AdaptBis={t4a_f['total_ops_adaptive_atanh_bisection']} "
        f"({t4a_f['overall_speedup_vs_adaptive_bisection']}x) vs Bis16={t4a_f['total_ops_16term_atanh_bisection']} "
        f"({t4a_f['overall_speedup_vs_16term_bisection']}x) vs Newton={t4a_f['total_ops_newton_atanh']}, "
        f"live_fp={t4a_g8['flags']['g8_47_live_carrier_fixed_point_law_found']}",
        flush=True,
    )

    t4b_leg = run_track_leg_quad_mur_47(bank)
    t4b_1m = t4b_leg["N1M_correlated_mur_macro_blocks"]
    t4b_diag = t4b_1m["widened_1to2_diagnostic_only_not_nonsingleton"]
    print(
        f"[R47-W1] Track 4B (47-LEG-QUAD): N=1M strict raw {t4b_1m['marginal_raw_cap_total']} -> "
        f"{t4b_1m['hybrid_correlated_raw_cap']} (strict eligible {t4b_1m['mur_strict_eligible_blocks']}/"
        f"{t4b_diag['above_q_curv_blocks_scanned']} blocks, strict_widened_1to2={t4b_1m['strict_mur_widened_1to2_cells']}, "
        f"0 block viol; sep diag 1->2={t4b_diag['widened_1to2_diagnostic_above_cap']}), "
        f"cap={t4b_1m['cap']}/{t4b_1m['R']}, floor={t4b_1m['floor']}, ops={t4b_1m['total_internal_ops']}, "
        f"singletons={t4b_leg['flags']['strip47_nonzero_singleton_cells_counted']}, "
        f"Zone3=+{t4b_leg['zone3_N100k_plus126_control']['floor']} "
        f"(pre_eq_nz={t4b_leg['zone3_N100k_plus126_control']['pre_exact_singleton_nonzero']}, "
        f"lt24={t4b_leg['zone3_N100k_plus126_control']['narrow_subintervals_widened_lt24']}), N104300=0 viol",
        flush=True,
    )

    # 7. Assemble EXACT locked 16-key crosscheck_contrib["w1_cayley_omc_coset_scaling_mur_and_g8_gate"]
    f1 = t1_cayley["flags"]
    f3 = t3_coset["flags"]
    f4a = t4a_g8["flags"]
    f4b = t4b_leg["flags"]
    cc_w1: Dict[str, Any] = {
        "cayley47_four_way_ratio_and_lambert_eq_0_viol": bool(f1["cayley47_four_way_ratio_and_lambert_eq_0_viol"]),
        "cayley47_shared_square_absorber_and_val_split_0_viol": bool(
            f1["cayley47_shared_square_absorber_and_val_split_0_viol"]
        ),
        "cayley47_unified_legendre_discriminant_and_bc_guard_0_viol": bool(
            f1["cayley47_unified_legendre_discriminant_and_bc_guard_0_viol"]
        ),
        "cayley47_directional_fuss_recurrence_and_mod25_guard_0_viol": bool(
            f1["cayley47_directional_fuss_recurrence_and_mod25_guard_0_viol"]
        ),
        "hist47_typed_chiral_coset_and_power_qr_carry_0_viol": bool(
            t2_hist["hist47_typed_chiral_coset_and_power_qr_carry_0_viol"]
        ),
        "coset47_sharp_4WN_square_inv_and_div_chain_0_viol": bool(
            f3["coset47_sharp_4WN_square_inv_and_div_chain_0_viol"]
        ),
        "coset47_multi_offset_KW_KA_and_affine_pn1_clock_0_viol": bool(
            f3["coset47_multi_offset_KW_KA_and_affine_pn1_clock_0_viol"]
        ),
        "g8_47_flog_all6_anchors_le_1e18_incl_A24": bool(f4a["g8_47_flog_all6_anchors_le_1e18_incl_A24"]),
        "g8_47_flog_beats_atanh_same_task_ops": bool(f4a["g8_47_flog_beats_atanh_same_task_ops"]),
        "g8_47_live_carrier_fixed_point_law_found": bool(f4a["g8_47_live_carrier_fixed_point_law_found"]),
        "strip47_nonzero_singleton_cells_counted": int(f4b["strip47_nonzero_singleton_cells_counted"]),
        "strip47_N1M_correlated_mur_macro_cap_over_R": {
            "num": int(f4b["strip47_N1M_correlated_mur_macro_cap_over_R"]["num"]),
            "den": int(f4b["strip47_N1M_correlated_mur_macro_cap_over_R"]["den"]),
        },
        "strip47_N1M_correlated_mur_macro_floor": int(f4b["strip47_N1M_correlated_mur_macro_floor"]),
        "strip47_N1M_total_internal_ops": int(f4b["strip47_N1M_total_internal_ops"]),
        "strip47_N1M_breaks_pronic_saturation_nonsingleton": bool(
            f4b["strip47_N1M_breaks_pronic_saturation_nonsingleton"]
        ),
        "strip47_N104300_and_N100k_zone3_controls_0_viol": bool(
            f4b["strip47_N104300_and_N100k_zone3_controls_0_viol"]
        ),
    }
    assert len(cc_w1) == 16
    crosscheck_contrib: Dict[str, Any] = {"w1_cayley_omc_coset_scaling_mur_and_g8_gate": cc_w1}

    # 8. Structured Guardrails (R47-GUARD-W1-01..06, strictly within the 6 canonical epistemic buckets)
    guardrails_list: List[Dict[str, str]] = [
        {
            "id": "R47-GUARD-W1-01",
            "epistemic_bucket": "ALL_SCALE_SET_THEOREM",
            "status": "KEEP_CAYLEY_LAMBERT_OMC_AND_ABSORBER_SPLIT",
            "title": "Exact 4-Way Cayley-Lambert OMC Identities, Shared Square Absorber, Fuss Recurrence & Unified Legendre Discriminant",
            "detail": (
                "Verified across broad integer grids with 0 runtime common-divisor loops: "
                "lower-arm u = s/(s+p) = (1-t)/2 = x/(1+x) = lam/(2*(1+lam)) (for lam = 2*s/(p-s)), "
                "quadratic invariant y = u*(1-u) = s*p/(s+p)^2 = (1-t^2)/4 = x/(1+x)^2 = lam*(lam+2)/(4*(1+lam)^2) "
                "= mu/(2*(1+mu)) (mu = 2*s*p/(s^2+p^2)), Lambert quadratic 1 - z + y*z^2 = 0 (z1 = E/p, z2 = E/s, "
                "k=2..5 branch, midpoint double root z=2 at s=p), #049 valuation split min(v_q(s),v_q(p)) = "
                "min(v_q(E), v_q(W)//2) and v_q(W) < 2*v_q(E) => even v_q(W) with v_q(s)=v_q(p), mod-25 spurious "
                "root Z=10 for (5,15), directional Fuss recurrence N_3^+ +- N_3^- = {E*W, 2*r*W}, and Legendre "
                "discriminant Z^2 - T*Z + b*c*n = 0 with all three p | b*c, p nmid n guards."
            ),
        },
        {
            "id": "R47-GUARD-W1-02",
            "epistemic_bucket": "ALL_SCALE_SET_THEOREM",
            "status": "KEEP_TYPED_CHIRAL_COSET_AND_POWERQR_CARRY",
            "title": "Round 1 Typed Odd/Chiral Cosets (18,432 Cases, 0 Euclidean Loops) & Guarded Power-QR Carry",
            "detail": (
                "Independently re-implemented in strict NFF-LAW-2c+ using prime-power valuation CRT and Euler "
                "ipow_mod: reproduces all 18,432 affine intersection cases (6,765 untyped errors, 3,553 naive-halving "
                "errors, 3,168 unequal chiral populations, 14,077 complementary QR checks, mod-30 chi4-flip 11==41 vs "
                "mod-24 chi4 lock), 2,138 Guarded Power-QR Carry controls (1,076 square-guard locked with 0 exceptions, "
                "444 unmodified exchange failures outside), n=63 d=8 control, 2,520 cosmic 10^24+1 power-grid transport "
                "checks, and 1,920 mod-24 square quotient transport checks."
            ),
        },
        {
            "id": "R47-GUARD-W1-03",
            "epistemic_bucket": "ALL_SCALE_SET_THEOREM",
            "status": "KEEP_COSET_SCALING_SHARP_4WN_AND_PN1_CLOCK",
            "title": "Factorial-Primorial Coset Scaling Spine: Sharp 4*W_N Square Lift, Divisibility Chain, Multi-Offset K_A & P_{n+1} Clock",
            "detail": (
                "Verified across N=2..11: A_N = Gamma_N * W_N, disjoint unit-coset lift U_{A_N} (Hadamard diff = 0), "
                "sharp maximal square-invariant lift mod 4*W_N with universal sharpness failure mod 8*W_N at (a=1, j=2) "
                "and mod p*W_N for every odd prime p | Gamma_N at (a=1, j=1), unified divisibility chain "
                "W_N | 4*W_N | A*(N, B) | N! for N >= 2*B, B >= 4 with sharpness controls A*(4,4)=72 nmid 24=4! and "
                "B=3, multi-offset K_W(H)/K_A(H) for |H|=2..5 including colliding/obstructing phases, intervening "
                "composite bridge Gamma_q = Gamma_p * prod_{p<k<q} k, prime-power lock (30+4=34 vs 120+4=124), affine "
                "P_{n+1} clock hitting (120,7,1) -> {721, 511, 301, 91}, and 30+1=31 vs 120+1=121=11^2 guard."
            ),
        },
        {
            "id": "R47-GUARD-W1-04",
            "epistemic_bucket": "ADVANCE_PARTIALLY_ENUMERATED_BOUND",
            "status": "KEEP_G8_FLOG_TARGET_G1_CLOSED_ALL6",
            "title": "Skill G8 Target G-1 Closed on 6 Finite Anchors (incl. A=24): 1-Step Quartic Geode Beats Hoisted-r atanh Bisection & Aggregate Newton",
            "detail": (
                f"1-step Quartic Geode (Skill G7/G8) with explicit c_1 = 1/(1-s^2) != 0 guard and independent "
                f"forward-atanh RationalPincer certification closes ALL 6/6 tested finite anchors A in {{24..9699690}} "
                f"to <= 10^-18 (including A=24 at width ~4e-23 << 10^-18) using {t4a_f['total_ops_geode_1step']} total "
                f"primitive int ops vs {t4a_f['total_ops_16term_atanh_bisection']} for hoisted-r 16-term directed atanh "
                f"bisection ({t4a_f['overall_speedup_vs_16term_bisection']}x fewer, 6/6 individually), "
                f"{t4a_f['total_ops_adaptive_atanh_bisection']} for hoisted-r adaptive directed atanh bisection "
                f"({t4a_f['overall_speedup_vs_adaptive_bisection']}x fewer, 6/6 individually), and "
                f"{t4a_f['total_ops_newton_atanh']} for adaptive Newton-atanh ({t4a_f['overall_speedup_vs_newton']}x "
                f"aggregate win driven by A=24..30030; at large A=510510 and 9699690, 1-iter Newton from z_0=s takes "
                f"40 and 32 ops vs Geode 72 and 60). Bucketed ADVANCE_PARTIALLY_ENUMERATED_BOUND since per-anchor "
                f"n_min is certified on 6 finite anchors rather than a proved uniform all-A theorem."
            ),
        },
        {
            "id": "R47-GUARD-W1-05",
            "epistemic_bucket": "RELAXATION_LIMITATION",
            "status": "NARROW_G8_TARGET_G2_NO_LIVE_FIXED_POINT",
            "title": "Skill G8 Held at NARROW_G8_ONLY: Target G-2 Finds No Non-Circular Physical Prime-Carrier Fixed-Point Law",
            "detail": (
                "While Target G-1 (fLog inverse chart) is cleanly closed across all 6 anchors, Target G-2 finds "
                "no non-circular physical prime-carrier fixed-point law S = 1 + sum t_k S^k: balanced chiral carriers "
                "force T = 0 (reducing to linear moment M_1 with unnormalized A=24 pole 1 - M_1 = 0), unmarked Mane "
                "destroys 175/245 chiral marks, and positive incidence fixed-point residuals fail across A in {24, 210, 2310}."
            ),
        },
        {
            "id": "R47-GUARD-W1-06",
            "epistemic_bucket": "RELAXATION_LIMITATION",
            "status": "NARROW_STRICT_NONSINGLETON_MUR_WALL_N1M",
            "title": "Strict Pre-Widening Non-Singleton MUR Replaces Only 3/1,655 Above-q_curv Blocks on N=1M (76,648 -> 76,617), Confirming Dual Curvature & Rational-Slope Saturation",
            "detail": (
                f"Enforcing strict pre-widening non-singleton admission (admitting correlated MUR ONLY on blocks "
                f"where every active arc has natural n_st >= 2 or empty hyperbola, strict_mur_widened_1to2_cells = "
                f"{t4b_1m['strict_mur_widened_1to2_cells']}, live singleton_cells_counted = 0, and falling back to "
                f"sound marginal cap_b on all blocks containing any n_st == 1 arc) yields {t4b_1m['mur_strict_eligible_blocks']} "
                f"eligible blocks out of {t4b_diag['above_q_curv_blocks_scanned']} above q_curv = 15,811 "
                f"({t4b_1m['mur_strict_all_ge2_blocks']} all-n_st>=2 + {t4b_1m['mur_strict_empty_hyperbola_blocks']} "
                f"empty-hyperbola; {t4b_1m['mur_fallback_mixed_blocks']} mixed + {t4b_1m['mur_fallback_all_eq1_blocks']} "
                f"all-eq1 fallback blocks), moving strict above-wall cap from 76,648 to "
                f"{t4b_1m['strict_nonsingleton_above_q_curv_cap']} and total strict raw_cap from 77,947 to "
                f"{t4b_1m['hybrid_correlated_raw_cap']} (0 block soundness violations; total_internal_ops = "
                f"{t4b_1m['total_internal_ops']}). In the separate non-binding diagnostic, {t4b_diag['natural_eq1_arcs_total']}/"
                f"{t4b_diag['total_arcs_scanned']} arcs above q_curv have natural n_st == 1 (artificial 1->2 widening "
                f"accounts for {t4b_diag['diagnostic_survival_from_widened_1to2_arcs']}/"
                f"{t4b_diag['widened_1to2_diagnostic_above_cap']} of the diagnostic sweep and is excluded from the strict "
                f"cap). N=1M honestly remains cap/R = 278/278 (floor = 0, breaks_saturation = False). Zone-3 N=100k "
                f"(+126 floor, pre_exact_singleton_nonzero = {t4b_leg['zone3_N100k_plus126_control']['pre_exact_singleton_nonzero']}, "
                f"narrow_subintervals_widened_lt24 = {t4b_leg['zone3_N100k_plus126_control']['narrow_subintervals_widened_lt24']}) "
                f"and Challenger N=104,300 (0 viol) positive controls pass."
            ),
        },
    ]
    for g_it in guardrails_list:
        assert g_it["epistemic_bucket"] in CANONICAL_EPISTEMIC_BUCKETS

    draft_notes: List[str] = [
        "Cayley-Lambert 4-way note: for lam = 2*s/(p-s), lam/(2*(1+lam)) equals lower-arm u = s/(s+p) = (1-t)/2 = x/(1+x), while y = u*(1-u) = s*p/(s+p)^2 = (1-t^2)/4 = x/(1+x)^2 = lam*(lam+2)/(4*(1+lam)^2) = mu/(2*(1+mu)) for mu = 2*s*p/(s^2+p^2). Both 4-way identities verified with 0 discrepancies.",
        "4*W_N square-invariant sharpness note: at N=3,4 (W_N=6), j=1 happens to satisfy (a+6)^2 == a^2 (mod 48), whereas j=2, a=1 gives (1+2*W_N)^2 - 1 = 4*W_N*(1+W_N) == 4*W_N != 0 (mod 8*W_N) UNIVERSALLY for every N >= 2.",
        (
            f"Skill G8 gate split: Target G-1 (fLog inverse) closes 6/6 finite anchors incl. A=24 beating hoisted-r "
            f"16-term and adaptive atanh bisection ({t4a_f['overall_speedup_vs_16term_bisection']}x / "
            f"{t4a_f['overall_speedup_vs_adaptive_bisection']}x fewer primitive int ops) and aggregate Newton "
            f"({t4a_f['total_ops_geode_1step']} vs {t4a_f['total_ops_newton_atanh']}, "
            f"{t4a_f['overall_speedup_vs_newton']}x via A=24..30030; at large A=510510 and 9699690, 1-iter Newton "
            f"takes 40 and 32 ops vs Geode 72 and 60), while Target G-2 remains honestly OPEN (no non-circular "
            f"physical prime-carrier fixed-point law), keeping gate at NARROW_G8_ONLY."
        ),
        (
            f"N=1M strict non-singleton correlated MUR finding: with zero 1->2 widening (strict_mur_widened_1to2_cells = 0, "
            f"live singleton_cells_counted = 0), only {t4b_1m['mur_strict_eligible_blocks']}/"
            f"{t4b_diag['above_q_curv_blocks_scanned']} above-q_curv blocks are strictly pre-widening non-singleton "
            f"({t4b_1m['strict_nonsingleton_above_q_curv_cap']} vs 76,648 marginal; 0 block soundness violations), "
            f"while {t4b_diag['natural_eq1_arcs_total']}/{t4b_diag['total_arcs_scanned']} arcs have natural n_st == 1 "
            f"due to hyperbola-band thinness W=2000 and rational-slope mismatch away from low-denominator tangents, "
            f"leaving N=1M honestly saturated at cap/R = 278/278 (floor = 0)."
        ),
    ]

    # 9. Verify every native_operator_receipts counter is strictly int > 0
    for k_op, v_op in OP_RECEIPTS.items():
        assert isinstance(v_op, int) and (not isinstance(v_op, bool)) and v_op > 0, (k_op, v_op)

    forecast_unmodified = sha256_bytes(canonical_json_bytes(PROSPECTIVE_FORECAST)) == prospective_sha
    checks: Dict[str, bool] = {
        "self_audit_nff_law_2c_plus_and_adv_r46_02_ok": bool(self_audit["audit_passed"]),
        "prospective_forecast_unmodified": forecast_unmodified,
        "track1_cayley_omc_all_0_viol": (
            cc_w1["cayley47_four_way_ratio_and_lambert_eq_0_viol"]
            and cc_w1["cayley47_shared_square_absorber_and_val_split_0_viol"]
            and cc_w1["cayley47_unified_legendre_discriminant_and_bc_guard_0_viol"]
            and cc_w1["cayley47_directional_fuss_recurrence_and_mod25_guard_0_viol"]
        ),
        "track2_typed_chiral_powerqr_0_viol": bool(cc_w1["hist47_typed_chiral_coset_and_power_qr_carry_0_viol"]),
        "track3_coset_scaling_all_0_viol": (
            cc_w1["coset47_sharp_4WN_square_inv_and_div_chain_0_viol"]
            and cc_w1["coset47_multi_offset_KW_KA_and_affine_pn1_clock_0_viol"]
        ),
        "track4a_g8_flog_closed_and_g2_honest_narrow": (
            cc_w1["g8_47_flog_all6_anchors_le_1e18_incl_A24"]
            and cc_w1["g8_47_flog_beats_atanh_same_task_ops"]
            and (cc_w1["g8_47_live_carrier_fixed_point_law_found"] is False)
        ),
        "track4b_leg_quad_zero_singletons_and_controls_0_viol": (
            cc_w1["strip47_nonzero_singleton_cells_counted"] == 0
            and cc_w1["strip47_N104300_and_N100k_zone3_controls_0_viol"]
            and (t4b_1m["post_open_blocks_soundness_violations"] == 0)
        ),
        "native_layer_audit_complete": (
            native_layer_audit["korial_vs_power_primorial_disambiguated"]
            and native_layer_audit["unjustified_omissions"] == 0
            and len(native_layer_audit["steps"]) == 5
        ),
        "pulse_016_and_raster_strictly_positive": (
            OP_RECEIPTS["pulse_016_evaluations"] > 0 and OP_RECEIPTS["raster_pure_addition_steps"] > 0
        ),
    }
    all_checks_ok = all(bool(v) for v in checks.values())
    assert all_checks_ok, f"Check failed: {[k for k, v in checks.items() if not v]}"

    results: Dict[str, Any] = {
        "dynamic_prime_bank": {
            "max_address": max_address,
            "dynamic_horizon": bank.covered,
            "prime_count": len(bank.primes),
        },
        "track_1_cayley_omc_47": t1_cayley,
        "track_2_typed_chiral_powerqr_47": t2_hist,
        "track_3_coset_scaling_47": t3_coset,
        "track_4a_g8_flog_and_carrier_gate_47": t4a_g8,
        "track_4b_leg_quad_mur_47": t4b_leg,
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
        "results_sha256": results_sha,
        "native_operator_receipts": dict(OP_RECEIPTS),
        "native_layer_audit": native_layer_audit,
        "lean_custody_sha256": custody_rec,
        "guardrails": guardrails_list,
        "draft_notes": draft_notes,
        "self_audit_nff_law_2c_plus": self_audit,
        "crosscheck_contrib": crosscheck_contrib,
        "results": results,
    }

    inexact_cnt = count_json_inexact_nums(receipt)
    timing_hits = find_timing_artifacts_in_json(receipt)
    assert inexact_cnt == 0, f"Found {inexact_cnt} inexact real numbers in JSON!"
    assert len(timing_hits) == 0, f"Found timing artifacts: {timing_hits}"

    rendered_json = json.dumps(receipt, indent=2, sort_keys=True, ensure_ascii=True) + "\n"
    non_ascii_cnt = sum(1 for ch in rendered_json if ord(ch) >= 128)
    assert non_ascii_cnt == 0, f"Found {non_ascii_cnt} non-ASCII chars in receipt JSON!"

    RECEIPT_PATH.write_text(rendered_json, encoding="ascii")
    rec_bytes, rec_sha = sha256_file(RECEIPT_PATH)
    print(f"[R47-W1] Verdict: {receipt['overall_gate_verdict']} | Checks: {len(checks)}/{len(checks)} OK", flush=True)
    print(
        f"[R47-W1] JSON inexact: {inexact_cnt} | Timing hits: {len(timing_hits)} | "
        f"pulse_016: {OP_RECEIPTS['pulse_016_evaluations']} | raster_steps: {OP_RECEIPTS['raster_pure_addition_steps']}",
        flush=True,
    )
    print(f"[R47-W1] crosscheck_contrib: {json.dumps(crosscheck_contrib, sort_keys=True)}", flush=True)
    print(f"[R47-W1] Receipt: {RECEIPT_PATH.name} ({rec_bytes} bytes, sha256={rec_sha})", flush=True)
    print(f"[R47-W1] results_sha256: {results_sha}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
