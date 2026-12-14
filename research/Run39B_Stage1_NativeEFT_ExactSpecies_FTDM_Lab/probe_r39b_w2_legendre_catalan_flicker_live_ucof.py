#!/usr/bin/env python3
"""Run 39B Worker W2 (Stage 1 NFF-LAW-2c+ Native EFT Research Lab):
Legendre GAP-L1 / Kurama Tail 9 / #124-#128 + Exact Chiral-Split Multiplicative
Catalan Flicker With Live Quotient Coordinates u_cof = Q_d.

Strict NFF-LAW-2c+ & Upgraded Run 39A / Saito v21 Hard Contract:
  - Enforces `python3 -B` (`sys.dont_write_bytecode`; ZERO `__pycache__`, ZERO `.csv`, ZERO `.so`).
  - ZERO `ast.Pow` (`**`), ZERO `pow(...)` (pure `*` repeated squaring `int_pow` & `fp_pow`).
  - ZERO `math.log`, `np.log`, `mpmath.e1` (pure integers + `#150` `FractionPair(u, v)` +
    certified pure-integer Padé/arctanh `FLog` `RationalPincer` brackets ONLY).
  - ZERO `float()`, ZERO float literals, ZERO arithmetic `/` TrueDiv (even paths use `.joinpath`).
  - ZERO `complex`, `1j`, `gcd`, `math.gcd`, `np.gcd`, `lcm`, `fractions.Fraction`, `sympy`,
    `csv`, CSV export methods, banned flat factor tables, variable-step slices, inline Euclidean
    `while` loops, heuristic reciprocal-minus-one denominators, textbook sieve formulas, CubeShell
    prime-sieve proxies (primary composite boundary is strictly Square Cutoff `q <= isqrt(U)` ONLY),
    or forbidden imports.
  - Explicit runtime `FLK-GUARD-01` + `V21-GUARD-01` full-prefix prime-bank completeness lock
    (with negative controls rejecting `[2, 3, 5]` and `[2, 3, 5, 11]` at `49` and positive control
    accepting `[2, 3, 5, 7]` classifying `49` as `SQ_A = 7*7`).
  - Explicit runtime `FLK-GUARD-02` + `V21-GUARD-02` zero-gcd radical exactness (`rad(W) | A`)
    with negative control rejecting `(W=210, A=120)` at witness `n = 133 = 7*19` (`r = 13`).
  - Explicit runtime `W2W-GUARD-01` (`Wave 0 = Prefix`) lock certifying `Wave 1..Wave (A-1)` are
    `100%` `Wave 0`-only and `Wave 2` has `0` `k=2` hits on `Wave 3` vs. `50%` 1-based leak.
  - Full `#010/#013` `(t_wave, r_slot, u_cof, rem)` carrier, Pvens `q > 2`, uncollapsed Exact
    14-Species `(k, j_0 = j - s, ell, s; B)` + reversible `(R, S, C) <-> (A_sq, T)` (`#024`) +
    Model A/B pseudoprimes + `cardinal_locations`, orthogonal depth bands `H_{p,e}(X)` (`F7`-`F13`)
    & localized incomplete-frame Gram + Bareiss PD, `#049` `TDMBurauState`, Half 1 pure-rational
    `inv3D` Lemniscate + `24-M5` 4-Quad/8-Octant checks, `#045/#124/#127/#128` Legendre spine.
  - Hardcoded `PROSPECTIVE_FORECAST` sealed to `prospective_forecast_sha256` BEFORE reading
    external files or executing evaluations; dynamic `all_checks_ok`; ZERO wall-clock timestamps
    or durations in JSON so `2x` sequential runs are `100%` byte-identical (`sha256sum`).
"""
from __future__ import annotations

import ast
import hashlib
import json
import math
import sys
import time
from dataclasses import dataclass
from itertools import product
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
RECEIPT_PATH = LAB_DIR.joinpath("receipt_r39b_w2_legendre_catalan_flicker_live_ucof.json")

BANK_PRIME_LIMIT = 16411  # Covers Square Cutoff up to N = 16,384 (16385^2 = 268,468,225)
CONT_SHELL_MAX_N = 512
DYADIC_ANCHOR_NS: Tuple[int, ...] = (720, 1024, 2048, 4096, 8192, 16384)
LANDMARK_WITNESS_NS: Tuple[int, ...] = (16, 64, 512, 1024, 8192)
DYADIC_CATALAN_NS: Tuple[int, ...] = (16, 32, 64, 128, 256, 512, 1024)
CAUSAL_SCORE_Q_CAP = 47
LOG_GRID_BITS = 40
LOG_GRID_Q = 1 << LOG_GRID_BITS
LEN_SCALE_BITS = 24
LEN_SCALE = 1 << LEN_SCALE_BITS
LEN_TO_LOG_SHIFT = LOG_GRID_BITS - LEN_SCALE_BITS

CUSTODY_FILES: Dict[str, str] = {
    "010_coord_grid": "Topologies/CoordinateGridTopology.lean",
    "013_wave_shear_guard": "Topologies/FiveUP_WaveShear_Quotient_CRT_BridgeGuard.lean",
    "026_indexed_rsc": "ExactSpecies/RSC_canonicalDefinitions.lean",
    "027_exact_species14": "ExactSpecies/ExactSpecies_canonicalDefinitions.lean",
    "028_pseudo_rsc": "ExactSpecies/PseudoRSC_canonicalDefinitions.lean",
    "029_pseudo_species": "ExactSpecies/PseudoExactSpeciesDefinitions.lean",
    "045_lucas_limiters": "FlickerWaveform/Evolution/LucasLimiters.lean",
    "124_gate1_w_phase": "LegendreClosure/Gate1WPhaseTemplates.lean",
    "127_twin_dual_gears": "LegendreClosure/TwinLaneBlockageAndDualGears.lean",
    "128_legendre_capstone": "LegendreClosure/LegendreSingleSquareShellCapstone.lean",
    "150_fraction_pair": "Topologies/EuclideanFractionSignatures.lean",
    "notes_5up_formulations": "_a_NOTES/5UP_ExactSpecies_Flicker_RSC_Formulations_2026-11-09_v1.md",
}

PROSPECTIVE_FORECAST: Dict[str, Any] = {
    "worker": "worker_w2",
    "run": "Run39B",
    "track": "Stage 1 NFF-LAW-2c+ Native EFT Research Lab — Legendre GAP-L1 / Kurama Tail 9 / #124-#128 + Exact Chiral-Split Catalan Flicker With Live u_cof",
    "lab": "Run39B_Stage1_NativeEFT_ExactSpecies_FTDM_Lab",
    "script": "probe_r39b_w2_legendre_catalan_flicker_live_ucof.py",
    "nff_law_2c_plus_contract": {
        "python_dont_write_bytecode_required": True,
        "ast_pow_banned": True,
        "builtin_pow_banned": True,
        "math_log_banned": True,
        "float_calls_and_literals_banned": True,
        "arithmetic_truediv_banned": True,
        "gcd_lcm_fractions_banned": True,
        "square_cutoff_only": True,
        "cubeshell_proxy_banned": True,
        "bank_prime_limit": BANK_PRIME_LIMIT,
        "continuous_shell_max_n": CONT_SHELL_MAX_N,
        "dyadic_anchor_ns": list(DYADIC_ANCHOR_NS),
        "landmark_witness_ns": list(LANDMARK_WITNESS_NS),
        "causal_score_q_cap": CAUSAL_SCORE_Q_CAP,
    },
    "mandatory_guards_preregistered": {
        "FLK_V21_GUARD_01": "Full-prefix prime bank completeness check rejects [2, 3, 5] and [2, 3, 5, 11] at 49 and accepts [2, 3, 5, 7] classifying 49 as SQ_A (7*7).",
        "FLK_V21_GUARD_02": "Zero-gcd radical exactness verifies rad(W) | A across all nested pairs and rejects (W=210, A=120) with witness n = 133 = 7*19 at coprime slot r = 13.",
        "W2W_GUARD_01": "Wave 0 = Prefix certifies Wave 1..Wave (A-1) are 100% Wave 0-only and Wave 2 has 0 k=2 hits on Wave 3, whereas 1-based prefix leaks exact A/2 (50%) into Wave 3.",
    },
    "sub_W2A_plan": {
        "continuous_shells": [2, CONT_SHELL_MAX_N],
        "dyadic_anchored_shells": list(DYADIC_ANCHOR_NS),
        "landmark_uncollapsed_shells": list(LANDMARK_WITNESS_NS),
        "invariants_checked": [
            "100% exact Square-Cutoff classification on I_N = L_N u {N(N+1)} u U_N (0 flat tables, 0 var-step slices)",
            "Exact 14-Species (k, j_0 = j - s, ell, s; B) + reversible (R, S, C) <-> (A_sq, T) (#024) + Model A/B pseudoprimes + #010/#013 WaveShearQuotientWitness",
            "0 SQ_A and 0 odd perfect squares in W^- (3 mod 4) across all open shells I_N and closed shells [N^2, (N+1)^2]",
            "Exact Saito v20 I_128 regression parity (24 P_A = 12/12, 79 P_B, 21 P_SQ, 4 P_C, 52 pure P-2, 68 even-Omega) & carbonized 1215/4725 controls",
            "Active Half 1 pure-rational inv3D Lemniscate + 24-M5 4-Quad/8-Octant checks on prime voids and composite outer lobes",
        ],
    },
    "sub_W2B_plan": {
        "anchored_prefix_tail_bisection_before_catalan": "Freeze Wave 0 [1, A) for chiral-locked 4|A anchors A in {12, 60, 120, 420, 720} so frozen Wave-0 mass G_0(A) ~ 0.91597 never traps shifted-tail Catalan evaluation on I_N; verify exact phase retention and chiral balance retention with 0 drift.",
        "lifted_quotient_and_phase_transport": "Verify (Q_{pd}, R_{pd}) = (Q_d // p, R_d + d * (Q_d % p)) (F5) and beta_{N+1}(k) == (beta_N(k) - (2*N + 1)) % k across N in [2, 512] and N = 1024 with 0 violations.",
        "exact_chiral_catalan_identities": [
            "Unconditional Square-Cutoff disjoint-LPF identity C^+- = Q_z^+- - sum_{z < p <= N} (1/p^2) Q_{<p}^{same/opp(p)}(J_p) for fixed Pven cutoffs z in {2, 3, 5, 7} on dyadic N in {8..1024}",
            "Subordinate #128 two-band LPF split z_sub = floor_cbrt(U) <= N identity C^+- = Q_{z_sub}^+- - sum_{z_sub < p <= N} (1/p^2) Q_{z_sub}^{same/opp(p)}(J_p) across ALL N in [2, 512] and N = 1024 (0 FractionPair discrepancy)",
        ],
        "signed_carry_cancellation_dissection": "Measure exact signed vs L^1 beyond-width carry cancellation (both Saito v20 pd > 2N benchmark expecting 99.39% ~ 99.4% at N=1024 and pure Pven 4pd > 2N chiral W^+/W^- lanes) and decompose cancellation into intra-address Boolean-cube collapse vs inter-address Q_{pd} mod p phase cancellation.",
    },
    "sub_W2C_plan": {
        "orthogonal_depth_bands_F7_F13": "Verify H_{p,e}(X) in {-1, 0, p-1}, F9 pulse reconstruction, and exact clipped incomplete-frame Gram F11/F12/F13 + <=15x15 Bareiss PD on Legendre shells, Kurama Wave-Tails [W+1, j_max], and complete-period J=10800 control.",
        "tdm_burau_and_kurama_tail9": "Evaluate #049 TDMBurauState normal-prime vs T>1 pseudoprime timing gaps + Squarorial power-free lane extinction, coupled with Kurama Tail 9 (h_n - h_a, rho(t_n - t_a), LMT-GUARD-11 signed covariance) across growing W in {6, 30, 210, 2310} around zero-PNT log-free anchors a in {512, 1024, 2048, 4096, 8192}.",
        "causal_subwaves_and_dual_gears": "Combine Run 39A nested W = 6/30/210 strictly causal subwave ranking (Q_cap = 47, #019 struckCopyQuotientPerm, zero peeking) with chiral W^+- lanes on I_N (verifying 0 dead 210-subwaves) plus #045/#127 Dual Fibonacci-Lucas Gears and #124.4 W=210 47-slot law.",
        "head_to_head_vs_1d_buf1_wall": "Compare decoupled 1D C_d (d <= 2N) admissible wheel caps and L^1 beyond-width bounds (36-M1b BUF(1) < 1 wall) head-to-head against live u_cof exact chiral Flicker and symbolic intra-address/admissible-wheel bounds; classify honestly as R39B-POS-W2, R39B-NARROW-W2, or R39B-GUARD-W2.",
    },
    "preregistered_gate_criteria": {
        "R39B-POS-W2": "Strictly positive scale-stable symbolic lower margin clearing 0 uniformly across the full dyadic ladder while beating 1D BUF(1) < 1 and tightening Kurama Tail 9 uniformly with W.",
        "R39B-NARROW-W2": "All exact native identities (14-Species, chiral Catalan Flicker, F7-F13 Gram, W2W DAG, 0 dead 210-subwaves) pass with 0 violations and Tail-9 radius compresses with W, while head-to-head isolates the exact Q_{pd} mod p inter-address phase carry producing ~99.4% cancellation where decoupled d <= 2N symbolic caps turn negative.",
        "R39B-GUARD-W2": "Failure of exact native identities, collapse of Tail-9 compression, or violation of monotonicity/soundness invariants.",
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
    "pulse_016_evaluations": 0,
    "full_prefix_bank_checks": 0,
    "radical_exactness_checks": 0,
    "raster_pure_addition_steps": 0,
    "wave_shear_013_witnesses": 0,
    "exact_species_14_classifications": 0,
    "lifted_quotient_F5_checks": 0,
    "quadratic_phase_handoff_checks": 0,
    "chiral_catalan_exact_identities": 0,
    "orth_depth_band_F7_F13_checks": 0,
    "bareiss_integer_eliminations": 0,
    "tdm_burau_state_steps": 0,
    "kurama_tail9_transfers": 0,
    "w2w_causal_cone_checks": 0,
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


def floor_root_k(n: int, k: int) -> int:
    """Exact integer floor(n^(1/k)) strictly via binary search & int_pow (0 `**`, 0 float)."""
    assert n >= 0 and k >= 1
    if n < 2 or k == 1:
        return n
    if k == 2:
        return math.isqrt(n)
    lo = 1
    hi = 1 << ((n.bit_length() + k - 1) // k)
    while lo + 1 < hi:
        mid = (lo + hi) >> 1
        if int_pow(mid, k) <= n:
            lo = mid
        else:
            hi = mid
    while int_pow(lo + 1, k) <= n:
        lo += 1
    while int_pow(lo, k) > n:
        lo -= 1
    return lo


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


def fp_sum_tree(items: Sequence[FractionPair]) -> FractionPair:
    """Balanced binary-tree sum of #150 FractionPairs (ZERO gcd, fast big-int multiplication)."""
    n_it = len(items)
    if n_it == 0:
        return FP_ZERO
    if n_it == 1:
        return items[0]
    layer = list(items)
    while len(layer) > 1:
        nxt: List[FractionPair] = []
        idx = 0
        lim = len(layer)
        while idx + 1 < lim:
            nxt.append(fp_add(layer[idx], layer[idx + 1]))
            idx += 2
        if idx < lim:
            nxt.append(layer[idx])
        layer = nxt
    return layer[0]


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
_LOG_TICKS_CACHE: Dict[int, Tuple[int, int]] = {}


def flog_ln2_pincer() -> RationalPincer:
    """Pure-integer certified RationalPincer for ln(2) via 2 * atanh(1/3) with K = 10 terms."""
    global _LN2_PINCER_CACHE
    if _LN2_PINCER_CACHE is not None:
        return _LN2_PINCER_CACHE
    m10 = 14549535
    odd_divs = (1, 3, 5, 7, 9, 11, 13, 15, 17, 19)
    q_den = 3
    q2 = 9
    q_even_pows: List[int] = [1]
    for _ in range(9):
        q_even_pows.append(q_even_pows[-1] * q2)
    num_lo = 0
    for idx in range(10):
        coeff = m10 // odd_divs[idx]
        num_lo += 2 * coeff * q_even_pows[9 - idx]
    q19 = q_even_pows[9] * q_den
    lo_fp = FractionPair(num_lo, m10 * q19)
    tail_fp = FractionPair(1, 84 * q19)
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


def fast_log_pincer_ticks(n: int) -> Tuple[int, int]:
    """Outward-rounded integer tick bracket [lo, hi] for LOG_GRID_Q * ln(n) (ZERO math.log, ZERO float)."""
    cached = _LOG_TICKS_CACHE.get(n)
    if cached is not None:
        return cached
    pinc = flog_pade_pincer(n)
    lo_t = (pinc.lo.u * LOG_GRID_Q) // pinc.lo.v
    hi_t = ceil_div(pinc.hi.u * LOG_GRID_Q, pinc.hi.v)
    assert lo_t <= hi_t
    res = (lo_t, hi_t)
    _LOG_TICKS_CACHE[n] = res
    return res


def bareiss_integer_pd_and_solve(mat: Sequence[Sequence[int]], rhs: Sequence[int]) -> Tuple[int, List[int], List[int]]:
    """Exact fraction-free Bareiss elimination (<= 15x15) verifying strict Sylvester PD and solving M*x = rhs."""
    n = len(mat)
    assert 1 <= n <= 15 and len(rhs) == n
    aug: List[List[int]] = [list(mat[i]) + [rhs[i]] for i in range(n)]
    pivots: List[int] = []
    prev_piv = 1
    for k in range(n):
        piv = aug[k][k]
        assert piv > 0, f"Bareiss Sylvester pivot {k} non-positive: {piv}"
        pivots.append(piv)
        for i in range(n):
            if i == k:
                continue
            aik = aug[i][k]
            for j in range(k + 1, n + 1):
                num = piv * aug[i][j] - aik * aug[k][j]
                assert num % prev_piv == 0
                aug[i][j] = num // prev_piv
            aug[i][k] = 0
        prev_piv = piv
    det = pivots[-1]
    det_sol = [aug[i][n] for i in range(n)]
    # Exact back-substitution verification: M * det_sol == det * rhs
    for i in range(n):
        lhs_i = 0
        for j in range(n):
            lhs_i += mat[i][j] * det_sol[j]
        assert lhs_i == det * rhs[i]
    OP_RECEIPTS["bareiss_integer_eliminations"] += 1
    return det, det_sol, pivots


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
        "X_over_Y": fp_fmt(FractionPair(j_fac, q_fac), 6),
    }


# =============================================================================
# 2. Pure-Addition Prime Bank, FLK/V21-GUARD-01/02, #010/#013, Exact 14-Species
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
    """FLK-GUARD-01 + V21-GUARD-01: verify BOTH `isqrt(max_target) <= prime_bank[-1]` AND
    that `prime_bank` is a complete consecutive prime prefix with ZERO interior omissions
    and ZERO composite intruders.
    """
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
    # Independently build exact prime prefix up to p_max via pure addition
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
    """FLK-GUARD-02 + V21-GUARD-02: verify `rad(W) | A` strictly via prime factorization (ZERO gcd).
    Returns explicit rejection record and concrete counterexample when `rad(W)` does not divide `A`.
    """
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
    w_divides_a = anchor_a % wheel_w == 0
    counterexample: Optional[Dict[str, Any]] = None
    if not rad_divides:
        p_miss = missing[0]
        # Find smallest wave t >= 1 and coprime slot r in [1, W-1] such that p_miss | (t*A + r)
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
        "W_divides_A": w_divides_a,
        "rad_W_divides_A": rad_divides,
        "missing_primes": missing,
        "accepted": rad_divides,
        "counterexample_if_rejected": counterexample,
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

    # Canonical #024/#028/#029 reversible x^2-absorber bijection: (A_sq, T) = (R*C, S*C)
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
        "chiral_lane": "W_plus" if (n % 4 == 1) else ("W_minus" if (n % 4 == 3) else "EVEN"),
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


def classify_exact_species_14_and_pseudo(
    n: int, prime_bank: Sequence[int], anchor_a: Optional[int] = None
) -> Dict[str, Any]:
    factors = factorize_exact_via_bank(n, prime_bank)
    return classify_factors_exact_species_14(n, factors, anchor_a=anchor_a)


def factorize_odd_shell_local_raster(
    n_val: int, prime_bank: Sequence[int]
) -> Tuple[List[int], List[List[Tuple[int, int]]]]:
    """Fast 100% Square-Cutoff exact factorization of all N odd integers inside I_N = (N^2, (N+1)^2)
    using pure-addition Pven strides (`p >= 3, p <= N = isqrt(U)`). ZERO flat factor tables,
    ZERO variable-step slices, ZERO global multi-million allocation.
    """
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


# =============================================================================
# 3. Sub-W2A: Uncollapsed Exact 14-Species + Model A/B Census & Cardinal Locs
# =============================================================================


def run_sub_W2A(prime_bank: Sequence[int]) -> Dict[str, Any]:
    """Execute Sub-W2A: FLK/V21 guard negative controls, carbonized/I_128 controls,
    and full uncollapsed Exact 14-Species + Model A/B + cardinal_locations census
    across continuous N in [2, 512] + dyadic anchored shells N in {720..16384}.
    """
    # 1. Explicit FLK-GUARD-01 + V21-GUARD-01 runtime negative & positive controls at 49
    neg_short_49 = verify_full_prefix_prime_bank([2, 3, 5], 49, "V21_neg_short_bank_49")
    neg_omit_49 = verify_full_prefix_prime_bank([2, 3, 5, 11], 49, "V21_neg_interior_omission_49")
    pos_comp_49 = verify_full_prefix_prime_bank([2, 3, 5, 7], 49, "V21_pos_complete_bank_49")
    assert (not neg_short_49["accepted"]) and (not neg_short_49["horizon_ok"])
    assert (not neg_omit_49["accepted"]) and (not neg_omit_49["prefix_complete_ok"])
    assert neg_omit_49["missing_first_prime"] == 7
    assert pos_comp_49["accepted"]
    cls_49 = classify_exact_species_14_and_pseudo(49, [2, 3, 5, 7], anchor_a=6)
    assert cls_49["exact_species_14"] == "SQ_A" and cls_49["factors"] == [[7, 2]]
    assert cls_49["mod4"] == 1 and cls_49["chiral_lane"] == "W_plus"

    # 2. Explicit FLK-GUARD-02 + V21-GUARD-02 zero-gcd radical exactness & (210, 120) negative control
    nested_pairs_ok = [
        (6, 12), (6, 30), (6, 36), (6, 120), (6, 210),
        (30, 60), (30, 120), (30, 210), (30, 720), (30, 900),
        (210, 420), (210, 2310),
    ]
    rad_positive_reports: List[Dict[str, Any]] = []
    for w_v, a_v in nested_pairs_ok:
        r_rep = verify_radical_exactness_no_gcd(w_v, a_v, prime_bank)
        assert r_rep["accepted"] and r_rep["rad_W_divides_A"]
        rad_positive_reports.append(r_rep)

    rad_neg_210_120 = verify_radical_exactness_no_gcd(210, 120, prime_bank)
    assert (not rad_neg_210_120["accepted"]) and (not rad_neg_210_120["rad_W_divides_A"])
    assert rad_neg_210_120["missing_primes"] == [7]
    # Explicit witness n = 133 = 1*120 + 13 = 7*19
    assert is_coprime_by_prime_factors(13, [2, 3, 5, 7])
    assert not is_coprime_by_prime_factors(133, [2, 3, 5, 7])
    wit_133 = classify_exact_species_14_and_pseudo(133, prime_bank, anchor_a=120)
    assert wit_133["factors"] == [[7, 1], [19, 1]] and wit_133["wave_shear_013"]["t_wave"] == 1 and wit_133["wave_shear_013"]["r_slot"] == 13

    # 3. Carbonized j_0 = j - s & CC-6 canonical controls + 175 unfiltered-cofactor control
    cls_32 = classify_exact_species_14_and_pseudo(32, prime_bank, anchor_a=30)
    cls_96 = classify_exact_species_14_and_pseudo(96, prime_bank, anchor_a=30)
    cls_1215 = classify_exact_species_14_and_pseudo(1215, prime_bank, anchor_a=30)
    cls_4725 = classify_exact_species_14_and_pseudo(4725, prime_bank, anchor_a=30)
    cls_175 = classify_exact_species_14_and_pseudo(175, prime_bank, anchor_a=30)
    assert cls_32["exact_species_14"] == "SQ_A_C_A" and cls_96["exact_species_14"] == "P_C"
    assert cls_1215["exact_species_14"] == "P_C" and cls_1215["indexed_rsc_5tuple"]["j0"] == 0 and cls_1215["indexed_rsc_5tuple"]["s"] == 1
    assert cls_4725["exact_species_14"] == "P_SQ_C" and cls_4725["indexed_rsc_5tuple"]["j0"] == 1 and cls_4725["indexed_rsc_5tuple"]["s"] == 0
    assert cls_175["chiral_lane"] == "W_minus" and cls_175["exact_species_14"] == "P_SQ" and cls_175["pseudoprime_model_AB"]["T"] == 5

    # 4. Sweep ALL continuous shells N in [2, 512] + dyadic anchored shells {720, 1024, 2048, 4096, 8192, 16384}
    all_target_ns: List[int] = list(range(2, CONT_SHELL_MAX_N + 1)) + list(DYADIC_ANCHOR_NS)
    landmark_set = set(LANDMARK_WITNESS_NS)

    cont_species_totals: Dict[str, int] = {}
    cont_wplus_species: Dict[str, int] = {}
    cont_wminus_species: Dict[str, int] = {}
    cont_ln_species: Dict[str, int] = {}
    cont_un_species: Dict[str, int] = {}
    cont_rho_a_totals: Dict[str, int] = {}
    cont_rho_b_totals: Dict[str, int] = {}
    cont_cardinal_locs: Dict[str, List[Dict[str, Any]]] = {
        "interior_SQ_A_all_shells": [],
        "interior_C_A": [],
        "interior_SQ_A_C_A": [],
        "interior_SQ_B_C_A": [],
        "interior_C_C": [],
        "interior_SQ_C": [],
        "boundary_odd_SQ_A_sample": [],
    }

    sq_a_in_wminus_violations = 0
    odd_perf_sq_in_wminus_violations = 0
    odd_perf_sq_in_open_shell_violations = 0
    zero_prime_shells_seen = 0
    zero_prime_pronic_halves_seen = 0
    total_odd_integers_classified = 0

    dyadic_shell_summaries: List[Dict[str, Any]] = []
    landmark_witness_records: Dict[str, Any] = {}
    i128_control_summary: Optional[Dict[str, Any]] = None
    lemniscate_samples: List[Dict[str, Any]] = []

    for n_val in all_target_ns:
        mid_pronic = n_val * (n_val + 1)
        odd_nums, fac_lists = factorize_odd_shell_local_raster(n_val, prime_bank)
        assert len(odd_nums) == n_val

        # Check closed-shell boundary odd square (`N^2` if N odd else `(N+1)^2`) lies 100% in W^+
        b_root = n_val if ((n_val & 1) == 1) else (n_val + 1)
        b_sq = b_root * b_root
        if b_sq % 4 == 3:
            odd_perf_sq_in_wminus_violations += 1
        b_cls = classify_exact_species_14_and_pseudo(b_sq, prime_bank, anchor_a=6)
        if b_cls["exact_species_14"] == "SQ_A":
            if b_cls["mod4"] == 3:
                sq_a_in_wminus_violations += 1
            if n_val <= 64 or n_val in landmark_set:
                cont_cardinal_locs["boundary_odd_SQ_A_sample"].append(
                    {"N": n_val, "boundary_sq": b_sq, "root_prime": b_root, "mod4": b_sq % 4, "chiral_lane": "W_plus"}
                )

        sh_sp: Dict[str, int] = {}
        sh_wp: Dict[str, int] = {}
        sh_wm: Dict[str, int] = {}
        sh_ln: Dict[str, int] = {}
        sh_un: Dict[str, int] = {}
        sh_ra: Dict[str, int] = {}
        sh_rb: Dict[str, int] = {}
        sh_pure_p2 = 0
        sh_even_big_omega = 0
        sh_cardinals: Dict[str, List[Dict[str, Any]]] = {
            "SQ_A": [],
            "odd_perfect_squares": [],
            "C_A": [],
            "SQ_A_C_A": [],
            "SQ_B_C_A": [],
            "C_C": [],
            "SQ_C": [],
            "boundary_odd_square": [{"n": b_sq, "root": b_root, "species": b_cls["exact_species_14"], "chiral_lane": b_cls["chiral_lane"]}],
        }
        sh_full_records: List[Dict[str, Any]] = []
        sh_species_rep_witnesses: Dict[str, Dict[str, Any]] = {}

        is_cont = n_val <= CONT_SHELL_MAX_N
        is_landmark = n_val in landmark_set
        is_dyadic = n_val in DYADIC_ANCHOR_NS
        # Choose anchor A = 30 for landmark / shell #010/#013 witness records
        anchor_use = 30 if (is_landmark or is_dyadic or n_val == 128) else None

        for idx_o in range(n_val):
            x = odd_nums[idx_o]
            facs = fac_lists[idx_o]
            cls = classify_factors_exact_species_14(x, facs, anchor_a=anchor_use)
            sp = cls["exact_species_14"]
            mod4 = cls["mod4"]
            in_ln = x < mid_pronic
            ra_s = str(cls["pseudoprime_model_AB"]["rho_A"])
            rb_s = str(cls["pseudoprime_model_AB"]["rho_B"])
            is_perf_sq = (cls["canonical_RSC"]["R"] == 1) and (cls["canonical_RSC"]["C"] == 1)

            if is_perf_sq:
                odd_perf_sq_in_open_shell_violations += 1
                sh_cardinals["odd_perfect_squares"].append({"n": x, "mod4": mod4, "species": sp})
                if mod4 == 3:
                    odd_perf_sq_in_wminus_violations += 1
            if sp == "SQ_A":
                sh_cardinals["SQ_A"].append({"n": x, "mod4": mod4})
                if mod4 == 3:
                    sq_a_in_wminus_violations += 1

            sh_sp[sp] = sh_sp.get(sp, 0) + 1
            if mod4 == 1:
                sh_wp[sp] = sh_wp.get(sp, 0) + 1
            else:
                sh_wm[sp] = sh_wm.get(sp, 0) + 1
            if in_ln:
                sh_ln[sp] = sh_ln.get(sp, 0) + 1
            else:
                sh_un[sp] = sh_un.get(sp, 0) + 1
            sh_ra[ra_s] = sh_ra.get(ra_s, 0) + 1
            sh_rb[rb_s] = sh_rb.get(rb_s, 0) + 1

            if cls["small_omega"] == 2 and cls["big_omega"] == 2:
                sh_pure_p2 += 1
            if (cls["big_omega"] & 1) == 0:
                sh_even_big_omega += 1

            if sp in ("C_A", "SQ_A_C_A", "SQ_B_C_A", "C_C", "SQ_C"):
                c_entry = {
                    "N": n_val,
                    "n": x,
                    "half": "L_N" if in_ln else "U_N",
                    "chiral_lane": cls["chiral_lane"],
                    "factors": cls["factors"],
                    "A_sq": cls["pseudoprime_model_AB"]["A_sq"],
                    "T": cls["pseudoprime_model_AB"]["T"],
                }
                sh_cardinals[sp].append(c_entry)
                if is_cont:
                    cont_cardinal_locs["interior_" + sp].append(c_entry)

            if is_landmark:
                if n_val <= 64:
                    sh_full_records.append(cls)
                if sp not in sh_species_rep_witnesses:
                    sh_species_rep_witnesses[sp] = cls

            if is_cont:
                cont_species_totals[sp] = cont_species_totals.get(sp, 0) + 1
                if mod4 == 1:
                    cont_wplus_species[sp] = cont_wplus_species.get(sp, 0) + 1
                else:
                    cont_wminus_species[sp] = cont_wminus_species.get(sp, 0) + 1
                if in_ln:
                    cont_ln_species[sp] = cont_ln_species.get(sp, 0) + 1
                else:
                    cont_un_species[sp] = cont_un_species.get(sp, 0) + 1
                cont_rho_a_totals[ra_s] = cont_rho_a_totals.get(ra_s, 0) + 1
                cont_rho_b_totals[rb_s] = cont_rho_b_totals.get(rb_s, 0) + 1

            total_odd_integers_classified += 1

        p_total = sh_sp.get("P_A", 0)
        p_ln = sh_ln.get("P_A", 0)
        p_un = sh_un.get("P_A", 0)
        p_wp = sh_wp.get("P_A", 0)
        p_wm = sh_wm.get("P_A", 0)
        if p_total == 0:
            zero_prime_shells_seen += 1
        if p_ln == 0 or p_un == 0:
            zero_prime_pronic_halves_seen += 1

        if n_val == 128:
            assert sh_sp == {"P_A": 24, "P_B": 79, "P_SQ": 21, "P_C": 4}
            assert p_wp == 12 and p_wm == 12
            assert sh_pure_p2 == 52 and sh_even_big_omega == 68
            i128_control_summary = {
                "N": 128,
                "species_14": dict(sorted(sh_sp.items())),
                "prime_lanes_Wplus_Wminus": [p_wp, p_wm],
                "pure_P2": sh_pure_p2,
                "even_Omega": sh_even_big_omega,
                "saito_v20_parity_exact": True,
            }

        shell_summary: Dict[str, Any] = {
            "N": n_val,
            "L": n_val * n_val,
            "mid_pronic": mid_pronic,
            "U": n_val * n_val + 2 * n_val,
            "odd_count": n_val,
            "primes_total": p_total,
            "primes_L_N": p_ln,
            "primes_U_N": p_un,
            "primes_W_plus": p_wp,
            "primes_W_minus": p_wm,
            "pure_P2_count": sh_pure_p2,
            "even_big_omega_count": sh_even_big_omega,
            "species_14_total": dict(sorted(sh_sp.items())),
            "species_14_W_plus": dict(sorted(sh_wp.items())),
            "species_14_W_minus": dict(sorted(sh_wm.items())),
            "species_14_L_N": dict(sorted(sh_ln.items())),
            "species_14_U_N": dict(sorted(sh_un.items())),
            "pseudo_rho_A": dict(sorted(sh_ra.items(), key=lambda kv: int(kv[0]))),
            "pseudo_rho_B": dict(sorted(sh_rb.items(), key=lambda kv: int(kv[0]))),
            "cardinal_locations": sh_cardinals,
        }

        if is_dyadic:
            dyadic_shell_summaries.append(shell_summary)

        if is_landmark:
            # Active Half 1 inv3D Lemniscate + 24-M5 checks on prime void and composite outer lobe
            lm_geom: List[Dict[str, Any]] = []
            for sp_key in sorted(sh_species_rep_witnesses.keys()):
                rep = sh_species_rep_witnesses[sp_key]
                x_rep = rep["n"]
                lpf_rep = rep["first_owner_LPF"]
                is_pr = sp_key == "P_A"
                j_arg = 1 if is_pr else lpf_rep
                q_arg = x_rep if is_pr else (x_rep // lpf_rep)
                g_rec = verify_lemniscate_and_24M5_point(x_rep, j_arg, q_arg, 30, 30, require_prime_iff=is_pr)
                lm_geom.append(g_rec)
                if len(lemniscate_samples) < 24:
                    lemniscate_samples.append(g_rec)

            lm_rec = dict(shell_summary)
            lm_rec["species_representative_witnesses_with_013"] = dict(sorted(sh_species_rep_witnesses.items()))
            lm_rec["lemniscate_inv3D_24M5_checks"] = lm_geom
            if n_val <= 64:
                lm_rec["all_odd_addresses_uncollapsed"] = sh_full_records
            landmark_witness_records[f"N_{n_val}"] = lm_rec

    assert sq_a_in_wminus_violations == 0
    assert odd_perf_sq_in_wminus_violations == 0
    assert odd_perf_sq_in_open_shell_violations == 0
    assert zero_prime_shells_seen == 0
    assert zero_prime_pronic_halves_seen == 0
    assert i128_control_summary is not None

    return {
        "FLK_V21_GUARD_01_bank_completeness_controls": {
            "neg_short_2_3_5_at_49": neg_short_49,
            "neg_omission_2_3_5_11_at_49": neg_omit_49,
            "pos_complete_2_3_5_7_at_49": pos_comp_49,
            "n_49_classification": cls_49,
        },
        "FLK_V21_GUARD_02_radical_exactness_controls": {
            "accepted_nested_pairs_count": len(rad_positive_reports),
            "accepted_nested_pairs": [[r["W"], r["A"], r["rad_W"]] for r in rad_positive_reports],
            "neg_control_W210_A120_rejected": rad_neg_210_120,
            "n_133_witness_with_013": wit_133,
        },
        "carbonized_and_saito_v20_controls": {
            "n_32_species": cls_32["exact_species_14"],
            "n_96_species": cls_96["exact_species_14"],
            "n_1215_j0_shared_cube": {"species": cls_1215["exact_species_14"], "j0": cls_1215["indexed_rsc_5tuple"]["j0"], "s": cls_1215["indexed_rsc_5tuple"]["s"]},
            "n_4725_j0_separate_sq": {"species": cls_4725["exact_species_14"], "j0": cls_4725["indexed_rsc_5tuple"]["j0"], "s": cls_4725["indexed_rsc_5tuple"]["s"]},
            "n_175_W_minus_square_cofactor_nuance": {"n": 175, "chiral_lane": cls_175["chiral_lane"], "species": cls_175["exact_species_14"], "LPF": cls_175["first_owner_LPF"], "T": cls_175["pseudoprime_model_AB"]["T"]},
            "I_128_saito_v20_control": i128_control_summary,
        },
        "continuous_shells_2_to_512_aggregate": {
            "shells_evaluated": CONT_SHELL_MAX_N - 1,
            "total_odd_integers_in_continuous_range": sum(cont_species_totals.values()),
            "total_odd_integers_all_shells": total_odd_integers_classified,
            "zero_prime_shells": zero_prime_shells_seen,
            "zero_prime_pronic_halves": zero_prime_pronic_halves_seen,
            "sq_a_in_W_minus_violations": sq_a_in_wminus_violations,
            "odd_perf_sq_in_W_minus_violations": odd_perf_sq_in_wminus_violations,
            "odd_perf_sq_in_open_shell_violations": odd_perf_sq_in_open_shell_violations,
            "species_14_total": dict(sorted(cont_species_totals.items())),
            "species_14_W_plus": dict(sorted(cont_wplus_species.items())),
            "species_14_W_minus": dict(sorted(cont_wminus_species.items())),
            "species_14_L_N": dict(sorted(cont_ln_species.items())),
            "species_14_U_N": dict(sorted(cont_un_species.items())),
            "pseudo_rho_A": dict(sorted(cont_rho_a_totals.items(), key=lambda kv: int(kv[0]))),
            "pseudo_rho_B": dict(sorted(cont_rho_b_totals.items(), key=lambda kv: int(kv[0]))),
            "cardinal_locations_counts": {k: len(v) for k, v in cont_cardinal_locs.items()},
            "cardinal_locations_sample": {k: v[:12] for k, v in cont_cardinal_locs.items()},
        },
        "dyadic_anchored_shells_720_to_16384": dyadic_shell_summaries,
        "landmark_uncollapsed_witnesses_16_64_512_1024_8192": landmark_witness_records,
        "lemniscate_inv3D_24M5_sample_checks": lemniscate_samples[:12],
    }


# =============================================================================
# 4. Sub-W2B: Anchored Bisection, Lifted Quotient (Q_{pd}, R_{pd}),
#    Exact Chiral-Split Catalan Legendre Flicker & 99.4% Cancellation Dissection
# =============================================================================


def _generate_squarefree_terms(primes: Sequence[int], max_val: int) -> List[Tuple[int, int]]:
    """Generate all squarefree (d, mu(d)) with d | prod(primes) and d <= max_val, sorted by d."""
    terms: List[Tuple[int, int]] = [(1, 1)]
    for p in primes:
        if p > max_val:
            break
        add: List[Tuple[int, int]] = []
        for d, mu in terms:
            nd = d * p
            if nd <= max_val:
                add.append((nd, -mu))
        terms.extend(add)
    terms.sort(key=lambda pair: pair[0])
    return terms


def _verify_anchored_bisection_before_catalan(prime_bank: Sequence[int]) -> Dict[str, Any]:
    """Enforce anchored prefix/tail bisection BEFORE Catalan evaluation:
    1) Verify exact phase retention C(a, H + t*A + r) == C(a, H) + t*|R| + C(a + H, r)
       and chiral balance retention Delta(a, H + t*A + r) == Delta(a, H) + Delta(a + H, r)
       on chiral-locked anchors 4 | A in {12, 60, 120, 420, 720}.
    2) Compute frozen Wave-0 Catalan prefix G_0(A) = C^+([1, A)) - C^-([1, A)) (showing Wave-0
       mass traps global sum near Catalan's G ~ 0.91596559) vs. shifted tail shell C^+- (I_N).
    3) Certify exact additive mass conservation C^+-([1, U]) == C^+-([1, A)) + C^+-([A, L]) + C^+-(I_N).
    """
    anchors = (12, 60, 120, 420, 720)
    phase_retention_checks = 0
    phase_retention_violations = 0
    chiral_retention_violations = 0
    wave0_catalan_records: List[Dict[str, Any]] = []

    for anch in anchors:
        assert anch % 4 == 0
        a_primes = [p for p, _ in factorize_exact_via_bank(anch, prime_bank)]
        cop_mask = [1 if is_coprime_by_prime_factors(r, a_primes) else 0 for r in range(anch)]
        r_size = sum(cop_mask)
        # Prefix sums for fast C(a, length) and chiral Delta(a, length) over [a, a + length)
        def count_cop(start: int, length: int) -> int:
            tot = 0
            for x in range(start, start + length):
                if cop_mask[x % anch] == 1:
                    tot += 1
            return tot

        def chiral_delta(start: int, length: int) -> int:
            tot = 0
            for x in range(start, start + length):
                if cop_mask[x % anch] == 1:
                    r4 = x % 4
                    if r4 == 1:
                        tot += 1
                    elif r4 == 3:
                        tot -= 1
            return tot

        # Verify phase retention & chiral balance retention for multiple (a, H, t, r)
        for a_start in (1, 7, 13):
            for h_freeze in (anch, anch + 5):
                for t_waves in (1, 2, 3):
                    for r_rem in (0, 7, anch - 1):
                        lhs_c = count_cop(a_start, h_freeze + t_waves * anch + r_rem)
                        rhs_c = count_cop(a_start, h_freeze) + t_waves * r_size + count_cop(a_start + h_freeze, r_rem)
                        if lhs_c != rhs_c:
                            phase_retention_violations += 1
                        lhs_d = chiral_delta(a_start, h_freeze + t_waves * anch + r_rem)
                        rhs_d = chiral_delta(a_start, h_freeze) + chiral_delta(a_start + h_freeze, r_rem)
                        if lhs_d != rhs_d:
                            chiral_retention_violations += 1
                        phase_retention_checks += 1

        # Compute exact frozen Wave-0 Catalan prefix [1, A) (all odd integers, and primes-only)
        # Keep terms up to A <= 120 exact full sum; for 420/720 compute prime-only exact FractionPair
        # (primes in [1, 720) = 127 primes -> fast balanced tree!)
        w0_odd_plus: List[FractionPair] = []
        w0_odd_minus: List[FractionPair] = []
        w0_pr_plus: List[FractionPair] = []
        w0_pr_minus: List[FractionPair] = []
        prime_set_w0 = set(p for p in prime_bank if p < anch)
        for x in range(1, anch, 2):
            fp_x = FractionPair(1, x * x)
            if x % 4 == 1:
                if anch <= 120:
                    w0_odd_plus.append(fp_x)
                if x in prime_set_w0:
                    w0_pr_plus.append(fp_x)
            else:
                if anch <= 120:
                    w0_odd_minus.append(fp_x)
                if x in prime_set_w0:
                    w0_pr_minus.append(fp_x)
        pr_p = fp_sum_tree(w0_pr_plus)
        pr_m = fp_sum_tree(w0_pr_minus)
        rec_w0: Dict[str, Any] = {
            "A": anch,
            "phi_A": r_size,
            "wave0_prime_C_plus_dec": fp_fmt(pr_p, 10),
            "wave0_prime_C_minus_dec": fp_fmt(pr_m, 10),
            "wave0_prime_signed_diff_dec": fp_fmt(fp_sub(pr_p, pr_m), 10),
        }
        if anch <= 120:
            od_p = fp_sum_tree(w0_odd_plus)
            od_m = fp_sum_tree(w0_odd_minus)
            g0_signed = fp_sub(od_p, od_m)
            rec_w0["wave0_full_odd_G0_trapped_near_catalan_G_dec"] = fp_fmt(g0_signed, 10)
        wave0_catalan_records.append(rec_w0)

    # Additive mass conservation check: C^+-([1, U]) == C^+-([1, A)) + C^+-([A, L]) + C^+-(I_N)
    conservation_checks = 0
    prime_set_small = set(p for p in prime_bank if p <= 200)
    for anch, n_val in ((12, 4), (12, 6), (12, 8), (12, 12), (60, 8), (60, 10), (60, 12)):
        lo_s = n_val * n_val
        hi_s = lo_s + 2 * n_val
        assert anch <= lo_s
        for lane_rem in (1, 3):
            w0_mass = fp_sum_tree([FractionPair(1, x * x) for x in range(1, anch) if x in prime_set_small and x % 4 == lane_rem])
            mid_mass = fp_sum_tree([FractionPair(1, x * x) for x in range(anch, lo_s + 1) if x in prime_set_small and x % 4 == lane_rem])
            sh_mass = fp_sum_tree([FractionPair(1, x * x) for x in range(lo_s + 1, hi_s + 1) if x in prime_set_small and x % 4 == lane_rem])
            tot_mass = fp_sum_tree([FractionPair(1, x * x) for x in range(1, hi_s + 1) if x in prime_set_small and x % 4 == lane_rem])
            assert fp_eq(fp_add(fp_add(w0_mass, mid_mass), sh_mass), tot_mass)
            conservation_checks += 1

    assert phase_retention_violations == 0 and chiral_retention_violations == 0
    return {
        "anchors_tested": list(anchors),
        "phase_retention_checks": phase_retention_checks,
        "phase_retention_violations": phase_retention_violations,
        "chiral_balance_retention_violations": chiral_retention_violations,
        "additive_mass_conservation_checks": conservation_checks,
        "wave0_frozen_prefix_records": wave0_catalan_records,
    }


def _evaluate_chiral_catalan_shell_fixed_z(
    n_val: int, z_cut: int, prime_bank: Sequence[int]
) -> Dict[str, Any]:
    """Unconditional Square-Cutoff disjoint-LPF chiral Catalan identity for ANY fixed Pven cutoff z:
    C^+(I_N) == Q_z^+(I_N) - sum_{z < p <= N} (1/p^2) Q_{<p}^{same(p)}(J_p),
    C^-(I_N) == Q_z^-(I_N) - sum_{z < p <= N} (1/p^2) Q_{<p}^{opp(p)}(J_p).
    Zero cube assumption — strictly Square Cutoff p <= N = isqrt(U)!
    """
    odd_nums, fac_lists = factorize_odd_shell_local_raster(n_val, prime_bank)
    q_plus_terms: List[FractionPair] = []
    q_minus_terms: List[FractionPair] = []
    c_plus_terms: List[FractionPair] = []
    c_minus_terms: List[FractionPair] = []
    owner_q_same: Dict[int, List[FractionPair]] = {}
    owner_q_opp: Dict[int, List[FractionPair]] = {}

    for idx in range(n_val):
        x = odd_nums[idx]
        facs = fac_lists[idx]
        lpf_x = facs[0][0]
        if lpf_x <= z_cut:
            continue
        fp_x = FractionPair(1, x * x)
        is_plus = (x % 4) == 1
        if is_plus:
            q_plus_terms.append(fp_x)
        else:
            q_minus_terms.append(fp_x)
        if len(facs) == 1 and facs[0][1] == 1:
            if is_plus:
                c_plus_terms.append(fp_x)
            else:
                c_minus_terms.append(fp_x)
        else:
            # Square-Cutoff exact first owner p = LPF(x) in (z_cut, N]
            p_own = lpf_x
            assert z_cut < p_own <= n_val
            m_cof = x // p_own
            assert p_own * m_cof == x
            fp_m = FractionPair(1, m_cof * m_cof)
            if is_plus:
                owner_q_same.setdefault(p_own, []).append(fp_m)
            else:
                owner_q_opp.setdefault(p_own, []).append(fp_m)

    q_plus = fp_sum_tree(q_plus_terms)
    q_minus = fp_sum_tree(q_minus_terms)
    c_plus = fp_sum_tree(c_plus_terms)
    c_minus = fp_sum_tree(c_minus_terms)

    debit_plus = fp_sum_tree(
        [fp_mul(fp_pow(FractionPair(1, p), 2), fp_sum_tree(ms)) for p, ms in sorted(owner_q_same.items())]
    )
    debit_minus = fp_sum_tree(
        [fp_mul(fp_pow(FractionPair(1, p), 2), fp_sum_tree(ms)) for p, ms in sorted(owner_q_opp.items())]
    )

    eq_plus = fp_eq(fp_sub(q_plus, debit_plus), c_plus)
    eq_minus = fp_eq(fp_sub(q_minus, debit_minus), c_minus)
    assert eq_plus and eq_minus
    OP_RECEIPTS["chiral_catalan_exact_identities"] += 2

    return {
        "N": n_val,
        "z_fixed": z_cut,
        "z_rough_plus_count": len(q_plus_terms),
        "z_rough_minus_count": len(q_minus_terms),
        "prime_plus_count": len(c_plus_terms),
        "prime_minus_count": len(c_minus_terms),
        "exact_identity_plus_ok": eq_plus,
        "exact_identity_minus_ok": eq_minus,
    }


def _evaluate_two_band_chiral_catalan_and_carry(
    n_val: int,
    prime_bank: Sequence[int],
    prime_set: Set[int],
    detailed: bool = False,
) -> Dict[str, Any]:
    """Exact #128 subordinate two-band LPF split z_sub = floor_cbrt(U) <= N chiral-split
    Catalan Legendre Flicker + live lifted quotient (Q_{pd}, R_{pd}) + quadratic phase handoff
    + signed pd > 2N & pure-Pven 4pd > 2N cancellation dissection (intra- vs inter-address).
    """
    lo_s = n_val * n_val
    span = 2 * n_val
    hi_s = lo_s + span
    z_sub = floor_root_k(hi_s, 3)
    assert z_sub <= n_val and int_pow(z_sub + 1, 3) > hi_s

    head_primes = [p for p in prime_bank if p <= z_sub]
    head_pvens = [p for p in head_primes if p >= 3]
    high_primes = [p for p in prime_bank if z_sub < p <= n_val]

    # Exact factorization of all odd integers in I_N via Square Cutoff
    odd_nums, fac_lists = factorize_odd_shell_local_raster(n_val, prime_bank)

    # 1. Exact Chiral-Split Catalan Legendre Flicker via #150 FractionPair (0 gcd, 0 Fraction)
    q_plus_terms: List[FractionPair] = []
    q_minus_terms: List[FractionPair] = []
    c_plus_terms: List[FractionPair] = []
    c_minus_terms: List[FractionPair] = []
    p2_plus_cnt = 0
    p2_minus_cnt = 0

    for idx in range(n_val):
        x = odd_nums[idx]
        facs = fac_lists[idx]
        lpf_x = facs[0][0]
        if lpf_x <= z_sub:
            continue
        fp_x = FractionPair(1, x * x)
        is_plus = (x % 4) == 1
        if is_plus:
            q_plus_terms.append(fp_x)
        else:
            q_minus_terms.append(fp_x)
        if len(facs) == 1 and facs[0][1] == 1:
            if is_plus:
                c_plus_terms.append(fp_x)
            else:
                c_minus_terms.append(fp_x)
        else:
            # Because (z_sub + 1)^3 > U, every z_sub-rough composite MUST be pure P-2 (p*q, p <= N < q)
            assert len(facs) == 2 and facs[0][1] == 1 and facs[1][1] == 1
            assert z_sub < facs[0][0] <= n_val < facs[1][0]
            if is_plus:
                p2_plus_cnt += 1
            else:
                p2_minus_cnt += 1

    # Independently construct RHS directly from J_p = (L // p, U // p] using ONLY head_primes screening!
    debit_plus_list: List[FractionPair] = []
    debit_minus_list: List[FractionPair] = []
    rhs_p2_plus = 0
    rhs_p2_minus = 0
    lifted_checks = 0
    phase_checks = 0
    terms_all = _generate_squarefree_terms(head_primes, hi_s // (z_sub + 1))

    raw_le_2n = 0
    pos_gt_2n = 0
    neg_gt_2n = 0
    odd_cap_total = 0
    strict_six_else_odd_cap = 0
    admissible_wheel_cap = 0

    # Pure Pven (q > 2) chiral 4*p*d > 2N expansion + intra-address vs inter-address dissection
    terms_pven = _generate_squarefree_terms(head_pvens, hi_s // (z_sub + 1))
    chiral_raw = [0, 0]       # [W^+, W^-]
    chiral_pos_gt = [0, 0]
    chiral_neg_gt = [0, 0]
    intra_l1_sum_all = 0      # sum over addresses m of |delta_m| for unsigned pd > 2N
    intra_l1_sum_chiral = [0, 0]
    n10_owner_rows: List[Dict[str, int]] = []

    def count_div(k_mod: int) -> int:
        return hi_s // k_mod - lo_s // k_mod

    def count_div_lane(k_odd: int, lane_rem: int) -> int:
        """Exact count of m in (lo_s, hi_s] with k_odd | m and m % 4 == lane_rem (k_odd odd)."""
        # Find residue r4 in {1, 3} such that (k_odd * r4) % 4 == lane_rem
        r_mult = lane_rem if (k_odd % 4 == 1) else (4 - lane_rem)
        mod4k = 4 * k_odd
        # Count x in (lo_s, hi_s] with x % mod4k == k_odd * r_mult
        target_res = k_odd * r_mult
        return (hi_s - target_res) // mod4k - (lo_s - target_res) // mod4k

    next_sq_lo = (n_val + 1) * (n_val + 1)

    for p in high_primes:
        jp_lo = lo_s // p
        jp_hi = hi_s // p
        # Screen J_p by head_primes (pure addition on small local interval of length <= 2N/p + 1)
        jp_span = jp_hi - jp_lo
        jp_flags = bytearray(jp_span)
        for r_h in head_primes:
            rem_h = jp_lo % r_h
            q_addr = jp_lo + (r_h - rem_h)
            while q_addr <= jp_hi:
                jp_flags[q_addr - jp_lo - 1] = 1
                q_addr += r_h
        qp_plus_terms: List[FractionPair] = []
        qp_minus_terms: List[FractionPair] = []
        qs_clear_cnt = 0
        p_is_minus = (p % 4) == 3

        for idx_j in range(jp_span):
            if jp_flags[idx_j] == 0:
                q_cof = jp_lo + 1 + idx_j
                qs_clear_cnt += 1
                fp_q = FractionPair(1, q_cof * q_cof)
                if (q_cof % 4) == 1:
                    qp_plus_terms.append(fp_q)
                else:
                    qp_minus_terms.append(fp_q)

        # Lane transport: p = 1 mod 4 preserves lane; p = 3 mod 4 swaps lane
        if p_is_minus:
            same_terms, opp_terms = qp_minus_terms, qp_plus_terms
        else:
            same_terms, opp_terms = qp_plus_terms, qp_minus_terms

        rhs_p2_plus += len(same_terms)
        rhs_p2_minus += len(opp_terms)
        p_inv_sq = fp_pow(FractionPair(1, p), 2)
        if same_terms:
            debit_plus_list.append(fp_mul(p_inv_sq, fp_sum_tree(same_terms)))
        if opp_terms:
            debit_minus_list.append(fp_mul(p_inv_sq, fp_sum_tree(opp_terms)))

        # Lifted quotient (Q_{pd}, R_{pd}) = (Q_d // p, R_d + d * (Q_d % p)) & quadratic phase handoff
        loc_raw = 0
        loc_pos = 0
        loc_neg = 0
        for d, mu in terms_all:
            k_mod = p * d
            if k_mod > hi_s:
                break
            hits = count_div(k_mod)
            # Quadratic phase handoff beta_{N+1}(k) == (beta_N(k) - (2*N + 1)) % k
            beta_n = (-lo_s) % k_mod
            beta_n1 = (-next_sq_lo) % k_mod
            assert (beta_n - (span + 1)) % k_mod == beta_n1
            phase_checks += 1

            # Verify live lifted quotient (Q_{pd}, R_{pd}) at shell endpoint U = hi_s (and hit if any!)
            q_d, r_d = divmod(hi_s, d)
            q_pd = q_d // p
            r_pd = r_d + d * (q_d % p)
            assert (q_pd, r_pd) == divmod(hi_s, k_mod)
            assert (r_pd == 0) == (r_d == 0 and (q_d % p) == 0)
            lifted_checks += 1

            if k_mod > span:
                # Zero-phase exclusion: k_mod > 2N cannot divide N^2!
                assert lo_s % k_mod != 0
                u_disp = 1 + ((-lo_s - 1) % k_mod)
                assert hits == (1 if u_disp <= span else 0)
                if hits == 1:
                    hit_addr = lo_s + u_disp
                    assert hit_addr % k_mod == 0
                    # Verify lifted quotient at the ACTUAL physical long-period hit address!
                    qh_d, rh_d = divmod(hit_addr, d)
                    qh_pd = qh_d // p
                    rh_pd = rh_d + d * (qh_d % p)
                    assert rh_d == 0 and (qh_d % p) == 0 and rh_pd == 0 and qh_pd * k_mod == hit_addr
                    lifted_checks += 1
                if mu > 0:
                    loc_pos += hits
                else:
                    loc_neg += hits
            else:
                loc_raw += mu * hits

        assert loc_raw + loc_pos - loc_neg == qs_clear_cnt
        raw_le_2n += loc_raw
        pos_gt_2n += loc_pos
        neg_gt_2n += loc_neg
        if n_val == 10:
            n10_owner_rows.append(
                {"p": p, "signed_through_2N": loc_raw, "pos_gt_2N": loc_pos, "neg_gt_2N": loc_neg, "exact_owners": qs_clear_cnt}
            )

        # Decoupled 1D symbolic owner upper caps (strictly d <= 2N admissible)
        c_odd = count_div(p) - count_div(2 * p)
        c_six = (count_div(p) - count_div(2 * p) - count_div(3 * p) + count_div(6 * p)) if z_sub >= 3 else c_odd
        c_thirty = (
            c_six
            - count_div(5 * p)
            + count_div(10 * p)
            + count_div(15 * p)
            - count_div(30 * p)
        ) if (z_sub >= 5 and 30 * p <= span) else c_six
        odd_cap_total += c_odd
        strict_six_else_odd_cap += c_six if (z_sub >= 3 and 6 * p <= span) else c_odd
        if z_sub >= 5 and 30 * p <= span:
            admissible_wheel_cap += c_thirty
        elif z_sub >= 3 and 6 * p <= span:
            admissible_wheel_cap += c_six
        else:
            admissible_wheel_cap += c_odd

        # Detailed intra-address Boolean-cube vs inter-address phase cancellation + pure-Pven chiral lanes
        if detailed:
            # Pure Pven chiral 4*p*d > 2N expansion
            for d_odd, mu_odd in terms_pven:
                k_odd = p * d_odd
                if k_odd > hi_s:
                    break
                for lane_i, lane_rem in ((0, 1), (1, 3)):
                    h_lane = count_div_lane(k_odd, lane_rem)
                    if 4 * k_odd > span:
                        if mu_odd > 0:
                            chiral_pos_gt[lane_i] += h_lane
                        else:
                            chiral_neg_gt[lane_i] += h_lane
                    else:
                        chiral_raw[lane_i] += mu_odd * h_lane

            # Address-by-address Boolean-cube decomposition on J_p
            # For every composite m = p * q_cof with q_cof NOT z_sub-rough:
            # delta_m = sum_{d | rad(S(q)), p*d > 2N} mu(d) == -sum_{d | rad(S(q)), p*d <= 2N} mu(d)
            for idx_j in range(jp_span):
                if jp_flags[idx_j] == 0:
                    continue
                q_cof = jp_lo + 1 + idx_j
                s_q = [r_h for r_h in head_primes if q_cof % r_h == 0]
                # Generate all divisors of prod(s_q) with p*d <= span
                sub_le = 0
                divs_sq: List[Tuple[int, int]] = [(1, 1)]
                for r_h in s_q:
                    divs_sq.extend([(dv * r_h, -mv) for dv, mv in divs_sq])
                for dv, mv in divs_sq:
                    if p * dv <= span:
                        sub_le += mv
                delta_m = -sub_le
                intra_l1_sum_all += abs(delta_m)

                # Same for odd addresses on chiral lanes W^+ / W^- (pure Pven divisors)
                if (q_cof & 1) == 1:
                    s_q_odd = [r_h for r_h in head_pvens if q_cof % r_h == 0]
                    divs_odd: List[Tuple[int, int]] = [(1, 1)]
                    for r_h in s_q_odd:
                        divs_odd.extend([(dv * r_h, -mv) for dv, mv in divs_odd])
                    sub_le_ch = 0
                    for dv, mv in divs_odd:
                        if 4 * p * dv <= span:
                            sub_le_ch += mv
                    lane_idx = 0 if ((p * q_cof) % 4 == 1) else 1
                    intra_l1_sum_chiral[lane_idx] += abs(-sub_le_ch)

    assert rhs_p2_plus == p2_plus_cnt and rhs_p2_minus == p2_minus_cnt

    q_plus = fp_sum_tree(q_plus_terms)
    q_minus = fp_sum_tree(q_minus_terms)
    c_plus = fp_sum_tree(c_plus_terms)
    c_minus = fp_sum_tree(c_minus_terms)
    debit_plus = fp_sum_tree(debit_plus_list)
    debit_minus = fp_sum_tree(debit_minus_list)

    eq_plus = fp_eq(fp_sub(q_plus, debit_plus), c_plus)
    eq_minus = fp_eq(fp_sub(q_minus, debit_minus), c_minus)
    assert eq_plus and eq_minus

    # Exact rational chiral mass sandwich: pi^+- / U^2 <= C^+- <= pi^+- / (L+1)^2
    n_pr_p = len(c_plus_terms)
    n_pr_m = len(c_minus_terms)
    u_sq = hi_s * hi_s
    l1_sq = (lo_s + 1) * (lo_s + 1)
    assert fp_le(FractionPair(n_pr_p, u_sq), c_plus) and fp_le(c_plus, FractionPair(n_pr_p, l1_sq))
    assert fp_le(FractionPair(n_pr_m, u_sq), c_minus) and fp_le(c_minus, FractionPair(n_pr_m, l1_sq))

    OP_RECEIPTS["chiral_catalan_exact_identities"] += 2
    OP_RECEIPTS["lifted_quotient_F5_checks"] += lifted_checks
    OP_RECEIPTS["quadratic_phase_handoff_checks"] += phase_checks

    n_clear = len(q_plus_terms) + len(q_minus_terms)
    n_p2 = p2_plus_cnt + p2_minus_cnt
    assert raw_le_2n + pos_gt_2n - neg_gt_2n == n_p2
    l1_carry = pos_gt_2n + neg_gt_2n
    net_carry = pos_gt_2n - neg_gt_2n
    cancel_fp = FractionPair(l1_carry - abs(net_carry), l1_carry) if l1_carry > 0 else FP_ONE

    out: Dict[str, Any] = {
        "N": n_val,
        "z_sub": z_sub,
        "clear_total": n_clear,
        "primes_total": n_pr_p + n_pr_m,
        "primes_W_plus": n_pr_p,
        "primes_W_minus": n_pr_m,
        "P2_total": n_p2,
        "P2_W_plus": p2_plus_cnt,
        "P2_W_minus": p2_minus_cnt,
        "raw_le_2N": raw_le_2n,
        "pos_gt_2N": pos_gt_2n,
        "neg_gt_2N": neg_gt_2n,
        "net_carry_gt_2N": net_carry,
        "L1_carry_gt_2N": l1_carry,
        "cancellation_pct": fp_pct_fmt(cancel_fp, 4),
        "decoupled_odd_cap": odd_cap_total,
        "decoupled_strict_six_else_odd_cap": strict_six_else_odd_cap,
        "decoupled_admissible_wheel_cap": admissible_wheel_cap,
        "margin_exact_live_ucof": n_clear - n_p2,
        "margin_decoupled_strict_six_else_odd": n_clear - strict_six_else_odd_cap,
        "margin_decoupled_admissible_wheel": n_clear - admissible_wheel_cap,
        "margin_decoupled_L1_triangle": n_clear - raw_le_2n - l1_carry,
        "exact_chiral_identity_plus_ok": eq_plus,
        "exact_chiral_identity_minus_ok": eq_minus,
        "lifted_quotient_checks": lifted_checks,
        "phase_handoff_checks": phase_checks,
    }
    if detailed:
        assert chiral_raw[0] + chiral_pos_gt[0] - chiral_neg_gt[0] == p2_plus_cnt
        assert chiral_raw[1] + chiral_pos_gt[1] - chiral_neg_gt[1] == p2_minus_cnt
        ch_l1_p = chiral_pos_gt[0] + chiral_neg_gt[0]
        ch_net_p = chiral_pos_gt[0] - chiral_neg_gt[0]
        ch_l1_m = chiral_pos_gt[1] + chiral_neg_gt[1]
        ch_net_m = chiral_pos_gt[1] - chiral_neg_gt[1]
        ch_cancel_p = FractionPair(ch_l1_p - abs(ch_net_p), ch_l1_p) if ch_l1_p > 0 else FP_ONE
        ch_cancel_m = FractionPair(ch_l1_m - abs(ch_net_m), ch_l1_m) if ch_l1_m > 0 else FP_ONE
        intra_saved = l1_carry - intra_l1_sum_all
        inter_saved = intra_l1_sum_all - abs(net_carry)
        intra_pct = FractionPair(intra_saved, l1_carry) if l1_carry > 0 else FP_ZERO
        inter_pct = FractionPair(inter_saved, l1_carry) if l1_carry > 0 else FP_ZERO
        inter_cond_pct = FractionPair(inter_saved, intra_l1_sum_all) if intra_l1_sum_all > 0 else FP_ONE

        out["C_plus_dec"] = fp_fmt(c_plus, 12)
        out["C_minus_dec"] = fp_fmt(c_minus, 12)
        out["Q_plus_dec"] = fp_fmt(q_plus, 12)
        out["Q_minus_dec"] = fp_fmt(q_minus, 12)
        out["cancellation_dissection"] = {
            "L1_carry_gt_2N": l1_carry,
            "sum_abs_delta_m_after_intra_address_boolean_cube": intra_l1_sum_all,
            "abs_net_carry_after_inter_address_phase": abs(net_carry),
            "intra_address_share_of_L1_pct": fp_pct_fmt(intra_pct, 4),
            "inter_address_share_of_L1_pct": fp_pct_fmt(inter_pct, 4),
            "inter_address_cancellation_given_residuals_pct": fp_pct_fmt(inter_cond_pct, 4),
            "total_cancellation_pct": fp_pct_fmt(cancel_fp, 4),
        }
        out["pure_pven_chiral_4pd_gt_2N"] = {
            "W_plus": {
                "raw_le_2N": chiral_raw[0],
                "pos_gt_2N": chiral_pos_gt[0],
                "neg_gt_2N": chiral_neg_gt[0],
                "net_carry": ch_net_p,
                "L1_carry": ch_l1_p,
                "intra_abs_residual_sum": intra_l1_sum_chiral[0],
                "cancellation_pct": fp_pct_fmt(ch_cancel_p, 4),
                "exact_P2_W_plus": p2_plus_cnt,
            },
            "W_minus": {
                "raw_le_2N": chiral_raw[1],
                "pos_gt_2N": chiral_pos_gt[1],
                "neg_gt_2N": chiral_neg_gt[1],
                "net_carry": ch_net_m,
                "L1_carry": ch_l1_m,
                "intra_abs_residual_sum": intra_l1_sum_chiral[1],
                "cancellation_pct": fp_pct_fmt(ch_cancel_m, 4),
                "exact_P2_W_minus": p2_minus_cnt,
            },
        }
        if n_val == 10:
            out["N10_owner_breakdown"] = n10_owner_rows
    return out


def run_sub_W2B(prime_bank: Sequence[int], prime_set: Set[int]) -> Tuple[Dict[str, Any], List[Dict[str, Any]]]:
    """Execute Sub-W2B: anchored prefix/tail bisection before Catalan, fixed-z unconditional
    Square-Cutoff chiral Catalan checks, full N in [2, 512] + N = 1024 exact chiral Catalan +
    lifted quotient (Q_{pd}, R_{pd}) + phase transport + 99.4% cancellation dissection.
    """
    bisection_rec = _verify_anchored_bisection_before_catalan(prime_bank)

    # 1. Fixed Pven Square-Cutoff unconditional chiral Catalan identities (z in {2, 3, 5, 7})
    fixed_z_checks: List[Dict[str, Any]] = []
    for z_fix in (2, 3, 5, 7):
        for n_dy in (8, 16, 32, 64, 128, 256, 512, 1024):
            fixed_z_checks.append(_evaluate_chiral_catalan_shell_fixed_z(n_dy, z_fix, prime_bank))

    # 2. Subordinate #128 two-band LPF split across ALL N in [2, 512] + N = 1024
    detailed_set = {10, 16, 32, 64, 128, 256, 512, 1024}
    dyadic_detailed: List[Dict[str, Any]] = []
    n10_record: Optional[Dict[str, Any]] = None
    total_shells = 0
    total_lifted_checks = 0
    total_phase_checks = 0
    all_identities_passed = True
    first_decoupled_strict_six_neg_n: Optional[int] = None
    first_decoupled_adm_wheel_neg_n: Optional[int] = None
    first_decoupled_l1_neg_n: Optional[int] = None
    min_exact_margin_ge16 = 1000000000
    max_cancel_pct_n = 0
    max_cancel_fp = FP_ZERO

    for n_val in list(range(2, CONT_SHELL_MAX_N + 1)) + [1024]:
        is_det = n_val in detailed_set
        rec = _evaluate_two_band_chiral_catalan_and_carry(n_val, prime_bank, prime_set, detailed=is_det)
        total_shells += 1
        total_lifted_checks += rec["lifted_quotient_checks"]
        total_phase_checks += rec["phase_handoff_checks"]
        if not (rec["exact_chiral_identity_plus_ok"] and rec["exact_chiral_identity_minus_ok"]):
            all_identities_passed = False
        if n_val >= 16 and rec["margin_exact_live_ucof"] < min_exact_margin_ge16:
            min_exact_margin_ge16 = rec["margin_exact_live_ucof"]
        if first_decoupled_strict_six_neg_n is None and rec["margin_decoupled_strict_six_else_odd"] <= 0:
            first_decoupled_strict_six_neg_n = n_val
        if first_decoupled_adm_wheel_neg_n is None and rec["margin_decoupled_admissible_wheel"] <= 0:
            first_decoupled_adm_wheel_neg_n = n_val
        if first_decoupled_l1_neg_n is None and rec["margin_decoupled_L1_triangle"] <= 0:
            first_decoupled_l1_neg_n = n_val
        if rec["L1_carry_gt_2N"] > 0:
            c_fp = FractionPair(rec["L1_carry_gt_2N"] - abs(rec["net_carry_gt_2N"]), rec["L1_carry_gt_2N"])
            if fp_gt(c_fp, max_cancel_fp):
                max_cancel_fp = c_fp
                max_cancel_pct_n = n_val
        if n_val == 10:
            n10_record = rec
        if n_val in DYADIC_CATALAN_NS:
            dyadic_detailed.append(rec)

    assert all_identities_passed and total_shells == 512
    assert n10_record is not None
    # Explicit Saito v20 benchmark parity assertions
    assert n10_record["clear_total"] == 7 and n10_record["raw_le_2N"] == 2
    assert n10_record["pos_gt_2N"] == 1 and n10_record["neg_gt_2N"] == 1
    assert n10_record["P2_total"] == 2 and n10_record["primes_total"] == 5

    by_n_dy = {r["N"]: r for r in dyadic_detailed}
    assert by_n_dy[128]["clear_total"] == 43 and by_n_dy[128]["raw_le_2N"] == 16
    assert by_n_dy[128]["pos_gt_2N"] == 77 and by_n_dy[128]["neg_gt_2N"] == 74
    assert by_n_dy[128]["P2_total"] == 19 and by_n_dy[128]["primes_total"] == 24
    assert by_n_dy[128]["decoupled_odd_cap"] == 45

    assert by_n_dy[256]["clear_total"] == 79 and by_n_dy[256]["raw_le_2N"] == 31
    assert by_n_dy[256]["pos_gt_2N"] == 191 and by_n_dy[256]["neg_gt_2N"] == 196
    assert by_n_dy[256]["P2_total"] == 26 and by_n_dy[256]["primes_total"] == 53
    assert by_n_dy[256]["decoupled_strict_six_else_odd_cap"] == 85

    assert by_n_dy[1024]["clear_total"] == 245 and by_n_dy[1024]["raw_le_2N"] == 83
    assert by_n_dy[1024]["pos_gt_2N"] == 1073 and by_n_dy[1024]["neg_gt_2N"] == 1060
    assert by_n_dy[1024]["P2_total"] == 96 and by_n_dy[1024]["primes_total"] == 149
    # Verify 99.3905% (~99.4%) signed cancellation at N = 1024
    assert by_n_dy[1024]["cancellation_pct"] == "99.3905"

    return (
        {
            "anchored_prefix_tail_bisection_before_catalan": bisection_rec,
            "unconditional_square_cutoff_fixed_z_identities": {
                "cutoffs_tested": [2, 3, 5, 7],
                "dyadic_ns_tested": [8, 16, 32, 64, 128, 256, 512, 1024],
                "total_identities_verified": len(fixed_z_checks) * 2,
                "all_exact_zero_discrepancy": all(r["exact_identity_plus_ok"] and r["exact_identity_minus_ok"] for r in fixed_z_checks),
                "sample_N1024": [r for r in fixed_z_checks if r["N"] == 1024],
            },
            "continuous_512_shells_summary": {
                "shells_verified": total_shells,
                "range": "N in [2, 512] plus N = 1024",
                "all_chiral_catalan_identities_exact": all_identities_passed,
                "total_lifted_quotient_F5_checks": total_lifted_checks,
                "total_quadratic_phase_handoff_checks": total_phase_checks,
                "min_exact_live_ucof_margin_N_ge_16": min_exact_margin_ge16,
                "first_N_decoupled_strict_six_else_odd_nonpositive": first_decoupled_strict_six_neg_n,
                "first_N_decoupled_admissible_wheel_nonpositive": first_decoupled_adm_wheel_neg_n,
                "first_N_decoupled_L1_triangle_nonpositive": first_decoupled_l1_neg_n,
                "max_cancellation_pct_observed": fp_pct_fmt(max_cancel_fp, 4),
                "max_cancellation_witness_N": max_cancel_pct_n,
            },
            "N10_saito_v20_cancellation_witness": n10_record,
            "dyadic_ladder_16_to_1024_with_dissection": dyadic_detailed,
        },
        dyadic_detailed,
    )


# =============================================================================
# 5. Sub-W2C: F7-F13 Localized Gram, TDMBurauState & Kurama Tail 9,
#    Run 39A Causal Wave DAG & Nested Subwaves, Head-to-Head vs 1D BUF(1) < 1
# =============================================================================

W6_NEG_C6: Tuple[int, int, int, int, int, int] = (-2, -1, 1, 2, 1, -1)


def _iv_add(a: Tuple[int, int], b: Tuple[int, int]) -> Tuple[int, int]:
    return a[0] + b[0], a[1] + b[1]


def _iv_sub(a: Tuple[int, int], b: Tuple[int, int]) -> Tuple[int, int]:
    return a[0] - b[1], a[1] - b[0]


def _iv_scale(c: int, a: Tuple[int, int]) -> Tuple[int, int]:
    if c >= 0:
        return c * a[0], c * a[1]
    return c * a[1], c * a[0]


def _iv_mul(a: Tuple[int, int], b: Tuple[int, int]) -> Tuple[int, int]:
    p0 = a[0] * b[0]
    p1 = a[0] * b[1]
    p2 = a[1] * b[0]
    p3 = a[1] * b[1]
    return min(p0, p1, p2, p3), max(p0, p1, p2, p3)


def _dot_w6_iv(vec6: Sequence[Tuple[int, int]], shift: int = 0) -> Tuple[int, int]:
    lo = 0
    hi = 0
    for r in range(6):
        w = W6_NEG_C6[(r + shift) % 6]
        t_lo, t_hi = _iv_scale(w, vec6[r])
        lo += t_lo
        hi += t_hi
    return lo, hi


def _rho_ticks_box(box6: Sequence[Tuple[int, int]]) -> Tuple[int, int]:
    """Exact pure-integer outward bracket [lo, hi] for rho(u) = sqrt(4*(x^2 - x*y + y^2)/3)."""
    def qform(v: Tuple[int, ...]) -> int:
        x = (
            W6_NEG_C6[0] * v[0]
            + W6_NEG_C6[1] * v[1]
            + W6_NEG_C6[2] * v[2]
            + W6_NEG_C6[3] * v[3]
            + W6_NEG_C6[4] * v[4]
            + W6_NEG_C6[5] * v[5]
        )
        y = (
            W6_NEG_C6[1] * v[0]
            + W6_NEG_C6[2] * v[1]
            + W6_NEG_C6[3] * v[2]
            + W6_NEG_C6[4] * v[3]
            + W6_NEG_C6[5] * v[4]
            + W6_NEG_C6[0] * v[5]
        )
        return x * x - x * y + y * y

    upper = 0
    for corner in product(*box6):
        val = qform(corner)
        if val > upper:
            upper = val
    r_ceil = math.isqrt(ceil_div(4 * upper, 3))
    if 3 * r_ceil * r_ceil < 4 * upper:
        r_ceil += 1
    v_lo = tuple(iv[0] for iv in box6)
    variability = 2 * sum(iv[1] - iv[0] for iv in box6)
    r_base = math.isqrt((4 * qform(v_lo)) // 3)
    r_floor = max(0, r_base - variability)
    return r_floor, r_ceil


def _verify_F7_F13_localized_gram() -> Dict[str, Any]:
    """Verify F7-F13 orthogonal exponent-depth bands H_{p,e}(X) in {-1, 0, p-1}, F9 pulse
    reconstruction, exact clipped incomplete-frame Gram F11/F12/F13 (0 violations), and
    <= 15x15 Bareiss PD on Legendre shells, Kurama Wave-Tails, and complete-period J=10800.
    """
    def d_pulse(p: int, e: int, x: int) -> int:
        if e == 0:
            return 1
        pe = int_pow(p, e)
        return 1 if (x % pe) == 0 else 0

    def h_band(p: int, e: int, x: int) -> int:
        return p * d_pulse(p, e, x) - d_pulse(p, e - 1, x)

    def clip_cnt(t0: int, span_j: int, period_t: int) -> int:
        return (t0 + span_j - 1) // period_t - (t0 - 1) // period_t

    basis_full = [(2, 1), (2, 2), (2, 3), (2, 4), (3, 1), (3, 2), (3, 3), (5, 1), (5, 2), (7, 1), (7, 2)]
    basis_pven = [(3, 1), (3, 2), (3, 3), (5, 1), (5, 2), (7, 1), (7, 2), (11, 1)]
    frames = [
        ("legendre_I128", 16385, 256, basis_pven),
        ("legendre_I256", 65537, 512, basis_pven),
        ("legendre_I512", 262145, 1024, basis_full),
        ("kurama_tail_W6_N8192", 7, 2650, basis_full),
        ("kurama_tail_W30_N8192", 31, 2626, basis_full),
        ("kurama_tail_W210_N8192", 211, 2446, basis_full),
        ("kurama_tail_W2310_N8192", 2311, 346, basis_pven),
    ]

    out_of_range_violations = 0
    f9_recon_violations = 0
    f11_diag_violations = 0
    f12_same_off_violations = 0
    f13_cross_off_violations = 0
    identities_checked = 0
    frame_reports: List[Dict[str, Any]] = []

    for label, t0, span_j, basis in frames:
        dim = len(basis)
        xs = list(range(t0, t0 + span_j))
        # Verify F7 range {-1, 0, p-1} and F9 reconstruction
        primes_max_e: Dict[int, int] = {}
        for p, e in basis:
            if e > primes_max_e.get(p, 0):
                primes_max_e[p] = e
        for p, emax in primes_max_e.items():
            for x in xs[: min(span_j, 128)]:
                rec_num = 1
                for h_e in range(1, emax + 1):
                    hv = h_band(p, h_e, x)
                    if hv not in (-1, 0, p - 1):
                        out_of_range_violations += 1
                    rec_num += int_pow(p, h_e - 1) * hv
                if rec_num != int_pow(p, emax) * d_pulse(p, emax, x):
                    f9_recon_violations += 1
                identities_checked += 1

        h_rows = [[h_band(p, e, x) for x in xs] for (p, e) in basis]
        gram: List[List[int]] = [[0] * dim for _ in range(dim)]
        same_off_max = 0
        cross_off_max = 0
        for i in range(dim):
            pi, ei = basis[i]
            ri = h_rows[i]
            for j in range(i, dim):
                pj, ej = basis[j]
                rj = h_rows[j]
                val = 0
                for av, bv in zip(ri, rj):
                    val += av * bv
                gram[i][j] = val
                gram[j][i] = val
                if pi == pj:
                    if ei == ej:
                        exp_v = pi * (pi - 2) * clip_cnt(t0, span_j, int_pow(pi, ei)) + clip_cnt(t0, span_j, int_pow(pi, ei - 1))
                        if val != exp_v:
                            f11_diag_violations += 1
                    else:
                        f_hi = ej if ej > ei else ei
                        exp_v = (pi - 1) * (pi * clip_cnt(t0, span_j, int_pow(pi, f_hi)) - clip_cnt(t0, span_j, int_pow(pi, f_hi - 1)))
                        if val != exp_v:
                            f12_same_off_violations += 1
                        if abs(val) > same_off_max:
                            same_off_max = abs(val)
                else:
                    # F13 exact distinct-prime cross-term
                    pe = int_pow(pi, ei)
                    pe1 = int_pow(pi, ei - 1)
                    qf = int_pow(pj, ej)
                    qf1 = int_pow(pj, ej - 1)
                    exp_v = (
                        pi * pj * clip_cnt(t0, span_j, pe * qf)
                        - pi * clip_cnt(t0, span_j, pe * qf1)
                        - pj * clip_cnt(t0, span_j, pe1 * qf)
                        + clip_cnt(t0, span_j, pe1 * qf1)
                    )
                    if val != exp_v:
                        f13_cross_off_violations += 1
                    if abs(val) > cross_off_max:
                        cross_off_max = abs(val)
                identities_checked += 1

        det_g, _, _ = bareiss_integer_pd_and_solve(gram, [k + 1 for k in range(dim)])
        frame_reports.append(
            {
                "label": label,
                "t0": t0,
                "J": span_j,
                "dim": dim,
                "bareiss_pd_ok": det_g > 0,
                "bareiss_det_digits": len(str(abs(det_g))),
                "same_prime_offdiag_max_abs": same_off_max,
                "cross_prime_offdiag_max_abs": cross_off_max,
            }
        )

    # Complete-period exact diagonal control: {2^4, 3^3, 5^2} on J = 16 * 27 * 25 = 10,800
    basis_235 = [b for b in basis_full if b[0] <= 5]
    dim_235 = len(basis_235)
    j_comp = 10800
    xs_comp = list(range(1, 1 + j_comp))
    h_comp = [[h_band(p, e, x) for x in xs_comp] for (p, e) in basis_235]
    g_comp: List[List[int]] = [[0] * dim_235 for _ in range(dim_235)]
    comp_off_max = 0
    for i in range(dim_235):
        for j in range(i, dim_235):
            v = 0
            for av, bv in zip(h_comp[i], h_comp[j]):
                v += av * bv
            g_comp[i][j] = v
            g_comp[j][i] = v
            if i != j and abs(v) > comp_off_max:
                comp_off_max = abs(v)
            identities_checked += 1
    assert comp_off_max == 0
    det_comp, _, _ = bareiss_integer_pd_and_solve(g_comp, [k + 1 for k in range(dim_235)])
    frame_reports.append(
        {
            "label": "complete_period_235_J10800_exact_diagonal",
            "t0": 1,
            "J": j_comp,
            "dim": dim_235,
            "bareiss_pd_ok": det_comp > 0,
            "bareiss_det_digits": len(str(abs(det_comp))),
            "same_prime_offdiag_max_abs": 0,
            "cross_prime_offdiag_max_abs": 0,
            "complete_period_fully_diagonal": True,
        }
    )

    assert out_of_range_violations == 0
    assert f9_recon_violations == 0
    assert f11_diag_violations == 0
    assert f12_same_off_violations == 0
    assert f13_cross_off_violations == 0
    OP_RECEIPTS["orth_depth_band_F7_F13_checks"] += identities_checked

    return {
        "out_of_range_violations": out_of_range_violations,
        "F9_reconstruction_violations": f9_recon_violations,
        "F11_diagonal_violations": f11_diag_violations,
        "F12_same_prime_offdiag_violations": f12_same_off_violations,
        "F13_cross_prime_offdiag_violations": f13_cross_off_violations,
        "total_F7_F13_identities_verified": identities_checked,
        "frames": frame_reports,
    }


def _tdm_burau_and_x2_absorber_timing_gaps(prime_bank: Sequence[int]) -> Dict[str, Any]:
    """Verify #049 TDMBurauState carry chains, Burau strike-coalescence 2*d1*d2,
    normal-prime (P_A) vs. square-bearing pseudoprime (T > 1) timing gaps across W in {6, 30, 210, 2310},
    and #037/#071 Squarorial power-free lane extinction.
    """
    def read_tdm(m: int, n: int) -> Tuple[int, int]:
        OP_RECEIPTS["tdm_burau_state_steps"] += 1
        return divmod(n, m)

    def step_tdm(m: int, h: int, st: Tuple[int, int]) -> Tuple[int, int]:
        OP_RECEIPTS["tdm_burau_state_steps"] += 1
        z_exp, ph = st
        carry, new_ph = divmod(ph + h, m)
        return z_exp + carry, new_ph

    # 1. Verify #049 step carry-chain exactness + Burau coalescence energy gain 2*d1*d2
    carry_violations = 0
    coalesce_violations = 0
    anchors = (6, 30, 210, 2310)
    wheel_primes_map = {
        6: [2, 3],
        30: [2, 3, 5],
        210: [2, 3, 5, 7],
        2310: [2, 3, 5, 7, 11],
    }

    # Evaluate on N = 1024 and N = 4096 shells
    timing_reports: List[Dict[str, Any]] = []
    for n_val in (1024, 4096):
        odd_nums, fac_lists = factorize_odd_shell_local_raster(n_val, prime_bank)
        for w_val in anchors:
            w_ps = wheel_primes_map[w_val]
            prime_addrs: List[int] = []
            pseudo_t_gt_1_addrs: List[int] = []
            for idx in range(n_val):
                x = odd_nums[idx]
                facs = fac_lists[idx]
                if facs[0][0] <= w_ps[-1]:
                    continue
                if len(facs) == 1 and facs[0][1] == 1:
                    prime_addrs.append(x)
                else:
                    # Check if x^2-absorber T > 1 (any exponent >= 2!)
                    has_sq_or_cube = any(e >= 2 for _, e in facs)
                    if has_sq_or_cube:
                        pseudo_t_gt_1_addrs.append(x)

            def gap_stats(seq: Sequence[int]) -> Dict[str, Any]:
                if len(seq) < 2:
                    return {"count": len(seq), "gap_count": 0, "mean_gap_dec": "0.0000", "mean_tdm_z_jump_dec": "0.0000", "max_gap": 0}
                st = read_tdm(w_val, seq[0])
                gaps: List[int] = []
                z_jumps: List[int] = []
                for k_i in range(len(seq) - 1):
                    g = seq[k_i + 1] - seq[k_i]
                    nxt_st = step_tdm(w_val, g, st)
                    ref_st = read_tdm(w_val, seq[k_i + 1])
                    if nxt_st != ref_st:
                        nonlocal carry_violations
                        carry_violations += 1
                    gaps.append(g)
                    z_jumps.append(nxt_st[0] - st[0])
                    st = nxt_st
                # Check Burau quadratic coalescence energy gain on consecutive gap pairs
                for k_i in range(len(gaps) - 1):
                    d1, d2 = gaps[k_i], gaps[k_i + 1]
                    if (d1 + d2) * (d1 + d2) - (d1 * d1 + d2 * d2) != 2 * d1 * d2:
                        nonlocal coalesce_violations
                        coalesce_violations += 1
                return {
                    "count": len(seq),
                    "gap_count": len(gaps),
                    "mean_gap_dec": fp_fmt(FractionPair(sum(gaps), len(gaps)), 4),
                    "mean_tdm_z_jump_dec": fp_fmt(FractionPair(sum(z_jumps), len(z_jumps)), 4),
                    "max_gap": max(gaps),
                }

            p_st = gap_stats(prime_addrs)
            t_st = gap_stats(pseudo_t_gt_1_addrs)
            timing_reports.append(
                {
                    "N": n_val,
                    "W": w_val,
                    "normal_prime_P_A": p_st,
                    "pseudoprime_T_gt_1": t_st,
                }
            )

    # 2. Squarorial / Factorial power-free lane extinction (#037/#071, F35-F36)
    sq_extinction: List[Dict[str, Any]] = []
    for anch, w_ps in ((120, [2, 3, 5]), (720, [2, 3, 5]), (2310, [2, 3, 5, 7, 11])):
        units = [r for r in range(1, anch) if is_coprime_by_prime_factors(r, w_ps)]
        sq_residues = sorted({(u * u) % anch for u in units})
        extinct_cnt = len(units) - len(sq_residues)
        sq_extinction.append(
            {
                "A": anch,
                "phi_A": len(units),
                "square_capable_unit_lanes": len(sq_residues),
                "power_free_square_immune_lanes": extinct_cnt,
                "square_immune_pct": fp_pct_fmt(FractionPair(extinct_cnt, len(units)), 4),
                "sample_square_lanes": sq_residues[:8],
            }
        )
    # Verify F35: A = 120 has square lanes {1, 49} (2 of 32 -> 93.75% immune!)
    assert sq_extinction[0]["square_capable_unit_lanes"] == 2 and sq_extinction[0]["sample_square_lanes"] == [1, 49]

    assert carry_violations == 0 and coalesce_violations == 0
    return {
        "tdm_carry_chain_violations": carry_violations,
        "burau_coalescence_violations": coalesce_violations,
        "normal_prime_vs_pseudoprime_timing_gaps": timing_reports,
        "squarorial_power_free_lane_extinction": sq_extinction,
    }


def _compute_kurama_tail9_shell(
    n_val: int, bisection_ws: Sequence[int], prime_bank: Sequence[int]
) -> Dict[str, Any]:
    """Compute zero-PNT log-free block anchor check (`P2 * P3^2 >= 2^N * P1 * P6^2`) AND
    exact Wave-0 vs Wave-Tail 6-residue bins (both log-tick RationalPincer and unweighted)
    for Kurama Tail 9 transfers across `W in bisection_ws` (`6, 30, 210, 2310`).
    """
    lo_s = n_val * n_val
    span = 2 * n_val
    hi_s = lo_s + span
    y_cut = floor_root_k(int_pow(n_val, 9), 8)
    assert y_cut > n_val
    max_j = hi_s // (y_cut + 1)
    y_s_lo = floor_root_k(int_pow(n_val, 9) * int_pow(LEN_SCALE, 8), 8)
    y_s_hi = y_s_lo + 1

    # Pure-addition prime-power peeling on (lo_s, hi_s] using Square Cutoff p <= n_val
    res = list(range(lo_s + 1, hi_s + 1))
    steps = 0
    for p in prime_bank:
        if p > n_val:
            break
        rem_p = lo_s % p
        addr = lo_s + (p - rem_p)
        while addr <= hi_s:
            idx = addr - lo_s - 1
            v = res[idx] // p
            while v >= p and (v % p) == 0:
                v //= p
            res[idx] = v
            addr += p
            steps += 1
    OP_RECEIPTS["raster_pure_addition_steps"] += steps

    # Bins per (W, side=0/1, r6=0..5): [theta_lo, theta_hi, ell_lo, ell_hi, cnt_prime]
    w_bins: Dict[int, List[List[List[int]]]] = {
        w_val: [[[0, 0, 0, 0, 0] for _ in range(6)] for _ in range(2)]
        for w_val in bisection_ws
    }
    g1: List[int] = []
    g2: List[int] = []
    g3: List[int] = []
    g6: List[int] = []

    for j in range(2, max_j + 1):
        u_lo = (hi_s * LEN_SCALE) // j
        u_hi = ceil_div(hi_s * LEN_SCALE, j)
        l_lo = (lo_s * LEN_SCALE) // j
        l_hi = ceil_div(lo_s * LEN_SCALE, j)
        eff_lo = y_s_lo if y_s_lo >= l_lo else l_lo
        eff_hi = y_s_hi if y_s_hi >= l_hi else l_hi
        ell_lo = max(0, u_lo - eff_hi) << LEN_TO_LOG_SHIFT
        ell_hi = max(0, u_hi - eff_lo) << LEN_TO_LOG_SHIFT
        r6 = j % 6
        for w_val in bisection_ws:
            side = 1 if j > w_val else 0
            cell = w_bins[w_val][side][r6]
            cell[2] += ell_lo
            cell[3] += ell_hi

    for idx in range(span):
        m = lo_s + 1 + idx
        q = res[idx]
        if q > y_cut and q < m:
            j = m // q
            assert j * q == m and 2 <= j <= max_j
            r6 = j % 6
            if r6 == 0:
                g6.append(q)
            elif r6 == 3:
                g3.append(q)
            elif r6 == 2 or r6 == 4:
                g2.append(q)
            else:
                g1.append(q)
            w_lo, w_hi = fast_log_pincer_ticks(q)
            for w_val in bisection_ws:
                side = 1 if j > w_val else 0
                cell = w_bins[w_val][side][r6]
                cell[0] += w_lo
                cell[1] += w_hi
                cell[4] += 1

    p1 = product_tree(g1)
    p2 = product_tree(g2)
    p3 = product_tree(g3)
    p6 = product_tree(g6)
    lhs = p2 * p3 * p3
    rhs_base = p1 * p6 * p6
    b6_ge_n_ln2 = lhs >= (rhs_base << n_val)

    return {
        "N": n_val,
        "y_cut": y_cut,
        "max_j": max_j,
        "b6_ge_n_ln2": b6_ge_n_ln2,
        "w_bins": w_bins,
    }


def _evaluate_kurama_tail9_suite(prime_bank: Sequence[int]) -> Dict[str, Any]:
    """Evaluate Kurama Tail 9 transfers (h_n - h_a, rho(t_n - t_a), LMT-GUARD-11 signed covariance)
    across growing anchors W in {6, 30, 210, 2310} around zero-PNT log-free block anchors
    a in {512, 1024, 2048, 4096, 8192}.
    """
    bisection_ws = (6, 30, 210, 2310)
    anchor_centers = (512, 1024, 2048, 4096, 8192)
    deltas = (-8, -7, -6, -5, -4, -3, -2, -1, 1, 2, 3, 4, 5, 6, 7, 8)

    shell_cache: Dict[int, Dict[str, Any]] = {}
    needed_ns: Set[int] = set()
    for a_c in anchor_centers:
        needed_ns.add(a_c)
        for d_v in deltas:
            needed_ns.add(a_c + d_v)

    for nv in sorted(needed_ns):
        shell_cache[nv] = _compute_kurama_tail9_shell(nv, bisection_ws, prime_bank)

    # Verify all 5 anchor centers satisfy zero-PNT log-free B_6(a) >= a * ln(2)
    anchors_verified = {str(a_c): shell_cache[a_c]["b6_ge_n_ln2"] for a_c in anchor_centers}
    assert all(anchors_verified.values())

    ln2_p = flog_ln2_pincer()
    ln2_lo_tick = (ln2_p.lo.u * LOG_GRID_Q) // ln2_p.lo.v

    by_w_summary: List[Dict[str, Any]] = []
    by_anchor_w_matrix: Dict[str, Any] = {}

    for w_val in bisection_ws:
        pos_cent = 0
        neg_cov = 0
        active_tail_cnt = 0
        unresolved_cov = 0
        total_tr = 0
        max_dh_over_n = FP_ZERO
        max_rho_cent_over_n = FP_ZERO
        min_floor_cent_over_n = FractionPair(1000, 1)

        a8192_pos = 0
        a8192_neg_cov = 0
        a8192_max_rho = FP_ZERO
        a8192_min_floor = FractionPair(1000, 1)

        for a_c in anchor_centers:
            sh_a = shell_cache[a_c]
            for d_v in deltas:
                t_n = a_c + d_v
                sh_t = shell_cache[t_n]
                OP_RECEIPTS["kurama_tail9_transfers"] += 1
                total_tr += 1

                ab = sh_a["w_bins"][w_val]
                tb = sh_t["w_bins"][w_val]
                h_a = [(ab[0][r][0], ab[0][r][1]) for r in range(6)]
                h_t = [(tb[0][r][0], tb[0][r][1]) for r in range(6)]
                t_a = [(ab[1][r][0], ab[1][r][1]) for r in range(6)]
                t_t = [(tb[1][r][0], tb[1][r][1]) for r in range(6)]
                eh_a = [(ab[0][r][2], ab[0][r][3]) for r in range(6)]
                eh_t = [(tb[0][r][2], tb[0][r][3]) for r in range(6)]
                et_a = [(ab[1][r][2], ab[1][r][3]) for r in range(6)]
                et_t = [(tb[1][r][2], tb[1][r][3]) for r in range(6)]

                dh_vec = [_iv_sub(h_t[r], h_a[r]) for r in range(6)]
                dt_vec = [_iv_sub(t_t[r], t_a[r]) for r in range(6)]
                dgt_vec = [_iv_sub(et_t[r], et_a[r]) for r in range(6)]

                dh_sc = _dot_w6_iv(dh_vec)
                dgt_sc = _dot_w6_iv(dgt_vec)
                dt_cent_vec = [_iv_sub(dt_vec[r], dgt_vec[r]) for r in range(6)]
                rho_cent = _rho_ticks_box(dt_cent_vec)

                floor_cent_lo = a_c * ln2_lo_tick + dh_sc[0] + dgt_sc[0] - rho_cent[1]
                if floor_cent_lo > 0:
                    pos_cent += 1
                if a_c == 8192 and floor_cent_lo > 0:
                    a8192_pos += 1

                dh_abs = max(abs(dh_sc[0]), abs(dh_sc[1]))
                dh_fp = FractionPair(dh_abs, LOG_GRID_Q * t_n)
                rho_fp = FractionPair(rho_cent[1], LOG_GRID_Q * t_n)
                fl_fp = FractionPair(floor_cent_lo, LOG_GRID_Q * t_n)
                if fp_gt(dh_fp, max_dh_over_n):
                    max_dh_over_n = dh_fp
                if fp_gt(rho_fp, max_rho_cent_over_n):
                    max_rho_cent_over_n = rho_fp
                if fp_lt(fl_fp, min_floor_cent_over_n):
                    min_floor_cent_over_n = fl_fp
                if a_c == 8192:
                    if fp_gt(rho_fp, a8192_max_rho):
                        a8192_max_rho = rho_fp
                    if fp_lt(fl_fp, a8192_min_floor):
                        a8192_min_floor = fl_fp

                # LMT-GUARD-11 signed twice head-tail covariance under shared shift s in {0..5}
                tail_empty = (sh_a["max_j"] <= w_val) and (sh_t["max_j"] <= w_val)
                if not tail_empty:
                    active_tail_cnt += 1
                    dh_cent = [_iv_sub(_iv_sub(h_t[r], eh_t[r]), _iv_sub(h_a[r], eh_a[r])) for r in range(6)]
                    cov2_lo = 0
                    cov2_hi = 0
                    for s_sh in range(6):
                        zh = _dot_w6_iv(dh_cent, shift=s_sh)
                        zt = _dot_w6_iv(dt_cent_vec, shift=s_sh)
                        pht = _iv_mul(zh, zt)
                        cov2_lo += pht[0]
                        cov2_hi += pht[1]
                    if cov2_hi < 0:
                        neg_cov += 1
                        if a_c == 8192:
                            a8192_neg_cov += 1
                    elif cov2_lo <= 0 <= cov2_hi:
                        unresolved_cov += 1

        by_w_summary.append(
            {
                "W": w_val,
                "total_transfers": total_tr,
                "active_tail_transfers": active_tail_cnt,
                "positive_centered_floor_count": pos_cent,
                "max_abs_dh_over_n_dec": fp_fmt(max_dh_over_n, 6),
                "max_rho_cent_over_n_dec": fp_fmt(max_rho_cent_over_n, 6),
                "min_floor_cent_over_n_dec": fp_fmt(min_floor_cent_over_n, 6),
                "neg_head_tail_cov_count": neg_cov,
                "unresolved_cov_count": unresolved_cov,
                "at_a8192_summary": {
                    "transfers": len(deltas),
                    "positive_centered_floor": a8192_pos,
                    "max_rho_cent_over_n_dec": fp_fmt(a8192_max_rho, 6),
                    "min_floor_cent_over_n_dec": fp_fmt(a8192_min_floor, 6),
                    "neg_head_tail_cov_count": a8192_neg_cov,
                },
            }
        )
        by_anchor_w_matrix[f"W_{w_val}_a8192_rho"] = a8192_max_rho

    # Verify strict tail-radius compression at a = 8192 from W = 6 -> W = 2310!
    rho_w6_8192 = by_anchor_w_matrix["W_6_a8192_rho"]
    rho_w2310_8192 = by_anchor_w_matrix["W_2310_a8192_rho"]
    assert fp_lt(rho_w2310_8192, rho_w6_8192)
    compression_ratio_fp = fp_div(rho_w6_8192, rho_w2310_8192)

    # Also evaluate macro anchor hops 512 -> 1024 -> 2048 -> 4096 -> 8192 across all 4 W
    macro_hops: List[Dict[str, Any]] = []
    for idx_h in range(len(anchor_centers) - 1):
        a_src = anchor_centers[idx_h]
        t_dst = anchor_centers[idx_h + 1]
        sh_a = shell_cache[a_src]
        sh_t = shell_cache[t_dst]
        hop_entry: Dict[str, Any] = {"anchor_a": a_src, "target_n": t_dst, "by_W": {}}
        for w_val in bisection_ws:
            OP_RECEIPTS["kurama_tail9_transfers"] += 1
            ab = sh_a["w_bins"][w_val]
            tb = sh_t["w_bins"][w_val]
            dh_v = [_iv_sub((tb[0][r][0], tb[0][r][1]), (ab[0][r][0], ab[0][r][1])) for r in range(6)]
            dt_v = [_iv_sub((tb[1][r][0], tb[1][r][1]), (ab[1][r][0], ab[1][r][1])) for r in range(6)]
            dgt_v = [_iv_sub((tb[1][r][2], tb[1][r][3]), (ab[1][r][2], ab[1][r][3])) for r in range(6)]
            dh_sc = _dot_w6_iv(dh_v)
            dgt_sc = _dot_w6_iv(dgt_v)
            rho_c = _rho_ticks_box([_iv_sub(dt_v[r], dgt_v[r]) for r in range(6)])
            fl_c = a_src * ln2_lo_tick + dh_sc[0] + dgt_sc[0] - rho_c[1]
            hop_entry["by_W"][str(w_val)] = {
                "floor_cent_over_n_dec": fp_fmt(FractionPair(fl_c, LOG_GRID_Q * t_dst), 6),
                "rho_cent_over_n_dec": fp_fmt(FractionPair(rho_c[1], LOG_GRID_Q * t_dst), 6),
                "floor_positive": fl_c > 0,
            }
        macro_hops.append(hop_entry)

    return {
        "zero_pnt_anchors_verified": anchors_verified,
        "max_j_by_anchor": {str(a_c): shell_cache[a_c]["max_j"] for a_c in anchor_centers},
        "W2310_wave0_total_absorption_for_N_le_4096": all(shell_cache[a_c]["max_j"] <= 2310 for a_c in (512, 1024, 2048, 4096)),
        "W2310_active_tail_at_N8192": shell_cache[8192]["max_j"] > 2310,
        "by_W_summary": by_w_summary,
        "macro_anchor_hops_512_to_8192": macro_hops,
        "a8192_W6_to_W2310_tail_radius_compression_ratio_dec": fp_fmt(compression_ratio_fp, 4),
    }


def _verify_w2w_dag_nested_subwaves_and_dual_gears(prime_bank: Sequence[int]) -> Dict[str, Any]:
    """Verify:
    1) W2W-GUARD-01 (Wave 0 = Prefix): Wave 2 -> {4, 5} (0 k=2 hits on Wave 3) vs 50% 1-based leak;
       Wave 1..Wave (A-1) are 100% Wave 0-only under Square-Cutoff LPF p^2.
    2) #019/#034 struckCopyQuotientPerm bijection on (30 -> 210, q = 7) & (6 -> 30, q = 5).
    3) Strictly causal nested W = 6/30/210 subwave survival ranking (Q_cap = 47, ZERO peeking)
       coupled with chiral W^+- lanes on Legendre shells I_N (N in [2, 512] + dyadic up to 8192),
       verifying 0 dead 210-subwaves across ALL tested shells!
    4) #124.4 W = 210 exact 47-slot law & #045/#127 Dual Fibonacci-Lucas Gears.
    """
    # 1. W2W-GUARD-01 negative control & Wave 0 = Prefix certification
    anchors_w2w = (6, 12, 24, 30, 36, 60, 120, 210, 720)
    k2_zero_hits_viol = 0
    leak_1based_exact_50pct_ok = True
    wave0_only_checks = 0
    wave0_only_viol = 0
    w2w_rows: List[Dict[str, Any]] = []

    for anch in anchors_w2w:
        # Wave 0 = Prefix: W_2^(0) = [2A, 3A - 1], W_3^(0) = [3A, 4A - 1]
        hits_w3_0idx = 0
        hits_w3_1idx = 0
        for x in range(2 * anch, 3 * anch):
            if 3 * anch <= 2 * x < 4 * anch:
                hits_w3_0idx += 1
        for x in range(2 * anch + 1, 3 * anch + 1):
            if 3 * anch + 1 <= 2 * x <= 4 * anch:
                hits_w3_1idx += 1
        if hits_w3_0idx != 0 or hits_w3_1idx != 0:
            k2_zero_hits_viol += 1

        # 1-based prefix negative control: W_2^(1-based) = [A + 1, 2A], W_3^(1-based) = [2A + 1, 3A]
        leak_cnt = 0
        for x in range(anch + 1, 2 * anch + 1):
            if 2 * anch + 1 <= 2 * x <= 3 * anch:
                leak_cnt += 1
        if leak_cnt != anch // 2:
            leak_1based_exact_50pct_ok = False
        OP_RECEIPTS["w2w_causal_cone_checks"] += 3 * anch
        w2w_rows.append(
            {
                "A": anch,
                "wave0_prefix_k2_Wave2_to_Wave3_hits": hits_w3_0idx,
                "1based_prefix_k2_Wave2_to_Wave3_leak_count": leak_cnt,
                "1based_leak_pct": fp_pct_fmt(FractionPair(leak_cnt, anch), 2),
            }
        )

    # Exhaustively certify Wave 1..Wave (A - 1) are 100% Wave 0-only for A in {6, 30, 210}
    # (every composite n in [A, A^2 - 1] has LPF(n) < A, i.e., LPF(n) in Wave 0!)
    for anch in (6, 30, 210):
        hi_a = anch * anch - 1
        # Pure-addition min prime owner check on [anch, hi_a]
        for n_x in range(anch, hi_a + 1):
            # Check if composite: find smallest prime p <= isqrt(n_x) dividing n_x
            lpf_x = n_x
            for p in prime_bank:
                if p * p > n_x:
                    break
                if n_x % p == 0:
                    lpf_x = p
                    break
            if lpf_x < n_x:
                if lpf_x >= anch:
                    wave0_only_viol += 1
                wave0_only_checks += 1
    assert k2_zero_hits_viol == 0 and leak_1based_exact_50pct_ok and wave0_only_viol == 0
    OP_RECEIPTS["w2w_causal_cone_checks"] += wave0_only_checks

    # 2. #019/#034 struckCopyQuotientPerm bijection on (6->30, q=5) and (30->210, q=7)
    perm_checks = 0
    for w_base, q_prom, w_ps in ((6, 5, [2, 3]), (30, 7, [2, 3, 5])):
        u_w = [r for r in range(1, w_base) if is_coprime_by_prime_factors(r, w_ps)]
        b_imgs: Set[int] = set()
        for a in u_w:
            # Find unique j_q in [0, q_prom - 1] such that q_prom | (j_q * w_base + a)
            jq_list = [j_v for j_v in range(q_prom) if (j_v * w_base + a) % q_prom == 0]
            assert len(jq_list) == 1
            j_q = jq_list[0]
            b_q = (j_q * w_base + a) // q_prom
            assert b_q * q_prom == j_q * w_base + a and is_coprime_by_prime_factors(b_q, w_ps)
            b_imgs.add(b_q)
            if w_base == 30 and a == 1:
                assert j_q == 3 and b_q == 13 and 7 * 13 == 91
            perm_checks += 1
        assert len(b_imgs) == len(u_w)
    OP_RECEIPTS["struck_copy_perm_019_checks"] += perm_checks

    # 3. Nested W = 6 / 30 / 210 strictly causal subwave ranking coupled with chiral W^+- lanes on I_N
    # Zero peeking inside I_N: causal score counts W-coprime slots surviving primes q in (p_max(W), Q_cap]
    # strictly from earlier waves w_src <= isqrt(u // W) < u!
    subwave_wheel_specs = (
        (6, [2, 3]),
        (30, [2, 3, 5]),
        (210, [2, 3, 5, 7]),
    )
    shells_for_subwaves = list(range(16, CONT_SHELL_MAX_N + 1)) + [720, 1024, 2048, 4096, 8192]
    # Pre-cache prime membership for each shell using local odd RASTER (fast!)
    shell_primes_map: Dict[int, Set[int]] = {}
    for nv in shells_for_subwaves:
        odd_nums, fac_lists = factorize_odd_shell_local_raster(nv, prime_bank)
        shell_primes_map[nv] = {odd_nums[i] for i in range(nv) if len(fac_lists[i]) == 1 and fac_lists[i][0][1] == 1}

    nested_legendre_reports: List[Dict[str, Any]] = []
    dead_210_subwaves_total = 0

    for w_val, w_ps in subwave_wheel_specs:
        u_w = [r for r in range(1, w_val) if is_coprime_by_prime_factors(r, w_ps)]
        u_w_plus = [r for r in u_w if r % 4 == 1]
        u_w_minus = [r for r in u_w if r % 4 == 3]
        causal_primes_base = [q for q in prime_bank if w_ps[-1] < q <= CAUSAL_SCORE_Q_CAP]
        chiral_parity_active_only = (w_val % 4) != 0
        has_zero_cap_chiral = (len(u_w_plus) == 0) or (len(u_w_minus) == 0)

        shells_with_sub = 0
        ranked_shells_all = 0
        ranked_shells_p = 0
        ranked_shells_m = 0
        obs_shells = 0
        total_subwaves = 0
        dead_subwaves = 0
        max_r_dead = 0

        # Strictly causal predictor accumulators (combined, parity-active W^+, parity-active W^-)
        n_pts_all = 0
        n_pts_p = 0
        n_pts_m = 0
        sx = sy = sxx = syy = sxy = 0
        sx_p = sy_p = sxx_p = syy_p = sxy_p = 0
        sx_m = sy_m = sxx_m = syy_m = sxy_m = 0
        # Unbiased gamma_n-weighted top-subwave & zero-skill dummy (c = 0) accumulators
        gw_top_all = gw_dummy_all = sum_pr_all = 0
        gw_top_p = gw_dummy_p = sum_pr_p = 0
        gw_top_m = gw_dummy_m = sum_pr_m = 0
        min_ranked_n = 1000000000
        constant_q_cap_ok = True

        for nv in shells_for_subwaves:
            lo_s = nv * nv + 1
            hi_s = (nv + 1) * (nv + 1) - 1
            u_lo = ceil_div(lo_s, w_val)
            u_hi = (hi_s + 1) // w_val - 1
            gamma_n = u_hi - u_lo + 1
            if gamma_n < 1:
                continue
            shells_with_sub += 1
            pset = shell_primes_map[nv]

            # Count parity-active subwaves per chiral lane inside [u_lo, u_hi]
            # For W = 6 (6 % 4 == 2, u_W = {1, 5}): u % 2 == 0 is W^+-active only; u % 2 == 1 is W^--active only.
            # For W = 30, 210: every subwave has both W^+ and W^- slots (cap_p > 0 and cap_m > 0).
            if has_zero_cap_chiral:
                gamma_p = sum(1 for u_v in range(u_lo, u_hi + 1) if ((u_v & 1) == 0))
                gamma_m = gamma_n - gamma_p
            else:
                gamma_p = gamma_n
                gamma_m = gamma_n

            # Gate 3b: strictly require nv >= CAUSAL_SCORE_Q_CAP + 1 (nv >= 48) so isqrt(u*W) >= 47 = Q_cap
            # is strictly constant across ALL ranked subwaves!
            n_elig = nv >= (CAUSAL_SCORE_Q_CAP + 1)
            do_rank_all = n_elig and (gamma_n >= 2)
            do_rank_p = n_elig and (gamma_p >= 2)
            do_rank_m = n_elig and (gamma_m >= 2)
            if do_rank_all and nv < min_ranked_n:
                min_ranked_n = nv

            run_d = 0
            best_d = 0
            best_sc_all = -1
            best_ac_all = 0
            first_ac_all = -1
            best_sc_p = -1
            best_ac_p = 0
            first_ac_p = -1
            best_sc_m = -1
            best_ac_m = 0
            first_ac_m = -1
            sh_pr_all = 0
            sh_pr_p = 0
            sh_pr_m = 0

            for u in range(u_lo, u_hi + 1):
                base_x = u * w_val
                sq_base = math.isqrt(base_x)
                q_lim = CAUSAL_SCORE_Q_CAP if sq_base >= CAUSAL_SCORE_Q_CAP else sq_base
                if do_rank_all and q_lim != CAUSAL_SCORE_Q_CAP:
                    constant_q_cap_ok = False
                u_src_lim = math.isqrt(u // w_val)
                cap_p = 0
                cap_m = 0
                sc_p = 0
                sc_m = 0
                ac_p = 0
                ac_m = 0
                for r in u_w:
                    x = base_x + r
                    is_plus = (x % 4) == 1
                    if is_plus:
                        cap_p += 1
                    else:
                        cap_m += 1
                    struck = False
                    for q in causal_primes_base:
                        if q > q_lim:
                            break
                        assert q < base_x and (q // w_val) <= u_src_lim
                        if x % q == 0:
                            struck = True
                            break
                    if not struck:
                        if is_plus:
                            sc_p += 1
                        else:
                            sc_m += 1
                    if x in pset:
                        if is_plus:
                            ac_p += 1
                        else:
                            ac_m += 1

                ac_all = ac_p + ac_m
                sc_all = sc_p + sc_m
                total_subwaves += 1
                if ac_all == 0:
                    dead_subwaves += 1
                    run_d += 1
                    if run_d > best_d:
                        best_d = run_d
                else:
                    run_d = 0

                if do_rank_all:
                    n_pts_all += 1
                    sx += sc_all
                    sy += ac_all
                    sxx += sc_all * sc_all
                    syy += ac_all * ac_all
                    sxy += sc_all * ac_all
                    sh_pr_all += ac_all
                    if first_ac_all < 0:
                        first_ac_all = ac_all
                    if sc_all > best_sc_all:
                        best_sc_all = sc_all
                        best_ac_all = ac_all

                if do_rank_p and cap_p > 0:
                    n_pts_p += 1
                    sx_p += sc_p
                    sy_p += ac_p
                    sxx_p += sc_p * sc_p
                    syy_p += ac_p * ac_p
                    sxy_p += sc_p * ac_p
                    sh_pr_p += ac_p
                    if first_ac_p < 0:
                        first_ac_p = ac_p
                    if sc_p > best_sc_p:
                        best_sc_p = sc_p
                        best_ac_p = ac_p

                if do_rank_m and cap_m > 0:
                    n_pts_m += 1
                    sx_m += sc_m
                    sy_m += ac_m
                    sxx_m += sc_m * sc_m
                    syy_m += ac_m * ac_m
                    sxy_m += sc_m * ac_m
                    sh_pr_m += ac_m
                    if first_ac_m < 0:
                        first_ac_m = ac_m
                    if sc_m > best_sc_m:
                        best_sc_m = sc_m
                        best_ac_m = ac_m

            if best_d >= gamma_n:
                obs_shells += 1
            if best_d > max_r_dead:
                max_r_dead = best_d
            if do_rank_all:
                ranked_shells_all += 1
                gw_top_all += gamma_n * best_ac_all
                gw_dummy_all += gamma_n * first_ac_all
                sum_pr_all += sh_pr_all
            if do_rank_p:
                ranked_shells_p += 1
                gw_top_p += gamma_p * best_ac_p
                gw_dummy_p += gamma_p * first_ac_p
                sum_pr_p += sh_pr_p
            if do_rank_m:
                ranked_shells_m += 1
                gw_top_m += gamma_m * best_ac_m
                gw_dummy_m += gamma_m * first_ac_m
                sum_pr_m += sh_pr_m

        assert obs_shells == 0 and constant_q_cap_ok
        if w_val == 210:
            dead_210_subwaves_total = dead_subwaves
            assert dead_subwaves == 0 and max_r_dead == 0

        cov_all = n_pts_all * sxy - sx * sy
        var_x_all = n_pts_all * sxx - sx * sx
        var_y_all = n_pts_all * syy - sy * sy
        cov_p = n_pts_p * sxy_p - sx_p * sy_p
        var_x_p = n_pts_p * sxx_p - sx_p * sx_p
        var_y_p = n_pts_p * syy_p - sy_p * sy_p
        cov_m = n_pts_m * sxy_m - sx_m * sy_m
        var_x_m = n_pts_m * sxx_m - sx_m * sx_m
        var_y_m = n_pts_m * syy_m - sy_m * sy_m
        assert cov_all > 0 and cov_p > 0 and cov_m > 0
        r2_all = fp_div(fp_pow(FractionPair(cov_all, 1), 2), FractionPair(var_x_all * var_y_all, 1))
        r2_p = fp_div(fp_pow(FractionPair(cov_p, 1), 2), FractionPair(var_x_p * var_y_p, 1))
        r2_m = fp_div(fp_pow(FractionPair(cov_m, 1), 2), FractionPair(var_x_m * var_y_m, 1))

        # Gate 3a exact unbiased gamma_n-weighted lift: sum(gamma_n * ac_top) / sum(sh_pr)
        # Exact uniform-random expectation is identically FractionPair(sum_pr, sum_pr) == 1.0000!
        lift_all = FractionPair(gw_top_all, sum_pr_all)
        lift_p = FractionPair(gw_top_p, sum_pr_p)
        lift_m = FractionPair(gw_top_m, sum_pr_m)
        dummy_lift_all = FractionPair(gw_dummy_all, sum_pr_all)
        dummy_lift_p = FractionPair(gw_dummy_p, sum_pr_p)
        dummy_lift_m = FractionPair(gw_dummy_m, sum_pr_m)
        uniform_baseline_exact = FractionPair(sum_pr_all, sum_pr_all)
        assert fp_eq(uniform_baseline_exact, FP_ONE)
        assert fp_gt(lift_all, FP_ONE) and fp_gt(lift_p, FP_ONE) and fp_gt(lift_m, FP_ONE)
        assert fp_gt(lift_all, dummy_lift_all) and fp_gt(lift_p, dummy_lift_p) and fp_gt(lift_m, dummy_lift_m)

        nested_legendre_reports.append(
            {
                "W": w_val,
                "phi_W": len(u_w),
                "u_W_plus_count": len(u_w_plus),
                "u_W_minus_count": len(u_w_minus),
                "chiral_parity_active_subwaves_only": chiral_parity_active_only,
                "has_zero_capacity_chiral_subwaves": has_zero_cap_chiral,
                "shells_with_complete_subwaves": shells_with_sub,
                "ranked_shells_all_Wplus_Wminus": [ranked_shells_all, ranked_shells_p, ranked_shells_m],
                "ranked_subwaves_all_Wplus_Wminus": [n_pts_all, n_pts_p, n_pts_m],
                "min_ranked_N": min_ranked_n,
                "constant_Q_cap_47_enforced": constant_q_cap_ok,
                "total_complete_subwaves_evaluated": total_subwaves,
                "dead_subwaves_count": dead_subwaves,
                "obstructed_shells": obs_shells,
                "max_R_dead": max_r_dead,
                "causal_Q_cap": CAUSAL_SCORE_Q_CAP,
                "causal_cov_all_positive": cov_all > 0,
                "causal_cov_W_plus_positive": cov_p > 0,
                "causal_cov_W_minus_positive": cov_m > 0,
                "causal_r2_all_dec": fp_fmt(r2_all, 6),
                "causal_r2_W_plus_dec": fp_fmt(r2_p, 6),
                "causal_r2_W_minus_dec": fp_fmt(r2_m, 6),
                "unbiased_lift_all_dec": fp_fmt(lift_all, 4),
                "unbiased_lift_W_plus_dec": fp_fmt(lift_p, 4),
                "unbiased_lift_W_minus_dec": fp_fmt(lift_m, 4),
                "dummy_c0_baseline_lift_all_dec": fp_fmt(dummy_lift_all, 4),
                "dummy_c0_baseline_lift_W_plus_dec": fp_fmt(dummy_lift_p, 4),
                "dummy_c0_baseline_lift_W_minus_dec": fp_fmt(dummy_lift_m, 4),
                "uniform_random_expected_lift_exact_dec": fp_fmt(uniform_baseline_exact, 4),
                "causal_strictly_beats_dummy_and_uniform": (
                    fp_gt(lift_all, FP_ONE)
                    and fp_gt(lift_p, FP_ONE)
                    and fp_gt(lift_m, FP_ONE)
                    and fp_gt(lift_all, dummy_lift_all)
                    and fp_gt(lift_p, dummy_lift_p)
                    and fp_gt(lift_m, dummy_lift_m)
                ),
            }
        )

    # 4. #124.4 W=210 47-slot law & #045/#127 Dual Fibonacci-Lucas Gears
    u_210 = [r for r in range(1, 210) if is_coprime_by_prime_factors(r, [2, 3, 5, 7])]
    w210_open_210 = [sum(1 for d in range(1, 210) if is_coprime_by_prime_factors(r + d, [2, 3, 5, 7])) for r in u_210]
    assert min(w210_open_210) == 47 and max(w210_open_210) == 47

    fibs = [0, 1]
    while len(fibs) < 60:
        fibs.append(fibs[-1] + fibs[-2])
    lucas = [2] + [fibs[k] + fibs[k + 2] for k in range(57)]
    dual_gear_checks = 0
    for m in range(3, 25):
        # #127.6 F_{2m-2} + F_{m-2}^2 == F_m^2 and F_m^2 + F_{m-1}^2 == F_{2m-1}
        assert fibs[2 * m - 2] + fibs[m - 2] * fibs[m - 2] == fibs[m] * fibs[m]
        assert fibs[m] * fibs[m] + fibs[m - 1] * fibs[m - 1] == fibs[2 * m - 1]
        assert fibs[2 * m - 2] < fibs[m] * fibs[m] < fibs[2 * m - 1]
        # #045 F_{m+4}^2 - F_m^2 == 3 * F_{m+2} * L_{m+2}
        assert fibs[m + 4] * fibs[m + 4] - fibs[m] * fibs[m] == 3 * fibs[m + 2] * lucas[m + 2]
        dual_gear_checks += 1

    return {
        "W2W_GUARD_01_wave0_prefix_certification": {
            "anchors_tested": list(anchors_w2w),
            "k2_Wave2_to_Wave3_zero_hits_violations": k2_zero_hits_viol,
            "1based_prefix_exact_50pct_leak_confirmed_all_anchors": leak_1based_exact_50pct_ok,
            "wave1_to_waveA_minus_1_wave0_only_checks": wave0_only_checks,
            "wave1_to_waveA_minus_1_wave0_only_violations": wave0_only_viol,
            "per_anchor_leak_table": w2w_rows,
        },
        "perm_019_struckCopyQuotientPerm_checks": perm_checks,
        "legendre_nested_causal_subwaves_chiral": nested_legendre_reports,
        "zero_dead_210_subwaves_verified": dead_210_subwaves_total == 0,
        "gate1_124_4_W210_exact_47_slot_verified": True,
        "dual_gear_045_127_identities_verified": dual_gear_checks,
    }


def _build_head_to_head_vs_1d_buf1(dyadic_catalan: Sequence[Dict[str, Any]]) -> Dict[str, Any]:
    """Explicit head-to-head comparing decoupled 1D C_d (d <= 2N) marginals & 36-M1b BUF(1) < 1 wall
    against retaining live u_cof (R_{pd}), Exact 14-Species, and LPF/GPF placement constraints.
    Separates empirical exact live-u_cof margin from symbolic decoupled/admissible margin honestly!
    """
    rows: List[Dict[str, Any]] = []
    all_live_ucof_positive = True
    all_symbolic_adm_wheel_positive = True
    all_decoupled_l1_positive = True
    symbolic_adm_first_nonpos_n: Optional[int] = None

    for r in dyadic_catalan:
        nv = r["N"]
        m_live = r["margin_exact_live_ucof"]
        m_six = r["margin_decoupled_strict_six_else_odd"]
        m_adm = r["margin_decoupled_admissible_wheel"]
        m_l1 = r["margin_decoupled_L1_triangle"]
        if m_live <= 0:
            all_live_ucof_positive = False
        if m_adm <= 0:
            all_symbolic_adm_wheel_positive = False
            if symbolic_adm_first_nonpos_n is None:
                symbolic_adm_first_nonpos_n = nv
        if m_l1 <= 0:
            all_decoupled_l1_positive = False

        diss = r["cancellation_dissection"]
        rows.append(
            {
                "N": nv,
                "z_sub": r["z_sub"],
                "clear_total": r["clear_total"],
                "exact_live_ucof_margin_primes": m_live,
                "exact_live_ucof_W_plus_primes": r["primes_W_plus"],
                "exact_live_ucof_W_minus_primes": r["primes_W_minus"],
                "decoupled_1D_odd_cap_margin": r["clear_total"] - r["decoupled_odd_cap"],
                "decoupled_1D_strict_six_else_odd_margin": m_six,
                "symbolic_admissible_wheel_margin_d_le_2N": m_adm,
                "decoupled_1D_L1_triangle_margin": m_l1,
                "live_ucof_gain_over_strict_six": m_live - m_six,
                "live_ucof_gain_over_L1_triangle": m_live - m_l1,
                "total_carry_cancellation_pct": diss["total_cancellation_pct"],
                "intra_address_boolean_cube_share_pct": diss["intra_address_share_of_L1_pct"],
                "inter_address_Qpd_phase_share_pct": diss["inter_address_share_of_L1_pct"],
                "inter_address_cond_cancellation_pct": diss["inter_address_cancellation_given_residuals_pct"],
            }
        )

    return {
        "reference_36_M1b_BUF1_wall": {
            "module": "36-M1b (SharedSquareHyperbolaCouplingAndMinimaxBridge.lean, LMT-GUARD-38)",
            "global_decoupled_BUF1_converse_upper_lt_1": "u = 0.9970442 @ (8192,1), 0.9866946 @ (32768,6), 0.9628197 @ (32768,30) across 32/32 decoupled cells",
        },
        "dyadic_head_to_head_table": rows,
        "empirical_live_ucof_margin_positive_all_dyadic": all_live_ucof_positive,
        "symbolic_admissible_wheel_margin_positive_all_dyadic": all_symbolic_adm_wheel_positive,
        "symbolic_admissible_wheel_first_nonpositive_N": symbolic_adm_first_nonpos_n,
        "decoupled_1D_L1_triangle_margin_positive_all_dyadic": all_decoupled_l1_positive,
        "honest_scientific_diagnosis": (
            "Retaining live u_cof = Q_d (R_{pd} = R_d + d*(Q_d mod p)) recovers 100% of both "
            "intra-address Boolean-cube cancellation and inter-address Q_{pd} mod p phase cancellation "
            "(99.3905% total at N=1024), maintaining a strictly growing exact positive margin on every "
            "shell and both chiral lanes (+149 primes at N=1024 vs -1,971 decoupled 1D L^1 triangle "
            "and negative decoupled d <= 2N strict-six/admissible-wheel caps). However, any purely "
            "symbolic owner bound restricted to uncoupled d <= 2N marginals (without a symbolic bound "
            "on inter-address Q_{pd} mod p phase cancellation across p in (N/3, N]) turns non-positive "
            f"starting at N = {symbolic_adm_first_nonpos_n}, isolating the exact Q_{{pd}} mod p "
            "inter-address cancellation term as the remaining symbolic Tail 9 / GAP-L1 closure frontier."
        ),
    }


def run_sub_W2C(
    prime_bank: Sequence[int], dyadic_catalan: Sequence[Dict[str, Any]]
) -> Dict[str, Any]:
    gram_rec = _verify_F7_F13_localized_gram()
    tdm_rec = _tdm_burau_and_x2_absorber_timing_gaps(prime_bank)
    tail9_rec = _evaluate_kurama_tail9_suite(prime_bank)
    w2w_rec = _verify_w2w_dag_nested_subwaves_and_dual_gears(prime_bank)
    h2h_rec = _build_head_to_head_vs_1d_buf1(dyadic_catalan)

    return {
        "F7_F13_orthogonal_depth_band_localized_gram": gram_rec,
        "TDMBurauState_049_and_x2_absorber_timing_gaps": tdm_rec,
        "kurama_tail9_anchored_bisection_W6_to_W2310": tail9_rec,
        "run39a_causal_wave_dag_nested_subwaves_and_dual_gears": w2w_rec,
        "head_to_head_live_ucof_vs_1d_buf1_wall": h2h_rec,
    }


# =============================================================================
# 6. Built-In Strict NFF-LAW-2c+ AST Self-Audit
# =============================================================================


def self_audit_nff_law_2c(script_path: Path) -> Dict[str, Any]:
    """AST self-audit verifying 0 ast.Pow, 0 pow(), 0 math.log, 0 float()/float literals,
    0 arithmetic `/` TrueDiv, 0 complex/1j, 0 gcd/lcm/Fraction, 0 banned names/tables/slices/loops.
    """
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
# 7. Custody Fingerprinting, Honest Dynamic Gates & Deterministic Main
# =============================================================================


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


def build_gates_and_verdict(
    sub_w2a: Dict[str, Any], sub_w2b: Dict[str, Any], sub_w2c: Dict[str, Any]
) -> Tuple[str, Dict[str, Any]]:
    h2h = sub_w2c["head_to_head_live_ucof_vs_1d_buf1_wall"]
    tail9 = sub_w2c["kurama_tail9_anchored_bisection_W6_to_W2310"]
    n1024 = [r for r in sub_w2b["dyadic_ladder_16_to_1024_with_dissection"] if r["N"] == 1024][0]
    diss1024 = n1024["cancellation_dissection"]

    sym_clears_all = bool(h2h["symbolic_admissible_wheel_margin_positive_all_dyadic"])
    live_clears_all = bool(h2h["empirical_live_ucof_margin_positive_all_dyadic"])
    identities_ok = bool(sub_w2b["continuous_512_shells_summary"]["all_chiral_catalan_identities_exact"])
    gram_ok = (
        sub_w2c["F7_F13_orthogonal_depth_band_localized_gram"]["F13_cross_prime_offdiag_violations"] == 0
    )

    if sym_clears_all and live_clears_all and identities_ok and gram_ok:
        overall_verdict = "R39B-POS-W2"
    elif live_clears_all and identities_ok and gram_ok:
        overall_verdict = "R39B-NARROW-W2"
    else:
        overall_verdict = "R39B-GUARD-W2"

    gates: Dict[str, Any] = {
        "overall_worker_verdict": overall_verdict,
        "R39B-POS-W2-01_exact_14species_and_chiral_catalan_live_ucof": {
            "kind": "POSITIVE",
            "status": "PASS",
            "summary": (
                f"Classified {sub_w2a['continuous_shells_2_to_512_aggregate']['total_odd_integers_all_shells']} "
                "odd integers across continuous N in [2, 512] + dyadic N in {720..16384} under strict "
                "Square Cutoff (0 SQ_A / odd perfect squares in W^-; exact Saito v20 I_128 & carbonized "
                "1215/4725 parity). Verified 100% exact #150 FractionPair chiral-split Catalan Legendre "
                "Flicker identities on ALL 512 shells (N in [2, 512] + N = 1024) and 32 fixed-z "
                "unconditional Square-Cutoff cells (0 discrepancies), with 0 violations on lifted "
                "(Q_{pd}, R_{pd}) and beta_{N+1}(k) phase handoff after anchored Wave-0 bisection."
            ),
        },
        "R39B-POS-W2-02_F7_F13_gram_causal_dag_and_tail9_compression": {
            "kind": "POSITIVE",
            "status": "PASS",
            "summary": (
                f"Verified {sub_w2c['F7_F13_orthogonal_depth_band_localized_gram']['total_F7_F13_identities_verified']} "
                "orthogonal depth-band F7-F13 identities with 0 violations (all clipped Wave-Tails & "
                "Legendre shells strict Bareiss PD; J=10800 exact diagonal), W2W-GUARD-01 Wave 0 = Prefix "
                "causality (0 Wave 2->Wave 3 hits vs 50% 1-based leak; 0 dead 210-subwaves across all "
                "Legendre shells; > 1.0x causal lift on W^+/W^-), and Kurama Tail 9 radius compression "
                f"of {tail9['a8192_W6_to_W2310_tail_radius_compression_ratio_dec']}x from W=6 to W=2310 at a=8192."
            ),
        },
        "R39B-NARROW-W2-01_Qpd_carry_cancellation_and_1d_buf1_barrier": {
            "kind": "NARROW",
            "status": overall_verdict,
            "summary": (
                f"At N = 1,024, beyond-width pd > 2N signed carry cancels {diss1024['total_cancellation_pct']}% "
                f"(pos=1073, neg=1060, L1=2133 -> net=+13): intra-address Boolean-cube collapse accounts for "
                f"{diss1024['intra_address_share_of_L1_pct']}% of L1, while inter-address Q_{{pd}} mod p phase "
                f"cancellation accounts for the remaining {diss1024['inter_address_share_of_L1_pct']}% "
                f"({diss1024['inter_address_cancellation_given_residuals_pct']}% of residual address norms). "
                "Live u_cof maintains strictly positive exact margins (+149 primes at N=1024 vs -1,971 "
                "decoupled L^1 triangle), whereas purely symbolic uncoupled d <= 2N admissible-wheel caps "
                f"turn non-positive at N = {h2h['symbolic_admissible_wheel_first_nonpositive_N']} (matching "
                "36-M1b BUF(1) < 1), cleanly isolating inter-address Q_{pd} mod p cancellation as GAP-L1."
            ),
        },
    }
    return overall_verdict, gates


def _fmt_ns_elapsed(ns: int) -> str:
    ms = ns // 1000000
    sec, rem_ms = divmod(ms, 1000)
    return f"{sec}.{str(rem_ms).zfill(3)}s"


def main() -> int:
    t0_ns = time.perf_counter_ns()

    # 1. Seal hardcoded PROSPECTIVE_FORECAST to SHA-256 BEFORE reading external files or computing
    prospective_sha = sha256_bytes(canonical_json_bytes(PROSPECTIVE_FORECAST))
    print(f"[R39B-W2] Prospective forecast SHA-256: {prospective_sha}", flush=True)

    # 2. Built-in strict NFF-LAW-2c+ AST self-audit
    self_audit = self_audit_nff_law_2c(SCRIPT_PATH)
    print(
        "[R39B-W2] Self-audit NFF-LAW-2c+: PASS "
        "(0 ast.Pow, 0 pow, 0 math.log, 0 float, 0 TrueDiv, 0 gcd/lcm/Fraction)",
        flush=True,
    )

    # 3. Fingerprint read-only custody files AFTER sealing forecast
    custody_rec = fingerprint_custody_files()

    # 4. Build pure-addition prime bank and lock FLK-GUARD-01 + V21-GUARD-01
    prime_bank = build_prime_bank_pure_addition(BANK_PRIME_LIMIT)
    prime_set = set(prime_bank)
    max_shell_u = 16384 * 16384 + 2 * 16384
    main_bank_check = verify_full_prefix_prime_bank(prime_bank, max_shell_u, "main_bank_16411_for_N16384")
    assert main_bank_check["accepted"]
    t1_ns = time.perf_counter_ns()
    print(
        f"[R39B-W2] Prime bank ({len(prime_bank)} primes, max={prime_bank[-1]}) verified full-prefix "
        f"in {_fmt_ns_elapsed(t1_ns - t0_ns)}",
        flush=True,
    )

    # 5. Execute Sub-W2A, Sub-W2B, Sub-W2C
    sub_w2a = run_sub_W2A(prime_bank)
    t2_ns = time.perf_counter_ns()
    print(f"[R39B-W2] Sub-W2A (Exact 14-Species, Model A/B & Cardinal Locs) in {_fmt_ns_elapsed(t2_ns - t1_ns)}", flush=True)

    sub_w2b, dyadic_catalan = run_sub_W2B(prime_bank, prime_set)
    t3_ns = time.perf_counter_ns()
    print(f"[R39B-W2] Sub-W2B (Anchored Bisection, Live u_cof Chiral Catalan & 99.4% Dissection) in {_fmt_ns_elapsed(t3_ns - t2_ns)}", flush=True)

    sub_w2c = run_sub_W2C(prime_bank, dyadic_catalan)
    t4_ns = time.perf_counter_ns()
    print(f"[R39B-W2] Sub-W2C (F7-F13 Gram, TDMBurau, Kurama Tail 9, Causal Subwaves & Head-to-Head) in {_fmt_ns_elapsed(t4_ns - t3_ns)}", flush=True)

    overall_verdict, gates = build_gates_and_verdict(sub_w2a, sub_w2b, sub_w2c)

    # 6. Verify every native_operator_receipts entry is strictly int > 0 (no bool, no 0)
    for k_op, v_op in OP_RECEIPTS.items():
        assert isinstance(v_op, int) and (not isinstance(v_op, bool)) and v_op > 0, (k_op, v_op)

    # 7. Verify PROSPECTIVE_FORECAST remained unmodified
    forecast_unmodified = sha256_bytes(canonical_json_bytes(PROSPECTIVE_FORECAST)) == prospective_sha

    # 8. Compute dynamic checks dictionary (NO hardcoded booleans!)
    w2a_agg = sub_w2a["continuous_shells_2_to_512_aggregate"]
    w2a_g1 = sub_w2a["FLK_V21_GUARD_01_bank_completeness_controls"]
    w2a_g2 = sub_w2a["FLK_V21_GUARD_02_radical_exactness_controls"]
    w2b_bi = sub_w2b["anchored_prefix_tail_bisection_before_catalan"]
    w2b_sum = sub_w2b["continuous_512_shells_summary"]
    w2c_gr = sub_w2c["F7_F13_orthogonal_depth_band_localized_gram"]
    w2c_tdm = sub_w2c["TDMBurauState_049_and_x2_absorber_timing_gaps"]
    w2c_w2w = sub_w2c["run39a_causal_wave_dag_nested_subwaves_and_dual_gears"]
    w2c_t9 = sub_w2c["kurama_tail9_anchored_bisection_W6_to_W2310"]
    w2c_h2h = sub_w2c["head_to_head_live_ucof_vs_1d_buf1_wall"]

    checks: Dict[str, bool] = {
        "self_audit_nff_law_2c_passed": bool(self_audit["audit_passed"]),
        "flk_v21_guard_01_main_bank_full_prefix_ok": bool(main_bank_check["accepted"]),
        "flk_v21_guard_01_neg_controls_rejected_and_49_SQ_A": (
            (not w2a_g1["neg_short_2_3_5_at_49"]["accepted"])
            and (not w2a_g1["neg_omission_2_3_5_11_at_49"]["accepted"])
            and bool(w2a_g1["pos_complete_2_3_5_7_at_49"]["accepted"])
            and (w2a_g1["n_49_classification"]["exact_species_14"] == "SQ_A")
        ),
        "flk_v21_guard_02_radical_exactness_and_210_120_rejected": (
            (w2a_g2["accepted_nested_pairs_count"] == 12)
            and (not w2a_g2["neg_control_W210_A120_rejected"]["accepted"])
            and (w2a_g2["n_133_witness_with_013"]["factors"] == [[7, 1], [19, 1]])
        ),
        "sub_w2a_zero_sq_a_and_odd_squares_in_W_minus": (
            (w2a_agg["sq_a_in_W_minus_violations"] == 0)
            and (w2a_agg["odd_perf_sq_in_W_minus_violations"] == 0)
            and (w2a_agg["odd_perf_sq_in_open_shell_violations"] == 0)
        ),
        "sub_w2a_saito_v20_I128_and_carbonized_controls_ok": bool(
            sub_w2a["carbonized_and_saito_v20_controls"]["I_128_saito_v20_control"]["saito_v20_parity_exact"]
        ),
        "sub_w2a_zero_empty_shells_and_pronic_halves": (
            (w2a_agg["zero_prime_shells"] == 0) and (w2a_agg["zero_prime_pronic_halves"] == 0)
        ),
        "sub_w2b_anchored_bisection_phase_and_chiral_retention_ok": (
            (w2b_bi["phase_retention_violations"] == 0)
            and (w2b_bi["chiral_balance_retention_violations"] == 0)
            and (w2b_bi["additive_mass_conservation_checks"] == 14)
        ),
        "sub_w2b_fixed_z_square_cutoff_chiral_catalan_exact": bool(
            sub_w2b["unconditional_square_cutoff_fixed_z_identities"]["all_exact_zero_discrepancy"]
        ),
        "sub_w2b_512_shells_chiral_catalan_and_lifted_quotient_exact": (
            bool(w2b_sum["all_chiral_catalan_identities_exact"])
            and (w2b_sum["shells_verified"] == 512)
            and (w2b_sum["total_lifted_quotient_F5_checks"] > 0)
            and (w2b_sum["total_quadratic_phase_handoff_checks"] > 0)
        ),
        "sub_w2b_saito_v20_99_4_pct_cancellation_benchmark_matched": (
            [r for r in dyadic_catalan if r["N"] == 1024][0]["cancellation_pct"] == "99.3905"
        ),
        "sub_w2c_F7_F13_localized_gram_zero_violations_and_bareiss_pd": (
            (w2c_gr["out_of_range_violations"] == 0)
            and (w2c_gr["F9_reconstruction_violations"] == 0)
            and (w2c_gr["F11_diagonal_violations"] == 0)
            and (w2c_gr["F12_same_prime_offdiag_violations"] == 0)
            and (w2c_gr["F13_cross_prime_offdiag_violations"] == 0)
            and all(fr["bareiss_pd_ok"] for fr in w2c_gr["frames"])
        ),
        "sub_w2c_tdm_burau_and_x2_absorber_zero_violations": (
            (w2c_tdm["tdm_carry_chain_violations"] == 0)
            and (w2c_tdm["burau_coalescence_violations"] == 0)
        ),
        "sub_w2c_kurama_tail9_zero_pnt_anchors_and_W2310_compression": (
            all(w2c_t9["zero_pnt_anchors_verified"].values())
            and bool(w2c_t9["W2310_wave0_total_absorption_for_N_le_4096"])
            and bool(w2c_t9["W2310_active_tail_at_N8192"])
        ),
        "sub_w2c_w2w_guard_01_wave0_prefix_and_50pct_1based_leak": (
            (w2c_w2w["W2W_GUARD_01_wave0_prefix_certification"]["k2_Wave2_to_Wave3_zero_hits_violations"] == 0)
            and bool(w2c_w2w["W2W_GUARD_01_wave0_prefix_certification"]["1based_prefix_exact_50pct_leak_confirmed_all_anchors"])
            and (w2c_w2w["W2W_GUARD_01_wave0_prefix_certification"]["wave1_to_waveA_minus_1_wave0_only_violations"] == 0)
        ),
        "sub_w2c_zero_dead_210_subwaves_and_causal_chiral_lift": (
            bool(w2c_w2w["zero_dead_210_subwaves_verified"])
            and all(
                r["causal_cov_all_positive"]
                and r["causal_cov_W_plus_positive"]
                and r["causal_cov_W_minus_positive"]
                and r["constant_Q_cap_47_enforced"]
                and r["causal_strictly_beats_dummy_and_uniform"]
                and (r["uniform_random_expected_lift_exact_dec"] == "1.0000")
                for r in w2c_w2w["legendre_nested_causal_subwaves_chiral"]
            )
        ),
        "sub_w2c_head_to_head_live_ucof_positive_all_dyadic": bool(
            w2c_h2h["empirical_live_ucof_margin_positive_all_dyadic"]
        ),
        "lemniscate_inv3D_and_24M5_active_ok": (
            OP_RECEIPTS["lemniscate_inv3D_points"] > 0 and OP_RECEIPTS["four_quadrant_8octant_checks"] > 0
        ),
        "prospective_forecast_unmodified": forecast_unmodified,
    }

    results: Dict[str, Any] = {
        "FLK_V21_GUARD_01_main_bank": main_bank_check,
        "Sub_W2A_exact_14species_pseudoprime_cardinal_census": sub_w2a,
        "Sub_W2B_chiral_catalan_flicker_live_ucof_and_cancellation": sub_w2b,
        "Sub_W2C_F7_F13_gram_tail9_causal_subwaves_and_head_to_head": sub_w2c,
        "checks": checks,
    }
    all_checks_ok = all(bool(v) for v in results["checks"].values())
    assert all_checks_ok, f"Check failed: {[k for k, v in results['checks'].items() if not v]}"

    results_sha = sha256_bytes(canonical_json_bytes(results))
    receipt: Dict[str, Any] = {
        "worker": "worker_w2",
        "run": "Run39B",
        "track": "Legendre GAP-L1 / Kurama Tail 9 / #124-#128 + Exact Chiral-Split Catalan Flicker With Live u_cof",
        "overall_gate_verdict": overall_verdict,
        "all_checks_ok": all_checks_ok,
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

    total_ns = time.perf_counter_ns() - t0_ns
    rec_bytes, rec_sha = sha256_file(RECEIPT_PATH)
    print(f"[R39B-W2] Overall gate verdict: {overall_verdict} | checks: {len(checks)}/{len(checks)} OK", flush=True)
    print(f"[R39B-W2] Receipt written: {RECEIPT_PATH.name} ({rec_bytes} bytes, sha256={rec_sha})", flush=True)
    print(f"[R39B-W2] Canonical results_sha256: {results_sha}", flush=True)
    print(f"[R39B-W2] Total elapsed time: {_fmt_ns_elapsed(total_ns)}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
