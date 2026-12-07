#!/usr/bin/env python3
"""Run 39C Worker R1 — Native Quotient-Ray Joint-Block Theory (c_k(a) / D(T)),
Symbolic Geode-L_d/U_d D(T) Hybrid, Repaired 11 RSC Denominator, & Script 12
Exact Zero-Float Symbolic Dyadic Gap Law + G7 Quartic g = 1,586 Inversion.

Strict NFF-LAW-2c+ & Upgraded Run 39C / Saito v22.5 Contract:
  - Enforces `python3 -B` (`sys.dont_write_bytecode`; ZERO `__pycache__`, ZERO `.csv`, ZERO `.so` in lab dir).
  - ZERO `import csv`, ZERO CSV export calls, ZERO `fractions.Fraction`, ZERO `sympy`, ZERO `mpmath`.
  - ZERO `gcd`/`math.gcd`/`np.gcd`/`lcm`, ZERO inline Euclidean `while` loops.
  - ZERO `ast.Pow` (`**`), ZERO `pow(...)` (pure `*` `int_pow`/`fp_pow` only).
  - ZERO `math.log`/`math.exp`/`np.log`/`mpmath.e1` (pure-integer Pade FLog + exact atanh/exp RationalPincer).
  - ZERO `float()` calls, ZERO float literals, ZERO `ast.Div` TrueDiv globally (`Path.joinpath` only).
  - ZERO `complex`/`1j`, ZERO banned flat factor tables (`lpf[...]`, `spf[...]`, `lpf_arr`, `spf_arr`, `spf_table`,
    `build_spf`), ZERO slice steps, ZERO heuristic reciprocal-totient denominators, ZERO Selberg/Buchstab/CubeShell
    proxies (Square Cutoff `q <= isqrt(U)` ONLY), ZERO `ES_Zeros`/`FiberSpace`/`FiveUP` imports.
  - Upgraded Hard Guards:
      * FLK/V21-GUARD-01: Full-prefix prime bank completeness (rejects [2,3,5] and [2,3,5,11] at 49;
        accepts [2,3,5,7] -> SQ_A).
      * FLK/V21-GUARD-02: Zero-gcd `rad(W) | A` across all active wheel/anchor pairs (rejects (210, 120)
        with witness n = 133 = 7 * 19).
      * W2W-GUARD-01: Wave 0 = Prefix verified (0 Wave 2 -> Wave 3 k=2 hits vs exact 50.00% 1-based leak).
      * G2 G_{5,bonf} Safety Guard: Explicitly certifies that triangular G_5(6) = 0 breaks P5_2D_diag_m2(3,3)
        to +9 > 0, whereas Bonferroni G_{5,bonf}(6) = -1 yields exact -9 + 9 = 0 <= 0.
      * Active Half 1 pure-rational inv3D Lemniscate + 24-M5 4-Quad/8-Octant checks.
      * Uncollapsed serialization: #010/#013 (t_wave, r_slot, u_cof, rem), rsc_5tuple (j0 == j - s),
        #024 (A_sq, T) = (R*C, S*C), and cardinal_locations (SQ_A, C_A, odd_perfect_squares) directly in JSON.
  - Hardcoded PROSPECTIVE_FORECAST sealed to SHA-256 BEFORE reading external files or running evaluations.
  - Dynamic `all_checks_ok = all(bool(v) for v in results["checks"].values())` with `assert all_checks_ok`.
  - ZERO floats and ZERO wall-clock timestamps/durations inside JSON (`stdout` only for timings).
"""
from __future__ import annotations

import ast
import ctypes
from dataclasses import dataclass
import hashlib
import json
import math
from pathlib import Path
import sys
import time
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

import numpy as np

if not sys.dont_write_bytecode:
    raise RuntimeError("NFF-LAW-2c+ violation: run strictly with `python3 -B` (zero __pycache__).")

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)


# =============================================================================
# 0. Paths, Constants & Prospective Forecast (Sealed Pre-Execution)
# =============================================================================

LAB_DIR = Path(__file__).resolve().parent
EFT_ROOT = LAB_DIR.parent.parent
SCRIPT_PATH = Path(__file__).resolve()
RECEIPT_PATH = LAB_DIR.joinpath("receipt_r39c_w1_quotient_ray_geode_dt_rsc.json")

SUITE_DIR = EFT_ROOT.joinpath("Python", "prime_gaps_merit20", "gap_evolution_00_to_11_suite")
RUST_SO_PATH = SUITE_DIR.joinpath("libfiveiber_geode_helpc_avx2.so")
ALLGAPS_SQL_PATH = SUITE_DIR.joinpath("allgaps.sql")
FIRST_INCIDENCE_PATH = SUITE_DIR.joinpath("first_incidence_norm_lab", "first_incidence_map.csv")
RSC_AUDIT_PATH = SUITE_DIR.joinpath("rsc_two_pattern_lab", "rsc_two_pattern_full_audit.csv")
V21_5_DIR = EFT_ROOT.joinpath("research", "Saito_v21_5_Gap_Evolution_Research")
STRETCH_JSON_PATH = V21_5_DIR.joinpath("structural", "stretch.json")
TILES_VERIF_JSON_PATH = V21_5_DIR.joinpath("tiles", "verification.json")

BANK_PRIME_LIMIT = 50000
ODD_CARRIER_MAX_U = 100000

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

PROSPECTIVE_FORECAST: Dict[str, Any] = {
    "worker": "worker_r1",
    "run": "Run39C",
    "stage": "Stage 2 NFF-LAW-2c+ Geode-HELPc Quotient-Ray & Gap-Evolution Lab",
    "lab": "Run39C_GeodeHELPc_QuotientRay_GapEvolution_Lab",
    "script": "probe_r39c_w1_quotient_ray_geode_dt_rsc.py",
    "nff_law_2c_plus_contract": {
        "zero_csv_import_and_output": True,
        "zero_fractions_gcd_lcm": True,
        "zero_ast_pow_and_builtin_pow": True,
        "zero_math_log_exp_and_floats": True,
        "zero_ast_div_truediv": True,
        "zero_slice_steps_and_flat_factor_tables": True,
        "square_cutoff_only": True,
        "flk_v21_guard_01_controls": {
            "reject_short_bank_at_49": [2, 3, 5],
            "reject_omitted_7_bank_at_49": [2, 3, 5, 11],
            "accept_complete_prefix_at_49": [2, 3, 5, 7],
            "expected_49_species": "SQ_A",
        },
        "flk_v21_guard_02_controls": {
            "reject_wheel_anchor_pair": [210, 120],
            "witness_n": 133,
            "witness_factors": [7, 19],
        },
        "w2w_guard_01_wave0_prefix": {
            "anchors_verified": [6, 30, 210, 720],
            "expected_w2_to_w3_hits": 0,
            "expected_1based_leak_pct": "50.00",
        },
        "g2_g5_bonf_safety_guard": {
            "test_point": [3, 3],
            "R_sum": 6,
            "triangular_G5_at_6": 0,
            "broken_naive_P5_at_3_3": 9,
            "bonferroni_G5_bonf_at_6": -1,
            "sound_P5_2D_diag_m2_at_3_3": 0,
        },
    },
    "sub_r1a_plan": {
        "ck_parity_10_landmarks": [
            [13, 256, 1, 540, 115963],
            [13, 256, 2, 540, 208259],
            [13, 256, 4, 540, 614687],
            [13, 256, 8, 540, 2641241],
            [13, 256, 16, 540, 7687681],
            [17, 64, 1, 540, 1255817],
            [17, 64, 2, 540, 2576647],
            [17, 64, 4, 540, 6234103],
            [17, 64, 8, 540, 25722049],
            [17, 64, 16, 540, 32672641],
        ],
        "wheel_19p_m16_landmarks": {
            "g_210": 20831323,
            "g_540": 155195041,
            "g_1586": 155195063,
        },
        "wheel_19p_m128_targets": {
            "W": 9699690,
            "M": 128,
            "k_max": 32,
            "r_star_540": 1,
            "r_star_1586": 23,
            "P_540_plateau": 1241560321,
            "P_1586_plateau": 1241560343,
            "exact_strict_records_expected": 30,
            "improved_strict_records_expected": 44,
            "exact_all_820_expected": 86,
            "exact_landmarks": {"154": 4652353, "210": 20831323, "282": 436273009},
        },
        "dt_parity_64_horizons": [
            {"H": 1048576, "z": 47, "cell": 64, "stride": 32, "expected_tile_ceiling": 152},
            {"H": 16777216, "z": 47, "cell": 64, "stride": 32, "expected_tile_ceiling": 338},
            {
                "H": 67108864,
                "z": 47,
                "cell": 64,
                "stride": 32,
                "expected_tile_ceiling": 486,
                "expected_P_540": 67108325,
                "expected_tail_events": 6880852,
                "expected_certificate_intervals": 5402142,
            },
        ],
        "helpc_13p_1m_parity": {
            "H": 1000000,
            "z": 19,
            "nibble_bytes": 2880,
            "exact_primes_gt13": 78492,
            "L7_eq_U6": 78492,
            "G_1_6": 93285,
            "G_2_7": 4260,
        },
    },
    "sub_r1b_plan": {
        "soundness_duality_theorem": (
            "In tile_bound, D(T) MUST be a certified upper bound on tail composites C_exact(T). "
            "Therefore odd-degree G1 Geodes give 100% SOUND caps D_{L_d}(T) = R(T) - L_d(T) >= C_exact(T), "
            "whereas even-degree G1 Geodes give lower bounds R(T) - U_d(T) <= C_exact(T) (UNSOUND as caps "
            "whenever U_d > K_exact)."
        ),
        "anchored_13p_wave_range": [1, 33],
        "tile64_comparison_horizon": 262144,
        "zero_sieve_sliver_waves_13p": [1, 5, 10, 20, 32],
        "crt_microtile_gap_guard_01_horizons": [4096, 16384, 65536, 262144, 1048576],
        "crt_macrowave_gap_guard_02_q_cuts": [23, 31, 47, 71, 101, 151, 211, 307, 503, 997],
    },
    "sub_r1c_plan": {
        "rat_ln2_sq": [123, 256],
        "rat_c_dy": [19, 8],
        "contiguous_min_g": 12,
        "contiguous_max_g": 1584,
        "expected_contiguous_count": 787,
        "expected_m5_p4_pass": 787,
        "expected_m5_p2_pass": 786,
        "g_target_unattained": 1586,
        "expected_S_tilde_1586": [720, 649],
        "v21_5_physical_interval_1586": [
            "100000000000010000881",
            "808129786082486355062717",
        ],
        "g7_pincer_target_width_pow2": -63,
    },
    "sub_r1d_plan": {
        "repaired_11_expected_unique_T": 787,
        "repaired_11_slot_expected_positive": 776,
        "repaired_11_comp_expected_positive": 767,
        "re_audit_12_ols_terms": ["const", "1/sqrt_g", "K_over_Kexp", "d_K", "d_P2"],
        "g5_sharp_p2_onset_C_list": [199, 307, 397],
        "g5_sharp_p2_expected_free_labels": [424, 162, 200],
        "eft_1step_density_horizon": 1000000,
        "species_14_odd_carrier_max_u": ODD_CARRIER_MAX_U,
    },
}


# =============================================================================
# 1. Native Operator Receipt Counters & Pure-Integer / #150 / Pade / Bareiss Core
# =============================================================================

OP_RECEIPTS: Dict[str, int] = {
    "int_pow_calls": 0,
    "fp_pow_calls": 0,
    "fraction_pair_ops": 0,
    "flog_pade_evaluations": 0,
    "flog_hp_atanh_evaluations": 0,
    "fexp_hp_taylor_evaluations": 0,
    "pulse_016_evaluations": 0,
    "full_prefix_bank_checks": 0,
    "radical_exactness_checks": 0,
    "w2w_wave0_prefix_checks": 0,
    "g2_g5_bonf_safety_checks": 0,
    "lemniscate_inv3D_points": 0,
    "four_quadrant_8octant_checks": 0,
    "raster_pure_addition_steps": 0,
    "rust_ck_floor_calls": 0,
    "rust_helpc_dt_calls": 0,
    "geode_g1_g3_polynomial_evals": 0,
    "zero_sieve_sliver_queries": 0,
    "faulhaber_and_delta_d_checks": 0,
    "dyadic_b1_exact_evals": 0,
    "g7_quartic_geode_steps": 0,
    "bareiss_exact_ols_solves": 0,
    "wave_shear_013_witnesses": 0,
    "exact_species_14_classifications": 0,
    "x2_absorber_024_bijection_checks": 0,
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


def ceil_div(a: int, b: int) -> int:
    """Exact integer ceiling division ceil(a / b) for b > 0."""
    assert b > 0
    return -((-a) // b)


def nat_min(a: int, b: int) -> int:
    diff = a - b
    if diff < 0:
        diff = 0
    return a - diff


def b_pulse_z(n: Any, divisor: int) -> Any:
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
FP_TWO = FractionPair(2, 1)
FP_SCALE_9 = int_pow(10, 9)
FP_SCALE_12 = int_pow(10, 12)
FP_SCALE_15 = int_pow(10, 15)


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


def fp_abs(a: FractionPair) -> FractionPair:
    return FractionPair(-a.u, a.v) if a.u < 0 else a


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


def fp_round_int_scaled(a: FractionPair, scale: int) -> int:
    """Nearest integer to (a.u * scale) / a.v rounded half-away-from-zero (ZERO float)."""
    neg = a.u < 0
    num = (-a.u if neg else a.u) * scale
    q, r = divmod(num, a.v)
    if 2 * r >= a.v:
        q += 1
    return -q if neg else q


def fp_quantize_nearest(a: FractionPair, scale: int = FP_SCALE_12) -> FractionPair:
    return FractionPair(fp_round_int_scaled(a, scale), scale)


def fp_sqrt_scaled(a: FractionPair, scale: int = FP_SCALE_12) -> FractionPair:
    """Certified pure-integer sqrt(a) quantized to `scale` via math.isqrt."""
    assert a.u >= 0
    if a.u == 0:
        return FractionPair(0, scale)
    s2 = scale * scale
    root = math.isqrt((a.u * s2) // a.v)
    # Check nearest rounding between root and root + 1
    if (2 * root + 1) * (2 * root + 1) * a.v < 4 * a.u * s2:
        root += 1
    return FractionPair(root, scale)


def fp_fmt(a: FractionPair, digits: int = 6, signed: bool = False) -> str:
    """Pure-integer decimal expansion rounded half-away-from-zero (ZERO float64)."""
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


def parse_dec_to_fp(text: str) -> FractionPair:
    """Parse exact decimal or scientific-notation string (e.g. '-7e-05') into #150 FractionPair (ZERO float)."""
    s = text.strip()
    if not s:
        return FP_ZERO
    neg = False
    if s[0] == "-":
        neg = True
        s = s[1:]
    elif s[0] == "+":
        s = s[1:]
    exp_val = 0
    s_low = s.lower()
    if "e" in s_low:
        s, exp_str = s_low.split("e", 1)
        exp_val = int(exp_str)
    if "." in s:
        w_part, f_part = s.split(".", 1)
        frac_len = len(f_part)
        num = (int(w_part) if w_part else 0) * int_pow(10, frac_len) + (int(f_part) if f_part else 0)
        exp_val -= frac_len
    else:
        num = int(s)
    if exp_val >= 0:
        num *= int_pow(10, exp_val)
        den = 1
    else:
        den = int_pow(10, -exp_val)
    return FractionPair(-num if neg else num, den)


def fp_add_pow2(a: FractionPair, b: FractionPair) -> FractionPair:
    """Exact addition of two dyadic FractionPairs with power-of-2 denominators (ZERO gcd)."""
    OP_RECEIPTS["fraction_pair_ops"] += 1
    if a.v == b.v:
        return FractionPair(a.u + b.u, a.v)
    if a.v < b.v:
        shift = b.v.bit_length() - a.v.bit_length()
        assert (a.v << shift) == b.v
        return FractionPair((a.u << shift) + b.u, b.v)
    shift = a.v.bit_length() - b.v.bit_length()
    assert (b.v << shift) == a.v
    return FractionPair(a.u + (b.u << shift), a.v)


def fp_sub_pow2(a: FractionPair, b: FractionPair) -> FractionPair:
    return fp_add_pow2(a, fp_neg(b))


@dataclass(frozen=True)
class RationalPincer:
    """#150 exact closed rational interval [lo, hi] certified by cross-multiplication."""

    lo: FractionPair
    hi: FractionPair

    def __post_init__(self) -> None:
        if not fp_le(self.lo, self.hi):
            raise ValueError("Invalid RationalPincer: lo > hi.")

    def mid(self) -> FractionPair:
        return fp_div(fp_add(self.lo, self.hi), FP_TWO)

    def width(self) -> FractionPair:
        return fp_sub(self.hi, self.lo)

    def to_dict(self, digits: int = 8) -> Dict[str, str]:
        return {
            "lo_dec": fp_fmt(self.lo, digits),
            "mid_dec": fp_fmt(self.mid(), digits),
            "hi_dec": fp_fmt(self.hi, digits),
            "width_dec": fp_fmt(self.width(), max(digits, 10)),
        }


def rp_add(a: RationalPincer, b: RationalPincer) -> RationalPincer:
    return RationalPincer(fp_add(a.lo, b.lo), fp_add(a.hi, b.hi))


def rp_sub(a: RationalPincer, b: RationalPincer) -> RationalPincer:
    return RationalPincer(fp_sub(a.lo, b.hi), fp_sub(a.hi, b.lo))


def rp_neg(a: RationalPincer) -> RationalPincer:
    return RationalPincer(fp_neg(a.hi), fp_neg(a.lo))


def rp_scale_int(a: RationalPincer, k: int) -> RationalPincer:
    if k >= 0:
        return RationalPincer(FractionPair(a.lo.u * k, a.lo.v), FractionPair(a.hi.u * k, a.hi.v))
    return RationalPincer(FractionPair(a.hi.u * k, a.hi.v), FractionPair(a.lo.u * k, a.lo.v))


def rp_quantize(a: RationalPincer, scale: int = FP_SCALE_12) -> RationalPincer:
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


def _hp_ln_ratio_ge1(p: int, q: int, frac_bits: int = 128, terms: int = 44) -> Tuple[int, int]:
    """Certified integer interval [lo, hi] for (1 << frac_bits) * ln(p / q) where 1 <= p/q <= 2."""
    assert 0 < q <= p <= 2 * q
    if p == q:
        return 0, 0
    scale = 1 << frac_bits
    a = p - q
    b = p + q
    a2 = a * a
    b2 = b * b
    p_lo = (a * scale) // b
    p_hi = ceil_div(a * scale, b)
    lo_acc = 0
    hi_acc = 0
    for i in range(terms):
        denom_i = 2 * i + 1
        lo_acc += (2 * p_lo) // denom_i
        hi_acc += ceil_div(2 * p_hi, denom_i)
        p_lo = (p_lo * a2) // b2
        p_hi = ceil_div(p_hi * a2, b2)
    # Exact geometric upper tail for remaining terms >= terms
    tail_hi = ceil_div(2 * p_hi * b2, (2 * terms + 1) * (b2 - a2))
    hi_acc += tail_hi
    assert lo_acc <= hi_acc
    return lo_acc, hi_acc


def _hp_ln_pos_int(n: int, frac_bits: int = 128) -> Tuple[int, int]:
    """Certified integer interval [lo, hi] for (1 << frac_bits) * ln(n) for integer n >= 1."""
    assert n >= 1
    if n == 1:
        return 0, 0
    k = n.bit_length() - 1
    ln2_lo, ln2_hi = _hp_ln_ratio_ge1(2, 1, frac_bits)
    rem_lo, rem_hi = _hp_ln_ratio_ge1(n, 1 << k, frac_bits)
    return k * ln2_lo + rem_lo, k * ln2_hi + rem_hi


def exact_ln_hp_pincer(fp: FractionPair, frac_bits: int = 128) -> RationalPincer:
    """High-precision (>120-bit) certified #150 RationalPincer for ln(fp) (ZERO float, ZERO gcd)."""
    OP_RECEIPTS["flog_hp_atanh_evaluations"] += 1
    assert fp.u > 0 and fp.v > 0
    scale = 1 << frac_bits
    u_lo, u_hi = _hp_ln_pos_int(fp.u, frac_bits)
    v_lo, v_hi = _hp_ln_pos_int(fp.v, frac_bits)
    return RationalPincer(FractionPair(u_lo - v_hi, scale), FractionPair(u_hi - v_lo, scale))


def exact_exp_int_pincer(u_rp: RationalPincer, frac_bits: int = 128) -> Tuple[int, int]:
    """Certified integer bracket [floor(exp(u_lo)), ceil(exp(u_hi))] for u > 0 via
    u = k*ln(2) + r (r in [0, ln(2)]) and monotone Taylor + geometric tail."""
    OP_RECEIPTS["fexp_hp_taylor_evaluations"] += 1
    scale = 1 << frac_bits
    ln2_lo, ln2_hi = _hp_ln_ratio_ge1(2, 1, frac_bits)

    def _exp_single_bound(u_fp: FractionPair, is_upper: bool) -> int:
        assert u_fp.u >= 0
        u_sc_lo = (u_fp.u * scale) // u_fp.v
        u_sc_hi = ceil_div(u_fp.u * scale, u_fp.v)
        # Pick integer k so r = u - k * ln(2) >= 0 and small (< 1)
        k = u_sc_lo // ln2_hi
        r_lo = u_sc_lo - k * ln2_hi
        r_hi = u_sc_hi - k * ln2_lo
        while r_lo < 0 and k > 0:
            k -= 1
            r_lo = u_sc_lo - k * ln2_hi
            r_hi = u_sc_hi - k * ln2_lo
        assert r_lo >= 0 and r_hi < 2 * scale
        if not is_upper:
            term = scale
            acc = scale
            for i in range(1, 50):
                term = (term * r_lo) // (i * scale)
                acc += term
                if term == 0:
                    break
            return (acc << k) >> frac_bits
        term = scale
        acc = scale
        for i in range(1, 50):
            term = ceil_div(term * r_hi, i * scale)
            acc += term
        # Geometric tail: r_hi / scale < 2, so for i = 50, r/(50) < 2/50 = 1/25
        tail = ceil_div(term * r_hi, 48 * scale)
        acc += tail
        return ceil_div(acc << k, scale)

    p_lo = _exp_single_bound(u_rp.lo, False)
    p_hi = _exp_single_bound(u_rp.hi, True)
    assert p_lo <= p_hi
    return p_lo, p_hi


def solve_linear_bareiss(a_rows: Sequence[Sequence[int]], b_vec: Sequence[int]) -> List[FractionPair]:
    """Exact fraction-free Bareiss Gaussian elimination over Z -> #150 FractionPair solutions
    (ZERO floats, ZERO gcd, 100% verified by exact back-substitution check)."""
    OP_RECEIPTS["bareiss_exact_ols_solves"] += 1
    n = len(b_vec)
    assert n > 0 and len(a_rows) == n
    mat: List[List[int]] = [list(a_rows[i]) + [b_vec[i]] for i in range(n)]
    prev_piv = 1
    for k in range(n):
        piv_row = -1
        for r in range(k, n):
            if mat[r][k] != 0:
                piv_row = r
                break
        if piv_row < 0:
            raise ValueError("Singular matrix in Bareiss solver.")
        if piv_row != k:
            mat[k], mat[piv_row] = mat[piv_row], mat[k]
        piv = mat[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n + 1):
                num = mat[i][j] * piv - mat[i][k] * mat[k][j]
                assert num % prev_piv == 0
                mat[i][j] = num // prev_piv
            mat[i][k] = 0
        prev_piv = piv

    # Exact back-substitution in FractionPair with common denominator = abs(det)
    det_val = mat[n - 1][n - 1]
    assert det_val != 0
    # Compute integer numerators x_num[i] such that x[i] = x_num[i] / det_val
    x_num: List[int] = [0] * n
    for i in range(n - 1, -1, -1):
        rhs = mat[i][n] * det_val
        for j in range(i + 1, n):
            rhs -= mat[i][j] * x_num[j]
        assert rhs % mat[i][i] == 0
        x_num[i] = rhs // mat[i][i]

    sol: List[FractionPair] = []
    for i in range(n):
        if det_val > 0:
            sol.append(FractionPair(x_num[i], det_val))
        else:
            sol.append(FractionPair(-x_num[i], -det_val))

    # Verify exact matrix-vector residual == 0 across all rows
    for i in range(n):
        lhs_num = 0
        for j in range(n):
            lhs_num += a_rows[i][j] * sol[j].u
        assert lhs_num == b_vec[i] * sol[0].v
    return sol


def exact_mean_std_t_fp(vals: Sequence[FractionPair], scale: int = FP_SCALE_12) -> Dict[str, Any]:
    """Exact #150 mean, sample std (ddof=1), and paired t-stat from quantized FractionPairs."""
    n = len(vals)
    assert n >= 2
    q_vals = [fp_round_int_scaled(v, scale) for v in vals]
    s1 = sum(q_vals)
    mean_fp = FractionPair(s1, n * scale)
    # sum (x_i - mean)^2 = sum x_i^2 - (sum x_i)^2 / n
    s2 = sum(v * v for v in q_vals)
    ss_num = n * s2 - s1 * s1
    assert ss_num >= 0
    var_fp = FractionPair(ss_num, n * (n - 1) * scale * scale)
    std_fp = fp_sqrt_scaled(var_fp, scale)
    # t = mean / (std / sqrt(n)) -> sign(mean) * sqrt(mean^2 * n / var)
    if ss_num == 0:
        t_fp = FP_ZERO
    else:
        t_sq_fp = FractionPair(s1 * s1 * (n - 1), ss_num)
        t_abs = fp_sqrt_scaled(t_sq_fp, scale)
        t_fp = fp_neg(t_abs) if s1 < 0 else t_abs
    pos_cnt = sum(1 for v in vals if v.u > 0)
    return {
        "n": n,
        "positive_count": pos_cnt,
        "mean_fp": mean_fp,
        "std_fp": std_fp,
        "t_fp": t_fp,
        "mean_dec": fp_fmt(mean_fp, 6, signed=True),
        "mean_9dec": fp_fmt(mean_fp, 9, signed=True),
        "std_dec": fp_fmt(std_fp, 6),
        "t_stat_dec": fp_fmt(t_fp, 2, signed=True),
        "t_stat_6dec": fp_fmt(t_fp, 6, signed=True),
    }


def exact_pearson_r_fp(xs: Sequence[FractionPair], ys: Sequence[FractionPair], scale: int = FP_SCALE_9) -> FractionPair:
    """Exact #150 Pearson correlation r(xs, ys) via integer sums & isqrt (ZERO float)."""
    n = len(xs)
    assert n == len(ys) and n >= 3
    qx = [fp_round_int_scaled(x, scale) for x in xs]
    qy = [fp_round_int_scaled(y, scale) for y in ys]
    sx = sum(qx)
    sy = sum(qy)
    sxx = sum(x * x for x in qx)
    syy = sum(y * y for y in qy)
    sxy = sum(x * y for x, y in zip(qx, qy))
    num = n * sxy - sx * sy
    dx = n * sxx - sx * sx
    dy = n * syy - sy * sy
    if dx <= 0 or dy <= 0:
        return FP_ZERO
    den_sq = dx * dy
    r_sq_fp = FractionPair(num * num, den_sq)
    r_abs = fp_sqrt_scaled(r_sq_fp, FP_SCALE_12)
    return fp_neg(r_abs) if num < 0 else r_abs


def exact_ols_2d_slope_fp(xs: Sequence[FractionPair], ys: Sequence[FractionPair], scale: int = FP_SCALE_9) -> Tuple[FractionPair, FractionPair]:
    """Exact #150 2-parameter OLS y = slope * x + intercept via exact normal equations."""
    n = len(xs)
    assert n == len(ys) and n >= 2
    qx = [fp_round_int_scaled(x, scale) for x in xs]
    qy = [fp_round_int_scaled(y, scale) for y in ys]
    sx = sum(qx)
    sy = sum(qy)
    sxx = sum(x * x for x in qx)
    sxy = sum(x * y for x, y in zip(qx, qy))
    den = n * sxx - sx * sx
    assert den > 0
    slope = FractionPair(n * sxy - sx * sy, den)
    intercept = FractionPair(sy * sxx - sx * sxy, den * scale)
    return slope, intercept


# =============================================================================
# 2. Pure-Addition Prime Bank, Exact Guards (FLK/V21/W2W/G2), & Half 1 inv3D
# =============================================================================


def build_prime_bank_pure_addition(limit: int) -> List[int]:
    """Pure-addition RASTER prime bank up to `limit` (ZERO slice steps, ZERO flat factor tables)."""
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


def verify_full_prefix_prime_bank(
    prime_bank: Sequence[int], max_target: int, label: str = ""
) -> Dict[str, Any]:
    """FLK-GUARD-01 + V21-GUARD-01: Verify isqrt(max_target) <= prime_bank[-1] AND complete prefix."""
    OP_RECEIPTS["full_prefix_bank_checks"] += 1
    sq = math.isqrt(max_target)
    if len(prime_bank) == 0:
        return {"label": label, "accepted": False, "reason": "empty_prime_bank"}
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
    expected = build_prime_bank_pure_addition(pmax)
    bank_list = [int(p) for p in prime_bank]
    if bank_list != expected:
        missing = sorted(set(expected) - set(bank_list))
        extra = sorted(set(bank_list) - set(expected))
        return {
            "label": label,
            "max_target": int(max_target),
            "prime_bank_max": pmax,
            "missing_interior_primes": missing[:10],
            "spurious_non_primes": extra[:10],
            "accepted": False,
            "reason": "interior_prime_omitted" if missing else "spurious_composite_in_bank",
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
    n: int, prime_bank: Sequence[int], anchor_a: int = 210
) -> Dict[str, Any]:
    """Full #010/#013 + #024-#029 Exact 14-Species decode of a single integer n >= 2."""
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


def eval_triangular_geode(d: int, r: int) -> int:
    """G1 Universal Triangular Geode G_d(r) for d >= 2, r >= 0."""
    OP_RECEIPTS["geode_g1_g3_polynomial_evals"] += 1
    td = d * (d + 1) // 2
    td_m1 = (d - 1) * d // 2
    acc = 0
    for k in range(d - 1):
        term = td * math.comb(r, k)
        acc += term if (k & 1) == 0 else -term
    t_dm1 = (td - 1) * math.comb(r, d - 1)
    acc += t_dm1 if ((d - 1) & 1) == 0 else -t_dm1
    t_d = td_m1 * math.comb(r, d)
    acc += t_d if (d & 1) == 0 else -t_d
    return acc


def eval_bonferroni_base(d: int, r: int) -> int:
    """G2 Exact Closed-Form Bonferroni Base G_{d,bonf}(r) = sum_{k=0}^d (-1)^k C(r, k)."""
    OP_RECEIPTS["geode_g1_g3_polynomial_evals"] += 1
    if r == 0:
        return 1
    c = math.comb(r - 1, d)
    return -c if (d & 1) == 1 else c


def eval_p3_2d_opt(a: int, b: int) -> int:
    R = a + b
    return ((4 - R) * ((1 - R) * (5 - R) + 2 * a * b)) // 2


def eval_p5_2d_diag_m2(a: int, b: int) -> int:
    R = a + b
    return 9 * eval_bonferroni_base(5, R) + math.comb(a, 2) * math.comb(b, 2) * (R - 5)


def eval_p7_2d_diag_m3(a: int, b: int) -> int:
    R = a + b
    return 16 * eval_bonferroni_base(7, R) + math.comb(a, 3) * math.comb(b, 3) * (R - 7)


def eval_shift_lift_geode(m: int, d: int, r: int) -> int:
    """G3 Universal Binomial Shift-Lift G_{m,d}(r) = C(r, m) * G_{0, d-m}(r - m)."""
    if r < m:
        return 0
    return math.comb(r, m) * eval_triangular_geode(d - m, r - m)


def run_all_hard_guards(prime_bank: Sequence[int]) -> Dict[str, Any]:
    """Run FLK/V21-GUARD-01, FLK/V21-GUARD-02, W2W-GUARD-01, G2 G_{5,bonf} Safety Guard,
    and Half 1 inv3D Lemniscate + 24-M5 4-Quad/8-Octant checks."""
    # 1. FLK/V21-GUARD-01
    neg_short = verify_full_prefix_prime_bank([2, 3, 5], 49, "neg_ctrl_short_2_3_5_at_49")
    assert neg_short["accepted"] is False
    neg_gap = verify_full_prefix_prime_bank([2, 3, 5, 11], 49, "neg_ctrl_omitted_7_at_49")
    assert neg_gap["accepted"] is False and 7 in neg_gap["missing_interior_primes"]
    pos_49 = verify_full_prefix_prime_bank([2, 3, 5, 7], 49, "pos_ctrl_complete_2_3_5_7_at_49")
    assert pos_49["accepted"] is True
    cls_49 = classify_single_integer_full(49, [2, 3, 5, 7], anchor_a=30)
    assert cls_49["species_14"] == "SQ_A" and cls_49["factors"] == [[7, 2]]
    main_bank_check = verify_full_prefix_prime_bank(prime_bank, 2000000000, "working_bank_50k_horizon")
    assert main_bank_check["accepted"] is True

    # 2. FLK/V21-GUARD-02 (Zero-gcd rad(W) | A)
    def check_rad(w_val: int, a_val: int) -> Dict[str, Any]:
        OP_RECEIPTS["radical_exactness_checks"] += 1
        w_primes = [p for p, _ in factorize_exact_square_cutoff(w_val, prime_bank)]
        rad_w = 1
        for p in w_primes:
            rad_w *= p
        divides = b_pulse_z(a_val, rad_w) == 1
        missing = [p for p in w_primes if b_pulse_z(a_val, p) == 0]
        assert divides == (len(missing) == 0)
        return {
            "W": w_val,
            "A": a_val,
            "w_primes": w_primes,
            "rad_W": rad_w,
            "rad_W_divides_A": divides,
            "missing_primes": missing,
        }

    pos_rad_pairs = [
        (6, 30),
        (30, 210),
        (30, 720),
        (210, 30030),
        (30030, 510510),
        (510510, 9699690),
    ]
    rad_pos_rows = [check_rad(w_v, a_v) for w_v, a_v in pos_rad_pairs]
    assert all(r["rad_W_divides_A"] for r in rad_pos_rows)
    rad_neg = check_rad(210, 120)
    assert rad_neg["rad_W_divides_A"] is False and rad_neg["missing_primes"] == [7]
    w133 = classify_single_integer_full(133, prime_bank, anchor_a=120)
    assert w133["factors"] == [[7, 1], [19, 1]] and w133["wave_shear_013"]["t_wave"] == 1
    assert w133["wave_shear_013"]["r_slot"] == 13
    assert is_coprime_by_prime_factors(13, (2, 3, 5, 7)) is True
    assert is_coprime_by_prime_factors(133, (2, 3, 5, 7)) is False

    # 3. W2W-GUARD-01 (Wave 0 = Prefix)
    w2w_rows: List[Dict[str, Any]] = []
    for A in (6, 30, 210, 720):
        w2_0 = sum(1 for x in range(2 * A, 3 * A) if (2 * x) // A == 3)
        w2_1 = sum(1 for x in range(2 * A + 1, 3 * A + 1) if (2 * x - 1) // A == 3)
        leak = sum(1 for x in range(A + 1, 2 * A + 1) if (2 * x - 1) // A + 1 == 3)
        assert w2_0 == 0 and w2_1 == 0 and leak == A // 2
        OP_RECEIPTS["w2w_wave0_prefix_checks"] += 3
        w2w_rows.append({
            "A": A,
            "wave0_0idx_w2_to_w3_hits": w2_0,
            "wave0_1idx_w2_to_w3_hits": w2_1,
            "neg_ctrl_1based_leak": leak,
            "neg_ctrl_1based_leak_pct": fp_pct_fmt(FractionPair(leak, A), 2),
        })

    # 4. G2 G_{5,bonf} Safety Guard + Exhaustive [0..12]^2 Non-Positivity + Real Twin Tile Check
    g5_tri_at_6 = eval_triangular_geode(5, 6)
    g5_bonf_at_6 = eval_bonferroni_base(5, 6)
    diag_term_3_3 = math.comb(3, 2) * math.comb(3, 2) * (6 - 5)
    broken_p5_at_3_3 = 9 * g5_tri_at_6 + diag_term_3_3
    sound_p5_at_3_3 = 9 * g5_bonf_at_6 + diag_term_3_3
    assert g5_tri_at_6 == 0 and broken_p5_at_3_3 == 9 and broken_p5_at_3_3 > 0
    assert g5_bonf_at_6 == -1 and sound_p5_at_3_3 == 0
    OP_RECEIPTS["g2_g5_bonf_safety_checks"] += 2

    p3_viol = p5_viol = p7_viol = 0
    for a in range(13):
        for b in range(13):
            v3 = eval_p3_2d_opt(a, b)
            v5 = eval_p5_2d_diag_m2(a, b)
            v7 = eval_p7_2d_diag_m3(a, b)
            if a == 0 and b == 0:
                assert v3 == 10 and v5 == 9 and v7 == 16
            else:
                if v3 > 0:
                    p3_viol += 1
                if v5 > 0:
                    p5_viol += 1
                if v7 > 0:
                    p7_viol += 1
            OP_RECEIPTS["g2_g5_bonf_safety_checks"] += 1
    assert p3_viol == 0 and p5_viol == 0 and p7_viol == 0

    # Real twin-pair tile check on [17, 100000) coprime to 13# (Square Cutoff q <= isqrt(100002))
    twin_lim = 100000
    sq_tw = math.isqrt(twin_lim + 2)
    strikes = bytearray(twin_lim + 3)
    tail_p = [p for p in prime_bank if 13 < p <= sq_tw]
    for q in tail_p:
        m = q * q
        while m <= twin_lim + 2:
            if strikes[m] < 250:
                strikes[m] += 1
            m += q
    head13 = (2, 3, 5, 7, 11, 13)
    tw_exact = 0
    tw_cand = 0
    sum_p3 = sum_p5 = sum_p7 = 0
    for n in range(17, twin_lim, 2):
        if is_coprime_by_prime_factors(n, head13) and is_coprime_by_prime_factors(n + 2, head13):
            tw_cand += 1
            a_cnt = strikes[n]
            b_cnt = strikes[n + 2]
            if a_cnt == 0 and b_cnt == 0:
                tw_exact += 1
            sum_p3 += eval_p3_2d_opt(a_cnt, b_cnt)
            sum_p5 += eval_p5_2d_diag_m2(a_cnt, b_cnt)
            sum_p7 += eval_p7_2d_diag_m3(a_cnt, b_cnt)
    tw_lb_p3 = ceil_div(sum_p3, 10)
    tw_lb_p5 = ceil_div(sum_p5, 9)
    tw_lb_p7 = ceil_div(sum_p7, 16)
    assert tw_lb_p3 <= tw_exact and tw_lb_p5 <= tw_exact and tw_lb_p7 <= tw_exact

    # 5. Half 1 pure-rational inv3D Lemniscate + 24-M5 4-Quad/8-Octant checks
    def verify_inv3d_24m5(x: int, j: int, q: int, anchor_a: int, r_sq: int, expect_prime: bool) -> Dict[str, Any]:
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
        assert in_outer_lobe == (not expect_prime)
        OP_RECEIPTS["lemniscate_inv3D_points"] += 1

        for val in (j, q):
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
        OP_RECEIPTS["four_quadrant_8octant_checks"] += 2
        return {
            "x": x,
            "j": j,
            "q": q,
            "anchor_a": anchor_a,
            "in_outer_lobe": in_outer_lobe,
            "expect_prime": expect_prime,
            "j_over_q_dec": fp_fmt(FractionPair(j, q), 6),
        }

    inv3d_cases = [
        (49, 7, 7, 30, 60, False),
        (133, 7, 19, 120, 60, False),
        (143, 11, 13, 210, 60, False),
        (4652353, 1, 4652353, 30030, 60, True),
        (4652355, 3, 1550785, 30030, 60, False),
        (20831323, 1, 20831323, 30030, 60, True),
        (20831325, 3, 6943775, 30030, 60, False),
        (436273009, 1, 436273009, 510510, 60, True),
    ]
    inv3d_rows = [verify_inv3d_24m5(*args) for args in inv3d_cases]

    return {
        "flk_v21_guard_01": {
            "neg_short_2_3_5_rejected": not neg_short["accepted"],
            "neg_omitted_7_rejected": not neg_gap["accepted"],
            "pos_2_3_5_7_accepted": pos_49["accepted"],
            "pos_49_species": cls_49["species_14"],
            "pos_49_full_witness": cls_49,
            "working_bank_check": main_bank_check,
            "passed": True,
        },
        "flk_v21_guard_02": {
            "positive_pairs": rad_pos_rows,
            "all_positive_passed": True,
            "neg_W210_A120_rejected": not rad_neg["rad_W_divides_A"],
            "neg_detail": rad_neg,
            "neg_witness_133": w133,
            "passed": True,
        },
        "w2w_guard_01": {
            "anchors": w2w_rows,
            "wave0_equals_prefix_verified": True,
            "passed": True,
        },
        "g2_g5_bonf_safety_guard": {
            "test_point": [3, 3],
            "R_sum": 6,
            "triangular_G5_at_6": g5_tri_at_6,
            "broken_naive_P5_at_3_3": broken_p5_at_3_3,
            "naive_breaks_nonpositivity": broken_p5_at_3_3 > 0,
            "bonferroni_G5_bonf_at_6": g5_bonf_at_6,
            "sound_P5_2D_diag_m2_at_3_3": sound_p5_at_3_3,
            "grid_0_to_12_sq_pairs_verified": 168,
            "p3_2d_violations": p3_viol,
            "p5_2d_violations": p5_viol,
            "p7_2d_violations": p7_viol,
            "twin_tile_100k_13p_check": {
                "candidates": tw_cand,
                "exact_twins": tw_exact,
                "p3_2d_lb": tw_lb_p3,
                "p5_2d_lb": tw_lb_p5,
                "p7_2d_lb": tw_lb_p7,
                "p5_2d_retention_pct": fp_pct_fmt(FractionPair(tw_lb_p5, tw_exact), 2),
                "p7_2d_retention_pct": fp_pct_fmt(FractionPair(tw_lb_p7, tw_exact), 2),
                "zero_violations": True,
            },
            "passed": True,
        },
        "half1_inv3D_and_24M5": {
            "points_verified": len(inv3d_rows),
            "witnesses": inv3d_rows,
            "passed": True,
        },
    }


# =============================================================================
# 3. Sub-R1A: Native Quotient-Ray Joint-Block c_k(a) + 19# M=128 + DT_PARITY_64
# =============================================================================


class HelpcTileCertOutC(ctypes.Structure):
    _fields_ = [
        ("total_rough", ctypes.c_uint64),
        ("exact_primes_in_range", ctypes.c_uint64),
        ("g3_lb", ctypes.c_int64),
        ("g5_lb", ctypes.c_int64),
        ("g6_ub", ctypes.c_int64),
        ("g7_lb", ctypes.c_int64),
        ("g_m1_d6_lb", ctypes.c_int64),
        ("exact_1strike_slots", ctypes.c_uint64),
        ("g_m2_d7_lb", ctypes.c_int64),
        ("exact_2strike_slots", ctypes.c_uint64),
        ("tail_events", ctypes.c_uint64),
        ("full_tiles", ctypes.c_uint64),
        ("certificate_intervals", ctypes.c_uint64),
        ("max_certified_width", ctypes.c_uint64),
        ("nibble_bytes_per_wave", ctypes.c_uint64),
        ("violations", ctypes.c_uint64),
    ]


def load_rust_geode_lib_readonly(so_path: Path) -> ctypes.CDLL:
    assert so_path.is_file(), f"Missing Rust library: {so_path}"
    lib = ctypes.CDLL(str(so_path))
    lib.rust_helpc_nibble_geode_tile_bound.argtypes = [
        ctypes.c_uint64,
        ctypes.c_uint64,
        ctypes.c_uint64,
        ctypes.c_uint64,
        ctypes.c_uint64,
        ctypes.POINTER(ctypes.c_uint64),
        ctypes.POINTER(HelpcTileCertOutC),
    ]
    lib.rust_helpc_nibble_geode_tile_bound.restype = ctypes.c_uint32

    lib.rust_quotient_ray_ck_floor.argtypes = [
        ctypes.c_uint64,
        ctypes.c_uint64,
        ctypes.c_uint32,
        ctypes.c_uint64,
        ctypes.POINTER(ctypes.c_uint64),
    ]
    lib.rust_quotient_ray_ck_floor.restype = ctypes.c_uint32
    return lib


def parse_allgaps_sql(sql_path: Path) -> Dict[str, Any]:
    """Pure string parser for allgaps.sql (ZERO csv, ZERO float)."""
    prefix = "INSERT INTO gaps VALUES("
    suffix = ");"
    total_inserts = 0
    first_even: Dict[int, Tuple[int, int]] = {}  # g -> (p1, ismax)
    first_all: Dict[int, Tuple[int, int]] = {}
    strict_records_50: Dict[int, int] = {}
    g1586_upper_witness_str = ""
    for line in sql_path.read_text(encoding="utf-8").splitlines():
        if not (line.startswith(prefix) and line.endswith(suffix)):
            continue
        total_inserts += 1
        body = line[len(prefix) : -len(suffix)]
        parts = body.split(",")
        if len(parts) != 10:
            continue
        g = int(parts[0])
        ismax = int(parts[1])
        isfirst = parts[3].strip("'")
        p1_raw = parts[9].strip("'")
        if g == 1586:
            g1586_upper_witness_str = p1_raw
        if isfirst == "F":
            assert p1_raw.isdigit()
            p1 = int(p1_raw)
            first_all[g] = (p1, ismax)
            if g >= 2 and (g & 1) == 0:
                first_even[g] = (p1, ismax)
            if ismax == 1 and g <= 540:
                strict_records_50[g] = p1
    assert len(first_even) == 820
    assert len(first_all) == 821 and 1 in first_all and first_all[1][0] == 2
    assert len(strict_records_50) == 50
    assert max(first_even.keys()) == 1854
    assert g1586_upper_witness_str == "808129786082486355062717"
    return {
        "total_sql_gap_rows": total_inserts,
        "proven_first_all_count": len(first_all),
        "proven_first_even_count": len(first_even),
        "strict_records_50_count": len(strict_records_50),
        "max_proven_first_g": max(first_even.keys()),
        "g1586_upper_witness_str": g1586_upper_witness_str,
        "first_even": first_even,
        "first_all": first_all,
        "strict_records_50": strict_records_50,
    }


def run_sub_r1a(
    lib: ctypes.CDLL, sql_data: Dict[str, Any], forecast: Dict[str, Any]
) -> Dict[str, Any]:
    """Sub-R1A: CK_PARITY_10 + 19# M=16 + 19# M=128 k<=32 + DT_PARITY_64 + HELPc 13# 1M."""
    plan = forecast["sub_r1a_plan"]
    first_even: Dict[int, Tuple[int, int]] = sql_data["first_even"]
    first_all: Dict[int, Tuple[int, int]] = sql_data["first_all"]
    strict_50: Dict[int, int] = sql_data["strict_records_50"]

    stretch_ref = json.loads(STRETCH_JSON_PATH.read_text(encoding="utf-8"))
    prior_max_50: Dict[int, int] = {
        int(r["g"]): int(r["prior_max"]) for r in stretch_ref["strict_records"]
    }
    stretch_k32_50: Dict[int, int] = {
        int(r["g"]): int(r["joined"][-1]) for r in stretch_ref["strict_records"]
    }
    assert set(prior_max_50.keys()) == set(strict_50.keys())

    # 1. All 10/10 CK_PARITY_10 v21.5 landmarks
    ck_10_rows: List[Dict[str, Any]] = []
    floors_540 = (ctypes.c_uint64 * 541)()
    all_10_exact = True
    for p_max, m_waves, k_blk, g_chk, exp_val in plan["ck_parity_10_landmarks"]:
        ok = lib.rust_quotient_ray_ck_floor(p_max, m_waves, k_blk, 540, floors_540)
        OP_RECEIPTS["rust_ck_floor_calls"] += 1
        got = int(floors_540[g_chk])
        match = (ok == 1) and (got == exp_val)
        all_10_exact = all_10_exact and match
        ck_10_rows.append({
            "primorial_p": p_max,
            "waves_M": m_waves,
            "k_max": k_blk,
            "g": g_chk,
            "expected_v21_5": exp_val,
            "got": got,
            "match": match,
        })
    assert all_10_exact

    # 2. 19# M = 16 (k <= 32, max_g = 1854)
    floors_19_m16 = (ctypes.c_uint64 * 1855)()
    ok_m16 = lib.rust_quotient_ray_ck_floor(19, 16, 32, 1854, floors_19_m16)
    OP_RECEIPTS["rust_ck_floor_calls"] += 1
    assert ok_m16 == 1
    m16_g210 = int(floors_19_m16[210])
    m16_g540 = int(floors_19_m16[540])
    m16_g1586 = int(floors_19_m16[1586])
    assert m16_g210 == 20831323 and m16_g540 == 155195041 and m16_g1586 == 155195063
    m16_viol = sum(1 for g, (p1, _) in first_even.items() if int(floors_19_m16[g]) > p1)
    assert m16_viol == 0

    # 3. 19# M = 128 (k <= 32, max_g = 1854)
    floors_19_m128 = (ctypes.c_uint64 * 1855)()
    ok_m128 = lib.rust_quotient_ray_ck_floor(19, 128, 32, 1854, floors_19_m128)
    OP_RECEIPTS["rust_ck_floor_calls"] += 1
    assert ok_m128 == 1

    W19 = 9699690
    M128 = 128
    p540_128 = int(floors_19_m128[540])
    p1586_128 = int(floors_19_m128[1586])
    assert p540_128 == M128 * W19 + 1 and p540_128 == 1241560321
    assert p1586_128 == M128 * W19 + 23 and p1586_128 == 1241560343

    viol_even_820 = sum(1 for g, (p1, _) in first_even.items() if int(floors_19_m128[g]) > p1)
    viol_all_821 = sum(1 for g, (p1, _) in first_all.items() if int(floors_19_m128[g]) > p1)
    assert viol_even_820 == 0 and viol_all_821 == 0

    exact_even_820 = sum(1 for g, (p1, _) in first_even.items() if int(floors_19_m128[g]) == p1)
    strict_exact = sum(1 for g, p1 in strict_50.items() if int(floors_19_m128[g]) == p1)
    strict_improved = sum(1 for g, b in prior_max_50.items() if int(floors_19_m128[g]) > b)
    strict_tied = sum(1 for g, b in prior_max_50.items() if int(floors_19_m128[g]) == b)
    strict_regressed = sum(1 for g, b in prior_max_50.items() if int(floors_19_m128[g]) < b)
    stretch_50_exact_match = all(int(floors_19_m128[g]) == stretch_k32_50[g] for g in strict_50)

    assert strict_exact == 30 and exact_even_820 == 86
    assert strict_improved == 44 and strict_tied == 6 and strict_regressed == 0
    assert stretch_50_exact_match is True
    assert int(floors_19_m128[154]) == 4652353
    assert int(floors_19_m128[210]) == 20831323
    assert int(floors_19_m128[282]) == 436273009

    # 4. HELPc 13# 1,000,000 G4 Nibble Parity + G1/G3 + D(T)
    floors_dt = (ctypes.c_uint64 * 601)()
    cert_1m = HelpcTileCertOutC()
    ok_1m = lib.rust_helpc_nibble_geode_tile_bound(1000000, 19, 64, 32, 600, floors_dt, ctypes.byref(cert_1m))
    OP_RECEIPTS["rust_helpc_dt_calls"] += 1
    assert ok_1m == 1 and int(cert_1m.violations) == 0
    assert int(cert_1m.nibble_bytes_per_wave) == 2880
    assert int(cert_1m.exact_primes_in_range) == 78492
    assert int(cert_1m.g7_lb) == 78492 and int(cert_1m.g6_ub) == 78492
    assert int(cert_1m.g_m1_d6_lb) == 93285 and int(cert_1m.exact_1strike_slots) == 93285
    assert int(cert_1m.g_m2_d7_lb) == 4260 and int(cert_1m.exact_2strike_slots) == 4260

    # 5. DT_PARITY_64 across 2^20, 2^24, 2^26 (z = 47, cell = 64, stride = 32)
    tiles_verif = json.loads(TILES_VERIF_JSON_PATH.read_text(encoding="utf-8"))
    dt_rows: List[Dict[str, Any]] = []
    dt_all_ok = True
    for spec in plan["dt_parity_64_horizons"]:
        H_val = int(spec["H"])
        z_val = int(spec["z"])
        cell_val = int(spec["cell"])
        stride_val = int(spec["stride"])
        cert = HelpcTileCertOutC()
        ok_dt = lib.rust_helpc_nibble_geode_tile_bound(
            H_val, z_val, cell_val, stride_val, 600, floors_dt, ctypes.byref(cert)
        )
        OP_RECEIPTS["rust_helpc_dt_calls"] += 1
        dt_sql_viol = sum(
            1 for g, (p1, _) in first_even.items() if g <= 600 and int(floors_dt[g]) > p1
        )
        ref_entry = tiles_verif["post_opening_censuses"][str(H_val)]
        ceil_match = int(cert.max_certified_width) == int(spec["expected_tile_ceiling"]) == int(ref_entry["tile_ceiling"])
        # exact_primes_in_range counts primes in (13, H]; adding 6 primes <= 13 matches verification.json!
        prime_cnt_match = (int(cert.exact_primes_in_range) + 6) == int(ref_entry["prime_count"])
        ok_row = (ok_dt == 1) and (int(cert.violations) == 0) and (dt_sql_viol == 0) and ceil_match and prime_cnt_match
        if H_val == 67108864:
            ok_row = (
                ok_row
                and int(floors_dt[540]) == 67108325
                and int(cert.tail_events) == 6880852
                and int(cert.certificate_intervals) == 5402142
            )
        dt_all_ok = dt_all_ok and ok_row
        dt_rows.append({
            "horizon_H": H_val,
            "head_z": z_val,
            "cell": cell_val,
            "stride": stride_val,
            "nibble_bytes_per_wave": int(cert.nibble_bytes_per_wave),
            "exact_primes_gt13": int(cert.exact_primes_in_range),
            "exact_primes_all_matched_v21_5": prime_cnt_match,
            "g3_lb": int(cert.g3_lb),
            "g5_lb": int(cert.g5_lb),
            "g6_ub": int(cert.g6_ub),
            "g7_lb": int(cert.g7_lb),
            "g_m1_d6_lb": int(cert.g_m1_d6_lb),
            "exact_1strike_slots": int(cert.exact_1strike_slots),
            "g_m2_d7_lb": int(cert.g_m2_d7_lb),
            "exact_2strike_slots": int(cert.exact_2strike_slots),
            "tail_events": int(cert.tail_events),
            "full_tiles": int(cert.full_tiles),
            "certificate_intervals": int(cert.certificate_intervals),
            "tile_ceiling": int(cert.max_certified_width),
            "expected_tile_ceiling": int(spec["expected_tile_ceiling"]),
            "floor_P_540": int(floors_dt[540]),
            "geode_violations": int(cert.violations),
            "sql_floor_violations_g_le_600": dt_sql_viol,
            "row_passed": ok_row,
        })
    assert dt_all_ok

    return {
        "sql_catalogue_verification": {
            "total_sql_gap_rows": sql_data["total_sql_gap_rows"],
            "proven_first_all_count": sql_data["proven_first_all_count"],
            "proven_first_even_count": sql_data["proven_first_even_count"],
            "strict_records_50_count": sql_data["strict_records_50_count"],
            "max_proven_first_g": sql_data["max_proven_first_g"],
            "g1586_upper_witness_str": sql_data["g1586_upper_witness_str"],
        },
        "ck_parity_10_landmarks": {
            "all_10_exact": all_10_exact,
            "rows": ck_10_rows,
        },
        "wheel_19p_m16_k32": {
            "W": W19,
            "M": 16,
            "k_max": 32,
            "floor_g_210": m16_g210,
            "floor_g_540": m16_g540,
            "floor_g_1586": m16_g1586,
            "violations_820": m16_viol,
            "exact_landmarks_matched": True,
        },
        "wheel_19p_m128_k32": {
            "W": W19,
            "M": M128,
            "k_max": 32,
            "r_star_540": 1,
            "r_star_1586": 23,
            "floor_g_154": int(floors_19_m128[154]),
            "floor_g_210": int(floors_19_m128[210]),
            "floor_g_282": int(floors_19_m128[282]),
            "floor_g_540": p540_128,
            "floor_g_1586": p1586_128,
            "plateau_540_exact": p540_128 == M128 * W19 + 1,
            "plateau_1586_exact": p1586_128 == M128 * W19 + 23,
            "violations_even_820": viol_even_820,
            "violations_all_821": viol_all_821,
            "strict_records_improved_over_prior": strict_improved,
            "strict_records_tied_with_prior": strict_tied,
            "strict_records_regressed": strict_regressed,
            "strict_records_exact_hits": strict_exact,
            "all_820_exact_hits": exact_even_820,
            "stretch_json_50_records_exact_match": stretch_50_exact_match,
        },
        "helpc_13p_1m_geode_parity": {
            "H": 1000000,
            "z": 19,
            "nibble_bytes_per_wave": int(cert_1m.nibble_bytes_per_wave),
            "cache_lines_64b": int(cert_1m.nibble_bytes_per_wave) // 64,
            "total_rough": int(cert_1m.total_rough),
            "exact_primes_gt13": int(cert_1m.exact_primes_in_range),
            "g3_lb": int(cert_1m.g3_lb),
            "g5_lb": int(cert_1m.g5_lb),
            "g6_ub": int(cert_1m.g6_ub),
            "g7_lb": int(cert_1m.g7_lb),
            "g_m1_d6_lb": int(cert_1m.g_m1_d6_lb),
            "exact_1strike_slots": int(cert_1m.exact_1strike_slots),
            "g_m2_d7_lb": int(cert_1m.g_m2_d7_lb),
            "exact_2strike_slots": int(cert_1m.exact_2strike_slots),
            "tail_events": int(cert_1m.tail_events),
            "certificate_intervals": int(cert_1m.certificate_intervals),
            "violations": int(cert_1m.violations),
        },
        "dt_parity_64_horizons": {
            "all_horizons_exact": dt_all_ok,
            "rows": dt_rows,
        },
    }


# =============================================================================
# 4. Sub-R1B: Symbolic / Moment-Only Geode D(T) + Faulhaber/Delta^d + GAP-GUARD
# =============================================================================


def _compute_tile_bound_from_debits(
    H: int, rough: bytearray, tile_debits: Sequence[int], cell: int, stride: int, max_g: int
) -> Tuple[int, int, List[int]]:
    """Pure-integer tile_bound pigeonhole certificate engine from arbitrary sound D_ub(T)."""
    inf = H + 1
    end_at = [inf] * (H + 1)
    certs = 0
    tile_idx = 0
    left = 0
    while left + cell - 1 <= H:
        cap = int(tile_debits[tile_idx])
        tile_idx += 1
        slots = [n for n in range(left, left + cell) if rough[n] != 0]
        ns = len(slots)
        if cap < ns:
            lim_i = ns - cap
            for i in range(lim_i):
                s0 = slots[i]
                s1 = slots[i + cap]
                if s1 < end_at[s0]:
                    end_at[s0] = s1
                certs += 1
        left += stride

    earliest = [inf] * (max_g + 1)
    upper = inf
    max_width = 0
    for p in range(H, 1, -1):
        if rough[p] != 0:
            dist = (upper if upper < H else H) - p
            if dist > max_width:
                max_width = dist
            g_hi = max_g if max_g < dist else dist
            g = 2
            while g <= g_hi:
                if rough[p + g] != 0:
                    earliest[g] = p
                g += 2
            if p == 2 and max_g >= 1 and dist >= 1:
                earliest[1] = 2
        if end_at[p] < upper:
            upper = end_at[p]

    floors = [0] * (max_g + 1)
    for g in range(1, max_g + 1):
        if g == 1 or (g & 1) == 0:
            sb = H - g + 1
            floors[g] = earliest[g] if earliest[g] < sb else sb
    return max_width, certs, floors


def run_sub_r1b(
    prime_bank: Sequence[int], sql_data: Dict[str, Any], forecast: Dict[str, Any]
) -> Dict[str, Any]:
    """Sub-R1B: (a) Exact-Moment G1 Geode D_{L_3}/D_{L_5}/D_{L_7} + U_4/U_6 Sign-Duality across
    anchored 13# waves & 64-wide tiles; (b) Zero-Sieve Sublinear phi_prefix Sliver D_{L_3} vs
    Pure CRT-Main+Remainder D_crt + Faulhaber/Delta^d + GAP-GUARD-01/02."""
    plan = forecast["sub_r1b_plan"]
    first_even: Dict[int, Tuple[int, int]] = sql_data["first_even"]

    # Precompute G_d(r) lookup tables for r in 0..16
    g_lut = {
        d: np.array([eval_triangular_geode(d, r) for r in range(17)], dtype=np.int64)
        for d in (3, 4, 5, 6, 7)
    }

    # -------------------------------------------------------------------------
    # Part (a1): Anchored 13# = 30,030 Full Waves t = 1..33 (exact R(T) = 5,760/wave)
    # -------------------------------------------------------------------------
    W13 = 30030
    head13 = (2, 3, 5, 7, 11, 13)
    w13_unit_mask = np.ones(W13, dtype=np.uint8)
    for p in head13:
        m = 0
        while m < W13:
            w13_unit_mask[m] = 0
            m += p
    phi13 = int(np.sum(w13_unit_mask))
    assert phi13 == 5760
    # Precompute single-wave prefix table phi_prefix[r] = #units in [0, r) for O(1) anchored slivers!
    phi_prefix = [0] * (W13 + 1)
    acc_p = 0
    for r in range(W13):
        acc_p += int(w13_unit_mask[r])
        phi_prefix[r + 1] = acc_p
    assert phi_prefix[W13] == 5760

    def exact_anchored_13p_units(lo_inc: int, hi_exc: int) -> int:
        """O(1) DRIFT-12 phase-anchored count of 13#-units in [lo_inc, hi_exc)."""
        OP_RECEIPTS["zero_sieve_sliver_queries"] += 1
        if hi_exc <= lo_inc:
            return 0
        span = hi_exc - lo_inc
        q_per, rem = divmod(span, W13)
        r0 = lo_inc % W13
        if r0 + rem <= W13:
            sliv = phi_prefix[r0 + rem] - phi_prefix[r0]
        else:
            sliv = (phi13 - phi_prefix[r0]) + phi_prefix[r0 + rem - W13]
        return q_per * phi13 + sliv

    w_lo, w_hi = plan["anchored_13p_wave_range"]
    H_waves = (w_hi + 1) * W13
    sq_hw = math.isqrt(H_waves)
    tail_13 = [p for p in prime_bank if 13 < p <= sq_hw]

    # Pure-addition distinct-tail-prime strike count r(n) on [0, H_waves)
    r_cnt_arr = np.zeros(H_waves, dtype=np.uint8)
    for q in tail_13:
        m = q * q
        while m < H_waves:
            if r_cnt_arr[m] < 16:
                r_cnt_arr[m] += 1
            m += q

    unit_offsets = np.nonzero(w13_unit_mask)[0]
    wave_rows_sample: List[Dict[str, Any]] = []
    tot_c_exact = tot_m1 = tot_dl3 = tot_dl5 = tot_dl7 = 0
    tot_clb_u4 = tot_clb_u6 = 0
    wave_sound_viol = 0
    u4_below_exact_waves = 0
    u6_below_exact_waves = 0
    dl3_by_wave: Dict[int, int] = {}

    for t in range(w_lo, w_hi + 1):
        base = t * W13
        rc = r_cnt_arr[base + unit_offsets]
        R_t = phi13
        k_exact = int(np.sum(rc == 0))
        c_exact = R_t - k_exact
        m1 = int(np.sum(rc))
        l3 = ceil_div(int(np.sum(g_lut[3][rc])), 6)
        l5 = ceil_div(int(np.sum(g_lut[5][rc])), 15)
        l7 = ceil_div(int(np.sum(g_lut[7][rc])), 28)
        u4 = int(np.sum(g_lut[4][rc])) // 10
        u6 = int(np.sum(g_lut[6][rc])) // 21

        d_l3 = R_t - l3
        d_l5 = R_t - l5
        d_l7 = R_t - l7
        c_lb_u4 = R_t - u4
        c_lb_u6 = R_t - u6
        dl3_by_wave[t] = d_l3

        if d_l3 < c_exact or d_l5 < c_exact or d_l7 < c_exact or m1 < c_exact:
            wave_sound_viol += 1
        assert c_lb_u4 <= c_exact and c_lb_u6 <= c_exact
        if c_lb_u4 < c_exact:
            u4_below_exact_waves += 1
        if c_lb_u6 < c_exact:
            u6_below_exact_waves += 1

        tot_c_exact += c_exact
        tot_m1 += m1
        tot_dl3 += d_l3
        tot_dl5 += d_l5
        tot_dl7 += d_l7
        tot_clb_u4 += c_lb_u4
        tot_clb_u6 += c_lb_u6

        if t in (1, 5, 10, 20, 32):
            wave_rows_sample.append({
                "wave_t": t,
                "interval_lo": base,
                "interval_hi_exc": base + W13,
                "R_units": R_t,
                "K_exact_primes": k_exact,
                "C_exact_composites": c_exact,
                "M1_raw_strikes": m1,
                "D_L3_sound_ub": d_l3,
                "D_L5_sound_ub": d_l5,
                "D_L7_sound_ub": d_l7,
                "C_lb_U4_unsound_as_cap": c_lb_u4,
                "C_lb_U6_unsound_as_cap": c_lb_u6,
            })
    assert wave_sound_viol == 0

    # -------------------------------------------------------------------------
    # Part (a2): 64-Wide Tiles (H = 262,144, z = 47, cell = 64, stride = 32)
    # Comparing D_exact, D_raw (v21.5), D_{L_3}, D_{L_5}, D_{L_7}
    # -------------------------------------------------------------------------
    H_t64 = int(plan["tile64_comparison_horizon"])
    z_t64 = 47
    cell_64 = 64
    stride_32 = 32
    max_g_t64 = 200
    sq_t64 = math.isqrt(H_t64)

    rough_64 = bytearray(b"\x01") * (H_t64 + 1)
    rough_64[0] = 0
    rough_64[1] = 0
    head_p47 = [p for p in prime_bank if p <= z_t64]
    tail_p47 = [p for p in prime_bank if z_t64 < p <= sq_t64]
    for p in head_p47:
        m = p
        while m <= H_t64:
            rough_64[m] = 0
            m += p

    # Exact v21.5 proper-product debits per stride bin
    raw_bins = [0] * (H_t64 // stride_32 + 1)
    for q in tail_p47:
        k_lim = H_t64 // q
        for k in range(q, k_lim + 1):
            if rough_64[k] != 0:
                raw_bins[(q * k) // stride_32] += 1

    # Distinct tail-prime strike count r(n) for head-clear slots > 47
    r64 = np.zeros(H_t64 + 1, dtype=np.uint8)
    for q in tail_p47:
        m = q * q
        while m <= H_t64:
            if rough_64[m] != 0 and r64[m] < 16:
                r64[m] += 1
            m += q

    # Restore head primes <= 47 into rough_64 (matching tile_bound.cpp line 48)
    for p in head_p47:
        rough_64[p] = 1

    d_exact_list: List[int] = []
    d_raw_list: List[int] = []
    d_l3_list: List[int] = []
    d_l5_list: List[int] = []
    d_l7_list: List[int] = []
    t64_sound_viol = 0
    left = 0
    while left + cell_64 - 1 <= H_t64:
        b_idx = left // stride_32
        d_raw = raw_bins[b_idx] + raw_bins[b_idx + 1]
        # Head-clear slots in [left, left + 64)
        slots_tail = [n for n in range(left, left + cell_64) if rough_64[n] != 0 and n > z_t64]
        if slots_tail:
            rc_t = r64[slots_tail]
            rt_cnt = len(slots_tail)
            c_ex = int(np.sum(rc_t > 0))
            dl3 = rt_cnt - ceil_div(int(np.sum(g_lut[3][rc_t])), 6)
            dl5 = rt_cnt - ceil_div(int(np.sum(g_lut[5][rc_t])), 15)
            dl7 = rt_cnt - ceil_div(int(np.sum(g_lut[7][rc_t])), 28)
        else:
            c_ex = dl3 = dl5 = dl7 = 0
        if dl3 < c_ex or dl5 < c_ex or dl7 < c_ex or d_raw < c_ex:
            t64_sound_viol += 1
        d_exact_list.append(c_ex)
        d_raw_list.append(d_raw)
        d_l3_list.append(dl3)
        d_l5_list.append(dl5)
        d_l7_list.append(dl7)
        left += stride_32
    assert t64_sound_viol == 0

    t64_methods: Dict[str, Dict[str, Any]] = {}
    for m_name, d_vec in (
        ("D_exact_oracle", d_exact_list),
        ("D_raw_v21_5", d_raw_list),
        ("D_geode_L3", d_l3_list),
        ("D_geode_L5", d_l5_list),
        ("D_geode_L7", d_l7_list),
    ):
        mw, n_certs, fl = _compute_tile_bound_from_debits(
            H_t64, rough_64, d_vec, cell_64, stride_32, max_g_t64
        )
        sql_v = sum(1 for g, (p1, _) in first_even.items() if g <= max_g_t64 and fl[g] > p1)
        assert sql_v == 0
        sum_d = sum(d_vec)
        sum_ex = sum(d_exact_list)
        t64_methods[m_name] = {
            "total_debit_sum": sum_d,
            "tightness_ratio_over_exact": fp_fmt(FractionPair(sum_d, sum_ex), 6),
            "tile_ceiling_max_width": mw,
            "certificate_intervals": n_certs,
            "floor_g_114": fl[114],
            "floor_g_154": fl[154],
            "floor_g_200": fl[200],
            "sql_floor_violations": sql_v,
        }

    # -------------------------------------------------------------------------
    # Part (b1): Zero-Sieve Sublinear Exact-Sliver Moments D_{L_3} on 13# Waves
    # -------------------------------------------------------------------------
    def zero_sieve_moments_d3(lo_inc: int, hi_exc: int) -> Dict[str, Any]:
        """Compute EXACT M_0, M_1, M_2, M_3 on [lo_inc, hi_exc) for 13#-units using ONLY
        O(1) phi_prefix anchored slivers and Square Cutoff q <= isqrt(hi_exc - 1) (ZERO slot scan!)."""
        u_max = hi_exc - 1
        sq_u = math.isqrt(u_max)
        q_list = [p for p in prime_bank if 13 < p <= sq_u]
        m0 = exact_anchored_13p_units(lo_inc, hi_exc)
        m1 = m2 = m3 = 0
        ops_1 = ops_2 = ops_3 = 0
        imposs_2 = imposs_3 = 0
        nq = len(q_list)
        for i in range(nq):
            q1 = q_list[i]
            # Per-number Square Cutoff (matching Rust HELPc next_mult = q*q):
            # q1 strikes n in [lo_inc, hi_exc) iff q1 | n and n >= q1^2.
            lo1 = q1 * q1
            if lo1 < lo_inc:
                lo1 = lo_inc
            a1 = ceil_div(lo1, q1)
            b1 = ceil_div(hi_exc, q1)
            m1 += exact_anchored_13p_units(a1, b1)
            ops_1 += 1
            for j in range(i + 1, nq):
                q2 = q_list[j]
                p12 = q1 * q2
                if p12 > u_max:
                    imposs_2 += nq - j
                    break
                lo2 = q2 * q2
                if lo2 < lo_inc:
                    lo2 = lo_inc
                a2 = ceil_div(lo2, p12)
                b2 = ceil_div(hi_exc, p12)
                m2 += exact_anchored_13p_units(a2, b2)
                ops_2 += 1
                for k_idx in range(j + 1, nq):
                    q3 = q_list[k_idx]
                    p123 = p12 * q3
                    if p123 > u_max:
                        imposs_3 += nq - k_idx
                        break
                    lo3 = q3 * q3
                    if lo3 < lo_inc:
                        lo3 = lo_inc
                    a3 = ceil_div(lo3, p123)
                    b3 = ceil_div(hi_exc, p123)
                    m3 += exact_anchored_13p_units(a3, b3)
                    ops_3 += 1
        f3 = 6 * m0 - 6 * m1 + 5 * m2 - 3 * m3
        l3 = ceil_div(f3, 6)
        d_l3 = m0 - l3
        return {
            "lo": lo_inc,
            "hi_exc": hi_exc,
            "span": hi_exc - lo_inc,
            "M0": m0,
            "M1": m1,
            "M2": m2,
            "M3": m3,
            "L3_zero_sieve": l3,
            "D_L3_zero_sieve": d_l3,
            "divisor_ops_total": ops_1 + ops_2 + ops_3,
            "ops_by_degree": [ops_1, ops_2, ops_3],
            "impossible_products_pruned_G1": [imposs_2, imposs_3],
        }

    zs_wave_rows: List[Dict[str, Any]] = []
    zs_all_exact_parity = True
    for t in plan["zero_sieve_sliver_waves_13p"]:
        rec_zs = zero_sieve_moments_d3(t * W13, (t + 1) * W13)
        parity_ok = rec_zs["D_L3_zero_sieve"] == dl3_by_wave[t]
        zs_all_exact_parity = zs_all_exact_parity and parity_ok
        rec_zs["wave_t"] = t
        rec_zs["slot_enumerated_D_L3"] = dl3_by_wave[t]
        rec_zs["exact_parity_with_slot_scan"] = parity_ok
        zs_wave_rows.append(rec_zs)
    assert zs_all_exact_parity

    # Also verify full 1,000,000 range zero-sieve D_{L_3} vs HELPc Rust L3 = 77,782!
    zs_1m = zero_sieve_moments_d3(2, 1000001)
    # Note: in [2, 1000000], 13#-units include primes in (13, 1000000]; HELPc Rust L3 = 77,782
    assert zs_1m["L3_zero_sieve"] == 77782
    zs_1m["speedup_ops_vs_slots_dec"] = fp_fmt(FractionPair(1000000, zs_1m["divisor_ops_total"]), 2)
    zs_1m["matches_rust_helpc_L3_77782"] = True

    # -------------------------------------------------------------------------
    # Part (b2): Pure CRT-Main + Worst-Case Remainder & Honest GAP-GUARD-01 / 02
    # -------------------------------------------------------------------------
    # GAP-GUARD-01: 64-wide micro-tiles at z = 47 across H = 4096..1048576
    # Expected R(T) ~ 64 * prod_{p<=47} (1 - 1/p) ~ 9.69 slots per 64-wide tile
    rho47_num = rho47_den = 1
    for p in head_p47:
        rho47_num *= p - 1
        rho47_den *= p
    expected_R_tile64 = FractionPair(64 * rho47_num, rho47_den)
    guard01_rows: List[Dict[str, Any]] = []
    guard01_crossover_H = 0
    for H_g in plan["crt_microtile_gap_guard_01_horizons"]:
        sq_g = math.isqrt(H_g)
        tail_cnt = sum(1 for p in prime_bank if 47 < p <= sq_g)
        # Even at unit worst-case remainder |E_q| = 1 per prime q in (47, sqrt(H)], Err_1 = tail_cnt
        # vs expected R(T) ~ 9.69 slots: once tail_cnt >= 10, CRT-Main - Err_1 <= 0!
        err_exceeds_R = fp_ge(FractionPair(tail_cnt, 1), expected_R_tile64)
        if err_exceeds_R and guard01_crossover_H == 0:
            guard01_crossover_H = H_g
        guard01_rows.append({
            "horizon_H": H_g,
            "isqrt_H": sq_g,
            "tail_primes_in_47_to_sqrtH": tail_cnt,
            "expected_R_slots_per_64tile_dec": fp_fmt(expected_R_tile64, 4),
            "crt_unit_remainder_exceeds_tile_capacity": err_exceeds_R,
        })
    assert guard01_crossover_H == 16384

    # GAP-GUARD-02: Pure CRT-Main + Unit Remainder on anchored 13# macro-wave [960960, 990990)
    # Sweep prime cutoff Q_cut in [23..997] for d = 3 (F_3 = 6 M0 - 6 M1 + 5 M2 - 3 M3)
    # Main_k = phi(W) * sum_{|S|=k, P_S <= U} 1/P_S; worst-case unit remainder |E_S| <= 1 gives
    # Err_3 = 6*#S_1 + 5*#S_2 + 3*#S_3 (explicitly pruning impossible products P_S > U!).
    u_mac = 990990 - 1
    guard02_rows: List[Dict[str, Any]] = []
    guard02_crossover_q = 0
    for q_cut in plan["crt_macrowave_gap_guard_02_q_cuts"]:
        qs = [p for p in prime_bank if 13 < p <= q_cut]
        nq = len(qs)
        s1_fp = FP_ZERO
        s2_fp = FP_ZERO
        s3_fp = FP_ZERO
        c1 = c2 = c3 = 0
        for i in range(nq):
            q1 = qs[i]
            s1_fp = fp_add(s1_fp, fp_quantize_nearest(FractionPair(1, q1), FP_SCALE_12))
            c1 += 1
            for j in range(i + 1, nq):
                q2 = qs[j]
                p12 = q1 * q2
                if p12 > u_mac:
                    break
                s2_fp = fp_add(s2_fp, fp_quantize_nearest(FractionPair(1, p12), FP_SCALE_12))
                c2 += 1
                for k_idx in range(j + 1, nq):
                    q3 = qs[k_idx]
                    p123 = p12 * q3
                    if p123 > u_mac:
                        break
                    s3_fp = fp_add(s3_fp, fp_quantize_nearest(FractionPair(1, p123), FP_SCALE_12))
                    c3 += 1
        # F_3^main = phi13 * (6 - 6*s1 + 5*s2 - 3*s3)
        f3_main = fp_mul(
            FractionPair(phi13, 1),
            fp_sub(
                fp_add(
                    fp_sub(FractionPair(6, 1), fp_mul(FractionPair(6, 1), s1_fp)),
                    fp_mul(FractionPair(5, 1), s2_fp),
                ),
                fp_mul(FractionPair(3, 1), s3_fp),
            ),
        )
        err_3 = 6 * c1 + 5 * c2 + 3 * c3
        net_lb_f3 = fp_sub(f3_main, FractionPair(err_3, 1))
        nontrivial = net_lb_f3.u > 0
        if (not nontrivial) and guard02_crossover_q == 0:
            guard02_crossover_q = q_cut
        guard02_rows.append({
            "Q_cut": q_cut,
            "active_tuples_k1_k2_k3": [c1, c2, c3],
            "F3_main_dec": fp_fmt(f3_main, 2),
            "Err3_unit_remainder": err_3,
            "F3_net_lower_dec": fp_fmt(net_lb_f3, 2, signed=True),
            "nontrivial_prime_lower_bound": nontrivial,
        })
    assert guard02_crossover_q > 0

    # -------------------------------------------------------------------------
    # Part (b3): O(1) Faulhaber Closed Sums & Pure-Addition Delta^d Geode Sweep
    # -------------------------------------------------------------------------
    m_per = 33
    faul_0 = m_per
    faul_1 = m_per * (m_per - 1) // 2
    faul_2 = (m_per - 1) * m_per * (2 * m_per - 1) // 6
    faul_3 = faul_1 * faul_1
    assert faul_0 == sum(1 for _ in range(m_per))
    assert faul_1 == sum(j for j in range(m_per))
    assert faul_2 == sum(j * j for j in range(m_per))
    assert faul_3 == sum(j * j * j for j in range(m_per))
    OP_RECEIPTS["faulhaber_and_delta_d_checks"] += 4

    # Pure-addition forward-difference Delta^d sweep for G_3, G_5, G_6, G_7 over r = 0..15
    delta_sweep_ok = True
    for d in (3, 5, 6, 7):
        exact_vals = [eval_triangular_geode(d, r) for r in range(16)]
        # Seed initial forward difference column of length d + 1 from r = 0..d
        col = exact_vals[: d + 1]
        diffs = [col[0]]
        cur = col
        for _ in range(d):
            cur = [cur[i + 1] - cur[i] for i in range(len(cur) - 1)]
            diffs.append(cur[0])
        # Generate all 16 values purely via d additions per point!
        state = list(diffs)
        gen_vals: List[int] = []
        for _ in range(16):
            gen_vals.append(state[0])
            for k in range(d):
                state[k] += state[k + 1]
        if gen_vals != exact_vals:
            delta_sweep_ok = False
        OP_RECEIPTS["faulhaber_and_delta_d_checks"] += 16
    assert delta_sweep_ok

    return {
        "part_a_exact_moment_13p_waves": {
            "waves_evaluated": [w_lo, w_hi],
            "total_C_exact": tot_c_exact,
            "total_M1_raw": tot_m1,
            "total_D_L3_sound": tot_dl3,
            "total_D_L5_sound": tot_dl5,
            "total_D_L7_sound": tot_dl7,
            "total_C_lb_U4": tot_clb_u4,
            "total_C_lb_U6": tot_clb_u6,
            "tightness_M1_over_exact": fp_fmt(FractionPair(tot_m1, tot_c_exact), 6),
            "tightness_D_L3_over_exact": fp_fmt(FractionPair(tot_dl3, tot_c_exact), 6),
            "tightness_D_L5_over_exact": fp_fmt(FractionPair(tot_dl5, tot_c_exact), 6),
            "tightness_D_L7_over_exact": fp_fmt(FractionPair(tot_dl7, tot_c_exact), 6),
            "soundness_violations": wave_sound_viol,
            "sign_duality_proof_waves_where_R_minus_U4_below_C_exact": u4_below_exact_waves,
            "sign_duality_proof_waves_where_R_minus_U6_below_C_exact": u6_below_exact_waves,
            "sample_waves": wave_rows_sample,
        },
        "part_a_tile64_comparison_H262144": {
            "H": H_t64,
            "z": z_t64,
            "cell": cell_64,
            "stride": stride_32,
            "total_tiles": len(d_exact_list),
            "soundness_violations": t64_sound_viol,
            "methods": t64_methods,
        },
        "part_b_zero_sieve_sublinear_sliver_D_L3": {
            "all_5_sample_waves_exact_parity": zs_all_exact_parity,
            "sample_waves": zs_wave_rows,
            "full_1M_horizon_check": zs_1m,
        },
        "part_b_crt_moment_only_gap_guards": {
            "GAP_GUARD_01_microtile_64_crossover_H": guard01_crossover_H,
            "GAP_GUARD_01_detail": guard01_rows,
            "GAP_GUARD_02_macrowave_13p_d3_crossover_Q_cut": guard02_crossover_q,
            "GAP_GUARD_02_detail": guard02_rows,
        },
        "part_b_faulhaber_and_delta_d_verification": {
            "faulhaber_m33_sums_p0_to_p3": [faul_0, faul_1, faul_2, faul_3],
            "delta_d_pure_addition_sweep_exact": delta_sweep_ok,
        },
    }


# =============================================================================
# 5. Sub-R1C: Script 12 Zero-Float Dyadic Law + G7 Quartic g = 1,586 Inversion
# =============================================================================


def odd_prime_factors_pure(n: int) -> List[int]:
    """Distinct odd prime factors of n (pure integer, ZERO gcd)."""
    fs: List[int] = []
    while (n & 1) == 0:
        n >>= 1
    d = 3
    while d * d <= n:
        if n % d == 0:
            fs.append(d)
            while n % d == 0:
                n //= d
        d += 2
    if n > 1:
        fs.append(n)
    return fs


def exact_S_tilde_fp(g: int, prime_bank: Sequence[int]) -> FractionPair:
    """Exact lowest-terms singular series multiplier S_tilde(g) = prod_{p|g, p>2} (p-1)/(p-2)
    as #150 FractionPair, cancelling shared prime factors strictly via #016 pulses (ZERO gcd)."""
    odd_ps = odd_prime_factors_pure(g)
    num = 1
    den = 1
    max_p = 2
    for p in odd_ps:
        num *= p - 1
        den *= p - 2
        if p > max_p:
            max_p = p
    # Every prime factor of den = prod(p - 2) is <= max_p - 2
    for q in prime_bank:
        if q > max_p or q > den or q > num:
            break
        while b_pulse_z(num, q) != 0 and b_pulse_z(den, q) != 0:
            num //= q
            den //= q
    return FractionPair(num, den)


def exact_b2_int_pow2(n: int) -> FractionPair:
    """Exact pure-rational dyadic log b_2(n) = k + (n - 2^k) / 2^k with power-of-2 denominator."""
    assert n >= 1
    k = n.bit_length() - 1
    lo = 1 << k
    return FractionPair(k * lo + (n - lo), lo)


def exact_b2_fp_pow2(q: FractionPair) -> FractionPair:
    return fp_sub_pow2(exact_b2_int_pow2(q.u), exact_b2_int_pow2(q.v))


def exact_B1_dyadic_pow2(p1: int, s_fp: FractionPair) -> FractionPair:
    """Pure power-of-2 rational B_1(p_1, g) = b_2(p_1) - b_2(bitlen(p_1)) + (1/2)*b_2(S_tilde(g))."""
    OP_RECEIPTS["dyadic_b1_exact_evals"] += 1
    b_p1 = exact_b2_int_pow2(p1)
    b_bl = exact_b2_int_pow2(p1.bit_length())
    b_s = exact_b2_fp_pow2(s_fp)
    half_b_s = FractionPair(b_s.u, b_s.v << 1)
    return fp_add_pow2(fp_sub_pow2(b_p1, b_bl), half_b_s)


def _fixed_ln_int_hp(u_fp: int, frac_bits: int) -> int:
    """Pure integer fixed-point ln(u_fp / 2^frac_bits) scaled by 2^frac_bits (ZERO float)."""
    b = u_fp.bit_length() - 1
    k = b - frac_bits
    if k >= 0:
        m_num = u_fp
        m_den = 1 << b
    else:
        m_num = u_fp << (-k)
        m_den = 1 << frac_bits
    scale = 1 << frac_bits
    t_fp = ((m_num - m_den) << frac_bits) // (m_num + m_den)
    t2_fp = (t_fp * t_fp) >> frac_bits

    ln2_acc = 0
    p_fp = scale // 3
    i = 0
    while p_fp > 0:
        ln2_acc += (2 * p_fp) // (2 * i + 1)
        p_fp //= 9
        i += 1

    lnm_acc = 0
    p_fp = t_fp
    i = 0
    while p_fp > 0:
        lnm_acc += (2 * p_fp) // (2 * i + 1)
        p_fp = (p_fp * t2_fp) >> frac_bits
        i += 1
    return k * ln2_acc + lnm_acc


def g7_quartic_geode_invert(
    alpha: int, c_rp: RationalPincer, frac_bits: int = 104, snap_bits: int = 64
) -> Dict[str, Any]:
    """G7 Iterated Depth-2 Factored Geode (4x bits/step) solving f(u) = u - alpha*ln(u) - C = 0
    for alpha in {1, 2}, u > alpha, certified via ONE exact >120-bit #150 RationalPincer check."""
    assert alpha in (1, 2)
    scale = 1 << frac_bits
    c_mid = c_rp.mid()
    c_fp = (c_mid.u * scale) // c_mid.v
    c_int = c_mid.u // c_mid.v
    u_int = max(4, c_int + alpha * (c_int + 4).bit_length())
    u_fp = u_int << frac_bits

    step_bits: List[int] = []
    for _ in range(3):
        # f(u) = u - alpha*ln(u) - C = c0 - c1*h + c2*h^2 + c3*h^3 + O(h^4)
        # c0 = u - alpha*ln(u) - C
        # c1 = -f'(u) = alpha/u - 1  (negative for u > alpha)
        # c2 = f''(u)/2 = alpha / (2 * u^2)
        # c3 = f'''(u)/6 = -alpha / (3 * u^3)
        ln_u = _fixed_ln_int_hp(u_fp, frac_bits)
        c0 = u_fp - alpha * ln_u - c_fp
        inv_u = (scale * scale) // u_fp
        inv_u2 = (inv_u * inv_u) >> frac_bits
        inv_u3 = (inv_u2 * inv_u) >> frac_bits

        c1 = alpha * inv_u - scale
        c2 = (alpha * inv_u2) // 2
        c3 = -(alpha * inv_u3) // 3

        h0 = (c0 * scale) // c1
        t2 = (h0 * c2) // c1
        t3 = (((h0 * h0) >> frac_bits) * c3) // c1
        factor = scale + ((t2 * (scale + 2 * t2)) >> frac_bits) + t3
        h_q = (h0 * factor) >> frac_bits
        u_fp += h_q
        OP_RECEIPTS["g7_quartic_geode_steps"] += 1

        res = abs(u_fp - alpha * _fixed_ln_int_hp(u_fp, frac_bits) - c_fp)
        res_b = frac_bits - res.bit_length() if res > 0 else frac_bits
        step_bits.append(res_b)

    # Certified 2^-(snap_bits - 1) RationalPincer sign check using c_mid (exact target) AND full c_rp!
    u_snap = u_fp >> (frac_bits - snap_bits)
    denom_snap = 1 << snap_bits
    u_lo = FractionPair(u_snap - 1, denom_snap)
    u_hi = FractionPair(u_snap + 1, denom_snap)

    def f_exact_interval(u_pt: FractionPair, target_rp: RationalPincer) -> RationalPincer:
        ln_p = exact_ln_hp_pincer(u_pt, frac_bits=128)
        return rp_sub(rp_sub(RationalPincer(u_pt, u_pt), rp_scale_int(ln_p, alpha)), target_rp)

    mid_rp = RationalPincer(c_mid, c_mid)
    f_lo_mid = f_exact_interval(u_lo, mid_rp)
    f_hi_mid = f_exact_interval(u_hi, mid_rp)
    pincer_ok = (f_lo_mid.hi.u < 0) and (f_hi_mid.lo.u > 0)
    assert pincer_ok

    # Also compute exact integer p1 = exp(u) bracket accounting for full c_rp width!
    # Since f'(u) = 1 - alpha/u >= 1/2 for u >= 4, widen bracket by 3 * width(c_rp) if needed
    u_wide_rp = RationalPincer(u_lo, u_hi)
    f_lo_full = f_exact_interval(u_wide_rp.lo, c_rp)
    f_hi_full = f_exact_interval(u_wide_rp.hi, c_rp)
    if f_lo_full.hi.u >= 0 or f_hi_full.lo.u <= 0:
        pad = fp_mul(FractionPair(4, 1), c_rp.width())
        u_wide_rp = RationalPincer(fp_sub(u_lo, pad), fp_add(u_hi, pad))
        f_lo_full = f_exact_interval(u_wide_rp.lo, c_rp)
        f_hi_full = f_exact_interval(u_wide_rp.hi, c_rp)
        assert f_lo_full.hi.u < 0 and f_hi_full.lo.u > 0

    p1_lo, p1_hi = exact_exp_int_pincer(u_wide_rp)
    return {
        "alpha": alpha,
        "c_mid_dec": fp_fmt(c_mid, 10),
        "step_precision_bits": step_bits,
        "u_snap_dec": fp_fmt(FractionPair(u_snap, denom_snap), 12),
        "pincer_bracket_width": f"2^-{snap_bits - 1}",
        "rational_pincer_certified": pincer_ok,
        "u_wide_lo_dec": fp_fmt(u_wide_rp.lo, 10),
        "u_wide_hi_dec": fp_fmt(u_wide_rp.hi, 10),
        "p1_lo_str": str(p1_lo),
        "p1_hi_str": str(p1_hi),
    }


def run_sub_r1c(
    prime_bank: Sequence[int], sql_data: Dict[str, Any], forecast: Dict[str, Any]
) -> Tuple[Dict[str, Any], Dict[int, Dict[str, Any]]]:
    """Sub-R1C: Exact zero-float Script 12 dyadic law, Pade FLog W_1S/W_2S slopes,
    and G7 Quartic g = 1,586 inversion + certified rational envelope bracket."""
    lines = FIRST_INCIDENCE_PATH.read_text(encoding="utf-8").splitlines()
    hdr = lines[0].strip().split(",")
    col = {h: i for i, h in enumerate(hdr)}

    first_even = sql_data["first_even"]
    RAT_LN2_SQ = FractionPair(123, 256)
    RAT_C_DY = FractionPair(19, 8)
    FP_FIVE = FractionPair(5, 1)
    FP_FOUR = FractionPair(4, 1)
    FP_TWO_D = FractionPair(2, 1)

    fi_sql_parity_ok = True
    fi_total_all = 0
    rows_g12: List[Dict[str, Any]] = []
    row_by_g: Dict[int, Dict[str, Any]] = {}
    env_m5_p2_exceptions: List[Dict[str, Any]] = []

    ln2_mid = LN2_PINCER.mid()

    for ln in lines[1:]:
        parts = ln.strip().split(",")
        g = int(parts[col["g"]])
        contig = int(parts[col["in_contiguous_frontier"]])
        ismax = int(parts[col["ismax"]])
        p1 = int(parts[col["p1_str"]])
        fi_total_all += 1
        if g not in first_even or first_even[g][0] != p1:
            fi_sql_parity_ok = False
        if g < 12:
            continue

        s_fp = exact_S_tilde_fp(g, prime_bank)
        b1_fp = exact_B1_dyadic_pow2(p1, s_fp)
        b1_shift = fp_sub_pow2(b1_fp, RAT_C_DY)
        if b1_shift.u > 0:
            g_hat_dy = fp_mul(RAT_LN2_SQ, fp_pow(b1_shift, 2))
        else:
            g_hat_dy = FP_ZERO

        lo_arg = fp_sub_pow2(b1_fp, FP_FIVE)
        lo_bnd = fp_mul(RAT_LN2_SQ, fp_pow(lo_arg, 2)) if lo_arg.u > 0 else FP_ZERO
        hi_arg_p4 = fp_add_pow2(b1_fp, FP_FOUR)
        hi_bnd_p4 = fp_mul(RAT_LN2_SQ, fp_pow(hi_arg_p4, 2))
        hi_arg_p2 = fp_add_pow2(b1_fp, FP_TWO_D)
        hi_bnd_p2 = fp_mul(RAT_LN2_SQ, fp_pow(hi_arg_p2, 2))

        g_fp = FractionPair(g, 1)
        in_m5_p4 = fp_le(lo_bnd, g_fp) and fp_le(g_fp, hi_bnd_p4)
        in_m5_p2 = fp_le(lo_bnd, g_fp) and fp_le(g_fp, hi_bnd_p2)
        if contig == 1 and not in_m5_p2:
            env_m5_p2_exceptions.append({
                "g": g,
                "p1_str": str(p1),
                "ismax": ismax,
                "B1_dec": fp_fmt(b1_fp, 6),
                "hi_bound_p2_dec": fp_fmt(hi_bnd_p2, 6),
                "g_minus_hi_p2_dec": fp_fmt(fp_sub(g_fp, hi_bnd_p2), 6),
            })

        # Pure-integer Pade FLog for W_1S, W_2S, delta_W1S, delta_W2S
        u_fp = flog_ln_int_pincer(p1).mid()
        ln_u_fp = flog_ln_pincer(u_fp).mid()
        ln_s_fp = flog_ln_pincer(s_fp).mid()
        half_ln_s = fp_div(ln_s_fp, FP_TWO)
        sg_fp = fp_sqrt_scaled(g_fp, FP_SCALE_12)

        w1s_fp = fp_quantize_nearest(fp_add(fp_sub(u_fp, ln_u_fp), half_ln_s), FP_SCALE_12)
        w2s_fp = fp_quantize_nearest(fp_add(fp_sub(u_fp, fp_mul(FP_TWO, ln_u_fp)), half_ln_s), FP_SCALE_12)
        dw1s_fp = fp_sub(w1s_fp, sg_fp)
        dw2s_fp = fp_sub(w2s_fp, sg_fp)

        w1s_m2 = fp_sub(w1s_fp, FP_TWO)
        ratio_an = fp_quantize_nearest(fp_div(g_fp, fp_mul(w1s_m2, w1s_m2)), FP_SCALE_12)
        ratio_dy = fp_quantize_nearest(fp_div(g_fp, g_hat_dy), FP_SCALE_12)
        delta_b1 = fp_quantize_nearest(fp_sub(b1_fp, fp_div(sg_fp, ln2_mid)), FP_SCALE_12)

        rec = {
            "g": g,
            "contig": contig,
            "ismax": ismax,
            "p1": p1,
            "sqrt_g": sg_fp,
            "W_1S": w1s_fp,
            "W_2S": w2s_fp,
            "delta_W1S": dw1s_fp,
            "delta_W2S": dw2s_fp,
            "delta_B1": delta_b1,
            "ratio_analytic": ratio_an,
            "ratio_dyadic": ratio_dy,
            "in_m5_p4": in_m5_p4,
            "in_m5_p2": in_m5_p2,
        }
        rows_g12.append(rec)
        row_by_g[g] = rec

    assert fi_sql_parity_ok and fi_total_all == 820
    contig_rows = [r for r in rows_g12 if r["contig"] == 1]
    noncontig_rows = [r for r in rows_g12 if r["contig"] == 0]
    post_rows = [r for r in contig_rows if r["g"] >= 500]
    assert len(contig_rows) == 787 and len(noncontig_rows) == 28 and len(rows_g12) == 815
    assert len(post_rows) == 543

    pass_m5_p4 = sum(1 for r in contig_rows if r["in_m5_p4"])
    pass_m5_p2 = sum(1 for r in contig_rows if r["in_m5_p2"])
    assert pass_m5_p4 == 787 and pass_m5_p2 == 786 and len(env_m5_p2_exceptions) == 1

    # Exact 2x2 OLS slopes (early [12, 800] vs late [802, 1584])
    early = [r for r in contig_rows if r["g"] <= 800]
    late = [r for r in contig_rows if r["g"] > 800]
    w1s_early_sl, _ = exact_ols_2d_slope_fp([r["sqrt_g"] for r in early], [r["W_1S"] for r in early])
    w1s_late_sl, _ = exact_ols_2d_slope_fp([r["sqrt_g"] for r in late], [r["W_1S"] for r in late])
    w2s_early_sl, _ = exact_ols_2d_slope_fp([r["sqrt_g"] for r in early], [r["W_2S"] for r in early])
    w2s_late_sl, _ = exact_ols_2d_slope_fp([r["sqrt_g"] for r in late], [r["W_2S"] for r in late])
    assert fp_fmt(w1s_late_sl, 6) == "0.999363"

    # Post-transient (g >= 500) ratios (population std matching numpy.std(ddof=0) in Script 12!)
    def mean_pop_std(vals: Sequence[FractionPair]) -> Tuple[FractionPair, FractionPair]:
        n = len(vals)
        qv = [fp_round_int_scaled(v, FP_SCALE_12) for v in vals]
        s1 = sum(qv)
        s2 = sum(x * x for x in qv)
        m_fp = FractionPair(s1, n * FP_SCALE_12)
        var_fp = FractionPair(n * s2 - s1 * s1, n * n * FP_SCALE_12 * FP_SCALE_12)
        return m_fp, fp_sqrt_scaled(var_fp, FP_SCALE_12)

    an_m, an_sd = mean_pop_std([r["ratio_analytic"] for r in post_rows])
    dy_m, dy_sd = mean_pop_std([r["ratio_dyadic"] for r in post_rows])
    assert fp_fmt(dy_m, 5) == "1.00351" and fp_fmt(dy_sd, 5) == "0.04673"
    assert fp_fmt(an_m, 5) == "1.00223" and fp_fmt(an_sd, 5) == "0.04665"

    # Maximal vs Non-Maximal early-arrival shift (g >= 500)
    max_post = [r["delta_W1S"] for r in post_rows if r["ismax"] == 1]
    nonmax_post = [r["delta_W1S"] for r in post_rows if r["ismax"] == 0]
    m_max_dw1s, _ = mean_pop_std(max_post)
    m_nonmax_dw1s, _ = mean_pop_std(nonmax_post)
    shift_max_minus_nonmax = fp_sub(m_max_dw1s, m_nonmax_dw1s)
    assert len(max_post) == 38 and len(nonmax_post) == 505
    assert fp_fmt(m_max_dw1s, 4) == "0.6272" and fp_fmt(m_nonmax_dw1s, 4) == "2.0995"

    # 7-band summary table
    band_defs = [
        (12, 200), (202, 500), (502, 800), (802, 1100),
        (1102, 1350), (1352, 1584), (1590, 1854),
    ]
    band_rows: List[Dict[str, Any]] = []
    for lo_b, hi_b in band_defs:
        sub = [r for r in rows_g12 if lo_b <= r["g"] <= hi_b]
        mw1, _ = mean_pop_std([r["delta_W1S"] for r in sub])
        mw2, _ = mean_pop_std([r["delta_W2S"] for r in sub])
        mb1, _ = mean_pop_std([r["delta_B1"] for r in sub])
        mra, _ = mean_pop_std([r["ratio_analytic"] for r in sub])
        mrd, srd = mean_pop_std([r["ratio_dyadic"] for r in sub])
        band_rows.append({
            "band": f"[{lo_b}, {hi_b}]",
            "n": len(sub),
            "mean_delta_W1S_dec": fp_fmt(mw1, 5, signed=True),
            "mean_delta_W2S_dec": fp_fmt(mw2, 5, signed=True),
            "mean_delta_B1_bits_dec": fp_fmt(mb1, 5, signed=True),
            "mean_ratio_analytic_dec": fp_fmt(mra, 5),
            "mean_ratio_dyadic_dec": fp_fmt(mrd, 5),
            "std_ratio_dyadic_dec": fp_fmt(srd, 5),
        })

    # G7 Quartic Geode Benchmark (Bench 4: u - 2*ln(u) = 35)
    g7_bench35 = g7_quartic_geode_invert(2, RationalPincer(FractionPair(35, 1), FractionPair(35, 1)))
    assert g7_bench35["rational_pincer_certified"] is True

    # G7 Quartic Inversion for unattained g = 1,586!
    g_1586 = 1586
    s_1586 = exact_S_tilde_fp(g_1586, prime_bank)
    assert s_1586.u == 720 and s_1586.v == 649  # 12/11 * 60/59 = 720/649
    # Exact certified sqrt(1586) pincer in 10^15
    s15 = FP_SCALE_15
    sq1586_lo_i = math.isqrt(g_1586 * s15 * s15)
    sq1586_rp = RationalPincer(FractionPair(sq1586_lo_i, s15), FractionPair(sq1586_lo_i + 1, s15))
    ln_s1586_rp = exact_ln_hp_pincer(s_1586, frac_bits=128)
    half_ln_s1586_rp = RationalPincer(
        FractionPair(ln_s1586_rp.lo.u, ln_s1586_rp.lo.v << 1),
        FractionPair(ln_s1586_rp.hi.u, ln_s1586_rp.hi.v << 1),
    )

    # Invert W_1S for 3 regimes: non-maximal (+2.09954), asymptotic (+2.00000), maximal (+0.62724)
    w1s_inv_regimes: Dict[str, Any] = {}
    for label_r, delta_fp in (
        ("nonmaximal_central", m_nonmax_dw1s),
        ("asymptotic_c2_central", FP_TWO),
        ("maximal_central", m_max_dw1s),
    ):
        c_rp = rp_sub(rp_add(sq1586_rp, RationalPincer(delta_fp, delta_fp)), half_ln_s1586_rp)
        inv_res = g7_quartic_geode_invert(1, c_rp)
        inv_res["delta_W1S_used_dec"] = fp_fmt(delta_fp, 5, signed=True)
        w1s_inv_regimes[label_r] = inv_res

    # Exact Log-Free Dyadic B_1 Inversion & Single-Integer Exact Two-Sided Envelope Bracket for g = 1,586!
    g1586_fp = FractionPair(g_1586, 1)

    def _eval_dy_quad(p_val: int, shift_fp: FractionPair) -> FractionPair:
        arg = fp_add_pow2(exact_B1_dyadic_pow2(p_val, s_1586), shift_fp)
        return fp_mul(RAT_LN2_SQ, fp_pow(arg, 2)) if arg.u > 0 else FP_ZERO

    def exact_dy_env_min_p(shift_fp: FractionPair) -> int:
        """Exact smallest integer p >= 16 with (123/256)*(B_1(p, 1586) + shift)^2 >= 1586."""
        for k in range(4, 100):
            a = 1 << k
            b = (1 << (k + 1)) - 1
            if fp_ge(_eval_dy_quad(b, shift_fp), g1586_fp):
                l_i, r_i = a, b
                while l_i < r_i:
                    mid = (l_i + r_i) >> 1
                    if fp_ge(_eval_dy_quad(mid, shift_fp), g1586_fp):
                        r_i = mid
                    else:
                        l_i = mid + 1
                return l_i
        raise RuntimeError("No octave found for exact_dy_env_min_p")

    def exact_dy_env_max_p(shift_fp: FractionPair) -> int:
        """Exact largest integer p >= 16 with (123/256)*(B_1(p, 1586) + shift)^2 <= 1586."""
        for k in range(100, 3, -1):
            a = 1 << k
            b = (1 << (k + 1)) - 1
            if fp_le(_eval_dy_quad(a, shift_fp), g1586_fp):
                l_i, r_i = a, b
                while l_i < r_i:
                    mid = (l_i + r_i + 1) >> 1
                    if fp_le(_eval_dy_quad(mid, shift_fp), g1586_fp):
                        l_i = mid
                    else:
                        r_i = mid - 1
                return l_i
        raise RuntimeError("No octave found for exact_dy_env_max_p")

    # Central dyadic target: (123/256)*(B_1 - 19/8)^2 == 1586
    p_dy_cent_lo = exact_dy_env_max_p(fp_neg(RAT_C_DY))
    p_dy_cent_hi = exact_dy_env_min_p(fp_neg(RAT_C_DY))
    # Two-sided rational envelope [-5, +4]: (123/256)*(B_1 - 5)^2 <= 1586 <= (123/256)*(B_1 + 4)^2
    p_env_lo = exact_dy_env_min_p(FP_FOUR)
    p_env_hi = exact_dy_env_max_p(fp_neg(FP_FIVE))
    # Tighter lower endpoint from [-5, +2]: (123/256)*(B_1 + 2)^2 >= 1586
    p_tight_lo = exact_dy_env_min_p(FP_TWO_D)

    b1_central_tgt = exact_B1_dyadic_pow2(p_dy_cent_hi, s_1586)

    # Verify exact rational envelope inequalities directly at extremal single-integer endpoints!
    def check_dyadic_env_at(p_val: int) -> Tuple[bool, bool]:
        lb = _eval_dy_quad(p_val, fp_neg(FP_FIVE))
        hb4 = _eval_dy_quad(p_val, FP_FOUR)
        hb2 = _eval_dy_quad(p_val, FP_TWO_D)
        return (fp_le(lb, g1586_fp) and fp_le(g1586_fp, hb4)), (fp_le(lb, g1586_fp) and fp_le(g1586_fp, hb2))

    ok_lo_m5p4, _ = check_dyadic_env_at(p_env_lo)
    ok_lo_prev, _ = check_dyadic_env_at(p_env_lo - 1)
    ok_hi_m5p4, _ = check_dyadic_env_at(p_env_hi)
    ok_hi_next, _ = check_dyadic_env_at(p_env_hi + 1)
    assert ok_lo_m5p4 and (not ok_lo_prev) and ok_hi_m5p4 and (not ok_hi_next)

    v215_lo = int("100000000000010000881")
    v215_hi = int("808129786082486355062717")
    surviving_lo = v215_lo if v215_lo > p_env_lo else p_env_lo
    surviving_hi = p_env_hi if p_env_hi < v215_hi else v215_hi
    assert surviving_lo < surviving_hi

    sub_r1c_out = {
        "first_incidence_vs_sql_820_exact_parity": fi_sql_parity_ok,
        "row_counts": {
            "total_even_all": fi_total_all,
            "total_g_ge_12": len(rows_g12),
            "contiguous_12_to_1584": len(contig_rows),
            "non_contiguous_1590_to_1854": len(noncontig_rows),
            "post_transient_g_ge_500": len(post_rows),
        },
        "exact_rational_dyadic_envelopes": {
            "m5_p4_pass": pass_m5_p4,
            "m5_p4_total": len(contig_rows),
            "m5_p4_pass_pct": fp_pct_fmt(FractionPair(pass_m5_p4, len(contig_rows)), 2),
            "m5_p2_pass": pass_m5_p2,
            "m5_p2_total": len(contig_rows),
            "m5_p2_exact_1_exception": env_m5_p2_exceptions[0],
        },
        "pade_flog_slope_convergence": {
            "W_1S_early_12_800_dec": fp_fmt(w1s_early_sl, 6),
            "W_1S_late_802_1584_dec": fp_fmt(w1s_late_sl, 6),
            "W_2S_early_12_800_dec": fp_fmt(w2s_early_sl, 6),
            "W_2S_late_802_1584_dec": fp_fmt(w2s_late_sl, 6),
        },
        "post_transient_g500p_summary": {
            "analytic_mean_dec": fp_fmt(an_m, 5),
            "analytic_std_dec": fp_fmt(an_sd, 5),
            "dyadic_mean_dec": fp_fmt(dy_m, 5),
            "dyadic_std_dec": fp_fmt(dy_sd, 5),
            "maximal_vs_nonmaximal": {
                "n_max": len(max_post),
                "mean_delta_W1S_max_dec": fp_fmt(m_max_dw1s, 5, signed=True),
                "n_nonmax": len(nonmax_post),
                "mean_delta_W1S_nonmax_dec": fp_fmt(m_nonmax_dw1s, 5, signed=True),
                "early_arrival_shift_nats_dec": fp_fmt(shift_max_minus_nonmax, 5, signed=True),
            },
        },
        "band_summary_7bands": band_rows,
        "g7_quartic_bench_u_minus_2lnu_35": g7_bench35,
        "prospective_g_1586_inversion": {
            "g": g_1586,
            "S_tilde_exact": [s_1586.u, s_1586.v],
            "S_tilde_dec": fp_fmt(s_1586, 8),
            "W_1S_g7_quartic_regimes": w1s_inv_regimes,
            "dyadic_B1_inversion": {
                "B1_central_target_dec": fp_fmt(b1_central_tgt, 6),
                "p1_dyadic_central_lo_str": str(p_dy_cent_lo),
                "p1_dyadic_central_hi_str": str(p_dy_cent_hi),
                "envelope_m5_p4_p_lo_str": str(p_env_lo),
                "envelope_m5_p4_p_hi_str": str(p_env_hi),
                "envelope_m5_p2_p_lo_str": str(p_tight_lo),
                "envelope_endpoints_certified_exact": bool(ok_lo_m5p4 and ok_hi_m5p4),
                "v21_5_physical_floor_str": str(v215_lo),
                "v21_5_physical_ceiling_str": str(v215_hi),
                "surviving_envelope_above_v21_5_floor": [str(surviving_lo), str(surviving_hi)],
                "surviving_window_factor_dec": fp_fmt(FractionPair(surviving_hi, surviving_lo), 4),
            },
        },
    }
    return sub_r1c_out, row_by_g


# =============================================================================
# 6. Sub-R1D: Repaired Script 11 + Re-Audited Script 12 + G5/G3 + 14-Species
# =============================================================================


def build_odd_f22_rsc_carrier(u_max: int, prime_bank: Sequence[int]) -> Dict[str, Any]:
    """Exact F22 Square-Cutoff pulse-multiplexed 14-Species carrier on all odd integers <= u_max."""
    half = u_max // 2
    max_odd = (half << 1) + 1
    sq_u = math.isqrt(max_odd)
    assert sq_u <= prime_bank[-1]
    n_slots = half + 1

    rem_cof = [((i << 1) + 1) for i in range(n_slots)]
    k_lin = bytearray(n_slots)
    j_sq = bytearray(n_slots)
    ell_cb = bytearray(n_slots)
    s_sh = bytearray(n_slots)
    B_amp = bytearray(n_slots)
    R_l = [1] * n_slots
    S_l = [1] * n_slots
    C_l = [1] * n_slots
    own_l = [0] * n_slots
    own_l[0] = 1

    steps = 0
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
            if own_l[idx] == 0:
                own_l[idx] = p
            if e == 1:
                k_lin[idx] += 1
                R_l[idx] *= p
            elif (e & 1) == 0:
                b_e = e >> 1
                j_sq[idx] += 1
                B_amp[idx] += b_e
                S_l[idx] *= int_pow(p, b_e)
            elif e == 3:
                ell_cb[idx] += 1
                C_l[idx] *= p
            else:
                b_e = (e - 3) >> 1
                j_sq[idx] += 1
                ell_cb[idx] += 1
                s_sh[idx] += 1
                B_amp[idx] += b_e
                S_l[idx] *= int_pow(p, b_e)
                C_l[idx] *= p
            steps += 1
            idx += p
    OP_RECEIPTS["raster_pure_addition_steps"] += steps
    OP_RECEIPTS["pulse_016_evaluations"] += steps

    sp_code = bytearray(n_slots)
    j0_l = bytearray(n_slots)
    A_l = [1] * n_slots
    T_l = [1] * n_slots
    for idx in range(1, n_slots):
        c_p = rem_cof[idx]
        if c_p > 1:
            k_lin[idx] += 1
            R_l[idx] *= c_p
            if own_l[idx] == 0:
                own_l[idx] = c_p
        kv, jv, lv, sv, bv = k_lin[idx], j_sq[idx], ell_cb[idx], s_sh[idx], B_amp[idx]
        j0v = jv - sv
        j0_l[idx] = j0v
        sp_name = classify_5tuple_14(kv, jv, j0v, lv, sv, bv)
        sp_code[idx] = SPECIES_14_NAMES.index(sp_name)
        A_l[idx] = R_l[idx] * C_l[idx]
        T_l[idx] = S_l[idx] * C_l[idx]

    OP_RECEIPTS["exact_species_14_classifications"] += n_slots - 1
    OP_RECEIPTS["x2_absorber_024_bijection_checks"] += n_slots - 1

    # 100% vectorized reconstruction verification R*S^2*C^3 == A_sq*T^2 == X
    n_arr = (np.arange(n_slots, dtype=np.int64) << 1) | 1
    R_arr = np.array(R_l, dtype=np.int64)
    S_arr = np.array(S_l, dtype=np.int64)
    C_arr = np.array(C_l, dtype=np.int64)
    A_arr = np.array(A_l, dtype=np.int64)
    T_arr = np.array(T_l, dtype=np.int64)
    assert np.array_equal(R_arr * S_arr * S_arr * C_arr * C_arr * C_arr, n_arr)
    assert np.array_equal(A_arr * T_arr * T_arr, n_arr)
    return {
        "u_max": max_odd,
        "n_slots": n_slots,
        "species_code": sp_code,
        "owner_q": own_l,
        "k_lin": k_lin,
        "j_sq": j_sq,
        "j0_pure": j0_l,
        "ell_cb": ell_cb,
        "s_sh": s_sh,
        "B_amp": B_amp,
        "R": R_l,
        "S": S_l,
        "C": C_l,
        "A_sq": A_l,
        "T_abs": T_l,
    }


def run_sub_r1d(
    prime_bank: Sequence[int],
    sql_data: Dict[str, Any],
    law12_by_g: Dict[int, Dict[str, Any]],
    forecast: Dict[str, Any],
) -> Dict[str, Any]:
    """Sub-R1D: Repaired Script 11 control-prime denominator + Re-Audited Script 12
    shielding_transient_audit (exact Bareiss 5x5 OLS) + G5 sharp P^2 onset & EFT 1-step
    density + G3 Shift-Lift + uncollapsed 14-Species tomography."""
    plan = forecast["sub_r1d_plan"]

    # -------------------------------------------------------------------------
    # 1. Repaired Script 11 Control-Prime Denominator (Unique Integer T Recovery)
    # -------------------------------------------------------------------------
    lines = RSC_AUDIT_PATH.read_text(encoding="utf-8").splitlines()
    hdr = lines[0].strip().split(",")
    col = {h: i for i, h in enumerate(hdr)}

    unique_T_cnt = 0
    joined_rows: List[Dict[str, Any]] = []
    d_leg_list: List[FractionPair] = []
    d_slot_list: List[FractionPair] = []
    d_comp_list: List[FractionPair] = []

    for ln in lines[1:]:
        parts = ln.strip().split(",")
        g = int(parts[col["g"]])
        H = int(parts[col["H"]])
        K = int(parts[col["K"]])
        P = int(parts[col["ctrl_primes_found"]])
        dk_printed_fp = parse_dec_to_fp(parts[col["d_K_all"]])
        dk_printed_1e6 = fp_round_int_scaled(dk_printed_fp, 1000000)

        # Recover unique exact integer T in [0, 2H] matching round_6(K/H - T/(2H)) == d_K_all
        # K/H - T/(2H) = (2K - T)/(2H) => T ~ 2K - 2H * d_K_all
        t_center = 2 * K - fp_round_int_scaled(fp_mul(FractionPair(2 * H, 1), dk_printed_fp), 1)
        matches: List[int] = []
        lo_t = t_center - 3 if t_center - 3 > 0 else 0
        hi_t = t_center + 3 if t_center + 3 < 2 * H else 2 * H
        for cand_t in range(lo_t, hi_t + 1):
            val_fp = FractionPair(2 * K - cand_t, 2 * H)
            if fp_round_int_scaled(val_fp, 1000000) == dk_printed_1e6:
                matches.append(cand_t)
        assert len(matches) == 1, f"Non-unique T at g={g}: {matches}"
        T = matches[0]
        assert P <= T <= 2 * H and (2 * H - P) > 0
        unique_T_cnt += 1

        d_leg = FractionPair(2 * K - T, 2 * H)
        d_slot = FractionPair(2 * K - (T - P), 2 * H)
        d_comp = fp_sub(FractionPair(K, H), FractionPair(T - P, 2 * H - P))
        d_leg_list.append(d_leg)
        d_slot_list.append(d_slot)
        d_comp_list.append(d_comp)

        l12 = law12_by_g[g]
        joined_rows.append({
            "g": g,
            "H": H,
            "K": K,
            "T": T,
            "P": P,
            "delta_W1S": l12["delta_W1S"],
            "inv_sqrt_g": fp_quantize_nearest(fp_div(FP_ONE, l12["sqrt_g"]), FP_SCALE_12),
            "K_over_Kexp": parse_dec_to_fp(parts[col["K_over_Kexp"]]),
            "d_K_legacy": d_leg,
            "d_K_rep_slot": d_slot,
            "d_K_rep_comp": d_comp,
            "d_P2": parse_dec_to_fp(parts[col["d_P2"]]),
            "d_SQ": parse_dec_to_fp(parts[col["d_SQ"]]),
            "log10_clash": parse_dec_to_fp(parts[col["log10_clash"]]),
        })

    assert unique_T_cnt == 787
    st_leg = exact_mean_std_t_fp(d_leg_list)
    st_slot = exact_mean_std_t_fp(d_slot_list)
    st_comp = exact_mean_std_t_fp(d_comp_list)

    assert st_leg["positive_count"] == 46 and st_leg["t_stat_dec"] == "-29.83"
    assert st_slot["positive_count"] == 776 and st_slot["t_stat_dec"] == "+37.94"
    assert st_slot["mean_dec"] == "+0.047357"
    assert st_comp["positive_count"] == 767 and st_comp["t_stat_dec"] == "+34.94"

    # -------------------------------------------------------------------------
    # 2. Re-Audit Script 12 shielding_transient_audit (Legacy vs Repaired d_K)
    # -------------------------------------------------------------------------
    hi_rows = [r for r in joined_rows if r["g"] >= 500]
    assert len(hi_rows) == 543

    def corr_block(sub: Sequence[Dict[str, Any]]) -> Dict[str, str]:
        dw = [r["delta_W1S"] for r in sub]
        out: Dict[str, str] = {}
        for k_col in ("K_over_Kexp", "d_K_legacy", "d_K_rep_slot", "d_K_rep_comp", "d_P2", "d_SQ", "log10_clash"):
            out[k_col] = fp_fmt(exact_pearson_r_fp(dw, [r[k_col] for r in sub]), 5, signed=True)
        return out

    corr_all = corr_block(joined_rows)
    corr_g500p = corr_block(hi_rows)

    def run_bareiss_5x5_ols(dk_key: str) -> Dict[str, Any]:
        """Exact 5x5 OLS for delta_W1S ~ [1, 1/sqrt(g), K_over_Kexp, dk_key, d_P2] via Bareiss."""
        S = FP_SCALE_9
        n_r = len(joined_rows)
        X_int: List[List[int]] = []
        y_int: List[int] = []
        for r in joined_rows:
            X_int.append([
                S,
                fp_round_int_scaled(r["inv_sqrt_g"], S),
                fp_round_int_scaled(r["K_over_Kexp"], S),
                fp_round_int_scaled(r[dk_key], S),
                fp_round_int_scaled(r["d_P2"], S),
            ])
            y_int.append(fp_round_int_scaled(r["delta_W1S"], S))
        # Build 5x5 integer normal matrix A = X^T X and b = X^T y
        A_mat = [[0] * 5 for _ in range(5)]
        b_vec = [0] * 5
        for row_x, yv in zip(X_int, y_int):
            for i in range(5):
                b_vec[i] += row_x[i] * yv
                for j in range(i, 5):
                    A_mat[i][j] += row_x[i] * row_x[j]
        for i in range(5):
            for j in range(i):
                A_mat[i][j] = A_mat[j][i]
        beta = solve_linear_bareiss(A_mat, b_vec)
        # Compute exact RMSE in nats (using quantized beta at 10^12)
        b_q = [fp_round_int_scaled(b_i, FP_SCALE_12) for b_i in beta]
        ss_res = 0
        for row_x, yv in zip(X_int, y_int):
            pred_scaled = sum(row_x[j] * b_q[j] for j in range(5))  # scaled by S * 10^12
            err = yv * FP_SCALE_12 - pred_scaled
            ss_res += err * err
        rmse_fp = fp_sqrt_scaled(FractionPair(ss_res, n_r * S * S * FP_SCALE_12 * FP_SCALE_12), FP_SCALE_12)
        return {
            "d_K_variant": dk_key,
            "terms": list(plan["re_audit_12_ols_terms"]),
            "coefs_dec": [fp_fmt(b_i, 5, signed=True) for b_i in beta],
            "rmse_nats_dec": fp_fmt(rmse_fp, 5),
        }

    ols_legacy = run_bareiss_5x5_ols("d_K_legacy")
    ols_rep_slot = run_bareiss_5x5_ols("d_K_rep_slot")
    ols_rep_comp = run_bareiss_5x5_ols("d_K_rep_comp")
    # Verify legacy Bareiss 5x5 reproduces Script 12's RMSE 0.65524!
    assert ols_legacy["rmse_nats_dec"] == "0.65524"

    # -------------------------------------------------------------------------
    # 3. G5 Sharp P^2 Next-Prime Onset Floor & EFT 1-Step Square-Onset Density
    # -------------------------------------------------------------------------
    H_g5 = int(plan["eft_1step_density_horizon"])
    sq_g5 = math.isqrt(H_g5)
    comp_1m = bytearray(H_g5 + 1)
    comp_1m[0] = 1
    comp_1m[1] = 1
    for p in prime_bank:
        if p > sq_g5:
            break
        m = p * p
        while m <= H_g5:
            comp_1m[m] = 1
            m += p

    g5_rows: List[Dict[str, Any]] = []
    expected_free = list(plan["g5_sharp_p2_expected_free_labels"])
    for idx_c, C_val in enumerate(plan["g5_sharp_p2_onset_C_list"]):
        P_next = next(p for p in prime_bank if p > C_val)
        lo_band = (C_val + 1) * (C_val + 1)
        hi_band = P_next * P_next
        small_ps = [p for p in prime_bank if p <= C_val]

        # Build exact C-rough mask on [1, H_g5] via pure addition
        c_rough = bytearray(b"\x01") * (H_g5 + 1)
        c_rough[0] = 0
        c_rough[1] = 0
        for p in small_ps:
            m = p
            while m <= H_g5:
                c_rough[m] = 0
                m += p

        # Count C-rough integers in [(C+1)^2, P^2) and verify 100% are prime (0 composites!)
        band_rough = 0
        band_primes = 0
        for n in range(lo_band, hi_band):
            if c_rough[n] != 0:
                band_rough += 1
                if comp_1m[n] == 0:
                    band_primes += 1
        assert band_rough == band_primes and band_primes == expected_free[idx_c]

        # Exact rho_C = prod_{p <= C} (p - 1) / p via quantized #150 FractionPair
        rho_c_fp = FP_ONE
        for p in small_ps:
            rho_c_fp = fp_quantize_nearest(fp_mul(rho_c_fp, FractionPair(p - 1, p)), FP_SCALE_15)

        # Compare EFT 1-step square-onset density rho_hat(x; C) AND sharp P = nextPrime(C)
        # rho_hat(x; P) at x = 750,000 against exact prime-among-C-rough density on [500,000, 1,000,000]
        x_eval = 750000
        ln_x = flog_ln_int_pincer(x_eval).mid()
        ln_C = flog_ln_int_pincer(C_val).mid()
        ln_P = flog_ln_int_pincer(P_next).mid()
        inner_log_C = flog_ln_pincer(fp_div(fp_sub(ln_x, ln_C), ln_C)).mid()
        inner_log_P = flog_ln_pincer(fp_div(fp_sub(ln_x, ln_P), ln_P)).mid()
        rho_hat_C_fp = fp_sub(FP_ONE, fp_div(inner_log_C, fp_mul(rho_c_fp, ln_x)))
        rho_hat_P_fp = fp_sub(FP_ONE, fp_div(inner_log_P, fp_mul(rho_c_fp, ln_x)))

        win_rough = 0
        win_primes = 0
        for n in range(500000, H_g5 + 1):
            if c_rough[n] != 0:
                win_rough += 1
                if comp_1m[n] == 0:
                    win_primes += 1
        emp_rho = FractionPair(win_primes, win_rough)
        rel_err_C = fp_div(fp_abs(fp_sub(rho_hat_C_fp, emp_rho)), emp_rho)
        rel_err_P = fp_div(fp_abs(fp_sub(rho_hat_P_fp, emp_rho)), emp_rho)
        assert fp_lt(rel_err_C, FractionPair(4, 100))
        assert fp_lt(rel_err_P, FractionPair(2, 100))
        assert fp_lt(rel_err_P, rel_err_C)  # Sharp P = nextPrime(C) strictly improves EFT 1-step density!

        g5_rows.append({
            "C": C_val,
            "P_next_prime": P_next,
            "band_Cplus1_sq_to_P_sq": [lo_band, hi_band],
            "free_prime_labels_recovered": band_primes,
            "band_composites_zero_check": band_rough - band_primes,
            "rho_C_dec": fp_fmt(rho_c_fp, 8),
            "eft_1step_density_C_at_750k_dec": fp_fmt(rho_hat_C_fp, 6),
            "eft_1step_density_sharp_P_at_750k_dec": fp_fmt(rho_hat_P_fp, 6),
            "empirical_500k_1M_density_dec": fp_fmt(emp_rho, 6),
            "relative_error_C_pct": fp_pct_fmt(rel_err_C, 4),
            "relative_error_sharp_P_pct": fp_pct_fmt(rel_err_P, 4),
            "sharp_P_strictly_improves_density": True,
            "window_500k_1M_rough_count": win_rough,
            "window_500k_1M_prime_count": win_primes,
        })

    # -------------------------------------------------------------------------
    # 4. G3 Binomial Shift-Lift Identity Verification + Uncollapsed 14-Species Tomography
    # -------------------------------------------------------------------------
    g3_ident_ok = True
    for r in range(16):
        v16 = eval_shift_lift_geode(1, 6, r)
        v27 = eval_shift_lift_geode(2, 7, r)
        if r == 1:
            if v16 != 15:
                g3_ident_ok = False
        elif v16 > 0:
            g3_ident_ok = False
        if r == 2:
            if v27 != 15:
                g3_ident_ok = False
        elif v27 > 0:
            g3_ident_ok = False
    assert g3_ident_ok

    carrier = build_odd_f22_rsc_carrier(ODD_CARRIER_MAX_U, prime_bank)
    strict_50 = sql_data["strict_records_50"]
    gap_species_rows: List[Dict[str, Any]] = []
    agg_14 = {name: 0 for name in SPECIES_14_NAMES}
    cardinal_sq_a: List[Dict[str, Any]] = []
    cardinal_c_a: List[Dict[str, Any]] = []
    cardinal_odd_sq: List[Dict[str, Any]] = []
    sample_wave_shear: List[Dict[str, Any]] = []

    for g_rec in sorted(strict_50.keys()):
        p1 = strict_50[g_rec]
        if g_rec < 14 or (p1 + g_rec) > ODD_CARRIER_MAX_U:
            continue
        counts_14 = {name: 0 for name in SPECIES_14_NAMES}
        odd_slots = 0
        for n in range(p1 + 2, p1 + g_rec, 2):
            idx = n >> 1
            sp_name = SPECIES_14_NAMES[carrier["species_code"][idx]]
            assert sp_name != "P_A", f"Unexpected prime {n} inside strict gap g={g_rec}"
            counts_14[sp_name] += 1
            agg_14[sp_name] += 1
            odd_slots += 1
            # Collect uncollapsed #010/#013 + rsc_5tuple + #024 absorber witnesses
            if sp_name == "SQ_A" and len(cardinal_sq_a) < 8:
                cardinal_sq_a.append(classify_single_integer_full(n, prime_bank, anchor_a=210))
            if sp_name == "C_A" and len(cardinal_c_a) < 8:
                cardinal_c_a.append(classify_single_integer_full(n, prime_bank, anchor_a=210))
            if carrier["A_sq"][idx] == 1 and carrier["T_abs"][idx] > 1 and len(cardinal_odd_sq) < 8:
                cardinal_odd_sq.append(classify_single_integer_full(n, prime_bank, anchor_a=210))
            if len(sample_wave_shear) < 12 and (n == p1 + 2 or carrier["T_abs"][idx] > 1):
                sample_wave_shear.append(classify_single_integer_full(n, prime_bank, anchor_a=210))
        gap_species_rows.append({
            "g": g_rec,
            "p1": p1,
            "odd_interior_slots": odd_slots,
            "species_14_counts": counts_14,
        })

    # Also ensure cardinal_c_a has canonical witnesses even if small strict gaps lack a pure cube!
    for n_cand in (27, 125, 343, 1331, 2197):
        if len(cardinal_c_a) < 5:
            w_c = classify_single_integer_full(n_cand, prime_bank, anchor_a=210)
            assert w_c["species_14"] == "C_A"
            cardinal_c_a.append(w_c)

    # Verify j0 == j - s and A_sq * T^2 == n across EVERY serialized witness!
    all_w_lists = (cardinal_sq_a, cardinal_c_a, cardinal_odd_sq, sample_wave_shear)
    for w_list in all_w_lists:
        for w_item in w_list:
            r5 = w_item["rsc_5tuple"]
            assert r5["j0"] == r5["j"] - r5["s"]
            ab = w_item["absorber_024"]
            assert ab["A_sq"] * ab["T"] * ab["T"] == w_item["n"]

    return {
        "repaired_script_11_control_prime_denominator": {
            "unique_T_recovered": unique_T_cnt,
            "total_contiguous_rows": 787,
            "legacy_all_rough_K_over_H_minus_T_over_2H": {
                "mean_dec": st_leg["mean_dec"],
                "mean_9dec": st_leg["mean_9dec"],
                "std_dec": st_leg["std_dec"],
                "t_stat_dec": st_leg["t_stat_dec"],
                "t_stat_6dec": st_leg["t_stat_6dec"],
                "positive_rows": st_leg["positive_count"],
            },
            "repaired_per_slot_K_over_H_minus_T_minus_P_over_2H": {
                "mean_dec": st_slot["mean_dec"],
                "mean_9dec": st_slot["mean_9dec"],
                "std_dec": st_slot["std_dec"],
                "t_stat_dec": st_slot["t_stat_dec"],
                "t_stat_6dec": st_slot["t_stat_6dec"],
                "positive_rows": st_slot["positive_count"],
            },
            "repaired_per_comp_K_over_H_minus_T_minus_P_over_2H_minus_P": {
                "mean_dec": st_comp["mean_dec"],
                "mean_9dec": st_comp["mean_9dec"],
                "std_dec": st_comp["std_dec"],
                "t_stat_dec": st_comp["t_stat_dec"],
                "t_stat_6dec": st_comp["t_stat_6dec"],
                "positive_rows": st_comp["positive_count"],
            },
        },
        "re_audited_script_12_shielding_transient_audit": {
            "joined_n_all": len(joined_rows),
            "joined_n_g500p": len(hi_rows),
            "exact_pearson_corr_all_vs_delta_W1S": corr_all,
            "exact_pearson_corr_g500p_vs_delta_W1S": corr_g500p,
            "exact_bareiss_5x5_ols_side_by_side": {
                "legacy_d_K_all": ols_legacy,
                "repaired_d_K_per_slot": ols_rep_slot,
                "repaired_d_K_per_comp": ols_rep_comp,
            },
        },
        "g5_sharp_p2_onset_and_eft_1step_density": {
            "horizon_H": H_g5,
            "cases": g5_rows,
            "all_free_label_counts_exact": True,
        },
        "g3_shift_lift_and_uncollapsed_14_species": {
            "g3_shift_lift_nonpositivity_verified": g3_ident_ok,
            "odd_carrier_u_max": carrier["u_max"],
            "strict_gaps_analyzed_count": len(gap_species_rows),
            "aggregate_uncollapsed_14_species_totals": agg_14,
            "per_strict_gap_14_species": gap_species_rows,
            "cardinal_locations": {
                "SQ_A_witnesses": cardinal_sq_a,
                "C_A_witnesses": cardinal_c_a,
                "odd_perfect_square_witnesses": cardinal_odd_sq,
            },
            "sample_wave_shear_013_witnesses": sample_wave_shear,
        },
    }


# =============================================================================
# 7. Built-In NFF-LAW-2c+ AST Self-Audit & Zero-Float JSON Validator
# =============================================================================


def self_audit_nff_law_2c(script_path: Path) -> Dict[str, Any]:
    """Built-in AST self-audit verifying 0 ast.Pow, 0 pow(), 0 ast.Div, 0 float/literals,
    0 math.log/exp, 0 gcd/lcm/Fraction/csv, 0 complex, 0 slice steps, 0 banned names."""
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
            if isinstance(node.value, complex):
                complex_const_count += 1
            elif isinstance(node.value, float):
                float_literal_count += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned_imports:
                    banned_hits.append(f"import:{alias.name}@L{node.lineno}")
        elif isinstance(node, ast.ImportFrom):
            if (node.module or "").split(".")[0] in banned_imports:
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


def assert_zero_floats_in_obj(obj: Any, path: str = "$") -> None:
    """Recursively verify ZERO Python float instances exist anywhere inside JSON payload."""
    if isinstance(obj, float):
        raise AssertionError(f"Forbidden float in JSON at {path}: {obj!r}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            assert_zero_floats_in_obj(v, f"{path}.{k}")
    elif isinstance(obj, (list, tuple)):
        for idx, item in enumerate(obj):
            assert_zero_floats_in_obj(item, f"{path}[{idx}]")


# =============================================================================
# 8. Main Entrypoint
# =============================================================================


def main() -> int:
    t0 = time.perf_counter()

    # 1. Seal hardcoded PROSPECTIVE_FORECAST BEFORE reading external files or executing!
    prospective_sha = sha256_bytes(canonical_json_bytes(PROSPECTIVE_FORECAST))
    print(f"[R39C-W1] Prospective forecast SHA-256: {prospective_sha}", flush=True)

    # 2. Built-in NFF-LAW-2c+ AST self-audit
    self_audit = self_audit_nff_law_2c(SCRIPT_PATH)
    print("[R39C-W1] Self-audit NFF-LAW-2c+: PASS (0 violations)", flush=True)

    # 3. Build working prime bank + execute all mandatory hard guards
    prime_bank = build_prime_bank_pure_addition(BANK_PRIME_LIMIT)
    guards = run_all_hard_guards(prime_bank)
    t1 = time.perf_counter()
    print(
        f"[R39C-W1] Prime bank ({len(prime_bank)} primes) & all hard guards (FLK/V21/W2W/G2/inv3D) "
        f"verified in {t1 - t0:.2f}s",
        flush=True,
    )

    # 4. Read SQL & Rust library (read-only, AFTER sealing prospective forecast)
    sql_data = parse_allgaps_sql(ALLGAPS_SQL_PATH)
    rust_lib = load_rust_geode_lib_readonly(RUST_SO_PATH)

    # 5. Sub-R1A
    sub_r1a = run_sub_r1a(rust_lib, sql_data, PROSPECTIVE_FORECAST)
    t2 = time.perf_counter()
    print(
        f"[R39C-W1] Sub-R1A complete in {t2 - t1:.2f}s "
        f"(CK_PARITY_10=10/10, 19# M=128 P(540)={sub_r1a['wheel_19p_m128_k32']['floor_g_540']}, "
        f"30/50 exact strict, 86/820 exact total, 0/820 viol, DT_64 2^26 P(540)=67108325)",
        flush=True,
    )

    # 6. Sub-R1B
    sub_r1b = run_sub_r1b(prime_bank, sql_data, PROSPECTIVE_FORECAST)
    t3 = time.perf_counter()
    print(
        f"[R39C-W1] Sub-R1B complete in {t3 - t2:.2f}s "
        f"(0 soundness viol, zero-sieve 1M L3=77782 exact, "
        f"GAP-GUARD-01 H>={sub_r1b['part_b_crt_moment_only_gap_guards']['GAP_GUARD_01_microtile_64_crossover_H']}, "
        f"GAP-GUARD-02 Q_cut>={sub_r1b['part_b_crt_moment_only_gap_guards']['GAP_GUARD_02_macrowave_13p_d3_crossover_Q_cut']})",
        flush=True,
    )

    # 7. Sub-R1C
    sub_r1c, law12_by_g = run_sub_r1c(prime_bank, sql_data, PROSPECTIVE_FORECAST)
    t4 = time.perf_counter()
    print(
        f"[R39C-W1] Sub-R1C complete in {t4 - t3:.2f}s "
        f"(env 787/787 & 786/787, W1S late slope={sub_r1c['pade_flog_slope_convergence']['W_1S_late_802_1584_dec']}, "
        f"dyadic mean={sub_r1c['post_transient_g500p_summary']['dyadic_mean_dec']}, "
        f"g=1586 G7 pincer certified)",
        flush=True,
    )

    # 8. Sub-R1D
    sub_r1d = run_sub_r1d(prime_bank, sql_data, law12_by_g, PROSPECTIVE_FORECAST)
    t5 = time.perf_counter()
    rep11 = sub_r1d["repaired_script_11_control_prime_denominator"]["repaired_per_slot_K_over_H_minus_T_minus_P_over_2H"]
    print(
        f"[R39C-W1] Sub-R1D complete in {t5 - t4:.2f}s "
        f"(repaired 11 slot={rep11['mean_dec']}, t={rep11['t_stat_dec']}, pos={rep11['positive_rows']}/787; "
        f"G5 +424/+162/+200 exact; 14-species verified)",
        flush=True,
    )

    # 9. Shared Cross-Check Contract (CROSSCHECK_R39C_V22_5)
    dt_26 = next(r for r in sub_r1a["dt_parity_64_horizons"]["rows"] if r["horizon_H"] == 67108864)
    m128 = sub_r1a["wheel_19p_m128_k32"]
    h1m = sub_r1a["helpc_13p_1m_geode_parity"]
    crosscheck_r39c_v22_5: Dict[str, Any] = {
        "CK_PARITY_10": {
            "all_10_v21_5_landmarks_exact": sub_r1a["ck_parity_10_landmarks"]["all_10_exact"],
            "wheel_19p_m16_g540": sub_r1a["wheel_19p_m16_k32"]["floor_g_540"],
            "wheel_19p_m128_P_540": m128["floor_g_540"],
            "wheel_19p_m128_P_1586": m128["floor_g_1586"],
            "wheel_19p_m128_exact_154_210_282": [
                m128["floor_g_154"],
                m128["floor_g_210"],
                m128["floor_g_282"],
            ],
            "wheel_19p_m128_strict_improved": m128["strict_records_improved_over_prior"],
            "wheel_19p_m128_strict_exact": m128["strict_records_exact_hits"],
            "wheel_19p_m128_all_820_exact": m128["all_820_exact_hits"],
            "violations_820": m128["violations_even_820"],
        },
        "DT_PARITY_64": {
            "all_horizons_exact": sub_r1a["dt_parity_64_horizons"]["all_horizons_exact"],
            "tile_ceilings_20_24_26": [
                r["tile_ceiling"] for r in sub_r1a["dt_parity_64_horizons"]["rows"]
            ],
            "horizon_2_26_P_540": dt_26["floor_P_540"],
            "horizon_2_26_tail_events": dt_26["tail_events"],
            "horizon_2_26_certificate_intervals": dt_26["certificate_intervals"],
            "sublinear_zero_sieve_1M_L3": sub_r1b["part_b_zero_sieve_sublinear_sliver_D_L3"]["full_1M_horizon_check"]["L3_zero_sieve"],
            "GAP_GUARD_01_microtile_64_crossover_H": sub_r1b["part_b_crt_moment_only_gap_guards"]["GAP_GUARD_01_microtile_64_crossover_H"],
            "GAP_GUARD_02_macrowave_13p_d3_crossover_Q_cut": sub_r1b["part_b_crt_moment_only_gap_guards"]["GAP_GUARD_02_macrowave_13p_d3_crossover_Q_cut"],
        },
        "GEODE_ZERO_VIOL": {
            "g1_g3_g4_helpc_1m_violations": h1m["violations"],
            "g4_13p_nibble_bytes": h1m["nibble_bytes_per_wave"],
            "g1_1m_exact_primes_L7_U6": [h1m["exact_primes_gt13"], h1m["g7_lb"], h1m["g6_ub"]],
            "g3_1m_shift_lift_1s_2s": [h1m["g_m1_d6_lb"], h1m["g_m2_d7_lb"]],
            "g2_g5_bonf_safety_guard_passed": guards["g2_g5_bonf_safety_guard"]["passed"],
            "g2_p5_2d_violations": guards["g2_g5_bonf_safety_guard"]["p5_2d_violations"],
            "g7_bench35_pincer_certified": sub_r1c["g7_quartic_bench_u_minus_2lnu_35"]["rational_pincer_certified"],
            "g7_g1586_all_regimes_pincer_certified": all(
                bool(v["rational_pincer_certified"])
                for v in sub_r1c["prospective_g_1586_inversion"]["W_1S_g7_quartic_regimes"].values()
            ),
            "sub_r1b_geode_dt_soundness_violations": (
                sub_r1b["part_a_exact_moment_13p_waves"]["soundness_violations"]
                + sub_r1b["part_a_tile64_comparison_H262144"]["soundness_violations"]
            ),
        },
        "RSC_11_AND_LAW12_PARITY": {
            "script_11_unique_T_787": sub_r1d["repaired_script_11_control_prime_denominator"]["unique_T_recovered"],
            "script_11_repaired_slot_mean_dec": rep11["mean_dec"],
            "script_11_repaired_slot_t_dec": rep11["t_stat_dec"],
            "script_11_repaired_slot_pos_787": rep11["positive_rows"],
            "script_12_env_m5_p4_pass": sub_r1c["exact_rational_dyadic_envelopes"]["m5_p4_pass"],
            "script_12_env_m5_p2_pass": sub_r1c["exact_rational_dyadic_envelopes"]["m5_p2_pass"],
            "script_12_W1S_late_slope_dec": sub_r1c["pade_flog_slope_convergence"]["W_1S_late_802_1584_dec"],
            "script_12_post_dyadic_mean_dec": sub_r1c["post_transient_g500p_summary"]["dyadic_mean_dec"],
            "script_12_post_dyadic_std_dec": sub_r1c["post_transient_g500p_summary"]["dyadic_std_dec"],
            "script_12_max_vs_nonmax_shift_dec": sub_r1c["post_transient_g500p_summary"]["maximal_vs_nonmaximal"]["early_arrival_shift_nats_dec"],
            "script_12_re_audited_ols_repaired_slot_rmse_dec": sub_r1d["re_audited_script_12_shielding_transient_audit"]["exact_bareiss_5x5_ols_side_by_side"]["repaired_d_K_per_slot"]["rmse_nats_dec"],
            "g_1586_dyadic_surviving_envelope": sub_r1c["prospective_g_1586_inversion"]["dyadic_B1_inversion"]["surviving_envelope_above_v21_5_floor"],
            "g5_sharp_p2_free_labels_199_307_397": [
                c["free_prime_labels_recovered"]
                for c in sub_r1d["g5_sharp_p2_onset_and_eft_1step_density"]["cases"]
            ],
        },
    }

    # Verify every OP_RECEIPTS entry is strictly positive int (NOT bool)
    for k_op, v_op in OP_RECEIPTS.items():
        assert isinstance(v_op, int) and (not isinstance(v_op, bool)) and v_op > 0, (k_op, v_op)

    # Verify PROSPECTIVE_FORECAST was untouched
    assert sha256_bytes(canonical_json_bytes(PROSPECTIVE_FORECAST)) == prospective_sha

    results: Dict[str, Any] = {
        "CROSSCHECK_R39C_V22_5": crosscheck_r39c_v22_5,
        "hard_guards_and_native_eft_checks": guards,
        "sub_r1a_quotient_ray_ck_and_dt_parity": sub_r1a,
        "sub_r1b_symbolic_geode_dt_and_gap_guards": sub_r1b,
        "sub_r1c_symbolic_dyadic_law12_and_g1586_g7": sub_r1c,
        "sub_r1d_repaired_rsc11_reaudited_law12_g5_species14": sub_r1d,
        "checks": {
            "self_audit_nff_law_2c_passed": bool(self_audit["audit_passed"]),
            "flk_v21_guard_01_passed": bool(guards["flk_v21_guard_01"]["passed"]),
            "flk_v21_guard_02_passed": bool(guards["flk_v21_guard_02"]["passed"]),
            "w2w_guard_01_passed": bool(guards["w2w_guard_01"]["passed"]),
            "g2_g5_bonf_safety_guard_passed": bool(guards["g2_g5_bonf_safety_guard"]["passed"]),
            "half1_inv3D_and_24M5_passed": bool(guards["half1_inv3D_and_24M5"]["passed"]),
            "sub_r1a_ck_parity_10_exact": bool(sub_r1a["ck_parity_10_landmarks"]["all_10_exact"]),
            "sub_r1a_19p_m128_zero_violations_and_stretch_parity": bool(
                m128["violations_even_820"] == 0
                and m128["plateau_540_exact"]
                and m128["plateau_1586_exact"]
                and m128["strict_records_exact_hits"] == 30
                and m128["all_820_exact_hits"] == 86
                and m128["strict_records_improved_over_prior"] == 44
                and m128["stretch_json_50_records_exact_match"]
            ),
            "sub_r1a_dt_parity_64_and_helpc_1m_exact": bool(
                sub_r1a["dt_parity_64_horizons"]["all_horizons_exact"]
                and h1m["violations"] == 0
                and h1m["nibble_bytes_per_wave"] == 2880
                and h1m["g7_lb"] == 78492
                and h1m["g6_ub"] == 78492
            ),
            "sub_r1b_geode_dt_zero_soundness_violations": bool(
                sub_r1b["part_a_exact_moment_13p_waves"]["soundness_violations"] == 0
                and sub_r1b["part_a_tile64_comparison_H262144"]["soundness_violations"] == 0
                and sub_r1b["part_b_zero_sieve_sublinear_sliver_D_L3"]["all_5_sample_waves_exact_parity"]
                and sub_r1b["part_b_faulhaber_and_delta_d_verification"]["delta_d_pure_addition_sweep_exact"]
            ),
            "sub_r1c_law12_dyadic_and_g7_1586_certified": bool(
                sub_r1c["first_incidence_vs_sql_820_exact_parity"]
                and sub_r1c["exact_rational_dyadic_envelopes"]["m5_p4_pass"] == 787
                and sub_r1c["exact_rational_dyadic_envelopes"]["m5_p2_pass"] == 786
                and sub_r1c["g7_quartic_bench_u_minus_2lnu_35"]["rational_pincer_certified"]
                and sub_r1c["prospective_g_1586_inversion"]["dyadic_B1_inversion"]["envelope_endpoints_certified_exact"]
            ),
            "sub_r1d_repaired_11_reaudited_12_g5_species14_ok": bool(
                sub_r1d["repaired_script_11_control_prime_denominator"]["unique_T_recovered"] == 787
                and rep11["positive_rows"] == 776
                and sub_r1d["g5_sharp_p2_onset_and_eft_1step_density"]["all_free_label_counts_exact"]
                and sub_r1d["g3_shift_lift_and_uncollapsed_14_species"]["g3_shift_lift_nonpositivity_verified"]
            ),
            "prospective_forecast_unmodified": (
                sha256_bytes(canonical_json_bytes(PROSPECTIVE_FORECAST)) == prospective_sha
            ),
        },
    }
    all_checks_ok = all(bool(v) for v in results["checks"].values())
    assert all_checks_ok
    results_sha = sha256_bytes(canonical_json_bytes(results))

    receipt: Dict[str, Any] = {
        "worker": "worker_r1",
        "run": "Run39C",
        "stage": "Stage 2 NFF-LAW-2c+ Geode-HELPc Quotient-Ray & Gap-Evolution Lab",
        "all_checks_ok": all_checks_ok,
        "self_audit_nff_law_2c": self_audit,
        "native_operator_receipts": dict(OP_RECEIPTS),
        "prospective_forecast": PROSPECTIVE_FORECAST,
        "prospective_forecast_sha256": prospective_sha,
        "results": results,
        "results_sha256": results_sha,
    }
    assert_zero_floats_in_obj(receipt)

    RECEIPT_PATH.write_text(
        json.dumps(receipt, indent=2, sort_keys=True, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )

    total_sec = time.perf_counter() - t0
    rec_bytes, rec_sha = sha256_file(RECEIPT_PATH)
    print(f"[R39C-W1] Receipt written: {RECEIPT_PATH.name} ({rec_bytes} bytes, sha256={rec_sha})", flush=True)
    print(f"[R39C-W1] Canonical results_sha256: {results_sha}", flush=True)
    print(f"[R39C-W1] Total elapsed time: {total_sec:.2f}s", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
