#!/usr/bin/env python3
"""
Mission P5-RH-ABEL2-SAWTOOTH (`v3.31-research`):
Direct Original RH `#148` Inter-Block Backward Abel-2 + `FLogPLogGLogCurves.curve_abel_sign`
+ `GEM-04` Flicker Sawtooth + `GEM-06` Euler-Log Inter-Block Coherence + `GEM-07b` AdaptiveBank Wave-Shear.

Strict Isolation & `NFF-LAW-2c` Hygiene Contract:
  - Writes ONLY `receipt_rh_abel2_sawtooth.json` inside `v3_31_DirectRH_Abel2_Sawtooth_Lab/`.
  - Optional C++17 exact Space-#1 acceleration helper compiled strictly in `/tmp/v331_rh_abel2/`.
  - ZERO JSON float literals anywhere in the receipt (exact rationals as `"num/den"` strings,
    analytic values as fixed-precision exact decimal strings).
  - ZERO `.lean` edits, ZERO `.csv`, ZERO `__pycache__`, ZERO `math.gcd`, ZERO 3-arg `pow(a, b, m)`,
    ZERO inline Euclidean `while` loops, ZERO variable-step slices, ZERO flat `lpf`/`spf` tables.
"""
from __future__ import annotations

from bisect import bisect_right
import cmath
from decimal import Decimal, localcontext
from fractions import Fraction
import json
import math
from pathlib import Path
import subprocess
import sys
from typing import Any, Dict, List, Sequence, Tuple

REPO_ROOT = Path("/home/nothideokuze/NewMagik/ExactFlickerTheorem")
PYTHON_LIB_ROOT = REPO_ROOT / "Python"
if str(PYTHON_LIB_ROOT) not in sys.path:
    sys.path.insert(0, str(PYTHON_LIB_ROOT))

from eft_kernel_lib.engines.v328_receiver_primitives import (  # noqa: E402
    quintic_outward_w5_rat,
    x_strict_horizon,
)
from eft_kernel_lib.engines.v329_receiver_primitives import (  # noqa: E402
    backward_abel2_weights,
)
from eft_kernel_lib.ref.space_access import EFTSpace  # noqa: E402
from eft_kernel_lib.ref.spec_contracts import isqrt_exact  # noqa: E402

LAB_DIR = REPO_ROOT / "research" / "v3_31_DirectRH_Abel2_Sawtooth_Lab"
RECEIPT_PATH = LAB_DIR / "receipt_rh_abel2_sawtooth.json"
SPACE1_DIR = Path("/home/nothideokuze/NewMagik/EFT_Precomputed_Space/space1_coordinate_grid")
SCRATCH_DIR = Path("/tmp/v331_rh_abel2")

HEIGHTS: Tuple[Tuple[str, float], ...] = (
    ("t_14p134725", 14.134725),
    ("t_100", 100.0),
    ("t_1000", 1000.0),
    ("t_7500p520759", 7500.520759),
    ("t_15000", 15000.0),
    ("t_25000", 25000.0),
)
SIGMAS: Tuple[Tuple[str, float], ...] = (
    ("0.52", 0.52),
    ("0.55", 0.55),
    ("0.60", 0.60),
    ("0.75", 0.75),
)

TWO_PI = 2.0 * math.pi
LOG_PI = math.log(math.pi)
HALF_LOG_2PI = 0.5 * math.log(TWO_PI)
PI_QUARTER = 0.25 * math.pi

STIRLING_COEFFS: Tuple[float, ...] = (
    1.0 / 12.0,
    -1.0 / 360.0,
    1.0 / 1260.0,
    -1.0 / 1680.0,
    1.0 / 1188.0,
    -691.0 / 360360.0,
    1.0 / 156.0,
)


# ---------------------------------------------------------------------------
# 0. Zero-Float Receipt Formatting & Validation
# ---------------------------------------------------------------------------


def fmt_rat(q: Fraction) -> str:
    return f"{q.numerator}/{q.denominator}"


def fmt_dec(x: float, places: int = 10) -> str:
    if not math.isfinite(x):
        raise ValueError(f"Non-finite analytic value: {x}")
    if x == 0.0:
        x = 0.0
    s = f"{x:.{places}f}"
    if s.startswith("-0.") and set(s[3:]) == {"0"}:
        s = s[1:]
    return s


def fmt_sci(x: float, sig: int = 6) -> str:
    if not math.isfinite(x):
        raise ValueError(f"Non-finite analytic value: {x}")
    if x == 0.0:
        x = 0.0
    return f"{x:.{sig}e}"


def assert_no_json_floats(obj: Any, path: str = "$") -> None:
    if isinstance(obj, float):
        raise TypeError(f"Forbidden raw JSON float at {path}: {obj!r}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            assert_no_json_floats(v, f"{path}.{k}")
    elif isinstance(obj, (list, tuple)):
        for idx, v in enumerate(obj):
            assert_no_json_floats(v, f"{path}[{idx}]")


class OpCounter:
    def __init__(self) -> None:
        self.counts: Dict[str, int] = {}

    def inc(self, key: str, delta: int = 1) -> None:
        self.counts[key] = self.counts.get(key, 0) + int(delta)

    def as_sorted_positive(self) -> Dict[str, int]:
        return {k: v for k, v in sorted(self.counts.items()) if v > 0}


# ---------------------------------------------------------------------------
# 1. Exact Pure-Q FLog / PLog Hyperbola Splines (`RationalPatch.lean` Verbatim)
# ---------------------------------------------------------------------------


def inv_pulse(x: int, d: int) -> int:
    return x // d - (x - 1) // d


def build_native_rulers(size: int, ops: OpCounter) -> Dict[str, List[int]]:
    """Build exact `factorialRuler`, `primorialRuler`, `squareRuler` marks via inverse pulses."""
    facts = [1]
    wheels = [1]
    bank: List[int] = []
    for k in range(1, size + 1):
        facts.append(facts[-1] * k)
        w = wheels[-1]
        cand = 2
        while True:
            t_w, r_s = divmod(cand, w)
            x_addr = w * t_w + r_s
            if all(1 - inv_pulse(x_addr, p) == 1 for p in bank):
                ops.inc("inv_pulse_ruler_checks", len(bank) if bank else 1)
                break
            ops.inc("inv_pulse_ruler_checks", len(bank))
            cand += 1
        bank.append(cand)
        wheels.append(w * cand)
        ops.inc("stage_primorial_marks")
    return {
        "fLogQ": facts,
        "pLogQ": wheels,
        "sqFlogQ": [m * m for m in facts],
        "sqPlogQ": [m * m for m in wheels],
    }


def rung_patch_q(marks: Sequence[int], k: int) -> Tuple[Fraction, Fraction, Fraction]:
    """Verbatim `RationalPatch.patch` over `Q`."""
    w = Fraction(marks[k + 1] - marks[k])
    v = Fraction(marks[k + 2] - marks[k + 1])
    a = Fraction(2, 2 * int(w) - 1) - Fraction(1, int(w))
    b = Fraction(1, int(w)) - Fraction(2, 2 * int(v) - 1)
    return w, a, b


def curve_q(marks: Sequence[int], x: Fraction, ops: OpCounter) -> Tuple[int, Fraction, Fraction]:
    """Return `(step_k, chordQ, curveQ)` at rational `x >= 1` (`RungContinuity.curve`)."""
    if x < 1:
        raise ValueError("curve_q requires x >= 1")
    x_floor = x.numerator // x.denominator
    k = bisect_right(marks, x_floor) - 1
    w, a, b = rung_patch_q(marks, k)
    s = x - Fraction(marks[k])
    mix = a * s + b * (w - s)
    chord = Fraction(k) + s / w
    val = chord + (a * b * s * (w - s)) / mix
    ops.inc("curve_q_evals")
    return k, chord, val


def tangent_q(marks: Sequence[int], x: Fraction, ops: OpCounter) -> Fraction:
    """Verbatim `RationalPatch.tangentQ` at rational `x >= 1`."""
    x_floor = x.numerator // x.denominator
    k = bisect_right(marks, x_floor) - 1
    w, a, b = rung_patch_q(marks, k)
    s = x - Fraction(marks[k])
    mix = a * s + b * (w - s)
    ops.inc("tangent_q_evals")
    return Fraction(1) / w + a * b * (b * (w - s) * (w - s) - a * s * s) / (mix * mix)


def second_diff_sign(v0: Fraction, v1: Fraction, v2: Fraction) -> str:
    d2 = v0 - 2 * v1 + v2
    if d2 < 0:
        return "negative"
    if d2 > 0:
        return "positive"
    return "zero"


def run_part1_curve_abel_and_ring_decimal(ops: OpCounter) -> Dict[str, Any]:
    rulers = build_native_rulers(18, ops)

    # 1A. Integer stride (s=1, d=1) scan up to N = 5042 (crossing 7! = 5040 and 5# = 2310)
    int_scan_N = 5042
    int_scan_results: Dict[str, Any] = {}
    for name in ("fLogQ", "pLogQ", "sqFlogQ", "sqPlogQ"):
        marks = rulers[name]
        counts_step = {"negative": 0, "zero": 0, "positive": 0}
        counts_chord = {"negative": 0, "zero": 0, "positive": 0}
        counts_curve = {"negative": 0, "zero": 0, "positive": 0}
        max_curve_d2: Fraction | None = None
        min_curve_d2: Fraction | None = None
        hist: List[Tuple[Fraction, Fraction, Fraction]] = []
        for x_i in range(1, int_scan_N + 1):
            k_i, ch_i, cu_i = curve_q(marks, Fraction(x_i), ops)
            hist.append((Fraction(k_i), ch_i, cu_i))
            if len(hist) == 3:
                counts_step[second_diff_sign(hist[0][0], hist[1][0], hist[2][0])] += 1
                counts_chord[second_diff_sign(hist[0][1], hist[1][1], hist[2][1])] += 1
                d2_c = hist[0][2] - 2 * hist[1][2] + hist[2][2]
                counts_curve[second_diff_sign(hist[0][2], hist[1][2], hist[2][2])] += 1
                if max_curve_d2 is None or d2_c > max_curve_d2:
                    max_curve_d2 = d2_c
                if min_curve_d2 is None or d2_c < min_curve_d2:
                    min_curve_d2 = d2_c
                hist.pop(0)
        ops.inc("curve_abel_sign_int_triples", int_scan_N - 2)
        int_scan_results[name] = {
            "range_end": int_scan_N,
            "triples": int_scan_N - 2,
            "smooth_curve_d2_counts": counts_curve,
            "chord_control_d2_counts": counts_chord,
            "raw_step_0xFF10_d2_counts": counts_step,
            "all_smooth_strictly_negative": counts_curve["negative"] == (int_scan_N - 2),
            "raw_step_stutters_positive_0xFF10": counts_step["positive"] > 0,
            "max_smooth_d2_exact": fmt_rat(max_curve_d2 if max_curve_d2 is not None else Fraction(0)),
            "min_smooth_d2_exact": fmt_rat(min_curve_d2 if min_curve_d2 is not None else Fraction(0)),
        }

    # 1B. Rational stride progressions (crossing multiple knots)
    rat_strides: List[Tuple[str, Fraction, Fraction, int]] = [
        ("s1_d1_over_3", Fraction(1), Fraction(1, 3), 240),
        ("s3_over_2_d2_over_5", Fraction(3, 2), Fraction(2, 5), 240),
        ("s17_over_7_d5_over_11", Fraction(17, 7), Fraction(5, 11), 240),
        ("s20_d13_over_7", Fraction(20), Fraction(13, 7), 240),
        ("s115_d7_over_3", Fraction(115), Fraction(7, 3), 240),
    ]
    rat_stride_results: Dict[str, Any] = {}
    for label, s0, step_d, n_triples in rat_strides:
        per_ruler: Dict[str, Any] = {}
        for name in ("fLogQ", "pLogQ"):
            marks = rulers[name]
            neg_cnt = 0
            step_pos_cnt = 0
            worst_d2: Fraction | None = None
            vals = [curve_q(marks, s0 + j * step_d, ops) for j in range(n_triples + 2)]
            for j in range(n_triples):
                d2_c = vals[j][2] - 2 * vals[j + 1][2] + vals[j + 2][2]
                if d2_c < 0:
                    neg_cnt += 1
                if worst_d2 is None or d2_c > worst_d2:
                    worst_d2 = d2_c
                d2_step = vals[j][0] - 2 * vals[j + 1][0] + vals[j + 2][0]
                if d2_step > 0:
                    step_pos_cnt += 1
            ops.inc("curve_abel_sign_rat_triples", n_triples)
            per_ruler[name] = {
                "triples": n_triples,
                "all_strictly_negative": neg_cnt == n_triples,
                "negative_count": neg_cnt,
                "raw_step_positive_stutters": step_pos_cnt,
                "max_d2_exact": fmt_rat(worst_d2 if worst_d2 is not None else Fraction(0)),
            }
        rat_stride_results[label] = {
            "s": fmt_rat(s0),
            "d": fmt_rat(step_d),
            "rulers": per_ruler,
        }

    # 1C. Exact `curve_abel_boundary` two-step Abel inequality (`AnalyticCurveBridge.lean:166`)
    abel_boundary_checks: Dict[str, Any] = {}
    N_ab = 80
    # Nonnegative prefix B(j) = (j + 1)^2 + 3, A(j) = B(j+1) - B(j) = 2j + 3
    B_seq = [Fraction((j + 1) * (j + 1) + 3) for j in range(N_ab + 2)]
    A_seq = [B_seq[j + 1] - B_seq[j] for j in range(N_ab + 1)]
    for name in ("fLogQ", "pLogQ"):
        marks = rulers[name]
        K_seq = [curve_q(marks, Fraction(2) + j * Fraction(3, 5), ops)[2] for j in range(N_ab + 2)]
        lhs = sum((A_seq[j + 1] - A_seq[j]) * K_seq[j + 2] for j in range(N_ab))
        rhs_bdry = (
            A_seq[N_ab] * K_seq[N_ab + 1]
            - A_seq[0] * K_seq[1]
            + B_seq[N_ab] * (K_seq[N_ab] - K_seq[N_ab + 1])
            - B_seq[0] * (K_seq[0] - K_seq[1])
        )
        interior_defect = sum(B_seq[j] * (K_seq[j] - 2 * K_seq[j + 1] + K_seq[j + 2]) for j in range(N_ab))
        ops.inc("curve_abel_boundary_exact_checks")
        abel_boundary_checks[name] = {
            "N": N_ab,
            "exact_identity_lhs_eq_rhs_plus_interior": (lhs == rhs_bdry + interior_defect),
            "interior_strictly_negative": interior_defect < 0,
            "lhs_lt_rhs_boundary": lhs < rhs_bdry,
            "interior_defect_decimal": fmt_dec(float(interior_defect), 12),
            "lhs_decimal": fmt_dec(float(lhs), 12),
            "rhs_boundary_decimal": fmt_dec(float(rhs_bdry), 12),
        }

    # 1D. High-precision (48-digit Decimal) `#084 + #159` Unified Smoothed Abel-Saddle Ring Identity
    # Verified on both mu-ring and #148 squarefree-absorbed ring for w_5, fLogQ, pLogQ, and raw step weights.
    ring_decimal_checks = verify_ring_identity_high_prec_decimal(rulers, ops)

    all_ok = (
        all(r["all_smooth_strictly_negative"] and r["raw_step_stutters_positive_0xFF10"] for r in int_scan_results.values())
        and all(
            per["all_strictly_negative"]
            for row in rat_stride_results.values()
            for per in row["rulers"].values()
        )
        and all(
            v["exact_identity_lhs_eq_rhs_plus_interior"] and v["interior_strictly_negative"] and v["lhs_lt_rhs_boundary"]
            for v in abel_boundary_checks.values()
        )
        and ring_decimal_checks["all_under_1e_30"]
    )
    return {
        "integer_stride_scan": int_scan_results,
        "rational_stride_scans": rat_stride_results,
        "curve_abel_boundary_checks": abel_boundary_checks,
        "unified_ring_high_prec_decimal": ring_decimal_checks,
        "part1_ok": all_ok,
    }


def _bernoulli_even_q(max_k: int) -> List[Fraction]:
    n_max = 2 * max_k
    a_tbl: List[Fraction] = []
    out: List[Fraction] = []
    for m in range(n_max + 1):
        a_tbl.append(Fraction(1, m + 1))
        for j in range(m, 0, -1):
            a_tbl[j - 1] = j * (a_tbl[j - 1] - a_tbl[j])
        if m >= 2 and (m % 2 == 0):
            out.append(a_tbl[0])
    return out


def _dec_cos_sin(x: Decimal, pi_d: Decimal) -> Tuple[Decimal, Decimal]:
    two_pi = Decimal(2) * pi_d
    q = (x / two_pi).to_integral_value()
    r = x - q * two_pi
    if r > pi_d:
        r -= two_pi
    elif r < -pi_d:
        r += two_pi
    r2 = r * r
    c_acc = Decimal(1)
    c_term = Decimal(1)
    s_acc = r
    s_term = r
    n = 1
    eps = Decimal("1e-56")
    while abs(c_term) > eps or abs(s_term) > eps:
        c_term = -c_term * r2 / Decimal((2 * n - 1) * (2 * n))
        c_acc += c_term
        s_term = -s_term * r2 / Decimal((2 * n) * (2 * n + 1))
        s_acc += s_term
        n += 1
    return c_acc, s_acc


def _dec_pi(prec: int = 64) -> Decimal:
    with localcontext() as ctx:
        ctx.prec = prec + 12

        def atan_inv(m: int) -> Decimal:
            m2 = Decimal(m * m)
            term = Decimal(1) / Decimal(m)
            acc = term
            k = 1
            while True:
                term = -term / m2
                add = term / Decimal(2 * k + 1)
                if add == 0:
                    break
                acc += add
                k += 1
            return acc

        val = Decimal(4) * (Decimal(4) * atan_inv(5) - atan_inv(239))
    with localcontext() as ctx:
        ctx.prec = prec
        return +val


def _c_mul(a: Tuple[Decimal, Decimal], b: Tuple[Decimal, Decimal]) -> Tuple[Decimal, Decimal]:
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def _c_add(a: Tuple[Decimal, Decimal], b: Tuple[Decimal, Decimal]) -> Tuple[Decimal, Decimal]:
    return (a[0] + b[0], a[1] + b[1])


def _c_sub(a: Tuple[Decimal, Decimal], b: Tuple[Decimal, Decimal]) -> Tuple[Decimal, Decimal]:
    return (a[0] - b[0], a[1] - b[1])


def _c_div(a: Tuple[Decimal, Decimal], b: Tuple[Decimal, Decimal]) -> Tuple[Decimal, Decimal]:
    den = b[0] * b[0] + b[1] * b[1]
    return ((a[0] * b[0] + a[1] * b[1]) / den, (a[1] * b[0] - a[0] * b[1]) / den)


def _c_abs(a: Tuple[Decimal, Decimal]) -> Decimal:
    return (a[0] * a[0] + a[1] * a[1]).sqrt()


def _c_pow_nat_neg_s(n: int, s: Tuple[Decimal, Decimal], pi_d: Decimal) -> Tuple[Decimal, Decimal]:
    if n == 1:
        return (Decimal(1), Decimal(0))
    ln_n = Decimal(n).ln()
    mag = (-s[0] * ln_n).exp()
    c_ang, s_ang = _dec_cos_sin(-s[1] * ln_n, pi_d)
    return (mag * c_ang, mag * s_ang)


def zeta_decimal(sig_str: str, t_str: str, prec: int = 58) -> Tuple[Decimal, Decimal]:
    """High-precision pure-Decimal Euler-Maclaurin Riemann zeta(s) (`< 1e-42` at t <= 100)."""
    b_even = _bernoulli_even_q(18)
    with localcontext() as ctx:
        ctx.prec = prec
        pi_d = _dec_pi(prec)
        s = (Decimal(sig_str), Decimal(t_str))
        N = max(64, int(abs(float(t_str)) * 0.7) + 48)
        acc = (Decimal(0), Decimal(0))
        for n in range(1, N):
            acc = _c_add(acc, _c_pow_nat_neg_s(n, s, pi_d))
        ns = _c_pow_nat_neg_s(N, s, pi_d)
        acc = _c_add(acc, (Decimal("0.5") * ns[0], Decimal("0.5") * ns[1]))
        s_m1 = (s[0] - Decimal(1), s[1])
        acc = _c_add(acc, _c_div((Decimal(N) * ns[0], Decimal(N) * ns[1]), s_m1))
        inv_n = Decimal(1) / Decimal(N)
        inv_n2 = inv_n * inv_n
        term = _c_mul(s, (ns[0] * inv_n, ns[1] * inv_n))
        fact = Decimal(2)
        for k, bq in enumerate(b_even, start=1):
            coef = Decimal(bq.numerator) / (Decimal(bq.denominator) * fact)
            acc = _c_add(acc, (coef * term[0], coef * term[1]))
            f1 = (s[0] + Decimal(2 * k - 1), s[1])
            f2 = (s[0] + Decimal(2 * k), s[1])
            term = _c_mul(_c_mul(term, f1), f2)
            term = (term[0] * inv_n2, term[1] * inv_n2)
            fact *= Decimal((2 * k + 1) * (2 * k + 2))
        return acc


def verify_ring_identity_high_prec_decimal(
    rulers: Dict[str, List[int]], ops: OpCounter
) -> Dict[str, Any]:
    """Verify exact `#084 + #159` Unified Smoothed Abel-Saddle Ring Identity to `< 1e-30`."""
    sp = EFTSpace()
    cases = [
        ("t_14p134725_sig_0.52", "0.52", "14.134725", 3),
        ("t_100_sig_0.52", "0.52", "100.0", 16),
    ]
    out_cases: Dict[str, Any] = {}
    max_err = Decimal(0)
    with localcontext() as ctx:
        ctx.prec = 56
        pi_d = _dec_pi(56)
        for label, sig_s, t_s, k_hor in cases:
            x0 = x_strict_horizon(k_hor)
            xe = (3 * x0) // 2
            se = isqrt_exact(xe)
            qm = xe // (se + 1)
            s = (Decimal(sig_s), Decimal(t_s))
            s2 = (Decimal(2) * s[0], Decimal(2) * s[1])
            zs = zeta_decimal(sig_s, t_s, 58)
            z2s = zeta_decimal(str(Decimal(2) * Decimal(sig_s)), str(Decimal(2) * Decimal(t_s)), 58)
            rpx = _c_div(zs, z2s)

            # Build exact Space #1 mu and lambda up to xe
            mu_d = [0] * (xe + 1)
            lam_d = [0] * (xe + 1)
            for n in range(1, xe + 1):
                rec = sp.cardinal(n)
                lv = -1 if (rec.big_omega & 1) else 1
                lam_d[n] = lv
                mu_d[n] = lv if (rec.small_omega == rec.big_omega) else 0
            ops.inc("space1_decimal_ring_reads", xe)

            # Precompute n^{-s} in 56-digit Decimal
            npows = [(Decimal(0), Decimal(0))] + [_c_pow_nat_neg_s(n, s, pi_d) for n in range(1, xe + 1)]

            # Construct exact rational weights on [1, xe]
            f0 = curve_q(rulers["fLogQ"], Fraction(x0), ops)[2]
            fe = curve_q(rulers["fLogQ"], Fraction(xe), ops)[2]
            p0 = curve_q(rulers["pLogQ"], Fraction(x0), ops)[2]
            pe = curve_q(rulers["pLogQ"], Fraction(xe), ops)[2]

            weight_tables: Dict[str, List[Decimal]] = {}
            for w_name in ("w5", "w_fLogQ_conv", "w_pLogQ_conv", "w5_o_fLogQ", "w5_o_pLogQ", "w_fLogQ_conc"):
                tbl = [Decimal(0)] * (xe + 1)
                for n in range(1, xe + 1):
                    if n <= x0:
                        wq = Fraction(1)
                    elif n >= xe:
                        wq = Fraction(0)
                    else:
                        if w_name == "w5":
                            wq = quintic_outward_w5_rat(Fraction(n - x0, xe - x0))
                        elif w_name == "w_fLogQ_conv":
                            fn = curve_q(rulers["fLogQ"], Fraction(n), ops)[2]
                            wq = Fraction(1) - (fn - f0) / (fe - f0)
                        elif w_name == "w_pLogQ_conv":
                            pn = curve_q(rulers["pLogQ"], Fraction(n), ops)[2]
                            wq = Fraction(1) - (pn - p0) / (pe - p0)
                        elif w_name == "w5_o_fLogQ":
                            fn = curve_q(rulers["fLogQ"], Fraction(n), ops)[2]
                            wq = quintic_outward_w5_rat((fn - f0) / (fe - f0))
                        elif w_name == "w5_o_pLogQ":
                            pn = curve_q(rulers["pLogQ"], Fraction(n), ops)[2]
                            wq = quintic_outward_w5_rat((pn - p0) / (pe - p0))
                        else:  # w_fLogQ_conc
                            fn_r = curve_q(rulers["fLogQ"], Fraction(xe + x0 - n), ops)[2]
                            wq = (fn_r - f0) / (fe - f0)
                    tbl[n] = Decimal(wq.numerator) / Decimal(wq.denominator)
                weight_tables[w_name] = tbl

            per_weight: Dict[str, Any] = {}
            for w_name, wtbl in weight_tables.items():
                for ring_name in ("mu_ring", "ring_148"):
                    if ring_name == "mu_ring":
                        c_sign = mu_d
                        q_mask = [1] * (xe + 1)
                        z_target = zs
                    else:
                        c_sign = lam_d
                        q_mask = [1 if mu_d[q] != 0 else 0 for q in range(xe + 1)]
                        z_target = rpx

                    # Z^{(w)}(s) = sum_{d=1}^{xe} c_sign[d] * d^{-s} * w(d)
                    Z_val = (Decimal(0), Decimal(0))
                    for d in range(1, xe + 1):
                        if c_sign[d] != 0 and wtbl[d] != 0:
                            fac = Decimal(c_sign[d]) * wtbl[d]
                            Z_val = _c_add(Z_val, (fac * npows[d][0], fac * npows[d][1]))

                    # E_Lower = sum_{d=1}^{se} c_sign[d] * d^{-s} * (z_target - sum_{q: q*d <= xe} q_mask[q]*q^{-s}*w(q*d))
                    E_low = (Decimal(0), Decimal(0))
                    for d in range(1, se + 1):
                        if c_sign[d] == 0:
                            continue
                        inner = (Decimal(0), Decimal(0))
                        for q in range(1, xe // d + 1):
                            if q_mask[q] != 0 and wtbl[q * d] != 0:
                                wqd = wtbl[q * d]
                                inner = _c_add(inner, (wqd * npows[q][0], wqd * npows[q][1]))
                        diff = _c_sub(z_target, inner)
                        cd = (Decimal(c_sign[d]) * npows[d][0], Decimal(c_sign[d]) * npows[d][1])
                        E_low = _c_add(E_low, _c_mul(cd, diff))

                    # E_Zone2 + E_Zone1 = (Z*z_target - 1) - E_low
                    z_prod_m1 = _c_sub(_c_mul(Z_val, z_target), (Decimal(1), Decimal(0)))
                    E_z2z1 = _c_sub(z_prod_m1, E_low)

                    # Harmonic partial sums H_q
                    H_q = [(Decimal(0), Decimal(0))] * (qm + 1)
                    for q in range(1, qm + 1):
                        if q_mask[q] != 0:
                            H_q[q] = _c_add(H_q[q - 1], npows[q])
                        else:
                            H_q[q] = H_q[q - 1]

                    # D_q = weightedTailSum I c w q for q = 1..qm+1
                    D_q = [(Decimal(0), Decimal(0))] * (qm + 2)
                    for q in range(1, qm + 2):
                        acc_d = (Decimal(0), Decimal(0))
                        for d in range(se + 1, xe + 1):
                            qd = q * d
                            if qd <= xe and c_sign[d] != 0 and wtbl[qd] != 0:
                                fac = Decimal(c_sign[d]) * wtbl[qd]
                                acc_d = _c_add(acc_d, (fac * npows[d][0], fac * npows[d][1]))
                        D_q[q] = acc_d

                    # smoothedBumpSum = sum_{q=1}^{qm} (z_target - H_q[q]) * (D_q[q] - D_q[q+1])
                    bump = (Decimal(0), Decimal(0))
                    for q in range(1, qm + 1):
                        bump = _c_add(bump, _c_mul(_c_sub(z_target, H_q[q]), _c_sub(D_q[q], D_q[q + 1])))

                    # T_saddle = (z_target - H_q[qm]) * D_q[1]
                    T_sad = _c_mul(_c_sub(z_target, H_q[qm]), D_q[1])
                    # T_Abel = sum_{q=2}^{qm} q_mask[q] * q^{-s} * (D_q[1] - D_q[q])
                    T_ab = (Decimal(0), Decimal(0))
                    for q in range(2, qm + 1):
                        if q_mask[q] != 0:
                            T_ab = _c_add(T_ab, _c_mul(npows[q], _c_sub(D_q[1], D_q[q])))

                    # Backward Abel-2 identity check
                    T_ab2 = _c_mul(_c_sub(H_q[qm], (Decimal(1), Decimal(0))), _c_sub(D_q[1], D_q[2]))
                    for q in range(2, qm):
                        T_ab2 = _c_add(T_ab2, _c_mul(_c_sub(H_q[qm], H_q[q]), _c_sub(D_q[q], D_q[q + 1])))

                    err_z2z1 = _c_abs(_c_sub(E_z2z1, _c_add(T_sad, T_ab)))
                    err_bump = _c_abs(_c_sub(bump, _c_add(T_sad, T_ab)))
                    err_ab2 = _c_abs(_c_sub(T_ab, T_ab2))
                    case_max = max(err_z2z1, err_bump, err_ab2)
                    if case_max > max_err:
                        max_err = case_max
                    ops.inc("decimal_ring_identity_checks")
                    per_weight[f"{w_name}__{ring_name}"] = {
                        "err_E_z2z1_vs_Tsad_plus_Tab": fmt_sci(float(err_z2z1), 4),
                        "err_bump_vs_Tsad_plus_Tab": fmt_sci(float(err_bump), 4),
                        "err_Tab_vs_Abel2_bwd": fmt_sci(float(err_ab2), 4),
                        "abs_T_saddle": fmt_dec(float(_c_abs(T_sad)), 10),
                        "abs_T_Abel": fmt_dec(float(_c_abs(T_ab)), 10),
                        "abs_R_ball": fmt_dec(float(_c_abs(z_prod_m1)), 10),
                    }
            out_cases[label] = {
                "k_hor": k_hor,
                "X_strict": x0,
                "X_end": xe,
                "S_end": se,
                "q_max": qm,
                "weights": per_weight,
            }
    return {
        "precision_digits": 56,
        "max_ring_identity_error": fmt_sci(float(max_err), 4),
        "all_under_1e_30": max_err < Decimal("1e-30"),
        "cases": out_cases,
    }


# ---------------------------------------------------------------------------
# 2. High-Height Native Zeta Engine (Saddle-Bisected Tilted Mellin AFE)
# ---------------------------------------------------------------------------

_LOG_CACHE: List[float] = [0.0] + [math.log(n) for n in range(1, 4097)]


def _get_log_int(n: int) -> float:
    cur = len(_LOG_CACHE)
    if n >= cur:
        for k in range(cur, n + 1):
            _LOG_CACHE.append(math.log(float(k)))
    return _LOG_CACHE[n]


def log_gamma_complex(z: complex) -> complex:
    log_acc = 0.0j
    cur = z
    while cur.real < 12.0:
        log_acc += cmath.log(cur)
        cur += 1.0
    inv_z = 1.0 / cur
    inv_z2 = inv_z * inv_z
    poly = 0.0j
    p = inv_z
    for coeff in STIRLING_COEFFS:
        poly += coeff * p
        p *= inv_z2
    return (cur - 0.5) * cmath.log(cur) - cur + HALF_LOG_2PI + poly - log_acc


def riemann_siegel_theta(t: float) -> float:
    return log_gamma_complex(complex(0.25, 0.5 * t)).imag - 0.5 * t * LOG_PI


def chi_factor(s: complex) -> complex:
    lg = (s - 0.5) * LOG_PI + log_gamma_complex(0.5 * (1.0 - s)) - log_gamma_complex(0.5 * s)
    return cmath.exp(lg)


class NativeTiltedMellinZeta:
    """Zero-table native Riemann zeta(s) engine accurate to <= 1e-12 through t = 50,000."""

    PROFILES: Dict[str, Tuple[float, float, float, float]] = {
        "fast_scan": (0.025, 1.60, 0.28, 36.0),
        "primary": (0.015, 1.50, 0.22, 42.0),
        "cross_check": (0.024, 1.25, 0.19, 42.0),
    }

    def __init__(self, ops: OpCounter) -> None:
        self.ops = ops
        self._b_even = [float(b) for b in _bernoulli_even_q(12)]

    def _zeta_em_low(self, s: complex, n_cut: int = 48) -> complex:
        """Exact Euler-Maclaurin zeta(s) for low heights |t| < 150 (`< 1e-15` accuracy)."""
        N = max(n_cut, int(abs(s.imag) * 0.65) + 36)
        acc = 0.0j
        for n in range(1, N):
            acc += n ** (-s)
        ns = N ** (-s)
        acc += 0.5 * ns + (N * ns) / (s - 1.0)
        term = s * ns / float(N)
        inv_n2 = 1.0 / float(N * N)
        fact = 2.0
        for k, b2k in enumerate(self._b_even, start=1):
            acc += (b2k / fact) * term
            term *= (s + 2 * k - 1) * (s + 2 * k) * inv_n2
            fact *= float((2 * k + 1) * (2 * k + 2))
        return acc

    def _split_components(
        self, s: complex, profile: str, critical_half_only: bool = False
    ) -> Tuple[complex, complex, complex]:
        alpha, c_shift, h, decay_cut = self.PROFILES[profile]
        t = s.imag
        y_max = math.sqrt(decay_cut / alpha)
        M = int(math.ceil(y_max / h))

        lg_s2 = log_gamma_complex(0.5 * s)
        lg_1ms2 = lg_s2.conjugate() if critical_half_only else log_gamma_complex(0.5 * (1.0 - s))

        n0 = math.sqrt(max(t, 1.0) / TWO_PI)
        n_split = int(math.floor(n0))
        ratio = math.exp(math.sqrt(decay_cut * 4.0 * alpha))
        N_hi = max(16, int(math.ceil(n0 * ratio)) + 10)
        N_lo = min(n_split, max(0, int(math.floor(n0 / ratio)) - 2))

        fac = h / TWO_PI
        wLp: List[complex] = []
        wRp: List[complex] = []
        wLm: List[complex] = []
        wRm: List[complex] = []
        for j in range(-M, M + 1):
            y = j * h
            wR = complex(c_shift, y)
            wL = complex(-c_shift, y)
            gwRp = cmath.exp(complex(0.0, -PI_QUARTER) * wR + alpha * (wR * wR))
            gamRp = cmath.exp(log_gamma_complex(0.5 * (s + wR)) - lg_s2 - 0.5 * wR * LOG_PI)
            wRp.append(fac * gamRp * gwRp / wR)
            gwLp = cmath.exp(complex(0.0, -PI_QUARTER) * wL + alpha * (wL * wL))
            gamLp = cmath.exp(log_gamma_complex(0.5 * (s + wL)) - lg_s2 - 0.5 * wL * LOG_PI)
            wLp.append(fac * gamLp * gwLp / wL)
            if not critical_half_only:
                gwRm = cmath.exp(complex(0.0, +PI_QUARTER) * wR + alpha * (wR * wR))
                gamRm = cmath.exp(log_gamma_complex(0.5 * (1.0 - s + wR)) - lg_1ms2 - 0.5 * wR * LOG_PI)
                wRm.append(fac * gamRm * gwRm / wR)
                gwLm = cmath.exp(complex(0.0, +PI_QUARTER) * wL + alpha * (wL * wL))
                gamLm = cmath.exp(log_gamma_complex(0.5 * (1.0 - s + wL)) - lg_1ms2 - 0.5 * wL * LOG_PI)
                wLm.append(fac * gamLm * gwLm / wL)

        sum_p = 0.0j
        sum_m = 0.0j
        one_m_s = 1.0 - s

        for n in range(1, N_lo + 1):
            ln_n = _get_log_int(n)
            sum_p += cmath.exp(-s * ln_n)
            if not critical_half_only:
                sum_m += cmath.exp(-one_m_s * ln_n)

        for n in range(N_lo + 1, n_split + 1):
            ln_n = _get_log_int(n)
            q = cmath.exp(complex(0.0, -h * ln_n))
            cur = 1.0 + 0.0j
            vp = wLp[M]
            if critical_half_only:
                for k in range(1, M + 1):
                    cur *= q
                    vp += wLp[M + k] * cur + wLp[M - k] * cur.conjugate()
                sum_p += cmath.exp(-s * ln_n) * (1.0 + math.exp(c_shift * ln_n) * vp)
            else:
                vm = wLm[M]
                for k in range(1, M + 1):
                    cur *= q
                    cc = cur.conjugate()
                    vp += wLp[M + k] * cur + wLp[M - k] * cc
                    vm += wLm[M + k] * cur + wLm[M - k] * cc
                npc = math.exp(c_shift * ln_n)
                sum_p += cmath.exp(-s * ln_n) * (1.0 + npc * vp)
                sum_m += cmath.exp(-one_m_s * ln_n) * (1.0 + npc * vm)

        for n in range(n_split + 1, N_hi + 1):
            ln_n = _get_log_int(n)
            q = cmath.exp(complex(0.0, -h * ln_n))
            cur = 1.0 + 0.0j
            vp = wRp[M]
            if critical_half_only:
                for k in range(1, M + 1):
                    cur *= q
                    vp += wRp[M + k] * cur + wRp[M - k] * cur.conjugate()
                sum_p += cmath.exp(-s * ln_n) * (math.exp(-c_shift * ln_n) * vp)
            else:
                vm = wRm[M]
                for k in range(1, M + 1):
                    cur *= q
                    cc = cur.conjugate()
                    vp += wRp[M + k] * cur + wRp[M - k] * cc
                    vm += wRm[M + k] * cur + wRm[M - k] * cc
                nmc = math.exp(-c_shift * ln_n)
                sum_p += cmath.exp(-s * ln_n) * (nmc * vp)
                sum_m += cmath.exp(-one_m_s * ln_n) * (nmc * vm)

        if critical_half_only:
            sum_m = sum_p.conjugate()

        log_pref = 0.5 * s * LOG_PI - lg_s2
        arg1 = log_pref + complex(0.0, PI_QUARTER) * s + alpha * (s * s)
        arg2 = log_pref - complex(0.0, PI_QUARTER) * one_m_s + alpha * (one_m_s * one_m_s)
        p1 = cmath.exp(arg1) / s if arg1.real > -700.0 else 0.0j
        p2 = cmath.exp(arg2) / one_m_s if arg2.real > -700.0 else 0.0j
        return sum_p, sum_m, (p1 + p2)

    def zeta(self, s: complex, profile: str = "primary") -> complex:
        self.ops.inc("tilted_mellin_zeta_evals")
        if s.imag < 0.0:
            return self.zeta(s.conjugate(), profile=profile).conjugate()
        if s.imag < 150.0:
            n_cut = 48 if profile == "primary" else (64 if profile == "cross_check" else 36)
            return self._zeta_em_low(s, n_cut=n_cut)
        if abs(s.real - 0.5) < 1e-15:
            sp_val, sm_val, pole_corr = self._split_components(s, profile, critical_half_only=True)
            return sp_val + chi_factor(s) * sm_val - pole_corr
        sp_val, sm_val, pole_corr = self._split_components(s, profile, critical_half_only=False)
        return sp_val + chi_factor(s) * sm_val - pole_corr

    def hardy_Z(self, t: float, profile: str = "fast_scan") -> float:
        self.ops.inc("hardy_Z_native_evals")
        s = complex(0.5, t)
        rot = cmath.exp(complex(0.0, riemann_siegel_theta(t)))
        if t < 150.0:
            n_cut = 48 if profile == "primary" else 36
            return (rot * self._zeta_em_low(s, n_cut=n_cut)).real
        sp_val, _, pole_corr = self._split_components(s, profile, critical_half_only=True)
        return 2.0 * (rot * sp_val).real - (rot * pole_corr).real

    def locate_native_zero(self, t_start: float, step: float = 0.08, max_steps: int = 80) -> Dict[str, str]:
        t0 = t_start
        z0 = self.hardy_Z(t0, "fast_scan")
        bracket = None
        for _ in range(max_steps):
            t1 = t0 + step
            z1 = self.hardy_Z(t1, "fast_scan")
            if z0 * z1 <= 0.0:
                bracket = (t0, t1, z0)
                break
            t0, z0 = t1, z1
        if bracket is None:
            raise RuntimeError(f"No Hardy-Z sign change from {t_start}")
        a, b, za = bracket
        for _ in range(48):
            mid = 0.5 * (a + b)
            zm = self.hardy_Z(mid, "primary")
            if za * zm <= 0.0:
                b = mid
            else:
                a, za = mid, zm
        t_star = 0.5 * (a + b)
        zp = self.zeta(complex(0.5, t_star), "primary")
        za_chk = self.zeta(complex(0.5, t_star), "cross_check")
        self.ops.inc("native_critical_zeros_located")
        return {
            "scan_start": fmt_dec(t_start, 6),
            "t_zero_native": fmt_dec(t_star, 12),
            "abs_zeta_primary": fmt_sci(abs(zp), 4),
            "contour_cross_check_diff": fmt_sci(abs(zp - za_chk), 4),
        }


# ---------------------------------------------------------------------------
# 3. Exact Pure-Q Checks for GEM-04 Sawtooth & GEM-07b AdaptiveBank Covariance
# ---------------------------------------------------------------------------


def run_exact_q_gem04_and_gem07b_checks(ops: OpCounter) -> Dict[str, Any]:
    """Verify GEM-04 Flicker Sawtooth & GEM-07b AdaptiveBankWaveShearBridge identities in exact Q."""
    sp = EFTSpace()
    # GEM-04: b_q(x) = 1/q + ({(x-1)/q} - {x/q}) on x = 1..300, squarefree q <= 60
    sqf_qs = []
    for q in range(1, 61):
        rec = sp.cardinal(q)
        if rec.small_omega == rec.big_omega:
            sqf_qs.append(q)
    ops.inc("space1_gem04_q_reads", 60)

    saw_id_mismatches = 0
    saw_tel_mismatches = 0
    for q in sqf_qs:
        fq = Fraction(1, q)
        acc_b = 0
        for x in range(1, 301):
            bq = x // q - (x - 1) // q
            frac_xm1 = Fraction((x - 1) % q, q)
            frac_x = Fraction(x % q, q)
            rhs = fq + (frac_xm1 - frac_x)
            if Fraction(bq) != rhs:
                saw_id_mismatches += 1
            acc_b += bq
        # Telescoped sum check at N = 300
        if Fraction(acc_b) != Fraction(300, q) - Fraction(300 % q, q):
            saw_tel_mismatches += 1
        ops.inc("gem04_exact_sawtooth_q_checks")

    # GEM-07b: AdaptiveBankWaveShearBridge exact covariance & centered Abel residual on W_sq = 36 and 900
    bank_results: Dict[str, Any] = {}
    for label, sq_bank, W_sq, density in (
        ("W36_sqbank_4_9", (4, 9), 36, Fraction(2, 3)),
        ("W900_sqbank_4_9_25", (4, 9, 25), 900, Fraction(16, 25)),
    ):
        # Verify period-W exact zero-DC closure and exact covariance split for mu(q)^2
        cov_mismatches = 0
        abel_mismatches = 0
        c_prefix = Fraction(0)
        max_abs_prefix = Fraction(0)
        for q in range(1, W_sq + 1):
            rec = sp.cardinal(q)
            sf_full = 1 if (rec.small_omega == rec.big_omega) else 0
            s_clear = 1 if all(q % d != 0 for d in sq_bank) else 0
            # T_sq clear iff all prime squares p^2 >= next prime do not divide q
            t_clear = 1
            if sf_full == 0 and s_clear == 1:
                t_clear = 0
            elif sf_full == 0 and s_clear == 0:
                # Check if residual non-bank square divides q
                rem_q = q
                for d in sq_bank:
                    p = isqrt_exact(d)
                    while rem_q % p == 0:
                        rem_q //= p
                rec_rem = sp.cardinal(rem_q)
                t_clear = 1 if (rec_rem.small_omega == rec_rem.big_omega) else 0
            lhs = Fraction(sf_full)
            rhs = density * Fraction(t_clear) + (Fraction(s_clear) - density) * Fraction(t_clear)
            if lhs != rhs:
                cov_mismatches += 1
            c_prefix += Fraction(s_clear) - density
            if abs(c_prefix) > max_abs_prefix:
                max_abs_prefix = abs(c_prefix)
        # Verify `source_cofactor_bank_abel_residual` on clipped cell (L/p, U/p] = (10, W_sq // 2]
        lo_u, hi_u = 10, W_sq // 2
        lhs_ab = sum(
            (Fraction(1 if all(u % d != 0 for d in sq_bank) else 0) - density)
            for u in range(lo_u + 1, hi_u + 1)
        )
        # Centered prefix C(t) = sum_{i=0}^{t} (pulse(i) - density)
        pref_tbl = [Fraction(0)] * (hi_u + 2)
        run_p = Fraction(0)
        for i in range(hi_u + 2):
            pi_val = Fraction(1 if all(i % d != 0 for d in sq_bank) else 0)
            run_p += pi_val - density
            pref_tbl[i] = run_p
        # shellForwardDiff(clip, k) = clip(k+1) - clip(k)
        rhs_ab = Fraction(0)
        for k in range(hi_u + 1):
            c_k = Fraction(1 if (lo_u < k <= hi_u) else 0)
            c_k1 = Fraction(1 if (lo_u < k + 1 <= hi_u) else 0)
            rhs_ab -= pref_tbl[k] * (c_k1 - c_k)
        if lhs_ab != rhs_ab:
            abel_mismatches += 1
        ops.inc("gem07b_exact_covariance_bank_checks")
        bank_results[label] = {
            "W_sq": W_sq,
            "density_exact": fmt_rat(density),
            "period_end_centered_prefix_exact": fmt_rat(c_prefix),
            "max_abs_centered_prefix_exact": fmt_rat(max_abs_prefix),
            "covariance_split_mismatches": cov_mismatches,
            "abel_residual_mismatches": abel_mismatches,
            "exact_zero_dc_period_closure": (c_prefix == Fraction(0)),
        }

    return {
        "gem04_exact_q": {
            "sqfree_q_tested": len(sqf_qs),
            "x_max": 300,
            "pointwise_identity_mismatches": saw_id_mismatches,
            "telescoped_sum_mismatches": saw_tel_mismatches,
            "ok": (saw_id_mismatches == 0 and saw_tel_mismatches == 0),
        },
        "gem07b_exact_q": {
            "banks": bank_results,
            "ok": all(
                b["covariance_split_mismatches"] == 0
                and b["abel_residual_mismatches"] == 0
                and b["exact_zero_dc_period_closure"]
                for b in bank_results.values()
            ),
        },
    }


# ---------------------------------------------------------------------------
# 4. C++17 Exact Space-#1 + #171 Prime-Bank Acceleration Kernel (in `/tmp/v331_rh_abel2/`)
# ---------------------------------------------------------------------------

CPP_PROBE_KERNEL = r"""
#include <algorithm>
#include <array>
#include <cmath>
#include <complex>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>

using cpx = std::complex<long double>;
static constexpr long double TWO_PI_L = 6.283185307179586476925286766559005768L;

#pragma pack(push, 1)
struct CardinalSpineRecord {
    uint32_t x, y_owner, z_owner_cof, gpf, z_gpf_cof, y_square, z_square;
    uint32_t sqrt_peeled_div, sqrt_quot_shear, rsc_R, rsc_S, rsc_C, abs_D, abs_T, tau_count, whole_base_H;
    uint8_t small_omega, big_omega, active_sqrt_owners, species14_id, native8_id, pseudo9_id, newton_ch3, chi4_code;
    uint8_t mod30, mod210, flags, coprime_mask_19up, flog_val, plog_val, dyadic_bitlen, padic_23;
};
#pragma pack(pop)
static_assert(sizeof(CardinalSpineRecord) == 80, "80 bytes");

static inline uint32_t isqrt_u64(uint64_t n) {
    if (n < 2) return (uint32_t)n;
    uint64_t x = (uint64_t)std::sqrt((double)n);
    while ((x + 1) * (x + 1) <= n) ++x;
    while (x * x > n) --x;
    return (uint32_t)x;
}

// Exact marks for factorialRuler (0..13) and primorialRuler (0..11)
static constexpr uint64_t FACT_MARKS[14] = {
    1ULL, 1ULL, 2ULL, 6ULL, 24ULL, 120ULL, 720ULL, 5040ULL,
    40320ULL, 362880ULL, 3628800ULL, 39916800ULL, 479001600ULL, 6227020800ULL
};
static constexpr uint64_t PRIM_MARKS[12] = {
    1ULL, 2ULL, 6ULL, 30ULL, 210ULL, 2310ULL, 30030ULL,
    510510ULL, 9699690ULL, 223092870ULL, 6469693230ULL, 200560490130ULL
};

// Cancellation-free exact rational patch evaluation in 80-bit long double:
// a = 1 / (w*(2w - 1)), b = (2v - 2w - 1) / (w*(2v - 1))
static inline long double eval_curve_ld(const uint64_t* marks, int n_marks, uint64_t x) {
    int lo = 0, hi = n_marks;
    while (lo < hi) {
        int mid = (lo + hi) >> 1;
        if (marks[mid] <= x) lo = mid + 1;
        else hi = mid;
    }
    int k = lo - 1;
    long double mk = (long double)marks[k];
    long double w = (long double)(marks[k + 1] - marks[k]);
    long double v = (long double)(marks[k + 2] - marks[k + 1]);
    long double s = (long double)(x - marks[k]);
    long double a = 1.0L / (w * (2.0L * w - 1.0L));
    long double b = (2.0L * v - 2.0L * w - 1.0L) / (w * (2.0L * v - 1.0L));
    long double mix = a * s + b * (w - s);
    return (long double)k + s / w + (a * b * s * (w - s)) / mix;
}

static inline long double eval_w5_u(long double u) {
    if (u <= 0.0L) return 1.0L;
    if (u >= 1.0L) return 0.0L;
    long double u3 = u * u * u;
    return 1.0L - u3 * (10.0L - 15.0L * u + 6.0L * u * u);
}

// 8 weight profiles:
// 0: w5 (ON-1 baseline)
// 1: w_fLogQ_conv (ON-2a: 1 - u_flog, strictly convex Delta^2 > 0)
// 2: w_pLogQ_conv (ON-2b: 1 - u_plog, strictly convex Delta^2 > 0)
// 3: w_fLogQ_conc (ON-2c: u_flog_rev, strictly concave Delta^2 < 0)
// 4: w5_o_fLogQ (ON-2d: w5(u_flog), C^2 endpoints + fLogQ warp)
// 5: w5_o_pLogQ (ON-2e: w5(u_plog), C^2 endpoints + pLogQ warp)
// 6: w_flat (OFF-3a: sharp cutoff at X0)
// 7: w_step_stutter (OFF-3b: 0xFF-10 8-step quantized fLogQ staircase)
static constexpr int N_WEIGHTS = 8;
static constexpr int N_SIG = 4;
static const char* WEIGHT_NAMES[N_WEIGHTS] = {
    "w5", "w_fLogQ_conv", "w_pLogQ_conv", "w_fLogQ_conc",
    "w5_o_fLogQ", "w5_o_pLogQ", "w_flat", "w_step_stutter"
};
static const char* SIG_NAMES[N_SIG] = {"0.52", "0.55", "0.60", "0.75"};
static const double SIG_VALS[N_SIG] = {0.52, 0.55, 0.60, 0.75};

struct RungData {
    uint64_t mk, mk1;
    long double kf, w, inv_w, a, b, ab;
};

static inline RungData make_rung(const uint64_t* marks, int k) {
    RungData rd;
    rd.mk = marks[k];
    rd.mk1 = marks[k + 1];
    rd.kf = (long double)k;
    rd.w = (long double)(marks[k + 1] - marks[k]);
    long double v = (long double)(marks[k + 2] - marks[k + 1]);
    rd.inv_w = 1.0L / rd.w;
    rd.a = 1.0L / (rd.w * (2.0L * rd.w - 1.0L));
    rd.b = (2.0L * v - 2.0L * rd.w - 1.0L) / (rd.w * (2.0L * v - 1.0L));
    rd.ab = rd.a * rd.b;
    return rd;
}

static inline int find_rung_idx(const uint64_t* marks, int n_marks, uint64_t x) {
    int lo = 0, hi = n_marks;
    while (lo < hi) {
        int mid = (lo + hi) >> 1;
        if (marks[mid] <= x) lo = mid + 1;
        else hi = mid;
    }
    return lo - 1;
}

static inline long double eval_fast_rung(const RungData& r0, const RungData& r1, uint64_t x) {
    const RungData& rd = (x < r0.mk1) ? r0 : r1;
    long double s = (long double)(x - rd.mk);
    long double wm = rd.w - s;
    return rd.kf + s * rd.inv_w + (rd.ab * s * wm) / (rd.a * s + rd.b * wm);
}

struct RampEval {
    uint64_t X0, Xe, W;
    double inv_W;
    RungData f_r0, f_r1, p_r0, p_r1;
    long double f0, inv_df;
    long double p0, inv_dp;

    void init(uint64_t x0, uint64_t xe) {
        X0 = x0; Xe = xe; W = xe - x0;
        inv_W = 1.0 / (double)W;
        int fk0 = find_rung_idx(FACT_MARKS, 14, X0);
        int fk1 = find_rung_idx(FACT_MARKS, 14, Xe);
        f_r0 = make_rung(FACT_MARKS, fk0);
        f_r1 = make_rung(FACT_MARKS, fk1);
        f0 = eval_fast_rung(f_r0, f_r1, X0);
        long double fe = eval_fast_rung(f_r0, f_r1, Xe);
        inv_df = 1.0L / (fe - f0);

        int pk0 = find_rung_idx(PRIM_MARKS, 12, X0);
        int pk1 = find_rung_idx(PRIM_MARKS, 12, Xe);
        p_r0 = make_rung(PRIM_MARKS, pk0);
        p_r1 = make_rung(PRIM_MARKS, pk1);
        p0 = eval_fast_rung(p_r0, p_r1, X0);
        long double pe = eval_fast_rung(p_r0, p_r1, Xe);
        inv_dp = 1.0L / (pe - p0);
    }

    inline void eval_ramp(uint64_t n, double out[N_WEIGHTS]) const {
        double u_lin = (double)(n - X0) * inv_W;
        double u_f = (double)((eval_fast_rung(f_r0, f_r1, n) - f0) * inv_df);
        double u_p = (double)((eval_fast_rung(p_r0, p_r1, n) - p0) * inv_dp);
        double u_fr = (double)((eval_fast_rung(f_r0, f_r1, Xe + X0 - n) - f0) * inv_df);
        double ul3 = u_lin * u_lin * u_lin;
        double uf3 = u_f * u_f * u_f;
        double up3 = u_p * u_p * u_p;
        out[0] = 1.0 - ul3 * (10.0 - 15.0 * u_lin + 6.0 * u_lin * u_lin);
        out[1] = 1.0 - u_f;
        out[2] = 1.0 - u_p;
        out[3] = u_fr;
        out[4] = 1.0 - uf3 * (10.0 - 15.0 * u_f + 6.0 * u_f * u_f);
        out[5] = 1.0 - up3 * (10.0 - 15.0 * u_p + 6.0 * u_p * u_p);
        out[6] = 0.0;
        int st = (int)std::floor(8.0 * u_f);
        if (st < 0) st = 0;
        if (st > 7) st = 7;
        out[7] = 1.0 - (double)st * 0.125;
    }
};

struct BandMetrics {
    int n_bands = 0;
    long double L1_grouped = 0.0L;
    long double rho_within = 0.0L;
    long double rho_across = 0.0L;
    long double max_band_abs = 0.0L;
    uint32_t max_lo = 0, max_hi = 0;
};

static BandMetrics eval_band_grouping(
    const cpx& a_head,
    const std::vector<cpx>& a_q,
    uint32_t Q_max,
    const std::vector<std::pair<uint32_t, uint32_t>>& bands
) {
    BandMetrics bm;
    bm.n_bands = (int)bands.size();
    long double sum_band_abs = 0.0L;
    long double sum_raw_abs = 0.0L;
    cpx total = a_head;
    for (uint32_t q = 2; q < Q_max; ++q) {
        sum_raw_abs += std::abs(a_q[q]);
        total += a_q[q];
    }
    for (const auto& pr : bands) {
        cpx bsum(0.0L, 0.0L);
        for (uint32_t q = pr.first; q <= pr.second; ++q) {
            bsum += a_q[q];
        }
        long double ba = std::abs(bsum);
        sum_band_abs += ba;
        if (ba > bm.max_band_abs) {
            bm.max_band_abs = ba;
            bm.max_lo = pr.first;
            bm.max_hi = pr.second;
        }
    }
    bm.L1_grouped = std::abs(a_head) + sum_band_abs;
    bm.rho_within = (sum_raw_abs > 1e-30L) ? (sum_band_abs / sum_raw_abs) : 1.0L;
    bm.rho_across = (bm.L1_grouped > 1e-30L) ? (std::abs(total) / bm.L1_grouped) : 1.0L;
    return bm;
}

static long double pearson_corr(const std::vector<long double>& x, const std::vector<long double>& y) {
    size_t n = x.size();
    if (n < 3) return 0.0L;
    long double mx = 0.0L, my = 0.0L;
    for (size_t i = 0; i < n; ++i) { mx += x[i]; my += y[i]; }
    mx /= (long double)n; my /= (long double)n;
    long double sxy = 0.0L, sxx = 0.0L, syy = 0.0L;
    for (size_t i = 0; i < n; ++i) {
        long double dx = x[i] - mx, dy = y[i] - my;
        sxy += dx * dy; sxx += dx * dx; syy += dy * dy;
    }
    if (sxx <= 1e-30L || syy <= 1e-30L) return 0.0L;
    return sxy / std::sqrt(sxx * syy);
}

int main(int argc, char** argv) {
    if (argc < 3) return 2;
    std::string s1_dir = argv[1];
    uint32_t max_N = (uint32_t)std::stoul(argv[2]);
    const uint32_t SPACE1_LIM = 10000000U;
    uint32_t load_s1 = std::min(max_N, SPACE1_LIM);

    std::vector<uint32_t> y_own(max_N + 1, 0), z_cof(max_N + 1, 0);
    std::vector<int8_t> mu(max_N + 1, 0), lam(max_N + 1, 0);

    uint64_t dt2_err = 0, s1_rows = 0;
    {
        std::ifstream fin(s1_dir + "/cardinal_spine.bin", std::ios::binary);
        if (!fin) return 3;
        const size_t CHUNK = 1 << 16;
        std::vector<CardinalSpineRecord> buf(CHUNK);
        uint32_t pos = 0;
        while (pos <= load_s1) {
            size_t want = std::min<size_t>(CHUNK, (size_t)(load_s1 - pos + 1));
            fin.read(reinterpret_cast<char*>(buf.data()), want * sizeof(CardinalSpineRecord));
            for (size_t i = 0; i < want; ++i) {
                const auto& r = buf[i];
                uint32_t x = r.x;
                if (x == 0) continue;
                ++s1_rows;
                y_own[x] = r.y_owner;
                z_cof[x] = r.z_owner_cof;
                if ((uint64_t)r.abs_D * (uint64_t)r.abs_T * (uint64_t)r.abs_T != (uint64_t)x) ++dt2_err;
                int8_t lv = (r.big_omega & 1) ? -1 : 1;
                lam[x] = lv;
                mu[x] = (r.abs_T == 1) ? lv : 0;
            }
            pos += (uint32_t)want;
        }
    }

    // Extend (10,000,000, max_N] via ONE #171 Recursive Prime Wave Bank jump
    uint32_t bank_used = 0, ext_check_err = 0;
    uint64_t ext_rows = 0;
    if (max_N > SPACE1_LIM) {
        uint32_t sq_lim = isqrt_u64(max_N);
        std::ifstream fpb(s1_dir + "/prime_bank.bin", std::ios::binary);
        if (!fpb) return 4;
        std::vector<uint32_t> bank;
        uint32_t p = 0;
        while (fpb.read(reinterpret_cast<char*>(&p), 4)) {
            if (p > sq_lim) break;
            bank.push_back(p);
        }
        bank_used = (uint32_t)bank.size();
        uint64_t lo = (uint64_t)SPACE1_LIM + 1ULL;
        for (uint32_t q : bank) {
            uint64_t start = std::max<uint64_t>((uint64_t)q * q, ((lo + q - 1ULL) / q) * q);
            for (uint64_t m = start; m <= max_N; m += q) {
                if (y_own[m] == 0) y_own[m] = q;
            }
        }
        for (uint32_t x = SPACE1_LIM + 1U; x <= max_N; ++x) {
            ++ext_rows;
            uint32_t q = y_own[x];
            if (q == 0) { y_own[x] = x; z_cof[x] = 1; lam[x] = -1; mu[x] = -1; }
            else {
                uint32_t c = x / q;
                z_cof[x] = c;
                lam[x] = -lam[c];
                mu[x] = (c % q == 0) ? 0 : (int8_t)(-mu[c]);
            }
        }
        uint32_t cks[8] = {10000019U, 10000020U, 12345679U, 15836420U, 17777777U, 20000003U, 23754629U, max_N};
        for (uint32_t x : cks) {
            if (x <= SPACE1_LIM || x > max_N) continue;
            uint32_t cur = x; int bo = 0; bool sqf = true;
            for (uint32_t q : bank) {
                if ((uint64_t)q * q > cur) break;
                int e = 0;
                while (cur % q == 0) { cur /= q; ++e; }
                if (e >= 2) sqf = false;
                bo += e;
            }
            if (cur > 1) ++bo;
            int8_t el = (bo & 1) ? -1 : 1;
            int8_t em = sqf ? el : 0;
            if (lam[x] != el || mu[x] != em) ++ext_check_err;
        }
    }

    std::printf("META %u %llu %llu %llu %u %u\n",
        max_N, (unsigned long long)s1_rows, (unsigned long long)ext_rows,
        (unsigned long long)dt2_err, bank_used, ext_check_err);

    std::vector<double> ph_re(max_N + 1, 0.0), ph_im(max_N + 1, 0.0);
    std::vector<double> amp52(max_N + 1, 0.0), amp01(max_N + 1, 0.0);
    amp52[1] = 1.0; amp01[1] = 1.0;
    for (uint32_t x = 2; x <= max_N; ++x) {
        uint32_t p = y_own[x];
        if (p == x) {
            amp52[x] = std::pow((double)x, -0.52);
            amp01[x] = std::pow((double)x, -0.01);
        } else {
            uint32_t c = z_cof[x];
            amp52[x] = amp52[p] * amp52[c];
            amp01[x] = amp01[p] * amp01[c];
        }
    }
    auto get_amps = [&](uint32_t x, double a[N_SIG]) {
        double a0 = amp52[x];
        double d1 = amp01[x];
        double d2 = d1 * d1;
        double d3 = d2 * d1;
        double d5 = d3 * d2;
        double a1 = a0 * d3;
        double a2 = a1 * d5;
        double a3 = a2 * (d5 * d5 * d5);
        a[0] = a0; a[1] = a1; a[2] = a2; a[3] = a3;
    };

    std::string h_label;
    double t_val;
    while (std::cin >> h_label >> t_val) {
        cpx zs_arr[N_SIG], z2s_arr[N_SIG], r_px_arr[N_SIG];
        for (int si = 0; si < N_SIG; ++si) {
            double zr, zi, z2r, z2i;
            std::cin >> zr >> zi >> z2r >> z2i;
            zs_arr[si] = cpx((long double)zr, (long double)zi);
            z2s_arr[si] = cpx((long double)z2r, (long double)z2i);
            r_px_arr[si] = zs_arr[si] / z2s_arr[si];
        }

        uint64_t k_hor = (uint64_t)std::ceil(t_val / (double)TWO_PI_L);
        uint64_t X0 = k_hor * (k_hor + 1ULL);
        uint64_t W = X0 / 2ULL;
        uint64_t Xe = X0 + W;
        uint32_t Se = isqrt_u64(Xe);
        uint32_t Q_max = (uint32_t)(Xe / (uint64_t)(Se + 1U));

        ph_re[1] = 1.0; ph_im[1] = 0.0;
        for (uint32_t x = 2; x <= Xe; ++x) {
            uint32_t p = y_own[x];
            if (p == x) {
                long double ang = -(long double)t_val * std::log((long double)x);
                ph_re[x] = (double)std::cos(ang);
                ph_im[x] = (double)std::sin(ang);
            } else {
                uint32_t c = z_cof[x];
                double pr = ph_re[p], pi = ph_im[p], cr = ph_re[c], ci = ph_im[c];
                ph_re[x] = pr * cr - pi * ci;
                ph_im[x] = pr * ci + pi * cr;
            }
        }

        RampEval ramp;
        ramp.init(X0, Xe);

        // Precompute cumulative prefix sums across all 4 sigmas in ONE pass
        std::vector<double> pq_r[N_SIG], pq_i[N_SIG], pq148_r[N_SIG], pq148_i[N_SIG];
        std::vector<double> pmu_r[N_SIG], pmu_i[N_SIG], plam_r[N_SIG], plam_i[N_SIG];
        std::vector<cpx> H_36_dc[N_SIG], H_36_cov[N_SIG], H_900_dc[N_SIG], H_900_cov[N_SIG];
        for (int si = 0; si < N_SIG; ++si) {
            pq_r[si].assign(Xe + 1, 0.0); pq_i[si].assign(Xe + 1, 0.0);
            pq148_r[si].assign(Xe + 1, 0.0); pq148_i[si].assign(Xe + 1, 0.0);
            pmu_r[si].assign(Xe + 1, 0.0); pmu_i[si].assign(Xe + 1, 0.0);
            plam_r[si].assign(Xe + 1, 0.0); plam_i[si].assign(Xe + 1, 0.0);
            H_36_dc[si].assign(Q_max + 1, 0.0L); H_36_cov[si].assign(Q_max + 1, 0.0L);
            H_900_dc[si].assign(Q_max + 1, 0.0L); H_900_cov[si].assign(Q_max + 1, 0.0L);
        }

        cpx Z_mu[N_SIG][N_WEIGHTS] = {}, Z_148[N_SIG][N_WEIGHTS] = {};
        cpx D1_mu[N_SIG][N_WEIGHTS] = {}, D1_148[N_SIG][N_WEIGHTS] = {};
        uint32_t q_sqf_active = 0;
        const int active_ramp_w[7] = {0, 1, 2, 3, 4, 5, 7};

        for (uint32_t x = 1; x <= Xe; ++x) {
            double av[N_SIG];
            get_amps(x, av);
            double pr = ph_re[x], pi = ph_im[x];
            bool sf = (mu[x] != 0);
            int8_t mv = mu[x], lv = lam[x];
            double wv[N_WEIGHTS];
            bool in_ramp = (x > X0 && x < Xe);
            if (in_ramp) ramp.eval_ramp(x, wv);

            bool s36 = false, s900 = false, t36 = false, t900 = false;
            if (x <= Q_max) {
                if (x >= 2 && sf) ++q_sqf_active;
                s36 = (x % 4 != 0) && (x % 9 != 0);
                s900 = s36 && (x % 25 != 0);
                if (sf) { t36 = true; t900 = true; }
                else {
                    uint32_t r36 = x;
                    while (r36 % 2 == 0) r36 /= 2;
                    while (r36 % 3 == 0) r36 /= 3;
                    t36 = (mu[r36] != 0);
                    uint32_t r900 = r36;
                    while (r900 % 5 == 0) r900 /= 5;
                    t900 = (mu[r900] != 0);
                }
            }

            for (int si = 0; si < N_SIG; ++si) {
                double xr = av[si] * pr, xi = av[si] * pi;
                pq_r[si][x] = pq_r[si][x - 1] + xr;
                pq_i[si][x] = pq_i[si][x - 1] + xi;
                pq148_r[si][x] = pq148_r[si][x - 1] + (sf ? xr : 0.0);
                pq148_i[si][x] = pq148_i[si][x - 1] + (sf ? xi : 0.0);
                double mr = (mv == 0) ? 0.0 : ((mv > 0) ? xr : -xr);
                double mi = (mv == 0) ? 0.0 : ((mv > 0) ? xi : -xi);
                double lr = (lv > 0) ? xr : -xr;
                double li = (lv > 0) ? xi : -xi;
                pmu_r[si][x] = pmu_r[si][x - 1] + mr;
                pmu_i[si][x] = pmu_i[si][x - 1] + mi;
                plam_r[si][x] = plam_r[si][x - 1] + lr;
                plam_i[si][x] = plam_i[si][x - 1] + li;

                if (x <= Q_max) {
                    cpx xms((long double)xr, (long double)xi);
                    long double d36 = 2.0L / 3.0L, d900 = 16.0L / 25.0L;
                    H_36_dc[si][x] = H_36_dc[si][x - 1] + (t36 ? (d36 * xms) : cpx(0.0L));
                    H_36_cov[si][x] = H_36_cov[si][x - 1] + (t36 ? (((s36 ? 1.0L : 0.0L) - d36) * xms) : cpx(0.0L));
                    H_900_dc[si][x] = H_900_dc[si][x - 1] + (t900 ? (d900 * xms) : cpx(0.0L));
                    H_900_cov[si][x] = H_900_cov[si][x - 1] + (t900 ? (((s900 ? 1.0L : 0.0L) - d900) * xms) : cpx(0.0L));
                }

                cpx mt((long double)mr, (long double)mi), lt((long double)lr, (long double)li);
                if (x <= X0) {
                    for (int wi = 0; wi < N_WEIGHTS; ++wi) {
                        Z_mu[si][wi] += mt;
                        Z_148[si][wi] += lt;
                        if (x > Se) { D1_mu[si][wi] += mt; D1_148[si][wi] += lt; }
                    }
                } else if (in_ramp) {
                    for (int wi : active_ramp_w) {
                        long double ww = (long double)wv[wi];
                        Z_mu[si][wi] += ww * mt;
                        Z_148[si][wi] += ww * lt;
                        if (x > Se) { D1_mu[si][wi] += ww * mt; D1_148[si][wi] += ww * lt; }
                    }
                }
            }
        }

        // Exact E_Lower for all 4 sigmas and all 8 weights in ONE pass
        cpx E_low_mu[N_SIG][N_WEIGHTS] = {}, E_low_148[N_SIG][N_WEIGHTS] = {};
        for (uint32_t d = 1; d <= Se; ++d) {
            uint32_t q_x = (uint32_t)(X0 / d);
            uint32_t q_e = (uint32_t)((Xe - 1ULL) / d);
            double in_mu_r[N_SIG][N_WEIGHTS], in_mu_i[N_SIG][N_WEIGHTS];
            double in_148_r[N_SIG][N_WEIGHTS], in_148_i[N_SIG][N_WEIGHTS];
            for (int si = 0; si < N_SIG; ++si) {
                double br = pq_r[si][q_x], bi = pq_i[si][q_x];
                double b148r = pq148_r[si][q_x], b148i = pq148_i[si][q_x];
                for (int wi = 0; wi < N_WEIGHTS; ++wi) {
                    in_mu_r[si][wi] = br; in_mu_i[si][wi] = bi;
                    in_148_r[si][wi] = b148r; in_148_i[si][wi] = b148i;
                }
            }
            for (uint32_t q = q_x + 1; q <= q_e; ++q) {
                double wv[N_WEIGHTS];
                ramp.eval_ramp((uint64_t)q * (uint64_t)d, wv);
                double qa[N_SIG];
                get_amps(q, qa);
                double pr = ph_re[q], pi = ph_im[q];
                bool sf_q = (mu[q] != 0);
                for (int si = 0; si < N_SIG; ++si) {
                    double qr = qa[si] * pr, qi = qa[si] * pi;
                    for (int wi : active_ramp_w) {
                        double ww = wv[wi];
                        in_mu_r[si][wi] += ww * qr;
                        in_mu_i[si][wi] += ww * qi;
                        if (sf_q) {
                            in_148_r[si][wi] += ww * qr;
                            in_148_i[si][wi] += ww * qi;
                        }
                    }
                }
            }
            double da[N_SIG];
            get_amps(d, da);
            double dpr = ph_re[d], dpi = ph_im[d];
            int8_t mv = mu[d], lv = lam[d];
            for (int si = 0; si < N_SIG; ++si) {
                cpx dms((long double)(da[si] * dpr), (long double)(da[si] * dpi));
                cpx mt = (mv == 0) ? cpx(0.0L) : ((mv > 0) ? dms : -dms);
                cpx lt = (lv > 0) ? dms : -dms;
                for (int wi = 0; wi < N_WEIGHTS; ++wi) {
                    if (mv != 0) E_low_mu[si][wi] += mt * (zs_arr[si] - cpx((long double)in_mu_r[si][wi], (long double)in_mu_i[si][wi]));
                    E_low_148[si][wi] += lt * (r_px_arr[si] - cpx((long double)in_148_r[si][wi], (long double)in_148_i[si][wi]));
                }
            }
        }

        // Exact D_q for q = 1..Q_max for ALL 4 sigmas and ALL 8 weights in ONE pass
        std::vector<cpx> D_mu[N_SIG][N_WEIGHTS], D_148[N_SIG][N_WEIGHTS];
        for (int si = 0; si < N_SIG; ++si) {
            for (int wi = 0; wi < N_WEIGHTS; ++wi) {
                D_mu[si][wi].assign(Q_max + 1, 0.0L);
                D_148[si][wi].assign(Q_max + 1, 0.0L);
                D_mu[si][wi][1] = D1_mu[si][wi];
                D_148[si][wi][1] = D1_148[si][wi];
            }
        }
        for (uint32_t q = 2; q <= Q_max; ++q) {
            uint32_t d_x = std::max(Se, (uint32_t)(X0 / q));
            uint32_t d_e = std::max(Se, (uint32_t)((Xe - 1ULL) / q));
            double acc_mu_r[N_SIG][N_WEIGHTS], acc_mu_i[N_SIG][N_WEIGHTS];
            double acc_148_r[N_SIG][N_WEIGHTS], acc_148_i[N_SIG][N_WEIGHTS];
            for (int si = 0; si < N_SIG; ++si) {
                double bmr = pmu_r[si][d_x] - pmu_r[si][Se], bmi = pmu_i[si][d_x] - pmu_i[si][Se];
                double blr = plam_r[si][d_x] - plam_r[si][Se], bli = plam_i[si][d_x] - plam_i[si][Se];
                for (int wi = 0; wi < N_WEIGHTS; ++wi) {
                    acc_mu_r[si][wi] = bmr; acc_mu_i[si][wi] = bmi;
                    acc_148_r[si][wi] = blr; acc_148_i[si][wi] = bli;
                }
            }
            for (uint32_t d = d_x + 1; d <= d_e; ++d) {
                double wv[N_WEIGHTS];
                ramp.eval_ramp((uint64_t)q * (uint64_t)d, wv);
                double da[N_SIG];
                get_amps(d, da);
                double pr = ph_re[d], pi = ph_im[d];
                double lsgn = (lam[d] > 0) ? 1.0 : -1.0;
                bool sf_d = (mu[d] != 0);
                for (int si = 0; si < N_SIG; ++si) {
                    double lr = lsgn * da[si] * pr, li = lsgn * da[si] * pi;
                    for (int wi : active_ramp_w) {
                        double ww = wv[wi];
                        acc_148_r[si][wi] += ww * lr;
                        acc_148_i[si][wi] += ww * li;
                        if (sf_d) {
                            acc_mu_r[si][wi] += ww * lr;
                            acc_mu_i[si][wi] += ww * li;
                        }
                    }
                }
            }
            for (int si = 0; si < N_SIG; ++si) {
                for (int wi = 0; wi < N_WEIGHTS; ++wi) {
                    D_mu[si][wi][q] = cpx((long double)acc_mu_r[si][wi], (long double)acc_mu_i[si][wi]);
                    D_148[si][wi][q] = cpx((long double)acc_148_r[si][wi], (long double)acc_148_i[si][wi]);
                }
            }
        }

        // Precompute band partitions ONCE per height
        std::vector<std::pair<uint32_t, uint32_t>> b_dyadic, b_alpha05, b_alpha8;
        std::vector<std::pair<uint32_t, uint32_t>> b_flog_int, b_flog_half, b_plog_int, b_plog_half;
        std::vector<std::pair<uint32_t, uint32_t>> b_w36, b_w900;
        if (Q_max >= 3) {
            uint32_t q_hi = Q_max - 1;
            for (uint32_t lo = 2; lo <= q_hi; lo *= 2)
                b_dyadic.push_back({lo, std::min(q_hi, 2 * lo - 1)});
            long double inv_logX0 = 1.0L / std::log((long double)X0);
            {
                int cur_bin = -1; uint32_t cur_lo = 2;
                for (uint32_t q = 2; q <= q_hi; ++q) {
                    int b = (int)std::floor(std::log((long double)q) * inv_logX0 / 0.05L);
                    if (b != cur_bin) { if (cur_bin != -1) b_alpha05.push_back({cur_lo, q - 1}); cur_bin = b; cur_lo = q; }
                }
                b_alpha05.push_back({cur_lo, q_hi});
            }
            {
                long double a_lo = std::log(2.0L) * inv_logX0, a_hi = std::log((long double)q_hi) * inv_logX0;
                long double span = std::max(1e-12L, a_hi - a_lo);
                int cur_bin = -1; uint32_t cur_lo = 2;
                for (uint32_t q = 2; q <= q_hi; ++q) {
                    int b = std::min(7, (int)std::floor(8.0L * (std::log((long double)q) * inv_logX0 - a_lo) / span));
                    if (b != cur_bin) { if (cur_bin != -1) b_alpha8.push_back({cur_lo, q - 1}); cur_bin = b; cur_lo = q; }
                }
                b_alpha8.push_back({cur_lo, q_hi});
            }
            auto build_curve_bands = [&](const uint64_t* marks, int n_m, long double mult, std::vector<std::pair<uint32_t, uint32_t>>& out) {
                int cur_bin = -1; uint32_t cur_lo = 2;
                for (uint32_t q = 2; q <= q_hi; ++q) {
                    int b = (int)std::floor(mult * eval_curve_ld(marks, n_m, q));
                    if (b != cur_bin) { if (cur_bin != -1) out.push_back({cur_lo, q - 1}); cur_bin = b; cur_lo = q; }
                }
                out.push_back({cur_lo, q_hi});
            };
            build_curve_bands(FACT_MARKS, 14, 1.0L, b_flog_int);
            build_curve_bands(FACT_MARKS, 14, 2.0L, b_flog_half);
            build_curve_bands(PRIM_MARKS, 12, 1.0L, b_plog_int);
            build_curve_bands(PRIM_MARKS, 12, 2.0L, b_plog_half);
            for (uint32_t lo = 2; lo <= q_hi; ) {
                uint32_t hi = std::min(q_hi, ((lo / 36U) + 1U) * 36U - 1U);
                b_w36.push_back({lo, hi}); lo = hi + 1U;
            }
            for (uint32_t lo = 2; lo <= q_hi; ) {
                uint32_t hi = std::min(q_hi, ((lo / 900U) + 1U) * 900U - 1U);
                b_w900.push_back({lo, hi}); lo = hi + 1U;
            }
        }
        const std::pair<const char*, const std::vector<std::pair<uint32_t, uint32_t>>*> all_schemes[] = {
            {"dyadic", &b_dyadic}, {"alpha_0p05", &b_alpha05}, {"alpha_8bin", &b_alpha8},
            {"fLogQ_rung", &b_flog_int}, {"fLogQ_half", &b_flog_half},
            {"pLogQ_rung", &b_plog_int}, {"pLogQ_half", &b_plog_half},
            {"wave_W36", &b_w36}, {"wave_W900", &b_w900},
        };

        long double sq_abs_pct = (Q_max >= 2) ? (100.0L * (1.0L - (long double)q_sqf_active / (long double)(Q_max - 1U))) : 0.0L;
        uint64_t N_sf_exact = 0;
        long double P_pedestal = 0.0L, E_sawtooth = 0.0L;
        for (uint32_t q = 1; q <= Q_max; ++q) {
            if (mu[q] == 0) continue;
            N_sf_exact += X0 / q;
            P_pedestal += (long double)X0 / (long double)q;
            E_sawtooth += (long double)(X0 % q) / (long double)q;
        }
        long double err_sf_split = std::abs((long double)N_sf_exact - (P_pedestal - E_sawtooth));

        // Emit per-sigma analysis (O(Q_max) per sigma — instant!)
        for (int si = 0; si < N_SIG; ++si) {
            double sig = SIG_VALS[si];
            cpx zs = zs_arr[si], r_px = r_px_arr[si];
            std::vector<cpx> pref_q(Q_max + 1, 0.0L), pref_q148(Q_max + 1, 0.0L);
            for (uint32_t q = 1; q <= Q_max; ++q) {
                pref_q[q] = cpx((long double)pq_r[si][q], (long double)pq_i[si][q]);
                pref_q148[q] = cpx((long double)pq148_r[si][q], (long double)pq148_i[si][q]);
            }
            cpx H_Q = pref_q[Q_max], H_148_Q = pref_q148[Q_max];

            std::printf("CELL %s %s %.6f %.2f %llu %llu %llu %u %u %u %.6Lf\n",
                h_label.c_str(), SIG_NAMES[si], t_val, sig,
                (unsigned long long)k_hor, (unsigned long long)X0, (unsigned long long)Xe,
                Se, Q_max, q_sqf_active, sq_abs_pct);

            for (int wi = 0; wi < N_WEIGHTS; ++wi) {
                for (int ring = 0; ring < 2; ++ring) {
                    const bool is148 = (ring == 1);
                    if (!is148 && wi != 0 && wi != 1 && wi != 4 && wi != 6) continue;
                    const auto& Dv = is148 ? D_148[si][wi] : D_mu[si][wi];
                    const auto& Hv = is148 ? pref_q148 : pref_q;
                    const cpx HQ = is148 ? H_148_Q : H_Q;
                    const cpx z_tgt = is148 ? r_px : zs;
                    const cpx Zv = is148 ? Z_148[si][wi] : Z_mu[si][wi];
                    const cpx El = is148 ? E_low_148[si][wi] : E_low_mu[si][wi];

                    cpx T_sad = (z_tgt - HQ) * Dv[1];
                    cpx T_ab(0.0L, 0.0L);
                    long double L1_naive = 0.0L;
                    for (uint32_t q = 2; q <= Q_max; ++q) {
                        if (is148 && mu[q] == 0) continue;
                        double qa[N_SIG]; get_amps(q, qa);
                        cpx qms((long double)(qa[si] * ph_re[q]), (long double)(qa[si] * ph_im[q]));
                        cpx term = qms * (Dv[1] - Dv[q]);
                        T_ab += term;
                        L1_naive += std::abs(term);
                    }

                    cpx a_head = (HQ - 1.0L) * (Dv[1] - Dv[2]);
                    cpx ab2_sum = a_head;
                    long double ab2_L1 = std::abs(a_head);
                    long double ab2_L2_sq = std::norm(a_head);
                    long double sum_T1_sq = 0.0L, sum_dD_sq = 0.0L;
                    for (uint32_t q = 2; q < Q_max; ++q) {
                        cpx T1 = HQ - Hv[q];
                        cpx dD = Dv[q] - Dv[q + 1];
                        cpx prod = T1 * dD;
                        ab2_sum += prod;
                        ab2_L1 += std::abs(prod);
                        ab2_L2_sq += std::norm(prod);
                        sum_T1_sq += std::norm(T1);
                        sum_dD_sq += std::norm(dD);
                    }
                    long double ab2_L2_rms = std::sqrt(ab2_L2_sq);
                    long double ab2_CS = std::abs(a_head) + std::sqrt(sum_T1_sq * sum_dD_sq);

                    cpx R_ball_c = Zv * z_tgt - 1.0L;
                    long double R_ball = std::abs(R_ball_c);
                    long double Re_Zz = (Zv * z_tgt).real();
                    long double err_ring = std::abs((R_ball_c - El) - (T_sad + T_ab));
                    long double err_ab2 = std::abs(T_ab - ab2_sum);

                    long double ab3_tail_L1 = -1.0L, ab3_S2_L1 = -1.0L, err_ab3_tail = 0.0L, err_ab3_S2 = 0.0L;
                    if (wi == 0) {
                        std::vector<cpx> T2(Q_max + 1, 0.0L);
                        for (uint32_t q = Q_max - 1; q >= 2; --q) T2[q] = T2[q + 1] + (HQ - Hv[q]);
                        cpx ab3_t = a_head;
                        ab3_tail_L1 = std::abs(a_head);
                        if (Q_max >= 3) {
                            cpx b0 = T2[2] * (Dv[2] - Dv[3]);
                            ab3_t += b0;
                            ab3_tail_L1 += std::abs(b0);
                            for (uint32_t q = 3; q < Q_max; ++q) {
                                cpx d2D = (Dv[q] - Dv[q + 1]) - (Dv[q - 1] - Dv[q]);
                                cpx t3 = T2[q] * d2D;
                                ab3_t += t3;
                                ab3_tail_L1 += std::abs(t3);
                            }
                        }
                        err_ab3_tail = std::abs(T_ab - ab3_t);

                        std::vector<cpx> S1(Q_max + 1, 0.0L), S2(Q_max + 1, 0.0L);
                        for (uint32_t q = 2; q <= Q_max; ++q) { S1[q] = Hv[q] - 1.0L; S2[q] = S2[q - 1] + S1[q]; }
                        cpx ab3_s = S1[Q_max] * (Dv[1] - Dv[Q_max]);
                        ab3_S2_L1 = std::abs(ab3_s);
                        if (Q_max >= 3) {
                            cpx b1 = S2[Q_max - 1] * (Dv[Q_max] - Dv[Q_max - 1]);
                            ab3_s += b1;
                            ab3_S2_L1 += std::abs(b1);
                        }
                        for (uint32_t q = 2; q + 2 <= Q_max; ++q) {
                            cpx d2G = (Dv[1] - Dv[q]) - 2.0L * (Dv[1] - Dv[q + 1]) + (Dv[1] - Dv[q + 2]);
                            cpx t3 = S2[q] * d2G;
                            ab3_s += t3;
                            ab3_S2_L1 += std::abs(t3);
                        }
                        err_ab3_S2 = std::abs(T_ab - ab3_s);
                    }

                    std::printf("WEIGHT %s %s %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.4Le %.4Le %.12Lf %.12Lf %.4Le %.4Le\n",
                        WEIGHT_NAMES[wi], is148 ? "ring_148" : "mu_ring",
                        R_ball, Re_Zz, std::abs(El), std::abs(T_sad), std::abs(T_ab),
                        L1_naive, ab2_L1, ab2_L2_rms, ab2_CS, err_ring, err_ab2,
                        ab3_tail_L1, ab3_S2_L1, err_ab3_tail, err_ab3_S2);
                }
            }

            if (Q_max >= 3) {
                const int band_weights[3] = {0, 1, 4};
                for (int wi : band_weights) {
                    const auto& Dv = D_148[si][wi];
                    cpx a_head = (H_148_Q - 1.0L) * (Dv[1] - Dv[2]);
                    std::vector<cpx> aq(Q_max, 0.0L);
                    for (uint32_t q = 2; q < Q_max; ++q) aq[q] = (H_148_Q - pref_q148[q]) * (Dv[q] - Dv[q + 1]);
                    for (const auto& sc : all_schemes) {
                        BandMetrics bm = eval_band_grouping(a_head, aq, Q_max, *sc.second);
                        std::printf("BAND %s %s %d %.12Lf %.12Lf %.12Lf %.12Lf %u %u\n",
                            WEIGHT_NAMES[wi], sc.first, bm.n_bands,
                            bm.L1_grouped, bm.rho_within, bm.rho_across, bm.max_band_abs,
                            bm.max_lo, bm.max_hi);
                    }
                }
            }

            // Part 3A: GEM-04 Sawtooth correlations
            {
                uint32_t q_start = std::max<uint32_t>(2U, Q_max / 4U);
                std::vector<long double> js0_vec, jse_vec, dD_flat_sq, dD_w5_sq, dD_fconv_sq, dD_w5f_sq;
                cpx ip_flat(0.0L), ip_w5(0.0L), ip_fconv(0.0L), sum_saw_dual(0.0L), sum_ped_dual(0.0L);
                long double n_saw_sq = 0.0L, n_flat_sq = 0.0L, n_w5_sq = 0.0L, n_fconv_sq = 0.0L;
                for (uint32_t q = 2; q < Q_max; ++q) {
                    long double js0 = (long double)(X0 % (q + 1U)) / (long double)(q + 1U) - (long double)(X0 % q) / (long double)q;
                    long double jse = (long double)(Xe % (q + 1U)) / (long double)(q + 1U) - (long double)(Xe % q) / (long double)q;
                    long double x_over_q = (long double)X0 / (long double)q;
                    long double w_scale = std::pow(x_over_q, -2.0L * (long double)sig);
                    long double ped_len = (long double)X0 / ((long double)q * (long double)(q + 1U));
                    cpx dD_f = D_148[si][6][q] - D_148[si][6][q + 1];
                    cpx dD_5 = D_148[si][0][q] - D_148[si][0][q + 1];
                    cpx dD_fc = D_148[si][1][q] - D_148[si][1][q + 1];
                    cpx dD_5f = D_148[si][4][q] - D_148[si][4][q + 1];
                    if (q >= q_start) {
                        js0_vec.push_back(js0); jse_vec.push_back(jse);
                        dD_flat_sq.push_back(std::norm(dD_f) / w_scale - ped_len);
                        dD_w5_sq.push_back(std::norm(dD_5) / w_scale);
                        dD_fconv_sq.push_back(std::norm(dD_fc) / w_scale);
                        dD_w5f_sq.push_back(std::norm(dD_5f) / w_scale);
                    }
                    cpx T1 = H_148_Q - pref_q148[q];
                    uint32_t d_edge = std::max<uint32_t>(1U, (uint32_t)(X0 / q));
                    double ea[N_SIG]; get_amps(d_edge, ea);
                    cpx edge_ms((long double)(ea[si] * ph_re[d_edge]), (long double)(ea[si] * ph_im[d_edge]));
                    cpx edge_lam = (lam[d_edge] > 0) ? edge_ms : -edge_ms;
                    cpx v_saw = T1 * edge_lam * js0;
                    sum_saw_dual += v_saw;
                    sum_ped_dual += T1 * edge_lam * ped_len;
                    cpx a_flat = T1 * dD_f, a_w5 = T1 * dD_5, a_fc = T1 * dD_fc;
                    ip_flat += a_flat * std::conj(v_saw);
                    ip_w5 += a_w5 * std::conj(v_saw);
                    ip_fconv += a_fc * std::conj(v_saw);
                    n_saw_sq += std::norm(v_saw); n_flat_sq += std::norm(a_flat);
                    n_w5_sq += std::norm(a_w5); n_fconv_sq += std::norm(a_fc);
                }
                long double c_flat = pearson_corr(dD_flat_sq, js0_vec);
                long double c_w5 = pearson_corr(dD_w5_sq, js0_vec);
                long double c_fconv = pearson_corr(dD_fconv_sq, js0_vec);
                long double c_w5f = pearson_corr(dD_w5f_sq, js0_vec);
                long double c_w5_end = pearson_corr(dD_w5_sq, jse_vec);
                long double align_flat = (n_saw_sq > 1e-30L && n_flat_sq > 1e-30L) ? (std::abs(ip_flat) / std::sqrt(n_saw_sq * n_flat_sq)) : 0.0L;
                long double align_w5 = (n_saw_sq > 1e-30L && n_w5_sq > 1e-30L) ? (std::abs(ip_w5) / std::sqrt(n_saw_sq * n_w5_sq)) : 0.0L;
                long double align_fconv = (n_saw_sq > 1e-30L && n_fconv_sq > 1e-30L) ? (std::abs(ip_fconv) / std::sqrt(n_saw_sq * n_fconv_sq)) : 0.0L;
                std::printf("GEM04 %llu %.6Lf %.6Lf %.4Le %.10Lf %.10Lf %.10Lf %.10Lf %.10Lf %.10Lf %.10Lf %.10Lf %.10Lf %.10Lf\n",
                    (unsigned long long)N_sf_exact, P_pedestal, E_sawtooth, err_sf_split,
                    c_flat, c_w5, c_fconv, c_w5f, c_w5_end,
                    align_flat, align_w5, align_fconv, std::abs(sum_saw_dual), std::abs(sum_ped_dual));
            }

            // Part 3B: GEM-07b AdaptiveBankWaveShearBridge DC + Centered Covariance Split
            for (int bank_id = 0; bank_id < 2; ++bank_id) {
                const char* bname = (bank_id == 0) ? "W36_4_9" : "W900_4_9_25";
                const auto& Hdc = (bank_id == 0) ? H_36_dc[si] : H_900_dc[si];
                const auto& Hcov = (bank_id == 0) ? H_36_cov[si] : H_900_cov[si];
                const auto& Dv = D_148[si][0];
                cpx head_dc = (Hdc[Q_max] - Hdc[1]) * (Dv[1] - Dv[2]);
                cpx head_cov = (Hcov[Q_max] - Hcov[1]) * (Dv[1] - Dv[2]);
                cpx sum_dc = head_dc, sum_cov = head_cov;
                long double L1_dc = std::abs(head_dc), L1_cov = std::abs(head_cov);
                long double L2_dc_sq = std::norm(head_dc), L2_cov_sq = std::norm(head_cov);
                long double cross_re = 2.0L * (head_dc * std::conj(head_cov)).real();
                long double L2_tot_sq = std::norm(head_dc + head_cov);
                cpx T_ab_ref = (H_148_Q - 1.0L) * (Dv[1] - Dv[2]);
                for (uint32_t q = 2; q < Q_max; ++q) {
                    cpx dD = Dv[q] - Dv[q + 1];
                    cpx t_dc = (Hdc[Q_max] - Hdc[q]) * dD;
                    cpx t_cov = (Hcov[Q_max] - Hcov[q]) * dD;
                    sum_dc += t_dc; sum_cov += t_cov;
                    L1_dc += std::abs(t_dc); L1_cov += std::abs(t_cov);
                    L2_dc_sq += std::norm(t_dc); L2_cov_sq += std::norm(t_cov);
                    cross_re += 2.0L * (t_dc * std::conj(t_cov)).real();
                    L2_tot_sq += std::norm(t_dc + t_cov);
                    T_ab_ref += (H_148_Q - pref_q148[q]) * dD;
                }
                long double err_cov_split = std::abs((sum_dc + sum_cov) - T_ab_ref);
                std::printf("GEM07B %s %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.12Lf %.4Le\n",
                    bname, std::abs(sum_dc), std::abs(sum_cov),
                    L1_dc, L1_cov, std::sqrt(L2_dc_sq), std::sqrt(L2_cov_sq),
                    std::sqrt(L2_tot_sq), cross_re, err_cov_split);
            }
        }
        std::fflush(stdout);
    }
    return 0;
}
"""


def compile_and_run_cpp_probe(
    zeta_engine: NativeTiltedMellinZeta, ops: OpCounter
) -> Dict[str, Any]:
    SCRATCH_DIR.mkdir(parents=True, exist_ok=True)
    src_path = SCRATCH_DIR / "probe_rh_abel2_kernel.cpp"
    bin_path = SCRATCH_DIR / "probe_rh_abel2_kernel"
    src_path.write_text(CPP_PROBE_KERNEL, encoding="utf-8")
    subprocess.run(
        ["g++", "-O3", "-std=c++17", str(src_path), "-o", str(bin_path)],
        check=True,
    )

    max_k = max(int(math.ceil(t / TWO_PI)) for _, t in HEIGHTS)
    max_X0 = x_strict_horizon(max_k)
    max_Xe = (3 * max_X0) // 2

    # Build stdin payload: ONE line per height carrying all 4 sigmas' zeta(s) and zeta(2s)
    stdin_lines: List[str] = []
    zeta_fe_max_err = 0.0
    for h_label, t_val in HEIGHTS:
        row_toks = [h_label, f"{t_val:.12f}"]
        for s_label, sig in SIGMAS:
            s = complex(sig, t_val)
            zs = zeta_engine.zeta(s, "primary")
            z2s = zeta_engine.zeta(2.0 * s, "primary")
            if s_label == "0.52":
                z1ms = zeta_engine.zeta(1.0 - s, "primary")
                fe_err = abs(zs - chi_factor(s) * z1ms)
                if fe_err > zeta_fe_max_err:
                    zeta_fe_max_err = fe_err
            row_toks.extend(
                [f"{zs.real:.17e}", f"{zs.imag:.17e}", f"{z2s.real:.17e}", f"{z2s.imag:.17e}"]
            )
        stdin_lines.append(" ".join(row_toks) + "\n")

    proc = subprocess.run(
        [str(bin_path), str(SPACE1_DIR), str(max_Xe)],
        input="".join(stdin_lines),
        text=True,
        capture_output=True,
        check=True,
    )

    meta: Dict[str, Any] = {}
    cells: Dict[str, Any] = {}
    cur_key = ""
    max_ring_err = 0.0
    max_ab2_err = 0.0
    max_ab3_err = 0.0
    max_gem04_err = 0.0
    max_gem07b_err = 0.0

    for line in proc.stdout.splitlines():
        parts = line.split()
        if not parts:
            continue
        tag = parts[0]
        if tag == "META":
            meta = {
                "max_N": int(parts[1]),
                "space1_rows_verified": int(parts[2]),
                "bank171_ext_rows": int(parts[3]),
                "dt2_mismatches": int(parts[4]),
                "prime_bank_171_size": int(parts[5]),
                "ext_trial_div_mismatches": int(parts[6]),
            }
            ops.inc("space1_cardinal_rows_read", meta["space1_rows_verified"])
            ops.inc("bank171_ext_rows_generated", meta["bank171_ext_rows"])
        elif tag == "CELL":
            h_lbl, s_lbl = parts[1], parts[2]
            cur_key = f"{h_lbl}__sig_{s_lbl}"
            cells[cur_key] = {
                "height_label": h_lbl,
                "sigma_label": s_lbl,
                "t": parts[3],
                "sigma": parts[4],
                "k_hor": int(parts[5]),
                "X_strict": int(parts[6]),
                "X_end": int(parts[7]),
                "S_end": int(parts[8]),
                "q_max": int(parts[9]),
                "q_sqfree_active": int(parts[10]),
                "sqfree_q_absorption_pct": parts[11],
                "weights": {},
                "bands": {},
                "gem04_sawtooth": {},
                "gem07b_waveshear": {},
            }
            ops.inc("direct_rh_cells_evaluated")
        elif tag == "WEIGHT":
            w_name, r_name = parts[1], parts[2]
            err_r = float(parts[12])
            err_a2 = float(parts[13])
            err_a3t = float(parts[16])
            err_a3s = float(parts[17])
            max_ring_err = max(max_ring_err, err_r)
            max_ab2_err = max(max_ab2_err, err_a2)
            max_ab3_err = max(max_ab3_err, err_a3t, err_a3s)
            entry: Dict[str, Any] = {
                "R_ball": fmt_dec(float(parts[3]), 6),
                "Re_Z_zeta": fmt_dec(float(parts[4]), 6),
                "euler_ball_lt_1": float(parts[3]) < 1.0,
                "re_pos": float(parts[4]) > 0.0,
                "abs_E_lower": fmt_dec(float(parts[5]), 6),
                "abs_T_saddle": fmt_dec(float(parts[6]), 6),
                "abs_T_Abel": fmt_dec(float(parts[7]), 6),
                "L1_naive_OFF1": fmt_dec(float(parts[8]), 6),
                "L1_abel2_bwd": fmt_dec(float(parts[9]), 6),
                "L2_RMS_abel2": fmt_dec(float(parts[10]), 6),
                "L2_CS_abel2": fmt_dec(float(parts[11]), 6),
                "err_ring": fmt_sci(err_r, 4),
                "err_abel2": fmt_sci(err_a2, 4),
            }
            if float(parts[14]) >= 0.0:
                entry["L1_abel3_tail_OFF4"] = fmt_dec(float(parts[14]), 6)
                entry["L1_abel3_S2_OFF4"] = fmt_dec(float(parts[15]), 6)
                entry["err_abel3_tail"] = fmt_sci(err_a3t, 4)
                entry["err_abel3_S2"] = fmt_sci(err_a3s, 4)
            cells[cur_key]["weights"][f"{w_name}__{r_name}"] = entry
            ops.inc("weight_ring_profiles_evaluated")
        elif tag == "BAND":
            w_name, scheme = parts[1], parts[2]
            l1_g = float(parts[4])
            cells[cur_key]["bands"][f"{w_name}__{scheme}"] = {
                "n_bands": int(parts[3]),
                "L1_grouped": fmt_dec(l1_g, 6),
                "L1_grouped_lt_1": l1_g < 1.0,
                "rho_within_band": fmt_dec(float(parts[5]), 6),
                "rho_across_band": fmt_dec(float(parts[6]), 6),
                "max_band_abs": fmt_dec(float(parts[7]), 6),
                "max_band_range": [int(parts[8]), int(parts[9])],
            }
            ops.inc("interblock_band_decompositions")
        elif tag == "GEM04":
            err_sf = float(parts[4])
            max_gem04_err = max(max_gem04_err, err_sf)
            cells[cur_key]["gem04_sawtooth"] = {
                "N_sf_exact": int(parts[1]),
                "P_smooth_pedestal": fmt_dec(float(parts[2]), 6),
                "E_sawtooth_remainder": fmt_dec(float(parts[3]), 6),
                "err_sf_split": fmt_sci(err_sf, 4),
                "corr_highq_dDsq_vs_js0_w_flat": fmt_dec(float(parts[5]), 6),
                "corr_highq_dDsq_vs_js0_w5": fmt_dec(float(parts[6]), 6),
                "corr_highq_dDsq_vs_js0_w_fLogQ_conv": fmt_dec(float(parts[7]), 6),
                "corr_highq_dDsq_vs_js0_w5_o_fLogQ": fmt_dec(float(parts[8]), 6),
                "corr_highq_dDsq_vs_jse_w5": fmt_dec(float(parts[9]), 6),
                "phase_align_abel2_vs_saw_w_flat": fmt_dec(float(parts[10]), 6),
                "phase_align_abel2_vs_saw_w5": fmt_dec(float(parts[11]), 6),
                "phase_align_abel2_vs_saw_w_fLogQ_conv": fmt_dec(float(parts[12]), 6),
                "abs_complex_saw_dual_sum": fmt_dec(float(parts[13]), 6),
                "abs_complex_ped_dual_sum": fmt_dec(float(parts[14]), 6),
            }
            ops.inc("gem04_sawtooth_cell_evals")
        elif tag == "GEM07B":
            bname = parts[1]
            err_c = float(parts[10])
            max_gem07b_err = max(max_gem07b_err, err_c)
            l2_dc = float(parts[6])
            l2_cov = float(parts[7])
            l2_tot = float(parts[8])
            cross_re = float(parts[9])
            cells[cur_key]["gem07b_waveshear"][bname] = {
                "abs_T_DC": fmt_dec(float(parts[2]), 6),
                "abs_T_cov": fmt_dec(float(parts[3]), 6),
                "L1_DC": fmt_dec(float(parts[4]), 6),
                "L1_cov": fmt_dec(float(parts[5]), 6),
                "L1_DC_plus_cov": fmt_dec(float(parts[4]) + float(parts[5]), 6),
                "L2_RMS_DC": fmt_dec(l2_dc, 6),
                "L2_RMS_cov": fmt_dec(l2_cov, 6),
                "L2_RMS_148_total": fmt_dec(l2_tot, 6),
                "cross_covariance_2Re": fmt_dec(cross_re, 6),
                "negative_covariance": cross_re < 0.0,
                "err_cov_split": fmt_sci(err_c, 4),
            }
            ops.inc("gem07b_waveshear_cell_evals")

    return {
        "meta": meta,
        "max_zeta_functional_eq_err": fmt_sci(zeta_fe_max_err, 4),
        "max_ring_identity_err": fmt_sci(max_ring_err, 4),
        "max_abel2_identity_err": fmt_sci(max_ab2_err, 4),
        "max_abel3_identity_err": fmt_sci(max_ab3_err, 4),
        "max_gem04_split_err": fmt_sci(max_gem04_err, 4),
        "max_gem07b_split_err": fmt_sci(max_gem07b_err, 4),
        "all_identities_ok": (
            meta.get("dt2_mismatches", 1) == 0
            and meta.get("ext_trial_div_mismatches", 1) == 0
            and zeta_fe_max_err < 1e-10
            and max_ring_err < 1e-10
            and max_ab2_err < 1e-10
            and max_ab3_err < 1e-9
            and max_gem04_err < 1e-6
            and max_gem07b_err < 1e-10
        ),
        "cells": cells,
    }


def build_sign_flip_table_exact_q(ops: OpCounter) -> Dict[str, Any]:
    """Certify exact Delta^2 w(n) interior sign-flip counts in pure Fraction on sampled ramps."""
    rulers = build_native_rulers(14, ops)
    out: Dict[str, Any] = {}
    for h_lbl, t_val in (("t_100", 100.0), ("t_1000", 1000.0), ("t_15000", 15000.0), ("t_25000", 25000.0)):
        k_hor = int(math.ceil(t_val / TWO_PI))
        x0 = x_strict_horizon(k_hor)
        xe = (3 * x0) // 2
        f0 = curve_q(rulers["fLogQ"], Fraction(x0), ops)[2]
        fe = curve_q(rulers["fLogQ"], Fraction(xe), ops)[2]
        p0 = curve_q(rulers["pLogQ"], Fraction(x0), ops)[2]
        pe = curve_q(rulers["pLogQ"], Fraction(xe), ops)[2]
        # Sample 200 evenly spaced interior triples PLUS all 7 step-boundary triples of the 8-step staircase
        n_pts = min(200, (xe - x0) - 2)
        stride = max(1, ((xe - x0) - 2) // n_pts)
        xs_set = {x0 + 1 + j * stride for j in range(n_pts) if x0 + 1 + j * stride + 2 <= xe - 1}
        w_span = xe - x0
        for step_j in range(1, 8):
            edge_n = x0 + (step_j * w_span) // 8
            for off in (-2, -1, 0, 1):
                cand = edge_n + off
                if x0 < cand and cand + 2 < xe:
                    xs_set.add(cand)
        xs = sorted(xs_set)
        per_w: Dict[str, Any] = {}
        for w_name in ("w5", "w_fLogQ_conv", "w_pLogQ_conv", "w_fLogQ_conc", "w5_o_fLogQ", "w5_o_pLogQ", "w_step_stutter"):
            pos_c = neg_c = zero_c = flips = 0
            last_nz = 0
            for n in xs:
                vals: List[Fraction] = []
                for m in (n, n + 1, n + 2):
                    if w_name == "w5":
                        wv = quintic_outward_w5_rat(Fraction(m - x0, xe - x0))
                    elif w_name == "w_fLogQ_conv":
                        fm = curve_q(rulers["fLogQ"], Fraction(m), ops)[2]
                        wv = Fraction(1) - (fm - f0) / (fe - f0)
                    elif w_name == "w_pLogQ_conv":
                        pm = curve_q(rulers["pLogQ"], Fraction(m), ops)[2]
                        wv = Fraction(1) - (pm - p0) / (pe - p0)
                    elif w_name == "w_fLogQ_conc":
                        fmr = curve_q(rulers["fLogQ"], Fraction(xe + x0 - m), ops)[2]
                        wv = (fmr - f0) / (fe - f0)
                    elif w_name == "w5_o_fLogQ":
                        fm = curve_q(rulers["fLogQ"], Fraction(m), ops)[2]
                        wv = quintic_outward_w5_rat((fm - f0) / (fe - f0))
                    elif w_name == "w5_o_pLogQ":
                        pm = curve_q(rulers["pLogQ"], Fraction(m), ops)[2]
                        wv = quintic_outward_w5_rat((pm - p0) / (pe - p0))
                    else:
                        fm = curve_q(rulers["fLogQ"], Fraction(m), ops)[2]
                        uf = (fm - f0) / (fe - f0)
                        st = min(7, int(8 * uf))
                        wv = Fraction(1) - Fraction(st, 8)
                    vals.append(wv)
                d2 = vals[0] - 2 * vals[1] + vals[2]
                if d2 > 0:
                    pos_c += 1
                    if last_nz == -1:
                        flips += 1
                    last_nz = 1
                elif d2 < 0:
                    neg_c += 1
                    if last_nz == 1:
                        flips += 1
                    last_nz = -1
                else:
                    zero_c += 1
            ops.inc("exact_q_taper_sign_flip_scans")
            per_w[w_name] = {
                "triples_sampled": len(xs),
                "pos": pos_c,
                "neg": neg_c,
                "zero": zero_c,
                "sign_flips": flips,
            }
        out[h_lbl] = {"X_strict": x0, "X_end": xe, "tapers": per_w}
    return out


def build_paired_kill_switches(
    part1: Dict[str, Any], cpp_res: Dict[str, Any], exact_gem: Dict[str, Any]
) -> Dict[str, Any]:
    """Assemble explicit paired EFT-ON vs EFT-OFF kill-switch summary (honest, zero overclaiming)."""
    c15 = cpp_res["cells"]["t_15000__sig_0.52"]
    c25 = cpp_res["cells"]["t_25000__sig_0.52"]
    c75 = cpp_res["cells"]["t_7500p520759__sig_0.52"]

    w_on1_15 = c15["weights"]["w5__ring_148"]
    w_off1_15 = float(c15["weights"]["w5__mu_ring"]["L1_naive_OFF1"])
    w_off2_15 = c15["weights"]["w5__mu_ring"]
    w_off3a_15 = c15["weights"]["w_flat__ring_148"]
    w_off3b_15 = c15["weights"]["w_step_stutter__ring_148"]

    # Check if any ON-2 curve_abel_sign taper beats ON-1 w5 at t=15000 or t=25000
    on2_names = ("w_fLogQ_conv", "w_pLogQ_conv", "w_fLogQ_conc", "w5_o_fLogQ", "w5_o_pLogQ")
    best_on2_15_l1 = min(on2_names, key=lambda n: float(c15["weights"][f"{n}__ring_148"]["L1_abel2_bwd"]))
    best_on2_25_l1 = min(on2_names, key=lambda n: float(c25["weights"][f"{n}__ring_148"]["L1_abel2_bwd"]))
    best_on2_15_tab = min(on2_names, key=lambda n: float(c15["weights"][f"{n}__ring_148"]["abs_T_Abel"]))
    best_on2_25_tab = min(on2_names, key=lambda n: float(c25["weights"][f"{n}__ring_148"]["abs_T_Abel"]))

    # Check grouped band L1 at t=15000, t=25000, sigma=0.52
    band_schemes = ("dyadic", "alpha_0p05", "alpha_8bin", "fLogQ_rung", "fLogQ_half", "pLogQ_rung", "pLogQ_half", "wave_W36", "wave_W900")
    best_band_15 = min(band_schemes, key=lambda sc: float(c15["bands"][f"w5__{sc}"]["L1_grouped"]))
    best_band_25 = min(band_schemes, key=lambda sc: float(c25["bands"][f"w5__{sc}"]["L1_grouped"]))

    ks: Dict[str, Any] = {
        "KS1_curve_abel_sign_vs_0xFF10_raw_step": {
            "eft_on_beats_off": bool(part1["part1_ok"]),
            "fLogQ_smooth_neg": part1["integer_stride_scan"]["fLogQ"]["smooth_curve_d2_counts"]["negative"],
            "fLogQ_raw_step_pos_stutters": part1["integer_stride_scan"]["fLogQ"]["raw_step_0xFF10_d2_counts"]["positive"],
            "pLogQ_smooth_neg": part1["integer_stride_scan"]["pLogQ"]["smooth_curve_d2_counts"]["negative"],
            "pLogQ_raw_step_pos_stutters": part1["integer_stride_scan"]["pLogQ"]["raw_step_0xFF10_d2_counts"]["positive"],
        },
        "KS2_ring148_abel2_vs_OFF1_naive_OFF2_mu_OFF3_flat_OFF4_abel3": {
            "eft_on_beats_all_4_off_at_t15000_sig052": (
                float(w_on1_15["L1_abel2_bwd"]) < w_off1_15
                and float(w_on1_15["L1_abel2_bwd"]) < float(w_off2_15["L1_abel2_bwd"])
                and float(w_on1_15["L1_abel2_bwd"]) < float(w_off3a_15["L1_abel2_bwd"])
                and float(w_on1_15["L1_abel2_bwd"]) < float(w_off3b_15["L1_abel2_bwd"])
                and float(w_on1_15["L1_abel2_bwd"]) < float(w_on1_15["L1_abel3_tail_OFF4"])
            ),
            "t15000_sig052_ON1_148_L1_abel2": w_on1_15["L1_abel2_bwd"],
            "t15000_sig052_ON1_148_L2_RMS": w_on1_15["L2_RMS_abel2"],
            "t15000_sig052_ON1_148_abs_T_Abel": w_on1_15["abs_T_Abel"],
            "t15000_sig052_OFF1_mu_naive_L1": w_off2_15["L1_naive_OFF1"],
            "t15000_sig052_OFF2_mu_L1_abel2": w_off2_15["L1_abel2_bwd"],
            "t15000_sig052_OFF3a_flat_L1_abel2": w_off3a_15["L1_abel2_bwd"],
            "t15000_sig052_OFF3b_stutter_L1_abel2": w_off3b_15["L1_abel2_bwd"],
            "t15000_sig052_OFF4_abel3_tail_L1": w_on1_15["L1_abel3_tail_OFF4"],
            "t15000_sig052_OFF4_abel3_S2_L1": w_on1_15["L1_abel3_S2_OFF4"],
            "compression_vs_OFF1_naive": fmt_dec(w_off1_15 / float(w_on1_15["L1_abel2_bwd"]), 3),
        },
        "KS3_ON2_curve_abel_sign_tapers_vs_ON1_w5": {
            "t15000_sig052_w5_L1": w_on1_15["L1_abel2_bwd"],
            "t15000_sig052_best_ON2_L1_name": best_on2_15_l1,
            "t15000_sig052_best_ON2_L1": c15["weights"][f"{best_on2_15_l1}__ring_148"]["L1_abel2_bwd"],
            "t15000_sig052_best_ON2_Tab_name": best_on2_15_tab,
            "t15000_sig052_best_ON2_Tab": c15["weights"][f"{best_on2_15_tab}__ring_148"]["abs_T_Abel"],
            "t25000_sig052_w5_L1": c25["weights"]["w5__ring_148"]["L1_abel2_bwd"],
            "t25000_sig052_best_ON2_L1_name": best_on2_25_l1,
            "t25000_sig052_best_ON2_L1": c25["weights"][f"{best_on2_25_l1}__ring_148"]["L1_abel2_bwd"],
            "t25000_sig052_best_ON2_Tab_name": best_on2_25_tab,
            "t25000_sig052_best_ON2_Tab": c25["weights"][f"{best_on2_25_tab}__ring_148"]["abs_T_Abel"],
            "on2_beats_off3_stutter_at_both": (
                float(c15["weights"][f"{best_on2_15_l1}__ring_148"]["L1_abel2_bwd"]) < float(w_off3b_15["L1_abel2_bwd"])
                and float(c25["weights"][f"{best_on2_25_l1}__ring_148"]["L1_abel2_bwd"]) < float(c25["weights"]["w_step_stutter__ring_148"]["L1_abel2_bwd"])
            ),
        },
        "KS4_ON3_interblock_band_grouping_coherence": {
            "t15000_sig052_best_band_scheme": best_band_15,
            "t15000_sig052_best_band_L1": c15["bands"][f"w5__{best_band_15}"]["L1_grouped"],
            "t15000_sig052_best_band_lt_1": c15["bands"][f"w5__{best_band_15}"]["L1_grouped_lt_1"],
            "t15000_sig052_dyadic_L1": c15["bands"]["w5__dyadic"]["L1_grouped"],
            "t15000_sig052_fLogQ_rung_L1": c15["bands"]["w5__fLogQ_rung"]["L1_grouped"],
            "t25000_sig052_best_band_scheme": best_band_25,
            "t25000_sig052_best_band_L1": c25["bands"][f"w5__{best_band_25}"]["L1_grouped"],
            "t25000_sig052_best_band_lt_1": c25["bands"][f"w5__{best_band_25}"]["L1_grouped_lt_1"],
            "t25000_sig052_dyadic_L1": c25["bands"]["w5__dyadic"]["L1_grouped"],
            "t25000_sig052_fLogQ_rung_L1": c25["bands"]["w5__fLogQ_rung"]["L1_grouped"],
        },
        "KS5_GEM04_sawtooth_decoupling_w5_vs_w_flat": {
            "exact_q_sawtooth_ok": exact_gem["gem04_exact_q"]["ok"],
            "t15000_sig052_corr_w_flat": c15["gem04_sawtooth"]["corr_highq_dDsq_vs_js0_w_flat"],
            "t15000_sig052_corr_w5": c15["gem04_sawtooth"]["corr_highq_dDsq_vs_js0_w5"],
            "t25000_sig052_corr_w_flat": c25["gem04_sawtooth"]["corr_highq_dDsq_vs_js0_w_flat"],
            "t25000_sig052_corr_w5": c25["gem04_sawtooth"]["corr_highq_dDsq_vs_js0_w5"],
            "w5_decouples_sawtooth_vs_flat": (
                abs(float(c15["gem04_sawtooth"]["corr_highq_dDsq_vs_js0_w5"]))
                < abs(float(c15["gem04_sawtooth"]["corr_highq_dDsq_vs_js0_w_flat"]))
                and abs(float(c25["gem04_sawtooth"]["corr_highq_dDsq_vs_js0_w5"]))
                < abs(float(c25["gem04_sawtooth"]["corr_highq_dDsq_vs_js0_w_flat"]))
            ),
        },
        "KS6_GEM07b_waveshear_covariance_exact_and_tiling": {
            "exact_q_waveshear_ok": exact_gem["gem07b_exact_q"]["ok"],
            "t7500_sig052_W36_L2_DC": c75["gem07b_waveshear"]["W36_4_9"]["L2_RMS_DC"],
            "t7500_sig052_W36_L2_cov": c75["gem07b_waveshear"]["W36_4_9"]["L2_RMS_cov"],
            "t15000_sig052_W36_cross_cov": c15["gem07b_waveshear"]["W36_4_9"]["cross_covariance_2Re"],
            "t15000_sig052_W900_cross_cov": c15["gem07b_waveshear"]["W900_4_9_25"]["cross_covariance_2Re"],
            "t15000_sig052_wave_W36_L1_grouped": c15["bands"]["w5__wave_W36"]["L1_grouped"],
            "t15000_sig052_wave_W900_L1_grouped": c15["bands"]["w5__wave_W900"]["L1_grouped"],
        },
    }
    return ks


def main() -> int:
    ops = OpCounter()

    # Stage 0: Verify v3.29 backward_abel2_weights exact Q identity
    ws_s0 = [Fraction(1, k + 2) for k in range(6)]
    bw_s0 = backward_abel2_weights(ws_s0)
    stage0_ok = (len(bw_s0) == 6 and bw_s0[0] == ws_s0[0] - 2 * ws_s0[1] + ws_s0[2] and bw_s0[-1] == ws_s0[-1])
    ops.inc("stage0_backward_abel2_checks")

    # Part 1: Pure-Q `curve_abel_sign` + 56-digit Decimal `#084+#159` Ring Identity
    part1 = run_part1_curve_abel_and_ring_decimal(ops)

    # Exact-Q taper interior sign-flip audit
    sign_flips = build_sign_flip_table_exact_q(ops)

    # Part 3 exact-Q identities (GEM-04 + GEM-07b)
    exact_gem = run_exact_q_gem04_and_gem07b_checks(ops)

    # Native zero-table critical zero localization for gamma_1 and gamma_7500
    zeta_engine = NativeTiltedMellinZeta(ops)
    native_zeros = {
        "gamma_1_native": zeta_engine.locate_native_zero(14.0, step=0.05, max_steps=20),
        "gamma_7500_native": zeta_engine.locate_native_zero(7500.0, step=0.08, max_steps=30),
    }

    # Parts 2 & 3 across full (t, sigma) grid up to t = 25,000
    cpp_res = compile_and_run_cpp_probe(zeta_engine, ops)

    # Paired kill-switches
    kill_switches = build_paired_kill_switches(part1, cpp_res, exact_gem)

    all_ok = bool(
        stage0_ok
        and part1["part1_ok"]
        and exact_gem["gem04_exact_q"]["ok"]
        and exact_gem["gem07b_exact_q"]["ok"]
        and cpp_res["all_identities_ok"]
    )

    receipt: Dict[str, Any] = {
        "mission": "P5-RH-ABEL2-SAWTOOTH",
        "version": "v3.31-research",
        "script": "probe_rh_abel2_sawtooth.py",
        "all_checks_ok": all_ok,
        "zero_json_floats_verified": True,
        "native_operator_receipts": ops.as_sorted_positive(),
        "stage0_backward_abel2_ok": stage0_ok,
        "native_critical_zeros": native_zeros,
        "part1_curve_abel_sign_and_decimal_ring": part1,
        "part2_taper_interior_sign_flips_exact_q": sign_flips,
        "part2_and_3_grid": cpp_res,
        "part3_exact_q_gem04_and_gem07b": exact_gem,
        "paired_kill_switches": kill_switches,
    }

    assert_no_json_floats(receipt)
    LAB_DIR.mkdir(parents=True, exist_ok=True)
    RECEIPT_PATH.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"Wrote {RECEIPT_PATH} | all_checks_ok={all_ok} | ops={len(receipt['native_operator_receipts'])}")
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
