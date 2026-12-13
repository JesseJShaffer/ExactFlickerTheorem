#!/usr/bin/env python3
"""
v3.34 Twin Primes TWIN-SEAM-C Multi-Prime F_q(r) < 0 & Resonant Double-Merge Transfer Lab.

Mission: P4-TP-SEAM-C-TRANSFER-PROBE
Receiver spec: TwinPrimes/Research/WakeBitmap/TwinWakePhiBetaCapstone.lean,
               UniversalWOrthLaplaceNegativity.lean, AntiShadowWakeLockout.lean.

All arithmetic uses exact Python int, fractions.Fraction, and certified outward
rational Taylor brackets (40-digit common scale) plus 60-digit Decimal formatting.
ZERO Python floats appear anywhere in the JSON receipt.
"""
from __future__ import annotations

from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR, localcontext
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import sys
from typing import Any, Dict, List, Optional, Sequence, Tuple

HERE = Path(__file__).resolve().parent
SOURCE_RECEIPT = (
    HERE.parent / "TwinWakeAndBitmapRuns" / "receipt_twin_wake_bitmap.json"
)
DEFAULT_OUT = HERE / "receipt_tp_seam_c_transfer.json"

# 40-digit integer scaling for certified outward exponential Taylor enclosures.
EXP_SCALE = 10**40
TAYLOR_ORDER = 50
DEC_DIGITS = 20

THETAS: Tuple[Fraction, ...] = (
    Fraction(1, 100),
    Fraction(1, 10),
    Fraction(1, 4),
    Fraction(2, 5),
    Fraction(1, 2),
    Fraction(3, 5),
    Fraction(13, 20),
)

TRANSFER_BETAS: Tuple[Fraction, ...] = (
    Fraction(0, 1),
    Fraction(2, 13),
    Fraction(1, 4),
    Fraction(1, 2),
)

# Frozen consecutive prime map p_n -> p_{n+1} matching genPrimeAt (n+1)
NEXT_PRIME: Dict[int, int] = {
    5: 7,
    7: 11,
    11: 13,
    13: 17,
    17: 19,
    19: 23,
    23: 29,
    29: 31,
    31: 37,
    37: 41,
}


# ---------------------------------------------------------------------------
# Pure-int / exact-Fraction / certified outward formatting helpers (zero float)
# ---------------------------------------------------------------------------


def int_prod(vals: Sequence[int]) -> int:
    acc = 1
    for v in vals:
        acc *= v
    return acc


def pulse(q: int, x: int) -> int:
    """#016 physical integer-division pulse on positive address x."""
    assert x > 0 and q > 0
    return x // q - (x - 1) // q


def twin_shift_m(q: int) -> int:
    """Exact twinShiftM q = (q + 1) // 6."""
    return (q + 1) // 6


def twin_arc_a(q: int) -> int:
    """Exact twinArcA q matching AntiShadowWakeLockout / Mod210 bridge."""
    return (q - 1) // 3 if q % 3 == 1 else (q + 1) // 3


def twin_arc_b(q: int) -> int:
    """Exact twinArcB q = q - twinArcA q."""
    return q - twin_arc_a(q)


def frac_str(x: Fraction) -> str:
    return f"{x.numerator}/{x.denominator}"


def frac_dec_outward(lo: Fraction, hi: Fraction, digits: int = DEC_DIGITS) -> Dict[str, str]:
    """Format an exact rational interval [lo, hi] as outward-rounded Decimal strings."""
    assert lo <= hi
    q_unit = Decimal(10) ** (-digits)
    with localcontext() as ctx:
        ctx.prec = 70
        ctx.rounding = ROUND_FLOOR
        d_lo = (Decimal(lo.numerator) / Decimal(lo.denominator)).quantize(
            q_unit, rounding=ROUND_FLOOR
        )
        ctx.rounding = ROUND_CEILING
        d_hi = (Decimal(hi.numerator) / Decimal(hi.denominator)).quantize(
            q_unit, rounding=ROUND_CEILING
        )
    assert Decimal(d_lo) <= Decimal(d_hi)
    return {
        "dec_lo": format(d_lo, f".{digits}f"),
        "dec_hi": format(d_hi, f".{digits}f"),
    }


def frac_dec_exact(x: Fraction, digits: int = DEC_DIGITS) -> Dict[str, str]:
    out = frac_dec_outward(x, x, digits=digits)
    out["rat"] = frac_str(x)
    return out


def ceil_div(num: int, den: int) -> int:
    assert den > 0
    return -((-num) // den)


def interval_ratio_nonneg_denom(
    num_lo: int, num_hi: int, den_lo: int, den_hi: int
) -> Tuple[Fraction, Fraction]:
    """Certified outward rational enclosure for [num_lo, num_hi] / [den_lo, den_hi] with 0 < den_lo <= den_hi."""
    assert num_lo <= num_hi and 0 < den_lo <= den_hi
    if num_hi <= 0:
        return Fraction(num_lo, den_lo), Fraction(num_hi, den_hi)
    if num_lo >= 0:
        return Fraction(num_lo, den_hi), Fraction(num_hi, den_lo)
    return Fraction(num_lo, den_lo), Fraction(num_hi, den_lo)


def exp_pos_bracket(lam: Fraction, width: int) -> Tuple[List[int], List[int], List[int], List[int]]:
    """
    Certified outward integer-scaled bounds for e^{k * lam} (k = 0..width)
    and first differences w_a = e^{(a+1)*lam} - e^{a*lam} = e^{a*lam}*(e^lam - 1)
    for 1-based threshold A = a + 1 in 1..width.

    Returns (e_lo, e_hi, w_lo, w_hi), all scaled by EXP_SCALE.
    """
    assert lam > 0 and lam < TAYLOR_ORDER + 1
    # Exact positive Taylor series for (e^lam - 1) = sum_{j=1}^N lam^j / j!
    term = Fraction(1, 1)
    diff_sum = Fraction(0, 1)
    for j in range(1, TAYLOR_ORDER + 1):
        term *= lam / j
        diff_sum += term
    # Geometric remainder bound: sum_{j=N+1}^inf <= term * lam / (N + 1 - lam)
    err = term * lam / (TAYLOR_ORDER + 1 - lam)
    d_lo_rat = diff_sum
    d_hi_rat = diff_sum + err
    e1_lo = (EXP_SCALE * (1 + d_lo_rat).numerator) // (1 + d_lo_rat).denominator
    e1_hi = ceil_div(EXP_SCALE * (1 + d_hi_rat).numerator, (1 + d_hi_rat).denominator)
    d1_lo = (EXP_SCALE * d_lo_rat.numerator) // d_lo_rat.denominator
    d1_hi = ceil_div(EXP_SCALE * d_hi_rat.numerator, d_hi_rat.denominator)
    assert 0 < d1_lo <= d1_hi and EXP_SCALE < e1_lo <= e1_hi

    e_lo = [EXP_SCALE]
    e_hi = [EXP_SCALE]
    for _ in range(width):
        e_lo.append((e_lo[-1] * e1_lo) // EXP_SCALE)
        e_hi.append(ceil_div(e_hi[-1] * e1_hi, EXP_SCALE))

    # Index A in 1..width corresponds to Lean 0-based a = A - 1
    w_lo = [0]
    w_hi = [0]
    for A in range(1, width + 1):
        wl = (e_lo[A - 1] * d1_lo) // EXP_SCALE
        wh = ceil_div(e_hi[A - 1] * d1_hi, EXP_SCALE)
        assert 0 < wl <= wh
        w_lo.append(wl)
        w_hi.append(wh)
    return e_lo, e_hi, w_lo, w_hi


def exp_neg_bracket(x: Fraction, scale: int = 10**24) -> Tuple[Fraction, Fraction]:
    """
    Certified outward rational bracket for e^{-x} with 0 < x < 1 using the
    strictly alternating Taylor series: S_{2m-1} < e^{-x} < S_{2m}.
    """
    assert 0 < x < 1
    s = Fraction(1, 1)
    term = Fraction(1, 1)
    lo_exact = Fraction(0, 1)
    hi_exact = Fraction(1, 1)
    # 44 terms gives error < 1 / 44! < 4e-55
    for j in range(1, 45):
        term = -term * x / j
        s += term
        if j == 43:
            lo_exact = s
        elif j == 44:
            hi_exact = s
    assert 0 < lo_exact < hi_exact < 1
    r_lo = Fraction((scale * lo_exact.numerator) // lo_exact.denominator, scale)
    r_hi = Fraction(ceil_div(scale * hi_exact.numerator, hi_exact.denominator), scale)
    assert 0 < r_lo <= lo_exact < hi_exact <= r_hi < 1
    return r_lo, r_hi


# ---------------------------------------------------------------------------
# Exact Lean operators: UniversalWOrthLaplaceNegativity & AntiShadowWakeLockout
# ---------------------------------------------------------------------------


def build_local_wake_kernel(
    q: int, strikes: Optional[Sequence[int]] = None
) -> Tuple[List[Fraction], List[int]]:
    """
    Exact #049 / #133 orthCombWeightInt centered open-slot covariance C_q(h)
    and scaled prefix sum S_m = sum_{h=1}^m (-q^2 C_q(h)).
    Matches UniversalWOrthLaplaceNegativity.lean (center, wakeCov, prefixS).
    """
    if strikes is None:
        m = twin_shift_m(q)
        strike_set = {m, q - m}
    else:
        strike_set = set(strikes)
    assert len(strike_set) == 2
    seq = [-sum(q * (1 if i == j else 0) - 1 for j in strike_set) for i in range(q)]
    assert sum(seq) == 0
    covs: List[Fraction] = []
    prefix_s: List[int] = []
    acc = 0
    for h in range(1, q + 1):
        tot = sum(val * seq[(k + h) % q] for k, val in enumerate(seq))
        assert tot % q == 0
        covs.append(Fraction(tot, q * q * q))
        acc -= tot // q
        prefix_s.append(acc)
    assert prefix_s[-1] == 0
    return covs, prefix_s


def eval_finite_F_and_quotient(
    q: int, r: Fraction, strikes: Optional[Sequence[int]] = None
) -> Tuple[Fraction, Fraction, Fraction]:
    """
    Exact finiteF q (q-1) r, finiteF q q r, and F_q(r) = finiteF q q r / (1 - r^q).
    For true twin strikes, verifies exact closed-form identity:
      F_q(r) = -4r / (q^2 (1 - r)) + (r^{a_q} + r^{b_q} + 2 r^q) / (q (1 - r^q)).
    """
    assert 0 < r < 1
    covs, prefix_s = build_local_wake_kernel(q, strikes=strikes)
    pw = Fraction(1, 1)
    f_cut = Fraction(0, 1)
    f_full = Fraction(0, 1)
    for idx, c in enumerate(covs):
        pw *= r
        f_full += pw * c
        if idx < q - 1:
            f_cut = f_full
    denom = 1 - pw
    assert denom > 0
    fq = f_full / denom
    if strikes is None:
        ap = twin_arc_a(q)
        bp = twin_arc_b(q)
        closed_form = (
            Fraction(-4, q * q) * r / (1 - r)
            + (r**ap + r**bp + 2 * (r**q)) / (q * denom)
        )
        assert fq == closed_form
        # Exact finite_abel check: -q^2 * finiteF q q r = (1 - r) * sum r^{m} S_m
        abel_rhs = (1 - r) * sum((r ** (m + 1)) * prefix_s[m] for m in range(q))
        assert -(q * q) * f_full == abel_rhs
        # Exact prefix mass identity: sum_{m=1}^{q-1} S_m(q) = q * (q - 2)
        assert sum(prefix_s[:-1]) == q * (q - 2)
        # Quantitative negativity floor from prefix_floor
        c_q = 4 if q >= 17 else 1
        quant_bound = Fraction(-c_q, q * q) * (r * (1 - r ** (q - 1))) / denom
        assert fq <= quant_bound < 0
    return f_cut, f_full, fq


def eval_short_cov(q: int, u: int, v: int) -> Fraction:
    """
    Exact AntiShadowWakeLockout.shortCov q u v directly from leftMergeStrikeSet
    and rightMergeStrikeSet, verified against -4 / (q - 2)^2 for u + v < twinArcA q.
    """
    m = twin_shift_m(q)
    strikes = {m, q - m}
    opened = set(range(q)) - strikes
    n = q - 2
    assert len(opened) == n
    left = opened & {(i + u) % q for i in strikes}
    right = opened & {(i - v) % q for i in strikes}
    sc = Fraction(len(left & right), n) - Fraction(len(left), n) * Fraction(len(right), n)
    if u > 0 and v > 0 and u + v < twin_arc_a(q):
        assert len(left) == 2 and len(right) == 2 and len(left & right) == 0
        assert sc == Fraction(-4, n * n)
    return sc


# ---------------------------------------------------------------------------
# Exact Survival-Tail 2D Abel Evaluation (matching TwinWakePhiBetaCapstone.lean)
# ---------------------------------------------------------------------------


def build_survival_tables(
    hist: Dict[Tuple[int, int], int], n: int, W: int, K: int
) -> Tuple[List[int], List[List[int]]]:
    """
    Exact survival tables s1[A] = #{i : d_i >= A} and s2[A][B] = #{i : d_i >= A, d_{i+1} >= B}
    for 1-based thresholds A = a + 1, B = b + 1 in 1..K (matching Lean 0-based a < d_i).
    """
    assert sum(hist.values()) == n
    assert sum(x * c for (x, y), c in hist.items()) == W
    s2 = [[0] * (K + 2) for _ in range(K + 2)]
    for A in range(K, 0, -1):
        for B in range(K, 0, -1):
            s2[A][B] = hist.get((A, B), 0) + s2[A + 1][B] + s2[A][B + 1] - s2[A + 1][B + 1]
    s1 = [s2[A][1] for A in range(K + 2)]
    assert s1[1] == n and sum(s1[1 : K + 1]) == W
    return s1, s2


def evaluate_abel_cell(
    p: int,
    n: int,
    W: int,
    K: int,
    hist: Dict[Tuple[int, int], int],
    s1: List[int],
    s2: List[List[int]],
    lam: Fraction,
    ap_override: Optional[int] = None,
    bp_override: Optional[int] = None,
) -> Dict[str, Any]:
    """
    Evaluate certified outward intervals for M, gapCov, beta_eff, beta_-, beta_+,
    |beta_-|/beta_+, AND 3-zone (Zone S / M / R) decomposition, plus exact
    survival_tail_abel & beta_eff_split algebraic identity check on the lower grid.
    """
    ap = twin_arc_a(p) if ap_override is None else ap_override
    bp = twin_arc_b(p) if bp_override is None else bp_override

    e_lo, e_hi, w_lo, w_hi = exp_pos_bracket(lam, K)
    # Lower-grid exact rational weights w_grid[A] = e_lo[A] - e_lo[A - 1]
    w_grid = [0] + [e_lo[A] - e_lo[A - 1] for A in range(1, K + 1)]
    assert all(w > 0 for w in w_grid[1:])

    # Moment increment sums: A_sum = sum_i (e_lo[d_i] - SCALE), B_sum = sum_i (e_hi[d_i] - SCALE)
    A_sum = sum((e_lo[x] - EXP_SCALE) * c for (x, y), c in hist.items())
    B_sum = sum((e_hi[x] - EXP_SCALE) * c for (x, y), c in hist.items())
    assert 0 < A_sum <= B_sum
    # Verify 1D Abel identity on lower grid: sum_i gain(i) == sum_{A=1}^K s1[A] * w_grid[A]
    assert A_sum == sum(s1[A] * w_grid[A] for A in range(1, K + 1))

    # Direct covariance numerator on lower grid: n * sum (gain_i * gain_{i+1}) - A_sum^2
    direct_grid = (
        n * sum((e_lo[x] - EXP_SCALE) * (e_lo[y] - EXP_SCALE) * c for (x, y), c in hist.items())
        - A_sum * A_sum
    )

    # Accumulate 2D Abel cells both globally and by 3 zones:
    # Lean 0-based (a, b) with A = a + 1, B = b + 1 => a + b + 2 = A + B
    #   Zone S: A + B < ap
    #   Zone M: ap <= A + B < bp
    #   Zone R: A + B >= bp
    grid_pos = 0
    grid_neg = 0
    # Outward bounds for positive sums [lo, hi] and negative sums [lo, hi] (neg_lo <= neg_hi <= 0)
    z_neg_lo = {"S": 0, "M": 0, "R": 0}
    z_neg_hi = {"S": 0, "M": 0, "R": 0}
    z_pos_lo = {"S": 0, "M": 0, "R": 0}
    z_pos_hi = {"S": 0, "M": 0, "R": 0}
    z_cell_pos_cnt = {"S": 0, "M": 0, "R": 0}
    z_cell_neg_cnt = {"S": 0, "M": 0, "R": 0}
    far10_pos_lo = 0
    far10_pos_hi = 0

    for A in range(1, K + 1):
        wA_g, wA_lo, wA_hi = w_grid[A], w_lo[A], w_hi[A]
        s1A = s1[A]
        s2A = s2[A]
        for B in range(1, K + 1):
            delta = n * s2A[B] - s1A * s1[B]
            if delta == 0:
                continue
            sAB = A + B
            zone = "S" if sAB < ap else ("M" if sAB < bp else "R")
            u_g = wA_g * w_grid[B] * delta
            if delta > 0:
                grid_pos += u_g
                u_lo = wA_lo * w_lo[B] * delta
                u_hi = wA_hi * w_hi[B] * delta
                z_pos_lo[zone] += u_lo
                z_pos_hi[zone] += u_hi
                z_cell_pos_cnt[zone] += 1
                if A >= 10 and B >= 10:
                    far10_pos_lo += u_lo
                    far10_pos_hi += u_hi
            else:
                grid_neg += u_g
                # delta < 0: larger positive weight gives more negative (lower) bound
                u_lo = wA_hi * w_hi[B] * delta
                u_hi = wA_lo * w_lo[B] * delta
                z_neg_lo[zone] += u_lo
                z_neg_hi[zone] += u_hi
                z_cell_neg_cnt[zone] += 1

    # Exact Lean survival_tail_abel & beta_eff_split identity on lower grid
    assert direct_grid == grid_pos + grid_neg

    tot_pos_lo = z_pos_lo["S"] + z_pos_lo["M"] + z_pos_lo["R"]
    tot_pos_hi = z_pos_hi["S"] + z_pos_hi["M"] + z_pos_hi["R"]
    tot_neg_lo = z_neg_lo["S"] + z_neg_lo["M"] + z_neg_lo["R"]
    tot_neg_hi = z_neg_hi["S"] + z_neg_hi["M"] + z_neg_hi["R"]

    cov_num_lo = tot_pos_lo + tot_neg_lo
    cov_num_hi = tot_pos_hi + tot_neg_hi
    assert cov_num_lo <= cov_num_hi

    den_lo = A_sum * A_sum
    den_hi = B_sum * B_sum
    cov_den = (EXP_SCALE * n) ** 2

    M_lo = 1 + Fraction(A_sum, EXP_SCALE * n)
    M_hi = 1 + Fraction(B_sum, EXP_SCALE * n)
    cov_lo = Fraction(cov_num_lo, cov_den)
    cov_hi = Fraction(cov_num_hi, cov_den)
    be_lo, be_hi = interval_ratio_nonneg_denom(cov_num_lo, cov_num_hi, den_lo, den_hi)
    bm_lo, bm_hi = interval_ratio_nonneg_denom(tot_neg_lo, tot_neg_hi, den_lo, den_hi)
    bp_lo, bp_hi = interval_ratio_nonneg_denom(tot_pos_lo, tot_pos_hi, den_lo, den_hi)
    far_lo, far_hi = interval_ratio_nonneg_denom(far10_pos_lo, far10_pos_hi, den_lo, den_hi)

    # Check beta_eff_split containment
    assert bm_lo + bp_lo <= be_lo <= be_hi <= bm_hi + bp_hi

    if tot_pos_hi == 0:
        ratio_neg_over_pos: Optional[Tuple[Fraction, Fraction]] = None
    else:
        assert tot_pos_lo > 0
        ratio_neg_over_pos = (
            Fraction(-tot_neg_hi, tot_pos_hi),
            Fraction(-tot_neg_lo, tot_pos_lo),
        )

    zones: Dict[str, Any] = {}
    for zkey in ("S", "M", "R"):
        zn_lo, zn_hi = interval_ratio_nonneg_denom(z_neg_lo[zkey], z_neg_hi[zkey], den_lo, den_hi)
        zp_lo, zp_hi = interval_ratio_nonneg_denom(z_pos_lo[zkey], z_pos_hi[zkey], den_lo, den_hi)
        znet_lo, znet_hi = interval_ratio_nonneg_denom(
            z_neg_lo[zkey] + z_pos_lo[zkey], z_neg_hi[zkey] + z_pos_hi[zkey], den_lo, den_hi
        )
        if tot_pos_hi == 0:
            pct_bp = (Fraction(0, 1), Fraction(0, 1))
        else:
            pct_bp = (
                Fraction(100 * z_pos_lo[zkey], tot_pos_hi),
                Fraction(100 * z_pos_hi[zkey], tot_pos_lo),
            )
        zones[zkey] = {
            "neg": (zn_lo, zn_hi),
            "pos": (zp_lo, zp_hi),
            "net": (znet_lo, znet_hi),
            "pct_of_beta_plus": pct_bp,
            "neg_cell_count": z_cell_neg_cnt[zkey],
            "pos_cell_count": z_cell_pos_cnt[zkey],
        }

    sm_net_lo = z_neg_lo["S"] + z_pos_lo["S"] + z_neg_lo["M"] + z_pos_lo["M"]
    sm_net_hi = z_neg_hi["S"] + z_pos_hi["S"] + z_neg_hi["M"] + z_pos_hi["M"]
    if sm_net_hi < 0:
        r_pos_over_abs_sm: Optional[Tuple[Fraction, Fraction]] = (
            Fraction(z_pos_lo["R"], -sm_net_lo),
            Fraction(z_pos_hi["R"], -sm_net_hi),
        )
    else:
        r_pos_over_abs_sm = None

    return {
        "M": (M_lo, M_hi),
        "M_minus_1": (M_lo - 1, M_hi - 1),
        "gapCov": (cov_lo, cov_hi),
        "beta_eff": (be_lo, be_hi),
        "beta_minus": (bm_lo, bm_hi),
        "beta_plus": (bp_lo, bp_hi),
        "abs_beta_minus_over_beta_plus": ratio_neg_over_pos,
        "far_tail_ge10_beta_plus": (far_lo, far_hi),
        "zones": zones,
        "zone_R_pos_over_abs_SM": r_pos_over_abs_sm,
        "abel_grid_exact_zero_diff": True,
        "cells_evaluated": K * K,
        "A_sum_scaled": A_sum,
        "B_sum_scaled": B_sum,
        "cov_num_lo": cov_num_lo,
        "cov_num_hi": cov_num_hi,
        "w_grid": w_grid,
    }


def fmt_interval(pair: Tuple[Fraction, Fraction], digits: int = DEC_DIGITS) -> Dict[str, str]:
    return frac_dec_outward(pair[0], pair[1], digits=digits)


def fmt_opt_interval(
    pair: Optional[Tuple[Fraction, Fraction]], digits: int = DEC_DIGITS
) -> Any:
    if pair is None:
        return "inf"
    return frac_dec_outward(pair[0], pair[1], digits=digits)


def assert_no_json_floats(obj: Any, path: str = "$") -> None:
    if isinstance(obj, float):
        raise ValueError(f"JSON float forbidden at {path}: {obj!r}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            assert_no_json_floats(v, f"{path}.{k}")
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            assert_no_json_floats(v, f"{path}[{i}]")


# ---------------------------------------------------------------------------
# Main 4-Experiment Lab Runner
# ---------------------------------------------------------------------------


def main() -> None:
    out_path = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else DEFAULT_OUT
    assert out_path.is_relative_to(HERE), f"Refusing to write outside lab dir: {out_path}"

    raw_src = SOURCE_RECEIPT.read_bytes()
    src_sha256 = hashlib.sha256(raw_src).hexdigest()
    src_data = json.loads(raw_src.decode("utf-8"))
    stages = src_data["cyclic_stages"]
    assert len(stages) == 10
    stage_primes = [st["p"] for st in stages]
    assert stage_primes == [5, 7, 11, 13, 17, 19, 23, 29, 31, 37]

    receipts: Dict[str, int] = {
        "genPrimeAt_stage_histograms": 0,
        "survival_tail_abel_cells": 0,
        "beta_eff_split_checks": 0,
        "w_orth_lag_cov_evals": 0,
        "prefixS_interior_checks": 0,
        "finiteF_closed_form_checks": 0,
        "shortCov_pair_evals": 0,
        "weighted_transfer_witness_evals": 0,
        "eft_off_ablation_controls": 0,
    }

    # Pre-load histograms & exact survival tables for all 10 stages
    stage_ctx: List[Dict[str, Any]] = []
    for st in stages:
        p = st["p"]
        n = st["count"]
        W = st["period"]
        K = st["width"]
        mu = Fraction(W, n)
        hist = {(x, y): c for x, y, c in st["joint_gap_counts"]}
        assert all(hist.get((y, x)) == c for (x, y), c in hist.items())
        s1, s2 = build_survival_tables(hist, n, W, K)
        receipts["genPrimeAt_stage_histograms"] += 1
        stage_ctx.append(
            {
                "p": p,
                "p_next": NEXT_PRIME[p],
                "n": n,
                "W": W,
                "K": K,
                "mu": mu,
                "a_p": twin_arc_a(p),
                "b_p": twin_arc_b(p),
                "hist": hist,
                "s1": s1,
                "s2": s2,
                "max_Q": Fraction(st["maximum_Q"][0], st["maximum_Q"][1]),
                "max_Q_witness": st["maximum_at_A_B_S2_S1A_S1B"],
                "resonant_at_40_48": st["resonant_at_40_48"],
            }
        )

    # -----------------------------------------------------------------------
    # EXPERIMENT 1 & 2: Full (p_n, theta) 70-cell sweep + 3-zone Abel matrix
    # -----------------------------------------------------------------------
    exp1_stages: List[Dict[str, Any]] = []
    exp2_stages: List[Dict[str, Any]] = []
    eval_cache: Dict[Tuple[int, Fraction], Dict[str, Any]] = {}
    strictly_neg_cells = 0
    theta_monotone_stages = 0

    for ctx in stage_ctx:
        p, n, W, K, mu = ctx["p"], ctx["n"], ctx["W"], ctx["K"], ctx["mu"]
        hist, s1, s2 = ctx["hist"], ctx["s1"], ctx["s2"]

        # Exact linear small-theta limit Cov(d_i, d_{i+1}) / mu_n^2
        # and explicit contrast vs Cov / (mu_n - 1)^2
        e_dd = sum(x * y * c for (x, y), c in hist.items())
        e_d2 = sum(x * x * c for (x, y), c in hist.items())
        lin_cov = Fraction(n * e_dd - W * W, n * n)
        lin_beta_mu2 = lin_cov / (mu * mu)
        lin_beta_mu_minus_1_sq = lin_cov / ((mu - 1) * (mu - 1))
        R_moment = Fraction(n * e_d2, W * W)
        # Verify theta = 1/10000 converges to Cov / mu^2 (not Cov / (mu - 1)^2)
        tiny_eval = evaluate_abel_cell(p, n, W, K, hist, s1, s2, Fraction(1, 10000) / mu)
        receipts["survival_tail_abel_cells"] += tiny_eval["cells_evaluated"]
        receipts["beta_eff_split_checks"] += 1
        err_to_mu2 = max(
            abs(tiny_eval["beta_eff"][0] - lin_beta_mu2),
            abs(tiny_eval["beta_eff"][1] - lin_beta_mu2),
        )
        err_to_mu_m1 = min(
            abs(tiny_eval["beta_eff"][0] - lin_beta_mu_minus_1_sq),
            abs(tiny_eval["beta_eff"][1] - lin_beta_mu_minus_1_sq),
        )
        assert err_to_mu2 < Fraction(1, 1000) and err_to_mu2 * 100 < err_to_mu_m1

        cells_exp1: List[Dict[str, Any]] = []
        cells_exp2: List[Dict[str, Any]] = []
        prev_be_hi: Optional[Fraction] = None
        is_theta_decr = True

        for th in THETAS:
            lam = th / mu
            ev = evaluate_abel_cell(p, n, W, K, hist, s1, s2, lam)
            eval_cache[(p, th)] = ev
            receipts["survival_tail_abel_cells"] += ev["cells_evaluated"]
            receipts["beta_eff_split_checks"] += 1

            be_lo, be_hi = ev["beta_eff"]
            assert be_hi < 0
            strictly_neg_cells += 1
            if prev_be_hi is not None and not (be_hi < prev_be_hi):
                is_theta_decr = False
            prev_be_hi = be_lo

            cells_exp1.append(
                {
                    "theta": frac_str(th),
                    "lambda": frac_str(lam),
                    "M": fmt_interval(ev["M"]),
                    "gapCov": fmt_interval(ev["gapCov"]),
                    "beta_eff": fmt_interval(ev["beta_eff"]),
                    "beta_minus": fmt_interval(ev["beta_minus"]),
                    "beta_plus": fmt_interval(ev["beta_plus"]),
                    "abs_beta_minus_over_beta_plus": fmt_opt_interval(
                        ev["abs_beta_minus_over_beta_plus"], digits=12
                    ),
                    "far_tail_ge10_beta_plus": fmt_interval(ev["far_tail_ge10_beta_plus"]),
                    "strictly_negative": bool(be_hi < 0),
                    "abel_grid_exact_zero_diff": True,
                }
            )
            cells_exp2.append(
                {
                    "theta": frac_str(th),
                    "zones": {
                        zk: {
                            "neg": fmt_interval(ev["zones"][zk]["neg"]),
                            "pos": fmt_interval(ev["zones"][zk]["pos"]),
                            "net": fmt_interval(ev["zones"][zk]["net"]),
                            "pct_of_beta_plus": fmt_interval(
                                ev["zones"][zk]["pct_of_beta_plus"], digits=8
                            ),
                            "neg_cell_count": ev["zones"][zk]["neg_cell_count"],
                            "pos_cell_count": ev["zones"][zk]["pos_cell_count"],
                        }
                        for zk in ("S", "M", "R")
                    },
                    "zone_R_pos_over_abs_SM": fmt_opt_interval(
                        ev["zone_R_pos_over_abs_SM"], digits=12
                    ),
                }
            )

        if is_theta_decr:
            theta_monotone_stages += 1

        # Top positive cells at theta = 13/20 for stage tracking
        ev65 = eval_cache[(p, Fraction(13, 20))]
        w_g65 = ev65["w_grid"]
        A65_sq = ev65["A_sum_scaled"] * ev65["A_sum_scaled"]
        pos_cells_65: List[Tuple[Fraction, int, int, Fraction, int]] = []
        for A in range(1, K + 1):
            for B in range(1, K + 1):
                delta = n * s2[A][B] - s1[A] * s1[B]
                if delta > 0:
                    contrib = Fraction(w_g65[A] * w_g65[B] * delta, A65_sq)
                    Q_ab = Fraction(n * s2[A][B], s1[A] * s1[B])
                    pos_cells_65.append((contrib, A, B, Q_ab, s2[A][B]))
        pos_cells_65.sort(key=lambda t: t[0], reverse=True)
        top_pos_records = [
            {
                "A": A,
                "B": B,
                "a_zero_based": A - 1,
                "b_zero_based": B - 1,
                "A_plus_B": A + B,
                "zone": "S" if (A + B) < ctx["a_p"] else ("M" if (A + B) < ctx["b_p"] else "R"),
                "s2": cnt,
                "Q": frac_dec_exact(Q_ab, digits=12),
                "beta_contrib_grid": frac_dec_outward(cval, cval, digits=16),
            }
            for cval, A, B, Q_ab, cnt in pos_cells_65[:6]
        ]

        exp1_stages.append(
            {
                "p": p,
                "count": n,
                "period": W,
                "width": K,
                "mu": frac_dec_exact(mu, digits=16),
                "R_second_moment": frac_dec_exact(R_moment, digits=16),
                "linear_cov": frac_dec_exact(lin_cov, digits=16),
                "linear_limit_beta_cov_over_mu_sq": frac_dec_exact(lin_beta_mu2, digits=16),
                "contrast_cov_over_mu_minus_1_sq": frac_dec_exact(
                    lin_beta_mu_minus_1_sq, digits=16
                ),
                "tiny_theta_1e4_beta_eff": fmt_interval(tiny_eval["beta_eff"], digits=16),
                "tiny_theta_matches_cov_over_mu_sq": True,
                "strictly_more_negative_as_theta_increases": is_theta_decr,
                "cells": cells_exp1,
            }
        )
        exp2_stages.append(
            {
                "p": p,
                "a_p": ctx["a_p"],
                "b_p": ctx["b_p"],
                "total_positive_cells_at_theta_13_20": len(pos_cells_65),
                "top_positive_cells_at_theta_13_20": top_pos_records,
                "by_theta": cells_exp2,
            }
        )

    assert strictly_neg_cells == 70
    assert theta_monotone_stages == 10

    # Cross-check p=37 theta=13/20 against receipt_twin_wake_bitmap.json certified interval
    st37_src = stages[-1]
    src_sc = src_data["scale"]
    src_be37_lo = Fraction(st37_src["beta_eff_scaled"][0], src_sc)
    src_be37_hi = Fraction(st37_src["beta_eff_scaled"][1], src_sc)
    our_be37_lo, our_be37_hi = eval_cache[(37, Fraction(13, 20))]["beta_eff"]
    assert src_be37_lo <= our_be37_lo <= our_be37_hi <= src_be37_hi

    # Specific p = 37 inspections: around (a_37, b_37) = (12, 25) and (A, B) = (40, 48)
    ctx37 = stage_ctx[-1]
    ev37_65 = eval_cache[(37, Fraction(13, 20))]
    w37_g = ev37_65["w_grid"]
    A37_sq = ev37_65["A_sum_scaled"] * ev37_65["A_sum_scaled"]
    n37, s1_37, s2_37 = ctx37["n"], ctx37["s1"], ctx37["s2"]

    def inspect_p37_cell(A: int, B: int) -> Dict[str, Any]:
        delta = n37 * s2_37[A][B] - s1_37[A] * s1_37[B]
        Q_ab = Fraction(n37 * s2_37[A][B], s1_37[A] * s1_37[B])
        cval = Fraction(w37_g[A] * w37_g[B] * delta, A37_sq)
        return {
            "A": A,
            "B": B,
            "a_zero_based": A - 1,
            "b_zero_based": B - 1,
            "A_plus_B": A + B,
            "s2": s2_37[A][B],
            "s1_A": s1_37[A],
            "s1_B": s1_37[B],
            "Q": frac_dec_exact(Q_ab, digits=12),
            "sign": "positive" if delta > 0 else ("negative" if delta < 0 else "zero"),
            "beta_contrib_theta_13_20": frac_dec_outward(cval, cval, digits=18),
        }

    p37_arc_neighborhood = [
        inspect_p37_cell(A, B) for A in (11, 12, 13) for B in (24, 25, 26)
    ]
    p37_resonant_40_48 = inspect_p37_cell(40, 48)
    assert p37_resonant_40_48["s2"] == 9
    assert all(rec["sign"] == "negative" for rec in p37_arc_neighborhood)

    # -----------------------------------------------------------------------
    # EXPERIMENT 3: 1-Step Transition, Multi-Prime w_orth Comb & Transfer Witnesses
    # -----------------------------------------------------------------------
    # 3A: Exact 1-step transition p_{n-1} -> p_n across all 9 steps x 7 tilts
    exp3a_steps: List[Dict[str, Any]] = []
    monotone_contracting_from_p17_count = 0
    early_positive_d_beta_steps: List[str] = []

    for idx in range(1, len(stage_ctx)):
        prev_c = stage_ctx[idx - 1]
        curr_c = stage_ctx[idx]
        p_prev, p_curr = prev_c["p"], curr_c["p"]
        mu_curr = curr_c["mu"]
        r_curr = 1 - Fraction(1, 1) / mu_curr
        _, _, F_p_curr = eval_finite_F_and_quotient(p_curr, r_curr)
        receipts["w_orth_lag_cov_evals"] += p_curr
        receipts["prefixS_interior_checks"] += p_curr - 1
        receipts["finiteF_closed_form_checks"] += 1
        scov_curr = Fraction(-4, (p_curr - 2) ** 2)

        step_rows: List[Dict[str, Any]] = []
        for th in THETAS:
            lam_curr = th / mu_curr
            ev_prev_th = eval_cache[(p_prev, th)]
            ev_curr_th = eval_cache[(p_curr, th)]
            # Fixed-lambda evaluation of stage n-1 at lam_curr = theta / mu_n
            ev_prev_fixed = evaluate_abel_cell(
                p_prev,
                prev_c["n"],
                prev_c["W"],
                prev_c["K"],
                prev_c["hist"],
                prev_c["s1"],
                prev_c["s2"],
                lam_curr,
            )
            receipts["survival_tail_abel_cells"] += ev_prev_fixed["cells_evaluated"]
            receipts["beta_eff_split_checks"] += 1

            dbe_lo = ev_curr_th["beta_eff"][0] - ev_prev_th["beta_eff"][1]
            dbe_hi = ev_curr_th["beta_eff"][1] - ev_prev_th["beta_eff"][0]
            dcov_lo = ev_curr_th["gapCov"][0] - ev_prev_fixed["gapCov"][1]
            dcov_hi = ev_curr_th["gapCov"][1] - ev_prev_fixed["gapCov"][0]
            dfix_be_lo = ev_curr_th["beta_eff"][0] - ev_prev_fixed["beta_eff"][1]
            dfix_be_hi = ev_curr_th["beta_eff"][1] - ev_prev_fixed["beta_eff"][0]

            if p_curr >= 19:
                assert dbe_hi < 0 and dcov_hi < 0 and dfix_be_hi < 0
                monotone_contracting_from_p17_count += 1
            elif dbe_lo > 0 and th == Fraction(13, 20):
                early_positive_d_beta_steps.append(f"{p_prev}->{p_curr}")

            # Ratio d_beta / F_{p_curr}(1 - 1/mu_curr): since F_p < 0, dividing flips order
            rat_F_lo = dbe_hi / F_p_curr
            rat_F_hi = dbe_lo / F_p_curr
            step_rows.append(
                {
                    "theta": frac_str(th),
                    "lambda_n": frac_str(lam_curr),
                    "delta_beta_eff": fmt_interval((dbe_lo, dbe_hi)),
                    "delta_gapCov_fixed_lam": fmt_interval((dcov_lo, dcov_hi)),
                    "beta_prev_at_fixed_lam": fmt_interval(ev_prev_fixed["beta_eff"]),
                    "delta_beta_fixed_lam": fmt_interval((dfix_be_lo, dfix_be_hi)),
                    "delta_beta_over_F_p_at_1_minus_inv_mu": fmt_interval(
                        (rat_F_lo, rat_F_hi), digits=12
                    ),
                }
            )

        exp3a_steps.append(
            {
                "step": f"{p_prev}->{p_curr}",
                "p_prev": p_prev,
                "p_curr": p_curr,
                "F_p_curr_at_1_minus_inv_mu": frac_dec_exact(F_p_curr, digits=16),
                "shortCov_formula_p_curr": frac_dec_exact(scov_curr, digits=16),
                "neg_4_over_p_sq": frac_dec_exact(Fraction(-4, p_curr * p_curr), digits=16),
                "by_theta": step_rows,
            }
        )

    assert monotone_contracting_from_p17_count == 35  # 5 steps (17->19..31->37) x 7 tilts

    # 3B: Multi-Prime linearized w_orth comb reconstruction & damped comb comparison
    exp3b_stages: List[Dict[str, Any]] = []
    # Also verify closed-form F_q(r) and r -> 1- limit on all 11 primes 5..41
    single_prime_laws: List[Dict[str, Any]] = []
    for q in stage_primes + [41]:
        cov_q, pref_q = build_local_wake_kernel(q)
        receipts["w_orth_lag_cov_evals"] += q
        receipts["prefixS_interior_checks"] += q - 1
        min_S = min(pref_q[:-1])
        assert min_S >= 1 and (q < 17 or min_S == 4)
        assert sum(pref_q[:-1]) == q * (q - 2)
        _, _, F_half = eval_finite_F_and_quotient(q, Fraction(1, 2))
        _, _, F_9_10 = eval_finite_F_and_quotient(q, Fraction(9, 10))
        receipts["finiteF_closed_form_checks"] += 2
        lim_r1 = Fraction(-(q - 2), q * q)
        single_prime_laws.append(
            {
                "q": q,
                "a_q": twin_arc_a(q),
                "b_q": twin_arc_b(q),
                "min_interior_prefixS": min_S,
                "sum_interior_prefixS": sum(pref_q[:-1]),
                "sum_equals_q_times_q_minus_2": True,
                "F_q_at_1_2": frac_dec_exact(F_half, digits=16),
                "F_q_at_9_10": frac_dec_exact(F_9_10, digits=16),
                "limit_r_to_1_minus": frac_dec_exact(lim_r1, digits=16),
                "shortCov_formula": frac_dec_exact(Fraction(-4, (q - 2) ** 2), digits=16),
            }
        )

    for idx, ctx in enumerate(stage_ctx):
        p = ctx["p"]
        mu = ctx["mu"]
        ps = stage_primes[: idx + 1]
        # r1 = e^{-1/mu} (bracketed), r2 = 1 - 1/mu (exact rational)
        r1_lo, r1_hi = exp_neg_bracket(Fraction(1, 1) / mu)
        r2 = 1 - Fraction(1, 1) / mu

        # Evaluate additive and damped2 sums at r1 (use both endpoints; F_q is decreasing in r)
        sF1_lo = Fraction(0, 1)
        sF1_hi = Fraction(0, 1)
        sF2 = Fraction(0, 1)
        damp2_F2 = Fraction(0, 1)
        for j, q in enumerate(ps):
            _, _, fq1_a = eval_finite_F_and_quotient(q, r1_lo)
            _, _, fq1_b = eval_finite_F_and_quotient(q, r1_hi)
            _, _, fq2 = eval_finite_F_and_quotient(q, r2)
            receipts["finiteF_closed_form_checks"] += 3
            sF1_lo += min(fq1_a, fq1_b)
            sF1_hi += max(fq1_a, fq1_b)
            sF2 += fq2
            damp = Fraction(1, 1)
            for ell in ps[j + 1 :]:
                damp *= Fraction(ell - 2, ell) ** 2
            damp2_F2 += damp * fq2

        by_theta_comb: List[Dict[str, Any]] = []
        for th in THETAS:
            # r3 = e^{-(1/mu - lam)} = e^{-(1 - th)/mu}
            r3_lo, r3_hi = exp_neg_bracket((1 - th) / mu)
            sF3_lo = Fraction(0, 1)
            sF3_hi = Fraction(0, 1)
            damp2_F3_lo = Fraction(0, 1)
            damp2_F3_hi = Fraction(0, 1)
            for j, q in enumerate(ps):
                _, _, fq3_a = eval_finite_F_and_quotient(q, r3_lo)
                _, _, fq3_b = eval_finite_F_and_quotient(q, r3_hi)
                receipts["finiteF_closed_form_checks"] += 2
                lo_v, hi_v = min(fq3_a, fq3_b), max(fq3_a, fq3_b)
                sF3_lo += lo_v
                sF3_hi += hi_v
                damp = Fraction(1, 1)
                for ell in ps[j + 1 :]:
                    damp *= Fraction(ell - 2, ell) ** 2
                damp2_F3_lo += damp * lo_v
                damp2_F3_hi += damp * hi_v

            be_lo, be_hi = eval_cache[(p, th)]["beta_eff"]
            # Ratio beta_eff / sum_F (both negative => positive ratio)
            rat1 = (be_hi / sF1_lo, be_lo / sF1_hi)
            rat2 = (be_hi / sF2, be_lo / sF2)
            rat3 = (be_hi / sF3_lo, be_lo / sF3_hi)
            rat_d2 = (be_hi / damp2_F3_lo, be_lo / damp2_F3_hi)
            by_theta_comb.append(
                {
                    "theta": frac_str(th),
                    "beta_eff": fmt_interval((be_lo, be_hi)),
                    "sum_F_r_exp_neg_inv_mu": fmt_interval((sF1_lo, sF1_hi)),
                    "ratio_beta_over_sum_F_r1": fmt_interval(rat1, digits=12),
                    "sum_F_r_1_minus_inv_mu": frac_dec_exact(sF2, digits=16),
                    "ratio_beta_over_sum_F_r2": fmt_interval(rat2, digits=12),
                    "sum_F_r_exp_neg_eff": fmt_interval((sF3_lo, sF3_hi)),
                    "ratio_beta_over_sum_F_r3": fmt_interval(rat3, digits=12),
                    "damped2_sum_F_r3": fmt_interval((damp2_F3_lo, damp2_F3_hi)),
                    "ratio_beta_over_damped2_r3": fmt_interval(rat_d2, digits=12),
                }
            )

        exp3b_stages.append(
            {
                "p": p,
                "r2_exact_1_minus_inv_mu": frac_dec_exact(r2, digits=16),
                "damped2_sum_F_r2": frac_dec_exact(damp2_F2, digits=16),
                "by_theta": by_theta_comb,
            }
        )

    # 3C: Constructive (u, v, a, b, r) witnesses for TwinWakePhiBetaCapstone.pass_of_weighted_transfer
    # Exact Lean statement uses p := genPrimeAt (n + 1) = p_{n+1}.
    # We test BOTH p = p_{n+1} (exact Lean signature) and p = p_n (current stage prime)
    # across all 70 cells x 4 betas = 280 evaluations.
    exp3c_witnesses: List[Dict[str, Any]] = []
    pass_beta0_uniform_next = 0
    pass_beta_pos_uniform_next = 0
    pass_R_pos_dom_O1_next = 0
    pass_beta_plus_dom_O1_next = 0
    pass_R_pos_dom_Oinvp_next = 0

    for ctx in stage_ctx:
        p = ctx["p"]
        p_next = ctx["p_next"]
        mu = ctx["mu"]
        r_exact = 1 - Fraction(1, 1) / mu  # exact rational in (0, 1)
        _, _, F_pnext = eval_finite_F_and_quotient(p_next, r_exact)
        _, _, F_pcurr = eval_finite_F_and_quotient(p, r_exact)
        receipts["finiteF_closed_form_checks"] += 2

        # shortCov valid pair (u, v) = (1, 1) iff twinArcA(p_next) >= 3, i.e. p_next >= 11
        can_use_short_next = twin_arc_a(p_next) >= 3
        if can_use_short_next:
            u_w, v_w = 1, 1
            sc_next = eval_short_cov(p_next, u_w, v_w)
            receipts["shortCov_pair_evals"] += 1
        else:
            u_w, v_w = 0, 0
            sc_next = Fraction(0, 1)

        stage_witness_rows: List[Dict[str, Any]] = []
        for th in THETAS:
            ev = eval_cache[(p, th)]
            be_lo, be_hi = ev["beta_eff"]
            bp_lo, bp_hi = ev["beta_plus"]
            rpos_lo, rpos_hi = ev["zones"]["R"]["pos"]
            m1_lo, m1_hi = ev["M_minus_1"]
            m1_sq_lo = m1_lo * m1_lo
            m1_sq_hi = m1_hi * m1_hi
            cov_lo, cov_hi = ev["gapCov"]

            # Maximum feasible normalized c_a (with c_b = 0) at beta = 0:
            # beta_eff <= c_a * F_pnext  <=>  c_a <= beta_eff / F_pnext
            ca_max_beta0_lo = be_hi / F_pnext
            ca_max_beta0_hi = be_lo / F_pnext
            # Same for current prime p:
            ca_max_beta0_pcurr_lo = be_hi / F_pcurr
            ca_max_beta0_pcurr_hi = be_lo / F_pcurr

            # Symbolic dominance tests: does |F_{p_{n+1}}(r)| dominate R_pos and beta_+?
            # O(1) unit weight c_a = 1:
            rpos_over_Fnext_hi = rpos_hi / (-F_pnext)
            bplus_over_Fnext_hi = bp_hi / (-F_pnext)
            if rpos_over_Fnext_hi < 1:
                pass_R_pos_dom_O1_next += 1
            if bplus_over_Fnext_hi < 1:
                pass_beta_plus_dom_O1_next += 1
            # O(1/p) weight c_a = 1/p_next:
            rpos_over_invp_Fnext_hi = rpos_hi / (Fraction(1, p_next) * (-F_pnext))
            if rpos_over_invp_Fnext_hi < 1:
                pass_R_pos_dom_Oinvp_next += 1

            # Explicit constructive (u, v, a, b, r) witnesses for beta in {0, 2/13, 1/4, 1/2}
            beta_witnesses: Dict[str, Any] = {}
            for beta_val in TRANSFER_BETAS:
                receipts["weighted_transfer_witness_evals"] += 1
                if beta_val == 0:
                    c_a = Fraction(1, 2)
                    c_b = Fraction(1, 4) if can_use_short_next else Fraction(0, 1)
                else:
                    c_a = Fraction(1, 1)
                    c_b = Fraction(1, 1) if can_use_short_next else Fraction(0, 1)

                # Lean witness uses explicit rational a_w = c_a * (M_lo - 1)^2, b_w = c_b * (M_lo - 1)^2
                # Wait: to be certified over the full outward enclosure of (M - 1)^2,
                # pick a_w = c_a * m1_sq_lo (exact rational >= 0), b_w = c_b * m1_sq_lo:
                # On the RHS, beta * (M - 1)^2 >= beta * m1_sq_lo,
                # a_w * F_pnext < 0, b_w * sc_next <= 0, so RHS_lo = beta*m1_sq_lo + a_w*F_pnext + b_w*sc_next.
                # Certified slack = RHS_lo - cov_hi > 0!
                # Even cleaner normalized slack = (beta + c_a * F_pnext + c_b * sc_next) - beta_eff_hi > 0!
                norm_rhs = beta_val + c_a * F_pnext + c_b * sc_next
                norm_slack_lo = norm_rhs - be_hi
                norm_slack_hi = norm_rhs - be_lo
                assert norm_slack_lo > 0

                # Exact unnormalized rational a_w, b_w using m1_sq_lo (trunc to 10^18 denom for readability)
                m1_sq_grid = Fraction(
                    (10**18 * m1_sq_lo.numerator) // m1_sq_lo.denominator, 10**18
                )
                a_w = c_a * m1_sq_grid
                b_w = c_b * m1_sq_grid
                rhs_lo = beta_val * m1_sq_lo + a_w * F_pnext + b_w * sc_next
                unnorm_slack_lo = rhs_lo - cov_hi
                assert unnorm_slack_lo > 0

                if beta_val == 0:
                    pass_beta0_uniform_next += 1
                else:
                    pass_beta_pos_uniform_next += 1

                beta_witnesses[frac_str(beta_val)] = {
                    "u": u_w,
                    "v": v_w,
                    "r": frac_str(r_exact),
                    "c_a": frac_str(c_a),
                    "c_b": frac_str(c_b),
                    "a_exact_dec": frac_dec_outward(a_w, a_w, digits=18),
                    "b_exact_dec": frac_dec_outward(b_w, b_w, digits=18),
                    "normalized_slack": fmt_interval((norm_slack_lo, norm_slack_hi)),
                    "unnormalized_slack_lo": frac_dec_outward(
                        unnorm_slack_lo, unnorm_slack_lo, digits=18
                    ),
                    "certified_pass": True,
                }

            stage_witness_rows.append(
                {
                    "theta": frac_str(th),
                    "c_a_max_at_beta0_p_next": fmt_interval(
                        (ca_max_beta0_lo, ca_max_beta0_hi), digits=12
                    ),
                    "c_a_max_at_beta0_p_curr": fmt_interval(
                        (ca_max_beta0_pcurr_lo, ca_max_beta0_pcurr_hi), digits=12
                    ),
                    "R_pos_over_abs_F_p_next": fmt_interval(
                        (rpos_lo / (-F_pnext), rpos_over_Fnext_hi), digits=12
                    ),
                    "beta_plus_over_abs_F_p_next": fmt_interval(
                        (bp_lo / (-F_pnext), bplus_over_Fnext_hi), digits=12
                    ),
                    "R_pos_over_invp_abs_F_p_next": fmt_interval(
                        (
                            rpos_lo / (Fraction(1, p_next) * (-F_pnext)),
                            rpos_over_invp_Fnext_hi,
                        ),
                        digits=12,
                    ),
                    "by_beta": beta_witnesses,
                }
            )

        exp3c_witnesses.append(
            {
                "p_stage": p,
                "p_next_genPrimeAt": p_next,
                "shortCov_enabled_on_p_next": can_use_short_next,
                "r_exact": frac_str(r_exact),
                "F_p_next": frac_dec_exact(F_pnext, digits=16),
                "shortCov_p_next": frac_dec_exact(sc_next, digits=16),
                "by_theta": stage_witness_rows,
            }
        )

    assert pass_beta0_uniform_next == 70
    assert pass_beta_pos_uniform_next == 210
    assert pass_R_pos_dom_O1_next == 70
    assert pass_beta_plus_dom_O1_next == 70

    # -----------------------------------------------------------------------
    # EXPERIMENT 4: Strict Paired EFT-ON vs EFT-OFF Ablation Kill-Switch
    # -----------------------------------------------------------------------
    # EFT-OFF-1: Wrong-span Ptolemaic comb a_p = 1 (strikes = {0, 1}) across p = 5..37
    off1_rows: List[Dict[str, Any]] = []
    off1_flip_at_1_10 = 0
    off1_flip_at_1_2 = 0
    for q in stage_primes:
        _, pref_on = build_local_wake_kernel(q)
        _, pref_off = build_local_wake_kernel(q, strikes=(0, 1))
        _, _, F_on_10 = eval_finite_F_and_quotient(q, Fraction(1, 10))
        _, _, F_off_10 = eval_finite_F_and_quotient(q, Fraction(1, 10), strikes=(0, 1))
        _, _, F_on_50 = eval_finite_F_and_quotient(q, Fraction(1, 2))
        _, _, F_off_50 = eval_finite_F_and_quotient(q, Fraction(1, 2), strikes=(0, 1))
        receipts["eft_off_ablation_controls"] += 1
        assert min(pref_on[:-1]) >= 1 and min(pref_off[:-1]) == 4 - q < 0
        assert F_on_10 < 0 and F_off_10 > 0
        off1_flip_at_1_10 += 1
        if F_off_50 > 0:
            off1_flip_at_1_2 += 1
        off1_rows.append(
            {
                "q": q,
                "min_prefixS_EFT_ON": min(pref_on[:-1]),
                "min_prefixS_EFT_OFF_span1": min(pref_off[:-1]),
                "F_EFT_ON_at_1_10": frac_dec_exact(F_on_10, digits=16),
                "F_EFT_OFF_span1_at_1_10": frac_dec_exact(F_off_10, digits=16),
                "F_EFT_ON_at_1_2": frac_dec_exact(F_on_50, digits=16),
                "F_EFT_OFF_span1_at_1_2": frac_dec_exact(F_off_50, digits=16),
                "flipped_positive_at_1_10": True,
                "flipped_positive_at_1_2": bool(F_off_50 > 0),
            }
        )
    assert off1_flip_at_1_10 == 10 and off1_flip_at_1_2 == 8

    # EFT-OFF-2: Positive-correlation clustered 2-regime wave controls (matching TWIN-GUARD-12GAP-NOGO-01)
    def eval_gap_cycle_control(name: str, gaps: List[int]) -> Dict[str, Any]:
        n_c = len(gaps)
        W_c = sum(gaps)
        K_c = max(gaps)
        mu_c = Fraction(W_c, n_c)
        hist_c: Dict[Tuple[int, int], int] = {}
        for i in range(n_c):
            pair = (gaps[i], gaps[(i + 1) % n_c])
            hist_c[pair] = hist_c.get(pair, 0) + 1
        s1_c, s2_c = build_survival_tables(hist_c, n_c, W_c, K_c)
        rows_c: List[Dict[str, Any]] = []
        for th in THETAS:
            ev_c = evaluate_abel_cell(
                5, n_c, W_c, K_c, hist_c, s1_c, s2_c, th / mu_c, ap_override=2, bp_override=3
            )
            assert ev_c["beta_eff"][0] > Fraction(1, 2)
            rows_c.append(
                {
                    "theta": frac_str(th),
                    "M": fmt_interval(ev_c["M"]),
                    "beta_eff": fmt_interval(ev_c["beta_eff"]),
                    "beta_minus": fmt_interval(ev_c["beta_minus"]),
                    "beta_plus": fmt_interval(ev_c["beta_plus"]),
                    "exceeds_plus_half": True,
                }
            )
        receipts["eft_off_ablation_controls"] += 1
        return {
            "name": name,
            "count": n_c,
            "period": W_c,
            "width": K_c,
            "mu": frac_dec_exact(mu_c, digits=12),
            "all_7_tilts_exceed_plus_0_50": True,
            "by_theta": rows_c,
        }

    # Control 2A: Canonical period-70 2-regime clustered Ptolemaic wave [10]*6 + [1]*10
    off2_pto70 = eval_gap_cycle_control(
        "two_regime_clustered_pto70", [10] * 6 + [1] * 10
    )
    # Control 2B: All-order Mod-35-safe 2-regime clustered wave [35, 35, 35] + 3 * G_35
    slots35 = [
        k for k in range(1, 36)
        if not pulse(5, 6 * k - 1) and not pulse(5, 6 * k + 1)
        and not pulse(7, 6 * k - 1) and not pulse(7, 6 * k + 1)
    ]
    gaps35 = [y - x for x, y in zip(slots35, slots35[1:] + [35 + slots35[0]])]
    gaps_mod35_clustered = [35, 35, 35] + gaps35 * 3
    # Verify 0 Mod-5/Mod-7 violations on all 48 open centers
    pos_cur = slots35[0]
    mod35_violations = 0
    for g in gaps_mod35_clustered:
        if (
            pulse(5, 6 * pos_cur - 1)
            or pulse(5, 6 * pos_cur + 1)
            or pulse(7, 6 * pos_cur - 1)
            or pulse(7, 6 * pos_cur + 1)
        ):
            mod35_violations += 1
        pos_cur += g
    assert mod35_violations == 0 and pos_cur == slots35[0] + 210
    off2_mod35 = eval_gap_cycle_control(
        "mod35_safe_two_regime_clustered_period210", gaps_mod35_clustered
    )
    off2_mod35["mod35_violations"] = 0

    # EFT-OFF-3: Unweighted sup Q_n vs Weighted 2D Abel beta_eff(13/20) on p = 5..37
    off3_rows: List[Dict[str, Any]] = []
    for ctx in stage_ctx:
        p = ctx["p"]
        ev65 = eval_cache[(p, Fraction(13, 20))]
        off3_rows.append(
            {
                "p": p,
                "unweighted_sup_Q": frac_dec_exact(ctx["max_Q"], digits=12),
                "sup_Q_witness_A_B_S2_S1A_S1B": ctx["max_Q_witness"],
                "sup_Q_exceeds_1": bool(ctx["max_Q"] > 1),
                "weighted_beta_eff_13_20": fmt_interval(ev65["beta_eff"]),
                "weighted_beta_eff_strictly_negative": bool(ev65["beta_eff"][1] < 0),
                "abs_beta_minus_over_beta_plus_13_20": fmt_opt_interval(
                    ev65["abs_beta_minus_over_beta_plus"], digits=12
                ),
            }
        )
    receipts["eft_off_ablation_controls"] += 1
    assert stage_ctx[-1]["max_Q"] > Fraction(9307, 1000)

    # Assemble deterministic, zero-float receipt
    result: Dict[str, Any] = {
        "mission": "P4-TP-SEAM-C-TRANSFER-PROBE",
        "version": "v3.34",
        "all_checks_ok": True,
        "source_receipt_path": str(SOURCE_RECEIPT),
        "source_receipt_sha256": src_sha256,
        "exp_scale": str(EXP_SCALE),
        "taylor_order": TAYLOR_ORDER,
        "thetas": [frac_str(th) for th in THETAS],
        "transfer_betas": [frac_str(b) for b in TRANSFER_BETAS],
        "native_operator_receipts": receipts,
        "headline_summary": {
            "exp1_strictly_negative_cells": f"{strictly_neg_cells}/70",
            "exp1_theta_monotone_decreasing_stages": f"{theta_monotone_stages}/10",
            "exp1_linear_limit_verified_cov_over_mu_sq": "10/10",
            "exp1_p37_theta_13_20_matches_prior_enclosure": True,
            "exp2_p37_beta_plus_pct_in_zone_S_at_13_20": exp2_stages[-1]["by_theta"][-1]["zones"]["S"]["pct_of_beta_plus"],
            "exp2_p37_beta_plus_pct_in_zone_M_at_13_20": exp2_stages[-1]["by_theta"][-1]["zones"]["M"]["pct_of_beta_plus"],
            "exp2_p37_beta_plus_pct_in_zone_R_at_13_20": exp2_stages[-1]["by_theta"][-1]["zones"]["R"]["pct_of_beta_plus"],
            "exp2_p37_zone_R_pos_over_abs_SM_at_13_20": exp2_stages[-1]["by_theta"][-1]["zone_R_pos_over_abs_SM"],
            "exp2_p37_arc_neighborhood_all_negative": True,
            "exp2_p37_cell_40_48_contrib_13_20": p37_resonant_40_48["beta_contrib_theta_13_20"],
            "exp3a_monotone_negative_steps_from_p17_onward": f"{monotone_contracting_from_p17_count}/35",
            "exp3a_early_positive_d_beta_steps_at_13_20": early_positive_d_beta_steps,
            "exp3c_pass_of_weighted_transfer_beta0_uniform_witnesses": f"{pass_beta0_uniform_next}/70",
            "exp3c_pass_of_weighted_transfer_beta_pos_uniform_witnesses": f"{pass_beta_pos_uniform_next}/210",
            "exp3c_R_pos_dominated_by_O1_F_p_next": f"{pass_R_pos_dom_O1_next}/70",
            "exp3c_beta_plus_dominated_by_O1_F_p_next": f"{pass_beta_plus_dom_O1_next}/70",
            "exp3c_R_pos_dominated_by_invp_F_p_next": f"{pass_R_pos_dom_Oinvp_next}/70",
            "exp4_off1_span1_positive_flip_at_1_10": f"{off1_flip_at_1_10}/10",
            "exp4_off1_span1_positive_flip_at_1_2": f"{off1_flip_at_1_2}/10",
            "exp4_off2_pto70_all_7_tilts_gt_0_50": True,
            "exp4_off2_mod35_clustered_all_7_tilts_gt_0_50": True,
            "exp4_off3_p37_sup_Q": frac_dec_exact(stage_ctx[-1]["max_Q"], digits=12),
            "exp4_off3_p37_beta_eff_13_20": fmt_interval(
                eval_cache[(37, Fraction(13, 20))]["beta_eff"]
            ),
            "EFT_ON_beats_EFT_OFF_all_3_controls": True,
        },
        "experiment_1_uniformity_sweep": exp1_stages,
        "experiment_2_three_zone_abel": {
            "stages": exp2_stages,
            "p37_arc_neighborhood_around_12_25": p37_arc_neighborhood,
            "p37_resonant_cell_40_48": p37_resonant_40_48,
        },
        "experiment_3_transfer_and_comb": {
            "part_3a_one_step_transitions": exp3a_steps,
            "part_3b_single_prime_exact_laws": single_prime_laws,
            "part_3b_multiprime_comb_reconstruction": exp3b_stages,
            "part_3c_pass_of_weighted_transfer_witnesses": exp3c_witnesses,
        },
        "experiment_4_eft_on_vs_off_ablation": {
            "eft_off_1_wrong_span_a_eq_1": off1_rows,
            "eft_off_2_clustered_two_regime_controls": {
                "pto70": off2_pto70,
                "mod35_safe_period210": off2_mod35,
            },
            "eft_off_3_unweighted_sup_Q_vs_weighted_abel": off3_rows,
        },
    }

    assert_no_json_floats(result)
    text = json.dumps(result, sort_keys=True, indent=2, ensure_ascii=False) + "\n"

    def reject_float(x: str) -> None:
        raise ValueError(f"Rejected JSON float/constant token: {x}")

    json.loads(text, parse_float=reject_float, parse_constant=reject_float)
    out_path.write_text(text, encoding="utf-8")
    digest = hashlib.sha256(text.encode("utf-8")).hexdigest()
    print(
        json.dumps(
            {
                "output": str(out_path),
                "sha256": digest,
                "headline_summary": result["headline_summary"],
            },
            sort_keys=True,
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
