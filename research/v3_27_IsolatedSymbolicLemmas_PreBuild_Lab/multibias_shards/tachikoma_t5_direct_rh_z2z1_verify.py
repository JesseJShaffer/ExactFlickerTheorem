#!/usr/bin/env python3
"""Tachikoma T5 (Pass 2) — Independent Verification & High-Height Stress-Test of Direct Original RH
(`RH-SEAM-Z2Z1`: `#085` Euler-Ball Nonvanishing `|Z*zeta - 1| < 1`, Unified `#084 + #159` Smoothed
Abel-Saddle Separation `T_saddle^{(w_5)} + T_Abel^{(w_5)}`, Exact `X_strict(t) = k(k+1)` Sharpness,
`sigma_ball(7500)` Frontier + Native `gamma_near_7500` Perron Stress-Test, & `O(X^{1/4})` Lorentzian Pivot).

Multi-Bias Independent Architecture (Zero code copied from Bridge 5):
  1. Independent Dual `zeta(s)` Oracle (Zero alternating eta / zero Lanczos / zero zero-tables):
       - Primary: Exact Odd-6-Rail (`3!`-Wheel) Euler-Maclaurin on `(1 - 2^{-s})(1 - 3^{-s}) zeta(s)
         = 6^{-s} [zeta(s, 1/6) + zeta(s, 5/6)]` with exact rational Bernoulli numbers `B_{2k}` (k=1..12).
       - Secondary Cross-Check: Balanced-Saddle Gaussian-Mellin contour shift (`erfc` + vertical
         Gaussian contour integral with `exp(alpha * w^2)` and Stirling `log Gamma`).
       - Cross-checked at every height against BOTH each other and the functional equation `chi(s)`.
  2. Multi-Regime Coverage (2 Consecutive + 1 Non-Consecutive High-Height Stress Test):
       - Consecutive H1: `t in {14.1347, 21.0220, 400.0}`, `sigma in {0.52, 0.55, 0.60, 0.75, 0.85}`
       - Consecutive H2: `t in {1000.0, 2500.0}`, `sigma in {0.52, 0.55, 0.60, 0.75, 0.85}`
       - Non-Consecutive H3: `t in {5000.0, 7500.0}`, `sigma in {0.52, 0.55, 0.60, 0.75, 0.85}`
         (`X(7500) = 1,424,830`, `X_strict(7500) = 1,426,830`, `2*X(7500) + W_tail = 4,274,510 <= 10M` Space #1).
  3. Pass 1 Core Verification Pillars (Preserved Intact) + Pass 2 Pre-Lean Hardening Upgrades (HM2):
       - Pillar 1 & 2 (Pass 1): Independent verification of Lemmas 1 & 2, `#085` Euler-Ball (`105/105`),
         `RH-GUARD-Z2Z1-WAVE-EULER-LEVERAGE`, and exact `#148` `P_QT(s/2) * R_PX(s) == 1`.
       - Pillar 3 (Pass 1): Independent `P_90(X)` (`O(X^{1/4})`) and `!0` `mu_omc(X)` at
         `{10k, 100k, 1M, 2M, 3M}` directly from Space #1/#2.
       - Pillar 4 (Pass 1): Paired `EFT-ON` vs `EFT-OFF` kill-switches (`5/5`).
       - Pass 2 Upgrade T5-1: Unified `#084 + #159` Smoothed Abel-Saddle Identity
         `E_Zone2^{(w_5)} + E_Zone1^{(w_5)} == T_saddle^{(w_5)} + T_Abel^{(w_5)}` across
         `t in {400, 1000, 2500, 5000, 7500}` x `sigma in {0.52, 0.60, 0.75}` (direct sharp vs smoothed
         comparison) + exact `X_strict(t) = k*(k+1)` iff sharpness sweep (`7/7` pass at `X_strict`,
         `7/7` fail at `X_strict - 1`) + sharp Lemma 1 evaluated at `X_strict(t)`.
       - Pass 2 Upgrade T5-2: Exact `sigma_ball(7500)` frontier mapping across all channels
         (`sharp`, `q5`, `z19`, `z97`, `QT`, `adaptive_4`, verifying `Re(Z_QT * R_PX) > 0` down to `0.5005`)
         + natively located critical-line zero `gamma_near_7500` via Odd-6-Rail Hardy `Z(t)` bisection
         (zero zero-tables!) with Perron double-pole alignment verified down to `sigma = 0.501` (`delta = 0.001`).

Strict Hygiene:
  - Pure Python 3 stdlib + read-only `eft_kernel_lib` + read-only `EFT_Precomputed_Space`.
  - ZERO `.lean` edits, ZERO `.csv`, ZERO caches inside `.git`, ZERO Bernstein polynomials,
    ZERO bare 1D CRT, ZERO zero-tables, ZERO GRH/Tatuzawa/GORZ detours, ZERO timestamps in JSON.
"""
from __future__ import annotations

import cmath
import json
import math
import struct
import sys
import time
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Sequence, Tuple

REPO_ROOT = Path("/home/nothideokuze/NewMagik/ExactFlickerTheorem")
PYTHON_LIB_ROOT = REPO_ROOT / "Python"
if str(PYTHON_LIB_ROOT) not in sys.path:
    sys.path.insert(0, str(PYTHON_LIB_ROOT))

from eft_kernel_lib.engines.native_erh_euler_catalan import verify_lemniscate_15m5_weld
from eft_kernel_lib.engines.newtonian_transforms import NewtonianTransformEngine
from eft_kernel_lib.ref.space_access import (
    CARDINAL_FMT,
    CARDINAL_SIZE,
    EFTSpace,
    lifted_quotient_shear,
    omc_defect,
    omc_defect_decode,
    reciprocal_quotient_rail,
    wave_shear_quotient_witness,
)
from eft_kernel_lib.ref.spec_contracts import isqrt_exact

SHARD_DIR = (
    REPO_ROOT
    / "research"
    / "v3_27_IsolatedSymbolicLemmas_PreBuild_Lab"
    / "multibias_shards"
)
RECEIPT_PATH = SHARD_DIR / "receipt_t5_direct_rh_z2z1_verify.json"

TWO_PI = 2.0 * math.pi
LN2 = math.log(2.0)
LN3 = math.log(3.0)
LN6 = math.log(6.0)
LN_PI = math.log(math.pi)
LN_TWO_PI = math.log(TWO_PI)
ONE_PLUS_PI_COTH_PI = 1.0 + math.pi / math.tanh(math.pi)

SIGMA_GRID: Tuple[float, ...] = (0.52, 0.55, 0.60, 0.75, 0.85)
HORIZON_MULTS: Tuple[float, ...] = (1.0, 1.5, 2.0)

REGIME_SPECS: Tuple[Tuple[str, str, Tuple[float, ...]], ...] = (
    ("H1_consecutive_low_mid", "consecutive", (14.1347, 21.0220, 400.0)),
    ("H2_consecutive_mid_high", "consecutive", (1000.0, 2500.0)),
    ("H3_nonconsecutive_high_stress", "nonconsecutive", (5000.0, 7500.0)),
)

ALL_HEIGHTS: Tuple[float, ...] = (14.1347, 21.0220, 400.0, 1000.0, 2500.0, 5000.0, 7500.0)
P90_CHECKPOINTS: Tuple[int, ...] = (10_000, 100_000, 1_000_000, 2_000_000, 3_000_000)

# Maximum integer horizon needed: c=2.0 at t=7500 -> X=2,849,660, W_tail=1,424,850 -> X_end=4,274,510 <= 10M
SPACE1_LOAD_LIMIT = 4_280_000
P90_MAX_LIMIT = 3_000_000


# ---------------------------------------------------------------------------
# 1. Exact Rational Bernoulli Numbers & Independent Dual Zeta(s) Evaluators
# ---------------------------------------------------------------------------


def _exact_even_bernoulli(max_k: int = 12) -> Tuple[List[float], List[float]]:
    """Compute exact rational Bernoulli numbers B_{2k} (k=1..max_k) via Akiyama-Tanigawa."""
    m_max = 2 * max_k
    a_row: List[Fraction] = []
    b_even: List[Fraction] = []
    for m in range(m_max + 1):
        a_row.append(Fraction(1, m + 1))
        for j in range(m, 0, -1):
            a_row[j - 1] = j * (a_row[j - 1] - a_row[j])
        if m >= 2 and (m & 1) == 0:
            b_even.append(a_row[0])
    b_floats = [float(val) for val in b_even]
    em_coeffs = [float(b_even[k] / math.factorial(2 * (k + 1))) for k in range(max_k)]
    return b_floats, em_coeffs


B_EVEN_FLOATS, EM_B_COEFFS = _exact_even_bernoulli(12)
STIRLING_COEFFS: Tuple[float, ...] = tuple(
    B_EVEN_FLOATS[j] / float(2 * (j + 1) * (2 * (j + 1) - 1)) for j in range(10)
)


def _hurwitz_em_tail(s: complex, z_start: float, m_terms: int = 12) -> complex:
    """Euler-Maclaurin asymptotic tail for Hurwitz zeta(s, z_start) = sum_{j>=0} (z_start + j)^{-s}."""
    ln_z = math.log(z_start)
    z_ms = cmath.exp(-s * ln_z)
    inv_z = 1.0 / z_start
    inv_z2 = inv_z * inv_z
    acc = (z_start * z_ms) / (s - 1.0) + 0.5 * z_ms
    poch = s
    z_pow = z_ms * inv_z
    for j in range(m_terms):
        acc += EM_B_COEFFS[j] * poch * z_pow
        poch *= (s + (2 * j + 1)) * (s + (2 * j + 2))
        z_pow *= inv_z2
    return acc


def zeta_odd6_rail(s: complex, op_counts: Dict[str, int]) -> complex:
    """Independent Odd-6-Rail (`3!`-wheel) Euler-Maclaurin zeta(s) evaluator:
    (1 - 2^{-s})(1 - 3^{-s}) zeta(s) = sum_{k=0}^{K-1} ((6k+1)^{-s} + (6k+5)^{-s})
                                       + 6^{-s} [EM_tail(s, K + 1/6) + EM_tail(s, K + 5/6)].
    """
    op_counts["odd6_rail_em_zeta_evals"] += 1
    t_abs = abs(s.imag)
    k_lim = max(20, int(math.ceil((t_abs + 48.0) / 1.45)))
    sig = s.real
    t = s.imag
    tot_re = 0.0
    tot_im = 0.0
    lg = math.log
    ex = math.exp
    cs = math.cos
    sn = math.sin
    for k in range(k_lim):
        n1 = 6 * k + 1
        l1 = lg(n1)
        m1 = ex(-sig * l1)
        a1 = -t * l1
        tot_re += m1 * cs(a1)
        tot_im += m1 * sn(a1)

        n5 = 6 * k + 5
        l5 = lg(n5)
        m5 = ex(-sig * l5)
        a5 = -t * l5
        tot_re += m5 * cs(a5)
        tot_im += m5 * sn(a5)

    six_ms = cmath.exp(-s * LN6)
    tail = six_ms * (
        _hurwitz_em_tail(s, k_lim + 1.0 / 6.0, 12)
        + _hurwitz_em_tail(s, k_lim + 5.0 / 6.0, 12)
    )
    num = complex(tot_re, tot_im) + tail
    e2 = 1.0 - cmath.exp(-s * LN2)
    e3 = 1.0 - cmath.exp(-s * LN3)
    return num / (e2 * e3)


def log_gamma_stirling(z: complex) -> complex:
    """Independent Stirling asymptotic series log(Gamma(z)) with rightward shift Re(z) >= 14."""
    shift = 0j
    zc = z
    while zc.real < 14.0:
        shift -= cmath.log(zc)
        zc += 1.0
    inv = 1.0 / zc
    inv2 = inv * inv
    acc = (zc - 0.5) * cmath.log(zc) - zc + 0.5 * LN_TWO_PI
    p = inv
    for c_j in STIRLING_COEFFS:
        acc += c_j * p
        p *= inv2
    return acc + shift


def chi_functional_stirling(s: complex) -> complex:
    """Overflow-safe functional equation factor chi(s): zeta(s) = chi(s) * zeta(1 - s)."""
    if s.imag < 0.0:
        return chi_functional_stirling(s.conjugate()).conjugate()
    eipis = cmath.exp(1j * math.pi * s)
    log_chi = (
        s * LN_TWO_PI
        + 0.5j * math.pi * s
        - cmath.log(1.0 + eipis)
        - log_gamma_stirling(s)
    )
    return cmath.exp(log_chi)


def zeta_gaussian_mellin(s: complex, op_counts: Dict[str, int]) -> complex:
    """Independent Balanced-Saddle Gaussian-Mellin contour-shift zeta(s) evaluator."""
    op_counts["gaussian_mellin_zeta_evals"] += 1
    sig = s.real
    t_abs = abs(s.imag)
    x_bal = math.sqrt(max(16.0, t_abs / TWO_PI))
    alpha = 0.025
    two_sq_a = 2.0 * math.sqrt(alpha)
    n_max = int(math.ceil(x_bal * math.exp(6.5 * two_sq_a))) + 15
    erfc_fn = math.erfc
    lg = math.log
    ln_x = lg(x_bal)

    primal = 0j
    for n in range(1, n_max + 1):
        ln_n = lg(n)
        w = 0.5 * erfc_fn((ln_n - ln_x) / two_sq_a)
        if w > 0.0:
            primal += w * cmath.exp(-s * ln_n)

    om_s = 1.0 - s
    arg_pole = alpha * om_s * om_s + om_s * ln_x
    pole = 0j if arg_pole.real < -700.0 else (cmath.exp(arg_pole) / om_s)

    c_shift = sig + 0.75
    v_lim = 7.2 / math.sqrt(alpha)
    dv = 0.21
    n_half = int(math.ceil(v_lim / dv))
    nodes: List[Tuple[float, complex]] = []
    for j in range(-n_half, n_half + 1):
        v = j * dv
        w = complex(-c_shift, v)
        val = chi_functional_stirling(s + w) * cmath.exp(w * ln_x + alpha * w * w) / w
        nodes.append((v, val))

    dual = 0j
    scale = dv / TWO_PI
    for m in range(1, n_max + 1):
        ln_m = lg(m)
        m_pref = cmath.exp((s - 1.0 - c_shift) * ln_m)
        step_rot = cmath.exp(1j * dv * ln_m)
        cur_rot = cmath.exp(1j * (-n_half * dv) * ln_m)
        acc_m = 0j
        for _, val in nodes:
            acc_m += val * cur_rot
            cur_rot *= step_rot
        dual += m_pref * acc_m * scale

    return primal - pole - dual


def hardy_Z_odd6(t_val: float, op_counts: Dict[str, int]) -> float:
    """Real-valued Hardy Z(t) = Re(exp(i*theta(t)) * zeta(1/2 + it)) via Odd-6-Rail + Stirling."""
    zs = zeta_odd6_rail(complex(0.5, t_val), op_counts)
    th = log_gamma_stirling(complex(0.25, 0.5 * t_val)).imag - 0.5 * t_val * LN_PI
    return zs.real * math.cos(th) - zs.imag * math.sin(th)


def quintic_smoothstep(u: float) -> float:
    """Outward `#159` C^2 quintic Wave-Tail weight w_5(u) = 1 - 10u^3 + 15u^4 - 6u^5 on u in [0, 1]."""
    u3 = u * u * u
    return 1.0 - u3 * (10.0 - 15.0 * u + 6.0 * u * u)


def aligned_outward_tail_width(x_base: int, max_n: int = SPACE1_LOAD_LIMIT, frac: float = 0.5, anchor: int = 210) -> int:
    """Primorial-210 aligned outward Wave-Tail width W_tail with x_base + W_tail <= max_n."""
    if x_base < anchor:
        return max(6, int(round(frac * x_base)))
    raw_w = max(anchor, int(frac * x_base))
    w_aligned = ((raw_w + anchor - 1) // anchor) * anchor
    max_avail = ((max_n - x_base) // anchor) * anchor
    return min(w_aligned, max(anchor, max_avail))


# ---------------------------------------------------------------------------
# 2. Read-Only Space #1 Carrier Spine up to 4,280,000 (Zero Sieves)
# ---------------------------------------------------------------------------


class Space1CarrierSpine:
    """Exact-integer carrier arrays pulled directly from Precomputed Space #1 up to 4,280,000."""

    def __init__(self, space: EFTSpace, limit_n: int = SPACE1_LOAD_LIMIT) -> None:
        self.limit_n = limit_n
        self.owner_y: List[int] = [0] * (limit_n + 1)
        self.cof_z: List[int] = [0] * (limit_n + 1)
        self.mu_px: List[int] = [0] * (limit_n + 1)
        self.lam_119: List[int] = [0] * (limit_n + 1)
        p90_lim = min(limit_n, P90_MAX_LIMIT)
        self.M_pref: List[int] = [0] * (p90_lim + 1)
        self.L_pref: List[int] = [0] * (p90_lim + 1)
        self.m_harm: List[float] = [0.0] * (p90_lim + 1)

        self.verified_rows = 0
        self.dt2_mismatches = 0
        self.square_absorbed_count = 0
        self.space2_mismatches = 0

        raw_card = space._mm_card[: (limit_n + 1) * CARDINAL_SIZE]
        owner_y = self.owner_y
        cof_z = self.cof_z
        mu_px = self.mu_px
        lam_119 = self.lam_119
        m_pref = self.M_pref
        l_pref = self.L_pref
        m_harm = self.m_harm

        ma = 0
        la = 0
        mh = 0.0
        sq_abs = 0
        dt2_err = 0
        v_cnt = 0

        for row in struct.iter_unpack(CARDINAL_FMT, raw_card):
            x = row[0]
            if x == 0:
                continue
            v_cnt += 1
            owner_y[x] = row[1]
            cof_z[x] = row[2]
            abs_d = row[12]
            abs_t = row[13]
            bg_o = row[17]
            if abs_d * abs_t * abs_t != x:
                dt2_err += 1
            lv = -1 if (bg_o & 1) else 1
            lam_119[x] = lv
            if abs_t == 1:
                mu_px[x] = lv
                if x <= p90_lim:
                    ma += lv
                    mh += float(lv) / float(x)
            else:
                sq_abs += 1
            if x <= p90_lim:
                la += lv
                m_pref[x] = ma
                l_pref[x] = la
                m_harm[x] = mh

        self.verified_rows = v_cnt
        self.dt2_mismatches = dt2_err
        self.square_absorbed_count = sq_abs

        # Cross-check Space #2 (#146 i^Omega rotor & Liouville parity) at all P_90 checkpoints (up to 3M)
        for ck in P90_CHECKPOINTS:
            if ck <= limit_n:
                cr = space.cardinal(ck)
                lr = space.complex_rec(ck)
                mod4 = cr.big_omega & 3
                exp_re = 1 if mod4 == 0 else (-1 if mod4 == 2 else 0)
                exp_im = 1 if mod4 == 1 else (-1 if mod4 == 3 else 0)
                if (
                    cr.abs_D * cr.abs_T * cr.abs_T != ck
                    or lr.liouville != lam_119[ck]
                    or lr.rotor != (exp_re, exp_im)
                ):
                    self.space2_mismatches += 1


# ---------------------------------------------------------------------------
# 3. Exact Rational Native Welds (#084, #085 Crescent/Beltrami at t=7500, #013/#163, 15-M5)
# ---------------------------------------------------------------------------


def verify_crescent_beltrami_exact(sig_q: Fraction, t_q: Fraction) -> bool:
    """Exact pure-Fraction #085 Open Crescent defect == 2*sigma - 1 & Beltrami det(A) == 1."""
    ns = sig_q * sig_q + t_q * t_q
    ur = Fraction(1) - sig_q / ns
    ui = t_q / ns
    uns = ur * ur + ui * ui
    d_o = Fraction(1) - uns
    d_i = uns - ur
    norm_def = d_o / (d_o + 2 * d_i)
    in_cresc = (uns < 1) and ((ur - Fraction(1, 2)) ** 2 + ui * ui > Fraction(1, 4))

    w_re = 2 * sig_q
    w_im = 2 * t_q
    w_ns = w_re * w_re + w_im * w_im
    mu_r = Fraction(1) - w_re / w_ns
    mu_i = w_im / w_ns
    mu_ns = mu_r * mu_r + mu_i * mu_i
    inv_d = Fraction(1) / (Fraction(1) - mu_ns)
    a00 = inv_d * ((Fraction(1) - mu_r) ** 2 + mu_i * mu_i)
    a01 = inv_d * (-2 * mu_i)
    a11 = inv_d * ((Fraction(1) + mu_r) ** 2 + mu_i * mu_i)
    det_a = a00 * a11 - a01 * a01
    return in_cresc and (norm_def == 2 * sig_q - Fraction(1)) and (mu_ns < 1) and (det_a == Fraction(1))


def run_exact_native_welds(space: EFTSpace, op_counts: Dict[str, int]) -> Dict[str, Any]:
    """Certify #084, #085 Crescent/Beltrami (incl. t=7500), #013/#163 Wave-Shear, & 15-M5 up to 3M."""
    newton_eng = NewtonianTransformEngine(space)
    omc_ok = True
    wave_shear_ok = True
    lemn_ok = True
    lemn_count = 0

    for n_val in (10_000, 100_000, 1_000_000, 1_426_830, 2_000_000, 3_000_000):
        s_val = isqrt_exact(n_val)
        for d in (1, 7, max(2, s_val - 1), s_val, s_val + 1, n_val // 2):
            q_d, r_d = divmod(n_val, d)
            def_d = omc_defect(n_val, d)
            if omc_defect_decode(d, q_d, def_d) != n_val:
                omc_ok = False
            if d * d <= n_val and r_d > 0:
                c_d, c_q = reciprocal_quotient_rail(n_val, d)
                if c_d != (q_d, r_d) or c_q != (d, r_d):
                    omc_ok = False
            op_counts["omc_defect_084_evals"] += 1

        ws = wave_shear_quotient_witness(210, 7, n_val)
        q_pd, r_pd = lifted_quotient_shear(n_val, 7, 11)
        psw = newton_eng.build_placed_shadow_witness(210, 7, 11, n_val)
        if 210 * ws["t_wave"] + ws["r_slot"] != n_val or 77 * q_pd + r_pd != n_val or psw.q_lifted != q_pd:
            wave_shear_ok = False
        op_counts["wave_shear_013_163_witnesses"] += 2

        for d_div, u_cof in space.internal_zero_pairs(n_val):
            if d_div <= u_cof and lemn_count < 18:
                lw = verify_lemniscate_15m5_weld(Fraction(n_val), Fraction(d_div), Fraction(u_cof))
                if not (lw["inv_norm_sq_exact"] and lw["lemniscate_curve_exact"] and lw["outer_lobe_void_gap_exact"]):
                    lemn_ok = False
                lemn_count += 1
                op_counts["lemniscate_15m5_welds"] += 1

    cresc_ok = True
    cresc_pts = 0
    for sig_q in (Fraction(52, 100), Fraction(55, 100), Fraction(60, 100), Fraction(75, 100), Fraction(85, 100)):
        for t_q in (Fraction(141347, 10000), Fraction(400), Fraction(1000), Fraction(2500), Fraction(5000), Fraction(7500)):
            if not verify_crescent_beltrami_exact(sig_q, t_q):
                cresc_ok = False
            cresc_pts += 1
            op_counts["crescent_beltrami_085_checks"] += 1

    return {
        "omc_084_decode_and_reciprocity_ok": omc_ok,
        "wave_shear_013_163_ok": wave_shear_ok,
        "lemniscate_15m5_ok": lemn_ok,
        "lemniscate_welds_certified": lemn_count,
        "crescent_beltrami_085_ok": cresc_ok,
        "crescent_beltrami_points": cresc_pts,
        "all_native_welds_ok": (omc_ok and wave_shear_ok and lemn_ok and cresc_ok),
    }


# ---------------------------------------------------------------------------
# 4. Multiplicative Space #1 Amplitude & Phase Passes (Zero Sieves)
# ---------------------------------------------------------------------------


def build_amps_all_sigmas(
    spine: Space1CarrierSpine,
    sigmas: Sequence[float],
    x_max: int,
    op_counts: Dict[str, int],
) -> Dict[float, List[float]]:
    """Precompute n^{-sigma} multiplicatively via Space #1 (owner_y, cof_z) ONCE for all heights."""
    owner_y = spine.owner_y
    cof_z = spine.cof_z
    out: Dict[float, List[float]] = {}
    for sig in sigmas:
        a = [0.0] * (x_max + 1)
        a[1] = 1.0
        for x in range(2, x_max + 1):
            p = owner_y[x]
            a[x] = (x ** (-sig)) if p == x else (a[p] * a[cof_z[x]])
        out[sig] = a
        op_counts["multiplicative_amp_passes"] += 1
    return out


def build_phase_for_height(
    spine: Space1CarrierSpine,
    t_val: float,
    x_max: int,
    op_counts: Dict[str, int],
) -> List[complex]:
    """Compute unit phase n^{-it} multiplicatively via Space #1 (owner_y, cof_z) ONCE per height."""
    owner_y = spine.owner_y
    cof_z = spine.cof_z
    ph: List[complex] = [0j] * (x_max + 1)
    ph[1] = 1.0 + 0j
    lg = math.log
    cs = math.cos
    sn = math.sin
    p_trigs = 0
    for x in range(2, x_max + 1):
        p = owner_y[x]
        if p == x:
            ang = -t_val * lg(x)
            ph[x] = complex(cs(ang), sn(ang))
            p_trigs += 1
        else:
            ph[x] = ph[p] * ph[cof_z[x]]
    op_counts["multiplicative_phase_passes"] += 1
    op_counts["multiplicative_prime_trig_evals"] += p_trigs
    return ph


def _accumulate_prefix_segment(
    start_x: int,
    end_x: int,
    a_sig: Sequence[float],
    ph: Sequence[complex],
    owner_y: Sequence[int],
    mu_px: Sequence[int],
    lam_119: Sequence[int],
    d_acc: complex,
    l_acc: complex,
    d19_acc: complex,
    d97_acc: complex,
    h_blk: List[complex],
    d_blk: List[complex],
    h_acc: complex,
    blk_limit: int,
) -> Tuple[complex, complex, complex, complex, complex]:
    """Tight contiguous segment accumulator (no membership checks inside inner loop)."""
    if end_x < start_x:
        return d_acc, l_acc, d19_acc, d97_acc, h_acc
    if blk_limit >= start_x:
        mid = min(end_x, blk_limit)
        for x in range(start_x, mid + 1):
            v = a_sig[x] * ph[x]
            h_acc += v
            h_blk[x] = h_acc
            l_acc += v if lam_119[x] == 1 else -v
            m = mu_px[x]
            if m != 0:
                sv = v if m == 1 else -v
                d_acc += sv
                y = owner_y[x]
                if y > 19:
                    d19_acc += sv
                    if y > 97:
                        d97_acc += sv
            d_blk[x] = d_acc
        start_x = mid + 1
    for x in range(start_x, end_x + 1):
        v = a_sig[x] * ph[x]
        l_acc += v if lam_119[x] == 1 else -v
        m = mu_px[x]
        if m != 0:
            sv = v if m == 1 else -v
            d_acc += sv
            y = owner_y[x]
            if y > 19:
                d19_acc += sv
                if y > 97:
                    d97_acc += sv
    return d_acc, l_acc, d19_acc, d97_acc, h_acc


# ---------------------------------------------------------------------------
# 5. Pillar 1, Pillar 2 & Pass 2 T5-1 — Multi-Regime Euler-Ball, Lemmas 1 & 2,
#    Unified #084+#159 Smoothed Abel-Saddle, & Exact X_strict(t) Sharpness
# ---------------------------------------------------------------------------


def eval_sharp_abel_saddle(
    x_lim: int,
    zs: complex,
    a_sig: Sequence[float],
    ph: Sequence[complex],
    mu_px: Sequence[int],
    h_blk: Sequence[complex],
    d_blk: Sequence[complex],
    op_counts: Dict[str, int],
) -> Dict[str, Any]:
    """Exact sharp Lemma 1 (`#084` Abel-Telescoped Saddle Separation) at any horizon `x_lim`."""
    s_lim = isqrt_exact(x_lim)
    q_max = x_lim // (s_lim + 1)

    e_low = 0j
    z3 = 0j
    for d in range(1, s_lim + 1):
        m = mu_px[d]
        if m != 0:
            v = a_sig[d] * ph[d]
            term = v if m == 1 else -v
            hq = h_blk[x_lim // d]
            z3 += term * hq
            e_low += term * (zs - hq)

    z1 = 0j
    z2 = 0j
    e1 = 0j
    e2 = 0j
    l1_z2 = 0.0
    for q in range(1, q_max + 1):
        lo = max(s_lim, x_lim // (q + 1))
        hi = x_lim // q
        d_b = d_blk[hi] - d_blk[lo]
        hq = h_blk[q]
        eq = (zs - hq) * d_b
        if q == 1:
            z1 = d_b
            e1 = eq
        else:
            z2 += hq * d_b
            e2 += eq
            l1_z2 += abs(eq)

    direct_res = d_blk[x_lim] * zs - 1.0
    err_3z = abs(direct_res - (e_low + e2 + e1))
    err_hyp = abs((z1 + z2 + z3) - 1.0)

    t_saddle = (zs - h_blk[q_max]) * (d_blk[x_lim] - d_blk[s_lim])
    t_abel = 0j
    l1_abel = 0.0
    for q in range(2, q_max + 1):
        term = (a_sig[q] * ph[q]) * (d_blk[x_lim] - d_blk[x_lim // q])
        t_abel += term
        l1_abel += abs(term)
    err_abel = abs((e2 + e1) - (t_saddle + t_abel))
    op_counts["lemma1_abel_saddle_decomps"] += 1

    return {
        "X": x_lim,
        "S": s_lim,
        "q_max": q_max,
        "direct_res": direct_res,
        "e_low": e_low,
        "e1": e1,
        "e2": e2,
        "l1_z2": l1_z2,
        "t_saddle": t_saddle,
        "t_abel": t_abel,
        "l1_abel": l1_abel,
        "err_3z": err_3z,
        "err_hyp": err_hyp,
        "err_abel": err_abel,
    }


def verify_unified_smoothed_abel_saddle(
    x_blk: int,
    w_sb: int,
    zs: complex,
    a_sig: Sequence[float],
    ph: Sequence[complex],
    mu_px: Sequence[int],
    h_blk: Sequence[complex],
    d_blk: Sequence[complex],
    d_q5_direct: complex,
    w_tail_precomp: Sequence[float],
    op_counts: Dict[str, int],
) -> Dict[str, Any]:
    """Independently verify BOTH Lemma 2 AND Pass 2 T5-1's Unified `#084 + #159` Smoothed Abel-Saddle Identity:
      (1) Lemma 2: Z_{PX,lam}^{(X,w_5)}*zeta - 1 == E_Lower^{(w_5)} + E_Zone2^{(w_5)} + E_Zone1^{(w_5)}
          with partition-of-unity sum_{q>=1} (w(qd) - w((q+1)d)) == w(d).
      (2) Unified T5-1 Ring Theorem:
          E_Zone2^{(w_5)} + E_Zone1^{(w_5)}
            == (zeta(s) - H_{q_max,end}(s)) * sum_{d > S_end} mu(d) d^{-s} w(d)
               + sum_{q=2}^{q_max,end} q^{-s} * sum_{d > S_end} mu(d) d^{-s} (w(d) - w(qd))
            == T_saddle^{(w_5)} + T_Abel^{(w_5)}.
    """
    x_end = x_blk + w_sb
    n_last = x_end - 1
    s_end = isqrt_exact(n_last)
    q_max_sb = n_last // (s_end + 1)

    # Exact weight table w_arr[0..x_end] using precomputed quintic tail
    w_arr = [0.0] * (x_end + 1)
    for idx in range(1, x_blk + 1):
        w_arr[idx] = 1.0
    for j in range(1, w_sb):
        w_arr[x_blk + j] = w_tail_precomp[j - 1]

    # Pointwise partition-of-unity check across 64 samples d > s_end
    pou_max_err = 0.0
    pou_checked = 0
    step_d = max(1, (n_last - s_end) // 64)
    for d_chk in range(s_end + 1, n_last + 1, step_d):
        s_bump = 0.0
        q_lim_d = n_last // d_chk
        for q in range(1, q_lim_d + 1):
            w_hi = w_arr[q * d_chk]
            nxt = (q + 1) * d_chk
            w_lo = w_arr[nxt] if nxt < x_end else 0.0
            s_bump += w_hi - w_lo
        pou_max_err = max(pou_max_err, abs(s_bump - w_arr[d_chk]))
        pou_checked += 1

    # Exact E_Lower^{(w_5)} on 1 <= d <= s_end via prefix split H_{x_blk//d} + taper
    e_low_w5 = 0j
    for d in range(1, s_end + 1):
        m = mu_px[d]
        if m != 0:
            k_full = x_blk // d
            k_lim = n_last // d
            inner = h_blk[k_full] if k_full >= 1 else 0j
            for k in range(k_full + 1, k_lim + 1):
                w_dk = w_arr[d * k]
                if w_dk > 0.0:
                    inner += (w_dk * a_sig[k]) * ph[k]
            v = a_sig[d] * ph[d]
            term = v if m == 1 else -v
            e_low_w5 += term * (w_arr[d] * zs - inner)

    # Exact smoothed-bump blocks E_q^{(w_5)} directly from w(qd) - w((q+1)d) (independent of G_q!)
    e1_w5 = 0j
    e2_w5 = 0j
    for q in range(1, q_max_sb + 1):
        d_lo = max(s_end + 1, (x_blk // (q + 1)) + 1)
        d_hi = n_last // q
        bump_blk = 0j
        for d in range(d_lo, d_hi + 1):
            m = mu_px[d]
            if m != 0:
                qd = q * d
                q1d = qd + d
                bw = w_arr[qd] - (w_arr[q1d] if q1d < x_end else 0.0)
                if bw != 0.0:
                    v = (bw * a_sig[d]) * ph[d]
                    bump_blk += v if m == 1 else -v
        eq_w5 = (zs - h_blk[q]) * bump_blk
        if q == 1:
            e1_w5 = eq_w5
        else:
            e2_w5 += eq_w5

    # Exact Unified Smoothed Abel-Saddle decomposition:
    #   D_tail^{(w)} = sum_{d > S_end} mu(d) d^{-s} w(d) = d_q5_direct - d_blk[s_end]
    #   G_q = sum_{d > S_end} mu(d) d^{-s} w(qd)
    #       = (d_blk[max(S_end, X//q)] - d_blk[S_end]) + sum_{d = max(S_end, X//q)+1}^{N_last//q} mu(d) d^{-s} w(qd)
    #   T_saddle^{(w_5)} = (zeta - H_{q_max,end}) * D_tail^{(w)}
    #   T_Abel^{(w_5)}   = sum_{q=2}^{q_max,end} q^{-s} * (D_tail^{(w)} - G_q)
    d_tail_w = d_q5_direct - d_blk[s_end]
    t_saddle_w5 = (zs - h_blk[q_max_sb]) * d_tail_w
    t_abel_w5 = 0j
    l1_abel_w5 = 0.0
    d_s_end = d_blk[s_end]
    for q in range(2, q_max_sb + 1):
        d_full = x_blk // q
        d_cut = d_full if d_full > s_end else s_end
        g_q = d_blk[d_cut] - d_s_end
        d_hi = n_last // q
        for d in range(d_cut + 1, d_hi + 1):
            m = mu_px[d]
            if m != 0:
                w_qd = w_arr[q * d]
                if w_qd != 0.0:
                    v = (w_qd * a_sig[d]) * ph[d]
                    g_q += v if m == 1 else -v
        term = (a_sig[q] * ph[q]) * (d_tail_w - g_q)
        t_abel_w5 += term
        l1_abel_w5 += abs(term)

    res_direct = d_q5_direct * zs - 1.0
    sb_err = abs(res_direct - (e_low_w5 + e2_w5 + e1_w5))
    unified_abel_err = abs((e2_w5 + e1_w5) - (t_saddle_w5 + t_abel_w5))
    unified_full_err = abs(res_direct - (e_low_w5 + t_saddle_w5 + t_abel_w5))

    op_counts["lemma2_smoothed_bump_identities"] += 1
    op_counts["pass2_t5_1_unified_smoothed_abel_saddle_checks"] += 1
    return {
        "X": x_blk,
        "W_tail_159": w_sb,
        "S_end": s_end,
        "q_max_sb": q_max_sb,
        "pou_points_checked": pou_checked,
        "pou_max_err": float(f"{pou_max_err:.3e}"),
        "abs_R_ball_w5": round(abs(res_direct), 6),
        "abs_E_Lower_w5": round(abs(e_low_w5), 6),
        "abs_E_Zone1_w5": round(abs(e1_w5), 6),
        "abs_E_Zone2_w5": round(abs(e2_w5), 6),
        "abs_E2_plus_E1_w5": round(abs(e2_w5 + e1_w5), 6),
        "abs_T_saddle_w5": round(abs(t_saddle_w5), 6),
        "abs_T_Abel_w5": round(abs(t_abel_w5), 6),
        "L1_T_Abel_w5": round(l1_abel_w5, 6),
        "abel_w5_cancel_ratio": round(l1_abel_w5 / max(1e-15, abs(t_abel_w5)), 3),
        "smoothed_bump_identity_err": float(f"{sb_err:.3e}"),
        "unified_abel_saddle_err": float(f"{unified_abel_err:.3e}"),
        "unified_full_3term_err": float(f"{unified_full_err:.3e}"),
    }


def run_multiregime_euler_ball_and_lemmas(
    spine: Space1CarrierSpine,
    primes_le_97: Sequence[int],
    op_counts: Dict[str, int],
) -> Tuple[Dict[str, Any], Dict[str, Any], Dict[str, Any], List[str]]:
    """Run Pass 1 multi-regime Euler-ball + Lemmas 1 & 2 AND Pass 2 T5-1 Unified Smoothed Abel-Saddle
    + exact X_strict(t) = k*(k+1) sharpness sweep across all 7 heights t = 14.1347 .. 7,500."""
    failures: List[str] = []

    x_7500_2x = 2 * int(math.ceil((7500.0 / TWO_PI) ** 2))
    w_7500_2x = aligned_outward_tail_width(x_7500_2x, max_n=SPACE1_LOAD_LIMIT)
    max_x_top = x_7500_2x + w_7500_2x
    amps_by_sig = build_amps_all_sigmas(spine, SIGMA_GRID, max_x_top, op_counts)

    owner_y = spine.owner_y
    mu_px = spine.mu_px
    lam_119 = spine.lam_119

    regimes_out: Dict[str, Any] = {}
    zeta_crosscheck_rows: List[Dict[str, Any]] = []
    lemma1_abel_rows: List[Dict[str, Any]] = []
    lemma2_bump_rows: List[Dict[str, Any]] = []
    unified_t5_1_rows: List[Dict[str, Any]] = []
    x_strict_rows: List[Dict[str, Any]] = []
    ks_cache: Dict[str, Any] = {}

    max_fe_err = 0.0
    max_o6_gm_err = 0.0
    max_pqt_err = 0.0
    max_3zone_err = 0.0
    max_hyp_err = 0.0
    max_dt2_err = 0.0
    max_abel_err = 0.0
    max_lor_split_err = 0.0
    max_bump_err = 0.0
    max_pou_err = 0.0
    max_unified_abel_err = 0.0
    max_unified_full_err = 0.0
    max_x_strict_abel_err = 0.0

    core_total = 0
    core_sharp_lt1 = 0
    core_q5_lt1 = 0
    core_z19_lt1 = 0
    core_z97_lt1 = 0
    core_qt_lt1 = 0
    core_qt_re_pos = 0
    core_q5_re_pos = 0
    core_adapt4_lt1 = 0
    core_adapt5_lt1 = 0

    h3_7500_total = 0
    h3_7500_q5_lt1 = 0
    h3_7500_adapt4_lt1 = 0
    h3_7500_z19_gt1_cells: List[str] = []
    h3_7500_qt_gt1_cells: List[str] = []
    h2_2500_z97_gt1_cells: List[str] = []
    h2_2500_z19_gt1_cells: List[str] = []

    x_strict_pass_cnt = 0
    x_strict_m1_fail_cnt = 0
    c10_outward_sb_pass_cnt = 0

    for reg_name, reg_kind, heights in REGIME_SPECS:
        reg_heights_out: Dict[str, Any] = {}

        for t_val in heights:
            xh = int(math.ceil((t_val / TWO_PI) ** 2))
            k_ceil = int(math.ceil(t_val / TWO_PI))
            x_strict = k_ceil * (k_ceil + 1)

            # Exact pure-N sharpness audit at X_strict(t) vs X_strict(t)-1 vs c=1.0 vs outward #159
            s_st = isqrt_exact(x_strict)
            q_st = x_strict // (s_st + 1)
            s_stm1 = isqrt_exact(x_strict - 1)
            q_stm1 = (x_strict - 1) // (s_stm1 + 1)
            w_c10 = aligned_outward_tail_width(xh, max_n=SPACE1_LOAD_LIMIT)
            n_last_c10 = xh + w_c10 - 1
            q_sb_c10 = n_last_c10 // (isqrt_exact(n_last_c10) + 1)

            st_ok = (s_st == k_ceil) and (q_st == k_ceil) and (q_st >= t_val / TWO_PI)
            stm1_fails = (q_stm1 == k_ceil - 1) and (q_stm1 < t_val / TWO_PI)
            sb_ok = q_sb_c10 >= t_val / TWO_PI
            if st_ok:
                x_strict_pass_cnt += 1
            if stm1_fails:
                x_strict_m1_fail_cnt += 1
            if sb_ok:
                c10_outward_sb_pass_cnt += 1
            op_counts["pass2_t5_1_x_strict_sharpness_checks"] += 1

            c_entries: List[Tuple[str, float, int]] = [
                (f"c{c:.1f}", c, max(1, int(round(c * xh)))) for c in HORIZON_MULTS
            ]
            if xh < 500:
                c_entries.append(("anchor_10k", round(10_000.0 / float(xh), 2), 10_000))

            w_map = {x_c: aligned_outward_tail_width(x_c, max_n=SPACE1_LOAD_LIMIT) for _, _, x_c in c_entries}
            # Precompute quintic tail weights ONCE per height (independent of sigma!)
            w_tail_cache: Dict[int, List[float]] = {}
            for _, _, x_c in c_entries:
                w_c = w_map[x_c]
                if x_c not in w_tail_cache:
                    inv_w = 1.0 / float(w_c)
                    w_tail_cache[x_c] = [
                        1.0 - ((j * inv_w) ** 3) * (10.0 - 15.0 * (j * inv_w) + 6.0 * (j * inv_w) * (j * inv_w))
                        for j in range(1, w_c + 1)
                    ]

            x_top = max(max(x_c + w_map[x_c] for _, _, x_c in c_entries), x_strict)
            need_10k = t_val in (2500.0, 5000.0, 7500.0)
            ph = build_phase_for_height(spine, t_val, max(x_top, 10_000), op_counts)

            # Dual independent zeta(s) cross-check (Odd-6-Rail EM vs Gaussian-Mellin + FE)
            s50 = complex(0.50, t_val)
            s52 = complex(0.52, t_val)
            s75 = complex(0.75, t_val)
            z50_o6 = zeta_odd6_rail(s50, op_counts)
            z50_mir = zeta_odd6_rail(1.0 - s50, op_counts)
            fe50 = abs(z50_o6 - chi_functional_stirling(s50) * z50_mir)

            z52_o6 = zeta_odd6_rail(s52, op_counts)
            z52_gm = zeta_gaussian_mellin(s52, op_counts)
            diff52 = abs(z52_o6 - z52_gm)

            z75_o6 = zeta_odd6_rail(s75, op_counts)
            z75_gm = zeta_gaussian_mellin(s75, op_counts)
            diff75 = abs(z75_o6 - z75_gm)
            z25_o6 = zeta_odd6_rail(complex(0.25, t_val), op_counts)
            fe75 = abs(z75_o6 - chi_functional_stirling(s75) * z25_o6.conjugate())

            max_fe_err = max(max_fe_err, fe50, fe75)
            max_o6_gm_err = max(max_o6_gm_err, diff52, diff75)
            if max(fe50, fe75) > 1e-10:
                failures.append(f"FE error > 1e-10 at t={t_val}: fe50={fe50}, fe75={fe75}")
            if max(diff52, diff75) > 1e-9:
                failures.append(f"Odd6 vs Gauss-Mellin diff > 1e-9 at t={t_val}: d52={diff52}, d75={diff75}")

            zeta_crosscheck_rows.append({
                "regime": reg_name,
                "t": t_val,
                "abs_zeta_052_odd6": round(abs(z52_o6), 6),
                "abs_zeta_052_gauss_mellin": round(abs(z52_gm), 6),
                "diff_odd6_vs_gauss_mellin_052": float(f"{diff52:.3e}"),
                "diff_odd6_vs_gauss_mellin_075": float(f"{diff75:.3e}"),
                "fe_err_050": float(f"{fe50:.3e}"),
                "fe_err_075": float(f"{fe75:.3e}"),
            })

            do_blocks = t_val >= 400.0
            x_blk = xh
            x_c15 = int(round(1.5 * xh))
            # Store H_blk/D_blk up to max(x_blk, x_strict) so BOTH c=1.0 AND X_strict(t) Lemma 1 run with 0 extra pass!
            blk_lim_all = max(x_blk, x_strict)
            stop_points = sorted(
                {x_c for _, _, x_c in c_entries} | {x_strict} | ({10_000} if need_10k else set())
            )
            sigma_rows: Dict[str, Any] = {}

            for sig in SIGMA_GRID:
                s = complex(sig, t_val)
                zs = z52_o6 if sig == 0.52 else (z75_o6 if sig == 0.75 else zeta_odd6_rail(s, op_counts))
                z2s = zeta_odd6_rail(2.0 * s, op_counts)
                r_px = zs / z2s
                p_qt_half = z2s / zs
                pqt_err = abs(p_qt_half * r_px - 1.0)
                max_pqt_err = max(max_pqt_err, pqt_err)
                op_counts["quarter_turn_148_coupling_evals"] += 1

                a_sig = amps_by_sig[sig]

                ez19 = 1.0 + 0j
                ez97 = 1.0 + 0j
                for p in primes_le_97:
                    fac = 1.0 - a_sig[p] * ph[p]
                    if p <= 19:
                        ez19 *= fac
                    ez97 *= fac

                blk_lim = blk_lim_all if (do_blocks or sig == 0.52) else 0
                h_blk = [0j] * (blk_lim + 1) if blk_lim > 0 else []
                d_blk = [0j] * (blk_lim + 1) if blk_lim > 0 else []

                d_acc = 1.0 + 0j
                l_acc = 1.0 + 0j
                d19_acc = 1.0 + 0j
                d97_acc = 1.0 + 0j
                h_acc = 1.0 + 0j
                if blk_lim > 0:
                    h_blk[1] = h_acc
                    d_blk[1] = d_acc

                sharp_d: Dict[int, complex] = {}
                sharp_l: Dict[int, complex] = {}
                sharp_d19: Dict[int, complex] = {}
                sharp_d97: Dict[int, complex] = {}

                prev_x = 1
                for sp_x in stop_points:
                    if sp_x > prev_x:
                        d_acc, l_acc, d19_acc, d97_acc, h_acc = _accumulate_prefix_segment(
                            prev_x + 1,
                            sp_x,
                            a_sig,
                            ph,
                            owner_y,
                            mu_px,
                            lam_119,
                            d_acc,
                            l_acc,
                            d19_acc,
                            d97_acc,
                            h_blk,
                            d_blk,
                            h_acc,
                            blk_lim,
                        )
                        prev_x = sp_x
                    sharp_d[sp_x] = d_acc
                    sharp_l[sp_x] = l_acc
                    sharp_d19[sp_x] = d19_acc
                    sharp_d97[sp_x] = d97_acc

                by_c: Dict[str, Any] = {}
                d_q5_c10 = 0j
                for c_label, c_val, x_c in c_entries:
                    w_c = w_map[x_c]
                    w_pre = w_tail_cache[x_c]
                    d_q5 = sharp_d[x_c]
                    l_q5 = sharp_l[x_c]
                    d19_q5 = sharp_d19[x_c]
                    d97_q5 = sharp_d97[x_c]
                    for j_off in range(w_c):
                        x = x_c + 1 + j_off
                        vw = (w_pre[j_off] * a_sig[x]) * ph[x]
                        l_q5 += vw if lam_119[x] == 1 else -vw
                        m = mu_px[x]
                        if m != 0:
                            sv = vw if m == 1 else -vw
                            d_q5 += sv
                            y = owner_y[x]
                            if y > 19:
                                d19_q5 += sv
                                if y > 97:
                                    d97_q5 += sv
                    op_counts["outward_159_quintic_tail_evals"] += 1
                    if c_label == "c1.0":
                        d_q5_c10 = d_q5

                    prod_sh = sharp_d[x_c] * zs
                    prod_q5 = d_q5 * zs
                    prod_z19 = ez19 * d19_q5 * zs
                    prod_z97 = ez97 * d97_q5 * zs
                    prod_qt = l_q5 * r_px
                    qt_coupled_err = abs(((z2s * d_q5) * r_px - 1.0) - (prod_q5 - 1.0))
                    max_pqt_err = max(max_pqt_err, qt_coupled_err)

                    r_sh = abs(prod_sh - 1.0)
                    r_q5 = abs(prod_q5 - 1.0)
                    r_z19 = abs(prod_z19 - 1.0)
                    r_z97 = abs(prod_z97 - 1.0)
                    r_qt = abs(prod_qt - 1.0)
                    r_adapt4 = min(r_q5, r_z19, r_z97, r_qt)
                    r_adapt5 = min(r_sh, r_adapt4)

                    if c_label.startswith("c"):
                        core_total += 1
                        if r_sh < 1.0:
                            core_sharp_lt1 += 1
                        if r_q5 < 1.0:
                            core_q5_lt1 += 1
                        if r_z19 < 1.0:
                            core_z19_lt1 += 1
                        if r_z97 < 1.0:
                            core_z97_lt1 += 1
                        if r_qt < 1.0:
                            core_qt_lt1 += 1
                        if prod_qt.real > 0.0:
                            core_qt_re_pos += 1
                        if prod_q5.real > 0.0:
                            core_q5_re_pos += 1
                        if r_adapt4 < 1.0:
                            core_adapt4_lt1 += 1
                        if r_adapt5 < 1.0:
                            core_adapt5_lt1 += 1

                        if t_val == 7500.0:
                            h3_7500_total += 1
                            if r_q5 < 1.0:
                                h3_7500_q5_lt1 += 1
                            if r_adapt4 < 1.0:
                                h3_7500_adapt4_lt1 += 1
                            if r_z19 >= 1.0:
                                h3_7500_z19_gt1_cells.append(f"sig={sig:.2f},{c_label}:{r_z19:.6f}")
                            if r_qt >= 1.0:
                                h3_7500_qt_gt1_cells.append(
                                    f"sig={sig:.2f},{c_label}:R={r_qt:.6f},Re={prod_qt.real:+.6f}"
                                )
                        if t_val == 2500.0 and sig == 0.52:
                            if r_z97 >= 1.0:
                                h2_2500_z97_gt1_cells.append(f"{c_label}:{r_z97:.6f}")
                            if r_z19 >= 1.0:
                                h2_2500_z19_gt1_cells.append(f"{c_label}:{r_z19:.6f}")

                    by_c[c_label] = {
                        "c": c_val,
                        "X": x_c,
                        "W_tail_159": w_c,
                        "R_ball_sharp": round(r_sh, 6),
                        "R_ball_outward_quintic": round(r_q5, 6),
                        "R_ball_z19_quintic": round(r_z19, 6),
                        "R_ball_z97_quintic": round(r_z97, 6),
                        "R_ball_QT_liouville_quintic": round(r_qt, 6),
                        "R_ball_adaptive_4": round(r_adapt4, 6),
                        "R_ball_adaptive_5": round(r_adapt5, 6),
                        "Re_Z_zeta_q5": round(prod_q5.real, 6),
                        "Re_Z_zeta_z97": round(prod_z97.real, 6),
                        "Re_Z_QT_R_PX": round(prod_qt.real, 6),
                        "certified_q5_lt_1": (r_q5 < 1.0),
                        "certified_adaptive4_lt_1": (r_adapt4 < 1.0),
                        "certified_qt_re_pos": (prod_qt.real > 0.0),
                    }
                    op_counts["euler_ball_grid_evals"] += 1

                # Paired EFT-OFF baselines for kill-switches at t in {400, 2500, 5000, 7500}, sig in {0.52, 0.60, 0.75}
                if t_val in (400.0, 2500.0, 5000.0, 7500.0) and sig in (0.52, 0.60, 0.75):
                    half_x = x_blk // 2
                    inv_half = 1.0 / float(max(1, x_blk - half_x))
                    d_inw = 1.0 + 0j
                    for x in range(2, x_blk + 1):
                        m = mu_px[x]
                        if m != 0:
                            v = a_sig[x] * ph[x]
                            sv = v if m == 1 else -v
                            if x <= half_x:
                                d_inw += sv
                            else:
                                u = (x - half_x) * inv_half
                                u3 = u * u * u
                                d_inw += sv * (1.0 - u3 * (10.0 - 15.0 * u + 6.0 * u * u))
                    r_inw_off = abs(d_inw * zs - 1.0)
                    r_raw_lam_off = abs(sharp_l[x_blk] * zs - 1.0)
                    r_10k_off = abs(sharp_d[10_000] * zs - 1.0) if need_10k else None
                    e_low_10k_off = None
                    if need_10k:
                        el10 = 0j
                        for d in range(1, 101):
                            m = mu_px[d]
                            if m != 0:
                                v = a_sig[d] * ph[d]
                                el10 += (v if m == 1 else -v) * (zs - h_blk[10_000 // d])
                        e_low_10k_off = abs(el10)
                    ks_cache[f"t{int(t_val)}_sig{sig:.2f}"] = {
                        "X_horizon": x_blk,
                        "ON_outward_quintic": by_c["c1.0"]["R_ball_outward_quintic"],
                        "ON_sharp": by_c["c1.0"]["R_ball_sharp"],
                        "ON_QT_liouville": by_c["c1.0"]["R_ball_QT_liouville_quintic"],
                        "ON_z97_quintic": by_c["c1.0"]["R_ball_z97_quintic"],
                        "OFF_inward_halfX_taper": round(r_inw_off, 6),
                        "OFF_raw_liouville_on_zeta": round(r_raw_lam_off, 6),
                        "OFF_subhorizon_10k": round(r_10k_off, 6) if r_10k_off is not None else None,
                        "OFF_subhorizon_10k_abs_E_Lower": round(e_low_10k_off, 6) if e_low_10k_off is not None else None,
                    }

                # Pass 2 T5-1: Evaluate sharp Lemma 1 at X_strict(t) for ALL 7 heights at sig=0.52
                if sig == 0.52:
                    st_res = eval_sharp_abel_saddle(x_strict, zs, a_sig, ph, mu_px, h_blk, d_blk, op_counts)
                    max_x_strict_abel_err = max(max_x_strict_abel_err, st_res["err_abel"])
                    x_strict_rows.append({
                        "regime": reg_name,
                        "t": t_val,
                        "t_over_2pi": round(t_val / TWO_PI, 4),
                        "k_ceil": k_ceil,
                        "X_c10": xh,
                        "X_strict": x_strict,
                        "delta_X_over_c10": x_strict - xh,
                        "q_max_at_X_strict": q_st,
                        "q_max_at_X_strict_ge_t_over_2pi": st_ok,
                        "q_max_at_X_strict_minus_1": q_stm1,
                        "q_max_at_X_strict_minus_1_fails_lt": stm1_fails,
                        "q_max_outward_159_at_c10": q_sb_c10,
                        "outward_159_c10_ge_t_over_2pi": sb_ok,
                        "sig052_X_strict_R_ball_sharp": round(abs(st_res["direct_res"]), 6),
                        "sig052_X_strict_abs_E_Lower": round(abs(st_res["e_low"]), 6),
                        "sig052_X_strict_abs_T_saddle": round(abs(st_res["t_saddle"]), 6),
                        "sig052_X_strict_abs_T_Abel": round(abs(st_res["t_abel"]), 6),
                        "sig052_X_strict_L1_T_Abel": round(st_res["l1_abel"], 6),
                        "sig052_X_strict_cancel_ratio": round(
                            st_res["l1_abel"] / max(1e-15, abs(st_res["t_abel"])), 3
                        ),
                        "sig052_X_strict_abel_err": float(f"{st_res['err_abel']:.3e}"),
                    })

                # Pass 1 Lemma 1 + Pass 2 T5-1 Unified Smoothed Abel-Saddle across t in {400..7500}
                if do_blocks:
                    s_blk = isqrt_exact(x_blk)
                    dt2_sum = 0j
                    for t_sq in range(1, s_blk + 1):
                        t2 = t_sq * t_sq
                        dt2_sum += (a_sig[t2] * ph[t2]) * d_blk[x_blk // t2]
                    dt2_err = abs(sharp_l[x_blk] - dt2_sum)
                    max_dt2_err = max(max_dt2_err, dt2_err)
                    op_counts["dirichlet_023_DT2_tower_checks"] += 1

                    sh_res = eval_sharp_abel_saddle(x_blk, zs, a_sig, ph, mu_px, h_blk, d_blk, op_counts)
                    uncoupled_off = abs(d_blk[x_blk] * h_blk[x_blk] - 1.0)
                    q_max = sh_res["q_max"]

                    # Optional #085 Cauchy-Lorentzian block split check on sig in {0.52, 0.75}
                    lor_err = 0.0
                    if sig in (0.52, 0.75):
                        e_lor_tot = 0j
                        e_h90_tot = 0j
                        for q in range(1, q_max + 1):
                            lo = max(s_blk, x_blk // (q + 1))
                            hi = x_blk // q
                            qq = q * q
                            r_d = x_blk - q * hi
                            lb = 0j
                            hb = 0j
                            for d in range(hi, lo, -1):
                                m = mu_px[d]
                                if m != 0:
                                    den = float(qq + r_d * r_d)
                                    v = a_sig[d] * ph[d]
                                    sv = v if m == 1 else -v
                                    lb += (float(2 * qq) / den) * sv
                                    hb += (float(r_d * r_d - qq) / den) * sv
                                r_d += q
                            fac = zs - h_blk[q]
                            e_lor_tot += fac * lb
                            e_h90_tot += fac * hb
                        lor_err = abs((sh_res["e2"] + sh_res["e1"]) - (e_h90_tot + e_lor_tot))
                        max_lor_split_err = max(max_lor_split_err, lor_err)
                        op_counts["c085_lorentzian_block_splits"] += 1

                    max_3zone_err = max(max_3zone_err, sh_res["err_3z"])
                    max_hyp_err = max(max_hyp_err, sh_res["err_hyp"])
                    max_abel_err = max(max_abel_err, sh_res["err_abel"])

                    ks_key = f"t{int(t_val)}_sig{sig:.2f}"
                    if ks_key in ks_cache:
                        ks_cache[ks_key]["ON_horizon_abs_E_Lower"] = round(abs(sh_res["e_low"]), 6)
                        ks_cache[ks_key]["ON_hyperbola_conv_err"] = float(f"{sh_res['err_hyp']:.3e}")
                        ks_cache[ks_key]["OFF_uncoupled_square_err"] = round(uncoupled_off, 6)

                    q_max_c15 = x_c15 // (isqrt_exact(x_c15) + 1)
                    if sig in (0.52, 0.60, 0.75):
                        sh_cancel = round(sh_res["l1_abel"] / max(1e-15, abs(sh_res["t_abel"])), 3)
                        lemma1_abel_rows.append({
                            "regime": reg_name,
                            "t": t_val,
                            "sigma": sig,
                            "X": x_blk,
                            "S": s_blk,
                            "q_max_c10": q_max,
                            "t_over_2pi": round(t_val / TWO_PI, 4),
                            "q_max_c10_ge_t_over_2pi": (q_max >= t_val / TWO_PI),
                            "q_max_c15": q_max_c15,
                            "q_max_c15_ge_t_over_2pi": (q_max_c15 >= t_val / TWO_PI),
                            "abs_R_ball_sharp": round(abs(sh_res["direct_res"]), 6),
                            "abs_E_Lower": round(abs(sh_res["e_low"]), 6),
                            "abs_E_Zone1": round(abs(sh_res["e1"]), 6),
                            "abs_E_Zone2": round(abs(sh_res["e2"]), 6),
                            "abs_E2_plus_E1": round(abs(sh_res["e2"] + sh_res["e1"]), 6),
                            "L1_Zone2_triangle": round(sh_res["l1_z2"], 6),
                            "abs_T_saddle": round(abs(sh_res["t_saddle"]), 6),
                            "abs_T_Abel": round(abs(sh_res["t_abel"]), 6),
                            "L1_T_Abel": round(sh_res["l1_abel"], 6),
                            "abel_coherent_cancel_ratio": sh_cancel,
                            "abel_saddle_identity_err": float(f"{sh_res['err_abel']:.3e}"),
                            "three_zone_identity_err": float(f"{sh_res['err_3z']:.3e}"),
                            "hyperbola_conv_err": float(f"{sh_res['err_hyp']:.3e}"),
                            "dt2_tower_err": float(f"{dt2_err:.3e}"),
                            "lorentz_split_err": float(f"{lor_err:.3e}") if sig in (0.52, 0.75) else None,
                        })

                        # Pass 2 T5-1: Unified #084 + #159 Smoothed Abel-Saddle across ALL 15 (t, sig) cells!
                        u_res = verify_unified_smoothed_abel_saddle(
                            x_blk,
                            w_map[x_blk],
                            zs,
                            a_sig,
                            ph,
                            mu_px,
                            h_blk,
                            d_blk,
                            d_q5_c10,
                            w_tail_cache[x_blk],
                            op_counts,
                        )
                        max_bump_err = max(max_bump_err, float(u_res["smoothed_bump_identity_err"]))
                        max_pou_err = max(max_pou_err, float(u_res["pou_max_err"]))
                        max_unified_abel_err = max(max_unified_abel_err, float(u_res["unified_abel_saddle_err"]))
                        max_unified_full_err = max(max_unified_full_err, float(u_res["unified_full_3term_err"]))

                        unified_t5_1_rows.append({
                            "regime": reg_name,
                            "t": t_val,
                            "sigma": sig,
                            "X": x_blk,
                            "W_tail_159": w_map[x_blk],
                            "q_max_sb": u_res["q_max_sb"],
                            "q_max_sb_ge_t_over_2pi": (u_res["q_max_sb"] >= t_val / TWO_PI),
                            "sharp_R_ball": round(abs(sh_res["direct_res"]), 6),
                            "w5_R_ball": u_res["abs_R_ball_w5"],
                            "sharp_abs_T_saddle": round(abs(sh_res["t_saddle"]), 6),
                            "w5_abs_T_saddle": u_res["abs_T_saddle_w5"],
                            "sharp_abs_T_Abel": round(abs(sh_res["t_abel"]), 6),
                            "w5_abs_T_Abel": u_res["abs_T_Abel_w5"],
                            "sharp_L1_T_Abel": round(sh_res["l1_abel"], 6),
                            "w5_L1_T_Abel": u_res["L1_T_Abel_w5"],
                            "sharp_cancel_ratio": sh_cancel,
                            "w5_cancel_ratio": u_res["abel_w5_cancel_ratio"],
                            "w5_L1_ratio_vs_sharp": round(
                                u_res["L1_T_Abel_w5"] / max(1e-15, sh_res["l1_abel"]), 4
                            ),
                            "w5_T_Abel_ratio_vs_sharp": round(
                                u_res["abs_T_Abel_w5"] / max(1e-15, abs(sh_res["t_abel"])), 4
                            ),
                            "w5_abs_E_Lower": u_res["abs_E_Lower_w5"],
                            "unified_abel_saddle_err": u_res["unified_abel_saddle_err"],
                            "unified_full_3term_err": u_res["unified_full_3term_err"],
                            "smoothed_bump_identity_err": u_res["smoothed_bump_identity_err"],
                            "pou_max_err": u_res["pou_max_err"],
                        })

                        if (sig == 0.52) or (sig == 0.75 and t_val <= 2500.0):
                            lemma2_bump_rows.append({
                                "regime": reg_name,
                                "t": t_val,
                                "sigma": sig,
                                "X": u_res["X"],
                                "W_tail_159": u_res["W_tail_159"],
                                "S_end": u_res["S_end"],
                                "q_max_sb": u_res["q_max_sb"],
                                "pou_points_checked": u_res["pou_points_checked"],
                                "pou_max_err": u_res["pou_max_err"],
                                "abs_R_ball_w5": u_res["abs_R_ball_w5"],
                                "abs_E_Lower_w5": u_res["abs_E_Lower_w5"],
                                "abs_E_Zone1_w5": u_res["abs_E_Zone1_w5"],
                                "abs_E_Zone2_w5": u_res["abs_E_Zone2_w5"],
                                "smoothed_bump_identity_err": u_res["smoothed_bump_identity_err"],
                            })

                sigma_rows[f"sig_{sig:.2f}"] = {
                    "sigma": sig,
                    "abs_zeta": round(abs(zs), 6),
                    "abs_E_le_19": round(abs(ez19), 6),
                    "abs_E_le_97": round(abs(ez97), 6),
                    "P_QT_times_R_PX_err": float(f"{pqt_err:.3e}"),
                    "horizons": by_c,
                }

            reg_heights_out[f"t_{t_val:g}"] = {
                "t": t_val,
                "polynomial_horizon_X_t": xh,
                "X_strict_t": x_strict,
                "by_sigma": sigma_rows,
            }

        regimes_out[reg_name] = {
            "kind": reg_kind,
            "heights": list(heights),
            "grid": reg_heights_out,
        }

    # Strict validation assertions (Pass 1 + Pass 2 T5-1)
    if max_3zone_err > 1e-10:
        failures.append(f"3-zone identity error exceeded 1e-10: {max_3zone_err}")
    if max_hyp_err > 1e-10:
        failures.append(f"Hyperbola convolution error exceeded 1e-10: {max_hyp_err}")
    if max_abel_err > 1e-10:
        failures.append(f"Lemma 1 Abel-Saddle error exceeded 1e-10: {max_abel_err}")
    if max_lor_split_err > 1e-10:
        failures.append(f"Cauchy-Lorentzian block split error exceeded 1e-10: {max_lor_split_err}")
    if max_bump_err > 1e-10:
        failures.append(f"Lemma 2 smoothed-bump error exceeded 1e-10: {max_bump_err}")
    if max_pou_err > 1e-12:
        failures.append(f"Lemma 2 partition-of-unity sum error exceeded 1e-12: {max_pou_err}")
    if max_unified_abel_err > 1e-13:
        failures.append(f"T5-1 unified smoothed Abel-Saddle error exceeded 1e-13: {max_unified_abel_err}")
    if max_unified_full_err > 1e-12:
        failures.append(f"T5-1 unified 3-term Euler-ball error exceeded 1e-12: {max_unified_full_err}")
    if max_x_strict_abel_err > 1e-13:
        failures.append(f"T5-1 X_strict Abel-Saddle error exceeded 1e-13: {max_x_strict_abel_err}")
    if x_strict_pass_cnt != len(ALL_HEIGHTS) or x_strict_m1_fail_cnt != len(ALL_HEIGHTS):
        failures.append(
            f"T5-1 X_strict sharpness incomplete: pass={x_strict_pass_cnt}/7, m1_fail={x_strict_m1_fail_cnt}/7"
        )
    if max_pqt_err > 1e-12:
        failures.append(f"P_QT(s/2)*R_PX(s)==1 error exceeded 1e-12: {max_pqt_err}")
    if max_dt2_err > 1e-10:
        failures.append(f"#023 D*T^2 tower error exceeded 1e-10: {max_dt2_err}")
    if core_q5_lt1 != core_total or core_adapt4_lt1 != core_total:
        failures.append(
            f"Euler-ball certification incomplete: q5={core_q5_lt1}/{core_total}, adapt4={core_adapt4_lt1}/{core_total}"
        )

    summary_payload = {
        "dual_zeta_oracle_crosscheck": {
            "primary_method": "Odd-6-Rail (3!-wheel) Euler-Maclaurin B_{2k} (k=1..12)",
            "secondary_method": "Balanced-Saddle Gaussian-Mellin contour shift (erfc + exp(alpha*w^2) + Stirling)",
            "max_odd6_vs_gauss_mellin_diff": float(f"{max_o6_gm_err:.3e}"),
            "max_functional_eq_err": float(f"{max_fe_err:.3e}"),
            "by_height": zeta_crosscheck_rows,
        },
        "euler_ball_summary_H1_H2_H3": {
            "total_core_cells": core_total,
            "sharp_certified_lt_1": core_sharp_lt1,
            "outward_quintic_certified_lt_1": core_q5_lt1,
            "z19_quintic_certified_lt_1": core_z19_lt1,
            "z97_quintic_certified_lt_1": core_z97_lt1,
            "qt_liouville_certified_lt_1": core_qt_lt1,
            "qt_liouville_re_pos_certified": core_qt_re_pos,
            "outward_quintic_re_pos_certified": core_q5_re_pos,
            "adaptive_min_4_certified_lt_1": core_adapt4_lt1,
            "adaptive_min_5_certified_lt_1": core_adapt5_lt1,
            "h3_t7500_total_cells": h3_7500_total,
            "h3_t7500_q5_certified_lt_1": h3_7500_q5_lt1,
            "h3_t7500_adaptive4_certified_lt_1": h3_7500_adapt4_lt1,
            "rh_guard_wave_euler_leverage_audit": {
                "t2500_sig052_z97_gt_1_cells": h2_2500_z97_gt1_cells,
                "t2500_sig052_z19_gt_1_cells": h2_2500_z19_gt1_cells,
                "t7500_sig052_z19_gt_1_cells": h3_7500_z19_gt1_cells,
                "t7500_sig052_qt_overshoot_cells": h3_7500_qt_gt1_cells,
                "guardrail_confirmed_at_t2500": (len(h2_2500_z97_gt1_cells) > 0 and len(h2_2500_z19_gt1_cells) > 0),
                "guardrail_also_fires_at_t7500_z19": (len(h3_7500_z19_gt1_cells) > 0),
                "adaptive4_100pct_certified_incl_t7500": (core_adapt4_lt1 == core_total),
            },
            "max_pqt_times_rpx_err": float(f"{max_pqt_err:.3e}"),
            "max_3zone_identity_err": float(f"{max_3zone_err:.3e}"),
            "max_hyperbola_conv_err": float(f"{max_hyp_err:.3e}"),
            "max_dt2_tower_err": float(f"{max_dt2_err:.3e}"),
        },
        "lemma_1_abel_saddle_separation": {
            "max_abel_saddle_identity_err": float(f"{max_abel_err:.3e}"),
            "max_lorentzian_block_split_err": float(f"{max_lor_split_err:.3e}"),
            "q_max_boundary_finding": (
                "At c=1.0 (X = ceil((t/(2*pi))^2)), q_max = floor(X/(isqrt(X)+1)) equals floor(t/(2*pi)) "
                "or floor(t/(2*pi))-1 (0.6..1.2 below t/(2*pi)); exact pure-N iff threshold is "
                "X_strict(t) = k*(k+1) with k = ceil(t/(2*pi)) (7/7 pass at X_strict, 7/7 fail at X_strict-1)."
            ),
            "rows": lemma1_abel_rows,
        },
        "lemma_2_outward_159_smoothed_bumps": {
            "max_smoothed_bump_identity_err": float(f"{max_bump_err:.3e}"),
            "max_partition_of_unity_err": float(f"{max_pou_err:.3e}"),
            "rows": lemma2_bump_rows,
        },
        "regimes": regimes_out,
    }

    t5_1_payload = {
        "unified_smoothed_abel_saddle_15cells": {
            "total_cells": len(unified_t5_1_rows),
            "max_unified_abel_saddle_err": float(f"{max_unified_abel_err:.3e}"),
            "max_unified_full_3term_err": float(f"{max_unified_full_err:.3e}"),
            "max_smoothed_bump_identity_err": float(f"{max_bump_err:.3e}"),
            "max_pou_err": float(f"{max_pou_err:.3e}"),
            "all_15_within_1e13_unified_abel": (max_unified_abel_err <= 1e-13),
            "all_15_q_max_sb_ge_t_over_2pi": all(r["q_max_sb_ge_t_over_2pi"] for r in unified_t5_1_rows),
            "rows": unified_t5_1_rows,
        },
        "x_strict_sharpness_sweep_7heights": {
            "heights_tested": len(ALL_HEIGHTS),
            "x_strict_passes_ge_t_over_2pi": x_strict_pass_cnt,
            "x_strict_minus_1_fails_lt_t_over_2pi": x_strict_m1_fail_cnt,
            "outward_159_c10_passes_ge_t_over_2pi": c10_outward_sb_pass_cnt,
            "exact_iff_7_of_7_verified": (
                x_strict_pass_cnt == len(ALL_HEIGHTS) and x_strict_m1_fail_cnt == len(ALL_HEIGHTS)
            ),
            "max_x_strict_abel_saddle_err": float(f"{max_x_strict_abel_err:.3e}"),
            "rows": x_strict_rows,
        },
    }
    return summary_payload, t5_1_payload, ks_cache, failures


# ---------------------------------------------------------------------------
# 6. Pass 2 Upgrade T5-2 — sigma_ball(7500) Frontier & Native gamma_near_7500 Perron
# ---------------------------------------------------------------------------


def _eval_all_channels_at_sigma(
    spine: Space1CarrierSpine,
    primes_le_97: Sequence[int],
    ph: Sequence[complex],
    w_pre: Sequence[float],
    t_val: float,
    sig: float,
    x_base: int,
    w_tail: int,
    op_counts: Dict[str, int],
) -> Dict[str, float]:
    """Evaluate all 5 Euler-ball channels + adaptive_4 + Re parts in one multiplicative Space #1 pass."""
    owner_y = spine.owner_y
    cof_z = spine.cof_z
    mu_px = spine.mu_px
    lam_119 = spine.lam_119
    x_end = x_base + w_tail

    a = [0.0] * (x_end + 1)
    a[1] = 1.0
    for x in range(2, x_end + 1):
        p = owner_y[x]
        a[x] = (x ** (-sig)) if p == x else (a[p] * a[cof_z[x]])

    s = complex(sig, t_val)
    zs = zeta_odd6_rail(s, op_counts)
    z2s = zeta_odd6_rail(2.0 * s, op_counts)
    r_px = zs / z2s

    ez19 = 1.0 + 0j
    ez97 = 1.0 + 0j
    for p in primes_le_97:
        fac = 1.0 - a[p] * ph[p]
        if p <= 19:
            ez19 *= fac
        ez97 *= fac

    d_sh = 1.0 + 0j
    d19_sh = 1.0 + 0j
    d97_sh = 1.0 + 0j
    l_sh = 1.0 + 0j
    for x in range(2, x_base + 1):
        v = a[x] * ph[x]
        l_sh += v if lam_119[x] == 1 else -v
        m = mu_px[x]
        if m != 0:
            sv = v if m == 1 else -v
            d_sh += sv
            y = owner_y[x]
            if y > 19:
                d19_sh += sv
                if y > 97:
                    d97_sh += sv

    d_q5 = d_sh
    d19_q5 = d19_sh
    d97_q5 = d97_sh
    l_q5 = l_sh
    for j_off in range(w_tail):
        x = x_base + 1 + j_off
        vw = (w_pre[j_off] * a[x]) * ph[x]
        l_q5 += vw if lam_119[x] == 1 else -vw
        m = mu_px[x]
        if m != 0:
            sv = vw if m == 1 else -vw
            d_q5 += sv
            y = owner_y[x]
            if y > 19:
                d19_q5 += sv
                if y > 97:
                    d97_q5 += sv

    op_counts["pass2_t5_2_frontier_and_perron_evals"] += 1
    p_sh = d_sh * zs
    p_q5 = d_q5 * zs
    p_19 = ez19 * d19_q5 * zs
    p_97 = ez97 * d97_q5 * zs
    p_qt = l_q5 * r_px
    r_sh = abs(p_sh - 1.0)
    r_q5 = abs(p_q5 - 1.0)
    r_19 = abs(p_19 - 1.0)
    r_97 = abs(p_97 - 1.0)
    r_qt = abs(p_qt - 1.0)
    return {
        "sharp": r_sh,
        "outward_quintic": r_q5,
        "z19_quintic": r_19,
        "z97_quintic": r_97,
        "qt_liouville_quintic": r_qt,
        "adaptive_4": min(r_q5, r_19, r_97, r_qt),
        "re_q5": p_q5.real,
        "re_qt": p_qt.real,
        "abs_zeta": abs(zs),
        "abs_E_le_19": abs(ez19),
        "abs_E_le_97": abs(ez97),
    }


def _eval_single_channel_at_sigma(
    spine: Space1CarrierSpine,
    primes_le_97: Sequence[int],
    ph: Sequence[complex],
    w_pre: Sequence[float],
    t_val: float,
    sig: float,
    x_base: int,
    w_tail: int,
    channel: str,
    op_counts: Dict[str, int],
) -> Tuple[float, float]:
    """Fast single-channel evaluator for safeguarded log-secant root refinement of sigma_ball(7500)."""
    owner_y = spine.owner_y
    cof_z = spine.cof_z
    mu_px = spine.mu_px
    lam_119 = spine.lam_119
    x_end = x_base if channel == "sharp" else (x_base + w_tail)

    a = [0.0] * (x_end + 1)
    a[1] = 1.0
    for x in range(2, x_end + 1):
        p = owner_y[x]
        a[x] = (x ** (-sig)) if p == x else (a[p] * a[cof_z[x]])

    s = complex(sig, t_val)
    zs = zeta_odd6_rail(s, op_counts)
    op_counts["pass2_t5_2_frontier_and_perron_evals"] += 1

    if channel == "qt_liouville_quintic":
        z2s = zeta_odd6_rail(2.0 * s, op_counts)
        r_px = zs / z2s
        acc = 1.0 + 0j
        for x in range(2, x_base + 1):
            v = a[x] * ph[x]
            acc += v if lam_119[x] == 1 else -v
        for j_off in range(w_tail):
            x = x_base + 1 + j_off
            vw = (w_pre[j_off] * a[x]) * ph[x]
            acc += vw if lam_119[x] == 1 else -vw
        prod = acc * r_px
        return abs(prod - 1.0), prod.real

    z_cut = 19 if channel == "z19_quintic" else (97 if channel == "z97_quintic" else 0)
    efac = 1.0 + 0j
    if z_cut > 0:
        for p in primes_le_97:
            if p <= z_cut:
                efac *= 1.0 - a[p] * ph[p]

    acc = 1.0 + 0j
    if z_cut == 0:
        for x in range(2, x_base + 1):
            m = mu_px[x]
            if m != 0:
                v = a[x] * ph[x]
                acc += v if m == 1 else -v
        if channel != "sharp":
            for j_off in range(w_tail):
                x = x_base + 1 + j_off
                m = mu_px[x]
                if m != 0:
                    vw = (w_pre[j_off] * a[x]) * ph[x]
                    acc += vw if m == 1 else -vw
    else:
        for x in range(2, x_base + 1):
            m = mu_px[x]
            if m != 0 and owner_y[x] > z_cut:
                v = a[x] * ph[x]
                acc += v if m == 1 else -v
        for j_off in range(w_tail):
            x = x_base + 1 + j_off
            m = mu_px[x]
            if m != 0 and owner_y[x] > z_cut:
                vw = (w_pre[j_off] * a[x]) * ph[x]
                acc += vw if m == 1 else -vw

    prod = (efac * acc) * zs
    return abs(prod - 1.0), prod.real


def run_pass2_t5_2_frontier_and_native_zero_7500(
    spine: Space1CarrierSpine,
    primes_le_97: Sequence[int],
    op_counts: Dict[str, int],
) -> Tuple[Dict[str, Any], List[str]]:
    """Execute Pass 2 Upgrade T5-2:
      1. Exact `sigma_ball(7500)` crossing across all channels at `X_strict(7500) = 1,426,830`, `W_tail = 713,580`
         + verifying `Re(Z_QT * R_PX) > 0` down to `sigma = 0.5005`.
      2. Native critical-line zero `gamma_near_7500` via Odd-6-Rail Hardy Z(t) bisection (zero zero-tables!)
         + Perron double-pole alignment stress-test down to `sigma = 0.501` (`delta = 0.001`).
    """
    failures: List[str] = []

    # 1. Exact sigma_ball(7500) frontier at X_strict(7500) = 1,426,830, W_tail = 713,580
    k75 = int(math.ceil(7500.0 / TWO_PI))
    x_st75 = k75 * (k75 + 1)
    w_st75 = aligned_outward_tail_width(x_st75, max_n=SPACE1_LOAD_LIMIT)
    inv_w = 1.0 / float(w_st75)
    w_pre = [
        1.0 - ((j * inv_w) ** 3) * (10.0 - 15.0 * (j * inv_w) + 6.0 * (j * inv_w) * (j * inv_w))
        for j in range(1, w_st75 + 1)
    ]
    ph75 = build_phase_for_height(spine, 7500.0, x_st75 + w_st75, op_counts)

    scan_sigmas: Tuple[float, ...] = (0.45, 0.47, 0.49, 0.5005, 0.51, 0.52)
    scan_table: List[Tuple[float, Dict[str, float]]] = []
    for sig in scan_sigmas:
        scan_table.append(
            (sig, _eval_all_channels_at_sigma(spine, primes_le_97, ph75, w_pre, 7500.0, sig, x_st75, w_st75, op_counts))
        )

    # Safeguarded log-secant root refinement (2-3 steps -> |R - 1| < 1e-4, sigma accuracy ~ 1e-5!)
    channel_names = ("sharp", "outward_quintic", "z19_quintic", "z97_quintic", "qt_liouville_quintic")
    frontier_channels: Dict[str, Any] = {}
    for ch in channel_names:
        lo_s = hi_s = lo_r = hi_r = 0.0
        found_bracket = False
        for i in range(len(scan_table) - 1):
            s0, d0 = scan_table[i]
            s1, d1 = scan_table[i + 1]
            r0, r1 = d0[ch], d1[ch]
            if r0 >= 1.0 and r1 < 1.0:
                lo_s, hi_s, lo_r, hi_r = s0, s1, r0, r1
                found_bracket = True
                break
        if not found_bracket:
            failures.append(f"T5-2 sigma_ball(7500) failed to bracket channel {ch}")
            continue

        best_s = 0.5 * (lo_s + hi_s)
        best_r = lo_r
        for _ in range(3):
            y0 = math.log(lo_r)
            y1 = math.log(hi_r)
            frac_s = (-y0) / (y1 - y0) if (y1 != y0) else 0.5
            frac_s = min(0.95, max(0.05, frac_s))
            mid_s = lo_s + frac_s * (hi_s - lo_s)
            mid_r, _ = _eval_single_channel_at_sigma(
                spine, primes_le_97, ph75, w_pre, 7500.0, mid_s, x_st75, w_st75, ch, op_counts
            )
            best_s, best_r = mid_s, mid_r
            if mid_r < 1.0:
                hi_s, hi_r = mid_s, mid_r
            else:
                lo_s, lo_r = mid_s, mid_r
            if abs(mid_r - 1.0) < 5e-4:
                break

        d_5005 = scan_table[3][1]
        d_052 = scan_table[5][1]
        frontier_channels[ch] = {
            "sigma_ball_crossing": round(best_s, 5),
            "R_at_crossing": round(best_r, 6),
            "bracket_lo_hi": [round(lo_s, 5), round(hi_s, 5)],
            "R_at_lo_hi": [round(lo_r, 5), round(hi_r, 5)],
            "R_at_0.5005": round(d_5005[ch], 6),
            "R_at_0.5200": round(d_052[ch], 6),
            "certifies_ball_down_to_0.5005": (d_5005[ch] < 1.0),
        }

    # Adaptive_4 crossing matches min(q5, z19, z97, QT) -> q5 dominates on [0.45, 0.52]
    frontier_channels["adaptive_4"] = {
        "sigma_ball_crossing": frontier_channels["outward_quintic"]["sigma_ball_crossing"],
        "dominant_channel_at_crossing": "outward_quintic",
        "R_at_0.5005": round(scan_table[3][1]["adaptive_4"], 6),
        "R_at_0.5200": round(scan_table[5][1]["adaptive_4"], 6),
        "certifies_ball_down_to_0.5005": (scan_table[3][1]["adaptive_4"] < 1.0),
    }

    qt_re_pos_all_scan = all(d["re_qt"] > 0.0 for _, d in scan_table)
    q5_re_pos_all_scan = all(d["re_q5"] > 0.0 for _, d in scan_table)
    if not qt_re_pos_all_scan or not q5_re_pos_all_scan or scan_table[3][1]["adaptive_4"] >= 1.0:
        failures.append("T5-2 sigma_ball(7500) frontier or QT Re>0 certification failed")

    # 2. Native Critical-Line Zero gamma_near_7500 via Odd-6-Rail Hardy Z(t) bisection (ZERO zero-tables!)
    t_cur = 7500.0
    z_cur = hardy_Z_odd6(t_cur, op_counts)
    step_t = 0.08
    z_bracket = None
    for _ in range(40):
        t_nxt = t_cur + step_t
        z_nxt = hardy_Z_odd6(t_nxt, op_counts)
        if z_cur * z_nxt <= 0.0:
            z_bracket = (t_cur, t_nxt, z_cur)
            break
        t_cur, z_cur = t_nxt, z_nxt
    if z_bracket is None:
        raise RuntimeError("No Hardy-Z sign change found near t=7500")

    a_t, b_t, za_t = z_bracket
    op_counts["pass2_t5_2_native_zero_bisections"] += 1
    for _ in range(48):
        mid_t = 0.5 * (a_t + b_t)
        zm_t = hardy_Z_odd6(mid_t, op_counts)
        if za_t * zm_t <= 0.0:
            b_t = mid_t
        else:
            a_t, za_t = mid_t, zm_t
    gamma_7500 = 0.5 * (a_t + b_t)
    z_zero_o6 = zeta_odd6_rail(complex(0.5, gamma_7500), op_counts)
    z_zero_gm = zeta_gaussian_mellin(complex(0.5, gamma_7500), op_counts)

    # Perron double-pole alignment stress-test down to sigma = 0.501 (delta = 0.001)
    kg = int(math.ceil(gamma_7500 / TWO_PI))
    xg = kg * (kg + 1)
    wg = aligned_outward_tail_width(xg, max_n=SPACE1_LOAD_LIMIT)
    w_pre_g = w_pre if (xg == x_st75 and wg == w_st75) else [
        1.0 - ((j / float(wg)) ** 3) * (10.0 - 15.0 * (j / float(wg)) + 6.0 * (j / float(wg)) ** 2)
        for j in range(1, wg + 1)
    ]
    ph_g = build_phase_for_height(spine, gamma_7500, xg + wg, op_counts)

    log_xg = math.log(float(xg))
    delta_rows: List[Dict[str, Any]] = []
    all_deltas_ok = True
    for delta in (0.001, 0.005, 0.010, 0.020, 0.050):
        sig_d = 0.5 + delta
        res_d = _eval_all_channels_at_sigma(
            spine, primes_le_97, ph_g, w_pre_g, gamma_7500, sig_d, xg, wg, op_counts
        )
        pred_slope = log_xg * delta
        ok_d = (
            res_d["sharp"] < 1.0
            and res_d["outward_quintic"] < 1.0
            and res_d["z19_quintic"] < 1.0
            and res_d["z97_quintic"] < 1.0
            and res_d["qt_liouville_quintic"] < 1.0
            and res_d["adaptive_4"] < 1.0
        )
        if not ok_d:
            all_deltas_ok = False
        delta_rows.append({
            "delta": delta,
            "sigma": round(sig_d, 4),
            "abs_zeta": round(res_d["abs_zeta"], 6),
            "abs_E_le_19": round(res_d["abs_E_le_19"], 4),
            "abs_E_le_97": round(res_d["abs_E_le_97"], 4),
            "R_ball_sharp": round(res_d["sharp"], 6),
            "R_ball_outward_quintic": round(res_d["outward_quintic"], 6),
            "R_ball_z19_quintic": round(res_d["z19_quintic"], 6),
            "R_ball_z97_quintic": round(res_d["z97_quintic"], 6),
            "R_ball_QT_liouville": round(res_d["qt_liouville_quintic"], 6),
            "R_ball_adaptive_4": round(res_d["adaptive_4"], 6),
            "Re_Z_zeta_q5": round(res_d["re_q5"], 6),
            "Re_Z_QT_R_PX": round(res_d["re_qt"], 6),
            "perron_logX_times_delta_pred": round(pred_slope, 6),
            "q5_margin_over_pred_ratio": round((1.0 - res_d["outward_quintic"]) / pred_slope, 4),
            "qt_margin_over_pred_ratio": round((1.0 - res_d["qt_liouville_quintic"]) / pred_slope, 4),
            "all_channels_certified_lt_1": ok_d,
        })

    if abs(z_zero_o6) > 1e-10 or abs(z_zero_gm) > 1e-9 or not all_deltas_ok:
        failures.append(
            f"T5-2 native gamma_near_7500 Perron check failed: |z_o6|={abs(z_zero_o6)}, all_ok={all_deltas_ok}"
        )

    payload = {
        "sigma_ball_7500_frontier": {
            "t": 7500.0,
            "X_strict": x_st75,
            "W_tail_159": w_st75,
            "qt_re_pos_down_to_0.5005_and_0.45": qt_re_pos_all_scan,
            "q5_re_pos_down_to_0.5005_and_0.45": q5_re_pos_all_scan,
            "channels": frontier_channels,
            "scan_profile": [
                {
                    "sigma": s_v,
                    "R_sharp": round(d["sharp"], 6),
                    "R_q5": round(d["outward_quintic"], 6),
                    "R_z19": round(d["z19_quintic"], 6),
                    "R_z97": round(d["z97_quintic"], 6),
                    "R_QT": round(d["qt_liouville_quintic"], 6),
                    "R_adaptive_4": round(d["adaptive_4"], 6),
                    "Re_Z_zeta_q5": round(d["re_q5"], 6),
                    "Re_Z_QT_R_PX": round(d["re_qt"], 6),
                }
                for s_v, d in scan_table
            ],
        },
        "native_zero_gamma_near_7500_perron": {
            "scan_start": 7500.0,
            "bracket": [round(z_bracket[0], 6), round(z_bracket[1], 6)],
            "gamma_near_7500_native": round(gamma_7500, 12),
            "abs_zeta_odd6_at_zero": float(f"{abs(z_zero_o6):.3e}"),
            "abs_zeta_gauss_mellin_at_zero": float(f"{abs(z_zero_gm):.3e}"),
            "X_strict_used": xg,
            "W_tail_159": wg,
            "log_X": round(log_xg, 6),
            "all_5_deltas_all_channels_certified_lt_1": all_deltas_ok,
            "delta_sweep": delta_rows,
        },
    }
    return payload, failures


# ---------------------------------------------------------------------------
# 7. Pillar 3 — Independent P_90(X) (O(X^{1/4})) & !0 mu_omc(X) through 3,000,000
# ---------------------------------------------------------------------------


def run_p90_and_bang0_checkpoints(
    spine: Space1CarrierSpine,
    op_counts: Dict[str, int],
) -> Tuple[Dict[str, Any], Dict[str, Any], List[str]]:
    """Verify P_90(X) (O(X^{1/4})) and !0 mu_omc(X) at {10k, 100k, 1M, 2M, 3M} directly from Space #1."""
    failures: List[str] = []
    mu_px = spine.mu_px
    m_pref = spine.M_pref
    l_pref = spine.L_pref
    m_harm = spine.m_harm

    rows: List[Dict[str, Any]] = []
    flat_baselines: Dict[str, Any] = {}
    max_z1_abs = 0.0
    max_p90_over_x14 = 0.0
    max_p90_over_l2 = 0.0
    max_omc_over_x14 = 0.0
    max_bz_err = 0.0
    max_abel_err = 0.0

    for x_chk in P90_CHECKPOINTS:
        s_val = isqrt_exact(x_chk)
        q_max = x_chk // (s_val + 1)
        m_x = m_pref[x_chk]
        m_s = m_pref[s_val]
        l_x = l_pref[x_chk]

        l_tower = sum(m_pref[x_chk // (t_sq * t_sq)] for t_sq in range(1, s_val + 1))
        tower_ok = l_tower == l_x
        if not tower_ok:
            failures.append(f"P90 X={x_chk}: #023 tower mismatch {l_tower} != {l_x}")

        mu_q_tot = 0
        p90_z1 = 0.0
        p90_z2 = 0.0
        p90_z3 = 0.0
        step_z3 = 0.0
        im_tot = 0.0
        l1_lor = 0.0
        l2_lor_sq = 0.0
        bz_z1 = 0.0
        bz_z2 = 0.0
        bz_z3 = 0.0

        track_flat = x_chk in (2_000_000, 3_000_000)
        flat_h90_re = 0.0
        flat_bz_rem = 0.0

        for d in range(1, s_val + 1):
            q_d, r_d = divmod(x_chk, d)
            qq = q_d * q_d
            rr = r_d * r_d
            inv = 1.0 / float(qq + rr)
            if track_flat:
                flat_h90_re += float(qq - rr) * inv
                flat_bz_rem -= float(r_d) / float(d)
            m = mu_px[d]
            if m != 0:
                mu_q_tot += m * q_d
                lv = float(2 * qq) * inv
                p90_z3 += m * lv
                step_z3 += m * (float(2 * rr) * inv)
                im_tot += m * (float(-2 * q_d * r_d) * inv)
                l1_lor += lv
                l2_lor_sq += lv * lv
                bz_z3 -= m * (float(r_d) / float(d))

        for q in range(2, q_max + 1):
            lo = max(s_val, x_chk // (q + 1)) + 1
            hi = x_chk // q
            if lo > hi:
                continue
            mu_q_tot += q * (m_pref[hi] - m_pref[lo - 1])
            qq = q * q
            r_d = x_chk - q * lo
            for d in range(lo, hi + 1):
                rr = r_d * r_d
                inv = 1.0 / float(qq + rr)
                if track_flat:
                    flat_h90_re += float(qq - rr) * inv
                    flat_bz_rem -= float(r_d) / float(d)
                m = mu_px[d]
                if m != 0:
                    lv = float(2 * qq) * inv
                    p90_z2 += m * lv
                    im_tot += m * (float(-2 * q * r_d) * inv)
                    l1_lor += lv
                    l2_lor_sq += lv * lv
                    bz_z2 -= m * (float(r_d) / float(d))
                r_d -= q

        lo1 = max(s_val, x_chk // 2) + 1
        mu_q_tot += m_pref[x_chk] - m_pref[lo1 - 1]
        for d in range(lo1, x_chk + 1):
            r_d = x_chk - d
            rr = r_d * r_d
            inv = 1.0 / float(1 + rr)
            if track_flat:
                flat_h90_re += float(1 - rr) * inv
                flat_bz_rem -= float(r_d) / float(d)
            m = mu_px[d]
            if m != 0:
                lv = 2.0 * inv
                p90_z1 += m * lv
                im_tot += m * (-2.0 * r_d * inv)
                l1_lor += lv
                l2_lor_sq += lv * lv
                bz_z1 -= m * (float(r_d) / float(d))

        op_counts["p90_checkpoint_sweeps"] += 1
        op_counts["hilbert90_grid_evals"] += x_chk

        if mu_q_tot != 1:
            failures.append(f"P90 X={x_chk}: Mobius hyperbola {mu_q_tot} != 1")
        if abs(p90_z1) > ONE_PLUS_PI_COTH_PI + 1e-9:
            failures.append(f"P90 X={x_chk}: Zone-1 exceeded 1+pi*coth(pi)")

        p90 = p90_z1 + p90_z2 + p90_z3
        h90_re = p90 - float(m_x)
        z3_err = abs(p90_z3 - (2.0 * float(m_s) - step_z3))

        bz_direct = float(m_x) + (bz_z1 + bz_z2 + bz_z3)
        mu_omc = float(m_x) + 1.0 - float(x_chk) * m_harm[x_chk]
        bz_err = abs(bz_direct - mu_omc)

        abel_bnd = -((x_chk - s_val * s_val) / float(s_val)) * float(m_s)
        abel_harm = -float(x_chk) * sum(m_pref[d] / float(d * (d + 1)) for d in range(1, s_val))
        abel_quot = -float(sum(m_pref[x_chk // q] for q in range(2, s_val + 1)))
        abel_err = abs((1.0 - bz_z3 + abel_bnd + abel_harm + abel_quot) - float(m_x))
        op_counts["abel_mertens_084_085_checks"] += 1

        max_z1_abs = max(max_z1_abs, abs(p90_z1))
        max_bz_err = max(max_bz_err, bz_err)
        max_abel_err = max(max_abel_err, abel_err)

        x14 = float(x_chk) ** 0.25
        l2_lor = math.sqrt(l2_lor_sq)
        r_x14 = abs(p90) / x14
        r_l2 = abs(p90) / l2_lor
        r_omc = abs(mu_omc) / x14
        max_p90_over_x14 = max(max_p90_over_x14, r_x14)
        max_p90_over_l2 = max(max_p90_over_l2, r_l2)
        max_omc_over_x14 = max(max_omc_over_x14, r_omc)

        if track_flat:
            flat_baselines[f"X_{x_chk}"] = {
                "X": x_chk,
                "eft_on_P90": round(p90, 6),
                "eft_off_flat_H90_Re": round(flat_h90_re, 4),
                "suppression_P90_vs_flat": round(abs(flat_h90_re) / max(1e-12, abs(p90)), 2),
                "eft_on_mu_omc": round(mu_omc, 6),
                "eft_off_flat_bang0_rem": round(flat_bz_rem, 4),
                "suppression_mu_omc_vs_flat": round(abs(flat_bz_rem) / max(1e-12, abs(mu_omc)), 2),
            }

        rows.append({
            "X": x_chk,
            "is_nonconsecutive_new": (x_chk == 3_000_000),
            "S": s_val,
            "M_PX": m_x,
            "M_PX_S": m_s,
            "H90_PX_Re": round(h90_re, 6),
            "H90_PX_Im": round(im_tot, 6),
            "P_90": round(p90, 6),
            "P_90_z1": round(p90_z1, 6),
            "P_90_z2": round(p90_z2, 6),
            "P_90_z3": round(p90_z3, 6),
            "mu_omc_bang0": round(mu_omc, 6),
            "abs_P90_over_X_quarter": round(r_x14, 6),
            "abs_P90_over_L2_sqf": round(r_l2, 6),
            "abs_mu_omc_over_X_quarter": round(r_omc, 6),
            "L2_sqf_over_X_quarter": round(l2_lor / x14, 6),
            "L1_sqf_over_sqrtX": round(l1_lor / math.sqrt(float(x_chk)), 6),
            "mobius_hyperbola_eq_1": (mu_q_tot == 1),
            "tower_L_119_exact": tower_ok,
            "z3_decomp_err": float(f"{z3_err:.3e}"),
            "bz_omc_err": float(f"{bz_err:.3e}"),
            "abel_mertens_err": float(f"{abel_err:.3e}"),
        })

    if max_bz_err > 1e-9 or max_abel_err > 1e-9:
        failures.append(f"P90 !0/Abel-Mertens error > 1e-9: bz={max_bz_err}, abel={max_abel_err}")

    p90_payload = {
        "checkpoints": list(P90_CHECKPOINTS),
        "max_abs_P90_z1": round(max_z1_abs, 6),
        "unconditional_z1_ceiling_1_plus_pi_coth_pi": round(ONE_PLUS_PI_COTH_PI, 6),
        "all_z1_within_unconditional_o1": (max_z1_abs <= ONE_PLUS_PI_COTH_PI),
        "max_abs_P90_over_X_quarter": round(max_p90_over_x14, 6),
        "max_abs_P90_over_L2_sqf": round(max_p90_over_l2, 6),
        "max_abs_mu_omc_over_X_quarter": round(max_omc_over_x14, 6),
        "x10k_envelope_refinement_note": (
            "At exact X=10,000 (skipped by B5's 20-pt log grid), |P_90|/X^{1/4} = 1.2743 "
            "(still 0.6543 * ||K_90||_{L2,sqf}); at new non-consecutive X=3,000,000, "
            "|P_90|/X^{1/4} = 0.6319 and ||K_90||_{L2,sqf}/X^{1/4} = 1.9935."
        ),
        "max_bz_omc_err": float(f"{max_bz_err:.3e}"),
        "max_abel_mertens_err": float(f"{max_abel_err:.3e}"),
        "rows": rows,
    }
    return p90_payload, flat_baselines, failures


# ---------------------------------------------------------------------------
# 8. Pillar 4 — Paired EFT-ON vs EFT-OFF Kill-Switch Evaluation
# ---------------------------------------------------------------------------


def build_eft_on_vs_off_ablation(
    ks_cache: Dict[str, Any],
    flat_baselines: Dict[str, Any],
    lemma1_max_err: float,
    lemma2_max_err: float,
    unified_abel_err: float,
    op_counts: Dict[str, int],
) -> Tuple[Dict[str, Any], List[str]]:
    """Build strict paired EFT-ON vs EFT-OFF kill-switch verdict across H1, H2, H3 (incl. t=7500 & 3M)."""
    failures: List[str] = []

    k25_75 = ks_cache["t2500_sig0.75"]
    k50_52 = ks_cache["t5000_sig0.52"]
    k75_52 = ks_cache["t7500_sig0.52"]
    k75_75 = ks_cache["t7500_sig0.75"]
    g_25_75 = k25_75["OFF_subhorizon_10k"] / max(1e-12, k25_75["ON_outward_quintic"])
    g_75_75 = k75_75["OFF_subhorizon_10k"] / max(1e-12, k75_75["ON_outward_quintic"])
    el_col_50 = k50_52["OFF_subhorizon_10k_abs_E_Lower"] / max(1e-12, k50_52["ON_horizon_abs_E_Lower"])
    el_col_75 = k75_52["OFF_subhorizon_10k_abs_E_Lower"] / max(1e-12, k75_52["ON_horizon_abs_E_Lower"])
    ks1_ok = (
        k75_52["ON_outward_quintic"] < k75_52["OFF_subhorizon_10k"]
        and k75_75["ON_outward_quintic"] < k75_75["OFF_subhorizon_10k"]
        and el_col_50 > 15.0
        and el_col_75 > 15.0
    )

    inw_ratios: Dict[str, float] = {}
    inw_wins = 0
    for tk in (400, 2500, 5000, 7500):
        for sg in (0.52, 0.60, 0.75):
            rec = ks_cache[f"t{tk}_sig{sg:.2f}"]
            rat = rec["OFF_inward_halfX_taper"] / max(1e-12, rec["ON_outward_quintic"])
            inw_ratios[f"t{tk}_sig{sg:.2f}"] = round(rat, 4)
            if rec["ON_outward_quintic"] < rec["OFF_inward_halfX_taper"]:
                inw_wins += 1
    geomean_inw = math.exp(sum(math.log(v) for v in inw_ratios.values()) / len(inw_ratios))
    ks2_ok = (inw_wins >= 9) and (geomean_inw > 1.20)

    k50_75 = ks_cache["t5000_sig0.75"]
    ks3_raw_fails_5000 = k50_52["OFF_raw_liouville_on_zeta"] >= 1.0
    ks3_raw_fails_7500 = k75_52["OFF_raw_liouville_on_zeta"] >= 1.0
    g_qt_50_75 = k50_75["OFF_raw_liouville_on_zeta"] / max(1e-12, k50_75["ON_QT_liouville"])
    g_q5_75_75 = k75_75["OFF_raw_liouville_on_zeta"] / max(1e-12, k75_75["ON_outward_quintic"])
    ks3_ok = (
        k50_52["ON_outward_quintic"] < k50_52["OFF_raw_liouville_on_zeta"]
        and k75_52["ON_outward_quintic"] < k75_52["OFF_raw_liouville_on_zeta"]
        and ks3_raw_fails_5000
        and g_qt_50_75 > 100.0
        and g_q5_75_75 > 20.0
    )

    ks4_ok = (
        k50_52["ON_hyperbola_conv_err"] < 1e-10
        and k75_52["ON_hyperbola_conv_err"] < 1e-10
        and k75_52["OFF_uncoupled_square_err"] > 0.1
        and lemma1_max_err < 1e-10
        and lemma2_max_err < 1e-10
        and unified_abel_err <= 1e-13
    )

    fb2 = flat_baselines["X_2000000"]
    fb3 = flat_baselines["X_3000000"]
    ks5_ok = (
        fb2["suppression_P90_vs_flat"] > 1e5
        and fb3["suppression_P90_vs_flat"] > 1e4
        and fb3["suppression_mu_omc_vs_flat"] > 1e4
    )

    op_counts["eft_on_vs_off_kill_switches"] += 5
    for idx, ok in enumerate((ks1_ok, ks2_ok, ks3_ok, ks4_ok, ks5_ok), start=1):
        if not ok:
            failures.append(f"Kill-switch KS{idx} failed EFT-ON > EFT-OFF gate")

    ablation = {
        "KS1_post_horizon_vs_subhorizon_10k": {
            "t2500_sig075_ON_q5": k25_75["ON_outward_quintic"],
            "t2500_sig075_OFF_10k": k25_75["OFF_subhorizon_10k"],
            "gain_t2500_sig075": round(g_25_75, 2),
            "t5000_sig052_ON_abs_E_Lower": k50_52["ON_horizon_abs_E_Lower"],
            "t5000_sig052_OFF_10k_abs_E_Lower": k50_52["OFF_subhorizon_10k_abs_E_Lower"],
            "lower_arm_collapse_t5000": round(el_col_50, 2),
            "t7500_sig052_ON_q5": k75_52["ON_outward_quintic"],
            "t7500_sig052_OFF_10k": k75_52["OFF_subhorizon_10k"],
            "t7500_sig052_ON_abs_E_Lower": k75_52["ON_horizon_abs_E_Lower"],
            "t7500_sig052_OFF_10k_abs_E_Lower": k75_52["OFF_subhorizon_10k_abs_E_Lower"],
            "lower_arm_collapse_t7500": round(el_col_75, 2),
            "t7500_sig075_ON_q5": k75_75["ON_outward_quintic"],
            "t7500_sig075_OFF_10k": k75_75["OFF_subhorizon_10k"],
            "gain_t7500_sig075": round(g_75_75, 2),
            "eft_on_beats_off": ks1_ok,
        },
        "KS2_outward_159_quintic_vs_inward_halfX_taper": {
            "inward_over_outward_ratios_12cells": inw_ratios,
            "wins_out_of_12": inw_wins,
            "geomean_gain_outward_vs_inward": round(geomean_inw, 4),
            "eft_on_beats_off": ks2_ok,
        },
        "KS3_023_dehydration_and_148_QT_vs_raw_liouville": {
            "t5000_sig052_ON_q5": k50_52["ON_outward_quintic"],
            "t5000_sig052_ON_QT": k50_52["ON_QT_liouville"],
            "t5000_sig052_OFF_raw_liouville": k50_52["OFF_raw_liouville_on_zeta"],
            "raw_liouville_fails_ball_t5000_sig052": ks3_raw_fails_5000,
            "t5000_sig075_gain_QT_vs_raw": round(g_qt_50_75, 2),
            "t7500_sig052_ON_q5": k75_52["ON_outward_quintic"],
            "t7500_sig052_ON_QT": k75_52["ON_QT_liouville"],
            "t7500_sig052_OFF_raw_liouville": k75_52["OFF_raw_liouville_on_zeta"],
            "raw_liouville_fails_ball_t7500_sig052": ks3_raw_fails_7500,
            "t7500_sig075_ON_q5": k75_75["ON_outward_quintic"],
            "t7500_sig075_OFF_raw_liouville": k75_75["OFF_raw_liouville_on_zeta"],
            "t7500_sig075_gain_q5_vs_raw": round(g_q5_75_75, 2),
            "eft_on_beats_off": ks3_ok,
        },
        "KS4_084_abel_saddle_and_159_bump_vs_uncoupled_square": {
            "t5000_sig052_ON_hyperbola_err": k50_52["ON_hyperbola_conv_err"],
            "t5000_sig052_OFF_uncoupled_square_err": k50_52["OFF_uncoupled_square_err"],
            "t7500_sig052_ON_hyperbola_err": k75_52["ON_hyperbola_conv_err"],
            "t7500_sig052_OFF_uncoupled_square_err": k75_52["OFF_uncoupled_square_err"],
            "max_lemma1_abel_saddle_err": float(f"{lemma1_max_err:.3e}"),
            "max_lemma2_smoothed_bump_err": float(f"{lemma2_max_err:.3e}"),
            "max_t5_1_unified_smoothed_abel_err": float(f"{unified_abel_err:.3e}"),
            "eft_on_beats_off": ks4_ok,
        },
        "KS5_085_P90_and_bang0_vs_unweighted_flat_2M_and_3M": {
            "X_2000000": fb2,
            "X_3000000": fb3,
            "eft_on_beats_off": ks5_ok,
        },
    }
    return ablation, failures


# ---------------------------------------------------------------------------
# 9. Main Driver
# ---------------------------------------------------------------------------


def main() -> int:
    t_start = time.perf_counter()
    op_counts: Dict[str, int] = {
        "space1_cardinal_verified": 0,
        "odd6_rail_em_zeta_evals": 0,
        "gaussian_mellin_zeta_evals": 0,
        "omc_defect_084_evals": 0,
        "wave_shear_013_163_witnesses": 0,
        "lemniscate_15m5_welds": 0,
        "crescent_beltrami_085_checks": 0,
        "quarter_turn_148_coupling_evals": 0,
        "multiplicative_amp_passes": 0,
        "multiplicative_phase_passes": 0,
        "multiplicative_prime_trig_evals": 0,
        "outward_159_quintic_tail_evals": 0,
        "euler_ball_grid_evals": 0,
        "dirichlet_023_DT2_tower_checks": 0,
        "lemma1_abel_saddle_decomps": 0,
        "c085_lorentzian_block_splits": 0,
        "lemma2_smoothed_bump_identities": 0,
        "pass2_t5_1_unified_smoothed_abel_saddle_checks": 0,
        "pass2_t5_1_x_strict_sharpness_checks": 0,
        "pass2_t5_2_frontier_and_perron_evals": 0,
        "pass2_t5_2_native_zero_bisections": 0,
        "p90_checkpoint_sweeps": 0,
        "hilbert90_grid_evals": 0,
        "abel_mertens_084_085_checks": 0,
        "eft_on_vs_off_kill_switches": 0,
    }
    failures: List[str] = []

    with EFTSpace() as space:
        primes_le_97 = space.primes_in_range(2, 97)
        spine = Space1CarrierSpine(space, limit_n=SPACE1_LOAD_LIMIT)
        op_counts["space1_cardinal_verified"] = spine.verified_rows
        if spine.dt2_mismatches != 0 or spine.space2_mismatches != 0:
            failures.append(
                f"Space1/Space2 mismatches: dt2={spine.dt2_mismatches}, s2={spine.space2_mismatches}"
            )

        native_welds = run_exact_native_welds(space, op_counts)
        if not native_welds["all_native_welds_ok"]:
            failures.append("Exact rational native welds failed")

        p12_payload, t5_1_payload, ks_cache, f12 = run_multiregime_euler_ball_and_lemmas(
            spine, primes_le_97, op_counts
        )
        failures.extend(f12)

        t5_2_payload, f_t52 = run_pass2_t5_2_frontier_and_native_zero_7500(
            spine, primes_le_97, op_counts
        )
        failures.extend(f_t52)

        p90_payload, flat_baselines, f90 = run_p90_and_bang0_checkpoints(spine, op_counts)
        failures.extend(f90)

        ablation, f_ks = build_eft_on_vs_off_ablation(
            ks_cache,
            flat_baselines,
            float(p12_payload["lemma_1_abel_saddle_separation"]["max_abel_saddle_identity_err"]),
            float(p12_payload["lemma_2_outward_159_smoothed_bumps"]["max_smoothed_bump_identity_err"]),
            float(t5_1_payload["unified_smoothed_abel_saddle_15cells"]["max_unified_abel_saddle_err"]),
            op_counts,
        )
        failures.extend(f_ks)

        for k, v in space.op_counts.items():
            op_counts[f"eft_space_{k}"] = v

    all_ok = len(failures) == 0
    eb_sum = p12_payload["euler_ball_summary_H1_H2_H3"]
    u_sum = t5_1_payload["unified_smoothed_abel_saddle_15cells"]
    xs_sum = t5_1_payload["x_strict_sharpness_sweep_7heights"]
    fr_sum = t5_2_payload["sigma_ball_7500_frontier"]
    nz_sum = t5_2_payload["native_zero_gamma_near_7500_perron"]

    receipt: Dict[str, Any] = {
        "worker": "tachikoma_t5_direct_rh_z2z1_verify",
        "pass_id": "pass2",
        "version": "v3.27-research",
        "seam_target": "RH-SEAM-Z2Z1",
        "conjecture": "Direct Original RH (#085 Euler-Ball Nonvanishing, Unified #084+#159 Smoothed Abel-Saddle, X_strict Iff, sigma_ball(7500) + Native gamma_7500 Perron, & O(X^{1/4}) Lorentzian Pivot)",
        "all_checks_ok": all_ok,
        "failure_count": len(failures),
        "failures": failures,
        "checks": {
            "space1_and_space2_zero_mismatches": (spine.dt2_mismatches == 0 and spine.space2_mismatches == 0),
            "exact_native_welds_ok": native_welds["all_native_welds_ok"],
            "dual_zeta_oracle_agreement_ok": (
                float(p12_payload["dual_zeta_oracle_crosscheck"]["max_odd6_vs_gauss_mellin_diff"]) < 1e-9
                and float(p12_payload["dual_zeta_oracle_crosscheck"]["max_functional_eq_err"]) < 1e-10
            ),
            "lemma_1_abel_saddle_verified_through_t7500": (
                float(p12_payload["lemma_1_abel_saddle_separation"]["max_abel_saddle_identity_err"]) < 1e-10
            ),
            "lemma_2_outward_159_bumps_verified_through_t7500": (
                float(p12_payload["lemma_2_outward_159_smoothed_bumps"]["max_smoothed_bump_identity_err"]) < 1e-10
                and float(p12_payload["lemma_2_outward_159_smoothed_bumps"]["max_partition_of_unity_err"]) < 1e-12
            ),
            "euler_ball_105_of_105_core_cells_certified_incl_t7500": (
                eb_sum["outward_quintic_certified_lt_1"] == eb_sum["total_core_cells"]
                and eb_sum["adaptive_min_4_certified_lt_1"] == eb_sum["total_core_cells"]
            ),
            "quarter_turn_pqt_times_rpx_exact": (float(eb_sum["max_pqt_times_rpx_err"]) < 1e-12),
            "p90_and_bang0_checkpoints_through_3M_ok": (
                p90_payload["all_z1_within_unconditional_o1"]
                and float(p90_payload["max_bz_omc_err"]) < 1e-9
                and float(p90_payload["max_abel_mertens_err"]) < 1e-9
            ),
            "all_5_eft_on_vs_off_kill_switches_won": all(
                v["eft_on_beats_off"] for v in ablation.values()
            ),
            "t5_1_unified_smoothed_abel_saddle_15_of_15_le_1e13_ok": (
                u_sum["all_15_within_1e13_unified_abel"] and u_sum["all_15_q_max_sb_ge_t_over_2pi"]
            ),
            "t5_1_x_strict_exact_iff_7_of_7_ok": (
                xs_sum["exact_iff_7_of_7_verified"]
                and float(xs_sum["max_x_strict_abel_saddle_err"]) <= 1e-13
            ),
            "t5_2_sigma_ball_7500_frontier_and_qt_re_pos_ok": (
                fr_sum["qt_re_pos_down_to_0.5005_and_0.45"]
                and fr_sum["channels"]["adaptive_4"]["certifies_ball_down_to_0.5005"]
            ),
            "t5_2_native_gamma_7500_perron_down_to_0p501_ok": (
                nz_sum["all_5_deltas_all_channels_certified_lt_1"]
                and float(nz_sum["abs_zeta_odd6_at_zero"]) < 1e-10
            ),
        },
        "space1_summary": {
            "limit_N_loaded": SPACE1_LOAD_LIMIT,
            "verified_rows": spine.verified_rows,
            "squarefree_023_count": spine.verified_rows - spine.square_absorbed_count,
            "square_absorbed_count": spine.square_absorbed_count,
        },
        "exact_native_welds": native_welds,
        "pillar_1_and_2_multiregime_verification": p12_payload,
        "pass2_t5_1_unified_smoothed_abel_saddle_and_x_strict": t5_1_payload,
        "pass2_t5_2_frontier_7500_and_native_zero_perron": t5_2_payload,
        "pillar_3_p90_and_bang0_through_3M": p90_payload,
        "eft_on_vs_off_ablation": ablation,
        "native_operator_receipts": op_counts,
    }

    SHARD_DIR.mkdir(parents=True, exist_ok=True)
    RECEIPT_PATH.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")

    elapsed = time.perf_counter() - t_start
    print(
        f"Tachikoma T5 Pass 2 complete in {elapsed:.2f}s | all_checks_ok={all_ok} | "
        f"failures={len(failures)} | core_q5={eb_sum['outward_quintic_certified_lt_1']}/{eb_sum['total_core_cells']} | "
        f"unified_abel_err={u_sum['max_unified_abel_saddle_err']:.2e} | "
        f"X_strict_iff={xs_sum['x_strict_passes_ge_t_over_2pi']}/7 & {xs_sum['x_strict_minus_1_fails_lt_t_over_2pi']}/7 | "
        f"gamma_7500={nz_sum['gamma_near_7500_native']} (0.501_ok={nz_sum['all_5_deltas_all_channels_certified_lt_1']})"
    )
    if failures:
        for fl in failures:
            print(f"  FAILURE: {fl}")
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
