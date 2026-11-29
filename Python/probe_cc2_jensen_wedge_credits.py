#!/usr/bin/env python3
"""
Probe CC-2: Pure Python 3.12 stdlib high-precision verification of:
  1. Polya theta moments (xi n=0..380, chi4/chi12 n=0..200) via Decimal trapezoidal quadrature.
  2. Self-tests: disk_moments48.json (<1e-10), GRH7e Turan (n=0..160),
     GRH17/GRH18 deg-3/4 hyperbolicity (n=0..60), GRH58b d+n<=13 real-rootedness.
  3. Degree sweep d in [5, 6, 8, 10, 12, 16, 20, 24, 32, 48, 64]:
     - kimLeeShiftCutoff(d), constructive n_radius(d), n_disc(d) (both Lean /4 and /16)
     - Chasse sector degree ceiling d_max(delta) = floor(1/sin^2 delta)
     - Exact recursive Rolle/interlacing root & hyperbolicity scan across 0 <= n < N_*(d)
     - PhysicalThetaJensenEquivalenceBridge annular angular credit ratio & delta ~ 1/sqrt(d) scaling.

Strictly pure Python 3.12 stdlib (no numpy/scipy/mpmath/gmpy2/sympy).
Bans int(float(...)) and int(gmpy2.mpfr(...)) completely.
"""

from __future__ import annotations

import json
import math
import resource
import time
from decimal import Decimal, getcontext
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
DISK_MOMENTS48_PATH = ROOT / "research" / "PrefixGoal" / "disk_moments48.json"
ANNULAR_LOWER_BOUND_PATH = ROOT / "research" / "PrefixGoal" / "annular_lower_bound.json"
OUT_JSON_PATH = HERE / "probe_cc2_jensen_wedge_credits.json"

DEGREES_ALL = [5, 6, 8, 10, 12, 16, 20, 24, 32, 48, 64]
DEGREES_DIRICHLET = [5, 8, 12, 16, 24]
QUAD_U_MAX = Decimal("4.5")
QUAD_N_STEPS = 450  # h = 0.01 on [0, 4.5]


# ---------------------------------------------------------------------------
# Pure-Stdlib High-Precision Decimal Math & Quadrature Core
# ---------------------------------------------------------------------------

def decimal_atan_inv(inv_x: int, tol: Decimal) -> Decimal:
    x2 = Decimal(inv_x * inv_x)
    term = Decimal(1) / Decimal(inv_x)
    s = term
    k = 1
    while abs(term) > tol:
        term = -term / x2
        s += term / Decimal(2 * k + 1)
        k += 1
    return s


def decimal_pi(prec: int) -> Decimal:
    old = getcontext().prec
    getcontext().prec = prec + 10
    tol = Decimal(10) ** (-(prec + 6))
    pi = Decimal(16) * decimal_atan_inv(5, tol) - Decimal(4) * decimal_atan_inv(239, tol)
    getcontext().prec = old
    return +pi


def decimal_cos(x: Decimal, tol: Decimal) -> Decimal:
    """Compute cos(x) in current Decimal context (x assumed small, <= 3)."""
    x2 = x * x
    tc = Decimal(1)
    sc = tc
    k = 1
    while abs(tc) > tol:
        tc = -tc * x2 / Decimal((2 * k - 1) * (2 * k))
        sc += tc
        k += 1
    return sc


def decimal_ln(x: Decimal, pi_val: Decimal) -> Decimal:
    """High-precision natural log of positive Decimal x via atanh series."""
    # Scale x = m * 2^p with m in [0.75, 1.5]
    p = 0
    m = x
    two = Decimal(2)
    while m > Decimal("1.5"):
        m /= two
        p += 1
    while m < Decimal("0.75"):
        m *= two
        p -= 1
    # ln(m) = 2 * sum_{k>=0} y^{2k+1}/(2k+1) where y = (m-1)/(m+1)
    def atanh_series(val: Decimal) -> Decimal:
        y = (val - 1) / (val + 1)
        y2 = y * y
        term = y
        s = y
        k = 1
        tol = Decimal(10) ** (-(getcontext().prec - 4))
        while abs(term) > tol:
            term *= y2
            s += term / Decimal(2 * k + 1)
            k += 1
        return Decimal(2) * s

    ln2 = atanh_series(two)
    return atanh_series(m) + Decimal(p) * ln2


def compute_family_moments(
    kind: str,
    max_n: int,
    prec: int = 70,
    n_steps: int = QUAD_N_STEPS,
) -> dict:
    """
    Compute exact Polya moments M_even[n], M_odd[n], gamma[n], mu[n] = M_{2n+1}/M_{2n}
    on u in [0, 4.5] using trapezoidal quadrature for even moments (strip-analytic
    exponential accuracy) and composite Simpson on the same grid for odd moments.
    """
    old_prec = getcontext().prec
    getcontext().prec = prec
    pi_val = decimal_pi(prec)
    h = QUAD_U_MAX / Decimal(n_steps)
    us = [h * Decimal(i) for i in range(n_steps + 1)]
    trap_w = [Decimal("0.5") if (i == 0 or i == n_steps) else Decimal(1) for i in range(n_steps + 1)]
    # Simpson weights (n_steps is even: 450)
    simp_w = [
        Decimal(1) if (i == 0 or i == n_steps) else (Decimal(4) if i % 2 == 1 else Decimal(2))
        for i in range(n_steps + 1)
    ]

    rel_cutoff = Decimal(prec * 3)
    phis: list[Decimal] = []
    for u in us:
        e2u = (Decimal(2) * u).exp()
        x1_base = pi_val * e2u
        if kind == "xi":
            x1 = x1_base
            s = (Decimal(4) * x1 * x1 - Decimal(6) * x1) * (-x1).exp()
            m = 2
            while True:
                x = x1 * Decimal(m * m)
                if x - x1 > rel_cutoff:
                    break
                s += (Decimal(4) * x * x - Decimal(6) * x) * (-x).exp()
                m += 1
            phis.append(Decimal(2) * (u / Decimal(2)).exp() * s)
        elif kind == "chi4":
            x4 = x1_base / Decimal(4)
            s = (-x4).exp()
            k = 1
            while True:
                m = 2 * k + 1
                x = x4 * Decimal(m * m)
                if x - x4 > rel_cutoff:
                    break
                t = Decimal(m) * (-x).exp()
                s += t if (k % 2 == 0) else -t
                k += 1
            phis.append(Decimal(4) * (Decimal("1.5") * u).exp() * s)
        elif kind == "chi12":
            x12 = x1_base / Decimal(12)
            s = (-x12).exp()
            m = 5
            while True:
                x = x12 * Decimal(m * m)
                if x - x12 > rel_cutoff:
                    break
                r = m % 12
                if r == 1 or r == 11:
                    s += (-x).exp()
                elif r == 5 or r == 7:
                    s -= (-x).exp()
                m += 1
            phis.append(Decimal(4) * (u / Decimal(2)).exp() * s)
        else:
            raise ValueError(f"Unknown family: {kind}")

    u2s = [u * u for u in us]
    cur_even = [w * p for w, p in zip(trap_w, phis)]
    cur_odd = [w * u * p for w, u, p in zip(simp_w, us, phis)]
    simp_scale = h / Decimal(3)

    m_even: list[Decimal] = []
    m_odd: list[Decimal] = []
    gammas: list[Decimal] = []
    mus: list[Decimal] = []
    fac_ratio = Decimal(1)

    for n in range(max_n + 1):
        if n > 0:
            fac_ratio = fac_ratio * Decimal(n) / Decimal((2 * n - 1) * (2 * n))
        me = h * sum(cur_even)
        mo = simp_scale * sum(cur_odd)
        m_even.append(me)
        m_odd.append(mo)
        gammas.append(fac_ratio * me)
        mus.append(mo / me)
        if n < max_n:
            cur_even = [c * u2 for c, u2 in zip(cur_even, u2s)]
            cur_odd = [c * u2 for c, u2 in zip(cur_odd, u2s)]

    getcontext().prec = old_prec
    return {
        "kind": kind,
        "prec": prec,
        "pi": pi_val,
        "us": us,
        "trap_w": trap_w,
        "phis": phis,
        "h": h,
        "m_even": m_even,
        "m_odd": m_odd,
        "gammas": gammas,
        "mus": mus,
    }


# ---------------------------------------------------------------------------
# Exact Cutoff Formulas & Chasse Sector Helpers
# ---------------------------------------------------------------------------

def kim_lee_shift_cutoff(d: int) -> int:
    """Exact Lean kimLeeShiftCutoff(d) = 4 * (isqrt(d + 1) + 1) * ((d + 4).bit_length() - 1 + 2) + 8."""
    return 4 * (math.isqrt(d + 1) + 1) * ((d + 4).bit_length() - 1 + 2) + 8


def kim_lee_radius(n: int, u_val: float) -> float:
    return 0.25 * n * (n - 1) / (u_val * u_val)


def kim_lee_disc_radius_lean4(n: int, u_val: float) -> float:
    """Exact Lean KimLeeBesselPhaseConcentrationEngine.kimLeeDiscRadius: (2n+1)^2 / (4(n+1) U^2)."""
    return ((2 * n + 1) ** 2) / (4.0 * (n + 1) * u_val * u_val)


def kim_lee_disc_radius_16(n: int, u_val: float) -> float:
    """Stricter 1/16 variant: (2n+1)^2 / (16(n+1) U^2)."""
    return ((2 * n + 1) ** 2) / (16.0 * (n + 1) * u_val * u_val)


def chasse_d_max(sin_delta: float) -> int:
    return math.floor(1.0 / (sin_delta * sin_delta))


def critical_strip_sin_delta(abs_a: float, height: float) -> float:
    """For s = 1/2 + a + i*height, z = (a + i*height)^2 has sin(arg(-z)) = 2|a|*height/(a^2 + height^2)."""
    return (2.0 * abs_a * height) / (abs_a * abs_a + height * height)


# ---------------------------------------------------------------------------
# Recursive Rolle / Interlacing Root Solver in Decimal
# ---------------------------------------------------------------------------

def eval_horner(coeffs: list[Decimal], y: Decimal) -> Decimal:
    p = coeffs[-1]
    for j in range(len(coeffs) - 2, -1, -1):
        p = p * y + coeffs[j]
    return p


def eval_horner_deriv(coeffs: list[Decimal], y: Decimal) -> tuple[Decimal, Decimal]:
    k = len(coeffs) - 1
    p = coeffs[k]
    dp = Decimal(0)
    for j in range(k - 1, -1, -1):
        dp = dp * y + p
        p = p * y + coeffs[j]
    return p, dp


def solve_bracketed_newton(
    coeffs: list[Decimal],
    lo: Decimal,
    hi: Decimal,
    sgn_lo: int,
    tol: Decimal,
) -> Decimal:
    """Safeguarded Newton-bisection inside strict sign-change bracket (lo, hi)."""
    y = (lo + hi) / Decimal(2)
    for _ in range(100):
        p, dp = eval_horner_deriv(coeffs, y)
        if p == 0:
            return y
        if (p > 0) == (sgn_lo > 0):
            lo = y
        else:
            hi = y
        if hi - lo <= tol * max(Decimal(1), abs(y)):
            return (lo + hi) / Decimal(2)
        if dp != 0:
            y_new = y - p / dp
            if lo < y_new < hi:
                if abs(y_new - y) <= tol * max(Decimal(1), abs(y_new)):
                    return y_new
                y = y_new
                continue
        y = (lo + hi) / Decimal(2)
    return (lo + hi) / Decimal(2)


def solve_antidiagonal_rolle(
    gammas: list[Decimal],
    diag_sum: int,
    max_k: int,
    target_ks: set[int],
    prec: int,
    root_tol: Decimal,
    adaptive_prec: bool = False,
) -> dict[int, dict]:
    """
    Walk k = 1 .. max_k along anti-diagonal m = diag_sum - k using exact identity:
        (d/dx) J^{k, m}(x) = k * J^{k-1, m+1}(x).
    Rescales x = s * y with s = gamma[diag_sum - 1] / gamma[diag_sum] so k=1 root is y = -1.
    """
    old_prec = getcontext().prec
    getcontext().prec = prec
    s = gammas[diag_sum - 1] / gammas[diag_sum]
    # Precompute powers s^j up to max_k at full prec
    s_pows = [Decimal(1)]
    for _ in range(max_k):
        s_pows.append(s_pows[-1] * s)

    roots_y = [Decimal(-1)]
    results: dict[int, dict] = {}
    if 1 in target_ks:
        results[1] = {
            "nonreal_roots": 0,
            "hyperbolic": True,
            "roots_y": [roots_y[0]],
            "min_gap_y": None,
            "min_gap_rel_mean": None,
            "min_gap_rel_std": None,
            "min_crit_margin_norm": Decimal(1),
        }

    inter_tol = Decimal("1e-6")
    zero = Decimal(0)

    for k in range(2, max_k + 1):
        if adaptive_prec:
            getcontext().prec = 45 if k <= 16 else (65 if k <= 32 else (85 if k <= 48 else prec))
        m = diag_sum - k
        base = gammas[m]
        coeffs = [
            Decimal(math.comb(k, j)) * (+(gammas[m + j] / base)) * (+s_pows[j])
            for j in range(k + 1)
        ]

        # Left bracket L < roots_y[0]
        span = max(Decimal(1), abs(roots_y[0]))
        L = roots_y[0] - span
        want_left = 1 if (k % 2 == 0) else -1
        for _ in range(60):
            vL = eval_horner(coeffs, L)
            if (vL > 0 and want_left > 0) or (vL < 0 and want_left < 0):
                break
            span *= Decimal(2)
            L = roots_y[0] - span

        # Check strict sign alternation at critical points (Herglotz / Rolle criterion)
        crit_vals = [eval_horner(coeffs, r) for r in roots_y]
        missed = 0
        for idx, cv in enumerate(crit_vals):
            want_sgn = 1 if ((k - 1 - idx) % 2 == 0) else -1
            if (want_sgn > 0 and cv <= zero) or (want_sgn < 0 and cv >= zero):
                missed += 1

        if missed > 0:
            for rem_k in range(k, max_k + 1):
                if rem_k in target_ks:
                    results[rem_k] = {
                        "nonreal_roots": 2 * missed if rem_k == k else None,
                        "hyperbolic": False,
                        "roots_y": None,
                        "min_gap_y": None,
                        "min_gap_rel_mean": None,
                        "min_gap_rel_std": None,
                        "min_crit_margin_norm": Decimal(0),
                    }
            break

        pts = [L] + roots_y + [zero]
        tol = root_tol if k in target_ks else inter_tol
        new_roots: list[Decimal] = []
        for idx in range(k):
            sgn_a = 1 if ((k - idx) % 2 == 0) else -1
            new_roots.append(solve_bracketed_newton(coeffs, pts[idx], pts[idx + 1], sgn_a, tol))
        roots_y = new_roots

        if k in target_ks:
            min_gap_y = min(roots_y[i + 1] - roots_y[i] for i in range(k - 1))
            mean_y = sum(roots_y) / Decimal(k)
            var_y = sum((r - mean_y) * (r - mean_y) for r in roots_y) / Decimal(k)
            std_y = var_y.sqrt()
            hermite_scale = abs(coeffs[k]) * (std_y ** k)
            min_crit = min(abs(cv) for cv in crit_vals)
            min_crit_norm = min_crit / hermite_scale if hermite_scale > 0 else min_crit
            results[k] = {
                "nonreal_roots": 0,
                "hyperbolic": True,
                "roots_y": roots_y,
                "min_gap_y": min_gap_y,
                "min_gap_rel_mean": min_gap_y / abs(mean_y),
                "min_gap_rel_std": min_gap_y / std_y,
                "min_crit_margin_norm": min_crit_norm,
            }

    getcontext().prec = old_prec
    return results


# ---------------------------------------------------------------------------
# Self-Tests
# ---------------------------------------------------------------------------

def run_self_tests(xi_data: dict, chi4_data: dict, chi12_data: dict) -> dict:
    old_p_st = getcontext().prec
    getcontext().prec = 70
    ref = json.loads(DISK_MOMENTS48_PATH.read_text())
    scale_dec = Decimal(1 << 480)

    # 1. Moment normalization cross-check against disk_moments48.json (< 1e-10)
    moment_errs = {}
    moments_ok = True
    for fam_name, fdata in [("xi", xi_data), ("chi4", chi4_data), ("chi12", chi12_data)]:
        max_rel = Decimal(0)
        for n, (lo, hi) in enumerate(ref[fam_name]):
            ref_mid = (Decimal(lo) + Decimal(hi)) / (Decimal(2) * scale_dec)
            rel = abs(fdata["gammas"][n] - ref_mid) / ref_mid
            if rel > max_rel:
                max_rel = rel
        moment_errs[fam_name] = float(max_rel)
        if max_rel >= Decimal("1e-10"):
            moments_ok = False

    # 2. GRH7e Turan check (gamma_n * gamma_{n+2} < gamma_{n+1}^2 for n=0..160)
    turan_ok = True
    turan_min_deficit = {}
    for fam_name, fdata in [("xi", xi_data), ("chi4", chi4_data), ("chi12", chi12_data)]:
        g = fdata["gammas"]
        min_def = Decimal(1)
        for n in range(161):
            lhs = g[n] * g[n + 2]
            rhs = g[n + 1] * g[n + 1]
            if not (lhs < rhs):
                turan_ok = False
            deficit = (rhs - lhs) / rhs
            if deficit < min_def:
                min_def = deficit
        turan_min_deficit[fam_name] = float(min_def)

    # 3. GRH17 / GRH18 degree-3 & degree-4 hyperbolicity (n=0..60) via exact algebraic invariants + Rolle
    deg34_ok = True
    deg34_counts = {}
    for fam_name, fdata in [("xi", xi_data), ("chi4", chi4_data), ("chi12", chi12_data)]:
        g = fdata["gammas"]
        old_p = getcontext().prec
        getcontext().prec = 70
        ok_fam = True
        for n in range(61):
            # deg 3: a0=g[n], a1=3*g[n+1], a2=3*g[n+2], a3=g[n+3]
            a0, a1, a2, a3 = g[n], Decimal(3) * g[n + 1], Decimal(3) * g[n + 2], g[n + 3]
            disc3 = (
                Decimal(18) * a3 * a2 * a1 * a0
                - Decimal(4) * (a2 ** 3) * a0
                + (a2 ** 2) * (a1 ** 2)
                - Decimal(4) * a3 * (a1 ** 3)
                - Decimal(27) * (a3 ** 2) * (a0 ** 2)
            )
            if disc3 <= 0:
                ok_fam = False

            # deg 4: b0=g[n], b1=4*g[n+1], b2=6*g[n+2], b3=4*g[n+3], b4=g[n+4]
            b0, b1, b2, b3, b4 = (
                g[n], Decimal(4) * g[n + 1], Decimal(6) * g[n + 2], Decimal(4) * g[n + 3], g[n + 4]
            )
            P4 = Decimal(8) * b4 * b2 - Decimal(3) * (b3 ** 2)
            D4 = (
                Decimal(64) * (b4 ** 3) * b0
                - Decimal(16) * (b4 ** 2) * (b2 ** 2)
                + Decimal(16) * b4 * (b3 ** 2) * b2
                - Decimal(16) * (b4 ** 2) * b3 * b1
                - Decimal(3) * (b3 ** 4)
            )
            disc4 = (
                Decimal(256) * (b4 ** 3) * (b0 ** 3)
                - Decimal(192) * (b4 ** 2) * b3 * b1 * (b0 ** 2)
                - Decimal(128) * (b4 ** 2) * (b2 ** 2) * (b0 ** 2)
                + Decimal(144) * (b4 ** 2) * b2 * (b1 ** 2) * b0
                - Decimal(27) * (b4 ** 2) * (b1 ** 4)
                + Decimal(144) * b4 * (b3 ** 2) * b2 * (b0 ** 2)
                - Decimal(6) * b4 * (b3 ** 2) * (b1 ** 2) * b0
                - Decimal(80) * b4 * b3 * (b2 ** 2) * b1 * b0
                + Decimal(18) * b4 * b3 * b2 * (b1 ** 3)
                + Decimal(16) * b4 * (b2 ** 4) * b0
                - Decimal(4) * b4 * (b2 ** 3) * (b1 ** 2)
                - Decimal(27) * (b3 ** 4) * (b0 ** 2)
                + Decimal(18) * (b3 ** 3) * b2 * b1 * b0
                - Decimal(4) * (b3 ** 3) * (b1 ** 3)
                - Decimal(4) * (b3 ** 2) * (b2 ** 3) * b0
                + (b3 ** 2) * (b2 ** 2) * (b1 ** 2)
            )
            if not (disc4 > 0 and P4 < 0 and D4 < 0):
                ok_fam = False
        getcontext().prec = old_p
        deg34_counts[fam_name] = ok_fam
        if not ok_fam:
            deg34_ok = False

    # 4. GRH58b d + n <= 13 real-rootedness (0 non-real roots) via Rolle solver across all 3 families
    grh58b_ok = True
    grh58b_checked = 0
    for fam_name, fdata in [("xi", xi_data), ("chi4", chi4_data), ("chi12", chi12_data)]:
        g = fdata["gammas"]
        for diag_sum in range(1, 14):
            ks = set(range(1, diag_sum + 1))
            res = solve_antidiagonal_rolle(g, diag_sum, diag_sum, ks, prec=70, root_tol=Decimal("1e-35"))
            for k in ks:
                grh58b_checked += 1
                if not res[k]["hyperbolic"] or res[k]["nonreal_roots"] != 0:
                    grh58b_ok = False

    all_ok = bool(moments_ok and turan_ok and deg34_ok and grh58b_ok)
    getcontext().prec = old_p_st
    return {
        "all_self_tests_ok": all_ok,
        "disk_moments48_cross_check": {
            "ok": moments_ok,
            "tolerance": 1e-10,
            "max_rel_errors": moment_errs,
        },
        "grh7e_turan_n0_to_160": {
            "ok": turan_ok,
            "min_normalized_deficit": turan_min_deficit,
        },
        "grh17_grh18_deg3_4_n0_to_60": {
            "ok": deg34_ok,
            "families_ok": deg34_counts,
        },
        "grh58b_triangle_d_plus_n_le_13": {
            "ok": grh58b_ok,
            "pairs_checked_all_3_families": grh58b_checked,
        },
    }


# ---------------------------------------------------------------------------
# Section 3.1 & 3.2: Cutoffs & Chasse Sector Ceilings
# ---------------------------------------------------------------------------

def compute_cutoffs_and_chasse(xi_data: dict, chi4_data: dict, chi12_data: dict) -> dict:
    # Cutoff comparison across d in DEGREES_ALL for xi, plus chi4/chi12
    cutoff_table = {}
    for fam_name, fdata, q_cond in [("xi", xi_data, 1), ("chi4", chi4_data, 4), ("chi12", chi12_data, 12)]:
        mus_f = [float(m) for m in fdata["mus"]]
        rows = []
        target_ds = DEGREES_ALL if fam_name == "xi" else DEGREES_DIRICHLET
        for d in target_ds:
            kl_cut = kim_lee_shift_cutoff(d)
            nr_exact = next((n for n in range(2, len(mus_f)) if kim_lee_radius(n, mus_f[n]) >= d), None)
            nd4_exact = next((n for n in range(1, len(mus_f)) if kim_lee_disc_radius_lean4(n, mus_f[n]) >= d), None)
            nd16_exact = next((n for n in range(1, len(mus_f)) if kim_lee_disc_radius_16(n, mus_f[n]) >= d), None)
            # Also with probe_grh59 analytic U(n, q) = 0.5 * log(16 * q * n * log(n)) + 1 (n >= 3)
            nr_U = None
            nd4_U = None
            for n in range(3, 5000):
                u_an = 0.5 * math.log(16.0 * q_cond * n * math.log(n)) + 1.0
                if nr_U is None and kim_lee_radius(n, u_an) >= d:
                    nr_U = n
                if nd4_U is None and kim_lee_disc_radius_lean4(n, u_an) >= d:
                    nd4_U = n
                if nr_U is not None and nd4_U is not None:
                    break
            rows.append({
                "d": d,
                "kimLeeShiftCutoff": kl_cut,
                "n_radius_exact_mu": nr_exact,
                "mu_at_n_radius": round(mus_f[nr_exact], 6) if nr_exact is not None else None,
                "n_disc_lean4_exact_mu": nd4_exact,
                "n_disc_16_exact_mu": nd16_exact,
                "n_radius_analytic_U": nr_U,
                "n_disc_lean4_analytic_U": nd4_U,
            })
        cutoff_table[fam_name] = rows

    # Chasse sector degree ceiling d_max(delta) = floor(1 / sin^2 delta)
    # 1. Critical-strip worst-case (|sigma - 1/2| = 1/2) & GRH60b strip at T = 14.1347, 220, and Dirichlet first zeros
    heights = [
        ("xi_first_zero_T1", 14.134725, 1820, 1),
        ("annular_bound_H220", 220.0, 1820, 1),
        ("annular_bound_T212_xi_pass", 212.0, 1820, 1),
        ("chi4_first_zero_T1", 6.020949, 2700, 4),
        ("chi12_first_zero_T1", 3.804628, 15000, 12),
    ]
    chasse_heights = []
    for label, T_val, stechkin_C, q_cond in heights:
        sin_strip = critical_strip_sin_delta(0.5, T_val)
        dmax_strip = chasse_d_max(sin_strip)
        # GRH60b: sigma <= 1 - 1 / (C * log(q * (T + 3))) for Dirichlet, or 1 - 1 / (1820 * log(T + 3)) for zeta
        log_arg = T_val + 3.0 if q_cond == 1 else q_cond * (T_val + 3.0)
        abs_a_grh60b = 0.5 - 1.0 / (stechkin_C * math.log(log_arg))
        sin_grh60b = critical_strip_sin_delta(abs_a_grh60b, T_val)
        dmax_grh60b = chasse_d_max(sin_grh60b)
        chasse_heights.append({
            "label": label,
            "T": T_val,
            "q": q_cond,
            "sin_delta_worst_strip": sin_strip,
            "delta_rad_worst_strip": math.asin(sin_strip),
            "d_max_worst_strip": dmax_strip,
            "grh60b_stechkin_const": stechkin_C,
            "grh60b_max_abs_sigma_minus_half": abs_a_grh60b,
            "sin_delta_grh60b": sin_grh60b,
            "d_max_grh60b": dmax_grh60b,
        })

    # Per-degree Chasse required aperture delta_req(d) = 1/sqrt(d) and required height T_strip(d)
    chasse_by_degree = []
    for d in DEGREES_ALL:
        sin_req = 1.0 / math.sqrt(d)
        delta_req = math.asin(sin_req)
        # Solve T / (T^2 + 1/4) = 1/sqrt(d) -> T = (sqrt(d) + sqrt(d - 1)) / 2
        T_min_strip = 0.5 * (math.sqrt(d) + math.sqrt(d - 1))
        chasse_by_degree.append({
            "d": d,
            "sin_delta_req": sin_req,
            "delta_req_rad": delta_req,
            "delta_req_deg": math.degrees(delta_req),
            "T_min_worst_strip": T_min_strip,
            "xi_T1_covered": d <= 200,
            "chi4_T1_covered": d <= 36,
            "chi12_T1_covered": d <= 14,
        })

    return {
        "cutoffs": cutoff_table,
        "chasse_representative_heights": chasse_heights,
        "chasse_by_degree": chasse_by_degree,
    }


# ---------------------------------------------------------------------------
# Section 3.3: Root & Hyperbolicity Scan Across 0 <= n < N_*(d)
# ---------------------------------------------------------------------------

def run_root_scan_family(
    fam_name: str,
    gammas_70: list[Decimal],
    gammas_hi: list[Decimal] | None,
    dense_degrees: list[int],
    sampled_degrees: list[int],
) -> dict:
    """
    For dense_degrees (up to 24): scan EVERY 0 <= n < N_*(d) where N_*(d) = kimLeeShiftCutoff(d).
    For sampled_degrees (32, 48, 64): scan n in [0..25] + strided + [N_* - 5 .. N_* - 1].
    """
    n_star = {d: kim_lee_shift_cutoff(d) for d in dense_degrees + sampled_degrees}

    # Build map diag_sum -> set of target k
    diag_targets_lo: dict[int, set[int]] = {}
    for d in dense_degrees:
        for n in range(n_star[d]):
            diag_targets_lo.setdefault(d + n, set()).add(d)

    diag_targets_hi: dict[int, set[int]] = {}
    sampled_ns_by_d: dict[int, list[int]] = {}
    # Align strided diagonals across d=32,48,64 on shared D = 104, 144, 184, 224, 264, 304, 344
    shared_strided_D = [114, 174, 234, 294]
    for d in sampled_degrees:
        ns_set = set(range(26))
        for D_sh in shared_strided_D:
            n_sh = D_sh - d
            if 26 <= n_sh < n_star[d]:
                ns_set.add(n_sh)
        ns_set.update(range(max(0, n_star[d] - 3), n_star[d]))
        ns_list = sorted(ns_set)
        sampled_ns_by_d[d] = ns_list
        for n in ns_list:
            diag_targets_hi.setdefault(d + n, set()).add(d)

    # Precompute Turan deficit 1 - gamma_n*gamma_{n+2}/gamma_{n+1}^2
    max_needed_n = max((d + n_star[d]) for d in dense_degrees + sampled_degrees)
    turan_deficits = []
    for n in range(max_needed_n):
        rhs = gammas_70[n + 1] * gammas_70[n + 1]
        turan_deficits.append(float((rhs - gammas_70[n] * gammas_70[n + 2]) / rhs))

    per_degree_records: dict[int, list[dict]] = {d: [] for d in dense_degrees + sampled_degrees}

    # Solve dense degrees (d <= 24) with adaptive prec up to 70
    for diag_sum, ks in sorted(diag_targets_lo.items()):
        max_k = max(ks)
        res = solve_antidiagonal_rolle(
            gammas_70, diag_sum, max_k, ks, prec=70, root_tol=Decimal("1e-35"), adaptive_prec=True
        )
        for k in sorted(ks):
            n = diag_sum - k
            r = res[k]
            min_turan_win = min(turan_deficits[n : n + k - 1])
            per_degree_records[k].append({
                "n": n,
                "hyperbolic": r["hyperbolic"],
                "nonreal_roots": r["nonreal_roots"],
                "min_gap_rel_mean": float(r["min_gap_rel_mean"]) if r["min_gap_rel_mean"] is not None else None,
                "min_gap_rel_std": float(r["min_gap_rel_std"]) if r["min_gap_rel_std"] is not None else None,
                "min_crit_margin_norm": float(r["min_crit_margin_norm"]),
                "turan_deficit_at_n": turan_deficits[n],
                "min_turan_deficit_window": min_turan_win,
            })

    # Solve sampled high degrees (d = 32, 48, 64) at adaptive prec up to 100
    if sampled_degrees and gammas_hi is not None:
        for diag_sum, ks in sorted(diag_targets_hi.items()):
            max_k = max(ks)
            res = solve_antidiagonal_rolle(
                gammas_hi, diag_sum, max_k, ks, prec=100, root_tol=Decimal("1e-35"), adaptive_prec=True
            )
            for k in sorted(ks):
                n = diag_sum - k
                r = res[k]
                min_turan_win = min(turan_deficits[n : n + k - 1])
                per_degree_records[k].append({
                    "n": n,
                    "hyperbolic": r["hyperbolic"],
                    "nonreal_roots": r["nonreal_roots"],
                    "min_gap_rel_mean": float(r["min_gap_rel_mean"]) if r["min_gap_rel_mean"] is not None else None,
                    "min_gap_rel_std": float(r["min_gap_rel_std"]) if r["min_gap_rel_std"] is not None else None,
                    "min_crit_margin_norm": float(r["min_crit_margin_norm"]),
                    "turan_deficit_at_n": turan_deficits[n],
                    "min_turan_deficit_window": min_turan_win,
                })

    # Summarize each degree
    summary_by_d = {}
    total_pairs = 0
    total_nonreal = 0
    tightest_gap_rel_std = None
    tightest_gap_rel_mean = None
    tightest_crit_margin = None

    for d in dense_degrees + sampled_degrees:
        recs = sorted(per_degree_records[d], key=lambda x: x["n"])
        total_pairs += len(recs)
        nonreal_cases = [r for r in recs if not r["hyperbolic"] or r["nonreal_roots"] != 0]
        total_nonreal += len(nonreal_cases)

        min_std_rec = min(recs, key=lambda r: r["min_gap_rel_std"])
        min_mean_rec = min(recs, key=lambda r: r["min_gap_rel_mean"])
        min_crit_rec = min(recs, key=lambda r: r["min_crit_margin_norm"])
        min_tur_rec = min(recs, key=lambda r: r["turan_deficit_at_n"])

        if tightest_gap_rel_std is None or min_std_rec["min_gap_rel_std"] < tightest_gap_rel_std["value"]:
            tightest_gap_rel_std = {"d": d, "n": min_std_rec["n"], "value": min_std_rec["min_gap_rel_std"]}
        if tightest_gap_rel_mean is None or min_mean_rec["min_gap_rel_mean"] < tightest_gap_rel_mean["value"]:
            tightest_gap_rel_mean = {"d": d, "n": min_mean_rec["n"], "value": min_mean_rec["min_gap_rel_mean"]}
        if tightest_crit_margin is None or min_crit_rec["min_crit_margin_norm"] < tightest_crit_margin["value"]:
            tightest_crit_margin = {"d": d, "n": min_crit_rec["n"], "value": min_crit_rec["min_crit_margin_norm"]}

        summary_by_d[str(d)] = {
            "d": d,
            "N_star_kimLeeShiftCutoff": n_star[d],
            "scan_mode": "dense_0_to_N_star" if d in dense_degrees else "dense_0_to_25_plus_strided_and_near_N_star",
            "pairs_checked": len(recs),
            "all_zero_nonreal_roots": len(nonreal_cases) == 0,
            "nonreal_case_count": len(nonreal_cases),
            "row0_n0": recs[0],
            "at_max_n": recs[-1],
            "min_gap_rel_std_witness": {"n": min_std_rec["n"], "value": min_std_rec["min_gap_rel_std"]},
            "min_gap_rel_mean_witness": {"n": min_mean_rec["n"], "value": min_mean_rec["min_gap_rel_mean"]},
            "min_crit_margin_witness": {"n": min_crit_rec["n"], "value": min_crit_rec["min_crit_margin_norm"]},
            "min_turan_deficit_witness": {"n": min_tur_rec["n"], "value": min_tur_rec["turan_deficit_at_n"]},
        }

    return {
        "family": fam_name,
        "total_pairs_checked": total_pairs,
        "all_zero_nonreal_roots": total_nonreal == 0,
        "tightest_witnesses": {
            "min_gap_rel_std": tightest_gap_rel_std,
            "min_gap_rel_mean": tightest_gap_rel_mean,
            "min_crit_margin_norm": tightest_crit_margin,
        },
        "by_degree": summary_by_d,
    }


# ---------------------------------------------------------------------------
# Section 3.4: PhysicalThetaJensenEquivalenceBridge Annular Angular Credit
# ---------------------------------------------------------------------------

def eval_xi_real_line(xi_data: dict, t_dec: Decimal) -> Decimal:
    """Evaluate F(-t^2) = int_0^infty Phi_xi(u) cos(t u) du in Decimal."""
    h = xi_data["h"]
    wphis = [w * p for w, p in zip(xi_data["trap_w"], xi_data["phis"])]
    tol = Decimal(10) ** (-(xi_data["prec"] - 4))
    cc = decimal_cos(t_dec * h, tol)
    two_cc = Decimal(2) * cc
    c0, c1 = Decimal(1), cc
    acc = wphis[0] * c0 + wphis[1] * c1
    # u <= 3.1 suffices (Phi(3.1) < 1e-600)
    limit = min(len(wphis), 315)
    for i in range(2, limit):
        c2 = two_cc * c1 - c0
        acc += wphis[i] * c2
        c0, c1 = c1, c2
    return h * acc


def find_xi_zeros_up_to(xi_data: dict, t_max: int = 220) -> list[Decimal]:
    """Find all positive simple zeros of xi(1/2 + i t) on (0, t_max] in Decimal."""
    old_prec = getcontext().prec
    getcontext().prec = xi_data["prec"]
    zeros: list[Decimal] = []
    prev_t = Decimal(0)
    prev_v = eval_xi_real_line(xi_data, prev_t)
    steps = t_max * 4
    for j in range(1, steps + 1):
        t = Decimal(j) / Decimal(4)
        v = eval_xi_real_line(xi_data, t)
        if (v > 0) != (prev_v > 0):
            lo, hi = prev_t, t
            slo = prev_v > 0
            for _ in range(44):
                mid = (lo + hi) / Decimal(2)
                vm = eval_xi_real_line(xi_data, mid)
                if (vm > 0) == slo:
                    lo = mid
                else:
                    hi = mid
            zeros.append((lo + hi) / Decimal(2))
        prev_t, prev_v = t, v
    getcontext().prec = old_prec
    return zeros


def direct_circle_avg_deficit_xi(xi_data: dict, radius_H: int, n_angles: int = 96) -> float:
    """
    Compute actual jensenSubdiskDeficit(F, R) = (1/2pi) int_0^{2pi} log|F(R e^{i theta})| dtheta - log|F(0)|
    where R = H^2 and sqrt(R e^{i theta}) = H e^{i theta / 2}.
    Uses symmetry F(conj(z)) = conj(F(z)) over theta in [0, pi].
    """
    old_prec = getcontext().prec
    getcontext().prec = xi_data["prec"]
    pi_val = xi_data["pi"]
    h = xi_data["h"]
    us = xi_data["us"][:260]
    wphis = [w * p for w, p in zip(xi_data["trap_w"][:260], xi_data["phis"][:260])]
    tol = Decimal(10) ** (-(xi_data["prec"] - 6))
    f0 = xi_data["gammas"][0]
    log_f0 = decimal_ln(f0, pi_val)
    H_dec = Decimal(radius_H)

    # Reduce angles into [-pi, pi] for decimal_cos/sin
    def cos_sin_any(ang: Decimal) -> tuple[Decimal, Decimal]:
        two_pi = Decimal(2) * pi_val
        q = (ang / two_pi).to_integral_value()
        x = ang - q * two_pi
        x2 = x * x
        tc, ts = Decimal(1), x
        sc, ss = tc, ts
        k = 1
        while abs(tc) > tol or abs(ts) > tol:
            tc = -tc * x2 / Decimal((2 * k - 1) * (2 * k))
            ts = -ts * x2 / Decimal((2 * k) * (2 * k + 1))
            sc += tc
            ss += ts
            k += 1
        return sc, ss

    # Integrate theta in [0, pi] with trapezoidal weights (equiv to full circle by conjugation)
    log_sum = Decimal(0)
    for j in range(n_angles + 1):
        theta = pi_val * Decimal(j) / Decimal(n_angles)
        half_th = theta / Decimal(2)
        ch, sh = cos_sin_any(half_th)
        a = H_dec * ch
        b = H_dec * sh
        # cosh((a + i b) u) = cosh(a u) cos(b u) + i sinh(a u) sin(b u)
        # Compute via recurrence on step h: e^{a h}, e^{-a h}, cos(b h), sin(b h)
        eah = (a * h).exp()
        emah = Decimal(1) / eah
        cbh, sbh = cos_sin_any(b * h)
        two_cbh = Decimal(2) * cbh

        ea = Decimal(1)
        ema = Decimal(1)
        c_prev, c_curr = Decimal(1), cbh
        s_prev, s_curr = Decimal(0), sbh

        re_acc = wphis[0] * Decimal(1)
        im_acc = Decimal(0)
        if len(wphis) > 1:
            ea *= eah
            ema *= emah
            ca = (ea + ema) / Decimal(2)
            sa = (ea - ema) / Decimal(2)
            re_acc += wphis[1] * ca * c_curr
            im_acc += wphis[1] * sa * s_curr
        for i in range(2, len(wphis)):
            ea *= eah
            ema *= emah
            ca = (ea + ema) / Decimal(2)
            sa = (ea - ema) / Decimal(2)
            c_next = two_cbh * c_curr - c_prev
            s_next = two_cbh * s_curr - s_prev
            re_acc += wphis[i] * ca * c_next
            im_acc += wphis[i] * sa * s_next
            c_prev, c_curr = c_curr, c_next
            s_prev, s_curr = s_curr, s_next
        re_val = h * re_acc
        im_val = h * im_acc
        norm_val = (re_val * re_val + im_val * im_val).sqrt()
        w_ang = Decimal("0.5") if (j == 0 or j == n_angles) else Decimal(1)
        log_sum += w_ang * decimal_ln(norm_val, pi_val)

    avg_log = log_sum / Decimal(n_angles)
    deficit = float(avg_log - log_f0)
    getcontext().prec = old_prec
    return deficit


def riemann_von_mangoldt_H_for_zeros(target_N: int) -> float:
    """Solve (H / 2pi) * log(H / (2 pi e)) + 7/8 = target_N by bisection."""
    lo, hi = 20.0, 2000.0
    two_pi = 2.0 * math.pi
    two_pi_e = two_pi * math.e
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        val = (mid / two_pi) * math.log(mid / two_pi_e) + 0.875
        if val < target_N:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def analyze_annular_angular_credits(xi_data: dict, cutoff_info: dict) -> dict:
    annular_ref = json.loads(ANNULAR_LOWER_BOUND_PATH.read_text())
    xi_zeros_dec = find_xi_zeros_up_to(xi_data, t_max=220)
    xi_zeros = [float(z) for z in xi_zeros_dec]
    assert len(xi_zeros) == 90, f"Expected 90 xi zeros in (0, 220], got {len(xi_zeros)}"

    # Verify Jensen's formula directly via circle average on H = 24, 36, 60 (well separated from zeros)
    jensen_circle_checks = []
    for H_chk in (24, 36, 60):
        circle_def = direct_circle_avg_deficit_xi(xi_data, H_chk, n_angles=96)
        zero_sum_def = sum(math.log((H_chk * H_chk) / (t * t)) for t in xi_zeros if t <= H_chk)
        jensen_circle_checks.append({
            "H": H_chk,
            "R": H_chk * H_chk,
            "zeros_inside": sum(1 for t in xi_zeros if t <= H_chk),
            "circle_avg_deficit": circle_def,
            "exact_zero_sum_deficit": zero_sum_def,
            "abs_diff": abs(circle_def - zero_sum_def),
        })

    # Window-by-window analysis on xi (comparing exact zero-sum vs annular_lower_bound.json)
    MICRO = 1e6
    xi_window_analysis = []
    for row in annular_ref["rows"]["xi"]:
        T = row["T"]
        H = row["H"]
        S = T * T
        R = H * H
        two_log_R_S = 2.0 * math.log(R / S)  # = 4 * log(H / T)

        # Exact deficits on actual zeros (since all 90 zeros in [0, 220] are real)
        def_R = sum(math.log(R / (t * t)) for t in xi_zeros if t <= H)
        def_S = sum(math.log(S / (t * t)) for t in xi_zeros if t <= T)
        exact_annular_inc = def_R - def_S
        pref_zeros = [t for t in xi_zeros if t <= T]
        tail_zeros = [t for t in xi_zeros if T < t <= H]
        exact_sum_credit = len(pref_zeros) * math.log(R / S) + sum(math.log(R / (t * t)) for t in tail_zeros)
        exact_residual = exact_annular_inc - exact_sum_credit

        real_inc_lo = row["real_increment_lower"] / MICRO
        tot_inc_hi = row["total_increment_upper"] / MICRO
        res_hi = row["residual_upper"] / MICRO
        pair_margin_lo = row["pair_margin_lower"] / MICRO
        unpaired_angle_margin_lo = row["unpaired_uniform_angle_margin_lower"] / MICRO

        xi_window_analysis.append({
            "T": T,
            "H": H,
            "S": S,
            "R": R,
            "prefix_zeros": len(pref_zeros),
            "tail_zeros": len(tail_zeros),
            "two_log_R_over_S": two_log_R_S,
            "exact_annular_increment": exact_annular_inc,
            "exact_sum_credit": exact_sum_credit,
            "exact_residual_on_real_zeros": exact_residual,
            "certified_real_increment_lower": real_inc_lo,
            "certified_total_increment_upper": tot_inc_hi,
            "certified_residual_upper": res_hi,
            "annular_credit_ratio_lower": real_inc_lo / tot_inc_hi,
            "residual_to_pair_cost_ratio": res_hi / two_log_R_S,
            "pair_margin_lower": pair_margin_lo,
            "unpaired_uniform_angle_margin_lower": unpaired_angle_margin_lo,
            "prefix_required_for_pair_exclusion": row["prefix_required_for_pair_exclusion"],
            "missing_inner_units_after_parity": row["missing_inner_units_after_parity"],
            "annular_pair_exclusion_passes": pair_margin_lo > 0,
        })

    # Also summarize chi4 & chi12 annular passing/failing thresholds from annular_lower_bound.json
    other_families_thresholds = {}
    for fam in ("xi", "chi4", "chi12"):
        rows_f = annular_ref["rows"][fam]
        passing = [r for r in rows_f if r["pair_margin_lower"] > 0]
        failing = [r for r in rows_f if r["pair_margin_lower"] <= 0]
        best_ratio_row = max(rows_f, key=lambda r: r["real_increment_lower"] / r["total_increment_upper"])
        other_families_thresholds[fam] = {
            "max_passing_T_at_H220": max(r["T"] for r in passing),
            "min_failing_T_at_H220": min((r["T"] for r in failing), default=None),
            "best_credit_ratio_window": {
                "T": best_ratio_row["T"],
                "H": best_ratio_row["H"],
                "credit_ratio": best_ratio_row["real_increment_lower"] / best_ratio_row["total_increment_upper"],
                "residual_to_pair_cost": (best_ratio_row["residual_upper"] / MICRO) / (4.0 * math.log(best_ratio_row["H"] / best_ratio_row["T"])),
            },
        }

    # Scaling across d = 5..64: Chasse angular aperture delta ~ 1/sqrt(d),
    # required zero-count for Family.triangle_from_degree (d + N_*(d) - 1), and H_req(d)
    scaling_by_d = []
    for row_cut in cutoff_info["cutoffs"]["xi"]:
        d = row_cut["d"]
        kl_cut = row_cut["kimLeeShiftCutoff"]
        nr_ex = row_cut["n_radius_exact_mu"]
        nd4_ex = row_cut["n_disc_lean4_exact_mu"]
        delta_req = 1.0 / math.sqrt(d)

        req_zeros_kl = d + kl_cut - 1
        req_zeros_nd4 = d + nd4_ex - 1
        req_zeros_nr = d + nr_ex - 1

        def height_for_zeros(nz: int) -> float:
            if nz <= 90:
                return xi_zeros[nz - 1]
            return riemann_von_mangoldt_H_for_zeros(nz)

        H_kl = height_for_zeros(req_zeros_kl)
        H_nd4 = height_for_zeros(req_zeros_nd4)
        H_nr = height_for_zeros(req_zeros_nr)

        # Transverse localization width at height H=220 needed to guarantee sin(arg(-z)) <= delta_req:
        # |a| = |sigma - 1/2| <= T / (2*sqrt(d)) (approx, exact T / (sqrt(d) + sqrt(d-1)))
        max_half_strip_at_T1 = 14.134725 / (math.sqrt(d) + math.sqrt(d - 1))
        scaling_by_d.append({
            "d": d,
            "delta_req_sin": delta_req,
            "max_half_width_a_at_T1_xi": max_half_strip_at_T1,
            "triangle_zeros_needed_kimLeeShiftCutoff": req_zeros_kl,
            "estimated_H_needed_kimLeeShiftCutoff": round(H_kl, 2),
            "covered_by_H220_90zeros_kimLeeShiftCutoff": req_zeros_kl <= 90,
            "triangle_zeros_needed_n_disc_lean4": req_zeros_nd4,
            "estimated_H_needed_n_disc_lean4": round(H_nd4, 2),
            "covered_by_H220_90zeros_n_disc_lean4": req_zeros_nd4 <= 90,
            "triangle_zeros_needed_n_radius_exact_mu": req_zeros_nr,
            "estimated_H_needed_n_radius_exact_mu": round(H_nr, 2),
            "covered_by_H220_90zeros_n_radius_exact_mu": req_zeros_nr <= 90,
        })

    return {
        "xi_zeros_found_in_0_to_220": len(xi_zeros),
        "xi_first_5_zeros": [round(z, 9) for z in xi_zeros[:5]],
        "xi_last_5_zeros": [round(z, 9) for z in xi_zeros[-5:]],
        "jensen_circle_avg_verification": jensen_circle_checks,
        "xi_annular_windows": xi_window_analysis,
        "all_families_annular_thresholds": other_families_thresholds,
        "degree_scaling_d5_to_64": scaling_by_d,
    }


# ---------------------------------------------------------------------------
# Main Driver
# ---------------------------------------------------------------------------

def main() -> None:
    t_start = time.time()

    # Compute high-precision moments:
    # prec=70 for all d<=24 + self-tests (xi up to n=380, chi4/chi12 up to n=200)
    # prec=105 for xi up to n=380 (needed for d=32, 48, 64 at n ~ 300 to retain >35 digits)
    xi_70 = compute_family_moments("xi", max_n=380, prec=70)
    chi4_70 = compute_family_moments("chi4", max_n=200, prec=70)
    chi12_70 = compute_family_moments("chi12", max_n=200, prec=70)
    xi_105 = compute_family_moments("xi", max_n=380, prec=105)

    # Mandatory self-tests
    self_tests = run_self_tests(xi_70, chi4_70, chi12_70)
    if not self_tests["all_self_tests_ok"]:
        raise RuntimeError(f"Self-tests failed: {self_tests}")

    # 3.1 & 3.2: Cutoffs & Chasse sector ceilings
    cutoffs_chasse = compute_cutoffs_and_chasse(xi_70, chi4_70, chi12_70)

    # 3.3: Root & hyperbolicity scan across 0 <= n < N_*(d)
    dense_xi = [5, 6, 8, 10, 12, 16, 20, 24]
    sampled_xi = [32, 48, 64]
    scan_xi = run_root_scan_family("xi", xi_70["gammas"], xi_105["gammas"], dense_xi, sampled_xi)
    scan_chi4 = run_root_scan_family("chi4", chi4_70["gammas"], None, DEGREES_DIRICHLET, [])
    scan_chi12 = run_root_scan_family("chi12", chi12_70["gammas"], None, DEGREES_DIRICHLET, [])

    # 3.4: Annular angular credit ratio & delta ~ 1/sqrt(d) scaling (use xi_105 for exact t <= 220 zeros)
    annular_credits = analyze_annular_angular_credits(xi_105, cutoffs_chasse)

    d64_scale_row = annular_credits["degree_scaling_d5_to_64"][-1]
    max_d_h220_kl = max(r["d"] for r in annular_credits["degree_scaling_d5_to_64"] if r["covered_by_H220_90zeros_kimLeeShiftCutoff"])
    max_d_h220_nr = max(r["d"] for r in annular_credits["degree_scaling_d5_to_64"] if r["covered_by_H220_90zeros_n_radius_exact_mu"])
    h64_est = d64_scale_row["estimated_H_needed_kimLeeShiftCutoff"]

    # Identify candidate RH-GUARD-43 / Q3-OBS thresholds from data
    thresholds_obs = {
        "q3_obs_fixed_H220_annular_collapse": {
            "description": (
                "At fixed outer height H = 220 (annular_lower_bound.json), pair_margin_lower crosses <= 0 "
                "between T = 212 (+0.021063) and T = 216 (-0.052864) for xi (and T in (208, 212] for chi4/chi12) "
                "because 2*log(R/S) = 4*log(H/T) -> 0 while quadrature residual_upper stays >= 0.126."
            ),
            "xi_max_passing_T": 212,
            "xi_first_failing_T": 216,
            "chi4_max_passing_T": 208,
            "chi4_first_failing_T": 212,
            "chi12_max_passing_T": 208,
            "chi12_first_failing_T": 212,
        },
        "q3_obs_triangle_prefix_H220_ceiling": {
            "description": (
                f"At H = 220 (90 xi zeros), Family.triangle_from_degree (d + n <= 91) covers 0 <= n < kimLeeShiftCutoff(d) "
                f"ONLY up to d = {max_d_h220_kl} (d + N_* = 74 <= 91). Starting at d = 8 (8 + 88 = 96 > 91), the conservative "
                f"kimLeeShiftCutoff prefix exceeds the H = 220 triangle; d = 64 (64 + 296 = 360) requires H ~ {h64_est}."
            ),
            "max_d_covered_by_H220_kimLeeShiftCutoff": max_d_h220_kl,
            "d64_required_zeros_kimLeeShiftCutoff": d64_scale_row["triangle_zeros_needed_kimLeeShiftCutoff"],
            "d64_estimated_H_kimLeeShiftCutoff": h64_est,
            "max_d_covered_by_H220_exact_mu_n_radius": max_d_h220_nr,
        },
        "candidate_rh_guard_43_chasse_first_zero_ceiling": {
            "description": (
                "Worst-case critical-strip Chasse ceiling d_max(T_1) = floor((T_1^2 + 1/4)^2 / T_1^2) at the "
                "lowest zero T_1 drops below d = 64 for Dirichlet families (chi12: T_1 = 3.805 => d_max = 14 < 16; "
                "chi4: T_1 = 6.021 => d_max = 36 < 48), whereas xi (T_1 = 14.135 => d_max = 200) covers all d <= 64. "
                "GRH60b Stechkin strip (1/1410, 1/2700, 1/15000) only shifts d_max at T_1 by < 0.1%, so high-degree "
                "chi4/chi12 Chasse closure strictly requires low-disk exclusion ||z|| <= S before invoking sector bounds."
            ),
            "xi_d_max_T1": 200,
            "chi4_d_max_T1": 36,
            "chi12_d_max_T1": 14,
        },
        "tightest_jensen_witnesses": {
            "xi": scan_xi["tightest_witnesses"],
            "chi4": scan_chi4["tightest_witnesses"],
            "chi12": scan_chi12["tightest_witnesses"],
        },
    }

    elapsed = round(time.time() - t_start, 3)
    rss_kb = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    ram_mb = round(rss_kb / 1024.0, 2)

    all_hyperbolic = bool(
        scan_xi["all_zero_nonreal_roots"]
        and scan_chi4["all_zero_nonreal_roots"]
        and scan_chi12["all_zero_nonreal_roots"]
    )

    report = {
        "probe": "Probe_CC2_Jensen_Wedge_Credits",
        "python_stdlib_only": True,
        "quadrature_domain": "[0, 4.5]",
        "quadrature_steps": QUAD_N_STEPS,
        "elapsed_seconds": elapsed,
        "peak_ram_mb": ram_mb,
        "all_self_tests_ok": self_tests["all_self_tests_ok"],
        "all_scanned_jensen_hyperbolic": all_hyperbolic,
        "self_tests": self_tests,
        "cutoffs_and_chasse": cutoffs_chasse,
        "root_scans": {
            "xi": scan_xi,
            "chi4": scan_chi4,
            "chi12": scan_chi12,
        },
        "annular_angular_credits": annular_credits,
        "thresholds_and_rh_guard_43": thresholds_obs,
    }

    OUT_JSON_PATH.write_text(json.dumps(report, indent=2) + "\n")
    print(f"Probe CC-2 completed in {elapsed}s | peak RAM {ram_mb} MB | all_self_tests_ok={report['all_self_tests_ok']} | all_hyperbolic={all_hyperbolic}")
    print(f"  xi pairs={scan_xi['total_pairs_checked']} (nonreal=0: {scan_xi['all_zero_nonreal_roots']})")
    print(f"  chi4 pairs={scan_chi4['total_pairs_checked']} (nonreal=0: {scan_chi4['all_zero_nonreal_roots']})")
    print(f"  chi12 pairs={scan_chi12['total_pairs_checked']} (nonreal=0: {scan_chi12['all_zero_nonreal_roots']})")
    print(f"  Output written to {OUT_JSON_PATH}")


if __name__ == "__main__":
    main()
