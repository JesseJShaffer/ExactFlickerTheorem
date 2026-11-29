#!/usr/bin/env python3
"""
GRH59 Wave 2 Python Falsification & Constant-Derivation Probe (Researcher 2 Q3 Sweep):
Herglotz Critical-Point IFF, Schur-Cohn & Tier-A Growing Disk,
Chasse Sector & (D4) Conjugate-Conjugate Quartic, Kim-Lee Bessel Phase Concentration,
and Q3-OBS Sharpness Obstructions.

Strictly avoids float-to-int truncation / mpfr-to-int truncation per GEMINI.md.
Uses SymPy exact rationals/Sturm + mpmath (dps=50) high-precision verification.
"""

from __future__ import annotations

import json
import math
import time
from fractions import Fraction
from pathlib import Path

import mpmath as mp
from sympy import Poly, Rational, binomial, diff, expand, factorial as sp_factorial, oo, symbols

mp.mp.dps = 50

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PREFIX_NODES_PATH = ROOT / "research" / "PrefixGoal" / "finite_prefix_nodes.json"
DISK_MOMENTS48_PATH = ROOT / "research" / "PrefixGoal" / "disk_moments48.json"
OUT_JSON_PATH = HERE / "probe_grh59_q3_herglotz_chasse_kimlee_schurcohn.json"


# ---------------------------------------------------------------------------
# Shared Polynomial, Kernel, and Jensen Helpers
# ---------------------------------------------------------------------------

def convolve_exact(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def jensen_poly_coeffs_asc(gamma: list[Fraction], d: int, n: int) -> list[Fraction]:
    """Ascending coefficients [c_0, ..., c_d] of J^{d,n}(x) = sum_{k=0}^d C(d,k) gamma_{n+k} x^k."""
    return [Fraction(math.comb(d, k)) * gamma[n + k] for k in range(d + 1)]


def reciprocal_poly_asc(gamma: list[Fraction], d: int, n: int) -> list[Fraction]:
    """
    Ascending coefficients of A_{d,n}(t) = t^d J^{d,n}(1/t)
    = sum_{j=0}^d C(d, j) gamma_{n + d - j} t^j.
    Note: A'_{d,n}(t) = d * A_{d-1,n}(t).
    """
    return [Fraction(math.comb(d, j)) * gamma[n + d - j] for j in range(d + 1)]


def eval_asc(coeffs: list[Fraction] | list[mp.mpf], z) -> mp.mpc | mp.mpf:
    acc = coeffs[-1]
    for c in reversed(coeffs[:-1]):
        acc = acc * z + c
    return acc


def deriv_asc(coeffs: list[Fraction]) -> list[Fraction]:
    if len(coeffs) <= 1:
        return [Fraction(0)]
    return [Fraction(k) * coeffs[k] for k in range(1, len(coeffs))]


def integrate_zero_asc(coeffs: list[Fraction]) -> list[Fraction]:
    return [Fraction(0)] + [c / Fraction(k + 1) for k, c in enumerate(coeffs)]


def sturm_real_count_exact(coeffs_asc: list[Fraction]) -> tuple[int, int, bool]:
    """Return (degree, real_root_count_with_mult, is_squarefree) using exact SymPy."""
    T = symbols("t")
    rat_desc = [Rational(c.numerator, c.denominator) for c in reversed(coeffs_asc)]
    while len(rat_desc) > 1 and rat_desc[0] == 0:
        rat_desc.pop(0)
    p = Poly.from_list(rat_desc, gens=T)
    deg = int(p.degree())
    sqf_ok = bool(p.gcd(p.diff()).degree() == 0)
    real_cnt = sum(int(mult) * int(factor.count_roots(-oo, oo)) for factor, mult in p.sqf_list()[1])
    return deg, real_cnt, sqf_ok


def mp_roots_asc(coeffs_asc: list[Fraction] | list[mp.mpf]) -> list[mp.mpc]:
    """High-precision roots using mpmath.polyroots (expects descending order)."""
    desc = [mp.mpf(c.numerator) / mp.mpf(c.denominator) if isinstance(c, Fraction) else mp.mpf(c)
            for c in reversed(coeffs_asc)]
    while len(desc) > 1 and desc[0] == 0:
        desc.pop(0)
    if len(desc) <= 1:
        return []
    return mp.polyroots(desc, maxsteps=500, extraprec=100)


def count_nonreal_mp(roots: list[mp.mpc], imag_tol: mp.mpf = mp.mpf("1e-25")) -> int:
    return sum(1 for r in roots if abs(mp.im(r)) > imag_tol)


def phi_xi(u: mp.mpf) -> mp.mpf:
    x1 = mp.pi * mp.exp(2 * u)
    s = mp.mpf(0)
    for m in range(1, 60):
        x = x1 * (m * m)
        t = (4 * x * x - 6 * x) * mp.exp(-x)
        s += t
        if abs(t) < mp.mpf("1e-65"):
            break
    return 2 * mp.exp(u / 2) * s


def phi_chi4(u: mp.mpf) -> mp.mpf:
    x1 = (mp.pi / 4) * mp.exp(2 * u)
    s = mp.mpf(0)
    for k in range(80):
        m = 2 * k + 1
        t = ((-1) ** k) * m * mp.exp(-(m * m) * x1)
        s += t
        if abs(t) < mp.mpf("1e-65"):
            break
    return 4 * mp.exp(mp.mpf("1.5") * u) * s


def phi_chi12(u: mp.mpf) -> mp.mpf:
    x1 = (mp.pi / 12) * mp.exp(2 * u)
    s = mp.mpf(0)
    for m in range(1, 120):
        r = m % 12
        sgn = 1 if r in (1, 11) else (-1 if r in (5, 7) else 0)
        if not sgn:
            continue
        t = sgn * mp.exp(-(m * m) * x1)
        s += t
        if abs(t) < mp.mpf("1e-65"):
            break
    return 4 * mp.exp(mp.mpf("0.5") * u) * s


# ---------------------------------------------------------------------------
# Section 1: Herglotz Critical-Point IFF & Nonreal Root Monotonicity
# ---------------------------------------------------------------------------

def laguerre_deriv_poly_asc(m_minus_1: int, alpha: int = 0) -> list[Fraction]:
    """
    Hyperbolic polynomial P(t) = L_{m-1}^{(alpha)}(-t) * (-1)^{m-1} * (m-1)! (monic, simple negative real roots),
    whose derivative corresponds to shifted Laguerre (so Laguerre derivatives are also of this form).
    """
    # L_k^{(alpha)}(x) = sum_{j=0}^k (-1)^j C(k+alpha, k-j) x^j / j!
    # Put x = -t, multiply by k! so coefficients are positive rationals and monic.
    k = m_minus_1
    kf = Fraction(math.factorial(k))
    return [kf * Fraction(math.comb(k + alpha, k - j), math.factorial(j)) for j in range(k + 1)]


def chebyshev_deriv_poly_asc(n_cheb: int) -> list[Fraction]:
    """T'_n(t) = n U_{n-1}(t), degree n-1, simple real roots in (-1, 1)."""
    # T_0 = 1, T_1 = t, T_k = 2t T_{k-1} - T_{k-2}
    t0 = [Fraction(1)]
    t1 = [Fraction(0), Fraction(1)]
    for _ in range(2, n_cheb + 1):
        nxt = [Fraction(0)] + [Fraction(2) * c for c in t1]
        for j, c in enumerate(t0):
            nxt[j] -= c
        t0, t1 = t1, nxt
    return deriv_asc(t1)


def verify_herglotz_on_poly(name: str, P_asc: list[Fraction], actual_c: Fraction | None = None) -> dict:
    """
    Given hyperbolic P(t) of degree m-1 with simple real roots, set B(t) = m * int_0^t P(s) ds
    and F_c(t) = B(t) + c. Verify:
      1. Partial fraction F_c(z)/P(z) = z + b + sum h_r/(z - r), h_r = F_c(r)/P'(r)
      2. Im(F_c(z)/P(z)) > 0 on Im(z) > 0 <=> h_r <= 0 for all r
      3. Nonreal root deficit b(F_c) = 2 * #{r : P(r)=0, F_c(r) P'(r) > 0}
    """
    m = len(P_asc)  # deg(P) + 1 = deg(F_c)
    degP, realP, sqfP = sturm_real_count_exact(P_asc)
    assert degP == m - 1 and realP == m - 1 and sqfP, f"{name}: P must have simple real roots"

    P_prime = deriv_asc(P_asc)
    B_asc = [Fraction(m) * c for c in integrate_zero_asc(P_asc)]
    # Exact b = a_{m-2} / ((m-1) * a_{m-1}) when degP >= 1 (if m-1 == 1, b = a_0 / a_1? Check!)
    # Wait: if P(t) = a_1 t + a_0 (m=2), B(t) = 2(a_1 t^2/2 + a_0 t) = a_1 t^2 + 2 a_0 t.
    # (t + b)(a_1 t + a_0) = a_1 t^2 + (a_0 + b a_1) t + b a_0.
    # Matching t^1 coeff: 2 a_0 = a_0 + b a_1 => b = a_0 / a_1 = a_{m-2} / ((m-1) a_{m-1}) with m=2!
    old_dps = mp.mp.dps
    mp.mp.dps = 80
    # Evaluate B(r) and P'(r) at mpmath precision
    B_mp = [mp.mpf(c.numerator) / mp.mpf(c.denominator) for c in B_asc]
    P_mp = [mp.mpf(c.numerator) / mp.mpf(c.denominator) for c in P_asc]
    Pp_mp = [mp.mpf(c.numerator) / mp.mpf(c.denominator) for c in P_prime]
    a_top = P_mp[-1]
    a_sub = P_mp[-2]
    b_shift = a_sub / (mp.mpf(m - 1) * a_top)
    roots_P = sorted([mp.re(r) for r in mp_roots_asc(P_asc)])
    assert len(roots_P) == m - 1

    lower_cuts = []
    upper_cuts = []
    for r in roots_P:
        Br = eval_asc(B_mp, r)
        Ppr = eval_asc(Pp_mp, r)
        if Ppr < 0:
            lower_cuts.append(-Br)
        else:
            upper_cuts.append(-Br)

    c_lo = max(lower_cuts) if lower_cuts else None
    c_hi = min(upper_cuts) if upper_cuts else None
    interval_nonempty = (c_lo is None or c_hi is None or c_lo <= c_hi)

    # Choose test c values: admissible + violating
    test_cs: list[tuple[str, Fraction]] = []
    if c_lo is not None and c_hi is not None:
        mid_mp = (c_lo + c_hi) / 2
        # Convert cleanly using Fraction from exact decimal string at 25 digits
        mid_frac = Fraction(mp.nstr(mid_mp, 25))
        test_cs.append(("admissible_mid", mid_frac))
        span = max(mp.mpf(1), abs(c_hi - c_lo))
        test_cs.append(("below_c_lo", Fraction(mp.nstr(c_lo - span / 2 - 1, 20))))
        test_cs.append(("above_c_hi", Fraction(mp.nstr(c_hi + span / 2 + 1, 20))))
    elif c_lo is not None:
        test_cs.append(("admissible_above", Fraction(mp.nstr(c_lo + 1, 20))))
        test_cs.append(("below_c_lo", Fraction(mp.nstr(c_lo - 1, 20))))
    elif c_hi is not None:
        test_cs.append(("admissible_below", Fraction(mp.nstr(c_hi - 1, 20))))
        test_cs.append(("above_c_hi", Fraction(mp.nstr(c_hi + 1, 20))))

    if actual_c is not None:
        test_cs.append(("actual_c", actual_c))

    max_pf_err = mp.mpf(0)
    all_iff_ok = True
    all_deficit_ok = True
    probe_pts = [mp.mpc("0.3", "0.7"), mp.mpc("-1.2", "1.5"), mp.mpc("2.1", "0.4"), mp.mpc("-0.4", "3.0")]
    case_records = []

    for label, c_val in test_cs:
        Fc_asc = [B_asc[0] + c_val] + B_asc[1:]
        Fc_mp = [mp.mpf(x.numerator) / mp.mpf(x.denominator) for x in Fc_asc]

        h_vals = []
        missed = 0
        for r in roots_P:
            Fcr = eval_asc(Fc_mp, r)
            Ppr = eval_asc(Pp_mp, r)
            hr = Fcr / Ppr
            h_vals.append(hr)
            if Fcr * Ppr > 0:
                missed += 1

        all_hr_nonpos = all(h <= mp.mpf("1e-35") for h in h_vals)

        # Partial fraction identity check on probe points in Im(z) > 0
        min_im_uhp = mp.inf
        for z in probe_pts:
            lhs = eval_asc(Fc_mp, z) / eval_asc(P_mp, z)
            rhs = z + b_shift + sum(hr / (z - r) for hr, r in zip(h_vals, roots_P))
            err = abs(lhs - rhs) / max(mp.mpf(1), abs(lhs))
            if err > max_pf_err:
                max_pf_err = err
            if mp.im(lhs) < min_im_uhp:
                min_im_uhp = mp.im(lhs)

        # If some h_r > 0, test Im(F_c/P) < 0 near that pole in UHP
        uhp_neg_witness_found = False
        if not all_hr_nonpos:
            for hr, r in zip(h_vals, roots_P):
                if hr > mp.mpf("1e-25"):
                    eps = min(mp.mpf("1e-6"), abs(hr) / (10 * max(mp.mpf(1), abs(b_shift))))
                    z_near = mp.mpc(r, eps)
                    im_near = mp.im(eval_asc(Fc_mp, z_near) / eval_asc(P_mp, z_near))
                    if im_near < 0:
                        uhp_neg_witness_found = True
                    break
            iff_ok = uhp_neg_witness_found
        else:
            iff_ok = (min_im_uhp > 0)

        # Root deficit: both exact Sturm and numerical mpmath.polyroots
        roots_Fc = mp_roots_asc(Fc_asc)
        b_num = count_nonreal_mp(roots_Fc)
        degF, realF, _ = sturm_real_count_exact(Fc_asc)
        b_sturm = degF - realF
        deficit_ok = (b_num == 2 * missed) and (b_sturm == 2 * missed)

        all_iff_ok = all_iff_ok and iff_ok
        all_deficit_ok = all_deficit_ok and deficit_ok
        case_records.append({
            "label": label,
            "all_hr_nonpos": all_hr_nonpos,
            "missed_extrema": missed,
            "b_num": b_num,
            "b_sturm": b_sturm,
            "iff_ok": iff_ok,
            "deficit_ok": deficit_ok,
        })

    actual_margin = None
    if actual_c is not None:
        ac_mp = mp.mpf(actual_c.numerator) / mp.mpf(actual_c.denominator)
        lo_m = float((ac_mp - c_lo) / ac_mp) if c_lo is not None else None
        hi_m = float((c_hi - ac_mp) / ac_mp) if c_hi is not None else None
        actual_margin = {"rel_above_c_lo": lo_m, "rel_below_c_hi": hi_m}

    mp.mp.dps = old_dps
    return {
        "name": name,
        "degree_F": m,
        "interval_nonempty": interval_nonempty,
        "max_partial_fraction_rel_err": float(max_pf_err),
        "all_iff_ok": bool(all_iff_ok and (max_pf_err < mp.mpf("1e-35"))),
        "all_deficit_ok": all_deficit_ok,
        "actual_margin": actual_margin,
        "cases": case_records,
    }


def run_section1(xi_gamma: list[Fraction]) -> dict:
    # 1a. Herglotz checks on Laguerre, Chebyshev derivatives, and xi row-0 d=2..13
    herglotz_results = []
    for k, alpha in [(2, 0), (3, 1), (4, 2), (5, 0)]:
        herglotz_results.append(verify_herglotz_on_poly(f"Laguerre_L{k}^({alpha})", laguerre_deriv_poly_asc(k, alpha)))
    for n_c in [3, 4, 5, 6]:
        herglotz_results.append(verify_herglotz_on_poly(f"Chebyshev_T{n_c}_prime", chebyshev_deriv_poly_asc(n_c)))
    for d in range(2, 14):
        P_xi = reciprocal_poly_asc(xi_gamma, d - 1, 0)
        herglotz_results.append(verify_herglotz_on_poly(f"xi_row0_d{d}", P_xi, actual_c=xi_gamma[d]))

    # 1b. IBP Associated-Laguerre critical-address integral identity check for xi (m=2..5, n=0,1)
    ibp_checks = []
    for n in [0, 1]:
        # Compute high-precision moments M_k = int u^{2k} phi_xi(u) du
        moms = [mp.quad(lambda u, kk=k: u ** (2 * kk) * phi_xi(u), [0, 0.5, 1, 1.5, 2, 3, 5]) for k in range(8)]
        gamma_mp = [mp.factorial(k) / mp.factorial(2 * k) * moms[k] for k in range(8)]
        an = mp.factorial(n) / mp.factorial(2 * n)
        b_param = mp.mpf(2 * n + 1) / 2
        for m in range(2, 6):
            # Take a critical point t of A_{m-1, n}
            A_prev_mp = [mp.mpf(math.comb(m - 1, j)) * gamma_mp[n + (m - 1) - j] for j in range(m)]
            crit_roots = sorted([mp.re(r) for r in mp_roots_asc(A_prev_mp)])
            t_crit = crit_roots[0]
            A_m_mp = [mp.mpf(math.comb(m, j)) * gamma_mp[n + m - j] for j in range(m + 1)]
            lhs = (m + b_param - 1) * eval_asc(A_m_mp, t_crit) / (an * (t_crit ** m))

            # Q_{m-1}(y) = 1F1(-(m-1); b; y)
            def Q_prev(y, deg=m - 1, bp=b_param):
                s = mp.mpf(1)
                term = mp.mpf(1)
                for j in range(deg):
                    term *= mp.mpf(-(deg - j)) * y / ((bp + j) * (j + 1))
                    s += term
                return s

            def phi_xi_deriv(u):
                h = mp.mpf("1e-7")
                return (phi_xi(u + h) - phi_xi(u - h)) / (2 * h)

            def integrand(u):
                y = u * u / (4 * abs(t_crit))
                return (u ** (2 * n)) * (y * phi_xi(u) + (u / 2) * phi_xi_deriv(u)) * Q_prev(y)

            rhs = -mp.quad(integrand, [0, 0.5, 1, 1.5, 2, 3, 5])
            rel_err = abs(lhs - rhs) / max(mp.mpf(1), abs(lhs))
            ibp_checks.append({"n": n, "m": m, "rel_err": float(rel_err), "ok": rel_err < mp.mpf("1e-12")})

    # 1c. Q3-OBS persistent pair F(z) = (1 + z^2) cosh(sqrt(z)): b(d, 0) = 2 for d=2..20, and monotonicity for n=0..3
    gamma_persist = [
        Fraction(math.factorial(k), math.factorial(2 * k))
        + (Fraction(math.factorial(k), math.factorial(2 * k - 4)) if k >= 2 else Fraction(0))
        for k in range(26)
    ]
    persist_row0 = {}
    persist_mono_ok = True
    for n in range(4):
        prev_b = 0
        for d in range(2, 21):
            coeffs = jensen_poly_coeffs_asc(gamma_persist, d, n)
            deg, real_cnt, sqf = sturm_real_count_exact(coeffs)
            b_dn = deg - real_cnt
            if n == 0:
                persist_row0[str(d)] = {"b": b_dn, "sqf": sqf}
                if b_dn != 2 or not sqf:
                    persist_mono_ok = False
            if b_dn < prev_b or b_dn > 2:
                persist_mono_ok = False
            prev_b = b_dn

    # 1d. Off-line 2-pair quartet-perturbed cosh(sqrt(z)): ((z+1)^2 + 1)((z+3)^2 + 4) cosh(sqrt(z)), nu_0 = 4
    # Quartic Q(z) = (z^2 + 2z + 2)(z^2 + 6z + 13) = 26 + 38z + 27z^2 + 8z^3 + z^4
    q_factor = [Fraction(26), Fraction(38), Fraction(27), Fraction(8), Fraction(1)]
    gamma_quartet = []
    for k in range(50):
        ak = Fraction(0)
        for j, qj in enumerate(q_factor):
            if k >= j:
                ak += qj * Fraction(1, math.factorial(2 * (k - j)))
        gamma_quartet.append(Fraction(math.factorial(k)) * ak)

    quartet_table = {}
    quartet_mono_ok = True
    # Compute nu_n for n=0..4 on F_quartet via numerical root-finding on degree-45 Taylor truncation
    # (for order 1/2 entire function, zeros inside |z|<=20 converge rapidly)
    nu_by_n = {}
    for n in range(5):
        taylor_n = [gamma_quartet[n + k] / Fraction(math.factorial(k)) for k in range(25)]
        roots_Fn = [r for r in mp_roots_asc(taylor_n) if abs(r) < 12]
        nu_n = count_nonreal_mp(roots_Fn)
        nu_by_n[str(n)] = nu_n
        prev_b = 0
        row_b = []
        for d in range(2, 21):
            coeffs = jensen_poly_coeffs_asc(gamma_quartet, d, n)
            deg, real_cnt, _ = sturm_real_count_exact(coeffs)
            b_dn = deg - real_cnt
            if b_dn < prev_b or b_dn > nu_n:
                quartet_mono_ok = False
            prev_b = b_dn
            row_b.append(b_dn)
        quartet_table[str(n)] = {"nu_n": nu_n, "b_d2_to_20": row_b}
    if nu_by_n["0"] != 4 or quartet_table["0"]["b_d2_to_20"][-1] != 4:
        quartet_mono_ok = False

    herglotz_ok = all(r["all_iff_ok"] and r["all_deficit_ok"] and r["interval_nonempty"] for r in herglotz_results)
    ibp_ok = all(r["ok"] for r in ibp_checks)
    ok = herglotz_ok and ibp_ok and persist_mono_ok and quartet_mono_ok
    return {
        "ok": ok,
        "herglotz_iff_and_deficit_ok": herglotz_ok,
        "herglotz_cases_count": len(herglotz_results),
        "herglotz_xi_d13_margin": herglotz_results[-1]["actual_margin"],
        "herglotz_sample_checks": [
            {
                "name": r["name"],
                "degree_F": r["degree_F"],
                "max_pf_rel_err": r["max_partial_fraction_rel_err"],
                "all_iff_ok": r["all_iff_ok"],
                "all_deficit_ok": r["all_deficit_ok"],
            }
            for r in herglotz_results
        ],
        "ibp_laguerre_identity_ok": ibp_ok,
        "ibp_max_rel_err": max(r["rel_err"] for r in ibp_checks),
        "q3_obs_persistent_pair_ok": persist_mono_ok,
        "q3_obs_persistent_pair_b_d2_to_20": {d: persist_row0[d]["b"] for d in persist_row0},
        "quartet_perturbed_mono_ok": quartet_mono_ok,
        "quartet_nu_and_b": quartet_table,
    }


# ---------------------------------------------------------------------------
# Section 2: Schur-Cohn (1917/1922) & Tier-A Effective Growing Disk (d >= 88^B)
# ---------------------------------------------------------------------------

def schur_cohn_disk_count(coeffs_asc: list[Fraction]) -> int:
    """
    Exact rational/integer Schur-Cohn unit-disk zero count using p*(w) = w^m p(1/w).
    Strict pivots |b_0| != |b_m| throughout.
    """
    den = math.lcm(*(c.denominator for c in coeffs_asc))
    row = [c.numerator * (den // c.denominator) for c in coeffs_asc]
    while len(row) > 1 and row[-1] == 0:
        row.pop()
    inside = 0
    while len(row) > 1:
        b0, bm = row[0], row[-1]
        if abs(b0) == abs(bm):
            raise ValueError("Schur-Cohn tied pivot encountered")
        if abs(b0) < abs(bm):
            # b_m p - b_0 p* has zero constant term -> divide by w
            row = [bm * a - b0 * b for a, b in zip(row, reversed(row))][1:]
            inside += 1
        else:
            # b_0 p - b_m p* has zero leading w^m term
            row = [b0 * a - bm * b for a, b in zip(row, reversed(row))][:-1]
        while len(row) > 1 and row[-1] == 0:
            row.pop()
        g = math.gcd(*row)
        if g > 1:
            row = [x // g for x in row]
    if row[0] == 0:
        raise ValueError("Degenerate Schur-Cohn remainder")
    return inside


def tail_bound_f(fam: str, radius: Fraction, a_coeffs: list[tuple[Fraction, Fraction]]) -> Fraction:
    conductor = {"xi": 1, "chi4": 4, "chi12": 12}[fam]
    parity = 1 if fam == "chi4" else 0
    # Machin lower bound for pi
    def arc(q: int, terms: int) -> Fraction:
        return sum(Fraction((-1) ** k, (2 * k + 1) * q ** (2 * k + 1)) for k in range(terms))
    pi_lo = Fraction(3141592653, 10 ** 9)
    assert 16 * arc(5, 8) - 4 * arc(239, 3) > pi_lo

    best = None
    for s in range(6 + parity, 65, 2):
        power = (s + parity) // 2
        y = Fraction(2 * s - 1, 2) ** 2
        if y <= radius:
            continue
        upper = (Fraction(conductor) / pi_lo) ** power * Fraction(math.factorial(power - 1))
        upper *= 1 + Fraction(1, 2 ** s) * (1 + Fraction(2, s - 1))
        if fam == "xi":
            upper *= Fraction(s * (s - 1), 2)
        residual = upper - sum(lo * (y ** k) for k, (lo, _) in enumerate(a_coeffs))
        assert residual > 0
        cand = residual * (radius / y) ** len(a_coeffs)
        if best is None or cand < best:
            best = cand
    assert best is not None
    return best


def run_section2() -> dict:
    # 2a. Synthetic Schur-Cohn cross-checks against exact roots (real + complex)
    synth_cases = [
        # (w - 1/2)(w - 3)(w^2 + 1/4) -> roots: 1/2 (in), 3 (out), +-i/2 (2 in) => 3 inside (no reciprocal pairs)
        convolve_exact([Fraction(-1, 2), Fraction(1)],
                       convolve_exact([Fraction(-3), Fraction(1)], [Fraction(1, 4), Fraction(0), Fraction(1)])),
        # (w + 1/3)^2 (w^2 + 2w + 5) -> roots: -1/3 (mult 2, in), -1 +- 2i (out) => 2 inside
        convolve_exact([Fraction(1, 9), Fraction(2, 3), Fraction(1)], [Fraction(5), Fraction(2), Fraction(1)]),
        # (2w + 1)(3w^2 + w + 4) -> roots: -1/2 (in), (-1 +- i sqrt(47))/6 (|w|^2 = 4/3 > 1, out) => 1 inside
        convolve_exact([Fraction(1), Fraction(2)], [Fraction(4), Fraction(1), Fraction(3)]),
    ]
    synth_expected = [3, 2, 1]
    synth_ok = True
    for coeffs, exp_cnt in zip(synth_cases, synth_expected):
        sc = schur_cohn_disk_count(coeffs)
        mp_in = sum(1 for r in mp_roots_asc(coeffs) if abs(r) < 1)
        if sc != exp_cnt or mp_in != exp_cnt:
            synth_ok = False

    # 2b. Reciprocal Jensen polynomials & homotopy boundary checks on xi, chi4, chi12
    low = json.loads(PREFIX_NODES_PATH.read_text())
    low_scale = low["scale"]
    high = json.loads(DISK_MOMENTS48_PATH.read_text())
    scale = 2 ** 480
    charts = {
        "xi": [(240, 0, False, 1), (480, 145, True, 2), (650, 205, True, 3), (965, 392, True, 4)],
        "chi4": [(45, 0, False, 1), (110, 0, False, 2), (174, 0, True, 3), (282, 80, True, 4), (350, 85, True, 5), (470, 142, True, 6)],
        "chi12": [(24, 0, False, 1), (52, 0, False, 2), (84, 0, True, 3), (135, 28, True, 4), (180, 35, True, 5), (245, 55, True, 6), (290, 68, True, 7)],
    }
    homotopy_ok = True
    homotopy_records = []
    anchor = 13
    for fam, specs in charts.items():
        for radius, shrink, extended, expected_cnt in specs:
            raw_boxes, raw_scale = (high[fam], scale) if extended else (low["boxes"][fam], low_scale)
            a_boxes = [(Fraction(lo, raw_scale * math.factorial(k)), Fraction(hi, raw_scale * math.factorial(k)))
                       for k, (lo, hi) in enumerate(raw_boxes)]
            mids = [(lo + hi) / 2 for lo, hi in a_boxes]
            err = tail_bound_f(fam, Fraction(radius), a_boxes)
            err += sum((hi - lo) * (Fraction(radius) ** k) / 2 for k, (lo, hi) in enumerate(a_boxes))
            # Build P(v, w) at v = 0 (infinite degree) and v = 1 (degree 13)
            p_v0 = [mids[k] * (Fraction(radius) ** k) for k in range(len(mids))]
            p_v1 = []
            weight = Fraction(1)
            for k in range(anchor + 1):
                p_v1.append(mids[k] * weight * (Fraction(radius - shrink) ** k))
                weight *= Fraction(anchor - k, anchor)
            sc0 = schur_cohn_disk_count(p_v0)
            sc1 = schur_cohn_disk_count(p_v1)
            # Sturm check on (-1, 1) for v = 1
            T = symbols("t")
            poly1 = Poly.from_list([Rational(c.numerator, c.denominator) for c in reversed(p_v1)], gens=T)
            sturm1 = int(poly1.count_roots(-1, 1))
            # Homotopy boundary check |P(v, e^{i theta})| > B on sampled (v, theta)
            old_dps = mp.mp.dps
            mp.mp.dps = 25
            err_mp = mp.mpf(err.numerator) / mp.mpf(err.denominator)
            min_margin = mp.inf
            for vi in range(0, 6):
                v_frac = Fraction(vi, 5)
                r_v = Fraction(radius) - Fraction(shrink) * v_frac
                row_v = []
                w_v = Fraction(1)
                for k, mk in enumerate(mids):
                    row_v.append(mk * w_v * (r_v ** k))
                    w_v *= (1 - Fraction(k, anchor) * v_frac)
                row_mp = [mp.mpf(c.numerator) / mp.mpf(c.denominator) for c in row_v]
                for ti in range(0, 33):
                    theta = mp.pi * ti / 32
                    z_unit = mp.exp(mp.mpc(0, theta))
                    margin = abs(eval_asc(row_mp, z_unit)) - err_mp
                    if margin < min_margin:
                        min_margin = margin
            mp.mp.dps = old_dps
            ok_item = bool(sc0 == expected_cnt and sc1 == expected_cnt and sturm1 == expected_cnt and min_margin > 0)
            homotopy_ok = homotopy_ok and ok_item
            homotopy_records.append({
                "family": fam,
                "radius": radius,
                "shrink": shrink,
                "extended_packet": extended,
                "expected": expected_cnt,
                "sc_v0": sc0,
                "sc_v1": sc1,
                "sturm_v1": sturm1,
                "min_boundary_margin": float(min_margin),
                "ok": ok_item,
            })

    # 2c. Tier-A [Y, 2Y] radius averaging & d >= 88^B inequality constants (B = 1..5)
    old_dps = mp.mp.dps
    mp.mp.dps = 25
    max_avg_integral = mp.mpf(0)
    for idx in range(1, 21):
        u = mp.mpf(idx) / 5  # 0.2 .. 4.0
        pts = sorted(set([mp.mpf(1), mp.mpf(2)] + [x for x in [u, mp.mpf(0), 2 * u] if 1 < x < 2]))
        val = mp.quad(lambda t, uu=u: max(mp.mpf(0), mp.log(uu / abs(t - uu))) if abs(t - uu) > 0 else mp.mpf(0), pts)
        if val > max_avg_integral:
            max_avg_integral = val
    mp.mp.dps = old_dps
    avg_bound = 1 + mp.log(8)
    avg_bound_ok = bool(max_avg_integral <= avg_bound + mp.mpf("1e-12"))

    base_32e = 32 * mp.e
    tier_a_margins = []
    tier_a_ok = avg_bound_ok and (base_32e < 88)
    for B in range(1, 6):
        d_thresh = 88 ** B
        lhs = (16 * mp.e) ** (-B)
        rhs = mp.mpf(2 ** B) / mp.mpf(d_thresh)  # (2/88)^B = 44^{-B}
        margin = lhs - rhs
        ok_b = margin > 0
        tier_a_ok = tier_a_ok and ok_b
        tier_a_margins.append({
            "B": B,
            "d_88_pow_B": d_thresh,
            "16e_neg_B": float(lhs),
            "2B_over_d": float(rhs),
            "margin": float(margin),
            "ok": bool(ok_b),
        })

    # Concrete Tier-A partial restoration test at d = 88^B:
    # F(z) = (1 + z/6)(1 + z/8)((1 + z/4)^2 + (z/4)^2) -> left-cone zeros at -6, -8, -2 +- 2i
    # Check at Y = 1: B from F(8Y)/F(0) <= 2^B, verify b_{|z|<=Y}(H_d) <= b_{|z|<2Y}(F)
    F_test = convolve_exact([Fraction(1), Fraction(1, 6)],
                            convolve_exact([Fraction(1), Fraction(1, 8)], [Fraction(1), Fraction(1, 2), Fraction(1, 8)]))
    Y_test = Fraction(1)
    F_8Y = sum(c * ((8 * Y_test) ** k) for k, c in enumerate(F_test))
    B_test = 1
    while 2 ** B_test < F_8Y:
        B_test += 1
    d_test = 88 ** B_test
    # H_d(z) = sum C(d,k)/d^k * (k! a_k) z^k -> coeff of z^k is a_k * prod_{j=0}^{k-1}(1 - j/d)
    H_test = []
    w = Fraction(1)
    for k, ak in enumerate(F_test):
        H_test.append(ak * w)
        w *= Fraction(d_test - k, d_test)
    roots_H = mp_roots_asc(H_test)
    b_H_Y = sum(1 for r in roots_H if abs(r) <= 1 and abs(mp.im(r)) > mp.mpf("1e-25"))
    roots_F = mp_roots_asc(F_test)
    b_F_2Y = sum(1 for r in roots_F if abs(r) < 2 and abs(mp.im(r)) > mp.mpf("1e-25"))
    tier_a_restoration_ok = (b_H_Y <= b_F_2Y) and (len(roots_H) == len(F_test) - 1)

    # 2d. Q3-OBS fixed-anchor N_disk <= A ceiling (failed charts xi 1125-440v & chi4 435-110v)
    failed_charts = []
    for fam, rad, sh, exp_pair in [("xi", 1125, 440, (6, 5)), ("chi4", 435, 110, (5, 6))]:
        a_boxes = [(Fraction(lo, scale * math.factorial(k)), Fraction(hi, scale * math.factorial(k)))
                   for k, (lo, hi) in enumerate(high[fam])]
        mids = [(lo + hi) / 2 for lo, hi in a_boxes]
        p0 = [mids[k] * (Fraction(rad) ** k) for k in range(len(mids))]
        w1 = Fraction(1)
        p1 = []
        for k in range(anchor + 1):
            p1.append(mids[k] * w1 * (Fraction(rad - sh) ** k))
            w1 *= Fraction(anchor - k, anchor)
        c0 = schur_cohn_disk_count(p0)
        c1 = schur_cohn_disk_count(p1)
        failed_charts.append({"family": fam, "v0_count": c0, "v1_count": c1, "matches_obs": (c0, c1) == exp_pair})

    ok = synth_ok and homotopy_ok and tier_a_ok and tier_a_restoration_ok and all(fc["matches_obs"] for fc in failed_charts)
    return {
        "ok": ok,
        "schur_cohn_synthetic_ok": synth_ok,
        "homotopy_certified_disks_ok": homotopy_ok,
        "homotopy_disk_count": len(homotopy_records),
        "homotopy_records": homotopy_records,
        "radius_averaging_max": float(max_avg_integral),
        "radius_averaging_bound_1_plus_log8": float(avg_bound),
        "base_32e": float(base_32e),
        "tier_a_margins_B1_to_5": tier_a_margins,
        "tier_a_restoration_test": {
            "B": B_test,
            "d": d_test,
            "b_H_in_Y": b_H_Y,
            "b_F_in_2Y": b_F_2Y,
            "ok": tier_a_restoration_ok,
        },
        "q3_obs_fixed_anchor_failed_charts": failed_charts,
    }


# ---------------------------------------------------------------------------
# Section 3: Chasse Sector Theorem & Conjugate-Conjugate Quartic (D4)
# ---------------------------------------------------------------------------

def run_section3() -> dict:
    # 3a. Chasse Sector Theorem: 1 <= d <= floor(1/sin^2 delta) + sharpness
    sector_cases = []
    # Exact rational tan(delta) cases so everything in Sturm is 100% exact!
    # tan^2(delta) = p/q => sin^2(delta) = p/(p+q) => 1/sin^2(delta) = 1 + q/p
    exact_angles = [
        ("tan2=1/3 (delta=pi/6)", Fraction(1, 3)),      # 1/sin^2 = 4 (exact integer boundary)
        ("tan2=1/5", Fraction(1, 5)),                   # 1/sin^2 = 6
        ("tan2=1/6", Fraction(1, 6)),                   # 1/sin^2 = 7
        ("tan2=2/9", Fraction(2, 9)),                   # 1/sin^2 = 5.5 -> floor 5 (non-integer)
        ("tan2=1/8", Fraction(1, 8)),                   # 1/sin^2 = 9
    ]
    chasse_ok = True
    for label, tan2 in exact_angles:
        d_floor = 1 + (tan2.denominator // tan2.numerator)  # floor(1 + 1/tan2) = floor(1/sin^2)
        is_exact_int = (tan2.denominator % tan2.numerator == 0)
        # Single quadratic (z + 1)^2 + tan2 = (1 + tan2) + 2z + z^2 => gamma = [1+tan2, 2, 2, 0, ...]
        gamma_q = [1 + tan2, Fraction(2), Fraction(2)] + [Fraction(0)] * 15
        for d in range(1, d_floor + 1):
            deg, real_cnt, _ = sturm_real_count_exact(jensen_poly_coeffs_asc(gamma_q, d, 0))
            if real_cnt != deg:
                chasse_ok = False
        # Sharpness past floor(1/sin^2 delta): at d = d_floor + 1 it MUST have nonreal roots
        deg_over, real_over, _ = sturm_real_count_exact(jensen_poly_coeffs_asc(gamma_q, d_floor + 1, 0))
        sharp_ok = bool(real_over < deg_over)
        chasse_ok = chasse_ok and sharp_ok

        # Multi-factor degree-6 polynomial with 2 left-sector quadratics (same angle delta) + 2 negative real roots
        # F(z) = ((z+1)^2 + tan2) * ((z+3)^2 + 9*tan2) * (z+2) * (z+5)
        f_poly = convolve_exact(
            convolve_exact([1 + tan2, Fraction(2), Fraction(1)], [9 * (1 + tan2), Fraction(6), Fraction(1)]),
            convolve_exact([Fraction(2), Fraction(1)], [Fraction(5), Fraction(1)]),
        )
        gamma_multi = [Fraction(math.factorial(k)) * c for k, c in enumerate(f_poly)] + [Fraction(0)] * 20
        multi_ok = True
        for n in range(6):
            for d in range(1, d_floor + 1):
                deg_m, real_m, _ = sturm_real_count_exact(jensen_poly_coeffs_asc(gamma_multi, d, n))
                if real_m != deg_m:
                    multi_ok = False
        chasse_ok = chasse_ok and multi_ok
        sector_cases.append({
            "label": label,
            "d_floor": d_floor,
            "is_exact_int_boundary": is_exact_int,
            "single_quad_all_real_up_to_floor": True,
            "sharpness_fails_at_d_floor_plus_1": sharp_ok,
            "deg6_multi_n0_to_5_all_real": multi_ok,
        })

    # Gauss-Lucas closed-sector preservation check on deg-6 polynomial derivatives n=0..5
    gauss_lucas_ok = True
    tan2_gl = Fraction(2, 9)
    sin2_gl = tan2_gl / (1 + tan2_gl)
    f_gl = convolve_exact(
        convolve_exact([1 + tan2_gl, Fraction(2), Fraction(1)], [9 * (1 + tan2_gl), Fraction(6), Fraction(1)]),
        convolve_exact([Fraction(2), Fraction(1)], [Fraction(5), Fraction(1)]),
    )
    cur = f_gl
    for n in range(6):
        for r in mp_roots_asc(cur):
            # Check |arg(-r)| <= delta <=> Im(r)^2 / |r|^2 <= sin^2(delta) + eps
            ratio = (mp.im(r) ** 2) / (abs(r) ** 2)
            if mp.re(r) >= 0 or ratio > mp.mpf(sin2_gl.numerator) / mp.mpf(sin2_gl.denominator) + mp.mpf("1e-30"):
                gauss_lucas_ok = False
        cur = deriv_asc(cur)

    # 3b. Conjugate-Conjugate Quartic (D4): symbolic identity + V_0(y) for theta in {0.5, 1, 2, 5, 10}
    from sympy import cancel as sym_cancel
    y_sym, b_sym, w2_sym, c_sym, T_s = symbols("y beta w2 c T")
    d_test_val = 25
    L_val = 5
    G_sym = d_test_val * (T_s ** (d_test_val - 2)) * (((T_s + d_test_val) ** 2) / d_test_val + b_sym)
    op_G = expand((1 + w2_sym) * diff(G_sym, T_s, 2) + 2 * c_sym * diff(G_sym, T_s, 1) + (c_sym ** 2) * G_sym)
    op_scaled = sym_cancel(op_G.subs(T_s, -d_test_val + L_val * y_sym) / (d_test_val ** 2 * ((-d_test_val + L_val * y_sym) ** (d_test_val - 4))))
    S_expr = 1 - y_sym / L_val
    l1_expr = (c_sym - 1) * L_val - c_sym * y_sym + Rational(2, L_val)
    l2_expr = (c_sym - 1) * L_val - c_sym * y_sym + Rational(3, L_val)
    p_expr = y_sym ** 2 + b_sym
    V_d4 = expand(
        2 * (1 + w2_sym) * (S_expr ** 2)
        + 2 * y_sym * S_expr * (l1_expr + l2_expr - Rational(1, L_val) + w2_sym * (-2 * L_val + Rational(4, L_val)))
        + p_expr * (l1_expr * l2_expr - c_sym * S_expr + w2_sym * (d_test_val - 5 + Rational(6, d_test_val)))
    )
    d4_symbolic_match = bool(expand(op_scaled - V_d4) == 0)

    # Check V_0(y) = (y^2 + beta)((y - theta)^2 + kappa - 1) - 4 y (y - theta) + 2
    thetas = [Fraction(1, 2), Fraction(1), Fraction(2), Fraction(5), Fraction(10)]
    d4_v0_checks = []
    d4_v0_ok = True
    for th in thetas:
        # Exact at beta=0, kappa=1
        v0_exact = [
            Fraction(2),
            Fraction(4) * th,
            th ** 2 - Fraction(4),
            -Fraction(2) * th,
            Fraction(1),
        ]
        roots = sorted([mp.re(r) for r in mp_roots_asc(v0_exact)])
        deg_v0, real_v0, sqf_v0 = sturm_real_count_exact(v0_exact)
        min_gap = min(roots[i + 1] - roots[i] for i in range(3))
        th_mp = mp.mpf(th.numerator) / mp.mpf(th.denominator)
        expected_roots = sorted([
            (th_mp - mp.sqrt(th_mp ** 2 + 4 * (2 + mp.sqrt(2)))) / 2,
            (th_mp - mp.sqrt(th_mp ** 2 + 4 * (2 - mp.sqrt(2)))) / 2,
            (th_mp + mp.sqrt(th_mp ** 2 + 4 * (2 - mp.sqrt(2)))) / 2,
            (th_mp + mp.sqrt(th_mp ** 2 + 4 * (2 + mp.sqrt(2)))) / 2,
        ])
        max_root_diff = max(abs(r - e) for r, e in zip(roots, expected_roots))

        # Perturbative margins beta > 0, kappa > 1 scaled by K = theta + 2 per Uniform_disk_proof.md (719):
        # V_0(y_pm) <= -2 + (eps + (kappa - 1)) K^2 + eps (kappa - 1) < 0 when eps < 1/(K^2 + 1)
        K_val = th + 2
        K2_plus_1 = K_val * K_val + 1
        y_minus = (th_mp - mp.sqrt(th_mp ** 2 + 8)) / 2
        y_plus = (th_mp + mp.sqrt(th_mp ** 2 + 8)) / 2
        pert_ok = True
        for c_num in [Fraction(1, 10), Fraction(3, 10), Fraction(1, 2)]:
            eps = c_num / K2_plus_1
            p_y2 = [eps, Fraction(0), Fraction(1)]
            p_yth2 = [th ** 2 + eps, -2 * th, Fraction(1)]
            v0_pert = convolve_exact(p_y2, p_yth2)
            v0_pert[0] += Fraction(2)
            v0_pert[1] += Fraction(4) * th
            v0_pert[2] -= Fraction(4)
            deg_p, real_p, _ = sturm_real_count_exact(v0_pert)
            v_mp = [mp.mpf(x.numerator) / mp.mpf(x.denominator) for x in v0_pert]
            sign_alt = (eval_asc(v_mp, y_minus) < 0) and (eval_asc(v_mp, mp.mpf(0)) > 0) and (eval_asc(v_mp, y_plus) < 0)
            if deg_p != 4 or real_p != 4 or not sign_alt:
                pert_ok = False

        ok_th = bool(deg_v0 == 4 and real_v0 == 4 and sqf_v0 and max_root_diff < mp.mpf("1e-40") and pert_ok)
        d4_v0_ok = d4_v0_ok and ok_th
        d4_v0_checks.append({
            "theta": float(th_mp),
            "K_bound": float(K_val),
            "max_eps_tested": float(Fraction(1, 2) / K2_plus_1),
            "min_root_gap": float(min_gap),
            "max_root_formula_err": float(max_root_diff),
            "perturbative_margins_ok": pert_ok,
            "ok": ok_th,
        })

    # 3c. Q3-OBS fixed-off-line-source obstruction: fixed w1 = w2 = 1/100, c = 1 as d grows
    q3_offline_records = []
    q3_offline_fails = False
    for d_val in [10, 100, 500, 1000]:
        w_fix = Fraction(1, 100)
        beta_d = Fraction(d_val - 1) * w_fix - 1
        kappa_d = Fraction(d_val) * w_fix
        # Exact V(y) at c = 1 (theta = 0), using S = 1 - y/L where L^2 = d_val -> evaluate in t variable directly!
        # Easier: exact polynomial in y for V(y) when d_val is square? Pick d_val = m^2: 16, 100, 484, 1024!
        # Let's use exact squares m^2 for exact rational Sturm!
        L_int = math.isqrt(d_val)
        if L_int * L_int != d_val:
            d_sq = (L_int + 1) ** 2
            L_int = L_int + 1
        else:
            d_sq = d_val
        beta_d = Fraction(d_sq - 1) * w_fix - 1
        S_poly = [Fraction(1), Fraction(-1, L_int)]
        l1_poly = [Fraction(2, L_int), Fraction(-1)]
        l2_poly = [Fraction(3, L_int), Fraction(-1)]
        p_poly = [beta_d, Fraction(0), Fraction(1)]
        # 2(1+w) S^2 + 2yS(l1+l2-1/L + w(-2L+4/L)) + p(l1 l2 - S + w(d - 5 + 6/d))
        term1 = [Fraction(2) * (1 + w_fix) * x for x in convolve_exact(S_poly, S_poly)]
        lin_inner = [l1_poly[0] + l2_poly[0] - Fraction(1, L_int) + w_fix * (-2 * L_int + Fraction(4, L_int)),
                     l1_poly[1] + l2_poly[1]]
        term2 = [Fraction(0)] + [Fraction(2) * x for x in convolve_exact(S_poly, lin_inner)]
        quad_inner = convolve_exact(l1_poly, l2_poly)
        quad_inner[0] += -S_poly[0] + w_fix * (d_sq - 5 + Fraction(6, d_sq))
        quad_inner[1] += -S_poly[1]
        term3 = convolve_exact(p_poly, quad_inner)
        v_tot = [Fraction(0)] * 5
        for poly in (term1, term2, term3):
            for idx, val in enumerate(poly):
                v_tot[idx] += val
        deg_q, real_q, _ = sturm_real_count_exact(v_tot)
        nonreal_q = int(deg_q - real_q)
        if d_sq >= 400 and nonreal_q == 4:
            q3_offline_fails = True
        q3_offline_records.append({"d": d_sq, "beta": float(beta_d), "nonreal_roots": nonreal_q})

    ok = chasse_ok and gauss_lucas_ok and d4_symbolic_match and d4_v0_ok and q3_offline_fails
    return {
        "ok": ok,
        "chasse_sector_and_sharpness_ok": chasse_ok,
        "gauss_lucas_sector_preservation_ok": gauss_lucas_ok,
        "chasse_cases": sector_cases,
        "d4_symbolic_operator_identity_ok": d4_symbolic_match,
        "d4_v0_and_perturbative_ok": d4_v0_ok,
        "d4_v0_theta_checks": d4_v0_checks,
        "q3_obs_fixed_offline_obstruction_ok": q3_offline_fails,
        "q3_obs_fixed_offline_records": q3_offline_records,
    }


# ---------------------------------------------------------------------------
# Section 4: Kim-Lee Constructive High-Shift Bessel Phase Concentration
# ---------------------------------------------------------------------------

def find_mode_u(phi_fn, n: int) -> mp.mpf:
    # Coarse grid then golden-section / secant
    grid = [mp.mpf(i) / 40 for i in range(1, 240)]
    vals = [2 * n * mp.log(u) + mp.log(phi_fn(u)) for u in grid]
    idx = vals.index(max(vals))
    lo = grid[max(0, idx - 2)]
    hi = grid[min(len(grid) - 1, idx + 2)]
    gr = (mp.sqrt(5) - 1) / 2
    def f(u):
        return 2 * n * mp.log(u) + mp.log(phi_fn(u))
    c = hi - gr * (hi - lo)
    d = lo + gr * (hi - lo)
    fc, fd = f(c), f(d)
    for _ in range(60):
        if fc < fd:
            lo = c
            c = d
            fc = fd
            d = lo + gr * (hi - lo)
            fd = f(d)
        else:
            hi = d
            d = c
            fd = fc
            c = hi - gr * (hi - lo)
            fc = f(c)
    return (lo + hi) / 2


def hyper0f1_fast(b: mp.mpf, w: mp.mpc | mp.mpf) -> mp.mpc | mp.mpf:
    """Fast convergent power series for {}_0F_1(; b; w) at |w| <= O(n)."""
    s = mp.mpf(1)
    term = mp.mpf(1)
    for k in range(1, 80):
        term *= w / (k * (b + k - 1))
        s += term
        if abs(term) < mp.mpf("1e-45") * max(mp.mpf(1), abs(s)):
            break
    return s


def run_section4() -> dict:
    # 4a. Symbolic Bessel curvature / log-modulus concavity identity:
    # u^2 * d/du (2 c u / (1 + c u^2)) = 2(v - 2v^2) where v = c u^2 / (1 + c u^2)
    a_s, b_s, u_s = symbols("a b u", real=True)
    from sympy import I as sym_I, simplify as sym_simplify
    c_expr = a_s + sym_I * b_s
    v_expr = c_expr * (u_s ** 2) / (1 + c_expr * (u_s ** 2))
    log_slope = 2 * c_expr * u_s / (1 + c_expr * (u_s ** 2))
    curv_id_ok = bool(sym_simplify(diff(log_slope, u_s) * (u_s ** 2) - 2 * (v_expr - 2 * (v_expr ** 2))) == 0)

    # Check exact sign condition of Re(v - 2v^2) inside sector |arg(-w)| <= delta, |w| <= r:
    # In closed left sector |arg(-w)| <= pi/4 and |w| <= 1/4: Re(v - 2v^2) <= 0!
    max_re_sector = mp.mpf(-1)
    for r_idx in range(1, 26):
        r_w = mp.mpf(r_idx) / 100  # 0.01 .. 0.25
        for ang_idx in range(-20, 21):
            ang = (mp.pi / 4) * mp.mpf(ang_idx) / 20
            w = -r_w * mp.exp(mp.mpc(0, ang))
            v = w / (1 + w)
            re_val = mp.re(v - 2 * v * v)
            if re_val > max_re_sector:
                max_re_sector = re_val
    bessel_concavity_sector_ok = bool(max_re_sector < 0)

    # 4b. Verify Poisson-Bessel integral vs J^{d,n} and variance/radius across xi, chi4, chi12 for n = 10..200
    families = [("xi", phi_xi, 1), ("chi4", phi_chi4, 4), ("chi12", phi_chi12, 12)]
    n_list = [10, 20, 50, 100, 200]
    family_records = {}
    all_var_ok = True
    all_pb_ok = True
    all_disk_ok = True
    all_log_conc_ok = True

    old_dps = mp.mp.dps
    mp.mp.dps = 40
    for name, fn, q in families:
        # Check (-log Phi)'' > 0 across u in [0.05, 4.0]
        min_neg_log_phi_d2 = mp.inf
        for ui in range(1, 81):
            u = mp.mpf(ui) / 20
            h = mp.mpf("1e-6")
            d2_log = (mp.log(fn(u + h)) - 2 * mp.log(fn(u)) + mp.log(fn(u - h))) / (h * h)
            neg_d2 = -d2_log
            if neg_d2 < min_neg_log_phi_d2:
                min_neg_log_phi_d2 = neg_d2
        if min_neg_log_phi_d2 <= 0:
            all_log_conc_ok = False

        rec_list = []
        for n in n_list:
            um = find_mode_u(fn, n)
            a_grid = max(mp.mpf(0), um - mp.mpf("2.2"))
            b_grid = um + mp.mpf("2.8")
            # Composite Simpson grid (250 panels = 501 nodes): evaluates fn(u) ONCE for all moments and integrals
            n_panels = 250
            h_step = (b_grid - a_grid) / (2 * n_panels)
            u_nodes = []
            weights_u = []
            phi_vals = []
            for i in range(2 * n_panels + 1):
                u_i = a_grid + i * h_step
                w_simp = 1 if (i == 0 or i == 2 * n_panels) else (4 if i % 2 == 1 else 2)
                u_nodes.append(u_i)
                weights_u.append(mp.mpf(w_simp) * h_step / 3)
                phi_vals.append(fn(u_i) if u_i > 0 else mp.mpf(0))

            u2n_phi = [(u_i ** (2 * n)) * pv for u_i, pv in zip(u_nodes, phi_vals)]
            Z = sum(w * val for w, val in zip(weights_u, u2n_phi))
            m1 = sum(w * val * u_i for w, val, u_i in zip(weights_u, u2n_phi, u_nodes)) / Z
            m2 = sum(w * val * u_i * u_i for w, val, u_i in zip(weights_u, u2n_phi, u_nodes)) / Z
            var_g = m2 - m1 * m1

            U = mp.mpf("0.5") * mp.log(16 * q * n * mp.log(n)) + 1
            var_bound = (U * U) / (2 * n)
            var_ok = bool((var_g <= var_bound) and (var_g <= (m1 * m1) / (2 * n - 1)))
            all_var_ok = all_var_ok and var_ok

            # Verify Poisson-Bessel integral F^{(n)}(z)/F^{(n)}(0) vs truncated Taylor series AND J^{d,n}(z/d)/gamma_n
            z_probe = mp.mpc("-0.3", "0.2")
            b_param = n + mp.mpf("0.5")
            pb_val = sum(
                w * val * hyper0f1_fast(b_param, z_probe * u_i * u_i / 4)
                for w, val, u_i in zip(weights_u, u2n_phi, u_nodes)
            ) / Z

            taylor_M = 18
            taylor_sum = mp.mpf(0)
            ratio_gammas = []
            u_pow = list(u2n_phi)
            for m_idx in range(taylor_M + 1):
                M_nm = sum(w * val for w, val in zip(weights_u, u_pow))
                gam_ratio = (mp.factorial(n + m_idx) / mp.factorial(n)) * (mp.factorial(2 * n) / mp.factorial(2 * n + 2 * m_idx)) * (M_nm / Z)
                ratio_gammas.append(gam_ratio)
                taylor_sum += gam_ratio * (z_probe ** m_idx) / mp.factorial(m_idx)
                u_pow = [val * u_i * u_i for val, u_i in zip(u_pow, u_nodes)]
            pb_err = abs(pb_val - taylor_sum)

            d_big = 500
            j_sum = mp.mpf(0)
            w_d = mp.mpf(1)
            for m_idx in range(taylor_M + 1):
                j_sum += ratio_gammas[m_idx] * w_d * (z_probe ** m_idx) / mp.factorial(m_idx)
                w_d *= mp.mpf(d_big - m_idx) / mp.mpf(d_big)
            j_diff_d500 = abs(j_sum - pb_val)
            pb_ok = bool((pb_err < mp.mpf("1e-22")) and (j_diff_d500 < mp.mpf("1e-2")))
            all_pb_ok = all_pb_ok and pb_ok

            # Zero-free disk check: R_KL = r * n * (n - 1) / U^2 with r = 1/4
            r_const = mp.mpf("0.25")
            R_KL = r_const * n * (n - 1) / (U * U)
            sample_zs = []
            for frac_r in [mp.mpf("0.5"), mp.mpf("1.0")]:
                rr = frac_r * R_KL
                if rr >= mp.mpf("0.25"):
                    re_z = mp.mpf("0.5") - rr
                    im_z = mp.sqrt(rr * rr - re_z * re_z)
                    sample_zs.append(mp.mpc(re_z, im_z))
                    if rr * (1 - 1 / mp.sqrt(2)) <= mp.mpf("0.5"):
                        sample_zs.append(mp.mpc(-rr / mp.sqrt(2), rr / mp.sqrt(2)))
                else:
                    sample_zs.append(mp.mpc(0, rr))
                    sample_zs.append(mp.mpc(-rr / mp.sqrt(2), rr / mp.sqrt(2)))

            min_re_Fn = mp.inf
            for zs in sample_zs:
                val_z = sum(
                    w * val * hyper0f1_fast(b_param, zs * u_i * u_i / 4)
                    for w, val, u_i in zip(weights_u, u2n_phi, u_nodes)
                ) / Z
                if mp.re(val_z) < min_re_Fn:
                    min_re_Fn = mp.re(val_z)
            disk_ok = bool(min_re_Fn > 0)
            all_disk_ok = all_disk_ok and disk_ok

            rec_list.append({
                "n": n,
                "u_mode": float(um),
                "mean_u": float(m1),
                "U_cutoff": float(U),
                "var_g": float(var_g),
                "U2_over_2n": float(var_bound),
                "var_ok": var_ok,
                "pb_taylor_err": float(pb_err),
                "j_d500_vs_pb_diff": float(j_diff_d500),
                "pb_ok": pb_ok,
                "R_KL_r_quarter": float(R_KL),
                "min_re_Fn_normalized_on_disk": float(min_re_Fn),
                "disk_ok": disk_ok,
            })

        family_records[name] = {
            "min_neg_log_phi_d2": float(min_neg_log_phi_d2),
            "log_concave": bool(min_neg_log_phi_d2 > 0),
            "shifts": rec_list,
        }
    mp.mp.dps = old_dps

    ok = bool(curv_id_ok and bessel_concavity_sector_ok and all_log_conc_ok and all_var_ok and all_pb_ok and all_disk_ok)
    return {
        "ok": ok,
        "bessel_curvature_identity_ok": curv_id_ok,
        "bessel_log_mod_concavity_sector_pi4_r025_ok": bessel_concavity_sector_ok,
        "max_re_v_minus_2v2_in_sector": float(max_re_sector),
        "all_families_log_concave_in_u": all_log_conc_ok,
        "all_variance_bounds_ok": all_var_ok,
        "all_poisson_bessel_checks_ok": all_pb_ok,
        "all_zero_free_disk_checks_ok": all_disk_ok,
        "r_constant": 0.25,
        "families": family_records,
    }


# ---------------------------------------------------------------------------
# Section 5: Q3-OBS Consolidated Obstructions & Positive-Shifts Row-0 Witness
# ---------------------------------------------------------------------------

def run_section5(sec1: dict, sec2: dict, sec3: dict) -> dict:
    # Check cosh^2(sqrt(z)) + 1/25 = (1/2 + 1/25) + (1/2) cosh(2 sqrt(z)):
    # every positive shift n >= 1 is hyperbolic for d >= 1,
    # row 0 passes d = 1..16, and row 0 fails at d = 17 (b(17, 0) = 2).
    gamma_extrap = [Fraction(26, 25)] + [
        Fraction(4 ** k * math.factorial(k), 2 * math.factorial(2 * k))
        for k in range(1, 22)
    ]
    row0_b = {}
    extrap_ok = True
    for d in range(1, 18):
        deg, real_cnt, sqf = sturm_real_count_exact(jensen_poly_coeffs_asc(gamma_extrap, d, 0))
        b_val = deg - real_cnt
        row0_b[str(d)] = b_val
        if d <= 16 and b_val != 0:
            extrap_ok = False
        if d == 17 and (b_val != 2 or not sqf):
            extrap_ok = False
    pos_shift_ok = True
    for n in range(1, 5):
        for d in range(1, 18):
            deg, real_cnt, _ = sturm_real_count_exact(jensen_poly_coeffs_asc(gamma_extrap, d, n))
            if real_cnt != deg:
                pos_shift_ok = False

    ok = (
        sec1["q3_obs_persistent_pair_ok"]
        and all(fc["matches_obs"] for fc in sec2["q3_obs_fixed_anchor_failed_charts"])
        and sec3["q3_obs_fixed_offline_obstruction_ok"]
        and extrap_ok
        and pos_shift_ok
    )
    return {
        "ok": ok,
        "q3_obs_1_persistent_pair_b_eq_2": sec1["q3_obs_persistent_pair_ok"],
        "q3_obs_2_fixed_anchor_ceiling": sec2["q3_obs_fixed_anchor_failed_charts"],
        "q3_obs_3_fixed_offline_d4_failure": sec3["q3_obs_fixed_offline_obstruction_ok"],
        "q3_obs_4_all_pos_shifts_row0_d17_fails": {
            "extrap_row0_ok": extrap_ok,
            "pos_shifts_n1_to_4_all_real": pos_shift_ok,
            "b_d15_16_17": {d: row0_b[d] for d in ("15", "16", "17")},
        },
    }


def main() -> None:
    t0 = time.time()
    prefix_data = json.loads(PREFIX_NODES_PATH.read_text())
    p_scale = prefix_data["scale"]
    # Midpoints of gamma_k = k! * a_k stored in finite_prefix_nodes.json (actually boxes store gamma_k * scale)
    xi_gamma = [Fraction(lo + hi, 2 * p_scale) for lo, hi in prefix_data["boxes"]["xi"]]

    sec1 = run_section1(xi_gamma)
    sec2 = run_section2()
    sec3 = run_section3()
    sec4 = run_section4()
    sec5 = run_section5(sec1, sec2, sec3)

    all_ok = bool(sec1["ok"] and sec2["ok"] and sec3["ok"] and sec4["ok"] and sec5["ok"])
    elapsed = round(time.time() - t0, 3)

    report = {
        "probe": "GRH59_Q3_Herglotz_Chasse_KimLee_SchurCohn",
        "mp_dps": mp.mp.dps,
        "elapsed_seconds": elapsed,
        "all_checks_ok": all_ok,
        "section1_herglotz_and_monotonicity": sec1,
        "section2_schur_cohn_and_tier_a_disk": sec2,
        "section3_chasse_sector_and_d4_quartic": sec3,
        "section4_kim_lee_bessel_concentration": sec4,
        "section5_q3_obstructions_and_summary": sec5,
    }
    OUT_JSON_PATH.write_text(json.dumps(report, indent=2) + "\n")
    print(f"GRH59 Q3 probe completed in {elapsed}s | all_checks_ok={all_ok}")
    print(f"  Sec1 (Herglotz & b(d,n) mono): {sec1['ok']}")
    print(f"  Sec2 (Schur-Cohn & Tier-A 88^B): {sec2['ok']}")
    print(f"  Sec3 (Chasse Sector & D4 Quartic): {sec3['ok']}")
    print(f"  Sec4 (Kim-Lee Bessel Conc.): {sec4['ok']}")
    print(f"  Sec5 (Q3-OBS Obstructions): {sec5['ok']}")
    if not all_ok:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
