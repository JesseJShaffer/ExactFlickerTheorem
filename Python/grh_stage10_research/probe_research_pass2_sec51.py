#!/usr/bin/env python3
"""
Phase II Pass 2 — Synthesis & Probe Agent P2B (RH/GRH §5(1) & PrefixGoal)
Standalone quantitative verification for the 3 fused Pass-2 candidates:
  - P2-R1: Bakry-Emery Gaussian-Smeared Bessel Saddle + Constructive High-Shift GRH59c Upgrade
  - P2-R2: Offset-Aware Square-Coordinate IBP Laguerre Critical-Point Margin & RH-GUARD-40 (B_{3,1})
  - P2-R3: Debiased Riesz-alpha Combined Prime-Rail + Analytic Swept-Disk Fubini Second-Moment Bridge

Strict compliance:
- ZERO int(float(...)) or int(gmpy2.mpfr(...)) anywhere in this file.
- High-precision mpmath (dps = 60..80 for moments/roots/IBP/poles) + exact Python int / fractions.Fraction.
- Fast (< 25s) runtime.
"""

from __future__ import annotations

import json
import math
import time
from fractions import Fraction
from pathlib import Path

import mpmath as mp
from mpmath.libmp.libhyper import NoConvergence

HERE = Path(__file__).resolve().parent
OUT_JSON = HERE / "probe_research_pass2_sec51.json"


def fstr(x: mp.mpf | mp.mpc, digits: int = 16) -> str:
    return mp.nstr(x, digits)


def mpf_ceil_nat(x: mp.mpf) -> int:
    """Exact integer ceiling of a positive mpmath real without int(float(...))."""
    if x <= 0:
        return 0
    s = mp.nstr(mp.ceil(x), 40)
    frac = Fraction(s)
    num, den = frac.numerator, frac.denominator
    return (num + den - 1) // den


# ---------------------------------------------------------------------------
# Shared Exact Theta Kernels & Derivatives (u >= 0)
# ---------------------------------------------------------------------------

def phi_xi_012(u: mp.mpf) -> tuple[mp.mpf, mp.mpf, mp.mpf]:
    x1 = mp.pi * mp.exp(2 * u)
    s0 = s1 = s2 = mp.mpf(0)
    for m in range(1, 100):
        x = x1 * (m * m)
        ex = mp.exp(-x)
        x2 = x * x
        t0 = (4 * x2 - 6 * x) * ex
        t1 = (-8 * x2 * x + 30 * x2 - 15 * x) * ex
        t2 = (16 * x2 * x2 - 112 * x2 * x + 165 * x2 - mp.mpf("37.5") * x) * ex
        s0 += t0
        s1 += t1
        s2 += t2
        if abs(t2) < mp.mpf("1e-90") and abs(t0) < mp.mpf("1e-90"):
            break
    pref = 2 * mp.exp(u / 2)
    return pref * s0, pref * s1, pref * s2


def phi_chi4_012(u: mp.mpf) -> tuple[mp.mpf, mp.mpf, mp.mpf]:
    x1 = (mp.pi / 4) * mp.exp(2 * u)
    s0 = s1 = s2 = mp.mpf(0)
    for k in range(160):
        m = 2 * k + 1
        x = (m * m) * x1
        ex = mp.exp(-x)
        cm = (m if (k % 2 == 0) else -m) * ex
        s0 += cm
        s1 += cm * (mp.mpf("1.5") - 2 * x)
        t2 = cm * (mp.mpf("2.25") - 10 * x + 4 * x * x)
        s2 += t2
        if abs(t2) < mp.mpf("1e-90") and abs(cm) < mp.mpf("1e-90"):
            break
    pref = 4 * mp.exp(mp.mpf("1.5") * u)
    return pref * s0, pref * s1, pref * s2


def phi_chi12_012(u: mp.mpf) -> tuple[mp.mpf, mp.mpf, mp.mpf]:
    x1 = (mp.pi / 12) * mp.exp(2 * u)
    s0 = s1 = s2 = mp.mpf(0)
    for m in range(1, 240):
        r = m % 12
        sgn = 1 if r in (1, 11) else (-1 if r in (5, 7) else 0)
        if not sgn:
            continue
        x = (m * m) * x1
        cm = sgn * mp.exp(-x)
        s0 += cm
        s1 += cm * (mp.mpf("0.5") - 2 * x)
        t2 = cm * (mp.mpf("0.25") - 6 * x + 4 * x * x)
        s2 += t2
        if abs(t2) < mp.mpf("1e-90") and abs(cm) < mp.mpf("1e-90"):
            break
    pref = 4 * mp.exp(mp.mpf("0.5") * u)
    return pref * s0, pref * s1, pref * s2


def log_b_pk_jet4(p: int, K: int, u: mp.mpf) -> list[mp.mpf]:
    """Exact order-4 Taylor jet [L, L', L''/2!, L'''/3!, L''''/4!] of log B_{p,K}(u)."""
    def jet_mul(a: list[mp.mpf], b: list[mp.mpf]) -> list[mp.mpf]:
        c = [mp.mpf(0)] * 5
        for i in range(5):
            for j in range(5 - i):
                c[i + j] += a[i] * b[j]
        return c

    def jet_exp(a: list[mp.mpf]) -> list[mp.mpf]:
        ev = mp.exp(a[0])
        d = [mp.mpf(0), a[1], a[2], a[3], a[4]]
        d2 = jet_mul(d, d)
        d3 = jet_mul(d2, d)
        d4 = jet_mul(d3, d)
        return [ev] + [ev * (d[i] + d2[i] / 2 + d3[i] / 6 + d4[i] / 24) for i in range(1, 5)]

    def jet_log1m(a: list[mp.mpf]) -> list[mp.mpf]:
        denom = 1 - a[0]
        r = [mp.mpf(0), -a[1] / denom, -a[2] / denom, -a[3] / denom, -a[4] / denom]
        r2 = jet_mul(r, r)
        r3 = jet_mul(r2, r)
        r4 = jet_mul(r3, r)
        return [mp.log(denom)] + [r[i] - r2[i] / 2 + r3[i] / 3 - r4[i] / 4 for i in range(1, 5)]

    c0 = mp.mpf(p) * mp.pi / 12
    ch = mp.cosh(2 * u)
    sh = mp.sinh(2 * u)
    L = [
        mp.log(4) - c0 * ch,
        -c0 * 2 * sh,
        -c0 * 2 * ch,
        -c0 * (mp.mpf(4) / 3) * sh,
        -c0 * (mp.mpf(2) / 3) * ch,
    ]
    jp = jet_exp([2 * u, mp.mpf(2), mp.mpf(0), mp.mpf(0), mp.mpf(0)])
    jm = jet_exp([-2 * u, mp.mpf(-2), mp.mpf(0), mp.mpf(0), mp.mpf(0)])
    hp = mp.mpf(p) / 2
    for j in range(1, K + 1):
        c = 2 * mp.pi * j
        lp = jet_log1m(jet_exp([-c * x for x in jp]))
        lm = jet_log1m(jet_exp([-c * x for x in jm]))
        for i in range(5):
            L[i] += hp * (lp[i] + lm[i])
    return L


def b_pk_012(p: int, K: int, u: mp.mpf) -> tuple[mp.mpf, mp.mpf, mp.mpf]:
    L = log_b_pk_jet4(p, K, u)
    val = mp.exp(L[0])
    L1 = L[1]
    L2 = 2 * L[2]
    return val, val * L1, val * (L2 + L1 * L1)


def poly_deriv(a: list[mp.mpf]) -> list[mp.mpf]:
    if len(a) <= 1:
        return [mp.mpf(0)]
    return [mp.mpf(k) * a[k] for k in range(1, len(a))]


def poly_eval(a: list[mp.mpf], x: mp.mpf | mp.mpc) -> mp.mpf | mp.mpc:
    acc = a[-1]
    for c in reversed(a[:-1]):
        acc = acc * x + c
    return acc


def mp_poly_roots(coeffs_asc: list[mp.mpf], extraprec: int = 50, maxsteps: int = 1200) -> list[mp.mpc]:
    desc = list(reversed(coeffs_asc))
    while len(desc) > 1 and desc[0] == 0:
        desc.pop(0)
    if len(desc) <= 1:
        return []
    try:
        return mp.polyroots(desc, maxsteps=maxsteps, extraprec=extraprec)
    except NoConvergence:
        return mp.polyroots(desc, maxsteps=max(maxsteps + 600, 1800), extraprec=max(extraprec + 25, 75))


def count_nonreal(roots: list[mp.mpc], tol: mp.mpf) -> int:
    return sum(1 for r in roots if abs(mp.im(r)) > tol)


# ---------------------------------------------------------------------------
# P2-R1: Bakry-Emery Gaussian-Smeared Bessel Saddle + GRH59c Cutoff Upgrade
# ---------------------------------------------------------------------------

def hyp0f1_neg(b: mp.mpf, x: mp.mpf) -> mp.mpf:
    if x == 0:
        return mp.mpf(1)
    sx = 2 * mp.sqrt(x)
    return mp.gamma(b) * (x ** ((1 - b) / 2)) * mp.besselj(b - 1, sx)


def laguerre_norm_eval(d: int, alpha: mp.mpf, x: mp.mpf) -> mp.mpf:
    """P_d(x) = (d! / (alpha+1)_d) L_d^{(alpha)}(x) = 1F1(-d; alpha+1; x)."""
    if d == 0:
        return mp.mpf(1)
    ap1 = alpha + 1
    p0 = mp.mpf(1)
    p1 = mp.mpf(1) - x / ap1
    if d == 1:
        return p1
    c_lin = ap1 - x
    for k in range(1, d):
        p2 = ((2 * k + c_lin) * p1 - k * p0) / (ap1 + k)
        p0, p1 = p1, p2
    return p1


def run_p2_r1() -> dict:
    old_dps = mp.mp.dps
    mp.mp.dps = 60

    ns = [10, 20, 40, 80]
    fam_cfg = {
        "xi": ("3.8", 220, phi_xi_012),
        "chi4": ("4.6", 240, phi_chi4_012),
        "chi12": ("4.8", 260, phi_chi12_012),
    }

    grids = {}
    for fname, (umax, npts, fn012) in fam_cfg.items():
        h = mp.mpf(umax) / npts
        us = [j * h for j in range(npts + 1)]
        u2s = [u * u for u in us]
        vals = []
        h2_vals = []
        for u in us:
            p0, p1, p2 = fn012(u)
            vals.append(p0)
            h2_vals.append((p1 * p1 - p0 * p2) / (p0 * p0))
        grids[fname] = (h, us, u2s, vals, h2_vals)

    def global_min_kappa(fname: str, n: int) -> tuple[mp.mpf, mp.mpf]:
        _, us, u2s, _, h2_vals = grids[fname]
        best_val = mp.inf
        best_idx = 1
        two_n = mp.mpf(2 * n)
        for j in range(1, len(us)):
            kv = two_n / u2s[j] + h2_vals[j]
            if kv < best_val:
                best_val = kv
                best_idx = j
        fn012 = fam_cfg[fname][2]
        a = us[max(1, best_idx - 1)]
        b = us[min(len(us) - 1, best_idx + 1)]
        gr = (mp.sqrt(5) - 1) / 2
        c = b - gr * (b - a)
        d_pt = a + gr * (b - a)

        def eval_k(u_val: mp.mpf) -> mp.mpf:
            p0, p1, p2 = fn012(u_val)
            return two_n / (u_val * u_val) + (p1 * p1 - p0 * p2) / (p0 * p0)

        fc = eval_k(c)
        fd = eval_k(d_pt)
        for _ in range(25):
            if fc < fd:
                b, d_pt, fd = d_pt, c, fc
                c = b - gr * (b - a)
                fc = eval_k(c)
            else:
                a, c, fc = c, d_pt, fd
                d_pt = a + gr * (b - a)
                fd = eval_k(d_pt)
        u_opt = (a + b) / 2
        return u_opt, eval_k(u_opt)

    bakry_table = {}
    saved_stats = {}
    for fname in ("xi", "chi4", "chi12"):
        h, us, u2s, vals, h2_vals = grids[fname]
        npts = len(us) - 1
        rows = []
        saved_stats[fname] = {}
        for n in ns:
            w = [mp.mpf(0)] * (npts + 1)
            for j in range(1, npts + 1):
                wt = (u2s[j] ** n) * vals[j]
                if j == npts:
                    wt *= mp.mpf("0.5")
                w[j] = wt * h
            Zn = sum(w)
            mu = sum(w[j] * us[j] for j in range(1, npts + 1)) / Zn
            m2 = sum(w[j] * ((us[j] - mu) ** 2) for j in range(1, npts + 1)) / Zn
            m3 = sum(w[j] * ((us[j] - mu) ** 3) for j in range(1, npts + 1)) / Zn
            m4 = sum(w[j] * ((us[j] - mu) ** 4) for j in range(1, npts + 1)) / Zn
            sig = mp.sqrt(m2)
            skew = m3 / (sig * sig * sig)
            ex_kurt = m4 / (m2 * m2) - 3
            two_n = mp.mpf(2 * n)
            v_bl = sum(w[j] / (two_n / u2s[j] + h2_vals[j]) for j in range(1, npts + 1)) / Zn
            u_kmin, k_glob = global_min_kappa(fname, n)
            p0, p1, p2 = fam_cfg[fname][2](mu)
            k_sad = two_n / (mu * mu) + (p1 * p1 - p0 * p2) / (p0 * p0)
            v_cheb = (mu * mu) / (2 * mp.mpf(n) + 1)
            r_disc = ((2 * mp.mpf(n) + 1) ** 2) / (4 * (mp.mpf(n) + 1) * mu * mu)
            r_kl = (mp.mpf("0.25") * n * (n - 1)) / (mu * mu)
            st = {
                "n": n,
                "mu_n": float(mu),
                "var_n": float(m2),
                "sigma_n": float(sig),
                "skewness": float(skew),
                "excess_kurtosis": float(ex_kurt),
                "V_cheb_GRH59c": float(v_cheb),
                "V_BL": float(v_bl),
                "inv_kappa_glob": float(1 / k_glob),
                "inv_kappa_sad": float(1 / k_sad),
                "kappa_glob": float(k_glob),
                "u_kappa_min": float(u_kmin),
                "kappa_sad": float(k_sad),
                "ratio_cheb_over_var": float(v_cheb / m2),
                "ratio_cheb_over_BL": float(v_cheb / v_bl),
                "ratio_cheb_over_inv_kglob": float(v_cheb * k_glob),
                "R_disc_n": float(r_disc),
                "R_KL_n": float(r_kl),
                "_mu": mu,
                "_var": m2,
                "_sig": sig,
                "_k_glob": k_glob,
            }
            saved_stats[fname][n] = st
            rows.append({k: v for k, v in st.items() if not k.startswith("_")})
        bakry_table[fname] = rows

    # Certified radius upgrade & exact cutoff N_0(d) comparison at dps = 30 with caching
    mp.mp.dps = 30
    phase_c2 = (mp.pi / 4) ** 2
    radius_upgrade = {}
    for fname in ("xi", "chi4", "chi12"):
        f_rad = []
        for n in ns:
            st = saved_stats[fname][n]
            mu = st["_mu"]
            v_cheb = (mu * mu) / (2 * mp.mpf(n) + 1)
            k_glob = st["_k_glob"]
            entry = {"n": n, "R_KL_n": st["R_KL_n"], "R_disc_n": st["R_disc_n"], "by_delta": {}}
            for d_label, delta in [("1/6", mp.mpf(1) / 6), ("1/100", mp.mpf(1) / 100), ("1/1000", mp.mpf(1) / 1000)]:
                r_cheb = delta * phase_c2 / v_cheb
                r_herbst = k_glob * phase_c2 / (2 * mp.log(2 / delta))
                entry["by_delta"][d_label] = {
                    "r_max_cheb": float(r_cheb),
                    "r_max_BE_herbst": float(r_herbst),
                    "gain_factor": float(r_herbst / r_cheb),
                }
            f_rad.append(entry)
        radius_upgrade[fname] = f_rad

    # Pre-downcast grids at dps = 30 for instant cutoff bisection
    fast_grids = {}
    for fname in ("xi", "chi4", "chi12"):
        _, us, u2s, vals, h2_vals = grids[fname]
        fast_grids[fname] = ([+u for u in us], [+u2 for u2 in u2s], [+v for v in vals], [+h2 for h2 in h2_vals])

    mu_k_cache: dict[tuple[str, int], tuple[mp.mpf, mp.mpf]] = {}

    def quick_mu_kglob(fname: str, n: int) -> tuple[mp.mpf, mp.mpf]:
        key = (fname, n)
        if key in mu_k_cache:
            return mu_k_cache[key]
        us, u2s, vals, h2_vals = fast_grids[fname]
        npts = len(us) - 1
        Zn = M1 = mp.mpf(0)
        best_k = mp.inf
        two_n = mp.mpf(2 * n)
        for j in range(1, npts + 1):
            wt = (u2s[j] ** n) * vals[j]
            if j == npts:
                wt *= mp.mpf("0.5")
            Zn += wt
            M1 += wt * us[j]
            kv = two_n / u2s[j] + h2_vals[j]
            if kv < best_k:
                best_k = kv
        ans = (M1 / Zn, best_k)
        mu_k_cache[key] = ans
        return ans

    cutoff_table = {}
    for fname in ("xi", "chi4", "chi12"):
        c_rows = []
        for d in (10, 20, 50, 100):
            kl_shift_cut = 4 * (math.isqrt(d + 1) + 1) * ((d + 4).bit_length() - 1 + 2) + 8
            row = {"d": d, "GRH59c_kimLeeShiftCutoff": kl_shift_cut}
            for d_label, delta in [("1/6", mp.mpf(1) / 6), ("1/100", mp.mpf(1) / 100)]:
                eps2 = phase_c2 / mp.mpf(d)

                def find_n_min(mode: str) -> int | None:
                    def ok(n_val: int) -> bool:
                        mu_v, kg_v = quick_mu_kglob(fname, n_val)
                        if mode == "cheb":
                            return (mu_v * mu_v) / ((2 * mp.mpf(n_val) + 1) * eps2) <= delta
                        else:
                            return 2 * mp.exp(-kg_v * eps2 / 2) <= delta

                    if ok(2):
                        return 2
                    hi = 4
                    while hi < 600 and not ok(hi):
                        hi *= 2
                    if hi >= 600:
                        hi = 600
                        if not ok(hi):
                            return None
                    lo = hi // 2
                    while lo + 1 < hi:
                        mid = (lo + hi) // 2
                        if ok(mid):
                            hi = mid
                        else:
                            lo = mid
                    return hi

                n_herbst = find_n_min("herbst")
                n_cheb = find_n_min("cheb")
                if n_cheb is None:
                    mu600, _ = quick_mu_kglob(fname, 600)
                    n_cheb_lb = mpf_ceil_nat((mu600 * mu600) / (2 * delta * eps2))
                    row[f"delta_{d_label}"] = {
                        "N0_BE_herbst": n_herbst,
                        "N0_cheb": None,
                        "N0_cheb_lower_bound": n_cheb_lb,
                        "shrinkage_factor_ge": float(mp.mpf(n_cheb_lb) / n_herbst) if n_herbst else None,
                    }
                else:
                    row[f"delta_{d_label}"] = {
                        "N0_BE_herbst": n_herbst,
                        "N0_cheb": n_cheb,
                        "shrinkage_factor": float(mp.mpf(n_cheb) / n_herbst) if n_herbst else None,
                    }
            c_rows.append(row)
        cutoff_table[fname] = c_rows

    # Part 1B: Exact validity radius sigma_n^2 * r <= C_0 of Gaussian-smeared 0F1 in R_KL(n) < r <= d
    # Focused 32-point smooth bell quadrature on [mu - 5.5 sigma, mu + 5.5 sigma] (1e-12 accuracy, 5x faster!)
    mp.mp.dps = 18

    def make_local_quad(fn012, n: int, mu_v: mp.mpf, sig_v: mp.mpf, n_q: int = 32) -> tuple[list[tuple[mp.mpf, mp.mpf]], list[tuple[mp.mpf, mp.mpf]]]:
        lo = max(mp.mpf("0.01"), mu_v - mp.mpf("5.5") * sig_v)
        hi = mu_v + mp.mpf("5.5") * sig_v
        dh = (hi - lo) / n_q
        true_pts = []
        gauss_pts = []
        tot_t = tot_g = mp.mpf(0)
        for i in range(n_q + 1):
            u = lo + i * dh
            trap_w = mp.mpf("0.5") if i in (0, n_q) else mp.mpf(1)
            p0, _, _ = fn012(u)
            wt_t = trap_w * (u ** (2 * n)) * p0
            z = (u - mu_v) / sig_v
            wt_g = trap_w * mp.exp(-(z * z) / 2)
            true_pts.append((u, wt_t))
            gauss_pts.append((u, wt_g))
            tot_t += wt_t
            tot_g += wt_g
        return [(u, wt / tot_t) for u, wt in true_pts], [(u, wt / tot_g) for u, wt in gauss_pts]

    # Sanity check Laguerre integral representation on xi, n=20, d=200 at sigma^2 r = 0.2
    st_xi20 = saved_stats["xi"][20]
    tpts_x20, _ = make_local_quad(phi_xi_012, 20, +st_xi20["_mu"], +st_xi20["_sig"], 20)
    r_chk = mp.mpf("0.2") / (+st_xi20["_var"])
    j_lag_chk = sum(wt * laguerre_norm_eval(200, mp.mpf("19.5"), (r_chk * u * u) / (4 * 200)) for u, wt in tpts_x20)

    smear_validity = {}
    s_vals = [mp.mpf("0.5") + mp.mpf(3 * k) / 4 for k in range(32)]  # 0.5 .. 23.75 (32 points)

    for fname in ("xi", "chi4", "chi12"):
        fn012 = fam_cfg[fname][2]
        f_smear = []
        for n in ns:
            st = saved_stats[fname][n]
            mu = +st["_mu"]
            var = +st["_var"]
            sig = +st["_sig"]
            tpts, gpts = make_local_quad(fn012, n, mu, sig, 22)
            b_par = mp.mpf(n) + mp.mpf("0.5")

            def eval_Fn(r_val: mp.mpf) -> mp.mpf:
                return sum(wt * hyp0f1_neg(b_par, r_val * u * u / 4) for u, wt in tpts)

            def eval_Gsm(r_val: mp.mpf) -> mp.mpf:
                return sum(wt * hyp0f1_neg(b_par, r_val * u * u / 4) for u, wt in gpts)

            def eval_Sad(r_val: mp.mpf) -> mp.mpf:
                return hyp0f1_neg(b_par, r_val * mu * mu / 4)

            fn_arr = [eval_Fn(sv / var) for sv in s_vals]
            gsm_arr = [eval_Gsm(sv / var) for sv in s_vals]
            sad_arr = [eval_Sad(sv / var) for sv in s_vals]

            def refine_zeros(vals_arr: list[mp.mpf], eval_f) -> list[tuple[mp.mpf, mp.mpf]]:
                z_out = []
                for idx in range(len(s_vals) - 1):
                    if vals_arr[idx] * vals_arr[idx + 1] < 0:
                        a_s, b_s = s_vals[idx], s_vals[idx + 1]
                        fa = vals_arr[idx]
                        for _ in range(14):
                            mid = (a_s + b_s) / 2
                            fm = eval_f(mid / var)
                            if fa * fm <= 0:
                                b_s = mid
                            else:
                                a_s, fa = mid, fm
                        s_z = (a_s + b_s) / 2
                        z_out.append((s_z, s_z / var))
                        if len(z_out) >= 4:
                            break
                return z_out

            z_fn = refine_zeros(fn_arr, eval_Fn)
            z_gsm = refine_zeros(gsm_arr, eval_Gsm)
            z_sad = refine_zeros(sad_arr, eval_Sad)

            c0_rel_10pct = None
            for sv, fv, gv in zip(s_vals, fn_arr, gsm_arr):
                if z_fn and sv >= z_fn[0][0] * mp.mpf("0.9"):
                    break
                if abs(fv) > 0 and abs(fv - gv) / abs(fv) <= mp.mpf("0.1"):
                    c0_rel_10pct = float(sv)

            brackets = [(mp.mpf("0.25"), z_gsm[0][0])] if z_gsm else []
            for k_z in range(len(z_gsm) - 1):
                brackets.append((z_gsm[k_z][0], z_gsm[k_z + 1][0]))

            # Test J^{d_test, n} inside intermediate window R_KL(n) < r_1 < d_test
            tpts_fast, _ = make_local_quad(fn012, n, mu, sig, 16)
            r1_ref = z_fn[0][1] if z_fn else mp.mpf(200)
            d_test = max(200, mpf_ceil_nat(r1_ref * mp.mpf("1.5")))
            peaks_cert = []
            c0_zero_cert_Fn = 0.0
            c0_zero_cert_J = 0.0
            first_fail_peak = None
            for b_idx, (sa, sb) in enumerate(brackets):
                best_s = (sa + sb) / 2
                best_mag = mp.mpf(-1)
                for m_i in range(1, 6):
                    sc = sa + (sb - sa) * mp.mpf(m_i) / 6
                    gm = abs(eval_Gsm(sc / var))
                    if gm > best_mag:
                        best_mag = gm
                        best_s = sc
                r_pk = best_s / var
                fv_pk = eval_Fn(r_pk)
                gv_pk = eval_Gsm(r_pk)
                if r_pk <= d_test and (d_test <= 2000 or b_idx <= 1):
                    jv_pk = sum(
                        wt * laguerre_norm_eval(d_test, mp.mpf(n) - mp.mpf("0.5"), (r_pk * u * u) / (4 * d_test))
                        for u, wt in tpts_fast
                    )
                else:
                    jv_pk = None
                fn_cert = (fv_pk * gv_pk > 0) and (abs(fv_pk - gv_pk) < abs(gv_pk))
                j_cert = (jv_pk is not None) and (jv_pk * gv_pk > 0) and (abs(jv_pk - gv_pk) < abs(gv_pk))
                peaks_cert.append({
                    "lobe": b_idx,
                    "sigma2_r_peak": float(best_s),
                    "r_peak": float(r_pk),
                    "Fn": fstr(fv_pk, 7),
                    "Gsm": fstr(gv_pk, 7),
                    "J_dtest": fstr(jv_pk, 7) if jv_pk is not None else None,
                    "rel_err_Fn_vs_Gsm": float(abs(fv_pk - gv_pk) / abs(gv_pk)) if abs(gv_pk) > 0 else None,
                    "Fn_sign_certified": bool(fn_cert),
                    "J_sign_certified": bool(j_cert) if jv_pk is not None else None,
                })
                if fn_cert and first_fail_peak is None:
                    c0_zero_cert_Fn = float(best_s)
                elif not fn_cert and first_fail_peak is None:
                    first_fail_peak = float(best_s)
                if j_cert:
                    c0_zero_cert_J = float(best_s)

            f_smear.append({
                "n": n,
                "d_test": d_test,
                "R_KL_n": st["R_KL_n"],
                "sigma2_R_KL": float(var * mp.mpf(st["R_KL_n"])),
                "zeros_Fn_sigma2r": [float(z[0]) for z in z_fn],
                "zeros_Fn_r": [float(z[1]) for z in z_fn],
                "zeros_Gsm_sigma2r": [float(z[0]) for z in z_gsm],
                "zeros_Gsm_r": [float(z[1]) for z in z_gsm],
                "zeros_Sad_sigma2r": [float(z[0]) for z in z_sad],
                "zeros_Sad_r": [float(z[1]) for z in z_sad],
                "C0_prezero_10pct_rel": c0_rel_10pct,
                "C0_lobe_cert_Fn_sigma2r": c0_zero_cert_Fn,
                "C0_lobe_cert_J_sigma2r": c0_zero_cert_J,
                "first_failed_lobe_sigma2r": first_fail_peak,
                "lobe_diagnostics": peaks_cert,
            })
        smear_validity[fname] = f_smear

    mp.mp.dps = old_dps
    return {
        "laguerre_integral_sanity_xi_n20_d200_s02": {
            "J_laguerre_integral": fstr(j_lag_chk, 10),
            "pass1_moment_ref": "0.72681125",
        },
        "bakry_emery_moments_and_curvatures": bakry_table,
        "certified_radius_upgrade_cheb_vs_BE_herbst": radius_upgrade,
        "cutoff_N0_shrinkage_cheb_vs_BE_herbst": cutoff_table,
        "gaussian_smeared_0F1_intermediate_window_validity": smear_validity,
    }


# ---------------------------------------------------------------------------
# P2-R2: Offset-Aware IBP Laguerre Margin & RH-GUARD-40 (B_{3,1}, B_{3,2})
# ---------------------------------------------------------------------------

def trapz_moments_0(fn, umax: str, npts: int, max_k: int) -> list[mp.mpf]:
    h = mp.mpf(umax) / npts
    us = [j * h for j in range(npts + 1)]
    vals = [fn(u) for u in us]
    ms = []
    for k in range(max_k + 1):
        s = mp.mpf("0.5") * (vals[0] if k == 0 else mp.mpf(0))
        for j in range(1, npts):
            s += (us[j] ** (2 * k)) * vals[j]
        s += mp.mpf("0.5") * ((us[-1] ** (2 * k)) * vals[-1])
        ms.append(s * h)
    return ms


def gamma_from_moments(ms: list[mp.mpf]) -> list[mp.mpf]:
    return [ms[k] * mp.factorial(k) / mp.factorial(2 * k) for k in range(len(ms))]


def recip_jensen_asc(gamma: list[mp.mpf], m: int, n: int) -> list[mp.mpf]:
    return [mp.binomial(m, j) * gamma[n + m - j] for j in range(m + 1)]


def assoc_laguerre_Q_eval(m_minus_1: int, n: int, y: mp.mpf) -> mp.mpf:
    s = mp.mpf(1)
    term = mp.mpf(1)
    for j in range(1, m_minus_1 + 1):
        term *= -mp.mpf(m_minus_1 - j + 1) * y / (mp.mpf(j) * (mp.mpf(n + j) - mp.mpf("0.5")))
        s += term
    return s


def step_critical_points(gamma: list[mp.mpf], m: int, n: int, roots_Am1: list[mp.mpc]) -> dict:
    Am = recip_jensen_asc(gamma, m, n)
    Am1 = recip_jensen_asc(gamma, m - 1, n)
    nr_crit = count_nonreal(roots_Am1, mp.mpf("1e-35"))
    real_crits = sorted([mp.re(r) for r in roots_Am1 if abs(mp.im(r)) <= mp.mpf("1e-35")], reverse=True)
    s_list = [-r for r in real_crits if r < 0]
    all_crit_neg_real = (nr_crit == 0 and len(s_list) == m - 1)
    Am2 = poly_deriv(Am1)
    s_polished = []
    for s in s_list:
        for _ in range(5):
            fv = poly_eval(Am1, -s)
            dfv = -poly_eval(Am2, -s)
            if abs(dfv) > 0:
                s -= fv / dfv
        s_polished.append(s)

    flipped = []
    mu_vals = []
    for idx, s_i in enumerate(s_polished, start=1):
        val = poly_eval(Am, -s_i)
        signed_val = ((-1) ** idx) * val
        if signed_val <= 0:
            flipped.append(idx)
        mu_vals.append(signed_val / (gamma[n] * (s_i ** m)))

    if all_crit_neg_real and not flipped and s_polished:
        s_hi = max(mp.mpf(2) * s_polished[-1], mp.mpf(1))
        while (((-1) ** m) * poly_eval(Am, -s_hi)) <= 0:
            s_hi *= 2
        pts = [mp.mpf(0)] + s_polished + [s_hi]
        Am_d = poly_deriv(Am)
        roots_Am = []
        for j in range(m):
            a_br, b_br = pts[j], pts[j + 1]
            fa_br = poly_eval(Am, -a_br)
            for _ in range(12):
                mid = (a_br + b_br) / 2
                fm_br = poly_eval(Am, -mid)
                if fa_br * fm_br <= 0:
                    b_br = mid
                else:
                    a_br, fa_br = mid, fm_br
            s_cur = (a_br + b_br) / 2
            for _ in range(7):
                fv = poly_eval(Am, -s_cur)
                dfv = -poly_eval(Am_d, -s_cur)
                if abs(dfv) == 0:
                    break
                s_next = s_cur - fv / dfv
                if a_br < s_next < b_br:
                    s_cur = s_next
                else:
                    s_cur = (a_br + b_br) / 2
            roots_Am.append(mp.mpc(-s_cur, 0))
        nr_Am = 0
    else:
        roots_Am = mp_poly_roots(Am, extraprec=50, maxsteps=1400)
        nr_Am = count_nonreal(roots_Am, mp.mpf("1e-35"))

    return {
        "m": m,
        "nr_Am": nr_Am,
        "roots_Am": roots_Am,
        "all_crit_neg_real": all_crit_neg_real,
        "s_list": s_polished,
        "flipped": flipped,
        "mu_vals": mu_vals,
    }


def run_p2_r2() -> dict:
    old_dps = mp.mp.dps
    mp.mp.dps = 80

    p0_c4, _, p2_c4 = phi_chi4_012(mp.mpf(0))
    Rf0_chi4 = -p2_c4 / (2 * p0_c4)

    b3_analysis = {}
    for K in (0, 1, 2, 3):
        L0 = log_b_pk_jet4(3, K, mp.mpf(0))
        Rf0_K = -L0[2]

        # Scan -L'', -L'''' and dR/dv on (0, 3.0] at dps=45 for speed
        mp.mp.dps = 45
        min_neg_L2 = mp.inf
        min_neg_L4 = mp.inf
        min_dRdv = mp.inf
        min_dRdv_u = mp.mpf(0)
        for idx in range(1, 151):
            u = mp.mpf(idx) / 50
            Lj = log_b_pk_jet4(3, K, u)
            L1, L2, L4 = Lj[1], 2 * Lj[2], 24 * Lj[4]
            if -L2 < min_neg_L2:
                min_neg_L2 = -L2
            if -L4 < min_neg_L4:
                min_neg_L4 = -L4
            dRdv = (-u * L2 + L1) / (4 * u * u * u)
            if dRdv < min_dRdv:
                min_dRdv = dRdv
                min_dRdv_u = u

        mp.mp.dps = 80
        max_m_K = 20 if K == 3 else 18

        def eval_b3K_fast(u: mp.mpf) -> mp.mpf:
            eu = mp.exp(2 * u)
            emu = mp.exp(-2 * u)
            val = 4 * mp.exp(-(mp.pi / 4) * mp.cosh(2 * u))
            for j in range(1, K + 1):
                val *= ((1 - mp.exp(-2 * mp.pi * j * eu)) * (1 - mp.exp(-2 * mp.pi * j * emu))) ** mp.mpf("1.5")
            return val

        ms_K = trapz_moments_0(eval_b3K_fast, "4.0", 240, max_m_K)
        gam_K = gamma_from_moments(ms_K)
        prev_r = mp_poly_roots(recip_jensen_asc(gam_K, 4, 0), extraprec=50)

        h_ibp = mp.mpf("4.0") / 220
        us_ibp = [j * h_ibp for j in range(221)]
        b_vals = [b_pk_012(3, K, u) for u in us_ibp] if K in (1, 2) else []

        m_rows = []
        for m in range(5, max_m_K + 1):
            info = step_critical_points(gam_K, m, 0, prev_r)
            prev_r = info["roots_Am"]
            s_list = info["s_list"]
            mu_vals = info["mu_vals"]
            no_cross = [idx for idx, s_i in enumerate(s_list, start=1) if 1 / (4 * s_i) < Rf0_K]
            cross = [idx for idx, s_i in enumerate(s_list, start=1) if 1 / (4 * s_i) >= Rf0_K]
            min_mu = min(mu_vals) if mu_vals else None
            min_idx = (mu_vals.index(min_mu) + 1) if mu_vals else None

            if m >= 14 or info["flipped"] or info["nr_Am"] > 0:
                entry = {
                    "m": m,
                    "nr_Am": info["nr_Am"],
                    "all_crit_neg_real": info["all_crit_neg_real"],
                    "flipped_indices": info["flipped"],
                    "min_mu": float(min_mu) if min_mu is not None else None,
                    "min_mu_idx": min_idx,
                    "min_idx_in_no_cross": (min_idx in no_cross) if min_idx is not None else None,
                    "no_cross_indices": no_cross,
                    "cross_indices": cross,
                }
                if K in (1, 2) and m in (15, 16, 17) and min_idx is not None:
                    s_i = s_list[min_idx - 1]
                    Am_poly = recip_jensen_asc(gam_K, m, 0)
                    lhs = (mp.mpf(m) - mp.mpf("0.5")) * poly_eval(Am_poly, -s_i) / ((-s_i) ** m)
                    tot_ibp = offset_ibp = excess_ibp = mp.mpf(0)
                    c_off = Rf0_K - 1 / (4 * s_i)
                    for j in range(1, 221):
                        u_j = us_ibp[j]
                        wt_t = mp.mpf("0.5") if j == 220 else mp.mpf(1)
                        p0, p1, _ = b_vals[j]
                        y_j = (u_j * u_j) / (4 * s_i)
                        qv = assoc_laguerre_Q_eval(m - 1, 0, y_j)
                        R_u2 = -p1 / (2 * u_j * p0)
                        tot_ibp += wt_t * (-(y_j * p0 + (u_j / 2) * p1) * qv)
                        offset_ibp += wt_t * ((u_j * u_j * p0 * c_off) * qv)
                        excess_ibp += wt_t * ((u_j * u_j * p0 * (R_u2 - Rf0_K)) * qv)
                    tot_ibp *= h_ibp
                    offset_ibp *= h_ibp
                    excess_ibp *= h_ibp
                    rel_err = abs(lhs - tot_ibp) / max(mp.mpf(1), abs(lhs))
                    sgn_req = (-1) ** (min_idx + m)
                    entry["ibp_min_idx_check"] = {
                        "idx": min_idx,
                        "s_i": float(s_i),
                        "inv_4s_i": float(1 / (4 * s_i)),
                        "Rf0_minus_inv4s": float(c_off),
                        "ibp_rel_err": fstr(rel_err, 6),
                        "signed_lhs": fstr(sgn_req * lhs, 10),
                        "signed_offset_part": fstr(sgn_req * offset_ibp, 10),
                        "signed_excess_part": fstr(sgn_req * excess_ibp, 10),
                    }
                m_rows.append(entry)

        b3_analysis[f"B_3_{K}"] = {
            "K": K,
            "Rf0": float(Rf0_K),
            "Rf0_str": fstr(Rf0_K, 20),
            "Rf0_minus_Rf0_chi4": float(Rf0_K - Rf0_chi4),
            "min_neg_L2_on_0_3": float(min_neg_L2),
            "min_neg_L4_on_0_3": float(min_neg_L4),
            "min_dRdv_on_0_3": float(min_dRdv),
            "min_dRdv_u": float(min_dRdv_u),
            "is_square_coord_log_concave_on_0_3": bool(min_dRdv >= 0),
            "rows_m14_up": m_rows,
        }

    # --- Part 2B: xi, chi4, chi12 across n = 0..5, m = 5..20 ---
    fam_configs_2b = {
        "xi": ("3.8", 220, phi_xi_012),
        "chi4": ("4.5", 220, phi_chi4_012),
        "chi12": ("4.6", 220, phi_chi12_012),
    }
    fam_2b_results = {}
    for fname, (umax, npts, fn012) in fam_configs_2b.items():
        p0, _, p2 = fn012(mp.mpf(0))
        rf0 = -p2 / (2 * p0)
        ms = trapz_moments_0(lambda u: fn012(u)[0], umax, npts, 25)
        gam = gamma_from_moments(ms)

        n_rows = {}
        any_flip_all = False
        any_nocross_flip_all = False
        for n in range(0, 6):
            prev_r = mp_poly_roots(recip_jensen_asc(gam, 4, n), extraprec=50)
            m_data = []
            log_mus_fit = []
            for m in range(5, 21):
                info = step_critical_points(gam, m, n, prev_r)
                prev_r = info["roots_Am"]
                s_list = info["s_list"]
                mu_vals = info["mu_vals"]
                no_cross = [idx for idx, s_i in enumerate(s_list, start=1) if 1 / (4 * s_i) < rf0]
                if info["flipped"]:
                    any_flip_all = True
                    if any(i in no_cross for i in info["flipped"]):
                        any_nocross_flip_all = True
                min_mu = min(mu_vals)
                min_idx = mu_vals.index(min_mu) + 1
                if m >= 10 and min_mu > 0:
                    log_mus_fit.append((m, float(mp.log(min_mu))))
                if m in (5, 10, 15, 20):
                    m_data.append({
                        "m": m,
                        "nr_Am": info["nr_Am"],
                        "flipped": info["flipped"],
                        "min_mu": float(min_mu),
                        "min_idx": min_idx,
                        "min_in_no_cross": (min_idx in no_cross),
                        "no_cross_count": len(no_cross),
                    })
            xs = [t[0] for t in log_mus_fit]
            ys = [t[1] for t in log_mus_fit]
            xm = sum(xs) / len(xs)
            ym = sum(ys) / len(ys)
            slope = sum((x - xm) * (y - ym) for x, y in zip(xs, ys)) / sum((x - xm) ** 2 for x in xs)
            intercept = ym - slope * xm
            alpha_fit = -slope
            local_alphas = [ys[i - 1] - ys[i] for i in range(6, len(ys))]
            ss_res = sum((y - (intercept + slope * x)) ** 2 for x, y in zip(xs, ys))
            ss_tot = sum((y - ym) ** 2 for y in ys)
            r2 = 1.0 - ss_res / ss_tot if ss_tot > 0 else 1.0

            n_rows[f"n={n}"] = {
                "alpha_fit_m10_20": alpha_fit,
                "c_prefactor_fit": math.exp(intercept),
                "fit_R2": r2,
                "local_step_alphas_m16_20": local_alphas,
                "sample_rows": m_data,
            }

        fam_2b_results[fname] = {
            "Rf0": float(rf0),
            "Rf0_str": fstr(rf0, 20),
            "any_flip_n0_5_m5_20": any_flip_all,
            "any_nocross_flip_n0_5_m5_20": any_nocross_flip_all,
            "by_n": n_rows,
        }

    mp.mp.dps = old_dps
    return {
        "Rf0_chi4_str": fstr(Rf0_chi4, 20),
        "part_2A_RH_GUARD_40_B_3_K": b3_analysis,
        "part_2B_t0_margin_decay_n0_5_m5_20": fam_2b_results,
    }


# ---------------------------------------------------------------------------
# P2-R3: Debiased Riesz-alpha Prime-Rail + Analytic Swept-Disk Fubini Bridge
# ---------------------------------------------------------------------------

def find_lfunc_zeros_grid(fn, umax: str, npts: int, Tmax: int) -> list[mp.mpf]:
    h = mp.mpf(umax) / npts
    us = [j * h for j in range(npts + 1)]
    vals = [fn(u) for u in us]

    def F(t: mp.mpf) -> mp.mpf:
        s = mp.mpf("0.5") * vals[0] + mp.mpf("0.5") * vals[-1] * mp.cos(t * us[-1])
        for j in range(1, npts):
            s += vals[j] * mp.cos(t * us[j])
        return s * h

    ts = []
    dt = mp.mpf("0.2")
    t = mp.mpf("0.2")
    prev = F(t)
    while t < mp.mpf(Tmax):
        t2 = t + dt
        cur = F(t2)
        if prev * cur <= 0:
            a, b, fa = t, t2, prev
            for _ in range(24):
                mid = (a + b) / 2
                fm = F(mid)
                if fa * fm <= 0:
                    b = mid
                else:
                    a, fa = mid, fm
            ts.append((a + b) / 2)
        t, prev = t2, cur
    return ts


def run_p2_r3() -> dict:
    old_dps = mp.mp.dps
    mp.mp.dps = 55

    # Exact s = 0 pole constants
    neg_zeta_ld_0 = -mp.log(2 * mp.pi)

    def L_chi4(s: mp.mpf) -> mp.mpf:
        return (mp.mpf(4) ** (-s)) * (mp.zeta(s, mp.mpf(1) / 4) - mp.zeta(s, mp.mpf(3) / 4))

    neg_chi4_ld_0 = 2 * mp.log(2) - 2 * mp.log(mp.gamma(mp.mpf(1) / 4) / mp.gamma(mp.mpf(3) / 4))
    neg_chi4_ld_0_chk = -mp.diff(L_chi4, mp.mpf(0)) / L_chi4(mp.mpf(0))

    def L_chi12(s: mp.mpf) -> mp.mpf:
        return (mp.mpf(12) ** (-s)) * (
            mp.zeta(s, mp.mpf(1) / 12)
            - mp.zeta(s, mp.mpf(5) / 12)
            - mp.zeta(s, mp.mpf(7) / 12)
            + mp.zeta(s, mp.mpf(11) / 12)
        )

    L12_d1 = mp.diff(L_chi12, mp.mpf(0), 1)
    L12_d2 = mp.diff(L_chi12, mp.mpf(0), 2)
    b0_chi12 = -L12_d2 / (2 * L12_d1)

    A0_prim = neg_zeta_ld_0 + mp.mpf("0.5") * neg_chi4_ld_0 + mp.mpf("0.5") * b0_chi12
    A0_mod12 = A0_prim + mp.mpf("0.5") * mp.log(2) + mp.mpf("0.75") * mp.log(3)

    H_harm = {1: mp.mpf(1), 2: mp.mpf("1.5"), 3: mp.mpf(11) / 6}
    c_mod12 = {a: -mp.mpf(5) / (2 * a) for a in (1, 2, 3)}
    d_mod12 = {a: (A0_mod12 - (-mp.mpf(5) / 2) * H_harm[a]) / a for a in (1, 2, 3)}
    c_prim = {a: -mp.mpf(1) / (2 * a) for a in (1, 2, 3)}
    d_prim = {a: (A0_prim - (-mp.mpf(1) / 2) * H_harm[a]) / a for a in (1, 2, 3)}

    zeros_xi = [mp.im(mp.zetazero(j)) for j in range(1, 51)]
    zeros_chi4 = find_lfunc_zeros_grid(lambda u: phi_chi4_012(u)[0], "4.5", 140, 100)
    zeros_chi12 = find_lfunc_zeros_grid(lambda u: phi_chi12_012(u)[0], "4.5", 140, 100)

    A_tot = {}
    for alpha in (1, 2, 3):
        fac = mp.factorial(alpha - 1)
        total = mp.mpf(0)
        for lam_q, zlist in [(mp.mpf(1), zeros_xi), (mp.mpf("0.5"), zeros_chi4), (mp.mpf("0.5"), zeros_chi12)]:
            sub = mp.mpf(0)
            for g in zlist:
                prod_sq = mp.mpf(1)
                for j in range(alpha + 1):
                    prod_sq *= ((mp.mpf("0.5") + j) ** 2 + g * g)
                sub += fac / mp.sqrt(prod_sq)
            total += 2 * lam_q * sub
        tail = mp.mpf(0)
        for lam_q, q, Tq in [(mp.mpf(1), 1, zeros_xi[-1]), (mp.mpf("0.5"), 4, mp.mpf(100)), (mp.mpf("0.5"), 12, mp.mpf(100))]:
            tail += 2 * lam_q * fac / (mp.pi * alpha * (Tq ** alpha)) * (mp.log(q * Tq / (2 * mp.pi)) + mp.mpf(1) / alpha)
        A_tot[alpha] = total + tail

    # Exact integer prime-power sieve up to X_MAX = 544,320 = 420 * 6^4
    mp.mp.dps = 25
    X_MAX = 420 * (6 ** 4)
    is_prime = bytearray([1]) * (X_MAX + 1)
    is_prime[0] = is_prime[1] = 0
    for p in range(2, math.isqrt(X_MAX) + 1):
        if is_prime[p]:
            is_prime[p * p : X_MAX + 1 : p] = bytearray(len(range(p * p, X_MAX + 1, p)))

    w_table = [0] * 12
    w_table[1] = 2
    w_table[5] = 1
    w_table[11] = 1

    events_mod12 = []
    events_23 = []
    for p in range(2, X_MAX + 1):
        if is_prime[p]:
            lp = mp.log(p)
            pk = p
            k_exp = 1
            while pk <= X_MAX:
                if p == 2:
                    events_23.append((pk, lp))
                elif p == 3:
                    w3 = mp.mpf("0.5") if (k_exp % 2 == 1) else mp.mpf("1.5")
                    events_23.append((pk, w3 * lp))
                else:
                    w = w_table[pk % 12]
                    if w:
                        events_mod12.append((pk, w * lp))
                pk *= p
                k_exp += 1
    events_mod12.sort(key=lambda t: t[0])
    events_23.sort(key=lambda t: t[0])

    eval_set = set(range(2, 10001, 2))
    eval_set.update(range(10020, 100001, 20))
    eval_set.update(range(100100, X_MAX + 1, 100))
    eval_set.update(range(374400, 374461, 2))
    anchors = [420 * (m ** 4) for m in range(1, 7)]
    eval_set.update(anchors)
    sorted_xs = sorted(eval_set)

    S0 = S1 = S2 = S3 = mp.mpf(0)
    D0 = D1 = D2 = D3 = mp.mpf(0)
    ev12_i = ev23_i = 0
    n12 = len(events_mod12)
    n23 = len(events_23)

    last_raw = {1: None, 2: None, 3: None}
    last_smooth_deb = {1: None, 2: None, 3: None}
    last_disc23_deb = {1: None, 2: None, 3: None}
    min_after_10k_raw = {1: mp.inf, 2: mp.inf, 3: mp.inf}
    min_after_10k_smooth = {1: mp.inf, 2: mp.inf, 3: mp.inf}
    min_after_10k_disc23 = {1: mp.inf, 2: mp.inf, 3: mp.inf}
    mean_sum_smooth = {1: mp.mpf(0), 2: mp.mpf(0), 3: mp.mpf(0)}
    mean_sum_raw = {1: mp.mpf(0), 2: mp.mpf(0), 3: mp.mpf(0)}
    mean_cnt = 0
    anchor_snaps = {}

    for x in sorted_xs:
        while ev12_i < n12 and events_mod12[ev12_i][0] <= x:
            pk, val = events_mod12[ev12_i]
            pk_mp = mp.mpf(pk)
            S0 += val
            S1 += pk_mp * val
            pk2 = pk_mp * pk_mp
            S2 += pk2 * val
            S3 += pk2 * pk_mp * val
            ev12_i += 1
        while ev23_i < n23 and events_23[ev23_i][0] <= x:
            pk, val = events_23[ev23_i]
            pk_mp = mp.mpf(pk)
            D0 += val
            D1 += pk_mp * val
            pk2 = pk_mp * pk_mp
            D2 += pk2 * val
            D3 += pk2 * pk_mp * val
            ev23_i += 1

        x_mp = mp.mpf(x)
        sx = mp.sqrt(x_mp)
        lx = mp.log(x_mp)
        x2 = x_mp * x_mp
        x3 = x2 * x_mp

        Rs = {
            1: (x_mp * S0 - S1) / x_mp,
            2: (x2 * S0 - 2 * x_mp * S1 + S2) / (2 * x2),
            3: (x3 * S0 - 3 * x2 * S1 + 3 * x_mp * S2 - S3) / (3 * x3),
        }
        Dels = {
            1: (x_mp * D0 - D1) / x_mp,
            2: (x2 * D0 - 2 * x_mp * D1 + D2) / (2 * x2),
            3: (x3 * D0 - 3 * x2 * D1 + 3 * x_mp * D2 - D3) / (3 * x3),
        }
        mains = {1: x_mp / 2, 2: x_mp / 6, 3: x_mp / 12}

        for a in (1, 2, 3):
            res_raw = (Rs[a] - mains[a]) / sx
            res_smooth = (Rs[a] - mains[a] - (c_mod12[a] * lx + d_mod12[a])) / sx
            res_disc23 = (Rs[a] + Dels[a] - mains[a] - (c_prim[a] * lx + d_prim[a])) / sx
            if res_raw < -A_tot[a]:
                last_raw[a] = x
            if res_smooth < -A_tot[a]:
                last_smooth_deb[a] = x
            if res_disc23 < -A_tot[a]:
                last_disc23_deb[a] = x
            if x >= 10000:
                if res_raw < min_after_10k_raw[a]:
                    min_after_10k_raw[a] = res_raw
                if res_smooth < min_after_10k_smooth[a]:
                    min_after_10k_smooth[a] = res_smooth
                if res_disc23 < min_after_10k_disc23[a]:
                    min_after_10k_disc23[a] = res_disc23
                mean_sum_raw[a] += res_raw
                mean_sum_smooth[a] += res_smooth
        if x >= 10000:
            mean_cnt += 1
        if x in anchors:
            anchor_snaps[str(x)] = {
                str(a): {
                    "raw": float((Rs[a] - mains[a]) / sx),
                    "smooth_debiased": float((Rs[a] - mains[a] - (c_mod12[a] * lx + d_mod12[a])) / sx),
                    "disc23_debiased": float((Rs[a] + Dels[a] - mains[a] - (c_prim[a] * lx + d_prim[a])) / sx),
                    "minus_A_alpha": float(-A_tot[a]),
                }
                for a in (1, 2, 3)
            }

    # --- Part 3B: Analytic Swept-Disk Fubini Second-Moment Floor (C^2 vs C^3, T in [15, 80]) ---
    mp.mp.dps = 22
    base_zeros_45 = [mp.mpc(g, 0) for g in zeros_xi[:45]]

    def bump_val(c: mp.mpf, a: mp.mpf, b: mp.mpf, deg: int) -> mp.mpf:
        if c <= a or c >= b:
            return mp.mpf(0)
        mid = (a + b) / 2
        half = (b - a) / 2
        s = (c - mid) / half
        return (1 - s * s) ** deg

    def bump_antideriv(c: mp.mpf, a: mp.mpf, b: mp.mpf, deg: int) -> mp.mpf:
        mid = (a + b) / 2
        half = (b - a) / 2
        s = (c - mid) / half
        if s <= -1:
            s = mp.mpf(-1)
        elif s >= 1:
            s = mp.mpf(1)
        s2 = s * s
        if deg == 3:
            val = s * (1 - s2 + (mp.mpf(3) / 5) * s2 * s2 - (mp.mpf(1) / 7) * s2 * s2 * s2)
        else:
            val = s * (
                1
                - (mp.mpf(4) / 3) * s2
                + (mp.mpf(6) / 5) * s2 * s2
                - (mp.mpf(4) / 7) * s2 * s2 * s2
                + (mp.mpf(1) / 9) * (s2 ** 4)
            )
        return half * val

    def bump_int(lo: mp.mpf, hi: mp.mpf, a: mp.mpf, b: mp.mpf, deg: int) -> mp.mpf:
        lo_c = max(lo, a)
        hi_c = min(hi, b)
        if hi_c <= lo_c:
            return mp.mpf(0)
        return bump_antideriv(hi_c, a, b, deg) - bump_antideriv(lo_c, a, b, deg)

    def exact_swept_loss_poly(zeros_list: list[mp.mpc], a: mp.mpf, b: mp.mpf, deg: int) -> mp.mpf:
        tot = mp.mpf(0)
        for rho in zeros_list:
            x = mp.re(rho)
            y = abs(mp.im(rho))
            if x + 1 <= a or x - 1 >= b:
                continue
            if y < 1:
                dx1 = mp.sqrt(1 - y * y)
                tot += bump_int(x - dx1, x + dx1, a, b, deg)
            if y < mp.mpf("0.5"):
                dx2 = mp.sqrt(mp.mpf("0.25") - y * y)
                tot -= bump_int(x - mp.mpf("0.5") - dx2, x - mp.mpf("0.5") + dx2, a, b, deg)
                tot -= bump_int(x + mp.mpf("0.5") - dx2, x + mp.mpf("0.5") + dx2, a, b, deg)
        return tot

    def S_cont_fd(zeros_list: list[mp.mpc], a: mp.mpf, b: mp.mpf, deg: int, eps: mp.mpf) -> mp.mpf:
        def avg_over_t(r0: mp.mpf, shifted: bool) -> mp.mpf:
            n_pan = 16
            ht = (2 * eps) / n_pan
            acc = mp.mpf(0)
            for k in range(n_pan + 1):
                t = (r0 - eps) + k * ht
                sw = mp.mpf(1) if k in (0, n_pan) else (mp.mpf(4) if k % 2 == 1 else mp.mpf(2))
                s_t = mp.mpf(0)
                for rho in zeros_list:
                    x = mp.re(rho)
                    y = abs(mp.im(rho))
                    if y >= t:
                        continue
                    if not shifted:
                        if x + t <= a or x - t >= b:
                            continue
                        dx = mp.sqrt(t * t - y * y)
                        s_t += bump_int(x - dx, x + dx, a, b, deg)
                    else:
                        if x + mp.mpf("0.5") + t <= a or x - mp.mpf("0.5") - t >= b:
                            continue
                        dx = mp.sqrt(t * t - y * y)
                        s_t += bump_int(x - mp.mpf("0.5") - dx, x - mp.mpf("0.5") + dx, a, b, deg)
                        s_t += bump_int(x + mp.mpf("0.5") - dx, x + mp.mpf("0.5") + dx, a, b, deg)
                acc += sw * (s_t / t)
            return r0 * (acc * ht / 3) / (2 * eps)

        return avg_over_t(mp.mpf(1), False) - avg_over_t(mp.mpf("0.5"), True)

    def ugrid_both_bumps_T15_45(zeros_list: list[mp.mpc], eps1: mp.mpf, eps2: mp.mpf, dc_inv: int = 100) -> dict:
        """Compute uniform c-grid (dc=0.01) FD values for BOTH C^2 (deg=3) and C^3 (deg=4) in one pass."""
        a_int, b_int = 15, 45
        a, b = mp.mpf(a_int), mp.mpf(b_int)
        c_lo = mp.mpf(a_int - 1)
        n_c = (b_int - a_int + 2) * dc_inv
        dc = mp.mpf(1) / dc_inv
        r_list = [1 + eps1, 1 - eps1, mp.mpf("0.5") + eps1, mp.mpf("0.5") - eps1,
                  1 + eps2, 1 - eps2, mp.mpf("0.5") + eps2, mp.mpf("0.5") - eps2]
        lrs = [mp.log(r) for r in r_list]
        near_z = [rho for rho in zeros_list if a - 3 <= mp.re(rho) <= b + 3]
        far_z = [rho for rho in zeros_list if not (a - 3 <= mp.re(rho) <= b + 3)]
        const_sub = sum(2 * mp.log(abs(rho)) for rho in zeros_list)
        acc = {3: ([mp.mpf(0)] * 8, [mp.mpf(0)] * 8), 4: ([mp.mpf(0)] * 8, [mp.mpf(0)] * 8)}
        for j in range(n_c):
            c = c_lo + (j + mp.mpf("0.5")) * dc
            w3_0 = bump_val(c, a, b, 3) * dc
            w3_1 = (bump_val(c + mp.mpf("0.5"), a, b, 3) + bump_val(c - mp.mpf("0.5"), a, b, 3)) * dc
            if w3_0 == 0 and w3_1 == 0:
                continue
            w4_0 = bump_val(c, a, b, 4) * dc
            w4_1 = (bump_val(c + mp.mpf("0.5"), a, b, 4) + bump_val(c - mp.mpf("0.5"), a, b, 4)) * dc
            far_v = -const_sub
            for rho in far_z:
                far_v += mp.log(abs(c - rho)) + mp.log(abs(c + rho))
            dists = []
            for rho in near_z:
                dm = abs(c - rho)
                dp = abs(c + rho)
                if dm < 2 or dp < 2:
                    dists.append((dm, dp))
                else:
                    far_v += mp.log(dm) + mp.log(dp)
            for idx_r, r in enumerate(r_list):
                val = far_v
                lr = lrs[idx_r]
                for dm, dp in dists:
                    val += (lr if dm < r else mp.log(dm)) + (lr if dp < r else mp.log(dp))
                acc[3][0][idx_r] += w3_0 * val
                acc[3][1][idx_r] += w3_1 * val
                acc[4][0][idx_r] += w4_0 * val
                acc[4][1][idx_r] += w4_1 * val
        out_d = {}
        for deg in (3, 4):
            ap, am = acc[deg]
            f1 = (ap[0] - ap[1]) / (2 * eps1) - mp.mpf("0.5") * (am[2] - am[3]) / (2 * eps1)
            f2 = (ap[4] - ap[5]) / (2 * eps2) - mp.mpf("0.5") * (am[6] - am[7]) / (2 * eps2)
            out_d[deg] = (f1, f2, (4 * f2 - f1) / 3)
        return out_d

    swept_windows = [
        ("T_15_45", 15, 45, 25),
        ("T_45_75", 45, 75, 60),
        ("T_15_80", 15, 80, 50),
    ]
    y0_grid = [mp.mpf(0), mp.mpf("0.005"), mp.mpf("0.01"), mp.mpf("0.02"), mp.mpf("0.05"), mp.mpf("0.1")]
    eps1 = mp.mpf("0.05")
    eps2 = mp.mpf("0.025")

    ugrid_base_t15 = ugrid_both_bumps_T15_45(base_zeros_45, eps1, eps2, dc_inv=50)
    ugrid_extra_cache = {}
    for y0 in y0_grid:
        if y0 > 0:
            ugrid_extra_cache[y0] = ugrid_both_bumps_T15_45([mp.mpc(25, y0), mp.mpc(25, -y0)], eps1, eps2, dc_inv=50)

    swept_results = {}
    for wname, a_int, b_int, c0_int in swept_windows:
        a_mp, b_mp, c0_mp = mp.mpf(a_int), mp.mpf(b_int), mp.mpf(c0_int)
        w_dict = {}
        for b_label, deg in [("C2_u3", 3), ("C3_u4", 4)]:
            phi_c0 = bump_val(c0_mp, a_mp, b_mp, deg)
            base_fd1 = S_cont_fd(base_zeros_45, a_mp, b_mp, deg, eps1)
            base_fd2 = S_cont_fd(base_zeros_45, a_mp, b_mp, deg, eps2)
            base_rich = (4 * base_fd2 - base_fd1) / 3

            y_rows = []
            for y0 in y0_grid:
                extra = [mp.mpc(c0_mp, y0), mp.mpc(c0_mp, -y0)] if y0 > 0 else []
                s_ex = exact_swept_loss_poly(base_zeros_45 + extra, a_mp, b_mp, deg)
                if extra:
                    e_fd1 = S_cont_fd(extra, a_mp, b_mp, deg, eps1)
                    e_fd2 = S_cont_fd(extra, a_mp, b_mp, deg, eps2)
                else:
                    e_fd1 = e_fd2 = mp.mpf(0)
                s_fd1 = base_fd1 + e_fd1
                s_fd2 = base_fd2 + e_fd2
                s_rich = (4 * s_fd2 - s_fd1) / 3
                row = {
                    "y0": float(y0),
                    "S_exact": float(s_ex),
                    "S_cont_fd_005": float(s_fd1),
                    "S_cont_fd_0025": float(s_fd2),
                    "S_cont_richardson": float(s_rich),
                    "err_fd_005": float(s_fd1 - s_ex),
                    "err_fd_0025": float(s_fd2 - s_ex),
                    "err_richardson": float(s_rich - s_ex),
                    "SNR_fd_0025": float(s_fd2 / abs(base_fd2)) if abs(base_fd2) > 0 else None,
                    "SNR_richardson": float(s_rich / abs(base_rich)) if abs(base_rich) > 0 else None,
                }
                if wname == "T_15_45":
                    ub1, ub2, ubr = ugrid_base_t15[deg]
                    if y0 > 0:
                        ue1, ue2, uer = ugrid_extra_cache[y0][deg]
                    else:
                        ue1 = ue2 = uer = mp.mpf(0)
                    row["S_ugrid_dc002_fd005"] = float(ub1 + ue1)
                    row["S_ugrid_dc002_fd0025"] = float(ub2 + ue2)
                    row["S_ugrid_dc002_rich"] = float(ubr + uer)
                y_rows.append(row)

            def min_y0_for(key_snr: str) -> float | None:
                for r in y_rows:
                    if r["y0"] > 0 and r[key_snr] is not None and r[key_snr] >= 5.0:
                        return r["y0"]
                return None

            y0_floor_fd0025 = float(mp.sqrt(5 * abs(base_fd2) / (6 * phi_c0)))
            y0_floor_rich = float(mp.sqrt(5 * abs(base_rich) / (6 * phi_c0)))
            w_dict[b_label] = {
                "phi_at_c0": float(phi_c0),
                "baseline_y0_0_fd005": float(base_fd1),
                "baseline_y0_0_fd0025": float(base_fd2),
                "baseline_y0_0_richardson": float(base_rich),
                "implied_SNR5_y0_floor_fd0025": y0_floor_fd0025,
                "implied_SNR5_y0_floor_richardson": y0_floor_rich,
                "grid_min_detected_y0_fd0025": min_y0_for("SNR_fd_0025"),
                "grid_min_detected_y0_richardson": min_y0_for("SNR_richardson"),
                "cases": y_rows,
            }
        swept_results[wname] = w_dict

    mp.mp.dps = old_dps
    return {
        "part_3A_debiased_riesz_prime_rail": {
            "X_MAX": X_MAX,
            "s0_pole_constants": {
                "neg_zeta_ld_0": fstr(neg_zeta_ld_0, 20),
                "neg_chi4_ld_0": fstr(neg_chi4_ld_0, 20),
                "neg_chi4_ld_0_diff_check": fstr(abs(neg_chi4_ld_0 - neg_chi4_ld_0_chk), 6),
                "b0_chi12": fstr(b0_chi12, 20),
                "A0_prim": fstr(A0_prim, 20),
                "A0_mod12": fstr(A0_mod12, 20),
                "c_mod12": {str(a): fstr(c_mod12[a], 10) for a in (1, 2, 3)},
                "d_mod12": {str(a): fstr(d_mod12[a], 16) for a in (1, 2, 3)},
                "c_prim": {str(a): fstr(c_prim[a], 10) for a in (1, 2, 3)},
                "d_prim": {str(a): fstr(d_prim[a], 16) for a in (1, 2, 3)},
            },
            "A_alpha_total_est": {str(a): float(A_tot[a]) for a in (1, 2, 3)},
            "last_crossing_below_minus_A_alpha_sqrt_x_le_544320": {
                "raw": {str(a): last_raw[a] for a in (1, 2, 3)},
                "smooth_debiased": {str(a): last_smooth_deb[a] for a in (1, 2, 3)},
                "discrete_23_restored_debiased": {str(a): last_disc23_deb[a] for a in (1, 2, 3)},
            },
            "min_residual_x_ge_10000": {
                "raw": {str(a): float(min_after_10k_raw[a]) for a in (1, 2, 3)},
                "smooth_debiased": {str(a): float(min_after_10k_smooth[a]) for a in (1, 2, 3)},
                "discrete_23_restored_debiased": {str(a): float(min_after_10k_disc23[a]) for a in (1, 2, 3)},
            },
            "mean_residual_x_ge_10000": {
                "raw": {str(a): float(mean_sum_raw[a] / mean_cnt) for a in (1, 2, 3)},
                "smooth_debiased": {str(a): float(mean_sum_smooth[a] / mean_cnt) for a in (1, 2, 3)},
            },
            "anchor_snapshots": anchor_snaps,
        },
        "part_3B_swept_disk_fubini_floor": swept_results,
    }


def main() -> None:
    t0_all = time.time()
    out = {}
    for name, fn in [
        ("P2_R1", run_p2_r1),
        ("P2_R2", run_p2_r2),
        ("P2_R3", run_p2_r3),
    ]:
        t0 = time.time()
        res = fn()
        dt = round(time.time() - t0, 3)
        out[name] = {"elapsed_s": dt, **res}
        print(f"[{name}] finished in {dt}s", flush=True)

    out["total_elapsed_s"] = round(time.time() - t0_all, 3)
    OUT_JSON.write_text(json.dumps(out, indent=2) + "\n")
    print(f"All 3 Pass-2 sections written to {OUT_JSON} in {out['total_elapsed_s']}s")


if __name__ == "__main__":
    main()
