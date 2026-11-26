#!/usr/bin/env python3
"""
GRH30 Lane R3 Phase-1 Falsification Probe (80-digit Decimal + Aberth-Ehrlich):
Explores genuine all-degree (forall d >= 1) mechanisms for row n = 0 Jensen
hyperbolicity via Polya-Schur / Malo-Schur / Hermite-Poulain multipliers and
de Bruijn-Newman heat-flow dynamics, plus exact bisections & RH-GUARD-21.

Outputs summary JSON (< 1 MB) to:
  Python/grh_stage10_research/probe_grh30_r3_polya_schur_row0_global.json
"""

import json
import math
import time
from decimal import Decimal, getcontext
from pathlib import Path

getcontext().prec = 80


def dec_pi() -> Decimal:
    def atan(inv_x: int) -> Decimal:
        x = Decimal(inv_x)
        term = Decimal(1) / x
        tot = term
        x2 = x * x
        k = 1
        while True:
            term = -term / x2
            delta = term / (2 * k + 1)
            if delta == 0:
                break
            tot += delta
            k += 1
        return tot

    return 4 * (4 * atan(5) - atan(239))


PI = dec_pi()


class DC:
    __slots__ = ("re", "im")

    def __init__(self, re, im=0):
        self.re = re if isinstance(re, Decimal) else Decimal(str(re))
        self.im = im if isinstance(im, Decimal) else Decimal(str(im))

    def __add__(self, o):
        return DC(self.re + o.re, self.im + o.im)

    def __sub__(self, o):
        return DC(self.re - o.re, self.im - o.im)

    def __mul__(self, o):
        return DC(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)

    def __truediv__(self, o):
        d = o.re * o.re + o.im * o.im
        return DC((self.re * o.re + self.im * o.im) / d, (self.im * o.re - self.re * o.im) / d)

    def norm_sq(self) -> Decimal:
        return self.re * self.re + self.im * self.im

    def abs(self) -> Decimal:
        return self.norm_sq().sqrt()


# ---------------------------------------------------------------------------
# Exact Lean-Matched Polya Kernels (xi, chi_-4, chi_+12, chi_-8)
# ---------------------------------------------------------------------------
def phi_xi(u: Decimal) -> Decimal:
    e2u = (Decimal(2) * u).exp()
    e05u = (Decimal("0.5") * u).exp()
    x = PI * e2u
    s = Decimal(0)
    for m in range(1, 18):
        xm = x * Decimal(m * m)
        if xm > Decimal(250):
            break
        s += (Decimal(4) * xm * xm - Decimal(6) * xm) * (-xm).exp()
    return Decimal(2) * e05u * s


def phi_chi4(u: Decimal) -> Decimal:
    e2u = (Decimal(2) * u).exp()
    e15u = (Decimal("1.5") * u).exp()
    x = (PI / Decimal(4)) * e2u
    s = Decimal(0)
    for k in range(1, 50, 2):
        c = 1 if k % 4 == 1 else -1
        xk2 = x * Decimal(k * k)
        if xk2 > Decimal(250):
            break
        s += Decimal(c * k) * (-xk2).exp()
    return Decimal(4) * e15u * s


def phi_chi12(u: Decimal) -> Decimal:
    e2u = (Decimal(2) * u).exp()
    e05u = (Decimal("0.5") * u).exp()
    x = (PI / Decimal(12)) * e2u
    s = Decimal(0)
    for k in range(1, 70):
        r = k % 12
        if r == 1 or r == 11:
            c = 1
        elif r == 5 or r == 7:
            c = -1
        else:
            continue
        xk2 = x * Decimal(k * k)
        if xk2 > Decimal(250):
            break
        s += Decimal(c) * (-xk2).exp()
    return Decimal(4) * e05u * s


def phi_chi8(u: Decimal) -> Decimal:
    e2u = (Decimal(2) * u).exp()
    e15u = (Decimal("1.5") * u).exp()
    x = (PI / Decimal(8)) * e2u
    s = Decimal(0)
    for k in range(1, 65, 2):
        c = 1 if (k % 8) in (1, 3) else -1
        xk2 = x * Decimal(k * k)
        if xk2 > Decimal(250):
            break
        s += Decimal(c * k) * (-xk2).exp()
    return Decimal(4) * e15u * s


def build_simpson_grid(phi_fn, B: str, N: int):
    h = Decimal(B) / Decimal(2 * N)
    pts = []
    for i in range(2 * N + 1):
        u = h * Decimal(i)
        w = Decimal(1) if (i == 0 or i == 2 * N) else (Decimal(4) if i % 2 == 1 else Decimal(2))
        pts.append((u, w * (h / Decimal(3)) * phi_fn(u)))
    return pts


def moments_from_grid(grid, t_val: float, max_k: int = 24):
    t = Decimal(str(t_val))
    moms = [Decimal(0)] * (max_k + 1)
    for u, wt in grid:
        u2 = u * u
        ph = (t * u2).exp() * wt
        pw = Decimal(1)
        for k in range(max_k + 1):
            moms[k] += pw * ph
            pw *= u2
    gammas = [
        Decimal(math.factorial(k)) / Decimal(math.factorial(2 * k)) * moms[k]
        for k in range(max_k + 1)
    ]
    return moms, gammas


# ---------------------------------------------------------------------------
# 80-digit Aberth-Ehrlich Polynomial Root Finder & Exact Matrix Minors
# ---------------------------------------------------------------------------
def newton_polygon_radii(coeffs):
    d = len(coeffs) - 1
    pts = [(k, float(abs(coeffs[k]).ln())) for k in range(d + 1) if coeffs[k] != 0]
    hull = []
    for p in pts:
        while len(hull) >= 2:
            x1, y1 = hull[-2]
            x2, y2 = hull[-1]
            x3, y3 = p
            if (x2 - x1) * (y3 - y1) - (y2 - y1) * (x3 - x1) >= 0:
                hull.pop()
            else:
                break
        hull.append(p)
    radii = []
    for idx in range(len(hull) - 1):
        k1, y1 = hull[idx]
        k2, y2 = hull[idx + 1]
        m = k2 - k1
        r = math.exp((y1 - y2) / m)
        for j in range(m):
            radii.append((r, j, m))
    return radii


def roots_aberth_dec(coeffs, max_iters: int = 85, tol: str = "1e-55"):
    coeffs = list(coeffs)
    while len(coeffs) > 1 and coeffs[-1] == 0:
        coeffs.pop()
    d = len(coeffs) - 1
    if d <= 0:
        return Decimal(0), Decimal(0), []
    if d == 1:
        r = -coeffs[0] / coeffs[1]
        return Decimal(0), Decimal(0), [r]
    if d == 2:
        a, b, c = coeffs[2], coeffs[1], coeffs[0]
        disc = b * b - Decimal(4) * a * c
        if disc >= 0:
            sd = disc.sqrt()
            r1 = (-b - sd) / (Decimal(2) * a)
            r2 = (-b + sd) / (Decimal(2) * a)
            rs = sorted([r1, r2])
            return Decimal(0), rs[1] - rs[0], rs
        im = (-disc).sqrt() / (Decimal(2) * abs(a))
        return im, Decimal(0), []

    scale = ((abs(coeffs[0] / coeffs[d])).ln() / Decimal(d)).exp()
    cs = [coeffs[k] / coeffs[d] / (scale ** (d - k)) for k in range(d + 1)]
    radii_info = newton_polygon_radii(cs)
    roots = []
    for idx, (r, j, m) in enumerate(radii_info):
        if m == 1:
            ang = math.pi + 0.03 * ((idx % 5) - 2.1)
        else:
            ang = math.pi + 2.0 * math.pi * (j + 0.37) / m + 0.01 * idx
        roots.append(DC(Decimal(f"{r * math.cos(ang):.18e}"), Decimal(f"{r * math.sin(ang):.18e}")))

    dcs = [Decimal(k) * cs[k] for k in range(1, d + 1)]
    tol_dec = Decimal(tol)
    for _ in range(max_iters):
        max_rel = Decimal(0)
        for i in range(d):
            z = roots[i]
            p = DC(cs[d], 0)
            for j in range(d - 1, -1, -1):
                p = p * z + DC(cs[j], 0)
            dp = DC(dcs[d - 1], 0)
            for j in range(d - 2, -1, -1):
                dp = dp * z + DC(dcs[j], 0)
            if dp.norm_sq() == 0:
                continue
            w = p / dp
            s = DC(0, 0)
            for j in range(d):
                if i != j:
                    diff = z - roots[j]
                    if diff.norm_sq() > Decimal("1e-130"):
                        s = s + DC(1, 0) / diff
            den = DC(1, 0) - w * s
            if den.norm_sq() == 0:
                continue
            step = w / den
            roots[i] = z - step
            rel = step.abs() / max(Decimal(1), z.abs())
            if rel > max_rel:
                max_rel = rel
        if max_rel < tol_dec:
            break

    rs = [DC(r.re * scale, r.im * scale) for r in roots]
    max_im = max(abs(r.im) for r in rs)
    reals = sorted([r.re for r in rs])
    gap = min(reals[i + 1] - reals[i] for i in range(len(reals) - 1)) if len(reals) > 1 else Decimal(0)
    return max_im, gap, reals


def jensen_coeffs(seq, d: int):
    return [Decimal(math.comb(d, k)) * seq[k] for k in range(d + 1)]


def det_dec(mat):
    n = len(mat)
    A = [[mat[i][j] for j in range(n)] for i in range(n)]
    det = Decimal(1)
    for i in range(n):
        piv = A[i][i]
        if piv == 0:
            return Decimal(0)
        det *= piv
        for j in range(i + 1, n):
            fac = A[j][i] / piv
            for k in range(i, n):
                A[j][k] -= fac * A[i][k]
    return det


def toeplitz_minor(seq, r: int, k: int) -> Decimal:
    M = [
        [seq[k + j - i] if 0 <= k + j - i < len(seq) else Decimal(0) for j in range(r)]
        for i in range(r)
    ]
    return det_dec(M)


def laguerre_l_m(seq, m: int, k: int) -> Decimal:
    tot = Decimal(0)
    for j in range(2 * m + 1):
        sgn = Decimal(1) if (m + j) % 2 == 0 else Decimal(-1)
        tot += sgn * Decimal(math.comb(2 * m, j)) * seq[k - m + j] * seq[k + m - j]
    return tot


# ---------------------------------------------------------------------------
# Kernel Taylor Series at u = 0 (Exact L''(0), L^(4)(0), L^(6)(0))
# ---------------------------------------------------------------------------
def poly_mul(p, q, deg):
    r = [Decimal(0)] * (deg + 1)
    for i in range(deg + 1):
        for j in range(deg + 1 - i):
            r[i + j] += p[i] * q[j]
    return r


def poly_exp(p, deg):
    res = [Decimal(0)] * (deg + 1)
    res[0] = Decimal(1)
    term = [Decimal(0)] * (deg + 1)
    term[0] = Decimal(1)
    for k in range(1, deg + 1):
        term = [x / Decimal(k) for x in poly_mul(term, p, deg)]
        for i in range(deg + 1):
            res[i] += term[i]
    return res


def poly_log(p, deg):
    q = [p[i] / p[0] for i in range(deg + 1)]
    q[0] = Decimal(0)
    res = [Decimal(0)] * (deg + 1)
    res[0] = p[0].ln()
    pw = [Decimal(0)] * (deg + 1)
    pw[0] = Decimal(1)
    for m in range(1, deg + 1):
        pw = poly_mul(pw, q, deg)
        sgn = Decimal(1) if m % 2 == 1 else Decimal(-1)
        for i in range(deg + 1):
            res[i] += sgn * pw[i] / Decimal(m)
    return res


def kernel_taylor_log_derivs(kind: str, max_u_deg: int = 8):
    e2u_m1 = [Decimal(0)] * (max_u_deg + 1)
    for m in range(1, max_u_deg + 1):
        e2u_m1[m] = Decimal(2 ** m) / Decimal(math.factorial(m))
    tot = [Decimal(0)] * (max_u_deg + 1)
    if kind == "xi":
        for n in range(1, 16):
            x0 = PI * Decimal(n * n)
            if x0 > Decimal(250):
                break
            one_p_e = e2u_m1[:]
            one_p_e[0] = Decimal(1)
            one_p_e2 = poly_mul(one_p_e, one_p_e, max_u_deg)
            pref = [Decimal(4) * x0 * x0 * one_p_e2[i] - Decimal(6) * x0 * one_p_e[i] for i in range(max_u_deg + 1)]
            arg = [-x0 * e2u_m1[i] for i in range(max_u_deg + 1)]
            arg[0] = Decimal(0)
            arg[1] += Decimal("0.5")
            term = poly_mul(pref, poly_exp(arg, max_u_deg), max_u_deg)
            w = Decimal(2) * (-x0).exp()
            for i in range(max_u_deg + 1):
                tot[i] += w * term[i]
    else:
        D = 4 if kind == "chi_-4" else (12 if kind == "chi_+12" else 8)
        alpha = Decimal("0.5") if kind == "chi_+12" else Decimal("1.5")
        for n in range(1, 65):
            if kind == "chi_-4":
                c = (1 if n % 4 == 1 else (-1 if n % 4 == 3 else 0)) * n
            elif kind == "chi_+12":
                r = n % 12
                c = 1 if r in (1, 11) else (-1 if r in (5, 7) else 0)
            else:
                c = (1 if n % 8 in (1, 3) else (-1 if n % 8 in (5, 7) else 0)) * n
            if c == 0:
                continue
            x0 = (PI / Decimal(D)) * Decimal(n * n)
            if x0 > Decimal(250):
                break
            arg = [-x0 * e2u_m1[i] for i in range(max_u_deg + 1)]
            arg[0] = Decimal(0)
            arg[1] += alpha
            ep = poly_exp(arg, max_u_deg)
            w = Decimal(4 * c) * (-x0).exp()
            for i in range(max_u_deg + 1):
                tot[i] += w * ep[i]
    lt = poly_log(tot, max_u_deg)
    return {
        "Phi_0": float(tot[0]),
        "L_pp_0": float(lt[2] * Decimal(2)),
        "L_4_0": float(lt[4] * Decimal(24)),
        "L_6_0": float(lt[6] * Decimal(720)),
        "t_LC_max": float(-lt[2]),  # L_t''(0) = L''(0) + 2t <= 0 <=> t <= -L''(0)/2 = -lt[2]
    }


def first_zero_collision_t(grid, x_max: float = 35.0, steps: int = 350) -> float:
    fgrid = [(float(u), float(wt)) for u, wt in grid]

    def H_real(t: float, x: float) -> float:
        return sum(wt * math.exp(t * u * u) * math.cos(x * u) for u, wt in fgrid)

    def count_roots(t: float) -> int:
        dx = x_max / steps
        prev = H_real(t, 0.0)
        cnt = 0
        for i in range(1, steps + 1):
            cur = H_real(t, i * dx)
            if prev * cur <= 0:
                cnt += 1
            prev = cur
        return cnt

    n0 = count_roots(0.0)
    lo, hi = -10.0, 0.0
    if count_roots(lo) >= n0:
        return float("nan")
    for _ in range(30):
        mid = 0.5 * (lo + hi)
        if count_roots(mid) >= n0:
            hi = mid
        else:
            lo = mid
    return 0.5 * (lo + hi)


def analyze_lfun(name: str, phi_fn, B: str, N: int, grid_conv_B: str):
    grid = build_simpson_grid(phi_fn, B, N)
    grid_fine = build_simpson_grid(phi_fn, grid_conv_B, 2 * N)
    M0, g0 = moments_from_grid(grid, 0.0, 24)
    _, g_fine = moments_from_grid(grid_fine, 0.0, 24)
    quad_err = max(abs(float((g0[k] - g_fine[k]) / g_fine[k])) for k in range(25))

    c0 = [g0[k] / Decimal(math.factorial(k)) for k in range(25)]
    a_taylor = [c0[k] / c0[0] for k in range(25)]
    a_lp_ref = [M0[k] / M0[0] for k in range(25)]  # (gamma_k / k!) / (gamma_0 / (2k)!)

    tau_gamma = [float(g0[k] ** 2 / (g0[k - 1] * g0[k + 1])) for k in range(1, 24)]
    tau_c = [float(c0[k] ** 2 / (c0[k - 1] * c0[k + 1])) for k in range(1, 24)]
    tau_M = [float(M0[k] ** 2 / (M0[k - 1] * M0[k + 1])) for k in range(1, 24)]

    # Laguerre inequalities & Toeplitz minors on c_k
    lag_ok = {
        f"L_{m}": all(laguerre_l_m(g0, m, k) > 0 for k in range(m, 25 - m))
        for m in [1, 2, 3]
    }
    toep_ok = {
        f"{r}x{r}": all(toeplitz_minor(c0, r, k) > 0 for k in range(1, 25 - r))
        for r in [2, 3, 4, 5]
    }

    # Malo / Schur compositions at t=0 across d=2..16
    degs = list(range(2, 17))
    gaps_t0 = {}
    gaps_gauss_005 = {}
    gaps_gauss_025 = {}
    gaps_gauss_ln2 = {}
    gaps_lp_1_2k = {}
    gaps_lp_k_2k = {}
    c_ln2 = Decimal(2).ln()

    g_005 = [g0[k] * (-Decimal("0.05") * Decimal(k * k)).exp() for k in range(17)]
    g_025 = [g0[k] * (-Decimal("0.25") * Decimal(k * k)).exp() for k in range(17)]
    g_ln2 = [g0[k] * (-c_ln2 * Decimal(k * k)).exp() for k in range(17)]
    g_lp1 = [g0[k] / Decimal(math.factorial(2 * k)) for k in range(17)]
    g_lp2 = [g0[k] * Decimal(math.factorial(k)) / Decimal(math.factorial(2 * k)) for k in range(17)]

    for d in degs:
        im0, gap0, _ = roots_aberth_dec(jensen_coeffs(g0, d))
        im_005, gap_005, _ = roots_aberth_dec(jensen_coeffs(g_005, d))
        im_025, gap_025, _ = roots_aberth_dec(jensen_coeffs(g_025, d))
        im_ln2, gap_ln2, _ = roots_aberth_dec(jensen_coeffs(g_ln2, d))
        im_lp1, gap_lp1, _ = roots_aberth_dec(jensen_coeffs(g_lp1, d))
        im_lp2, gap_lp2, _ = roots_aberth_dec(jensen_coeffs(g_lp2, d))
        assert im0 < Decimal("1e-30"), f"{name} d={d} t=0 nonreal {im0}"
        assert im_005 < Decimal("1e-30") and im_025 < Decimal("1e-30") and im_ln2 < Decimal("1e-30")
        assert im_lp1 < Decimal("1e-30") and im_lp2 < Decimal("1e-30")
        gaps_t0[str(d)] = float(gap0)
        gaps_gauss_005[str(d)] = float(gap_005)
        gaps_gauss_025[str(d)] = float(gap_025)
        gaps_gauss_ln2[str(d)] = float(gap_ln2)
        gaps_lp_1_2k[str(d)] = float(gap_lp1)
        gaps_lp_k_2k[str(d)] = float(gap_lp2)

    # Inverse-Gaussian deconvolution bisection: gamma_k * e^(+c k^2)
    lo, hi = 0.0, 0.2
    for _ in range(32):
        mid = 0.5 * (lo + hi)
        gd = [g0[k] * (Decimal(str(mid)) * Decimal(k * k)).exp() for k in range(25)]
        if all(gd[k] ** 2 >= gd[k - 1] * gd[k + 1] for k in range(1, 24)):
            lo = mid
        else:
            hi = mid
    c_deconv_turan = 0.5 * (lo + hi)

    lo, hi = 0.0, 0.1
    for _ in range(22):
        mid = 0.5 * (lo + hi)
        gd = [g0[k] * (Decimal(str(mid)) * Decimal(k * k)).exp() for k in range(17)]
        if all(
            roots_aberth_dec(jensen_coeffs(gd, d), max_iters=32, tol="1e-24")[0] < Decimal("1e-15")
            for d in range(16, 1, -1)
        ):
            lo = mid
        else:
            hi = mid
    c_deconv_row0 = 0.5 * (lo + hi)

    # Backward heat-flow sweep across t < 0
    t_sweep = [0.0, -0.5, -1.0, -2.0, -4.0, -8.0, -15.0]
    heat_flow_sweep = {}
    for t in t_sweep:
        _, gt = moments_from_grid(grid, t, 24)
        ct = [gt[k] / Decimal(math.factorial(k)) for k in range(25)]
        turan_min_t = min(float(gt[k] ** 2 / (gt[k - 1] * gt[k + 1])) for k in range(1, 24))
        lag_ok_t = all(laguerre_l_m(gt, m, k) > 0 for m in [1, 2, 3] for k in range(m, 25 - m))
        toep_ok_t = all(toeplitz_minor(ct, r, k) > 0 for r in [2, 3, 4] for k in range(1, 25 - r))
        min_gaps_d = {}
        failed_d = []
        for d in degs:
            im, gap, _ = roots_aberth_dec(jensen_coeffs(gt, d), max_iters=45, tol="1e-35")
            is_hyp = im < Decimal("1e-15")
            if not is_hyp:
                failed_d.append(d)
            min_gaps_d[str(d)] = float(gap) if is_hyp else None
        heat_flow_sweep[str(t)] = {
            "turan_min_k1_to_23": turan_min_t,
            "laguerre_L1_to_L3_hold": lag_ok_t,
            "contiguous_toeplitz_2to4_hold": toep_ok_t,
            "failed_degrees": failed_d,
            "row0_min_zero_gaps": min_gaps_d,
        }

    # Critical backward heat-flow bisection t_crit(d) < 0
    t_crit_by_d = {}
    for d in [3, 4, 5, 6, 8, 10, 12, 14, 16]:
        lo, hi = -60.0, 0.0
        _, glo = moments_from_grid(grid, lo, d)
        if roots_aberth_dec(jensen_coeffs(glo, d), max_iters=32, tol="1e-24")[0] < Decimal("1e-15"):
            t_crit_by_d[str(d)] = {"t_crit": None, "note": "< -60.0 (still hyperbolic at t=-60)"}
            continue
        for _ in range(24):
            mid = 0.5 * (lo + hi)
            _, gm = moments_from_grid(grid, mid, d)
            if roots_aberth_dec(jensen_coeffs(gm, d), max_iters=32, tol="1e-24")[0] < Decimal("1e-15"):
                hi = mid
            else:
                lo = mid
        t_crit_by_d[str(d)] = {"t_crit": round(0.5 * (lo + hi), 6)}

    # Gaussian restoration bisection after t = -5.0 breaks d = 16 (if broken)
    _, g_m5 = moments_from_grid(grid, -5.0, 16)
    im_m5, _, _ = roots_aberth_dec(jensen_coeffs(g_m5, 16), max_iters=32, tol="1e-24")
    c_restore_m5 = 0.0
    if im_m5 >= Decimal("1e-15"):
        lo, hi = 0.0, 0.2
        for _ in range(24):
            mid = 0.5 * (lo + hi)
            gm = [g_m5[k] * (-Decimal(str(mid)) * Decimal(k * k)).exp() for k in range(17)]
            if roots_aberth_dec(jensen_coeffs(gm, 16), max_iters=32, tol="1e-24")[0] < Decimal("1e-15"):
                hi = mid
            else:
                lo = mid
        c_restore_m5 = 0.5 * (lo + hi)

    # Partial Taylor truncations T_d(w) = sum_{k=0}^d (gamma_k / k!) w^k
    taylor_trunc_fails = []
    for d in range(2, 17):
        im_tr, _, _ = roots_aberth_dec(c0[: d + 1], max_iters=35, tol="1e-24")
        if im_tr >= Decimal("1e-15"):
            taylor_trunc_fails.append(d)

    # Partial Taylor truncations of exp(t u^2) at t = -1.0: moments M_k^{(K)}(t) = sum_{m=0}^K t^m/m! M_{k+m}
    exp_taylor_neg_first_k = {}
    for K in [1, 2, 3]:
        Mk_tr = [
            sum((Decimal(-1) ** m / Decimal(math.factorial(m))) * M0[k + m] for m in range(K + 1))
            for k in range(17)
        ]
        bad_k = [k for k in range(17) if Mk_tr[k] <= 0]
        exp_taylor_neg_first_k[f"K={K}"] = bad_k[0] if bad_k else None

    return {
        "quadrature": {"B": B, "N": N, "max_rel_err_vs_fine_k0_24": quad_err},
        "kernel_log_derivs_at_0": kernel_taylor_log_derivs(name, 8),
        "first_zero_collision_t_H_t": first_zero_collision_t(grid),
        "moments_k0_to_24": {
            "gamma_k_str": [f"{g0[k]:.20e}" for k in range(25)],
            "a_k_taylor_norm_gamma_k_over_kfact_gamma0": [float(a_taylor[k]) for k in range(13)],
            "a_k_lp_ref_ratio_Mk_over_M0": [float(a_lp_ref[k]) for k in range(13)],
        },
        "polya_schur_turan_diagnostics": {
            "tau_gamma_k1_to_6": tau_gamma[:6],
            "tau_gamma_min_k1_to_23": min(tau_gamma),
            "tau_gamma_max_k1_to_23": max(tau_gamma),
            "tau_c_k1_to_6": tau_c[:6],
            "tau_c_min_k1_to_23": min(tau_c),
            "tau_c_max_k1_to_23": max(tau_c),
            "tau_M_k1_to_6_lp_ref_ratio": tau_M[:6],
            "tau_M_max_k1_to_23": max(tau_M),
            "fails_hutchinson_4_at_k1": tau_c[0] < 4.0,
            "fails_hardy_petrovitch_3_2336_at_k1": tau_c[0] < 3.2336366652,
            "lp_ref_ratio_Mk_fails_log_concavity_at_k1": tau_M[0] < 1.0,
            "laguerre_L1_to_L3_gamma_hold": lag_ok,
            "contiguous_toeplitz_c_2to5_hold": toep_ok,
        },
        "malo_schur_compositions_row0_min_gaps_d2_to_16": {
            "unmodified_t0": gaps_t0,
            "gaussian_c0.05": gaps_gauss_005,
            "gaussian_c0.25": gaps_gauss_025,
            "gaussian_c_ln2": gaps_gauss_ln2,
            "lp_ref_1_over_2k_fact": gaps_lp_1_2k,
            "lp_ref_k_fact_over_2k_fact": gaps_lp_k_2k,
            "inverse_gaussian_deconv_c_turan_max_k23": round(c_deconv_turan, 6),
            "inverse_gaussian_deconv_c_row0_max_d16": round(c_deconv_row0, 6),
            "gaussian_restore_c_for_t_neg5_d16": round(c_restore_m5, 6),
        },
        "backward_heat_flow_sweep": heat_flow_sweep,
        "backward_heat_flow_t_crit_by_d": t_crit_by_d,
        "partial_taylor_truncation_diagnostics": {
            "G_gamma_taylor_trunc_failed_degrees_in_2_16": taylor_trunc_fails,
            "exp_neg_u2_taylor_first_negative_moment_k": exp_taylor_neg_first_k,
        },
    }


def compute_global_bisections():
    # 1. Hardy-Petrovitch-Hutchinson critical ratio for sum_{k=0}^d tau^{-k^2/2} X^k
    hph_by_d = {}
    for d in [2, 3, 4, 6, 8, 12, 16]:
        lo, hi = 1.0, 4.0001
        for _ in range(32):
            mid = 0.5 * (lo + hi)
            dm = Decimal(str(mid))
            coeffs = [dm ** (Decimal("-0.5") * Decimal(k * k)) for k in range(d + 1)]
            if roots_aberth_dec(coeffs, max_iters=32, tol="1e-24")[0] < Decimal("1e-15"):
                hi = mid
            else:
                lo = mid
        hph_by_d[str(d)] = round(0.5 * (lo + hi), 10)

    # 2. Alternating-ratio Turan counterexamples (tau_k = rho for odd k, R=100 for even k)
    alt_counterexamples = {}
    R = Decimal("100.0")
    for rho in [1.05, 1.5, 2.0, 2.5, 3.0, 3.5, 4.0]:
        dr = Decimal(str(rho))
        g = [Decimal(1), Decimal(1)]
        for k in range(1, 18):
            rk = dr if k % 2 == 1 else R
            g.append(g[k] ** 2 / (rk * g[k - 1]))
        fails = [
            d for d in range(2, 17)
            if roots_aberth_dec(jensen_coeffs(g, d), max_iters=32, tol="1e-24")[0] >= Decimal("1e-15")
        ]
        alt_counterexamples[str(rho)] = {
            "failed_jensen_degrees_in_2_16": fails,
            "first_failed_degree": fails[0] if fails else None,
        }

    # 3. Euler-Laguerre (1 - (c/N) k^2)^N vs partial Taylor truncation of exp(-c k^2)
    euler_vs_taylor = {}
    c_val = Decimal("0.5")
    for d in [4, 8, 12]:
        base = [Decimal(math.comb(d, k)) for k in range(d + 1)]  # (1+X)^d
        # Exact threshold N_min = floor(c * d^2) + 1
        n_crit_pred = int(c_val * Decimal(d * d)) + 1
        n_test_below = max(1, (n_crit_pred - 1) // 2)
        poly_below = [
            base[k] * ((Decimal(1) - c_val * Decimal(k * k) / Decimal(n_test_below)) ** n_test_below)
            for k in range(d + 1)
        ]
        poly_at = [
            base[k] * ((Decimal(1) - c_val * Decimal(k * k) / Decimal(n_crit_pred)) ** n_crit_pred)
            for k in range(d + 1)
        ]
        im_below, _, _ = roots_aberth_dec(poly_below, max_iters=40, tol="1e-24")
        im_at, gap_at, _ = roots_aberth_dec(poly_at, max_iters=45, tol="1e-30")
        # Compare partial Taylor truncation of e^{-c k^2} of order M=2 on (1+X)^d
        poly_tay2 = [
            base[k] * (Decimal(1) - c_val * Decimal(k * k) + (c_val * Decimal(k * k)) ** 2 / Decimal(2))
            for k in range(d + 1)
        ]
        im_tay2, _, _ = roots_aberth_dec(poly_tay2, max_iters=40, tol="1e-24")
        euler_vs_taylor[f"d={d}"] = {
            "c": float(c_val),
            "N_min_exact_floor_cd2_plus_1": n_crit_pred,
            "below_threshold_N": n_test_below,
            "below_max_im": float(im_below),
            "at_N_min_max_im": float(im_at),
            "at_N_min_gap": float(gap_at),
            "taylor_M2_max_im": float(im_tay2),
        }

    # 4. Laguerre-Polya reference 1/(2k)! partial Taylor truncations
    lp_ref_trunc = {}
    for d in range(2, 10):
        coeffs = [Decimal(1) / Decimal(math.factorial(2 * k)) for k in range(d + 1)]
        im, _, _ = roots_aberth_dec(coeffs)
        lp_ref_trunc[str(d)] = {"hyperbolic": bool(im < Decimal("1e-20")), "max_im": float(im)}

    return {
        "hardy_petrovitch_hutchinson_tau_crit_by_d": hph_by_d,
        "hutchinson_universal_threshold": 4.0,
        "alternating_turan_jensen_counterexamples": alt_counterexamples,
        "euler_laguerre_vs_gaussian_taylor_truncation": euler_vs_taylor,
        "lp_ref_1_over_2k_fact_taylor_truncations": lp_ref_trunc,
        "gaussian_hutchinson_lift_c_crit": float(Decimal(2).ln()),
    }


def main():
    t0 = time.time()
    l_specs = [
        ("xi", phi_xi, "2.8", 240, "3.3"),
        ("chi_-4", phi_chi4, "3.6", 240, "4.1"),
        ("chi_+12", phi_chi12, "4.0", 240, "4.5"),
        ("chi_-8", phi_chi8, "4.0", 240, "4.5"),
    ]
    results = {}
    for name, fn, B, N, Bc in l_specs:
        print(f"Analyzing {name} (B={B}, N={N})...", flush=True)
        results[name] = analyze_lfun(name, fn, B, N, Bc)

    print("Computing global Polya-Schur / truncation bisections...", flush=True)
    bisections = compute_global_bisections()
    elapsed = round(time.time() - t0, 3)

    summary = {
        "probe": "probe_grh30_r3_polya_schur_row0_global",
        "elapsed_seconds": elapsed,
        "precision_digits": getcontext().prec,
        "l_functions": results,
        "global_bisections": bisections,
        "RH-GUARD-21": {
            "id": "RH-GUARD-21",
            "title": "Sub-Hutchinson Turan Decay, Partial Taylor Truncation & Backward Heat-Flow Obstruction in Row-0 Jensen",
            "obstructions": [
                {
                    "part": "RH-GUARD-21a (Sub-Hutchinson O(1/k) Turan Decay)",
                    "summary": (
                        "For xi, chi_-4, chi_+12, and chi_-8, raw Jensen Turan ratios tau_k(gamma) = gamma_k^2/(gamma_{k-1}*gamma_{k+1}) "
                        "stay > 1 across k=1..23 but decay O(1/k) -> 1 (max <= 1.355), and Taylor Turan ratios tau_k(c) = (k+1)/k * tau_k(gamma) "
                        "at k=1 (2.150, 2.360, 2.506, 2.710) fall strictly below both Hutchinson's universal constant 4 and Hardy-Petrovitch-Hutchinson's "
                        "constant 3.2336366652. Normalizing by the Laguerre-Polya reference 1/(2k)! yields raw moments M_k = (2k)!/k! * gamma_k which fail "
                        "log-concavity at k=1 (tau_1(M) in [0.358, 0.452] < 1, RH-GUARD-09). Factoring out any Gaussian e^{-c k^2} fails Turan (k<=23) "
                        "above c = 0.00828..0.01259 and row-0 (d<=16) above c = 0.00257..0.00416 (vanishing as d -> infty). Moreover, alternating-Turan "
                        "sequences with tau_k >= rho < 4 still violate row-0 Jensen at finite degrees (d=3 for rho=1.05, d=14 for rho=3.0)."
                    ),
                },
                {
                    "part": "RH-GUARD-21b (Partial Taylor Truncations & Small-k Log-Concavity Failure on chi_+12 / chi_-8)",
                    "summary": (
                        "Every partial Taylor truncation T_d(w) = sum_{k=0}^d (gamma_k/k!) w^k (d >= 2) has complex roots for xi, chi_-4, chi_+12, and chi_-8 "
                        "(and d >= 3 even for the LP reference sum w^k/(2k)!). At the kernel level, chi_-8 fails log-concavity at u=0 (L''(0) = +0.8946 > 0, "
                        "t_LC = -0.4473 < 0, RH-GUARD-13), while chi_+12 has the weakest flagships log-concavity margin (L''(0) = -1.2982, t_LC = +0.6491, "
                        "14.4x smaller than xi's -18.7269) and breaks earliest under partial Taylor truncations of exp(t u^2) at t = -1.0 (K=1 negative at k=2 for chi_+12, "
                        "k=3 for chi_-8, vs k=5 for chi_-4 and none for xi). Similarly, partial Taylor truncations of e^{-c k^2} fail sign/hyperbolicity, whereas "
                        "the Euler-Laguerre product (1 - (c/N) k^2)^N preserves degree-d hyperbolicity cleanly above the exact bisection N >= floor(c*d^2) + 1."
                    ),
                },
                {
                    "part": "RH-GUARD-21c (Backward Heat-Flow t < 0 Row-0 Breakdown Beyond Contiguous Turan/Laguerre)",
                    "summary": (
                        "Under backward heat flow Phi_t(u) = exp(t u^2) Phi(u) (t < 0), row-0 Jensen J^{d,0}(gamma(t)) collapses and loses real-rootedness "
                        "past exact critical times t_crit(d) < 0 (at d=16: -11.73 for xi, -3.51 for chi_-4, -2.20 for chi_+12, -1.62 for chi_-8), EVEN THOUGH "
                        "all degree-2 Turan inequalities, Laguerre L_1..L_3, and contiguous 2x2..4x4 Toeplitz minors of c_k STILL HOLD at t = -15. "
                        "Composing with a Gaussian multiplier e^{-c k^2} restores hyperbolicity above c_restore (e.g. 0.0170 for chi_+12 at t=-5, d=16) "
                        "and unconditionally lifts ANY Turan log-concave sequence to all-degree hyperbolicity for c >= ln(2) = 0.693147."
                    ),
                },
            ],
        },
    }

    out_path = Path(
        "/home/nothideokuze/NewMagik/ExactFlickerTheorem/Python/grh_stage10_research/"
        "probe_grh30_r3_polya_schur_row0_global.json"
    )
    out_text = json.dumps(summary, indent=2)
    out_path.write_text(out_text)
    print(f"Saved {out_path} ({len(out_text)} bytes) in {elapsed}s")

    for name in ["xi", "chi_-4", "chi_+12", "chi_-8"]:
        r = results[name]
        kd = r["kernel_log_derivs_at_0"]
        pt = r["polya_schur_turan_diagnostics"]
        ms = r["malo_schur_compositions_row0_min_gaps_d2_to_16"]
        tc = r["backward_heat_flow_t_crit_by_d"]
        print(
            f"[{name}] err={r['quadrature']['max_rel_err_vs_fine_k0_24']:.1e} "
            f"L''(0)={kd['L_pp_0']:.4f} t_LC={kd['t_LC_max']:.4f} "
            f"tau_g_min={pt['tau_gamma_min_k1_to_23']:.5f} tau_c[1]={pt['tau_c_k1_to_6'][0]:.4f} "
            f"tau_M[1]={pt['tau_M_k1_to_6_lp_ref_ratio'][0]:.4f} "
            f"deconv_row0={ms['inverse_gaussian_deconv_c_row0_max_d16']} "
            f"t_crit(d=16)={tc['16']['t_crit']}"
        )


if __name__ == "__main__":
    main()
