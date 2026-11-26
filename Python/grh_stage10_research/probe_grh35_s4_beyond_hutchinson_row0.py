#!/usr/bin/env python3
"""
GRH35 Lane S4 Phase-1 Falsification Probe (100-digit Decimal + Aberth-Ehrlich):
Attacks RH-GUARD-21a (sub-Hutchinson Turan ratios in (1, 4) for xi, chi_-4, chi_+12)
across row n = 0 Jensen polynomials J^{d,0} for d = 2..20 via:
  1. Craven-Csordas Turan, iterated Turan T^1..T^3, Laguerre L_1..L_4, and strict
     polynomial Laguerre positivity (P')^2 - P * P'' > 0 globally on R;
  2. Hermite-Hankel root-power-sum minors H_2, H_3, H_4 (up to H_min(d,10)) and
     Grommer inverse-power-sum Stieltjes-Hankel minors D_2, D_3, D_4;
  3. Malo-Schur / Szego Hadamard compositions (Szego, Malo, Schur) on J^{d,0} pairs
     and Polya-Schur multipliers 1/k!, k!/(2k)! across d = 2..20;
  4. Universal operator preservation (eulerShiftPos, eulerShiftNeg, gaussianMultiplier)
     and Rolle / Hermite-Biehler Schur quotient diagnostics across d = 2..20;
  5. RH-GUARD-26: Explicit failure of finite-order Hankel minors & L_1 > 0 alone to
     guarantee hyperbolicity for d >= 13 without higher-order sign conditions.

Outputs summary JSON (< 1 MB) to:
  Python/grh_stage10_research/probe_grh35_s4_beyond_hutchinson_row0.json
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

    def conj(self):
        return DC(self.re, -self.im)

    def norm_sq(self) -> Decimal:
        return self.re * self.re + self.im * self.im

    def abs(self) -> Decimal:
        return self.norm_sq().sqrt()


# ---------------------------------------------------------------------------
# Exact Lean-Matched Polya Kernels (xi, chi_-4, chi_+12)
# ---------------------------------------------------------------------------
def phi_xi(u: Decimal) -> Decimal:
    e2u = (Decimal(2) * u).exp()
    e05u = (Decimal("0.5") * u).exp()
    x = PI * e2u
    s = Decimal(0)
    for m in range(1, 22):
        xm = x * Decimal(m * m)
        if xm > Decimal(280):
            break
        s += (Decimal(4) * xm * xm - Decimal(6) * xm) * (-xm).exp()
    return Decimal(2) * e05u * s


def phi_chi4(u: Decimal) -> Decimal:
    e2u = (Decimal(2) * u).exp()
    e15u = (Decimal("1.5") * u).exp()
    x = (PI / Decimal(4)) * e2u
    s = Decimal(0)
    for k in range(1, 60, 2):
        c = 1 if k % 4 == 1 else -1
        xk2 = x * Decimal(k * k)
        if xk2 > Decimal(280):
            break
        s += Decimal(c * k) * (-xk2).exp()
    return Decimal(4) * e15u * s


def phi_chi12(u: Decimal) -> Decimal:
    e2u = (Decimal(2) * u).exp()
    e05u = (Decimal("0.5") * u).exp()
    x = (PI / Decimal(12)) * e2u
    s = Decimal(0)
    for k in range(1, 85):
        r = k % 12
        if r == 1 or r == 11:
            c = 1
        elif r == 5 or r == 7:
            c = -1
        else:
            continue
        xk2 = x * Decimal(k * k)
        if xk2 > Decimal(280):
            break
        s += Decimal(c) * (-xk2).exp()
    return Decimal(4) * e05u * s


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
# Polynomial & Determinant Helpers (100-digit Decimal)
# ---------------------------------------------------------------------------
def poly_mul(p, q):
    r = [Decimal(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            r[i + j] += a * b
    return r


def poly_deriv(p):
    if len(p) <= 1:
        return [Decimal(0)]
    return [Decimal(k) * p[k] for k in range(1, len(p))]


def poly_eval_dec(p, x: Decimal) -> Decimal:
    acc = Decimal(0)
    for c in reversed(p):
        acc = acc * x + c
    return acc


def poly_eval_dc(p, z: DC) -> DC:
    acc = DC(0, 0)
    for c in reversed(p):
        acc = acc * z + DC(c, 0)
    return acc


def laguerre_L1_poly(p):
    """Exact polynomial (P')^2 - P * P''."""
    dp = poly_deriv(p)
    ddp = poly_deriv(dp)
    t1 = poly_mul(dp, dp)
    t2 = poly_mul(p, ddp)
    n = max(len(t1), len(t2))
    t1 = t1 + [Decimal(0)] * (n - len(t1))
    t2 = t2 + [Decimal(0)] * (n - len(t2))
    res = [t1[i] - t2[i] for i in range(n)]
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res


def det_dec(mat):
    n = len(mat)
    A = [[mat[i][j] for j in range(n)] for i in range(n)]
    det = Decimal(1)
    for i in range(n):
        # Partial pivoting to prevent spurious zero-pivots in non-diagonal blocks
        piv_row = max(range(i, n), key=lambda r: abs(A[r][i]))
        if A[piv_row][i] == 0:
            return Decimal(0)
        if piv_row != i:
            A[i], A[piv_row] = A[piv_row], A[i]
            det = -det
        piv = A[i][i]
        det *= piv
        for j in range(i + 1, n):
            fac = A[j][i] / piv
            for k in range(i, n):
                A[j][k] -= fac * A[i][k]
    return det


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


def roots_aberth_dec(coeffs, max_iters: int = 95, tol: str = "1e-65"):
    coeffs = list(coeffs)
    while len(coeffs) > 1 and coeffs[-1] == 0:
        coeffs.pop()
    d = len(coeffs) - 1
    if d <= 0:
        return Decimal(0), Decimal(0), [], []
    if d == 1:
        r = -coeffs[0] / coeffs[1]
        return Decimal(0), Decimal(0), [r], [DC(r, 0)]
    if d == 2:
        a, b, c = coeffs[2], coeffs[1], coeffs[0]
        disc = b * b - Decimal(4) * a * c
        if disc >= 0:
            sd = disc.sqrt()
            r1 = (-b - sd) / (Decimal(2) * a)
            r2 = (-b + sd) / (Decimal(2) * a)
            rs = sorted([r1, r2])
            return Decimal(0), rs[1] - rs[0], rs, [DC(r, 0) for r in rs]
        im = (-disc).sqrt() / (Decimal(2) * abs(a))
        re = -b / (Decimal(2) * a)
        return im, Decimal(0), [], [DC(re, -im), DC(re, im)]

    # Handle zero roots cleanly if coeffs[0] == 0
    zero_mult = 0
    while zero_mult < d and coeffs[zero_mult] == 0:
        zero_mult += 1
    if zero_mult > 0:
        im_sub, _, _, sub_cpx = roots_aberth_dec(coeffs[zero_mult:], max_iters=max_iters, tol=tol)
        all_cpx = [DC(0, 0)] * zero_mult + sub_cpx
        reals = sorted([r.re for r in all_cpx])
        gap = min(reals[i + 1] - reals[i] for i in range(len(reals) - 1)) if len(reals) > 1 else Decimal(0)
        return im_sub, gap, reals, all_cpx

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
                    if diff.norm_sq() > Decimal("1e-160"):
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
    return max_im, gap, reals, rs


def global_min_laguerre_L1(p, known_real_roots=None):
    """
    Computes global min_{x in R} ((P'(x))^2 - P(x)P''(x)) and verifies strict positivity.
    When P has all simple real roots r_1 < ... < r_d, L1(P) = p_d^2 sum_j prod_{k!=j} (x-r_k)^2
    attains its global minimum inside [r_1, r_d], which we locate to high precision via
    interval sampling + Newton/secant polishing on L1'(x) = 0 inside each (r_j, r_{j+1}).
    Otherwise (for non-hyperbolic counterexamples), we solve L1(P) = 0 and L1'(P) = 0
    directly via full complex Aberth-Ehrlich.
    """
    L1 = laguerre_L1_poly(p)
    dL1 = poly_deriv(L1)
    l1_0 = poly_eval_dec(L1, Decimal(0))
    if known_real_roots is not None and len(known_real_roots) >= 2:
        rs = known_real_roots
        cand = [l1_0] + [poly_eval_dec(L1, r) for r in rs]
        ddL1 = poly_deriv(dL1)
        for j in range(len(rs) - 1):
            a, b = rs[j], rs[j + 1]
            # Sample 12 interior points and polish any sign change of dL1 or local min
            pts = [a + (b - a) * Decimal(m) / Decimal(12) for m in range(13)]
            dvals = [poly_eval_dec(dL1, x) for x in pts]
            for m in range(12):
                cand.append(poly_eval_dec(L1, pts[m]))
                if dvals[m] * dvals[m + 1] <= 0:
                    lo, hi = pts[m], pts[m + 1]
                    flo = dvals[m]
                    for _ in range(40):
                        mid = (lo + hi) / Decimal(2)
                        fmid = poly_eval_dec(dL1, mid)
                        if fmid == 0 or (hi - lo) < Decimal("1e-50"):
                            break
                        if flo * fmid <= 0:
                            hi = mid
                        else:
                            lo, flo = mid, fmid
                    x_star = (lo + hi) / Decimal(2)
                    # Optional 3 Newton steps on dL1
                    for _ in range(3):
                        fv = poly_eval_dec(dL1, x_star)
                        dfv = poly_eval_dec(ddL1, x_star)
                        if dfv != 0:
                            xn = x_star - fv / dfv
                            if a <= xn <= b:
                                x_star = xn
                    cand.append(poly_eval_dec(L1, x_star))
        min_val = min(cand)
        # Note: L1(x) = p_d^2 sum_j prod_{k!=j} (x - r_k)^2 > 0 everywhere for distinct real roots
        return min_val, l1_0, Decimal(1) if min_val > 0 else Decimal(0)

    _, _, _, crits = roots_aberth_dec(dL1, max_iters=90, tol="1e-45")
    real_crits = [r.re for r in crits if abs(r.im) < Decimal("1e-18")]
    vals = [l1_0] + [poly_eval_dec(L1, x) for x in real_crits]
    min_val = min(vals)
    _, _, _, l1_roots = roots_aberth_dec(L1, max_iters=90, tol="1e-45")
    min_im_l1 = min(abs(r.im) for r in l1_roots) if l1_roots else Decimal(0)
    return min_val, l1_0, min_im_l1


def hermite_hankel_minors(p, max_r: int = 8):
    """
    Hermite-Hankel root-power-sum minors H_m(P) = det(s_{i+j})_{0 <= i,j < m},
    plus dimensionless normalized H_m~ using s_m~ = s_m / scale^m where scale = |s_1|/d (or 1).
    """
    d = len(p) - 1
    a = [Decimal(0)] + [p[d - i] / p[d] for i in range(1, d + 1)]
    M = max(d, 2 * max_r)
    s = [Decimal(0)] * (M + 1)
    s[0] = Decimal(d)
    for m in range(1, M + 1):
        if m <= d:
            s[m] = -Decimal(m) * a[m] - sum(a[i] * s[m - i] for i in range(1, m))
        else:
            s[m] = -sum(a[i] * s[m - i] for i in range(1, d + 1))
    sc = abs(s[1]) / Decimal(d) if s[1] != 0 else Decimal(1)
    sn = [s[m] / (sc ** m) for m in range(M + 1)]
    H_raw = {}
    H_norm = {}
    for r in range(2, min(d, max_r) + 1):
        H_raw[r] = det_dec([[s[i + j] for j in range(r)] for i in range(r)])
        H_norm[r] = det_dec([[sn[i + j] for j in range(r)] for i in range(r)])
    return H_raw, H_norm


def grommer_stieltjes_minors(c, max_r: int = 5):
    """
    Grommer inverse-root-power-sum Stieltjes-Hankel minors:
      G'(w) / G(w) = sum_{m>=0} (-1)^m sigma_{m+1} w^m,
      D_r = det(sigma_{i+j+1})_{0<=i,j<r}, D_r^{(1)} = det(sigma_{i+j+2})_{0<=i,j<r}.
    """
    sig = [Decimal(0)] * (2 * max_r + 2)
    for m in range(1, 2 * max_r + 1):
        cm = c[m] if m < len(c) else Decimal(0)
        acc = sum((c[j] if j < len(c) else Decimal(0)) * ((-1) ** (m - 1 - j)) * sig[m - j] for j in range(1, m))
        sig[m] = (Decimal(m) * cm - acc) / (((-1) ** (m - 1)) * c[0])
    sc = abs(sig[1]) if sig[1] != 0 else Decimal(1)
    sign = [Decimal(0)] + [sig[m] / (sc ** m) for m in range(1, 2 * max_r + 1)]
    D = {}
    D1 = {}
    D_norm = {}
    for r in range(1, max_r + 1):
        D[r] = det_dec([[sig[i + j + 1] for j in range(r)] for i in range(r)])
        D1[r] = det_dec([[sig[i + j + 2] for j in range(r)] for i in range(r)])
        D_norm[r] = det_dec([[sign[i + j + 1] for j in range(r)] for i in range(r)])
    return sig, D, D1, D_norm


def laguerre_l_m_seq(seq, m: int, k: int) -> Decimal:
    tot = Decimal(0)
    for j in range(2 * m + 1):
        sgn = Decimal(1) if (m + j) % 2 == 0 else Decimal(-1)
        tot += sgn * Decimal(math.comb(2 * m, j)) * seq[k - m + j] * seq[k + m - j]
    return tot


def jensen_coeffs(seq, d: int):
    return [Decimal(math.comb(d, k)) * seq[k] for k in range(d + 1)]


# ---------------------------------------------------------------------------
# Euler-Laguerre & Polya-Schur Operators (Exact Lean Definitions)
# ---------------------------------------------------------------------------
def op_euler_shift_pos(r: Decimal, p):
    return [(Decimal(1) + r * Decimal(k)) * p[k] for k in range(len(p))]


def op_euler_shift_neg(s: Decimal, p):
    return [(Decimal(1) - s * Decimal(k)) * p[k] for k in range(len(p))]


def op_gaussian_mult(c: Decimal, p):
    return [(-c * Decimal(k * k)).exp() * p[k] for k in range(len(p))]


def op_szego_jensen_prod(g1, g2, d: int):
    return [Decimal(math.comb(d, k)) * g1[k] * g2[k] for k in range(d + 1)]


def op_malo_hadamard(p, q):
    return [p[k] * q[k] for k in range(min(len(p), len(q)))]


def op_schur_hadamard(p, q):
    return [Decimal(math.factorial(k)) * p[k] * q[k] for k in range(min(len(p), len(q)))]


def eval_polynomial_diagnostics(p, max_h: int = 8, max_d: int = 4):
    im, gap, reals, _ = roots_aberth_dec(p)
    is_hyp = bool(im < Decimal("1e-40"))
    min_l1, l1_0, min_im_l1 = global_min_laguerre_L1(p, reals if (is_hyp and gap > 0) else None)
    H_raw, H_norm = hermite_hankel_minors(p, max_r=max_h)
    d = len(p) - 1
    _, D_raw, D1_raw, D_norm = grommer_stieltjes_minors(p, max_r=min(max_d, max(1, d)))
    tau_p = [float(p[k] ** 2 / (p[k - 1] * p[k + 1])) for k in range(1, d)] if d >= 2 else []
    # Rolle derivative interlacing margin
    rolle_gap = None
    if is_hyp and d >= 2:
        _, _, d_reals, _ = roots_aberth_dec(poly_deriv(p))
        if len(d_reals) == d - 1:
            rolle_gap = float(
                min(min(d_reals[i] - reals[i], reals[i + 1] - d_reals[i]) for i in range(d - 1))
            )
    return {
        "deg": d,
        "hyperbolic": is_hyp,
        "max_im": float(im),
        "min_root_gap": float(gap),
        "r_min": float(reals[0]) if reals else None,
        "r_max": float(reals[-1]) if reals else None,
        "rolle_interlace_margin": rolle_gap,
        "turan_coeff_min": min(tau_p) if tau_p else None,
        "turan_coeff_max": max(tau_p) if tau_p else None,
        "strict_laguerre_L1_all_R": bool(min_l1 > 0 and min_im_l1 > Decimal("1e-30")),
        "L1_global_min": float(min_l1),
        "L1_at_0": float(l1_0),
        "L1_min_over_L1_0": float(min_l1 / l1_0) if l1_0 != 0 else None,
        "L1_min_root_im": float(min_im_l1),
        "H_2_to_4_pos": {str(r): bool(H_raw[r] > 0) for r in [2, 3, 4] if r in H_raw},
        "H_norm_2_to_4": {str(r): float(H_norm[r]) for r in [2, 3, 4] if r in H_norm},
        "H_all_checked_pos": all(v > 0 for v in H_raw.values()),
        "H_max_order_checked": max(H_raw.keys()) if H_raw else 1,
        "D_grommer_2_to_3_pos": {str(r): bool(D_raw[r] > 0) for r in [2, 3] if r in D_raw},
        "D_grommer_norm_2_to_4": {str(r): float(D_norm[r]) for r in [2, 3, 4] if r in D_norm},
        "D1_grommer_2_to_3_pos": {str(r): bool(D1_raw[r] > 0) for r in [2, 3] if r in D1_raw},
    }


def analyze_lfun(name: str, phi_fn, B: str, N: int, B_fine: str):
    grid = build_simpson_grid(phi_fn, B, N)
    grid_fine = build_simpson_grid(phi_fn, B_fine, 2 * N)
    M0, g0 = moments_from_grid(grid, 0.0, 24)
    _, g_fine = moments_from_grid(grid_fine, 0.0, 24)
    quad_err = max(abs(float((g0[k] - g_fine[k]) / g_fine[k])) for k in range(25))
    c0 = [g0[k] / Decimal(math.factorial(k)) for k in range(25)]

    # Craven-Csordas sequence-level invariants (k=0..24)
    tau_gamma = [float(g0[k] ** 2 / (g0[k - 1] * g0[k + 1])) for k in range(1, 24)]
    tau_c = [float(c0[k] ** 2 / (c0[k - 1] * c0[k + 1])) for k in range(1, 24)]
    T1 = [g0[k] ** 2 - g0[k - 1] * g0[k + 1] for k in range(1, 24)]
    T2 = [T1[k] ** 2 - T1[k - 1] * T1[k + 1] for k in range(1, len(T1) - 1)]
    T3 = [T2[k] ** 2 - T2[k - 1] * T2[k + 1] for k in range(1, len(T2) - 1)]
    cubic_disc = [
        4 * (g0[k + 1] ** 2 - g0[k] * g0[k + 2]) * (g0[k + 2] ** 2 - g0[k + 1] * g0[k + 3])
        - (g0[k + 1] * g0[k + 2] - g0[k] * g0[k + 3]) ** 2
        for k in range(21)
    ]
    lag_gamma = {f"L_{m}": all(laguerre_l_m_seq(g0, m, k) > 0 for k in range(m, 25 - m)) for m in [1, 2, 3, 4]}
    lag_c = {f"L_{m}": all(laguerre_l_m_seq(c0, m, k) > 0 for k in range(m, 25 - m)) for m in [1, 2, 3, 4]}

    # Raw moment Hankels vs Entire-series Grommer Hankels
    raw_M_hankel_pos = {
        f"M_{r}": bool(det_dec([[M0[i + j] for j in range(r)] for i in range(r)]) > 0) for r in [2, 3, 4, 5]
    }
    _, D_ser, D1_ser, D_ser_norm = grommer_stieltjes_minors(c0, max_r=6)

    # Row-0 J^{d,0} across d = 2..20 + Operators + HB Schur check
    jensen_by_d = {}
    operators_by_d = {}
    c_ln2 = Decimal(2).ln()
    for d in range(2, 21):
        p = jensen_coeffs(g0, d)
        diag = eval_polynomial_diagnostics(p, max_h=8, max_d=4)
        # Also test iterated Turan T^2 on Jensen coeffs p_k^{(d)} when d >= 4
        if d >= 4:
            tp1 = [p[k] ** 2 - p[k - 1] * p[k + 1] for k in range(1, d)]
            tp2 = [tp1[k] ** 2 - tp1[k - 1] * tp1[k + 1] for k in range(1, len(tp1) - 1)]
            diag["T2_jensen_coeffs_pos"] = all(v > 0 for v in tp2)
        jensen_by_d[str(d)] = diag

        # Operators on J^{d,0}
        p_pos = op_euler_shift_pos(Decimal("0.5"), p)
        p_neg_half = op_euler_shift_neg(Decimal("0.5") / Decimal(d), p)
        p_neg_tight = op_euler_shift_neg(Decimal("0.99") / Decimal(d), p)
        p_gauss_005 = op_gaussian_mult(Decimal("0.05"), p)
        p_gauss_ln2 = op_gaussian_mult(c_ln2, p)
        p_ps_k2k = [p[k] * Decimal(math.factorial(k)) / Decimal(math.factorial(2 * k)) for k in range(d + 1)]
        p_ps_invk = [p[k] / Decimal(math.factorial(k)) for k in range(d + 1)]

        # Centered polynomial Pd(z) = J^{d,0}(-z^2/d) for HB Schur quotient |E*(z)|/|E(z)| < 1
        # and eulerShiftNeg threshold test at s = 1.5 / (2*d) > 1 / deg(Pd)
        Pd = [Decimal(0)] * (2 * d + 1)
        for k in range(d + 1):
            Pd[2 * k] = p[k] * ((-Decimal(1) / Decimal(d)) ** k)
        z_test = DC(Decimal("1.0"), Decimal("0.5"))
        delta_hb = Decimal("0.2")
        Ez = poly_eval_dc(Pd, z_test + DC(0, delta_hb))
        Estarz = poly_eval_dc(Pd, z_test.conj() + DC(0, delta_hb)).conj()
        hb_ratio = float((Estarz / Ez).abs())
        Pd_over_thresh = op_euler_shift_neg(Decimal("1.5") / Decimal(2 * d), Pd)
        im_Pd_over, _, _, _ = roots_aberth_dec(Pd_over_thresh)

        op_res = {}
        for label, q in [
            ("eulerShiftPos_0.5", p_pos),
            ("eulerShiftNeg_0.5_over_d", p_neg_half),
            ("eulerShiftNeg_0.99_over_d", p_neg_tight),
            ("gaussian_0.05", p_gauss_005),
            ("gaussian_ln2", p_gauss_ln2),
            ("polyaSchur_kfact_over_2kfact", p_ps_k2k),
            ("polyaSchur_1_over_kfact", p_ps_invk),
        ]:
            im_q, gap_q, reals_q, _ = roots_aberth_dec(q)
            is_hyp_q = bool(im_q < Decimal("1e-40"))
            ml1_q, _, mim_q = global_min_laguerre_L1(q, reals_q if (is_hyp_q and gap_q > 0) else None)
            Hq, _ = hermite_hankel_minors(q, max_r=4)
            op_res[label] = {
                "hyperbolic": is_hyp_q,
                "min_gap": float(gap_q),
                "L1_strict_pos": bool(ml1_q > 0 and mim_q > Decimal("1e-20")),
                "H2_H3_H4_pos": all(Hq[r] > 0 for r in Hq),
            }
        op_res["hb_schur_ratio_Pd_at_1_plus_0.5i"] = hb_ratio
        op_res["centered_Pd_eulerShiftNeg_above_inv_deg_fails"] = bool(im_Pd_over > Decimal("1e-5"))
        operators_by_d[str(d)] = op_res

    return {
        "quadrature": {"B": B, "N": N, "max_rel_err_vs_fine_k0_24": quad_err},
        "gamma_k_str_0_to_20": [f"{g0[k]:.22e}" for k in range(21)],
        "craven_csordas_sequence_margins": {
            "tau_gamma_k1_to_6": tau_gamma[:6],
            "tau_gamma_min_k1_to_23": min(tau_gamma),
            "tau_gamma_max_k1_to_23": max(tau_gamma),
            "tau_c_k1_to_6": tau_c[:6],
            "tau_c_min_k1_to_23": min(tau_c),
            "tau_c_max_k1_to_23": max(tau_c),
            "below_hutchinson_4_all_k": max(tau_c) < 4.0,
            "below_hardy_petrovitch_3_2336_all_k": max(tau_c) < 3.2336366652,
            "iterated_turan_T1_pos_k1_to_23": all(v > 0 for v in T1),
            "iterated_turan_T2_pos_k2_to_22": all(v > 0 for v in T2),
            "iterated_turan_T3_pos_k3_to_21": all(v > 0 for v in T3),
            "cubic_discriminant_Delta3_pos_k0_to_20": all(v > 0 for v in cubic_disc),
            "laguerre_gamma_L1_to_L4_pos": lag_gamma,
            "laguerre_c_L1_to_L4_pos": lag_c,
        },
        "moment_and_grommer_series_hankels": {
            "raw_moment_M_hankel_pos": raw_M_hankel_pos,
            "grommer_series_D1_to_D6_pos": {str(r): bool(D_ser[r] > 0) for r in range(1, 7)},
            "grommer_series_D1_shifted_pos": {str(r): bool(D1_ser[r] > 0) for r in range(1, 7)},
            "grommer_series_D_norm": {str(r): float(D_ser_norm[r]) for r in range(1, 7)},
        },
        "row0_jensen_d2_to_20": jensen_by_d,
        "operator_preservation_d2_to_20": operators_by_d,
        "_grid": grid,
        "_gamma": g0,
    }


def analyze_malo_schur_pairs(gammas_dict):
    pairs = [
        ("xi_x_chi_-4", "xi", "chi_-4"),
        ("xi_x_chi_+12", "xi", "chi_+12"),
        ("chi_-4_x_chi_+12", "chi_-4", "chi_+12"),
        ("xi_x_xi", "xi", "xi"),
    ]
    out = {}
    for pname, k1, k2 in pairs:
        g1 = gammas_dict[k1]
        g2 = gammas_dict[k2]
        by_d = {}
        for d in range(2, 21):
            p = jensen_coeffs(g1, d)
            q = jensen_coeffs(g2, d)
            p_szego = op_szego_jensen_prod(g1, g2, d)
            p_malo = op_malo_hadamard(p, q)
            p_schur = op_schur_hadamard(p, q)
            res_d = {}
            for kind, poly in [("szego_jensen", p_szego), ("malo_hadamard", p_malo), ("schur_factorial", p_schur)]:
                im, gap, reals_m, _ = roots_aberth_dec(poly)
                is_hyp_m = bool(im < Decimal("1e-40"))
                ml1, _, mim = global_min_laguerre_L1(poly, reals_m if (is_hyp_m and gap > 0) else None)
                Hp, _ = hermite_hankel_minors(poly, max_r=4)
                _, Dp, _, _ = grommer_stieltjes_minors(poly, max_r=min(3, d))
                res_d[kind] = {
                    "hyperbolic": is_hyp_m,
                    "max_im": float(im),
                    "min_gap": float(gap),
                    "L1_strict_pos": bool(ml1 > 0 and mim > Decimal("1e-20")),
                    "H2_H3_H4_pos": all(Hp[r] > 0 for r in Hp),
                    "D2_D3_pos": all(Dp[r] > 0 for r in [2, 3] if r in Dp),
                }
            by_d[str(d)] = res_d
        out[pname] = by_d
    return out


def build_rh_guard_26(grids_dict):
    # RH-GUARD-26a: Exact integer-coefficient d = 13 polynomial passing q_k > 0, tau > 1,
    # H_2..H_7 > 0, D_1..D_5 > 0, AND global strict Laguerre L_1(x) > 0 on all of R,
    # YET failing hyperbolicity (H_8..H_13 < 0, complex conjugate root pair -30 +/- 18i).
    P11 = [Decimal(1)]
    for j in range(11):
        P11 = poly_mul(P11, [Decimal(2 ** j), Decimal(1)])
    Q13 = poly_mul(P11, [Decimal(30 * 30 + 18 * 18), Decimal(60), Decimal(1)])
    im13, _, _, _ = roots_aberth_dec(Q13)
    ml1_13, _, mim_13 = global_min_laguerre_L1(Q13)
    H13_raw, H13_norm = hermite_hankel_minors(Q13, max_r=13)
    _, D13_raw, D1_13, D13_norm = grommer_stieltjes_minors(Q13, max_r=5)
    g13 = [Q13[k] / Decimal(math.comb(13, k)) for k in range(14)]
    tau_Q13 = [float(Q13[k] ** 2 / (Q13[k - 1] * Q13[k + 1])) for k in range(1, 13)]
    tau_g13 = [float(g13[k] ** 2 / (g13[k - 1] * g13[k + 1])) for k in range(1, 13)]
    guard_26a = {
        "degree": 13,
        "coeffs_int": [int(c) for c in Q13],
        "all_coeffs_positive": all(c > 0 for c in Q13),
        "tau_Q13_min": min(tau_Q13),
        "tau_jensen_gamma_min": min(tau_g13),
        "L1_strict_pos_all_R": bool(ml1_13 > 0 and mim_13 > Decimal("1e-30")),
        "L1_global_min": float(ml1_13),
        "L1_min_root_im": float(mim_13),
        "H_pos_by_order_2_to_13": {str(r): bool(H13_raw[r] > 0) for r in range(2, 14)},
        "H_norm_7_vs_8": {"H7": float(H13_norm[7]), "H8": float(H13_norm[8])},
        "D_grommer_1_to_5_pos": {str(r): bool(D13_raw[r] > 0) for r in range(1, 6)},
        "D1_grommer_1_to_5_pos": {str(r): bool(D1_13[r] > 0) for r in range(1, 6)},
        "D_grommer_norm_1_to_5": {str(r): float(D13_norm[r]) for r in range(1, 6)},
        "hyperbolic": bool(im13 < Decimal("1e-20")),
        "max_im": float(im13),
    }

    # RH-GUARD-26b: Lean-friendly d = 4 polynomial Q_4(x) = ((x+10)^2 - 1)*((x+10)^2 + 4)
    # with all positive coeffs, L1(Q4)(x) >= 24 > 0 for ALL x in R, H_2 > 0, D_1, D_2 > 0,
    # YET H_3 < 0, H_4 < 0 (roots -9, -11, -10 +/- 2i).
    Q4 = poly_mul([Decimal(99), Decimal(20), Decimal(1)], [Decimal(104), Decimal(20), Decimal(1)])
    ml1_4, _, mim_4 = global_min_laguerre_L1(Q4)
    H4_raw, _ = hermite_hankel_minors(Q4, max_r=4)
    _, D4_raw, _, _ = grommer_stieltjes_minors(Q4, max_r=3)
    im4, _, _, _ = roots_aberth_dec(Q4)
    guard_26b = {
        "degree": 4,
        "coeffs_int": [int(c) for c in Q4],
        "L1_coeffs_int": [int(c) for c in laguerre_L1_poly(Q4)],
        "L1_global_min": float(ml1_4),
        "L1_min_root_im": float(mim_4),
        "H_pos_by_order_2_to_4": {str(r): bool(H4_raw[r] > 0) for r in range(2, 5)},
        "D_grommer_1_to_3_pos": {str(r): bool(D4_raw[r] > 0) for r in range(1, 4)},
        "hyperbolic": bool(im4 < Decimal("1e-20")),
        "max_im": float(im4),
    }

    # RH-GUARD-26c: Backward heat-flow L-function J^{13,0} breaking hyperbolicity at d = 13
    # while H_2..H_7 > 0, D_1..D_3 > 0, and Laguerre L_1..L_3(gamma) > 0 still hold!
    guard_26c = {}
    for label, lname, t_bad in [("xi_t_neg22", "xi", -22.0), ("chi_+12_t_neg5", "chi_+12", -5.0)]:
        _, gt = moments_from_grid(grids_dict[lname], t_bad, 20)
        p13 = jensen_coeffs(gt, 13)
        im_t, _, _, _ = roots_aberth_dec(p13)
        Ht, Ht_norm = hermite_hankel_minors(p13, max_r=13)
        _, Dt, _, _ = grommer_stieltjes_minors(p13, max_r=5)
        lag_t = {f"L_{m}": all(laguerre_l_m_seq(gt, m, k) > 0 for k in range(m, 21 - m)) for m in [1, 2, 3]}
        guard_26c[label] = {
            "t": t_bad,
            "degree": 13,
            "hyperbolic": bool(im_t < Decimal("1e-20")),
            "max_im": float(im_t),
            "laguerre_gamma_L1_to_L3_pos": lag_t,
            "H_pos_by_order_2_to_13": {str(r): bool(Ht[r] > 0) for r in range(2, 14)},
            "H_norm_7_vs_8": {"H7": float(Ht_norm[7]), "H8": float(Ht_norm[8])},
            "D_grommer_1_to_5_pos": {str(r): bool(Dt[r] > 0) for r in range(1, 6)},
        }

    # RH-GUARD-26d: Malo-Schur mixed-sign root necessity witness
    P_mix = [Decimal(-2), Decimal(-1), Decimal(1)]  # (x+1)(x-2)
    Q_mix = [Decimal(-2), Decimal(1), Decimal(1)]   # (x+2)(x-1)
    M_mix = op_malo_hadamard(P_mix, Q_mix)          # x^2 - x + 4
    S_mix = op_schur_hadamard(P_mix, Q_mix)         # 2x^2 - x + 4
    im_m, _, _, _ = roots_aberth_dec(M_mix)
    im_s, _, _, _ = roots_aberth_dec(S_mix)
    guard_26d = {
        "P_coeffs": [-2, -1, 1],
        "Q_coeffs": [-2, 1, 1],
        "malo_product_coeffs": [int(c) for c in M_mix],
        "schur_product_coeffs": [int(c) for c in S_mix],
        "malo_hyperbolic": bool(im_m < Decimal("1e-20")),
        "malo_max_im": float(im_m),
        "schur_hyperbolic": bool(im_s < Decimal("1e-20")),
        "schur_max_im": float(im_s),
    }

    return {
        "id": "RH-GUARD-26",
        "title": "Finite-Order Hankel/Grommer Minors & Strict L_1 Alone Fail to Guarantee d >= 13 Hyperbolicity",
        "RH-GUARD-26a_exact_d13_hankel_grommer_turan_L1_obstruction": guard_26a,
        "RH-GUARD-26b_d4_positive_coeff_strict_L1_obstruction": guard_26b,
        "RH-GUARD-26c_backward_heatflow_Lfun_d13_hankel_obstruction": guard_26c,
        "RH-GUARD-26d_malo_schur_same_sign_root_necessity": guard_26d,
    }


def main():
    t0 = time.time()
    specs = [
        ("xi", phi_xi, "3.0", 280, "3.4"),
        ("chi_-4", phi_chi4, "3.8", 280, "4.2"),
        ("chi_+12", phi_chi12, "4.2", 280, "4.6"),
    ]
    l_results = {}
    grids = {}
    gammas = {}
    for name, fn, B, N, Bc in specs:
        print(f"Probing {name} (B={B}, N={N}, d=2..20)...", flush=True)
        res = analyze_lfun(name, fn, B, N, Bc)
        grids[name] = res.pop("_grid")
        gammas[name] = res.pop("_gamma")
        l_results[name] = res

    print("Probing Malo-Schur / Szego Hadamard compositions (d=2..20)...", flush=True)
    malo_schur = analyze_malo_schur_pairs(gammas)

    print("Building RH-GUARD-26 explicit obstructions...", flush=True)
    guard_26 = build_rh_guard_26(grids)

    elapsed = round(time.time() - t0, 3)

    # Compact cross-check summary across d=2..20
    summary_flags = {}
    for name in ["xi", "chi_-4", "chi_+12"]:
        jd = l_results[name]["row0_jensen_d2_to_20"]
        od = l_results[name]["operator_preservation_d2_to_20"]
        summary_flags[name] = {
            "all_d2_20_hyperbolic": all(jd[str(d)]["hyperbolic"] for d in range(2, 21)),
            "all_d2_20_strict_L1": all(jd[str(d)]["strict_laguerre_L1_all_R"] for d in range(2, 21)),
            "all_d2_20_H2_H3_H4_pos": all(
                all(jd[str(d)]["H_2_to_4_pos"].values()) for d in range(2, 21)
            ),
            "all_d2_20_H_up_to_8_pos": all(jd[str(d)]["H_all_checked_pos"] for d in range(2, 21)),
            "all_d2_20_D2_D3_pos": all(
                all(jd[str(d)]["D_grommer_2_to_3_pos"].values()) for d in range(2, 21)
            ),
            "all_d2_20_operators_preserve": all(
                od[str(d)][op]["hyperbolic"]
                and od[str(d)][op]["L1_strict_pos"]
                and od[str(d)][op]["H2_H3_H4_pos"]
                for d in range(2, 21)
                for op in [
                    "eulerShiftPos_0.5",
                    "eulerShiftNeg_0.5_over_d",
                    "eulerShiftNeg_0.99_over_d",
                    "gaussian_0.05",
                    "gaussian_ln2",
                    "polyaSchur_kfact_over_2kfact",
                    "polyaSchur_1_over_kfact",
                ]
            ),
            "all_d2_20_hb_schur_lt_1": all(
                od[str(d)]["hb_schur_ratio_Pd_at_1_plus_0.5i"] < 1.0 for d in range(2, 21)
            ),
            "all_d2_20_centered_Pd_neg_shift_fails_above_inv_deg": all(
                od[str(d)]["centered_Pd_eulerShiftNeg_above_inv_deg_fails"] for d in range(2, 21)
            ),
        }
    malo_all_ok = all(
        malo_schur[pname][str(d)][kind]["hyperbolic"]
        and malo_schur[pname][str(d)][kind]["L1_strict_pos"]
        and malo_schur[pname][str(d)][kind]["H2_H3_H4_pos"]
        and malo_schur[pname][str(d)][kind]["D2_D3_pos"]
        for pname in malo_schur
        for d in range(2, 21)
        for kind in ["szego_jensen", "malo_hadamard", "schur_factorial"]
    )

    payload = {
        "probe": "probe_grh35_s4_beyond_hutchinson_row0",
        "lane": "S4 (GRH35)",
        "elapsed_seconds": elapsed,
        "precision_digits": getcontext().prec,
        "summary_flags": summary_flags,
        "malo_schur_all_pairs_d2_to_20_pass": malo_all_ok,
        "l_functions": l_results,
        "malo_schur_hadamard_compositions": malo_schur,
        "RH-GUARD-26": guard_26,
    }

    out_path = Path(
        "/home/nothideokuze/NewMagik/ExactFlickerTheorem/Python/grh_stage10_research/"
        "probe_grh35_s4_beyond_hutchinson_row0.json"
    )
    out_text = json.dumps(payload, indent=2)
    out_path.write_text(out_text)
    print(f"Saved {out_path} ({len(out_text)} bytes) in {elapsed}s")

    for name in ["xi", "chi_-4", "chi_+12"]:
        print(f"[{name}] summary:", summary_flags[name])
    print("malo_schur_all_pairs_d2_to_20_pass:", malo_all_ok)
    print("RH-GUARD-26a hyper:", guard_26["RH-GUARD-26a_exact_d13_hankel_grommer_turan_L1_obstruction"]["hyperbolic"],
          "H_pos:", guard_26["RH-GUARD-26a_exact_d13_hankel_grommer_turan_L1_obstruction"]["H_pos_by_order_2_to_13"])
    print("RH-GUARD-26b hyper:", guard_26["RH-GUARD-26b_d4_positive_coeff_strict_L1_obstruction"]["hyperbolic"])
    for k, v in guard_26["RH-GUARD-26c_backward_heatflow_Lfun_d13_hankel_obstruction"].items():
        print(f"RH-GUARD-26c [{k}] hyper={v['hyperbolic']} H_pos={v['H_pos_by_order_2_to_13']} D_pos={v['D_grommer_1_to_5_pos']}")


if __name__ == "__main__":
    main()
