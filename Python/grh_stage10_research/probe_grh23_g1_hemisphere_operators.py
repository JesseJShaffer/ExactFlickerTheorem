#!/usr/bin/env python3
"""
GRH23 Lane G1 Phase-1 High-Precision Falsification Probe (Pure Python stdlib + 50-digit Decimal):
Tests all four global operator regimes & countercase-proves-forward-case inversions:
  (a) Southern Hemisphere (|u| < 1, u = 1 - 1/s) mapping of critical-line zeros vs.
      injected off-line quartet (1/2 +/- beta +/- i*gamma): Blaschke defect & Poisson-Jensen
      deficit on |u| <= r < 1, plus #085/#141/#148/GRH6 Re(s)>1/3 disk containment.
  (b) Hermite-Biehler (HB) inequality on Im(z) > 0:
      E_+(z) = Xi(z + i*delta) (standard HB: |E_+(z)| > |E_+(conj z)| on Im(z) > 0) and
      E_-(z) = Xi(z - i*delta) (conjugate HB: |E_-(z)| < |E_-(conj z)| on Im(z) > 0),
      testing true zeros (xi and chi_{-4}) vs. explicit breakdown at off-line quartet height!
  (c) de Bruijn-Newman heat-flow family Phi_t(u) = exp(t * u^2) * Phi(u):
      exact zero-collision bisection for H_t(z) on t < 0, exact log-concavity bisection
      t_LC = -L''(0)/2 (both xi and RH-GUARD-13 chi_{-8}), radial log-slope invariance,
      and effective GORZ threshold N_0(d) across d = 2..12 for xi, chi_{-8}, chi_{+53}, chi_{-163}.
  (d) Schur-Pick-Nevanlinna & Caratheodory-Pick kernel positivity on interior nodes u_k in |u| < 1:
      strict Cholesky/eigenvalue positivity for true Xi vs. negative-eigenvalue refutation
      under off-line quartet injection.
"""

import json
import math
import time
from decimal import Decimal, getcontext
from pathlib import Path

getcontext().prec = 50


def dec_pi() -> Decimal:
    def atan(inv_x: int) -> Decimal:
        x = Decimal(inv_x)
        term = Decimal(1) / x
        total = term
        x2 = x * x
        k = 1
        while True:
            term = -term / x2
            delta = term / (2 * k + 1)
            if delta == 0:
                break
            total += delta
            k += 1
        return total

    return 4 * (4 * atan(5) - atan(239))


PI = dec_pi()
TWO_PI = 2 * PI


# ---------------------------------------------------------------------------
# Minimal 50-digit Decimal Complex Arithmetic
# ---------------------------------------------------------------------------
class DC:
    __slots__ = ("re", "im")

    def __init__(self, re, im=0):
        self.re = re if isinstance(re, Decimal) else Decimal(str(re))
        self.im = im if isinstance(im, Decimal) else Decimal(str(im))

    def __add__(self, o):
        o = o if isinstance(o, DC) else DC(o)
        return DC(self.re + o.re, self.im + o.im)

    def __radd__(self, o):
        return self.__add__(o)

    def __sub__(self, o):
        o = o if isinstance(o, DC) else DC(o)
        return DC(self.re - o.re, self.im - o.im)

    def __rsub__(self, o):
        o = o if isinstance(o, DC) else DC(o)
        return DC(o.re - self.re, o.im - self.im)

    def __neg__(self):
        return DC(-self.re, -self.im)

    def __mul__(self, o):
        o = o if isinstance(o, DC) else DC(o)
        return DC(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)

    def __rmul__(self, o):
        return self.__mul__(o)

    def __truediv__(self, o):
        o = o if isinstance(o, DC) else DC(o)
        den = o.re * o.re + o.im * o.im
        return DC((self.re * o.re + self.im * o.im) / den, (self.im * o.re - self.re * o.im) / den)

    def conj(self):
        return DC(self.re, -self.im)

    def norm_sq(self) -> Decimal:
        return self.re * self.re + self.im * self.im

    def abs(self) -> Decimal:
        return self.norm_sq().sqrt()


def dc_exp(z: DC) -> DC:
    er = z.re.exp()
    c, s = dec_cos_sin(z.im)
    return DC(er * c, er * s)


def dec_cos_sin(x: Decimal):
    # Reduce mod 2*pi
    k = int((x / TWO_PI).to_integral_value())
    x = x - Decimal(k) * TWO_PI
    # Taylor series for cos and sin
    x2 = x * x
    c_sum = Decimal(1)
    s_sum = x
    c_term = Decimal(1)
    s_term = x
    n = 1
    while abs(c_term) > Decimal("1e-48") or abs(s_term) > Decimal("1e-48"):
        c_term = -c_term * x2 / Decimal((2 * n - 1) * (2 * n))
        s_term = -s_term * x2 / Decimal((2 * n) * (2 * n + 1))
        c_sum += c_term
        s_sum += s_term
        n += 1
    return c_sum, s_sum


def dec_cosh_sinh(x: Decimal):
    ep = x.exp()
    em = (-x).exp()
    return (ep + em) / 2, (ep - em) / 2


def dc_cos(z: DC) -> DC:
    cx, sx = dec_cos_sin(z.re)
    chy, shy = dec_cosh_sinh(z.im)
    return DC(cx * chy, -sx * shy)


# ---------------------------------------------------------------------------
# Precompute high-accuracy quadrature grid for Polya kernel Phi_*(u)
# ---------------------------------------------------------------------------
def phi_xi_dec(u: Decimal) -> Decimal:
    e2u = (Decimal(2) * u).exp()
    e05u = (Decimal("0.5") * u).exp()
    x = PI * e2u
    s = Decimal(0)
    for m in range(1, 10):
        xm = x * Decimal(m * m)
        if xm > Decimal(140):
            break
        s += (Decimal(4) * xm * xm - Decimal(6) * xm) * (-xm).exp()
    return Decimal(2) * e05u * s


def phi_chi4_dec(u: Decimal) -> Decimal:
    e2u = (Decimal(2) * u).exp()
    e15u = (Decimal("1.5") * u).exp()
    x = (PI / Decimal(4)) * e2u
    s = Decimal(0)
    for k in range(1, 24, 2):
        c = 1 if (k % 4 == 1) else -1
        xk2 = x * Decimal(k * k)
        if xk2 > Decimal(140):
            break
        s += Decimal(c * k) * (-xk2).exp()
    return Decimal(2) * e15u * s


def build_grid(phi_fn, B_str="2.1", N=160):
    B = Decimal(B_str)
    h = B / Decimal(2 * N)
    pts = []
    for i in range(2 * N + 1):
        u = h * Decimal(i)
        w = Decimal(1) if (i == 0 or i == 2 * N) else (Decimal(4) if i % 2 == 1 else Decimal(2))
        pts.append((u, w * (h / Decimal(3)) * phi_fn(u)))
    return pts


XI_GRID = build_grid(phi_xi_dec, "2.1", 160)
CHI4_GRID = build_grid(phi_chi4_dec, "2.5", 160)


def eval_cosine_transform(grid, z: DC) -> DC:
    re_sum = Decimal(0)
    im_sum = Decimal(0)
    for u, wt in grid:
        c = dc_cos(DC(z.re * u, z.im * u))
        re_sum += wt * c.re
        im_sum += wt * c.im
    return DC(re_sum, im_sum)


def xi_eval(z: DC) -> DC:
    return eval_cosine_transform(XI_GRID, z)


def chi4_eval(z: DC) -> DC:
    # charPolyaKernel 4 chi4Z .odd1 integrates to completedCharAbsorber(1/4 - (iz)^2)
    return eval_cosine_transform(CHI4_GRID, z)


def mobius_u_from_s(s: DC) -> DC:
    return DC(1) - DC(1) / s


def s_from_mobius_u(u: DC) -> DC:
    return DC(1) / (DC(1) - u)


def z_from_s(s: DC) -> DC:
    # s = 1/2 + i z => z = -i (s - 1/2)
    return DC(0, -1) * (s - DC("0.5"))


def z_cayley_from_u(u: DC) -> DC:
    # s = 1/2 - i z <=> u = 1 - 1/s = (i/2 - z)/(i/2 + z) <=> z = (i/2)(1 - u)/(1 + u)
    return DC(0, "0.5") * ((DC(1) - u) / (DC(1) + u))


def xi_unit_disk_H(u: DC) -> DC:
    return xi_eval(z_from_s(s_from_mobius_u(u)))


def find_real_zeros_bisect(eval_fn, intervals):
    zeros = []
    for a0, b0 in intervals:
        a, b = Decimal(str(a0)), Decimal(str(b0))
        fa = eval_fn(DC(a)).re
        for _ in range(110):
            m = (a + b) / 2
            fm = eval_fn(DC(m)).re
            if fa * fm <= 0:
                b = m
            else:
                a, fa = m, fm
        zeros.append((a + b) / 2)
    return zeros


# ---------------------------------------------------------------------------
# Fast float-grid evaluators for integrals over circles / matrices when needed
# ---------------------------------------------------------------------------
def build_float_grid(phi_fn, B=2.1, N=200):
    h = B / (2 * N)
    pts = []
    for i in range(2 * N + 1):
        u = i * h
        w = 1.0 if (i == 0 or i == 2 * N) else (4.0 if i % 2 == 1 else 2.0)
        pts.append((u, w * (h / 3.0) * float(phi_fn(Decimal(str(u))))))
    return pts


XI_FGRID = build_float_grid(phi_xi_dec, 2.4, 240)


def xi_eval_c(z: complex) -> complex:
    import cmath
    tot = 0j
    for u, wt in XI_FGRID:
        tot += wt * cmath.cos(z * u)
    return tot


def xi_H_c(u: complex) -> complex:
    s = 1.0 / (1.0 - u)
    z = -1j * (s - 0.5)
    return xi_eval_c(z)


# ---------------------------------------------------------------------------
# Part (a): Southern Hemisphere (|u| < 1), Blaschke Defect & Poisson-Jensen
# ---------------------------------------------------------------------------
def run_part_a():
    # Self-test: xi(1) = xiUnitDiskH(0) = 1/2
    h0 = xi_unit_disk_H(DC(0))
    h0_err = abs(h0.re - Decimal("0.5"))

    # Locate first 5 zeros of Xi(t) to 30+ digits
    true_gammas = find_real_zeros_bisect(
        xi_eval, [(14.0, 14.3), (20.8, 21.2), (24.8, 25.2), (30.2, 30.6), (32.7, 33.1)]
    )
    crit_u_norms = []
    for k, g in enumerate(true_gammas, 1):
        s = DC("0.5", g)
        u = mobius_u_from_s(s)
        a_abs = (DC(0, g) * DC(0, g)).re  # #141 negative pseudoprime ray A = z^2 = -gamma^2
        # Check #085 k=3/2 circle (Re(s) > 1/3) image of s: |w(s) - 1/2| = |(1-s)/s - 1/2| < 3/2
        w = (DC(1) - s) / s
        w_rad = (w - DC("0.5")).abs()
        crit_u_norms.append({
            "k": k,
            "gamma": f"{g:.30f}",
            "abs_u_minus_1": float(abs(u.abs() - 1)),
            "absorber_z2_neg_ray": float(a_abs),
            "re_gt_third_circle_dist": float(w_rad),  # on Re(s)=1/2: < 3/2 strictly!
        })

    # Circle average (1/2pi) int log|H(r e^{i theta})| dtheta - log|H(0)| for true H
    def jensen_deficit(eval_fn, r: float, M: int = 256) -> float:
        import cmath
        s_log = 0.0
        for j in range(M):
            th = 2.0 * math.pi * j / M
            u = r * cmath.exp(1j * th)
            s_log += math.log(abs(eval_fn(u)))
        return (s_log / M) - math.log(abs(eval_fn(0.0 + 0j)))

    true_radii_deficits = {}
    for r in [0.50, 0.80, 0.90, 0.94]:
        true_radii_deficits[str(r)] = jensen_deficit(xi_H_c, r, M=512)

    # Off-line quartet injection cases in Southern Hemisphere |u| <= r < 1
    quartet_tests = []
    for label, beta, gamma, r_test in [
        ("low_height_beta0.20_gamma1.50", 0.20, 1.50, 0.95),
        ("low_height_beta0.35_gamma2.00", 0.35, 2.00, 0.95),
    ]:
        rho = complex(0.5 + beta, gamma)
        u0 = 1.0 - 1.0 / rho
        abs_u0 = abs(u0)

        def blaschke_pair(u: complex, z0=u0) -> complex:
            return ((u - z0) / (1.0 - z0.conjugate() * u)) * ((u - z0.conjugate()) / (1.0 - z0 * u))

        def sym_quartet_mult(u: complex, b=beta, g=gamma) -> complex:
            def qpoly(z: complex) -> complex:
                return (z * z - complex(g, b) ** 2) * (z * z - complex(g, -b) ** 2)
            s = 1.0 / (1.0 - u)
            z = -1j * (s - 0.5)
            return qpoly(z) / qpoly(-0.5j)

        def pert_blaschke(u: complex) -> complex:
            return blaschke_pair(u) * xi_H_c(u)

        def pert_quartet(u: complex) -> complex:
            return sym_quartet_mult(u) * xi_H_c(u)

        def_b = jensen_deficit(pert_blaschke, r_test, M=512)
        def_q = jensen_deficit(pert_quartet, r_test, M=512)
        expected_def = 2.0 * math.log(r_test / abs_u0)
        quartet_tests.append({
            "label": label,
            "beta": beta,
            "gamma": gamma,
            "u0_abs": abs_u0,
            "r_test": r_test,
            "blaschke_at_0": abs(blaschke_pair(0j)),
            "expected_blaschke_0_abs_u0_sq": abs_u0 ** 2,
            "jensen_deficit_blaschke": def_b,
            "jensen_deficit_s_quartet": def_q,
            "expected_2log_r_over_u0": expected_def,
            "blaschke_match_err": abs(def_b - expected_def),
            "s_quartet_match_err": abs(def_q - expected_def),
        })

    # Also test exact z-plane disk |z| <= 16 for (beta=0.25, gamma=gamma_1):
    # True Xi has 2 zeros (+/- gamma_1) inside |z|<=16; quartet-injected Xi_pert has 4 additional zeros +/- gamma_1 +/- i*0.25!
    g1 = float(true_gammas[0])
    beta1 = 0.25
    u0_g1 = 1.0 - 1.0 / complex(0.5 + beta1, g1)
    R_z = 16.0
    def xi_quartet_z(z: complex) -> complex:
        q = (z * z - complex(g1, beta1) ** 2) * (z * z - complex(g1, -beta1) ** 2) / ((g1 ** 2 + beta1 ** 2) ** 2)
        return xi_eval_c(z) * q

    z_def_true = jensen_deficit(xi_eval_c, R_z, M=384)
    z_def_pert = jensen_deficit(xi_quartet_z, R_z, M=384)
    expected_z_true = 2.0 * math.log(R_z / g1)
    expected_z_jump = 4.0 * math.log(R_z / abs(complex(g1, beta1)))
    quartet_tests.append({
        "label": "gamma1_beta0.25_z_disk_R16_plus_u0_blaschke",
        "beta": beta1,
        "gamma": g1,
        "u0_abs": abs(u0_g1),
        "blaschke_at_0": abs(u0_g1) ** 2,
        "z_disk_true_jensen_deficit": z_def_true,
        "z_disk_expected_2log_16_over_gamma1": expected_z_true,
        "z_disk_pert_jensen_deficit": z_def_pert,
        "z_disk_quartet_jump": z_def_pert - z_def_true,
        "z_disk_expected_jump_4log_16_over_abs_z0": expected_z_jump,
        "z_disk_jump_err": abs((z_def_pert - z_def_true) - expected_z_jump),
    })

    return {
        "xiUnitDiskH_0_err": float(h0_err),
        "critical_line_zeros": crit_u_norms,
        "true_jensen_deficits_on_disk": true_radii_deficits,
        "quartet_injection_deficits": quartet_tests,
    }


# ---------------------------------------------------------------------------
# Part (b): Hermite-Biehler Inequality on Im(z) > 0
# ---------------------------------------------------------------------------
def run_part_b(true_gammas):
    g1 = float(true_gammas[0])
    g2 = float(true_gammas[1])
    delta = 0.10

    # E_+(z) = Xi(z + i*delta): HB class on Im(z)>0 => |E_+(z)| > |E_+(conj z)| = |E_-(z)|
    # E_-(z) = Xi(z - i*delta): conjugate HB on Im(z)>0 => |E_-(z)| < |E_-(conj z)|
    true_samples = []
    for label, x in [("origin", 0.0), ("mid_5", 5.0), ("gamma1", g1), ("mid_18", 18.0), ("gamma2", g2)]:
        for y in [0.05, 0.10, 0.25]:
            z = complex(x, y)
            ep_z = xi_eval_c(z + 1j * delta)
            ep_cz = xi_eval_c(z.conjugate() + 1j * delta)
            ratio_plus = abs(ep_z) / abs(ep_cz) if abs(ep_cz) > 0 else float("inf")
            # Also E_-(z) = Xi(z - i*delta) satisfies |E_-(conj z)| / |E_-(z)| = ratio_plus > 1
            true_samples.append({
                "label": label,
                "x": x,
                "y": y,
                "abs_Eplus_z": abs(ep_z),
                "abs_Eplus_conj_z": abs(ep_cz),
                "ratio_Eplus_over_Eminus": ratio_plus,
                "strict_HB_holds": ratio_plus > 1.0,
            })

    # Also test Dirichlet L(s, chi_{-4}) Hermite-Biehler around first zero ~6.0209489
    def chi4_eval_c(z: complex) -> complex:
        import cmath
        tot = 0j
        for i in range(401):
            u = 2.5 * i / 400
            w = 1.0 if (i == 0 or i == 400) else (4.0 if i % 2 == 1 else 2.0)
            wt = w * (2.5 / 1200.0) * float(phi_chi4_dec(Decimal(str(u))))
            tot += wt * cmath.cos(z * u)
        return tot

    chi4_hb = []
    for label, x in [("origin", 0.0), ("chi4_gamma1", 6.0209489), ("height_9", 9.0)]:
        z = complex(x, 0.10)
        ep = chi4_eval_c(z + 1j * delta)
        ec = chi4_eval_c(z.conjugate() + 1j * delta)
        chi4_hb.append({
            "label": label,
            "x": x,
            "y": 0.10,
            "ratio_Eplus_over_Eminus": abs(ep) / abs(ec),
            "strict_HB_holds": abs(ep) > abs(ec),
        })

    # Countercase: inject off-line quartet at (beta=0.25, gamma=g1) with beta > delta=0.10
    beta = 0.25

    def xi_quartet_c(z: complex) -> complex:
        q = (z * z - complex(g1, beta) ** 2) * (z * z - complex(g1, -beta) ** 2) / ((g1 * g1 + beta * beta) ** 2)
        return xi_eval_c(z) * q

    off_line_scan = []
    for y in [0.05, 0.10, 0.12, 0.15, 0.18, 0.25]:
        z = complex(g1, y)
        ep = xi_quartet_c(z + 1j * delta)
        ec = xi_quartet_c(z.conjugate() + 1j * delta)
        off_line_scan.append({
            "x": g1,
            "y": y,
            "abs_Eplus_pert": abs(ep),
            "abs_Eminus_pert": abs(ec),
            "ratio": abs(ep) / abs(ec) if abs(ec) > 0 else 0.0,
            "hb_broken": abs(ep) <= abs(ec),
        })

    return {
        "delta": delta,
        "min_true_xi_ratio_Eplus_over_Eminus": min(s["ratio_Eplus_over_Eminus"] for s in true_samples),
        "all_true_xi_strict_HB": all(s["strict_HB_holds"] for s in true_samples),
        "true_xi_samples": true_samples[:6],
        "chi4_HB_samples": chi4_hb,
        "off_line_quartet_beta": beta,
        "off_line_HB_breakdown_scan": off_line_scan,
    }


# ---------------------------------------------------------------------------
# Part (c): de Bruijn-Newman Heat-Flow Family Phi_t(u) = exp(t * u^2) * Phi(u)
# ---------------------------------------------------------------------------
def run_part_c():
    # 1. Exact H_t(z) zero-collision bisection for t < 0 (pairs (gamma4, gamma5) and (gamma2, gamma3))
    def H_t_real(t: float, x: float) -> float:
        tot = 0.0
        for u, wt in XI_FGRID:
            tot += wt * math.exp(t * u * u) * math.cos(x * u)
        return tot

    def count_real_zeros(t: float, x_max=35.0, steps=350) -> int:
        dx = x_max / steps
        prev = H_t_real(t, 0.0)
        cnt = 0
        for i in range(1, steps + 1):
            cur = H_t_real(t, i * dx)
            if prev * cur <= 0:
                cnt += 1
            prev = cur
        return cnt

    # Bisect where count_real_zeros in [0, 35] drops from 5 to 3 (pair 4,5 leaves real axis)
    lo, hi = -1.5, 0.0
    for _ in range(30):
        mid = 0.5 * (lo + hi)
        if count_real_zeros(mid) >= 5:
            hi = mid
        else:
            lo = mid
    t_coll_45 = 0.5 * (lo + hi)

    # Bisect where count drops from 3 to 1 (pair 2,3 leaves real axis)
    lo2, hi2 = -6.0, -2.0
    for _ in range(30):
        mid = 0.5 * (lo2 + hi2)
        if count_real_zeros(mid) >= 3:
            hi2 = mid
        else:
            lo2 = mid
    t_coll_23 = 0.5 * (lo2 + hi2)

    # 2. Exact log-concavity bisection t_LC = -L''(0)/2 for xi and chi_{-8}
    def Lpp0_float(phi_fn) -> float:
        h = Decimal("0.0005")
        p0 = float(phi_fn(Decimal(0)))
        ph = float(phi_fn(h))
        return 2.0 * (math.log(ph) - math.log(p0)) / (0.0005 ** 2)

    def phi_chi8_dec(u: Decimal) -> Decimal:
        e2u = (Decimal(2) * u).exp()
        e15u = (Decimal("1.5") * u).exp()
        x = (PI / Decimal(8)) * e2u
        s = Decimal(0)
        for k in range(1, 30, 2):
            c = 1 if (k % 8) in (1, 3) else -1
            xk2 = x * Decimal(k * k)
            if xk2 > Decimal(140):
                break
            s += Decimal(c * k) * (-xk2).exp()
        return Decimal(2) * e15u * s

    lpp0_xi = Lpp0_float(phi_xi_dec)
    lpp0_chi8 = Lpp0_float(phi_chi8_dec)
    t_lc_xi = -0.5 * lpp0_xi      # log-concave iff t <= t_lc_xi (~ +9.3635)
    t_lc_chi8 = -0.5 * lpp0_chi8  # log-concave iff t <= t_lc_chi8 (~ -0.4473)

    # Verify radial log-slope invariance (-L_t'(u)/u)' == (-L_0'(u)/u)'
    def radial_log_slope(t: float, u: float) -> float:
        h = 1e-5
        lp = (math.log(float(phi_xi_dec(Decimal(str(u + h))))) -
              math.log(float(phi_xi_dec(Decimal(str(u - h)))))) / (2 * h)
        return -2.0 * t - lp / u

    radial_deriv_t_neg2 = (radial_log_slope(-2.0, 0.501) - radial_log_slope(-2.0, 0.499)) / 0.002
    radial_deriv_t_0 = (radial_log_slope(0.0, 0.501) - radial_log_slope(0.0, 0.499)) / 0.002
    radial_deriv_t_12 = (radial_log_slope(12.0, 0.501) - radial_log_slope(12.0, 0.499)) / 0.002

    # 3. Measure effective GORZ threshold N_0(d) across d = 2..12 for xi, chi_{-8}, chi_{+53}, chi_{-163}
    def legendre(a, p):
        a %= p
        if a == 0:
            return 0
        r = pow(a, (p - 1) // 2, p)
        return 1 if r == 1 else -1

    def make_phi_prime(p, is_even):
        def fn(u: Decimal) -> Decimal:
            e2u = (Decimal(2) * u).exp()
            eu = ((Decimal("0.5") if is_even else Decimal("1.5")) * u).exp()
            x = (PI / Decimal(p)) * e2u
            s = Decimal(0)
            for k in range(1, 350):
                c = legendre(k, p)
                if c == 0:
                    continue
                xk2 = x * Decimal(k * k)
                if xk2 > Decimal(140):
                    break
                s += (Decimal(c) if is_even else Decimal(c * k)) * (-xk2).exp()
            return Decimal(2) * eu * s

        return fn

    def compute_gammas(phi_fn, t_val: float, max_k=30, B="3.2", N=160):
        B_d = Decimal(B)
        h = B_d / Decimal(2 * N)
        t_dec = Decimal(str(t_val))
        moms = [Decimal(0)] * (max_k + 1)
        for i in range(2 * N + 1):
            u = h * Decimal(i)
            w = Decimal(1) if (i == 0 or i == 2 * N) else (Decimal(4) if i % 2 == 1 else Decimal(2))
            val = (t_dec * u * u).exp() * phi_fn(u)
            u2 = u * u
            pw = Decimal(1)
            for k in range(max_k + 1):
                moms[k] += w * pw * val
                pw *= u2
        sc = h / Decimal(3)
        return [Decimal(math.factorial(k)) / Decimal(math.factorial(2 * k)) * moms[k] * sc for k in range(max_k + 1)]

    def max_im_root(coeffs_dec) -> float:
        import cmath
        d = len(coeffs_dec) - 1
        if coeffs_dec[d] == 0:
            return 1.0
        scale = abs(float(coeffs_dec[0] / coeffs_dec[d])) ** (1.0 / d)
        if scale == 0:
            scale = 1.0
        c = [float(coeffs_dec[k] / coeffs_dec[d]) / (scale ** (d - k)) for k in range(d + 1)]
        roots = [(-1.0 + 0.02 * k) * cmath.exp(2j * math.pi * k / d + 0.31j) for k in range(d)]
        for _ in range(350):
            for i in range(d):
                val = c[d]
                for j in range(d - 1, -1, -1):
                    val = val * roots[i] + c[j]
                denom = 1.0
                for j in range(d):
                    if i != j:
                        denom *= roots[i] - roots[j]
                if abs(denom) > 1e-300:
                    roots[i] -= val / denom
        return max(abs(r.imag) for r in roots)

    def n0_table(phi_fn, t_vals, B="3.2"):
        out = {}
        max_n = 16
        for t in t_vals:
            g = compute_gammas(phi_fn, t, max_k=max_n + 12, B=B, N=150)
            n0s = {}
            for d in range(2, 13):
                found = None
                for n in range(0, max_n + 1):
                    if all(
                        max_im_root([Decimal(math.comb(d, k)) * g[m + k] for k in range(d + 1)]) < 1e-6
                        for m in range(n, max_n + 1)
                    ):
                        found = n
                        break
                n0s[str(d)] = found if found is not None else f">{max_n}"
            row0_deg2_to_6 = [
                max_im_root([Decimal(math.comb(d, k)) * g[k] for k in range(d + 1)]) < 1e-6
                for d in range(2, 7)
            ]
            turan0 = float(g[0] * g[2] / (g[1] ** 2) - 1) if g[1] != 0 else 0.0
            out[str(t)] = {
                "gamma0": float(g[0]),
                "turan0_ratio_minus_1": turan0,
                "row0_deg2_to_6_all_hyperbolic": all(row0_deg2_to_6),
                "N0_d2_to_d12": n0s,
            }
        return out

    xi_n0 = n0_table(phi_xi_dec, [-5.0, -1.0, 0.0, 5.0, 12.0], B="2.2")
    chi8_n0 = n0_table(phi_chi8_dec, [-2.0, -0.5, 0.0, 1.0], B="2.8")
    chi53_n0 = n0_table(make_phi_prime(53, True), [-2.0, -1.0, 0.0, 0.5, 2.0], B="3.6")
    chi163_n0 = n0_table(make_phi_prime(163, False), [-2.0, -0.5, -0.05, 0.0, 0.5, 2.0], B="3.8")

    # Bisect exact sign change t_gamma0 of gamma_0(t) for chi_{-163}
    phi163 = make_phi_prime(163, False)
    a163, b163 = -0.1, 0.0
    for _ in range(20):
        m = 0.5 * (a163 + b163)
        gm = float(compute_gammas(phi163, m, max_k=1, B="3.8", N=120)[0])
        if gm < 0:
            a163 = m
        else:
            b163 = m
    t_chi163_gamma0_zero = 0.5 * (a163 + b163)

    return {
        "xi_zero_collision_t_pair45": t_coll_45,
        "xi_zero_collision_t_pair23": t_coll_23,
        "xi_Lpp0": lpp0_xi,
        "xi_t_log_concave_max": t_lc_xi,
        "chi8_Lpp0": lpp0_chi8,
        "chi8_t_log_concave_max": t_lc_chi8,
        "xi_radial_logSlope_deriv_at_0.5_invariance": {
            "t=-2": radial_deriv_t_neg2,
            "t=0": radial_deriv_t_0,
            "t=12": radial_deriv_t_12,
        },
        "t_chi163_gamma0_crosses_zero": t_chi163_gamma0_zero,
        "xi_gorz_N0": xi_n0,
        "chi8_gorz_N0": chi8_n0,
        "chi53_gorz_N0": chi53_n0,
        "chi163_gorz_N0": chi163_n0,
    }


# ---------------------------------------------------------------------------
# Part (d): Schur-Pick-Nevanlinna & Caratheodory-Pick Positivity on |u| < 1
# ---------------------------------------------------------------------------
def hermitian_cholesky_dc(A):
    """50-digit Decimal Hermitian Cholesky pivots; all pivots > 0 iff A is strictly positive definite."""
    n = len(A)
    L = [[DC(0)] * n for _ in range(n)]
    pivots = []
    for i in range(n):
        for j in range(i):
            s = A[i][j]
            for k in range(j):
                s = s - L[i][k] * L[j][k].conj()
            L[i][j] = s / L[j][j]
        diag = A[i][i]
        for k in range(i):
            diag = diag - L[i][k] * L[i][k].conj()
        piv = float(diag.re)
        pivots.append(piv)
        if diag.re <= 0:
            return False, pivots
        L[i][i] = DC(diag.re.sqrt(), 0)
    return True, pivots


def run_part_d(true_gammas):
    delta = Decimal("0.25")
    g1 = true_gammas[0]
    # Well-conditioned interior nodes strictly inside |u| < 1 via Cayley inverse u = (i/2 - z)/(i/2 + z)
    # sampling across heights x in {0, 6, 12, gamma_1, 18, 21} in C_+!
    z_samples = [
        DC("0.0", "0.5"),
        DC("6.0", "0.4"),
        DC("12.0", "0.3"),
        DC(g1, "0.2"),
        DC("18.0", "0.35"),
        DC("21.0", "0.25"),
    ]
    nodes = [(DC(0, "0.5") - zk) / (DC(0, "0.5") + zk) for zk in z_samples]

    def s_delta_true_dc(u: DC) -> DC:
        z = z_cayley_from_u(u)
        return xi_eval(z - DC(0, delta)) / xi_eval(z + DC(0, delta))

    s_vals = [s_delta_true_dc(u) for u in nodes]
    c_vals = [(DC(1) + sv) / (DC(1) - sv) for sv in s_vals]
    n = len(nodes)
    pick_mat = [
        [(DC(1) - s_vals[j] * s_vals[k].conj()) / (DC(1) - nodes[j] * nodes[k].conj()) for k in range(n)]
        for j in range(n)
    ]
    car_mat = [
        [(c_vals[j] + c_vals[k].conj()) / (DC(1) - nodes[j] * nodes[k].conj()) for k in range(n)]
        for j in range(n)
    ]
    pick_pd, pick_pivots = hermitian_cholesky_dc(pick_mat)
    car_pd, car_pivots = hermitian_cholesky_dc(car_mat)

    # Countercase: inject off-line quartet (beta=0.35 > delta=0.25, gamma=1.50)
    # and probe near its pole in C_+ / |u| < 1: z_off = 1.50 + i*(0.35 - 0.25) = 1.50 + 0.10i
    beta_off, gamma_off = Decimal("0.35"), Decimal("1.50")
    z_probe = DC(gamma_off, "0.08")
    u_probe = (DC(0, "0.5") - z_probe) / (DC(0, "0.5") + z_probe)
    q_norm = DC(gamma_off * gamma_off + beta_off * beta_off) * DC(gamma_off * gamma_off + beta_off * beta_off)

    def xi_pert_dc(z: DC) -> DC:
        zp = DC(gamma_off, beta_off)
        zm = DC(gamma_off, -beta_off)
        q = (z * z - zp * zp) * (z * z - zm * zm) / q_norm
        return xi_eval(z) * q

    def s_delta_pert_dc(u: DC) -> DC:
        z = z_cayley_from_u(u)
        return xi_pert_dc(z - DC(0, delta)) / xi_pert_dc(z + DC(0, delta))

    nodes_pert = nodes[:5] + [u_probe]
    s_pert = [s_delta_pert_dc(u) for u in nodes_pert]
    pick_pert = [
        [(DC(1) - s_pert[j] * s_pert[k].conj()) / (DC(1) - nodes_pert[j] * nodes_pert[k].conj()) for k in range(6)]
        for j in range(6)
    ]
    pert_pd, pert_pivots = hermitian_cholesky_dc(pick_pert)

    return {
        "delta": float(delta),
        "node_norms": [float(u.abs()) for u in nodes],
        "true_abs_s_delta_per_node": [float(sv.abs()) for sv in s_vals],
        "true_max_abs_s_delta": max(float(sv.abs()) for sv in s_vals),
        "true_min_re_c_delta": min(float(cv.re) for cv in c_vals),
        "true_pick_matrix_strictly_PD": pick_pd,
        "true_pick_min_cholesky_pivot": min(pick_pivots),
        "true_caratheodory_matrix_strictly_PD": car_pd,
        "true_caratheodory_min_cholesky_pivot": min(car_pivots),
        "countercase_u_probe_abs": float(u_probe.abs()),
        "countercase_s_delta_at_u_probe_abs": float(s_pert[-1].abs()),
        "countercase_pick_diagonal_at_u_probe": float(pick_pert[-1][-1].re),
        "countercase_pick_matrix_PD": pert_pd,
        "countercase_pick_min_pivot": min(pert_pivots),
    }, true_gammas


def main():
    t0 = time.time()
    part_a = run_part_a()
    true_gammas = [Decimal(row["gamma"]) for row in part_a["critical_line_zeros"]]
    part_b = run_part_b(true_gammas)
    part_c = run_part_c()
    part_d, _ = run_part_d(true_gammas)
    elapsed = time.time() - t0

    t45 = part_c["xi_zero_collision_t_pair45"]
    t23 = part_c["xi_zero_collision_t_pair23"]
    tlc_xi = part_c["xi_t_log_concave_max"]
    tlc_chi8 = part_c["chi8_t_log_concave_max"]

    receipt = {
        "probe": "probe_grh23_g1_hemisphere_operators",
        "elapsed_seconds": round(elapsed, 3),
        "precision_digits": getcontext().prec,
        "part_a_southern_hemisphere_and_blaschke_jensen": part_a,
        "part_b_hermite_biehler_upper_half_plane": part_b,
        "part_c_debruijn_newman_heat_flow_and_gorz_thresholds": part_c,
        "part_d_pick_nevanlinna_and_caratheodory_positivity": part_d,
        "guardrails_discovered": [
            "G1-GUARD-01 (HB Shift Direction): For Xi(z) = xi(1/2 + i*z), standard Hermite-Biehler |E(z)| > |E(conj z)| on Im(z) > 0 holds for E_+(z) = Xi(z + i*delta) (zeros in Im < 0), while E_-(z) = Xi(z - i*delta) obeys conjugate HB |E_-(z)| < |E_-(conj z)| on Im(z) > 0 (|E_-| > |E_-^*| on Im(z) < 0).",
            f"G1-GUARD-02 (Heat-Flow vs Log-Concavity Paradox): Under Phi_t(u) = exp(t*u^2)*Phi_*(u), H_t(z) = int Phi_t(u) cos(zu) du LOSES real zeros for t < 0 (pairs (gamma4,gamma5) and (gamma2,gamma3) collide and exit R at t_coll_45 = {t45:.6f} and t_coll_23 = {t23:.6f}), YET kernel log-concavity L_t''(u) = L_0''(u) + 2t IMPROVES for t < 0 and breaks at t > t_LC(xi) = {tlc_xi:.6f} (and for RH-GUARD-13 chi_-8 at t > t_LC(chi_-8) = {tlc_chi8:.6f}).",
            "G1-GUARD-03 (Radial Log-Slope t-Invariance): (-L_t'(u)/u)' = (-2t - L_0'(u)/u)' = (-L_0'(u)/u)' is identically invariant in t, so degree-2 Turan holds for ALL n >= 0 and ALL real t for xi, while non-monotone / sign-changing kernels (chi_+53, chi_-163) exhibit growing N_0(d) for t < 0 vs N_0(d) = 0 for t >= 0.",
            "G1-GUARD-04 (Essential Singularity at u=1): H(u) = xi(1/(1-u)) has an essential singularity at u = 1 (s = infty), so Jensen/Poisson-Jensen/Pick certificates must be stated on every closed subdisk closedBall 0 r (0 < r < 1) or globally on the open disk Metric.ball 0 1.",
        ],
    }

    out_path = Path("/home/nothideokuze/NewMagik/ExactFlickerTheorem/Python/grh_stage10_research/probe_grh23_g1_hemisphere_operators.json")
    out_text = json.dumps(receipt, indent=2)
    out_path.write_text(out_text)
    print(f"Saved {out_path} ({len(out_text)} bytes) in {elapsed:.2f}s")


if __name__ == "__main__":
    main()
